"use strict";
// dsh-windows-mcp 的资源:业务逻辑原样取自发布包 dsh-windows-mcp@0.2.11 (MIT, dsh-windows-mcp contributors),
// 不复制、不改动。生命周期写在 ../../racket/dsh.rkt(OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.10。
//
// 原插件的 apply 在 root 上做四件事:登记 agent/created、agent/disposed、agent/pre-step、tools/change 四个
// 监听器(按 agent 限制工具的"门"),再调用四次 ctx.inject:三次 ['tools'](诊断工具、调度守卫、展开工具),
// 一次 ['webServer'](6 条路由)。它的业务状态大多在模块顶层(各会话的授权、设置、reapplyToolGate),所以
// apply 只能跑一次:
//
//   root    在只记录的假 root 上运行 apply:记下 root 上的监听器与四个 inject 回调,回调先不调用。
//           释放时对见过的每个 agent 调用原插件的 agent/disposed 监听器(撤掉它挂的限制),再运行清理。
//   part    用宿主服务调用某一组 inject 回调(deps 相同的那几个),假 ctx 记下它们的登记:tools.register、
//           tools.guard、webServer.register 都只记下来;查询(tools.schemas 等)交给真实的服务。与 Cordis
//           的 inject 一样,服务换了实例、子 fiber 重载时回调再跑一遍。记下的与程序声明的清单逐项相同,
//           否则获取失败。
//   agent   一个 agent 的门,也是外部读取的来源(edsl/PROTOTYPE.md 10.61):获取时在这个 agent 的替身上调用原插件的
//           agent/created 监听器,释放时调用 agent/disposed 监听器。替身的工具表把 restrict 记下来而不落到宿主:
//           原插件算出的 deny 集合留在这里,程序经 (observe (record [kind "source"] [of 门])) 读到它,再自己
//           (put restrict …) 到 agent 的作用域上。deny 集合随授权、展开与工具表变(原插件在 tools/change、
//           agent/pre-step、开关与展开工具里重算),变了就通知运行时重新问,回答变了才重载那个反应子 fiber。
//           所以限制是程序的贡献,撤销由运行时给出;原插件碰不到宿主 agent 的工具表。
//
// 替身:原插件只经三处拿到 agent,都换成替身(同一个宿主 agent 始终是同一个替身,原插件的 WeakMap 与 Set 照旧可用):
// root 上的监听器的载荷 (payload.cjs 的 listener)、工具与调度守卫的 exec.agent (payload.cjs 的 execute、guard)、
// agents 服务的 list() (重算全部时)。替身的其余属性与方法都转给宿主 agent。

const path = require("path");

// payload-lint-allow global: 只用来定位原插件的发布包 (测试配置), 不写
const original = () => process.env.WMCP_ORIG
  ?? path.join(process.env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-windows-mcp", "0.2.11", "package", "lib", "index.js"); // payload-lint-allow global: 同上

const noop = () => {};
const add = (m, k, v) => { if (!m.has(k)) m.set(k, []); m.get(k).push(v); };
const effect = (cleanups) => (f) => {
  const d = f();
  if (typeof d === "function") cleanups.push(d);
  return noop;
};
function runCleanups(cleanups) {
  for (const d of [...cleanups].reverse()) { try { d(); } catch (_) {} }
}
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`windows-mcp ${what} differ from the program: got ${got.join(" ")}`);
}
// 真实服务的代理:登记类方法换成记录,其余(查询)交给真实服务
function recording(real, overrides) {
  return new Proxy(overrides, {
    get(target, prop) {
      if (prop in target) return target[prop];
      if (real === null || real === undefined) return undefined;
      const v = real[prop];
      return typeof v === "function" ? v.bind(real) : v;
    },
  });
}

const root = Object.freeze({
  acquire(services, events) {
    const mod = require(original()); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
    const plugin = mod.apply ? mod : mod.default;
    const rec = { listeners: new Map(), injects: [], cleanups: [], seen: new Set(), services,
      fakes: new WeakMap(), denies: new Map(), watchers: new Map(), dirty: new Set() };
    rec.fakeOf = (a) => fakeOf(rec, a);
    rec.view = (name) => (name === "agents" ? agentsView(rec) : services[name] ?? undefined);
    const get = rec.view;
    plugin.apply({
      get,
      on(ev, fn) { add(rec.listeners, ev, fn); return noop; },
      effect: effect(rec.cleanups),
      inject(deps, cb) { rec.injects.push({ deps, cb }); return noop; },
    });
    same("root events", [...rec.listeners.keys()], events);
    return rec;
  },
  release(rec) {
    // 对见过的 agent 撤掉限制(经带作用域的反应获取的,反应撤销时已经撤过,再调一次无妨)
    const disposed = rec.listeners.get("agent/disposed") ?? [];
    for (const agent of rec.seen) for (const f of disposed) { try { f({ agent }); } catch (_) {} }
    rec.seen.clear();
    runCleanups(rec.cleanups);
  },
});

const part = Object.freeze({
  // deps:这一组回调的依赖(如 "tools");tools/routes:程序声明的工具名与路由
  acquire(rootRec, services, deps, tools, routes) {
    const rec = { root: rootRec, tools: new Map(), guards: [], routes: new Map(), cleanups: [] };
    const fakeTools = recording(services.tools, {
      register(def) {
        if (rec.tools.has(def.name)) throw new Error(`windows-mcp: duplicate tool ${def.name}`);
        rec.tools.set(def.name, def);
        return noop;
      },
      guard(fn) { rec.guards.push(fn); return noop; },
    });
    const fakeWeb = recording(services.webServer, {
      register(route) {
        if (route.kind !== "exact") throw new Error(`windows-mcp: unexpected route kind ${route.kind}`);
        if (rec.routes.has(route.path)) throw new Error(`windows-mcp: duplicate route ${route.path}`);
        rec.routes.set(route.path, route.handler);
        return noop;
      },
    });
    const view = (name) => (name === "tools" ? (services.tools ? fakeTools : undefined)
      : name === "webServer" ? (services.webServer ? fakeWeb : undefined)
      : name in rootRec.services ? rootRec.view(name) : services[name] ?? undefined);
    const scoped = {
      get tools() { return view("tools"); },
      get webServer() { return view("webServer"); },
      get: view,
      on: noop,
      effect: effect(rec.cleanups),
    };
    for (const { deps: d, cb } of rootRec.injects) if (d.join(",") === deps) cb(scoped);
    same("tools", [...rec.tools.keys()], tools);
    same("routes", [...rec.routes.keys()], routes);
    if (deps === "tools" && rec.guards.length !== 1) throw new Error(`windows-mcp: expected one guard, got ${rec.guards.length}`);
    return rec;
  },
  release(rec) { runCleanups(rec.cleanups); },
});

// 换掉对象 t 的一个属性 key (其余照旧, 方法绑在 t 上)。Proxy 的不变式不许改写冻结的属性, 那时退成以 t 为原型、
// 自带这个属性的对象
function override(t, key, value) {
  const d = Object.getOwnPropertyDescriptor(t, key);
  if (d && !d.configurable && !d.writable && !d.get) {
    const o = Object.create(t);
    Object.defineProperty(o, key, { value: value(t), enumerable: true });
    return o;
  }
  return new Proxy(t, {
    get(t2, p) {
      if (p === key) return value(t2);
      const v = Reflect.get(t2, p, t2);
      const pd = Object.getOwnPropertyDescriptor(t2, p);
      if (pd && !pd.configurable && !pd.writable && !pd.get) return v;
      return typeof v === "function" ? v.bind(t2) : v;
    },
  });
}
// 替身 (见文件头)。restrict 记进 rec.denies (替身 -> deny 数组),交回的撤销只删自己那一份
function fakeOf(rec, real) {
  if (real === null || typeof real !== "object") return real;
  if (rec.fakes.has(real)) return rec.fakes.get(real);
  const restrict = (filter) => {
    const deny = Array.isArray(filter?.deny) ? [...filter.deny] : null;
    if (deny === null) throw new Error("windows-mcp: the gate restricts with something other than { deny }");
    rec.denies.set(fake, deny);
    changed(rec, fake);
    return () => { if (rec.denies.get(fake) === deny) { rec.denies.delete(fake); changed(rec, fake); } };
  };
  const tools = (realTools) => override(realTools ?? {}, "restrict", () => restrict);
  const ctxOf = (realCtx) => {
    const c = override(realCtx ?? {}, "tools", (t) => tools(Reflect.get(t, "tools", t)));
    return override(c, "get", (t) => (name, ...rest) => (name === "tools" ? tools(realCtx?.get?.("tools", ...rest)) : realCtx?.get?.(name, ...rest)));
  };
  const fake = override(real, "ctx", (t) => ctxOf(Reflect.get(t, "ctx", t)));
  rec.fakes.set(real, fake);
  return fake;
}
// 换掉一个对象里的 agent 字段 (监听器的载荷、exec): 其余照旧
function withFake(rec, obj) {
  if (obj === null || typeof obj !== "object" || !obj.agent || typeof obj.agent !== "object") return obj;
  const fake = fakeOf(rec, obj.agent);
  return override(obj, "agent", () => fake);
}
function agentsView(rec) {
  const real = rec.services.agents;
  if (real === null || real === undefined) return undefined;
  return override(real, "list", (t) => (...a) => { const l = t.list(...a); return Array.isArray(l) ? l.map((x) => fakeOf(rec, x)) : l; });
}
// 原插件撤旧、登新常在同一次调用里 (release 再 restrict),通知并到这一轮微任务末尾,运行时只看到最后的集合
function changed(rec, fake) {
  if (rec.dirty.has(fake)) return;
  rec.dirty.add(fake);
  queueMicrotask(() => {
    rec.dirty.delete(fake);
    for (const n of [...(rec.watchers.get(fake) ?? [])]) { try { n(); } catch (_) {} }
  });
}

const agent = Object.freeze({
  acquire(rootRec, agentObj) {
    const fake = fakeOf(rootRec, agentObj);
    rootRec.seen.add(fake);
    for (const f of rootRec.listeners.get("agent/created") ?? []) f({ agent: fake });
    return { rootRec, fake };
  },
  release({ rootRec, fake }) {
    for (const f of rootRec.listeners.get("agent/disposed") ?? []) f({ agent: fake });
    rootRec.seen.delete(fake);
    rootRec.denies.delete(fake);
    rootRec.watchers.delete(fake);
  },
  // 来源 (rt.js 的 withSources): 回答是数据 { any, deny },deny 排好序,与原插件比较新旧时的 key 同序
  read({ rootRec, fake }) {
    const deny = [...(rootRec.denies.get(fake) ?? [])].sort();
    return { any: deny.length > 0, deny };
  },
  subscribe({ rootRec, fake }, _key, notify) {
    if (!rootRec.watchers.has(fake)) rootRec.watchers.set(fake, new Set());
    rootRec.watchers.get(fake).add(notify);
    return () => rootRec.watchers.get(fake)?.delete(notify);
  },
});

module.exports = { root, part, agent, withFake };
