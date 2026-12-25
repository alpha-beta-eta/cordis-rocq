"use strict";
// dsh-prime-memory 的资源:业务逻辑原样取自发布包 dsh-prime-memory@0.26.72 (dist/index.js),不复制、不改动。
// 生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.48。
//
// 原插件 dsh-memory-plugin 的 apply(ctx, config) 在一个 fiber 里 (inject llm、tools、systemPrompt、connection、webServer):
// 建数据目录、开库、起嵌入 Worker 与蒸馏流水线,根 ctx 上挂十五个监听器、三个 loader/volatile-update 监听器,经 ctx.tools
// 登记工具 (按 live 开关分组封印,开关热更时反注册/重注册),一个 effect 里经 ctx.get("webServer") 登记 /dsh-memory/rpc,
// ctx.inject 回调接 settings (两个)、commands、sessionProjections (两个)。审计 (docs/audit/plugins/dsh-prime-memory.md) 记的:
//   - S3:两处 ctx.on("internal/service"),一处在 settings 服务换代时重挂开关,一处在 webServer 换实例时重挂路由。
//   - S1:settings、agents、agentDefaultModel、webStartup 不声明,ctx.get 取。
//   - 顶层 inject 五个服务:llm、tools、webServer 任何一个换实例,整个记忆引擎 (库、Worker、流水线) 重启;systemPrompt 与
//     connection 原插件根本不用 (召回上下文挂在 agent.ctx.systemPrompt 上)。
//
//   root    在只记录的假 ctx 上跑一次 apply。配置由程序经 pluginConfig 交来 (拷贝),两个 volatile 节 (live、extMemory)
//           换成调用期经 liveConfig 取值的引用,与原插件读 volatile 引用相同。监听器、inject 回调、工具定义、路由只记下
//           (由子 fiber 登记),effect 当场运行、清理记下 (apply 之后原插件再调 effect 也照记,随外层释放)。
//           ctx.on("internal/service") 不登记:它们补挂的东西改由子 fiber 跟着服务重载。loader/volatile-update 的监听器
//           不登记在根上,由 live 子 fiber 在 live 节变化之后调用 (loader 只给条目自己的 fiber 发这个事件)。
//           settings 的两个 inject 回调当场运行:第一个拿到的 settings 是转发者 (调用期转给 settings 子 fiber 读到的服务,
//           不在时抛错),于是原插件从一开始就按条目配置的 live 节读开关,不等 settings 出现;第二个的 configure({auto:false})
//           只记下,由 settings 子 fiber 经端口登记。ctx.llm 是转发者 (llm 子 fiber 读到的服务,不在时它的属性读作 undefined)。
//           tools 交一个替身:register 记下定义 (按名字,随时都记:封印组解封时原插件再登记一次),交回的撤销什么也不做,
//           工具由子 fiber 登记。webServer:apply 期间交只记录 register 的替身,之后交 routes 子 fiber 读到的服务。
//           webStartup 由根可选地读、交来 (原插件 apply 当时取 trustedHosts)。agents、agentDefaultModel 交子 fiber 读到的
//           服务 (不在时 undefined):原插件调用期才 ctx.get 它们,根若读它们,sessionProjections 一重启 (agents 跟着换实例)
//           引擎就重起。原插件 apply 当时还读一次 agents,给已有的 agent 补挂召回上下文;这一步由 agents 子 fiber 在根上
//           第一次获取时代做 (见 agents)。
//   part    commands、sessionProjections 子 fiber 在自己的视图里重放对应的 inject 回调,服务只记录 register。
//   live    live 子 fiber 获取时,若不是这个外层资源上的第一次,按登记次序调用原插件的三个 loader/volatile-update 监听器
//           (路径 [["live"]]):开关的日志、图谱热开启补投影、工具组重新封印。工具组子 fiber 是它的子 fiber,在它之后获取,
//           那时新解封的组已经登记到替身上。
//   holder  settings、llm、agentDefaultModel、routes 子 fiber 读到的服务交给 root。
//   agents  同 holder;在这个外层资源上第一次获取时,对 agents 里已有的每个 agent 调一次召回上下文那个 agent/created
//           监听器 (原插件 apply 时做的同一件事)。它排在 events 子 fiber 之前,之后建的 agent 由 events 里的监听器接。
//
// 记下的监听器 (按功能打标签)、inject 的服务组、路由、设置页策略必须与清单逐项相同,工具名必须在清单里,原插件读了清单之外
// 的服务即获取失败,以免原插件换了版本而程序还按旧清单登记。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的安装 (测试与宿主配置), 不写
const env = process.env;
const PKG = Object.freeze(["node_modules", "dsh-prime-memory", "dist", "index.js"]);
function original() {
  if (env.PRIME_MEMORY_ORIG) return env.PRIME_MEMORY_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", ...PKG);
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.HOME ?? "", ".cache", "cordis-check", "pm-orig", ...PKG);
}

const noop = () => {};
const VOLATILE = Object.freeze(["live", "extMemory"]);
// 原插件 apply 里登记监听器的次序 (hooks/*.js),按功能分段;capture 只在 capture.enabled 时登记,recall-step 只在
// recall.enabled 时登记 (程序里同样的条件)
function expected(config) {
  const out = [["adapters", "llm/adapters-updated", false]];
  if (config.capture?.enabled) out.push(["capture", "session/event", false], ["capture", "agent/created", false]);
  out.push(["recall", "agent/disposed", false], ["recall", "session/event", false], ["recall", "agent/created", false]);
  if (config.recall?.enabled) out.push(["recall-step", "agent/pre-step", true]);
  out.push(["recall-context", "agent/created", false]);
  out.push(["slots", "session/event", false], ["slots", "agent/created", false], ["slots", "agent/pre-step", true]);
  out.push(["skills", "session/event", false], ["skills", "agent/created", false], ["skills", "agent/pre-step", false]);
  out.push(["notice", "agent/pre-step", true]);
  return out;
}
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`dsh-prime-memory ${what} differ from the program: got ${got.join(" | ")}`);
}
function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) {
    try { Promise.resolve(d()).catch(noop); } catch (_) {}
  }
}
function logger() {
  return Object.freeze({
    debug: noop,
    info: (...a) => console.info("[dsh-prime-memory]", ...a),
    warn: (...a) => console.warn("[dsh-prime-memory]", ...a),
    error: (...a) => console.error("[dsh-prime-memory]", ...a),
  });
}
// 假 ctx:base 上的属性优先,其余属性名经 lookup
function fakeCtx(base, lookup) {
  return new Proxy({ ...base, get: lookup }, {
    get(t, p) {
      if (p in t) return t[p];
      if (typeof p === "symbol" || p === "then") return undefined;
      return lookup(p);
    },
  });
}
// 转发者:属性在读的时候取 held() 当时交出的服务;没有服务时 strict 为真则方法照样在 (调用时抛错),否则读作 undefined
function forwarder(name, held, strict, special = {}, mapArgs = (a) => a) {
  return new Proxy(Object.freeze({}), {
    get(_, p) {
      if (typeof p === "symbol" || p === "then") return undefined;
      if (p in special) return special[p];
      const s = held();
      if (s == null) {
        if (!strict) return undefined;
        return () => { throw new Error(`dsh-prime-memory: ${name} is not there`); };
      }
      const v = s[p];
      return typeof v === "function" ? (...args) => v.apply(s, mapArgs(args)) : v;
    },
  });
}
// 原插件读 volatile 节用 .get():交调用期经 liveConfig 取值的引用
function liveRef(live, key) {
  return Object.freeze({ get: () => live.current()?.[key] });
}

// 原插件按写死的条目 id 读写设置 (dist/settings.js 的 MEMORY_ENTRY_ID); 改写的条目 id 不同 (loader 不许两个条目同 id),
// 设置转发者把这个 id 换成程序读到的 entryId
const ENTRY_ID = "dsh-memory";
let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

const root = Object.freeze({
  // want:程序声明的 inject 服务组、路由、工具名与设置页策略;deps:条目配置的拷贝、liveConfig、条目 id 与可选的 webStartup
  async acquire(want, deps) {
    const mod = await load();
    if (deps.entry && deps.entry !== ENTRY_ID) console.info(`[dsh-prime-memory] 条目 id 是 ${deps.entry}: 原插件对 ${ENTRY_ID} 的设置读写改到这个条目`);
    if (!deps.entry) console.info(`[dsh-prime-memory] 没有读到条目 id: 原插件的设置读写照旧用 ${ENTRY_ID}`);
    const config = { ...deps.config };
    for (const k of VOLATILE) config[k] = liveRef(deps.live, k);
    const rec = {
      listeners: [], volatile: [], dropped: 0, injects: [], tools: new Map(), registered: [], routes: [], presentation: null,
      cleanups: [], slots: {}, applying: true, closed: false, watched: false, agentsSeen: false,
    };
    const late = (what) => {
      if (!rec.closed) console.warn(`[dsh-prime-memory] ignored a late ${what} from the original`);
      return noop;
    };
    const toolsStandIn = Object.freeze({
      register(def) {
        if (rec.closed) return noop;
        rec.tools.set(def?.name, def);
        if (rec.applying) rec.registered.push(def?.name);
        return noop;
      },
    });
    const webServerStandIn = Object.freeze({
      register(route) { rec.routes.push(route); return noop; },
    });
    const settings = forwarder("settings", () => rec.slots.settings, true, {
      configure(presentation) { rec.presentation = { ...presentation }; return noop; },
    }, (args) => args.map((a) => (a === ENTRY_ID && deps.entry ? deps.entry : a)));
    const llm = forwarder("llm", () => rec.slots.llm, false);
    const lookup = (name) => {
      if (name === "tools") return toolsStandIn;
      if (name === "llm") return llm;
      if (name === "settings") return settings;
      if (name === "webServer") return rec.applying ? webServerStandIn : rec.slots.webServer;
      if (name === "agents" || name === "agentDefaultModel") return rec.slots[name] ?? undefined;
      if (name === "webStartup") return deps.webStartup ?? undefined;
      if (name === "webRuntime") return undefined; // webStartup 的旧名,原插件两个都试
      if (name === "fiber") return Object.freeze({}); // 只交给 settings.configure,那一步只记下
      throw new Error(`dsh-prime-memory: the original reads ${name}, which the program does not declare`);
    };
    const ctx = fakeCtx({
      logger: logger(),
      effect(f) {
        if (rec.closed) return late("effect");
        const d = f();
        if (typeof d === "function") rec.cleanups.push(d);
        return noop;
      },
      inject(names, cb) {
        if (!rec.applying) return late(`inject ${names}`);
        if (names.length === 1 && names[0] === "settings") {
          // 当场运行 (见文件头):回调里的 effect 也当场运行
          const d = cb(fakeCtx({ logger: logger(), effect: ctx.effect }, (n) => {
            if (n === "settings") return settings;
            throw new Error(`dsh-prime-memory: the settings callback reads ${n}`);
          }));
          if (typeof d === "function") rec.cleanups.push(d);
          return noop;
        }
        rec.injects.push({ names: [...names], cb });
        return noop;
      },
      on(event, fn, opts) {
        if (!rec.applying) return late(`listener on ${event}`);
        if (event === "internal/service") { rec.dropped++; return noop; }
        if (event === "loader/volatile-update") { rec.volatile.push(fn); return noop; }
        rec.listeners.push({ event, fn, prepend: opts?.prepend === true, global: opts?.global === true });
        return noop;
      },
    }, lookup);
    try {
      await mod.apply(ctx, config);
      rec.applying = false;
      const exp = expected(deps.config);
      same("listeners", rec.listeners.map((l) => `${l.event}${l.prepend ? " prepend" : ""}${l.global ? " global" : ""}`),
        exp.map(([, e, p]) => `${e}${p ? " prepend" : ""}`));
      rec.listeners.forEach((l, i) => { l.tag = exp[i][0]; });
      if (rec.volatile.length !== 3) throw new Error(`dsh-prime-memory: ${rec.volatile.length} volatile-update listeners, the rewrite knows 3`);
      if (rec.dropped !== 2) throw new Error(`dsh-prime-memory: ${rec.dropped} internal/service listeners, the rewrite knows 2`);
      same("injects", rec.injects.map((i) => i.names.join("+")), want.injects);
      same("routes", rec.routes.map((r) => `${r.kind ?? "exact"} ${r.path}`), want.routes);
      for (const n of rec.registered) if (!want.tools.includes(n)) throw new Error(`dsh-prime-memory: unexpected tool ${n}`);
      if (rec.presentation?.auto !== want.auto) throw new Error(`dsh-prime-memory: settings presentation ${JSON.stringify(rec.presentation)}`);
    } catch (e) {
      rec.applying = false;
      rec.closed = true;
      runCleanups(rec.cleanups);
      throw e;
    }
    return rec;
  },
  release(rec) {
    rec.closed = true;
    runCleanups(rec.cleanups);
  },
});

const part = Object.freeze({
  // names 与 index:原插件 inject 的服务组与它在同名组里的序号
  acquire(rootRec, names, index) {
    const hit = rootRec.injects.filter((i) => i.names.join("+") === names)[index];
    if (!hit) throw new Error(`dsh-prime-memory: the original has no inject ${names} #${index}`);
    const rec = { registered: [], cleanups: [] };
    const recorder = Object.freeze({ register(def) { rec.registered.push(def); return noop; } });
    const base = {
      logger: logger(),
      effect(f) {
        const d = f();
        if (typeof d === "function") rec.cleanups.push(d);
        return noop;
      },
    };
    try {
      const d = hit.cb(fakeCtx(base, (name) => {
        if (hit.names.includes(name)) return recorder;
        throw new Error(`dsh-prime-memory: the ${names} callback reads ${name}`);
      }));
      if (typeof d === "function") rec.cleanups.push(d);
      if (rec.registered.length !== 1) throw new Error(`dsh-prime-memory: the ${names} callback registered ${rec.registered.length} things`);
    } catch (e) {
      runCleanups(rec.cleanups);
      throw e;
    }
    return rec;
  },
  release(rec) {
    runCleanups(rec.cleanups);
  },
});

const live = Object.freeze({
  acquire(rootRec) {
    if (rootRec.watched) {
      for (const fn of rootRec.volatile) {
        try {
          const r = fn([["live"]]);
          if (r && typeof r.catch === "function") r.catch((e) => console.warn("[dsh-prime-memory] volatile listener failed", e));
        } catch (e) {
          console.warn("[dsh-prime-memory] volatile listener failed", e);
        }
      }
    }
    rootRec.watched = true;
    return { rootRec };
  },
  release() {},
});

// 子 fiber 读到的服务交给 root:释放时只撤自己交的那一份
const holder = Object.freeze({
  acquire(rootRec, name, service) {
    rootRec.slots[name] = service;
    return { rootRec, name, service };
  },
  release({ rootRec, name, service }) {
    if (rootRec.slots[name] === service) delete rootRec.slots[name];
  },
});

const agents = Object.freeze({
  acquire(rootRec, service) {
    rootRec.slots.agents = service;
    if (service && !rootRec.agentsSeen) {
      rootRec.agentsSeen = true;
      const l = rootRec.listeners.find((x) => x.tag === "recall-context" && x.event === "agent/created");
      for (const agent of service.list?.() ?? []) {
        try { Promise.resolve(l.fn({ agent })).catch(noop); } catch (_) {}
      }
    }
    return { rootRec, service };
  },
  release({ rootRec, service }) {
    if (rootRec.slots.agents === service) delete rootRec.slots.agents;
  },
});

module.exports = { root, part, live, holder, agents, load, original };
