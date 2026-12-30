"use strict";
// dsh-agent-compare 的资源:业务逻辑原样取自发布包 dsh-agent-compare@3.3.0 (MIT),不复制、不改动。
// 生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.40。
//
// 原插件的 apply(ctx) 是异步的,在一个 fiber 里 (inject tools 与 agents) 做完全部的事:按 agents/subagents 选出候选的
// 运行器,建运行记录的存储与比较器 Comparer (它管着候选会话与预览进程),挂两个中间件式的监听器 (system-prompt/assemble、
// agent/pre-step),await comparer.recover() 收拾上次没跑完的比较,登记两个工具,再用 ctx.inject 等 commands 出现时登记
// /ab 命令、等 webServer 与 connection 出现时登记前缀路由 /agent-compare/api。闭包在调用期 ctx.get 读 sandbox、commands、
// sessionController、profileContext、workingDirectory、llm (都没有声明,缺席时读到 undefined)。所有闭包共享同一个比较器,
// 所以 apply 只跑一次:
//
//   root   在只记录的假 ctx 上运行 apply:工具、监听器、两个 inject 回调只记下,由程序经端口登记 (每个工具、命令、路由
//          各在一个子 fiber 里);ctx.effect 当场运行,清理记下来,释放时逆序运行 (其中有 comparer.dispose)。agents 与
//          subagents 是 apply 当时就读的,所以是 root 的依赖。
//   part   live 子 fiber 读到的可选服务放进 root 的假 ctx,供闭包在调用期读;release 把它们清掉。
//   sub    命令或路由子 fiber 在自己的视图里重放原插件交给 ctx.inject 的回调:回调拿到一个假的子 ctx,其中 commands、
//          webServer 只记录,connection 是子 fiber 读到的真服务;子 ctx 的 effect 当场运行,清理在 release 时运行。
//
// 记下的工具名、监听的事件、inject 的服务组、命令名、路由路径必须与程序声明的清单逐项相同,记下的定义只能有端口收的
// 字段,否则获取失败,以免原插件换了版本而程序还按旧清单登记 (工具定义本身与原插件逐字段相同,由 test/compare.mjs 核对)。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function original() {
  if (env.COMPARE_ORIG) return env.COMPARE_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "dsh-agent-compare", "lib", "host", "index.js");
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-agent-compare", "3.3.0", "package", "lib", "host", "index.js");
}

const noop = () => {};
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`agent-compare ${what} differ from the program: got ${got.join(" ")}`);
}
function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) { try { d(); } catch (_) {} }
}
function onlyFields(what, obj, allowed) {
  const extra = Object.keys(obj).filter((k) => !allowed.includes(k));
  if (extra.length) throw new Error(`agent-compare ${what} has fields the program does not put: ${extra.join(" ")}`);
}
const TOOL_FIELDS = Object.freeze(["name", "description", "parameters", "output", "execute"]);
const OUTPUT_FIELDS = Object.freeze(["schema", "render"]);
const COMMAND_FIELDS = Object.freeze(["name", "description", "input", "handler"]);
const ROUTE_FIELDS = Object.freeze(["kind", "path", "handler"]);
// live 子 fiber 放进假 ctx 的服务
const LIVE = Object.freeze(["sandbox", "commands", "sessionController", "profileContext", "workingDirectory", "llm"]);
// apply 当时就读的服务 (root 的依赖)
const DEPS = Object.freeze(["agents", "subagents"]);

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

function logger(rec) {
  return Object.freeze({
    debug: noop,
    info: (...a) => console.info("[agent-compare]", ...a),
    warn: (...a) => { rec.warnings.push(a.map(String).join(" ")); },
    error: (...a) => console.error("[agent-compare]", ...a),
  });
}
// 假 ctx:base 上的方法优先,其余属性名与 get 都经 lookup
function fakeCtx(base, lookup) {
  return new Proxy({ ...base, get: lookup }, {
    get(t, p) {
      if (p in t) return t[p];
      if (typeof p === "symbol" || p === "then") return undefined;
      return lookup(p);
    },
  });
}
function effectInto(cleanups) {
  return (f) => {
    const d = f();
    if (typeof d === "function") cleanups.push(d);
    return noop;
  };
}

const root = Object.freeze({
  // want:程序声明的工具名、监听的事件、inject 的服务组;deps:agents 与 (可选的) subagents;late:LIVE 里各服务的调用期引用
  // (用 #:late 写的那一版,racket/parts/late-dsh.rkt),没有给时由 part 放进 rec.live
  async acquire(want, deps, late = null) {
    const mod = await load();
    const rec = { tools: [], listeners: [], injects: [], cleanups: [], live: {}, warnings: [] };
    const tools = Object.freeze({ register(def) { rec.tools.push(def); return noop; } });
    const lookup = (name) => {
      if (name === "tools") return tools;
      if (DEPS.includes(name)) return deps[name] ?? undefined;
      if (LIVE.includes(name)) return late ? late[name].get() : rec.live[name];
      throw new Error(`agent-compare: the original reads ${name}, which the program does not declare`);
    };
    const ctx = fakeCtx({
      logger: logger(rec),
      on(event, fn) { rec.listeners.push({ event, fn }); return noop; },
      effect: effectInto(rec.cleanups),
      inject(names, cb) { rec.injects.push({ names: [...names], cb }); return noop; },
    }, lookup);
    try {
      await mod.apply(ctx, {});
      same("tools", rec.tools.map((d) => d.name), want.tools);
      same("listeners", rec.listeners.map((l) => l.event), want.events);
      same("injects", rec.injects.map((i) => i.names.join("+")), want.injects);
      for (const d of rec.tools) {
        onlyFields(`tool ${d.name}`, d, TOOL_FIELDS);
        onlyFields(`tool ${d.name} output`, d.output, OUTPUT_FIELDS);
      }
    } catch (e) {
      runCleanups(rec.cleanups);
      throw e;
    }
    return rec;
  },
  release(rec) {
    runCleanups(rec.cleanups);
    rec.live = {};
  },
});

const part = Object.freeze({
  // services:live 子 fiber 读到的服务 (缺席的可选依赖为 null)
  acquire(rootRec, services) {
    const names = Object.keys(services);
    if (names.some((n) => !LIVE.includes(n))) throw new Error(`agent-compare: unexpected services ${names.join(" ")}`);
    if (names.some((n) => n in rootRec.live)) throw new Error(`agent-compare: ${names.join(" ")} already held by another part`);
    for (const n of names) rootRec.live[n] = services[n] ?? undefined;
    return { rootRec, names };
  },
  release(rec) {
    for (const n of rec.names) delete rec.rootRec.live[n];
  },
});

const sub = Object.freeze({
  // names:原插件 inject 的服务组 (如 "webServer+connection");want:程序声明的命令名与路由路径;
  // services:子 fiber 读到的服务 (这里只有 connection)
  acquire(rootRec, names, want, services) {
    const hit = rootRec.injects.find((i) => i.names.join("+") === names);
    if (!hit) throw new Error(`agent-compare: the original injects no ${names}`);
    const rec = { commands: [], routes: [], cleanups: [], warnings: [] };
    const recording = {
      commands: Object.freeze({ register(def) { rec.commands.push(def); return noop; } }),
      webServer: Object.freeze({ register(route) { rec.routes.push(route); return noop; } }),
    };
    const lookup = (name) => {
      if (!hit.names.includes(name)) throw new Error(`agent-compare: the ${names} callback reads ${name}`);
      if (name in recording) return recording[name];
      if (name in services) return services[name];
      throw new Error(`agent-compare: the program gives the ${names} callback no ${name}`);
    };
    const ctx = fakeCtx({ logger: logger(rec), effect: effectInto(rec.cleanups) }, lookup);
    try {
      hit.cb(ctx);
      same(`${names} commands`, rec.commands.map((c) => c.name), want.commands);
      same(`${names} routes`, rec.routes.map((r) => r.path), want.routes);
      for (const c of rec.commands) onlyFields(`command ${c.name}`, c, COMMAND_FIELDS);
      for (const r of rec.routes) onlyFields(`route ${r.path}`, r, ROUTE_FIELDS);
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

module.exports = { root, part, sub, load };
