"use strict";
// deep-view 的资源:业务逻辑原样取自发布包 deep-view@0.1.2 (MIT),不复制、不改动。
// 生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.39。
//
// 原插件的 install(ctx) 在 root 上 (inject tools、connection、sessionController、sessions):一个待答视图的存储
// (<home>/pending.json),一个工具 show_view (与旧版 ds-bot 撞名时吞掉错误、只告警,审计 S2),一个 session/event 监听器
// (用户发了消息就撤掉待答视图),一个 connection 上的精确 Fetch 路由 /api/deep-view (卡片经它回答)。闭包在调用期
// ctx.get('agents')、读 ctx.sessionController、ctx.sessions。三者共享同一个存储,所以 install 只跑一次:
//
//   root   在只记录的假 root 上运行 install:工具、监听器、Fetch 路由只记下,由程序经端口登记 (工具与路由各在一个子
//          fiber 里,撞名只坏那一个);ctx.effect 当场运行,清理记下来,释放时逆序运行。
//   part   子 fiber 读到的服务放进 root 的假 ctx,供原插件的闭包在调用期读:工具子 fiber 放可选的 agents,路由子
//          fiber 放 sessionController 与 sessions。闭包只在它所在的子 fiber 登记着时才会被调用,读到的正是那个子
//          fiber 当前的视图;release 把它们清掉。
//
// 记下的工具名、监听的事件、Fetch 路由的路径必须与程序声明的清单逐项相同,记下的工具定义只能有工具端口收的字段,
// 否则获取失败,以免原插件换了版本而程序还按旧清单登记 (工具定义本身与原插件逐字段相同,由 test/view.mjs 核对)。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function original() {
  if (env.VIEW_ORIG) return env.VIEW_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "deep-view", "src", "host", "install.js");
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "deep-view", "0.1.2", "package", "src", "host", "install.js");
}

const noop = () => {};
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`deep-view ${what} differ from the program: got ${got.join(" ")}`);
}
function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) { try { d(); } catch (_) {} }
}
const TOOL_FIELDS = Object.freeze(["name", "description", "parameters", "output", "execute"]);
const OUTPUT_FIELDS = Object.freeze(["schema", "render", "presentationMeta"]);
function onlyFields(what, obj, allowed) {
  const extra = Object.keys(obj).filter((k) => !allowed.includes(k));
  if (extra.length) throw new Error(`deep-view ${what} has fields the program does not put: ${extra.join(" ")}`);
}

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

// 子 fiber 放进假 ctx 的服务
const LIVE = Object.freeze(["agents", "sessionController", "sessions"]);

const root = Object.freeze({
  // want:程序声明的工具名、监听的事件、Fetch 路由的路径
  async acquire(want) {
    const mod = await load();
    const rec = { tools: [], listeners: [], fetch: [], cleanups: [], live: {}, warnings: [] };
    const logger = Object.freeze({
      debug: noop,
      info: (...a) => console.info("[deep-view]", ...a),
      warn: (...a) => { rec.warnings.push(a.map(String).join(" ")); },
      error: (...a) => console.error("[deep-view]", ...a),
    });
    const tools = Object.freeze({ register(def) { rec.tools.push(def); return noop; } });
    const connection = Object.freeze({ fetch: Object.freeze({ register(route) { rec.fetch.push(route); return noop; } }) });
    const lookup = (name) => {
      if (name === "tools") return tools;
      if (name === "connection") return connection;
      if (LIVE.includes(name)) return rec.live[name];
      throw new Error(`deep-view: the original reads ${name}, which the program does not declare`);
    };
    const base = {
      get: lookup,
      logger,
      on(event, fn) { rec.listeners.push({ event, fn }); return noop; },
      effect(f) {
        const d = f();
        if (typeof d === "function") rec.cleanups.push(d);
        return noop;
      },
    };
    const ctx = new Proxy(base, {
      get(t, p) {
        if (p in t) return t[p];
        if (typeof p === "symbol" || p === "then") return undefined;
        return lookup(p);
      },
    });
    try {
      mod.install(ctx, {});
      same("tools", rec.tools.map((d) => d.name), want.tools);
      same("listeners", rec.listeners.map((l) => l.event), want.events);
      same("fetch routes", rec.fetch.map((r) => r.path), want.fetch);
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
  // services:子 fiber 读到的服务 (缺席的可选依赖为 null)
  acquire(rootRec, services) {
    const names = Object.keys(services);
    if (names.some((n) => !LIVE.includes(n))) throw new Error(`deep-view: unexpected services ${names.join(" ")}`);
    if (names.some((n) => n in rootRec.live)) throw new Error(`deep-view: ${names.join(" ")} already held by another part`);
    for (const n of names) rootRec.live[n] = services[n] ?? undefined;
    return { rootRec, names };
  },
  release(rec) {
    for (const n of rec.names) delete rec.rootRec.live[n];
  },
});

module.exports = { root, part, load };
