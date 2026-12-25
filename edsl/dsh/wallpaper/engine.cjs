"use strict";
// dsh-plugin-wallpaper-engine 主行的资源:业务逻辑原样取自发布包 dsh-plugin-wallpaper-engine@1.4.3 (MIT),不复制、
// 不改动。生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.41。
//
// 这个包在 profile 里是九行:主行 (id wallpaper-engine) 与八个子包行。只改写主行;子包行照旧是原插件,它们
// inject 主行提供的服务 wallpaperEngineHost。主行的 apply(ctx) 在一个 fiber 里 (inject webServer):先 ctx.provide
// 那个服务 (服务值里的 apply 是惰性访问器,指向本次 apply 的会话),再做子包自检 (按 patch 里的子包行在仓库与每个
// profile 旁 resolve 一遍,解析不到就抛),建宿主会话 (token 表、媒体源、转码租约等),登记 9 条路由 (五族),最后把
// 会话的 dispose 交给 ctx.effect。设置路由的 GET 在调用期读 ctx.loader (列条目,看 dsh-better-sidebar 在不在)。
//
//   root   在只记录的假 ctx 上运行 apply:路由与提供的服务只记下,由程序经端口登记 (服务经 hostServices,五族路由各
//          在一个子 fiber 里);ctx.effect 当场运行,清理记下来,释放时逆序运行。webServer 交给 apply 的是只记录的
//          那个,所以 root 不依赖 webServer:webServer 换实例只重载路由的子 fiber,会话与服务 (子包行) 不动。
//   part   设置路由的子 fiber 读到的可选服务 loader 放进假 ctx,供闭包在调用期读;release 把它清掉。
//
// 记下的路由 (路径与 kind,按次序)、提供的服务名必须与程序声明的清单逐项相同,否则获取失败,以免原插件换了版本
// 而程序还按旧清单登记。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function original() {
  if (env.WE_ORIG) return env.WE_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "dsh-plugin-wallpaper-engine", "lib", "index.js");
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  throw new Error("wallpaper-engine: the original package is not installed in the web profile (set WE_ORIG)");
}

const noop = () => {};
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`wallpaper-engine ${what} differ from the program: got ${got.join(" ")}`);
}
function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) { try { d(); } catch (_) {} }
}
// 子 fiber 放进假 ctx 的服务
const LIVE = Object.freeze(["loader"]);

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

const root = Object.freeze({
  // want:程序声明的路由 ("kind path",按次序) 与提供的服务名
  async acquire(want) {
    const mod = await load();
    const rec = { routes: [], services: [], cleanups: [], live: {}, warnings: [] };
    // 不冻结:原插件用 Proxy 包它 (tolerantWebServer 换掉 register),冻结的目标上 Proxy 不能改报属性
    const webServer = {
      register(route) { rec.routes.push(route); return noop; },
      registerUpgrade(route) { throw new Error(`wallpaper-engine: the original registers an upgrade route ${route?.path}, which the program does not put`); },
    };
    const logger = Object.freeze({
      debug: noop,
      info: (...a) => console.info("[wallpaper-engine]", ...a),
      warn: (...a) => { rec.warnings.push(a.map(String).join(" ")); },
      error: (...a) => console.error("[wallpaper-engine]", ...a),
    });
    const lookup = (name) => {
      if (name === "webServer") return webServer;
      if (LIVE.includes(name)) return rec.live[name];
      throw new Error(`wallpaper-engine: the original reads ${name}, which the program does not declare`);
    };
    const base = {
      get: lookup,
      logger,
      provide(name, value) { rec.services.push({ name, value }); },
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
      mod.apply(ctx);
      same("routes", rec.routes.map((r) => `${r.kind ?? "exact"} ${r.path}`), want.routes);
      same("services", rec.services.map((s) => s.name), want.services);
      for (const r of rec.routes) {
        const extra = Object.keys(r).filter((k) => !["kind", "path", "handler"].includes(k));
        if (extra.length) throw new Error(`wallpaper-engine route ${r.path} has fields the program does not put: ${extra.join(" ")}`);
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
    if (names.some((n) => !LIVE.includes(n))) throw new Error(`wallpaper-engine: unexpected services ${names.join(" ")}`);
    if (names.some((n) => n in rootRec.live)) throw new Error(`wallpaper-engine: ${names.join(" ")} already held by another part`);
    for (const n of names) rootRec.live[n] = services[n] ?? undefined;
    return { rootRec, names };
  },
  release(rec) {
    for (const n of rec.names) delete rec.rootRec.live[n];
  },
});

module.exports = { root, part, load };
