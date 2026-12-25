"use strict";
// dsh-token-diet 的资源:业务逻辑原样取自发布包 dsh-token-diet@0.1.0 (MIT, ybh618618),不复制、不改动。
// 生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.38。
//
// 原插件的 apply 在 root 上:建四个服务 (用量索引、价格、汇率、预算),一个 ctx.effect 异步初始化它们,三个监听器
// (session/event、session/created、agent/pre-step),一个 RPC 载体 (install():有 connection 就用它的 RPC 通道,否则退到
// webServer 的 prefix 路由),一个 ctx.inject(['connection']) 在 connection 到来时重装载体。sessionPersistence 与 agents
// 在 apply 时 ctx.get 一次 (审计 S1、C2:晚到的 sessionPersistence 永远不扫描)。载体与守卫共享同一个预算服务
// (RPC 的"提高预算"要兑现守卫挂起的等待),所以 apply 只跑一次:
//
//   root     在只记录的假 root 上运行 apply:ctx.effect 当场运行,清理记下来,释放时逆序运行;监听器、inject 回调只记下,
//            监听器由程序经端口登记。apply 里那一次 install() 看不到任何载体 (假 root 上 connection、webServer 读作缺席),
//            什么也不装;载体全归下面的 carrier。
//   carrier  把载体子 fiber 读到的服务 (webServer,可选的 connection) 放进 root 的假 ctx,调用原插件记下的
//            inject(['connection']) 回调:它撤掉旧载体、按原插件自己的规则重装,登记被记下 (connection.rpc.handle 或
//            webServer.register),由程序经端口登记。服务换了、connection 出现或消失,载体子 fiber 重载,回调再跑一遍。
//            记下的必须是程序选的那一种载体与通道,否则获取失败。release 把假 ctx 上的服务清掉。
//
// 记下的监听器、inject 回调的依赖必须与程序声明的清单逐项相同,否则获取失败,以免原插件换了版本而程序还按旧清单登记。
//
// 与原插件不同的地方都在生命周期上:sessionPersistence、agents 是可选依赖,出现或消失时外层重载 (索引按新的服务重建);
// connection 消失时载体退回 webServer 路由 (原插件留着指向旧 connection 的 disposer,审计 R2(1));webServer 换实例时
// 载体随之重新登记。原插件卸载时不清的计时器与在途请求 (审计 R2(2)(3)) 是业务逻辑,不在这里改。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function original() {
  if (env.DIET_ORIG) return env.DIET_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "dsh-token-diet", "lib", "index.js");
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-token-diet", "0.1.0", "package", "lib", "index.js");
}

const noop = () => {};
const CHANNEL = "/token-diet";
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`token-diet ${what} differ from the program: got ${got.join(" ")}`);
}
function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) { try { d(); } catch (_) {} }
}
const effect = (cleanups) => (f) => {
  const d = f();
  if (typeof d === "function") cleanups.push(d);
  return noop;
};
// 真实服务的代理:登记类方法换成记录,其余 (查询) 交给真实服务
function recording(real, overrides) {
  return new Proxy(overrides, {
    get(target, prop) {
      if (prop in target) return target[prop];
      const v = real[prop];
      return typeof v === "function" ? v.bind(real) : v;
    },
  });
}

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

const root = Object.freeze({
  // services:外层的可选依赖 (sessionPersistence、agents,缺席时为 null);want:程序声明的监听器与 inject 回调
  async acquire(services, want) {
    const mod = await load();
    const rec = { listeners: [], injects: [], cleanups: [], carrier: {}, warnings: [] };
    // 原插件的日志:warn 记下 (apply 里那次看不到载体的 install 会告警,测试读它),其余照常
    const logger = Object.freeze({
      debug: noop,
      info: (...a) => console.info("[token-diet]", ...a),
      warn: (...a) => { rec.warnings.push(a.map(String).join(" ")); },
      error: (...a) => console.error("[token-diet]", ...a),
    });
    const lookup = (name) => {
      if (name === "connection" || name === "webServer") return rec.carrier[name];
      if (name === "sessionPersistence" || name === "agents") return services[name] ?? undefined;
      throw new Error(`token-diet: the original reads ${name}, which the program does not declare`);
    };
    const base = {
      get: lookup,
      logger,
      on(event, fn) { rec.listeners.push({ event, fn }); return noop; },
      effect: effect(rec.cleanups),
      inject(deps, cb) {
        rec.injects.push({ group: (Array.isArray(deps) ? deps : Object.keys(deps)).join(","), cb });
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
    rec.ctx = ctx;
    try {
      mod.apply(ctx, undefined);
      same("listeners", rec.listeners.map((l) => l.event), want.events);
      same("inject groups", rec.injects.map((i) => i.group), want.injects);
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

const carrier = Object.freeze({
  // services:载体子 fiber 的依赖 (webServer,可选的 connection,缺席时为 null);mode:程序选的载体,"rpc" 或 "route"
  acquire(rootRec, services, mode) {
    const rec = { rpc: [], routes: [], rootRec };
    rootRec.carrier = {
      connection: services.connection
        ? recording(services.connection, {
            rpc: Object.freeze({ handle(channel, handler) { rec.rpc.push({ channel, handler }); return noop; } }),
          })
        : undefined,
      webServer: recording(services.webServer, {
        register(route) { rec.routes.push(route); return noop; },
      }),
    };
    try {
      const inj = rootRec.injects[0];
      if (!inj || inj.group !== "connection") throw new Error("token-diet: no inject(['connection']) callback recorded");
      inj.cb(rootRec.ctx);
      const got = [...rec.rpc.map((r) => `rpc ${r.channel}`), ...rec.routes.map((r) => `${r.kind} ${r.path}`)];
      same("carrier", got, [mode === "rpc" ? `rpc ${CHANNEL}` : `prefix ${CHANNEL}`]);
    } catch (e) {
      rootRec.carrier = {};
      throw e;
    }
    return rec;
  },
  release(rec) {
    rec.rootRec.carrier = {};
  },
});

module.exports = { root, carrier, load };
