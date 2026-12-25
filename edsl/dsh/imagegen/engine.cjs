"use strict";
// dsh-image-gen 的资源:业务逻辑原样取自发布包 dsh-image-gen@0.11.4 (lib/index.js),不复制、不改动。
// 生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.46。
//
// 原插件的 apply(ctx, config) 在一个 fiber 里 (inject tools、attachments、credentials):建订阅管理器 (OAuth 登录) 与画布镜像,
// 一个 effect 做请求图片缓存的定期清理,六个工具直接 tools.register;五个 ctx.inject 回调:settings (健康检查,旧版 settings
// 还经 installSection 装设置节)、connection (宿主的准入检查)、webServer (19 条路由,含订阅登录与状态)、systemPrompt
// (两段动态上下文,回调里又在**根** ctx 上 inject credentials 挂两个监听器)、webServer (工作台与灵感库两条路由)。审计
// (docs/audit/plugins/dsh-image-gen.md) 记的两处缺陷都在这里:systemPrompt 每重载一次,根 fiber 上就多一个 credentials
// 子 fiber 和两份监听器 (R1);订阅登录在 HTTP 处理器里起固定端口的 OAuth 回调服务器,不归任何 fiber,卸载后最长还听
// 10 分钟 (R2)。配置的每个字段都是 volatile,原插件在调用期对引用 .get(),所以设置页的修改不重挂、当场生效。
//
//   root   在只记录的假 ctx 上跑一次 apply:工具只记下 (每个工具一个子 fiber 经 { name, define } 登记原插件的定义),ctx.inject 的回调只记下 (每个回调一个
//          子 fiber 重放),effect 当场运行、清理记下来。交给 apply 的 config 每个字段是 { get },调用期经 liveConfig 取条目
//          当时的值,与原插件读 volatile 引用相同。订阅登录起的回调服务器记在这里 (见 payload.cjs 的 route),release 时
//          按原插件自己的协议关掉:向 redirect_uri 发一个不带 code 的回调,服务器答错误页并 close。
//   sub    子 fiber 在自己的视图里重放一个 inject 回调:回调拿到假的子 ctx,webServer、systemPrompt 只记录,connection、
//          settings、credentials 是子 fiber 读到的真服务;子 ctx 的 effect 当场运行。回调运行期间,对**根** ctx 的
//          inject、effect 落到这个子 fiber 上 (systemPrompt 回调里的 credentials 于是随提示子 fiber 撤销,不再累积)。
//          回调的返回值若是函数,当作清理。
//
// 记下的工具名、inject 的服务组、路由路径、上下文名、监听的事件必须与程序声明的清单逐项相同,否则获取失败,以免
// 原插件换了版本而程序还按旧清单登记。

const path = require("path");
const fs = require("fs");
const http = require("http");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function original() {
  if (env.IMAGEGEN_ORIG) return env.IMAGEGEN_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "dsh-image-gen", "lib", "index.js");
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-image-gen", "0.11.4", "package", "lib", "index.js");
}

const noop = () => {};
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`dsh-image-gen ${what} differ from the program: got ${got.join(" ")}`);
}
function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) { try { d(); } catch (_) {} }
}
function effectInto(cleanups) {
  return (f) => {
    const d = f();
    if (typeof d === "function") cleanups.push(d);
    return noop;
  };
}
function logger(rec) {
  return Object.freeze({
    debug: noop,
    info: (...a) => console.info("[dsh-image-gen]", ...a),
    warn: (...a) => { rec.warnings.push(a.map(String).join(" ")); console.warn("[dsh-image-gen]", ...a); },
    error: (...a) => console.error("[dsh-image-gen]", ...a),
  });
}
// 假 ctx:base 上的属性优先,其余属性名经 lookup (不认识的名字抛错)
function fakeCtx(base, lookup) {
  return new Proxy({ ...base, get: lookup }, {
    get(t, p) {
      if (p in t) return t[p];
      if (typeof p === "symbol" || p === "then") return undefined;
      return lookup(p);
    },
  });
}

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

// 订阅登录的回调服务器:按原插件的协议发一个不带 code 的回调,原插件答错误页并 close 服务器。
// 服务器已经关了 (登录完成或超时) 时连接被拒,忽略。
function closeLogin(redirectUri) {
  let u;
  try { u = new URL(redirectUri); } catch { return; }
  if (u.hostname === "localhost") u.hostname = "127.0.0.1";
  const req = http.get(u, { timeout: 2000 }, (res) => { res.resume(); });
  req.on("error", noop);
  req.on("timeout", () => req.destroy());
}

const root = Object.freeze({
  // want:程序声明的工具名与 inject 的服务组;deps:apply 当时就读的 attachments、credentials 与 liveConfig
  async acquire(want, deps) {
    const mod = await load();
    const rec = { tools: [], injects: [], cleanups: [], scope: null, logins: new Set(), warnings: [] };
    const target = () => rec.scope ?? rec;
    const tools = Object.freeze({
      register(def) {
        if (rec.scope) throw new Error(`dsh-image-gen: tool ${def?.name} registered from an inject callback`);
        rec.tools.push(def);
        return noop;
      },
    });
    const lookup = (name) => {
      if (name === "tools") return tools;
      if (name === "attachments" || name === "credentials") return deps[name];
      throw new Error(`dsh-image-gen: the original reads ${name}, which the program does not declare`);
    };
    const ctx = fakeCtx({
      logger: logger(rec),
      effect: (f) => effectInto(target().cleanups)(f),
      inject(names, cb) { target().injects.push({ names: [...names], cb }); return noop; },
      on(event, fn) {
        if (!rec.scope) throw new Error(`dsh-image-gen: the original listens to ${event} on the root`);
        rec.scope.listeners.push({ event, fn });
        return noop;
      },
    }, lookup);
    // 每个字段一个 { get }:原插件的 plainConfig 在调用期对它 .get(),取到条目当时的配置
    const live = deps.config;
    const config = {};
    for (const k of Object.keys(live.current())) config[k] = Object.freeze({ get: () => live.current()[k] });
    try {
      mod.apply(ctx, config);
      same("tools", rec.tools.map((d) => d.name), want.tools);
      same("injects", rec.injects.map((i) => i.names.join("+")), want.injects);
    } catch (e) {
      runCleanups(rec.cleanups);
      throw e;
    }
    return rec;
  },
  release(rec) {
    runCleanups(rec.cleanups);
    for (const uri of rec.logins) closeLogin(uri);
    rec.logins.clear();
  },
});

const sub = Object.freeze({
  // names 与 index:原插件 inject 的服务组与它在同名组里的序号 (两个 webServer 回调);want:程序声明的路由、上下文、
  // 监听的事件与回调里再 inject 的服务组;services:子 fiber 读到的服务
  acquire(rootRec, names, index, want, services) {
    const hit = rootRec.injects.filter((i) => i.names.join("+") === names)[index];
    if (!hit) throw new Error(`dsh-image-gen: the original has no inject ${names} #${index}`);
    const rec = { rootRec, routes: [], contexts: [], listeners: [], injects: [], cleanups: [], warnings: [] };
    const recording = {
      webServer: Object.freeze({ register(route) { rec.routes.push(route); return noop; } }),
      systemPrompt: Object.freeze({
        context(def) { rec.contexts.push(def); return noop; },
        section(def) { throw new Error(`dsh-image-gen: unexpected prompt section ${def?.name}`); },
      }),
    };
    const reader = (allowed) => (name) => {
      if (!allowed.includes(name)) throw new Error(`dsh-image-gen: the ${names} callback reads ${name}`);
      if (name in recording) return recording[name];
      if (name in services && services[name] != null) return services[name];
      throw new Error(`dsh-image-gen: the program gives the ${names} callback no ${name}`);
    };
    const base = {
      logger: logger(rec),
      effect: effectInto(rec.cleanups),
      on(event, fn) { rec.listeners.push({ event, fn }); return noop; },
      inject(ns, cb) { rec.injects.push({ names: [...ns], cb }); return noop; },
    };
    rootRec.scope = rec;
    try {
      const d = hit.cb(fakeCtx(base, reader(hit.names)));
      if (typeof d === "function") rec.cleanups.push(d);
      same(`${names} nested injects`, rec.injects.map((i) => i.names.join("+")), want.nested);
      for (const n of rec.injects) {
        const dn = n.cb(fakeCtx(base, reader(n.names)));
        if (typeof dn === "function") rec.cleanups.push(dn);
      }
      same(`${names} routes`, rec.routes.map((r) => `${r.kind} ${r.path}`), want.routes);
      same(`${names} contexts`, rec.contexts.map((c) => c.name), want.contexts);
      same(`${names} listeners`, rec.listeners.map((l) => l.event), want.events);
    } catch (e) {
      runCleanups(rec.cleanups);
      throw e;
    } finally {
      rootRec.scope = null;
    }
    return rec;
  },
  release(rec) {
    runCleanups(rec.cleanups);
  },
});

module.exports = { root, sub, load, closeLogin };
