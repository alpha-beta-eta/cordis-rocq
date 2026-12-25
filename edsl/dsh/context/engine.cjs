"use strict";
// dsh-context 的资源:业务逻辑原样取自发布包 dsh-context@0.87.1 (Apache-2.0, bowenliang123),不复制、不改动。
// 生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.26。
//
// 原插件的 apply 在 root 上做的事:十几个 ctx.effect (缓存清扫、worker 池、详情影子、启动回填……),
// 6 个监听器 (另有一个元层的 internal/get),3 次 sessionProjections.register,18 次 ctx.inject:15 条 POST 路由
// (经 connection.fetch.register)、行压缩 (storageDomain)、回填的执行者、两个系统提示段。这些回调共享 apply 里
// 建的状态 (详情影子、回填句柄、价格表),所以 apply 只跑一次:
//
//   root    在只记录的假 root 上运行 apply:ctx.effect 当场运行,清理记下来,释放时逆序运行;监听器、inject 回调、
//           投影定义都只记下来,由程序经端口逐项登记 (inject 回调交给 part)。register 交回一个 promise,程序的
//           put 拿到宿主的句柄之后经 onHandle 兑现它 (原插件的 gate.retain 要 handle.stateOf)。
//   part    用宿主服务调用第 i 个 inject 回调 (它的 deps 必须是程序写的那一组):connection.fetch.register 与 systemPrompt.section
//           只记下来,ctx.effect 当场运行、清理在释放时运行,回调返回的函数 (回填执行者的 abort) 也是清理。
//           与 Cordis 的 inject 一样,服务换了实例、子 fiber 重载时回调再跑一遍。
//
// 原插件每个 inject 回调是一个 fiber,程序里也是每个回调一个子插件:撞名只坏那一条路由,与原插件的粒度相同。
//
// 记下的 (监听器、投影、各 inject 回调的 deps、路由、段) 必须与程序声明的清单逐项相同,否则获取失败,
// 以免原插件换了版本而程序还按旧清单登记。
//
// 与原插件不同的地方:
//   - 工具归因 (attribution) 不运行:原插件替换 tools 服务实例上的 register,并监听元层事件 internal/get
//     (审计 S3 ✗)。假 root 上 tools 读作缺席,归因的包装不装;投影 contextHeaders 里的工具来源只剩
//     MCP 与内置的判断,别的插件登记的工具算作未知来源。这是审计的升级路径 (1)"接受归因缺失"。
//   - 原插件在调用期 ctx.get 的服务 (S1 ✗) 在程序里是可选依赖,出现或消失时相应的 fiber 重载。
//     没声明的名字在这里读作缺席,并记进诊断 undeclared() ("root:名字" 或 "回调序号:名字",测试检查它为空)。
//   - 版本探测 (C2) 照旧在 apply 里做;兜底分支 (老宿主只登记 3 个兜底投影) 与程序的清单不同,获取失败,
//     而不是悄悄换一套登记。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function original() {
  if (env.CONTEXT_ORIG) return env.CONTEXT_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "dsh-context", "lib", "index.js");
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-context", "0.87.1", "package", "lib", "index.js");
}

const noop = () => {};
const logger = Object.freeze({
  debug: noop,
  info: (...a) => console.info("[dsh-context]", ...a),
  warn: (...a) => console.warn("[dsh-context]", ...a),
  error: (...a) => console.error("[dsh-context]", ...a),
});
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`dsh-context ${what} differ from the program: got ${got.join(" ")}`);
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
      if (real === null || real === undefined) return undefined;
      const v = real[prop];
      return typeof v === "function" ? v.bind(real) : v;
    },
  });
}
// 诊断:原插件读过、程序却没声明的服务名 (读作缺席)。测试检查它为空
const undeclared = new Set(); // payload-lint-allow module-state: 只记诊断, 不影响行为
// 假 ctx:先查 own (ctx 的方法与改过的服务),再查交进来的服务;都没有的名字读作缺席,记进 undeclared
function fakeCtx(own, services, where) {
  const lookup = (name) => {
    if (Object.prototype.hasOwnProperty.call(own.services, name)) return own.services[name];
    if (Object.prototype.hasOwnProperty.call(services, name)) return services[name] ?? undefined;
    undeclared.add(`${where}:${name}`);
    return undefined;
  };
  const base = {
    get: (name) => lookup(name),
    logger,
    fiber: Object.freeze({ name: "dsh-context", uid: 1, assertActive: noop }),
    ...own.methods,
  };
  return new Proxy(base, {
    get(t, p) {
      if (p in t) return t[p];
      if (typeof p === "symbol" || p === "then") return undefined;
      return lookup(p);
    },
  });
}
// 一个之后才兑现的 promise:投影句柄由程序的 put 经 onHandle 交回
function deferred() {
  let resolve;
  const promise = new Promise((r) => { resolve = r; });
  return { promise, resolve };
}

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

const root = Object.freeze({
  // services:root 的依赖 (sessionProjections 与调用期读的可选服务);want:程序声明的清单
  async acquire(services, want) {
    const mod = await load();
    const plugin = mod.apply ? mod : mod.default;
    const rec = {
      listeners: [], injects: [], cleanups: [], projections: new Map(), handles: new Map(), services,
    };
    const projections = recording(services.sessionProjections, {
      register(def) {
        if (rec.projections.has(def.key)) throw new Error(`dsh-context: projection ${def.key} registered twice`);
        rec.projections.set(def.key, def);
        const d = deferred();
        rec.handles.set(def.key, d);
        return d.promise;
      },
    });
    const ctx = fakeCtx({
      services: { sessionProjections: projections, tools: undefined },
      methods: {
        on(event, fn, opts) { rec.listeners.push({ event, fn, prepend: Boolean(opts?.prepend) }); return noop; },
        effect: effect(rec.cleanups),
        inject(deps, cb) {
          rec.injects.push({ group: (Array.isArray(deps) ? deps : Object.keys(deps)).join(","), cb });
          return noop;
        },
      },
    }, services, "root");
    const config = typeof plugin.Config === "function" ? plugin.Config({}) : {};
    try {
      plugin.apply(ctx, config);
      // 元层监听 internal/get 属于不运行的归因 (见文件头), 不登记
      const listeners = rec.listeners.filter((l) => l.event !== "internal/get");
      same("listeners", listeners.map((l) => l.event + (l.prepend ? " prepend" : "")), want.events);
      rec.listeners = listeners;
      same("projections", [...rec.projections.keys()], want.projections);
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

const part = Object.freeze({
  // index:第几个 inject 回调;group:它的依赖 (如 "connection,sessions");routes/sections:程序声明的路由与提示段
  acquire(rootRec, services, index, group, routes, sections) {
    const rec = { routes: new Map(), sections: new Map(), cleanups: [] };
    const own = {};
    if (services.connection) {
      own.connection = recording(services.connection, {
        fetch: recording(services.connection.fetch, {
          register(route) {
            if (rec.routes.has(route.path)) throw new Error(`dsh-context: duplicate route ${route.path}`);
            rec.routes.set(route.path, route);
            return noop;
          },
        }),
      });
    }
    if (services.systemPrompt) {
      own.systemPrompt = recording(services.systemPrompt, {
        section(def) {
          if (rec.sections.has(def.name)) throw new Error(`dsh-context: duplicate prompt section ${def.name}`);
          rec.sections.set(def.name, def);
          return noop;
        },
      });
    }
    const ctx = fakeCtx({
      services: own,
      methods: {
        effect: effect(rec.cleanups),
        on() { throw new Error("dsh-context: unexpected listener in an inject callback"); },
        inject() { throw new Error("dsh-context: unexpected nested inject"); },
      },
    }, services, `${index}`);
    try {
      const inj = rootRec.injects[index];
      if (!inj || inj.group !== group)
        throw new Error(`dsh-context: inject callback ${index} depends on ${inj?.group}, the program says ${group}`);
      const d = inj.cb(ctx);
      if (typeof d === "function") rec.cleanups.push(d);
      same("routes", [...rec.routes.keys()], routes);
      same("prompt sections", [...rec.sections.keys()], sections);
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

module.exports = { root, part, load, undeclared: () => [...undeclared] };
