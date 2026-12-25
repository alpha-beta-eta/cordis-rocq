"use strict";
// @tencent-connect/dsh-qqbot 的资源:业务逻辑原样取自发布包 @tencent-connect/dsh-qqbot@0.5.5 (lib/index.js),不复制、不改动。
// 生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.47。
//
// 原插件 im-qqbot 的 apply(ctx, config) 在一个 fiber 里 (只 inject agents):凭据在配置或环境变量里时,先用 ctx.inject 回调接
// webServer (绑定页的五条路由),再 bootstrapGateway:建会话管理器 (根 ctx 上听 system-prompt/assemble) 与 QQ Bot SDK,根 ctx
// 上听 session/event、agent/assistant-stream (global)、approval/request (global、prepend),一个 effect 定期清理富媒体,另一个
// effect 启动 bot、卸载时关掉所有会话与 bot;工具 qqbot_send_file 与 (开了 vision 时) qqbot_describe_image 经 ctx.get("tools")
// 直接登记。审计 (docs/audit/plugins/tencent-connect__dsh-qqbot.md) 记的缺陷:
//   - S3/R1/C3:问答通道把 userQuestions 服务实例的 ask 换成自己的 qqRoutedAsk,打上 __qqQuestionPatched 标记,从不还原。
//     卸载后补丁还在;重载后新实例因为标记在而跳过安装,旧闭包继续把 QQ 会话的提问交给已经 dispose 的旧会话管理器。
//   - S1/C2:tools、llm、attachments、userQuestions、agentPresets、sessionPersistence、compaction 都不声明,ctx.get 取,
//     登记什么取决于 apply 那一刻这些服务在不在。
//
//   root     在只记录的假 ctx 上跑一次 apply。凭据由程序经外部读取 (配置与环境变量) 交来,按原插件 resolveEnv 的规则选定后
//            写进交给 apply 的配置 (原插件不再自己读环境变量);没有凭据时获取失败:改写不跑扫码绑定 (它改写 profile 的
//            cordis.patch.yml,是编排者的事)。监听器、inject 回调、工具定义只记下 (由子 fiber 登记),effect 当场运行、清理
//            记下来。ctx.get:apply 期间 tools 交一个只记录 register 的替身 (get 转给当时的 tools),userQuestions 交一个
//            替身 (原插件把替身的 ask 换掉,改写拿到 qqRoutedAsk,经 user-questions/request 的应答者调用,真服务不被改动),
//            llm、attachments 交转发者 (调用期转给 describe-image 子 fiber 读到的服务),agentPresets 交转发者;apply 之后
//            按名字交 services 子 fiber 读到的服务 (没有时 undefined,与宿主上服务缺席相同)。
//   sub      routes 子 fiber 在自己的视图里重放 webServer 回调:webServer 只记录,回调里的 effect 当场运行、清理记下。
//   vision   describe-image 子 fiber 读到的 llm、attachments,交给 root 的转发者。
//   services services 子 fiber 可选读到的 tools、llm、agentPresets、sessionPersistence、compaction,交给 root 的 ctx.get。
//
// 记下的监听事件、inject 的服务组、路由路径必须与程序声明的清单逐项相同,工具名必须在清单里,否则获取失败,以免原插件换了
// 版本而程序还按旧清单登记。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的安装 (测试与宿主配置), 不写
const env = process.env;
const PKG = Object.freeze(["node_modules", "@tencent-connect", "dsh-qqbot", "lib", "index.js"]);
function original() {
  if (env.QQBOT_ORIG) return env.QQBOT_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", ...PKG);
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.HOME ?? "", ".cache", "cordis-check", "qqbot-orig", ...PKG);
}

const noop = () => {};
const PASS = Symbol("dsh-qqbot: not a QQ session");
const LATE = Object.freeze(["tools", "llm", "agentPresets", "sessionPersistence", "compaction"]);
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`dsh-qqbot ${what} differ from the program: got ${got.join(" ")}`);
}
function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) {
    try { Promise.resolve(d()).catch(noop); } catch (_) {}
  }
}
function logger() {
  return Object.freeze({
    debug: noop,
    info: (...a) => console.info("[dsh-qqbot]", ...a),
    warn: (...a) => console.warn("[dsh-qqbot]", ...a),
    error: (...a) => console.error("[dsh-qqbot]", ...a),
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
// 转发者:方法在调用期转给 held() 当时交出的服务,没有时抛错 (原插件的调用点都接住错误)
function forwarder(name, held) {
  return new Proxy(Object.freeze({}), {
    get(_, p) {
      if (typeof p === "symbol" || p === "then") return undefined;
      return (...a) => {
        const s = held();
        if (s == null) throw new Error(`dsh-qqbot: ${name} is not there`);
        return s[p](...a);
      };
    },
  });
}
// 原插件 resolveEnv 的规则:配置里是真值、不是 __FROM_ENV__、不以 process.env 开头时用配置,否则用环境变量
function pick(v, fromEnv) {
  if (typeof v === "string" && v && v !== "__FROM_ENV__" && !v.startsWith("process.env")) return v;
  return fromEnv ?? "";
}

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

const root = Object.freeze({
  // want:程序声明的监听事件、inject 的服务组与工具名;deps:agents、条目配置的拷贝与两个环境变量的值
  async acquire(want, deps) {
    const mod = await load();
    const appId = pick(deps.config?.appId, deps.envAppId);
    const appSecret = pick(deps.config?.appSecret, deps.envAppSecret);
    if (!appId || !appSecret) throw new Error("dsh-qqbot: no credentials (the rewrite does not run the scan-to-bind flow)");
    const config = mod.Config({ ...deps.config, appId, appSecret });
    const rec = { listeners: [], injects: [], tools: [], cleanups: [], slots: {}, vision: null, applying: true, closed: false, ask: null };
    const late = (what) => {
      if (!rec.closed) console.warn(`[dsh-qqbot] ignored a late ${what} from the original`);
      return noop;
    };
    const toolsStandIn = Object.freeze({
      register(def) {
        if (!rec.applying) return late(`tool ${def?.name}`);
        rec.tools.push(def);
        return noop;
      },
      get: (...a) => rec.slots.tools?.get?.(...a),
    });
    const questions = { ask: () => PASS };
    const lookup = (name) => {
      if (rec.applying) {
        if (name === "tools") return toolsStandIn;
        if (name === "userQuestions") return questions;
        if (name === "llm" || name === "attachments") return forwarder(name, () => rec.vision?.[name]);
        if (name === "agentPresets") return forwarder(name, () => rec.slots.agentPresets);
      }
      if (LATE.includes(name)) return rec.slots[name] ?? undefined;
      throw new Error(`dsh-qqbot: the original reads ${name}, which the program does not declare`);
    };
    const ctx = fakeCtx({
      agents: deps.agents,
      logger: logger(),
      effect(f) {
        if (!rec.applying) return late("effect");
        const d = f();
        if (typeof d === "function") rec.cleanups.push(d);
        return noop;
      },
      inject(names, cb) {
        if (!rec.applying) return late(`inject ${names}`);
        rec.injects.push({ names: [...names], cb });
        return noop;
      },
      on(event, fn, opts) {
        if (!rec.applying) return late(`listener on ${event}`);
        rec.listeners.push({ event, fn, opts: opts ?? {} });
        return noop;
      },
    }, lookup);
    try {
      await mod.apply(ctx, config);
      rec.applying = false;
      same("listeners", rec.listeners.map((l) => l.event), want.events);
      same("injects", rec.injects.map((i) => i.names.join("+")), want.injects);
      for (const d of rec.tools) if (!want.tools.includes(d?.name)) throw new Error(`dsh-qqbot: unexpected tool ${d?.name}`);
      if (questions.ask.name !== "qqRoutedAsk") throw new Error("dsh-qqbot: the original did not install its question channel");
      rec.ask = questions.ask;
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

const sub = Object.freeze({
  // names 与 index:原插件 inject 的服务组与它在同名组里的序号;want:程序声明的路由
  acquire(rootRec, names, index, want) {
    const hit = rootRec.injects.filter((i) => i.names.join("+") === names)[index];
    if (!hit) throw new Error(`dsh-qqbot: the original has no inject ${names} #${index}`);
    const rec = { routes: [], cleanups: [] };
    const webServer = Object.freeze({ register(route) { rec.routes.push(route); return noop; } });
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
        if (name === "webServer") return webServer;
        throw new Error(`dsh-qqbot: the ${names} callback reads ${name}`);
      }));
      if (typeof d === "function") rec.cleanups.push(d);
      same(`${names} routes`, rec.routes.map((r) => `${r.kind} ${r.path}`), want.routes);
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

// 子 fiber 读到的服务交给 root:释放时只撤自己交的那一份
function holder(field, empty) {
  return Object.freeze({
    acquire(rootRec, services) {
      const held = Object.freeze({ ...services });
      rootRec[field] = held;
      return { rootRec, held };
    },
    release({ rootRec, held }) {
      if (rootRec[field] === held) rootRec[field] = empty();
    },
  });
}

module.exports = { root, sub, vision: holder("vision", () => null), services: holder("slots", () => ({})), load, original, PASS };
