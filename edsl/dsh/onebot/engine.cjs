"use strict";
// dsh-onebot-qq 的资源:业务逻辑原样取自发布包 dsh-onebot-qq@0.11.0 (BSD-3-Clause),不复制、不改动。生命周期写在
// ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.43。
//
// 原插件的 apply(ctx, config) 在一个 fiber 里 (inject tools、systemPrompt、agents、sessions、agentDefaultModel、agentPresets、
// sessionPersistence、workspaceRegistry、commands、llm):建到 NapCat 的 OneBot 连接 (正向 WS 或反向监听)、媒体库、
// 转写器与聊天桥,在一个 effect 里启动桥 (经 ctx.on 监听 session/event、session/flush,按映射文件恢复各聊天的会话) 与
// 连接,卸载时逆序停下 (桥停下时撤销它建的 agent)。每个 QQ 聊天一个 agent,经 agents.create/resume 建,平台提示词与
// qq_* 工具登记在 agent 自己的作用域上。桥把构造时拿到的服务存下,在调用期才用;loader、userQuestions、sessionTitle
// 经 ctx.get 在调用期读。tools 与 systemPrompt 在插件层没有用到 (agent 作用域自己有)。
//
//   root   在只记录的假 ctx 上运行 apply 一次,当场运行它的 effect (桥与连接启动),清理在释放时运行。桥存下的 agent 与会话
//          映射属于 agents 与 sessions,启动时的恢复还要用 agentPresets、sessionPersistence、workspaceRegistry 与 loader,
//          所以这些是 root 的依赖 (loader 可选)。两个监听器只记下,由程序经 events 端口登记。
//   part   live 子 fiber 读到的调用期服务 (commands、agentDefaultModel、llm,可选的 userQuestions、sessionTitle) 放进
//          root 的假 ctx。前三个在构造时就交给了桥,所以交的是转发对象:调用时取 live 当时的服务,不在即抛错。
//
// 配置是程序经 pluginConfig 端口读到的条目配置,用原插件的 Config 解析 (默认值与校验同原插件)。记下的监听事件必须与
// 程序声明的清单逐项相同,否则获取失败。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function original() {
  if (env.OB_ORIG) return env.OB_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "dsh-onebot-qq", "lib", "index.js");
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-onebot-qq", "0.11.0", "package", "lib", "index.js");
}

const noop = () => {};
// root 的依赖与 live 交来的服务;CAPTURED 是桥在构造时存下的 (交转发对象)
const ROOT = Object.freeze(["agents", "sessions", "agentPresets", "sessionPersistence", "workspaceRegistry", "loader"]);
const LIVE = Object.freeze(["commands", "agentDefaultModel", "llm", "userQuestions", "sessionTitle"]);
const CAPTURED = Object.freeze(["commands", "agentDefaultModel", "llm"]);

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function load() {
  loading ??= import(pathToFileURL(original()).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`onebot-qq ${what} differ from the program: got ${got.join(" ")}`);
}
async function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) { try { await d(); } catch (_) {} }
}
// 桥构造时存下的服务:调用时取 live 当时交来的那个
function forward(rec, name) {
  return new Proxy(Object.freeze({}), {
    get(_, p) {
      if (typeof p === "symbol" || p === "then") return undefined;
      const s = rec.live[name];
      if (s == null) throw new Error(`onebot-qq: ${name} is not available (its live part is not running)`);
      const v = s[p];
      return typeof v === "function" ? v.bind(s) : v;
    },
  });
}

const root = Object.freeze({
  // want:程序声明的监听事件;deps:条目配置与 ROOT 里的服务 (loader 不在时为 null);late:LIVE 里各服务的调用期引用
  // (用 #:late 写的那一版,racket/parts/late-dsh.rkt),没有给时由 part 放进 rec.live
  async acquire(want, deps, late = null) {
    const mod = await load();
    const rec = { listeners: [], effects: [], cleanups: [], live: {} };
    const proxies = Object.fromEntries(CAPTURED.map((n) => [n, late ? late[n].forward() : forward(rec, n)]));
    const lookup = (name) => {
      if (name in proxies) return proxies[name];
      if (LIVE.includes(name)) return late ? late[name].get() : rec.live[name];
      if (ROOT.includes(name)) return deps[name] ?? undefined;
      throw new Error(`onebot-qq: the original reads ${name}, which the program does not declare`);
    };
    const base = {
      get: lookup,
      on(event, fn) { rec.listeners.push({ event, fn }); return noop; },
      effect(f) { rec.effects.push(f); return noop; },
    };
    const ctx = new Proxy(base, {
      get(t, p) {
        if (p in t) return t[p];
        if (typeof p === "symbol" || p === "then") return undefined;
        return lookup(p);
      },
    });
    const config = mod.Config(deps.config ?? {});
    mod.apply(ctx, config);
    if (rec.effects.length !== 1) throw new Error(`onebot-qq: apply made ${rec.effects.length} effects, expected 1`);
    try {
      const d = await rec.effects[0]();
      if (typeof d === "function") rec.cleanups.push(d);
      same("listeners", rec.listeners.map((l) => l.event), want.events);
    } catch (e) {
      await runCleanups(rec.cleanups);
      throw e;
    }
    return rec;
  },
  async release(rec) {
    await runCleanups(rec.cleanups);
    rec.live = {};
  },
});

const part = Object.freeze({
  // services:live 子 fiber 读到的服务 (缺席的可选依赖为 null)
  acquire(rootRec, services) {
    const names = Object.keys(services);
    if (names.some((n) => !LIVE.includes(n))) throw new Error(`onebot-qq: unexpected services ${names.join(" ")}`);
    if (names.some((n) => n in rootRec.live)) throw new Error(`onebot-qq: ${names.join(" ")} already held by another part`);
    for (const n of names) rootRec.live[n] = services[n] ?? undefined;
    return { rootRec, names };
  },
  release(rec) {
    for (const n of rec.names) delete rec.rootRec.live[n];
  },
});

module.exports = { root, part, load };
