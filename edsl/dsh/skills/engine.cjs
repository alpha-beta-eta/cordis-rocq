"use strict";
// @michengai/dsh-skills-manager 的资源:业务逻辑原样取自发布包 @michengai/dsh-skills-manager@1.5.0 (Apache-2.0),不复制、
// 不改动。生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.42。
//
// 原插件的 apply(ctx) 在一个 fiber 里 (inject connection、skills、tools、sessions):建技能仓库的管理器,在 skills 的全局层
// 登记一个外部技能 provider,在每个 agent 自己的 skills 上各登记一个 (agent/created、agent/disposed 两个监听器,装上时按
// ctx.get('agents') 补登记已有的),登记工具 create_skill 与它的 tools/pre-execute 守卫 (要用户确认),在一个 effect 里
// 经 connection.fetch 登记 48 条路由,另有 agent-preset/selected 监听器清缓存。闭包在调用期读 sessions、workspaceRegistry、
// agentPresets、sandboxPolicy、sessionProjections (ctx.get),写技能后 ctx.emit('commands/change') 与
// ctx.emit('agent-preset/selected', …) 通知聊天侧刷新。所有闭包共享同一个管理器与写队列,所以 apply 只跑一次:
//
//   root   在只记录的假 ctx 上运行 apply:工具、路由、全局 provider、监听器只记下,由程序经端口登记 (工具连同守卫、
//          全局 provider、路由各在一个子 fiber 里);ctx.effect 当场运行,清理记下来,释放时逆序运行。每个 agent 上的
//          provider 由原插件在 effect 里直接登记到 agent.ctx.skills 上 (那是 agent 的作用域,不是这个插件的服务),
//          随 root 的释放撤销。agents 是那个 effect 当时读的,所以是 root 的 (可选) 依赖。
//   part   live 子 fiber 读到的服务放进 root 的假 ctx,供闭包在调用期读;events 端口读到的发射器经它交给 ctx.emit。
//          用 #:late 写的那一版 (../../racket/parts/late-dsh.rkt) 不用它:root 直接拿到各服务的调用期引用与发射器。
//
// ctx.baseUrl (原插件找宿主自带技能目录的退路之一) 在宿主上是 profile 的目录;这里取原插件所在 profile 的目录,
// 找不到原插件的安装位置 (测试用 SM_ORIG) 时为 undefined。
//
// 记下的工具名、监听的事件、路由路径、provider 个数必须与程序声明的清单逐项相同,记下的定义只能有端口收的字段,否则
// 获取失败,以免原插件换了版本而程序还按旧清单登记 (工具定义与原插件逐字段相同,由 test/skills.mjs 核对)。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function profileDir() {
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  return path.join(dshHome, "profiles", "web");
}
function original() {
  if (env.SM_ORIG) return { file: env.SM_ORIG, baseUrl: undefined };
  const installed = path.join(profileDir(), "node_modules", "@michengai", "dsh-skills-manager", "lib", "index.js");
  if (fs.existsSync(installed)) return { file: fs.realpathSync(installed), baseUrl: pathToFileURL(profileDir()).href + "/" };
  const file = path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "michengai__dsh-skills-manager", "1.5.0", "package", "lib", "index.js");
  return { file, baseUrl: undefined };
}

const noop = () => {};
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`skills-manager ${what} differ from the program: got ${got.join(" ")}`);
}
function runCleanups(cleanups) {
  for (const d of cleanups.splice(0).reverse()) { try { d(); } catch (_) {} }
}
function onlyFields(what, obj, allowed) {
  const extra = Object.keys(obj).filter((k) => !allowed.includes(k));
  if (extra.length) throw new Error(`skills-manager ${what} has fields the program does not put: ${extra.join(" ")}`);
}
const TOOL_FIELDS = Object.freeze(["name", "description", "parameters", "output", "execute", "presentCall"]);
const OUTPUT_FIELDS = Object.freeze(["schema", "render"]);
const ROUTE_FIELDS = Object.freeze(["path", "methods", "requestBody", "fetch"]);
// live 子 fiber 放进假 ctx 的服务 (events 是发射器)
const LIVE = Object.freeze(["sessions", "workspaceRegistry", "agentPresets", "sandboxPolicy", "sessionProjections", "events"]);

let loading = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
let where = null; // payload-lint-allow module-state: 原插件的位置, 与上面的 promise 同寿
function load() {
  where ??= original();
  loading ??= import(pathToFileURL(where.file).href); // payload-lint-allow dynamic: 原插件的代码, lint 看不到; 它的效应由所在资源的释放兜底
  loading.catch(() => { loading = null; });
  return loading;
}

const root = Object.freeze({
  // want:程序声明的工具名、监听的事件、路由路径、全局 provider 个数;deps:(可选的) agents;late 与 emitter:LIVE 里各服务的
  // 调用期引用、外层读到的发射器 (用 #:late 写的那一版),没有给时由 part 放进 rec.live
  async acquire(want, deps, late = null, emitter = null) {
    const mod = await load();
    const rec = { tools: [], routes: [], providers: [], listeners: [], cleanups: [], live: {}, warnings: [] };
    const services = {
      tools: Object.freeze({ register(def) { rec.tools.push(def); return noop; } }),
      connection: Object.freeze({ fetch: Object.freeze({ register(route) { rec.routes.push(route); return noop; } }) }),
      skills: Object.freeze({ registerProvider(p) { rec.providers.push(p); return noop; } }),
    };
    const lookup = (name) => {
      if (name in services) return services[name];
      if (name === "agents") return deps.agents ?? undefined;
      if (name !== "events" && LIVE.includes(name)) return late ? late[name].get() : rec.live[name];
      throw new Error(`skills-manager: the original reads ${name}, which the program does not declare`);
    };
    const base = {
      get: lookup,
      baseUrl: where.baseUrl,
      logger: Object.freeze({
        debug: noop,
        info: (...a) => console.info("[skills-manager]", ...a),
        warn: (...a) => { rec.warnings.push(a.map(String).join(" ")); },
        error: (...a) => console.error("[skills-manager]", ...a),
      }),
      on(event, fn) { rec.listeners.push({ event, fn }); return noop; },
      // 发事件经 live 子 fiber 读到的发射器;它不在时 (live 停下) 什么也不发,与原插件的 try/catch 一样不报错。
      // 外层读到的发射器在卸载后调用即抛错,也由那个 try/catch 接住
      emit(name, ...args) { const e = emitter ?? rec.live.events; return e ? e.emit(name, ...args) : undefined; },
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
      mod.apply(ctx, undefined);
      same("tools", rec.tools.map((d) => d.name), want.tools);
      same("listeners", rec.listeners.map((l) => l.event), want.events);
      same("routes", rec.routes.map((r) => r.path), want.routes);
      if (rec.providers.length !== want.providers) throw new Error(`skills-manager registers ${rec.providers.length} global providers, the program puts ${want.providers}`);
      for (const d of rec.tools) {
        onlyFields(`tool ${d.name}`, d, TOOL_FIELDS);
        onlyFields(`tool ${d.name} output`, d.output, OUTPUT_FIELDS);
      }
      for (const r of rec.routes) onlyFields(`route ${r.path}`, r, ROUTE_FIELDS);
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
    if (names.some((n) => !LIVE.includes(n))) throw new Error(`skills-manager: unexpected services ${names.join(" ")}`);
    if (names.some((n) => n in rootRec.live)) throw new Error(`skills-manager: ${names.join(" ")} already held by another part`);
    for (const n of names) rootRec.live[n] = services[n] ?? undefined;
    return { rootRec, names };
  },
  release(rec) {
    for (const n of rec.names) delete rec.rootRec.live[n];
  },
});

module.exports = { root, part, load };
