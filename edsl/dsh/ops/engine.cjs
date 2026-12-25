"use strict";
// dsh-ops 的资源:业务逻辑原样取自发布包 dsh-ops@0.5.5 (Apache-2.0),不复制、不改动。
// 生命周期写在 ../../racket/dsh.rkt (OCaml 版 ../../ocaml/dsh_plugins.ml),见 edsl/PROTOTYPE.md 10.27。
//
// 原插件的 apply 是 async 的:root 上一个 ctx.effect (结果缓存的回收预算)、一次 inject(['agentPresets'])
// (ops-ptc 预设),然后依次 await host.plugin 挂六个子插件 (runtime-settings、五个 consumer;自定义预设、
// download-guard、panel、tui 默认不挂)。子插件的 apply 同步运行:consumer 加入模式表 (发 dsh-ops/modes)、
// 再 inject 若干回调。全部登记都在这些 inject 回调里:提示段、session/agent 上的监听器、元层的 internal/dispatch、
// 服务 opsSettings、typert 的描述、预设;每个 agent 的工具则挂在 agent.ctx.plugin 建的子 fiber 里 (见下)。
//
//   root    在只记录的假 ctx 上运行 apply 与 runtime-settings 的 apply:ctx.effect 当场运行,清理记下来,释放时逆序运行;
//           inject 回调按深度优先的次序记下来,由程序逐个交给 part。五个 consumer-<模式> 只记名字、不运行 (见 consumer)。
//   consumer 一个模式的 consumer (edsl/PROTOTYPE.md 10.53):程序的模式包装按自己经外部读取读到的那几节配置获取它,
//           它照原插件 index.js 算这个模式的 effective、调 applyResolvedMode;回调记在它自己的记录上,由这个模式的部件认领。
//   part    用宿主服务调用父 (root 或外层部件) 记下的一个 inject 回调 (async,等它完成):监听器、提示段、provide、typert、预设、
//           tools 的元层监听都只记下来,由程序经端口逐项登记;ctx.effect 当场运行,清理在释放时运行。
//
// 记下的 (inject 的次序与 deps、各回调的监听器、段、provide、typert、预设) 必须与程序声明的清单逐项相同,
// 否则获取失败,以免原插件换了版本或配置而程序还按旧清单登记。
//
// 与原插件不同的地方:
//   - dsh-ops/modes 是原插件自己的事件 (consumer 加入、退出模式表时发,各回调里的门监听它重算):只在 dsh-ops
//     内部收发,这里换成引擎里的一条总线,不经宿主。
//   - 元层监听 internal/dispatch (审计 S3 ✗;publication/changes.js 的 onToolChange,prepend + global,用
//     args 数组的同一性在几个监听者之间共享一次归因) 换成外层的一个公开的 tools/change 监听器 (prepend):
//     它把同一个 args 数组依次交给各回调记下的 dispatch 函数,形状与 internal/dispatch 相同。这是审计升级
//     路径 (1) 的前半"改听公开的 tools/change"。宿主 (0.2.2) 的 tools/change 不带载荷,归因本来就只靠插件自己的窗口。
//   - 图按平台生成 (edsl/PROTOTYPE.md 10.28):Windows 上 consumer 多出 Bash 一组 inject,会话 Bash 的回调里再 inject 三组
//     (嵌套部件,以外层部件为父,认领外层记下的清单)。部件按 (consumer, 依赖, 第几个) 认领回调,不按全局序号。
//   - 模式的开关 (edsl/PROTOTYPE.md 10.53):原插件的 apply 用整份配置一次挂五个 consumer,开关改一个 loader 就整条重挂。这里
//     每个模式一个 consumer 资源,由程序的模式包装按这个模式那一节与 global、discovery、other 获取,包装按开关决定 spawn
//     哪些部件。开关多出或少掉的回调与程序的分支不一致时:部件认领到的回调登记的东西不同即获取失败,没人认领的回调由
//     诊断 unclaimed() 报出。条目配置里别的 (只能写在 YAML 里的) 字段这里不读,按原插件的默认值。
//   - 每个 agent 由哪个模式覆盖 (edsl/PROTOTYPE.md 10.49):原插件的门 (presets/builtin.js 的 modeGate) 看 agent 的预设是不是
//     这个模式的预设 (consumer/identity.js 的 presetOf:agentPresets.composedPreset、会话投影、会话头)。这个判断
//     搬进了程序:外层的 each agent 成员读 agent 的条目 { preset },按模式获取资源 cover (本文件的 cover),在覆盖表
//     world.coverage 里登记 (模式, agent)。各 consumer 的 ctx 上的 agentPresets 换成覆盖表的视图:composedPreset 对
//     覆盖到的 agent 答这个模式的预设,别的答一个不属于任何模式的名字,所以门照原样算出的就是程序的判断。覆盖表变了
//     在总线上发 dsh-ops/modes,各回调的门 (gate.watch) 照原样重新协调。
//   - 每个 agent 的工具:原插件协调时对覆盖到的 agent 调 agent.ctx.plugin({inject:['tools']}) 建子 fiber、在里面
//     登记工具 (还有共享文件的租约、按 agent 的运行时、ownership 表)。这一层仍是载荷 (挂进别人的上下文还没有端口,
//     10.9);它的生命由 part 兜住:part 释放时运行原插件的清理 (stopped、逐个 detach、dispose 子 fiber)。挂与不挂
//     由程序决定,怎么挂由原插件做。
//   - ctx.root:原插件拿它当二十来张模块级 WeakMap 的键,并与真实的 agent 上下文比较 (registrar.js 的
//     owner.root === ctx.root),所以假 ctx 的 root 必须是真实的 Cordis 根。这里从声明了的 tools 服务上取
//     (服务的 ctx.root);载荷因此拿得到根,这是能力上的一个口子,写在这里。
//   - 原插件在调用期 ctx.get 的服务 (S1) 在程序里是可选依赖。没声明的名字读作缺席,记进诊断 undeclared()。
//     假 ctx 上 emit 别的事件、inject 回调结束之后才登记监听器、在假 ctx 上直接登记工具,都记进诊断 stray()。

const path = require("path");
const fs = require("fs");
const { pathToFileURL } = require("url");

// payload-lint-allow global: 只读环境变量定位原插件的发布包 (测试与宿主配置), 不写
const env = process.env;
function original() {
  if (env.OPS_ORIG) return env.OPS_ORIG;
  const dshHome = env.DSH_HOME ?? path.join(env.HOME ?? env.USERPROFILE ?? "", ".dsh");
  const installed = path.join(dshHome, "profiles", "web", "node_modules", "dsh-ops", "lib", "index.js");
  if (fs.existsSync(installed)) return fs.realpathSync(installed);
  return path.join(env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-ops", "0.5.5", "package", "lib", "index.js");
}

const noop = () => {};
const logger = Object.freeze({
  debug: noop,
  info: (...a) => console.info("[dsh-ops]", ...a),
  warn: (...a) => console.warn("[dsh-ops]", ...a),
  error: (...a) => console.error("[dsh-ops]", ...a),
});
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`dsh-ops ${what} differ from the program: got ${JSON.stringify(got)}`);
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
// 诊断 (测试检查它们为空)
const undeclared = new Set(); // payload-lint-allow module-state: 只记诊断, 不影响行为
const stray = new Set(); // payload-lint-allow module-state: 只记诊断, 不影响行为
const consumers = new Set(); // payload-lint-allow module-state: 活着的 consumer 记录, 只用于诊断 unclaimed()
// 一个之后才兑现的 promise
function deferred() {
  let resolve;
  const promise = new Promise((r) => { resolve = r; });
  return { promise, resolve };
}

const BUS = "dsh-ops/modes"; // 原插件自己的事件, 走引擎里的总线
const MODES = Object.freeze(["minimal", "standard", "ptc", "ops-ptc", "cordis"]); // 原插件的 MODE_IDS; 预设 id 与模式 id 相同 (MODE_PRESET)
const UNCOVERED = "edsl-ops:uncovered"; // 覆盖表视图对没覆盖的 agent 答的预设: 不是任何模式的预设

// 在总线上发一次 dsh-ops/modes (同 fakeCtx 的 emit)
function notify(world) {
  for (const { fn } of [...world.bus]) { try { fn(); } catch (e) { logger.warn(`${BUS} observer failed: ${String(e)}`); } }
}
// consumer-<模式> 的 ctx 上的 agentPresets: 覆盖表的视图 (见文件头); 别的成员交给真实服务
function coverageView(world, mode, real) {
  return recording(real, {
    composedPreset(agentCtx) {
      for (const agent of world.coverage.get(mode)) if (agent?.ctx === agentCtx) return mode;
      return UNCOVERED;
    },
  });
}
const DISPATCH = "internal/dispatch"; // 元层, 换成外层的 tools/change 监听器

// 一个节点 (root、子插件或 inject 回调) 的假 ctx。world 是这一次 root 获取的共享状态:总线、真实的根、
// 各 part 的 dispatch 函数。node 收集记录;open 为假之后再登记监听器即记进 stray。
function fakeCtx(world, node, own, services, where) {
  const lookup = (name) => {
    if (Object.prototype.hasOwnProperty.call(own, name)) return own[name];
    if (Object.prototype.hasOwnProperty.call(services, name)) return services[name] ?? undefined;
    undeclared.add(`${where}:${name}`);
    return undefined;
  };
  const fiber = Object.freeze({ name: `dsh-ops/${where}`, uid: world.uids++, assertActive: noop });
  const base = {
    get: (name) => lookup(name),
    logger,
    fiber,
    name: `dsh-ops/${where}`,
    get root() { return world.root; },
    on(event, fn, opts) {
      if (event === BUS) {
        const set = world.bus;
        const entry = { fn };
        set.add(entry);
        return () => { set.delete(entry); };
      }
      if (!node.open) { stray.add(`${where}:late listener ${event}`); return noop; }
      if (event === DISPATCH) node.dispatch.push(fn);
      else node.listeners.push({ event, fn, prepend: Boolean(opts?.prepend) });
      return noop;
    },
    emit(event, ...args) {
      if (event === BUS) {
        for (const { fn } of [...world.bus]) { try { fn(...args); } catch (e) { logger.warn(`${BUS} observer failed: ${String(e)}`); } }
        return;
      }
      stray.add(`${where}:emit ${event}`);
    },
    effect: effect(node.cleanups),
    inject(deps, cb) {
      if (!node.open) { stray.add(`${where}:late inject`); return noop; }
      // 部件 (inject 回调) 里的 inject 记在它自己的节点上,由以它为父的嵌套部件运行;root 与子插件的记在 world 上
      (node.injects ?? world.injects).push({ group: (Array.isArray(deps) ? deps : Object.keys(deps)).join(","), owner: where, cb });
      return noop;
    },
    plugin(p, config) {
      if (where !== "root") throw new Error(`dsh-ops: unexpected nested plugin in ${where}`);
      // 子插件:同步运行它的 apply (原插件 await 的就是这一次加载)
      const name = String(p.name ?? "anon").replace(/^dsh-ops\//, "");
      world.children.push(name);
      // consumer-<模式> 不在这里运行: 每个模式由程序的包装按自己那一节配置获取 consumer 资源 (edsl/PROTOTYPE.md 10.53)
      if (name.startsWith("consumer-")) return Promise.resolve();
      const child = { open: true, listeners: [], dispatch: [], cleanups: node.cleanups };
      const mode = name.startsWith("consumer-") ? name.slice("consumer-".length) : null;
      const services = mode === null ? world.childServices
        : { ...world.childServices, agentPresets: coverageView(world, mode, world.childServices.agentPresets) };
      const ctx = fakeCtx(world, child, {}, services, name);
      const apply = typeof p === "function" ? p : p.apply;
      return Promise.resolve(apply(ctx, config)).then(() => {
        child.open = false;
        if (child.listeners.length || child.dispatch.length) throw new Error(`dsh-ops: unexpected listener on ${name}`);
      });
    },
    provide(name, value) {
      if (!node.open || !node.provides) { stray.add(`${where}:provide ${name}`); return noop; }
      node.provides.push({ name, value });
      return noop;
    },
  };
  return new Proxy(base, {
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

const root = Object.freeze({
  // services:root 的依赖 (tools 只用来取真实的根;agentPresets、sessionProjections 是子插件的 ctx 在调用期读的,
  // 门 modeGate 用它们判断 agent 的预设);want:程序声明的清单 { children, injects }
  async acquire(services, want) {
    const mod = await load();
    const plugin = mod.apply ? mod : mod.default;
    // dsh 的 Cordis 自 rc.12 起根是符号键 (Symbol.for('cordis.root')); 在插件的 ctx 上经代理读 ctx.root 会因未 inject 抛错
    const toolsCtx = services.tools?.ctx;
    const realRoot = toolsCtx && (toolsCtx[Symbol.for("cordis.root")] ?? toolsCtx.root);
    if (!realRoot) throw new Error("dsh-ops: cannot find the Cordis root on the tools service");
    const { tools: _tools, ...childServices } = services;
    const world = {
      root: realRoot, bus: new Set(), dispatchers: new Set(), injects: [], children: [], uids: 1, childServices,
      coverage: new Map(MODES.map((m) => [m, new Set()])), // 模式 -> 覆盖到的 agent (cover 资源登记)
    };
    const rec = { world, cleanups: [] };
    const node = { open: true, listeners: [], dispatch: [], cleanups: rec.cleanups };
    const ctx = fakeCtx(world, node, {}, {}, "root");
    const validate = plugin.Config?.["~standard"]?.validate;
    const checked = validate ? validate({}) : { value: {} };
    if (checked.issues) throw new Error(`dsh-ops config: ${checked.issues.map((i) => i.message).join("; ")}`);
    try {
      await plugin.apply(ctx, checked.value);
      node.open = false;
      if (node.listeners.length || node.dispatch.length) throw new Error("dsh-ops: unexpected listener on the root");
      same("children", world.children, want.children);
      same("inject groups", world.injects.map((i) => `${i.owner}:${i.group}`), want.injects);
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

// 监听器的规范次序:按事件名排 (稳定),同一事件里保持登记的次序;程序按这个次序声明,载荷按 (事件, 序号) 取
function canonical(listeners) {
  const byEvent = new Map();
  for (const l of listeners) {
    if (!byEvent.has(l.event)) byEvent.set(l.event, []);
    byEvent.get(l.event).push(l);
  }
  return [...byEvent.keys()].sort().flatMap((e) => byEvent.get(e));
}

const part = Object.freeze({
  // parent:root 的记录,或嵌套时外层部件的记录;owner、group、k:父的 inject 清单里由 owner (子插件名,嵌套时
  // 不看) 以依赖 group 登记的第 k 个回调 (同一个部件在各平台上序号不同,这样认领它不用改);
  // want:{ events, sections, provides, typert, dispatch, injects } (injects:回调里再 inject 的依赖,可省,默认没有)
  async acquire(parent, services, owner, group, k, want) {
    const world = parent.world;
    const injects = parent.node ? parent.node.injects : world.injects;
    const where = parent.node ? `${parent.where}/${group}#${k}` : `${owner}:${group}#${k}`;
    const node = {
      open: true, listeners: [], dispatch: [], cleanups: [], provides: [],
      sections: [], typert: [], presets: [], tools: [], injects: [],
    };
    const rec = { node, world, where, sections: new Map(), presets: [] };
    const own = {};
    if (services.systemPrompt) {
      own.systemPrompt = recording(services.systemPrompt, {
        section(def) {
          if (!node.open) { stray.add(`${where}:late section ${def.name}`); return noop; }
          node.sections.push(def);
          return noop;
        },
      });
    }
    if (services.typert) {
      own.typert = recording(services.typert, {
        register(def) { node.typert.push(def); return noop; },
      });
    }
    if (services.agentPresets) {
      // register 在 inject 回调结束之后才异步调用 (先读宿主的补丁片段):定义经 deferred 交给程序的 put;
      // 宿主那边的 disposer 由端口持有,原插件拿到的 release 什么也不做
      const d = deferred();
      rec.preset = d.promise;
      own.agentPresets = recording(services.agentPresets, {
        register(def) { node.presets.push(def.id); d.resolve(def); return Promise.resolve(async () => {}); },
      });
    }
    if (services.tools) {
      own.tools = recording(services.tools, {
        register(def) { stray.add(`${where}:tools.register ${def?.name}`); return services.tools.register(def); },
      });
    }
    const ctx = fakeCtx(world, node, own, services, where);
    try {
      const inj = injects.filter((i) => i.group === group && (parent.node || i.owner === owner))[k];
      if (!inj) throw new Error(`dsh-ops: no inject callback ${where}`);
      // 从 consumer 认领的回调记在它那里 (诊断 unclaimed() 用); 嵌套部件的父是外层部件, 不记
      if (parent.claimed) {
        if (parent.claimed.has(inj)) throw new Error(`dsh-ops: inject callback ${where} is already claimed`);
        parent.claimed.add(inj);
        rec.claim = { from: parent, inj };
      }
      const d = await inj.cb(ctx);
      if (typeof d === "function") node.cleanups.push(d);
      node.open = false;
      rec.listeners = canonical(node.listeners);
      // 记下的清单;与程序不同时整份报出来 (换版本或平台时照它改程序)
      const got = {
        events: rec.listeners.map((l) => l.event + (l.prepend ? " prepend" : "")),
        // 段名带实例序号 (ownership.sectionName:同一族第 n 个登记的是 "名字:n",序号只增不减),程序写的是族名
        sections: node.sections.map((s) => String(s.name).replace(/:\d+$/, "")),
        provides: node.provides.map((p) => p.name),
        typert: node.typert.map((t) => `${t.package}/${t.face}`),
        dispatch: [String(node.dispatch.length)],
        injects: node.injects.map((i) => i.group),
      };
      const expect = { ...want, dispatch: [String(want.dispatch)], injects: want.injects ?? [] };
      for (const key of Object.keys(got)) {
        const g = got[key], w = expect[key];
        if (g.length !== w.length || g.some((x, i) => x !== w[i]))
          throw new Error(`dsh-ops ${where}: ${key} differ from the program; recorded ${JSON.stringify(got)}`);
      }
      for (const fn of node.dispatch) world.dispatchers.add(fn);
    } catch (e) {
      node.open = false;
      if (rec.claim) rec.claim.from.claimed.delete(rec.claim.inj);
      runCleanups(node.cleanups);
      throw e;
    }
    return rec;
  },
  release(rec) {
    for (const fn of rec.node.dispatch) rec.world.dispatchers.delete(fn);
    if (rec.claim) rec.claim.from.claimed.delete(rec.claim.inj);
    runCleanups(rec.node.cleanups);
  },
});

// consumer: 一个模式的 consumer 子插件 (edsl/PROTOTYPE.md 10.53)。原插件的 apply 对每个模式 host.plugin 一个
// consumer-<模式>, 用整份配置算出这个模式的 effective 再调 applyResolvedMode; 这里由程序的包装按模式获取,
// 参数只有这个模式那一节 (cfg)、global、discovery 与 other (各自经外部读取 pluginConfig 读到), 所以改了一个模式的
// 开关只有这个模式重新获取。effective 的算法是原插件 index.js 的那几行 (调它自己导出的函数, 不改写)。
// 回调 (inject) 记在这个记录上, 由部件按 (依赖, 第几个) 认领; 没被认领的由诊断 unclaimed() 报出。
let internals = null; // payload-lint-allow module-state: 缓存 import 的 promise, 与进程的 ESM 缓存同寿
function loadInternals() {
  const lib = path.dirname(original());
  const at = (f) => import(pathToFileURL(path.join(lib, f)).href); // payload-lint-allow dynamic: 原插件的模块, 同 load()
  internals ??= Promise.all([at("settings/merged.js"), at("presets/config.js"), at("presets/builtin.js"), at("settings/companion.js")])
    .then(([merged, config, builtin, companion]) => ({ merged, config, builtin, companion }));
  internals.catch(() => { internals = null; });
  return internals;
}
const consumer = Object.freeze({
  async acquire(engine, mode, cfg, shared, discovery, other) {
    if (!MODES.includes(mode)) throw new Error(`dsh-ops consumer: no mode ${mode}`);
    const world = engine?.world;
    if (!world) throw new Error("dsh-ops consumer: no engine");
    const { merged, config: modeConfig, builtin, companion } = await loadInternals();
    const raw = { global: shared ?? {}, [mode]: cfg ?? {}, discovery: discovery ?? {}, other: other ?? {} };
    const config = merged.resolveMergedConfig(raw);
    const state = config[mode];
    const linked = typeof config.other.raw?.pwsh7Link === "boolean" ? config.other.raw.pwsh7Link : companion.companionVersion({ sweep: false }) !== undefined;
    const effective = modeConfig.resolveModeConfig(merged.effectiveMode(state, config.global, linked), mode);
    const where = `consumer-${mode}`;
    const node = { open: true, listeners: [], dispatch: [], cleanups: [], injects: [] };
    const rec = { world, node, where, claimed: new Set(), mode };
    const services = { ...world.childServices, agentPresets: coverageView(world, mode, world.childServices.agentPresets) };
    const ctx = fakeCtx(world, node, {}, services, where);
    try {
      builtin.applyResolvedMode(ctx, effective, mode, {
        enabled: state.enabled,
        discovery: { ...config.discovery.config, enabled: config.discovery.enabled },
        dynamic: merged.dynamicForMode(state, config.global),
      });
      node.open = false;
      if (node.listeners.length || node.dispatch.length) throw new Error(`dsh-ops: unexpected listener on ${where}`);
    } catch (e) {
      node.open = false;
      runCleanups(node.cleanups);
      throw e;
    }
    consumers.add(rec);
    return rec;
  },
  release(rec) {
    consumers.delete(rec);
    runCleanups(rec.node.cleanups);
  },
});
// 活着的 consumer 里没有部件认领的回调 (程序的分支与原插件按配置挂的不一致时出现; 测试检查它为空)
function unclaimed() {
  const out = [];
  for (const rec of consumers) {
    const k = new Map();
    for (const i of rec.node.injects) {
      const n = k.get(i.group) ?? 0;
      k.set(i.group, n + 1);
      if (!rec.claimed.has(i)) out.push(`${rec.where}:${i.group}#${n}`);
    }
  }
  return out;
}

// cover: 外层 each agent 的成员按程序的判断获取 (edsl/PROTOTYPE.md 10.49)。engine 是 root 的记录, mode 是模式, agent 是
// 作用域实例 (宿主的 agent 对象)。获取即在覆盖表里登记 (模式, agent) 并通知各回调的门; 释放即撤下并通知。
// 同一个 (模式, agent) 只能由一个成员持有。
const cover = Object.freeze({
  acquire(engine, mode, agent) {
    const set = engine?.world?.coverage?.get(mode);
    if (!set) throw new Error(`dsh-ops cover: no mode ${mode}`);
    if (!agent || typeof agent !== "object") throw new Error("dsh-ops cover: not an agent");
    if (set.has(agent)) throw new Error(`dsh-ops cover: ${mode} already covers this agent`);
    set.add(agent);
    notify(engine.world);
    return { world: engine.world, set, agent };
  },
  release(rec) {
    rec.set.delete(rec.agent);
    notify(rec.world);
  },
});

module.exports = { root, part, cover, consumer, load, undeclared: () => [...undeclared], stray: () => [...stray], unclaimed };
