"use strict";
// dsh-fork.js — fork 线上的 dsh 宿主剖面 (edsl/FREER.md 33.8)。只给裸的 fork 核心 (代际 fork-rc16) 用: check.sh 的 fork 段不起真实
// 宿主, 在 fork 核心上直接跑宿主改写的测试。基于 fork 的真实 dsh 走兼容包 (代际 dsh-on-fork, edsl/FREER.md 37), 4.2 的那一面由兼容包
// 补, 不用这里的 dshCompat 与 useDshProfile。plugEntry 与 unvolatile 另被 test/gen.mjs 借用: plugEntry 在整个 rc.16 一代 (上游与 fork)
// 上模拟 loader 的条目, unvolatile 两代都用。
// 第三方 dsh 插件照 dsh 带的 Cordis 4.2.1 写, 默认能用的东西,
// 在 rc.16 一代 (fork 的核心) 上要宿主补。这里只经 fork 的公开接口 (服务表的 accessor) 补, 不改核心, 也不碰内部。
// 补了什么、为什么 (每项写明哪个插件用到):
//   logger   dsh 一代的 ctx.logger 是上下文自带的属性 (vendor/cordis/src/context.ts), 不用 inject; rc.16 的日志是服务 std:logger,
//            要 inject。dsh-prime-memory 等在 apply 里直接调 ctx.logger(name).warn(...)。这里给一个同形的门面: ctx.logger(name)
//            交出 { error, warn, info, debug }, ctx.logger.error(...) 等直接写; 输出交给 sink (默认 console)
// 另外, 剖面的调度是 patient (useDshProfile): fiber 等别的 fiber 都不在加载、卸载时才开始加载, 同 rt.js 的默认调度。dsh 4.2.1 里
// 同步的插件装上即 ACTIVE, 先装的提供者总在依赖者开始加载之前就绪; rc.16 一代的加载是排程的, 不等的话依赖者可能在可选依赖
// 就绪之前开始, 随后视图一变整个重载 (edsl-context 的外层就这样多加载一次, 登记两遍投影)
const { cordisProfile, usePatient } = require("./cordis.js");

const TYPES = ["error", "warn", "info", "debug"];
let sink = (name, type, args) => { (console[type] ?? console.log)(`[${name}]`, ...args); };
function useSink(f) { const prev = sink; sink = f; return () => { sink = prev; }; }

function makeLogger(name) {
  const l = { name };
  for (const t of TYPES) l[t] = (...args) => sink(name, t, args);
  return l;
}

function dshCompat(root) {
  const { Context } = require(cordisProfile().entry);
  const services = root[Context.services];
  services.accessor("logger", {
    get() {
      const svc = (name = "app") => makeLogger(name);
      for (const t of TYPES) svc[t] = (...args) => sink("app", t, args);
      return svc;
    },
  });
  // 排查: DSH_TRACE_GET=名字 时, 没声明就读这个属性的调用栈写到 stderr (rc.16 抛的访问错误不带调用者的栈)
  const traced = process.env.DSH_TRACE_GET;
  if (traced) services.on("get", (ctx, name, error, next) => {
    if (name === traced) process.stderr.write(`[DSH_TRACE_GET ${name}] on the context of ${ctx.fiber?.runtime?.name ?? ctx.fiber?.name ?? "?"}: ${(() => { const l = Error.stackTraceLimit; Error.stackTraceLimit = 50; const st = new Error(`limit was ${l}`).stack; Error.stackTraceLimit = l; return st; })()}\n`);
    return next();
  });
  return root;
}

// 配置里的 Volatile 引用都换成 null: 比较"volatile 以外的字段变没变" (dsh loader 的 equalExceptVolatile 在没有 Schemastery 时的近似)
const VOLATILE_WRITE = Symbol.for("cosmokit.volatile.write");
function unvolatile(o) {
  if (o && typeof o === "object" && typeof o[VOLATILE_WRITE] === "function") return null;
  if (Array.isArray(o)) return o.map(unvolatile);
  if (o && typeof o === "object") return Object.fromEntries(Object.entries(o).map(([k, x]) => [k, unvolatile(x)]));
  return o;
}

// 条目 (loader 的一项): 装插件并交回 { fiber, commit(patch) }。commit 照 dsh 的 loader (vendor/loader/src/config/entry.ts 的
// _commitVolatile) 提交: 新配置里只有 volatile 字段变了时不重启, 新值写进执行拿着的那些 Volatile 引用 (updateVolatile), 再只给
// 条目自己的 fiber 发 loader/volatile-update (带变了的路径); 别的字段也变了就是普通更新, 重启。
// rc.16 一代经 fiber 的公开接口做: fiber.update 交新配置, fiber 的 update 级联里决定就地 (不调 next) 还是重启 (next)。
// 执行拿着的校验后配置核心不公开, 由 fiber 选项 config (包住校验) 记下第一次的; 就地提交时把被接受的新配置里的 Volatile 槽换成
// 执行拿着的那些引用, 于是之后因依赖变化重启时, 执行拿到的仍是同一批引用。onCommit 经 fiber 选项 commit 收到被接受的原始配置,
// 只报插件自己的写 (如 EDSL 的数据写), 不报条目自己经 commit 交的 (同 dsh: loader 改 volatile 字段不发 internal/commit)
function plugEntry(root, plugin, config, { onCommit } = {}) {
  const { deepEqual, updateVolatile, volatileEntries } = require("@deepseek-ai/cosmokit");
  let live = null; // 执行拿着的校验后配置
  let own = null; // 条目自己最近交的配置
  const fiber = root.plugin(plugin, config, {
    config(raw, validate) {
      const v = validate(raw);
      const keep = (x) => { if (live === null) live = x; return x; };
      return v && typeof v.then === "function" ? v.then(keep) : keep(v);
    },
    commit: onCommit ? (raw) => { if (raw !== own) onCommit(raw); } : undefined,
  });
  const get = (o, path) => path.reduce((x, k) => x?.[k], o);
  const onUpdate = (next, restart) => {
    const refs = live ? volatileEntries(live) : [];
    if (!refs.length || !deepEqual(unvolatile(live), unvolatile(next), true)) { live = next; return restart(); }
    const paths = [];
    for (const { path, ref } of refs) {
      const source = get(next, path);
      if (!deepEqual(ref.get(), source.get(), true)) { updateVolatile(ref, source); paths.push(path); }
      const parent = get(next, path.slice(0, -1));
      parent[path.at(-1)] = ref;
    }
    live = next;
    if (!paths.length) return;
    const { Context } = require(cordisProfile().entry);
    const self = Object.create(fiber.ctx);
    self[Context.filter] = (owner) => owner.fiber === fiber;
    fiber.ctx.emit(self, "loader/volatile-update", paths);
  };
  // update 的监听器随执行卸载而去 (Fiber.Events.update 的文档), 所以每次进入 LOADING (新的执行) 时重新登记
  const { FiberState } = require(cordisProfile().entry);
  // root.plugin 里第一次加载可能已经开始 (那次 LOADING 在这里的监听之前), 所以 fiber 已经活着就先登记一次 (还在等依赖时不活,
  // 不能登记, 等它进入 LOADING); 每次登记先撤掉上一次的, 不重复
  let off = null;
  const listen = () => { if (!fiber.isLive) return; off?.(); off = fiber.on("update", onUpdate); };
  root.on("internal/status", (f) => { if (f === fiber && f.state === FiberState.LOADING) listen(); });
  listen();
  const commit = (patch) => fiber.update(own = { ...fiber.config, ...patch });
  return { fiber, commit };
}

// 打开剖面的调度; 要在改写的插件 toCordis 之前调。交回还原函数
function useDshProfile() { return usePatient(true); }

module.exports = { dshCompat, useSink, useDshProfile, plugEntry, unvolatile };
