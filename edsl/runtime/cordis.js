"use strict";
// cordis.js — 把 EDSL 生成的插件放到真实的 Cordis 上运行(适配层)。
//
// 生成的插件与 rt.js 用同一种形状:{ name, inject, optional, provide, body },body 是交出指令 I.* 的生成器。
// toCordis(plugin) 把它变成 Cordis 插件 { name, inject, apply },不引用 Cordis 本身,只用 apply 收到的 ctx。
//
// 支持两代 Cordis(edsl/EDSL.md 第 28、29 节):dsh 带的 4.2.1,与 rc.16 一代(上游 rc.16 和 fork 的 rc.16+fork)。
// 碰 Cordis 内部的几处都经按代际的内核 K() 走,下面写的是两代共同的做法,括号里注明各代的内部。
//
// Cordis 与演算的差别(edsl/EDSL.md 第 2 节)在这里这样处理:
//
//   - 撤销按 LIFO 串行。Cordis 卸载 fiber 时用 Promise.all 并发执行 fiber 上登记的 disposer(差异 e)。
//     所以 apply 交出的第一项是唯一的 fiber 级 disposer,它按逆序逐项 await 适配层自己维护的撤销栈 acc。
//     ctx.provide、ctx.plugin、ctx.on 会把自己的 disposer 登记到 fiber 上,适配层立即把它摘下(detach),
//     改放进 acc。这是适配层碰 Cordis 内部的第一处(dsh 一代删 fiber._disposables 的项,rc.16 一代用 fiber.leak)。
//   - 每个操作是一个原子步。apply 返回 async 生成器,每执行一条指令就交出一次;Cordis 在两次迭代之间
//     检查 epoch,target 变了就停下(放弃加载),已登记的撤销照常执行。
//   - 守卫。Cordis 卸载提供者之前先等全部依赖者卸载(fiber.ts 的 _unload),与演算的 held 相同。
//   - 失败按视图记录(errors/ViewFail.v)。Cordis 里失败的 fiber 只能经 update()、restart() 恢复,依赖换了实例也不重跑。
//     演算的 VClear 是:失败只对它所在的视图有效,target 不再是失败时的视图(某个依赖换了提供者、消失)就清除失败,
//     之后照常加载。这是适配层碰 Cordis 内部的第二处,两代做法不同:
//     dsh 一代的 epoch(修订号 + 每个依赖实例的 uid)正是视图,适配层接住每个 fiber 的 _setEpoch:记下失败那次加载的
//     epoch,新 epoch 与它不同就清除 _error,再交给原来的 _setEpoch(新 epoch 非空即重新加载;为空则停在 PENDING,
//     补发一次状态事件)。rc.16 一代的 epoch 只是个数,视图是 commit 的绑定 _committed;适配层接住 _advanceInactive,
//     失败的视图与暂存的绑定 _staged 不同就清除 _failure,再交给原来的推进。
//   - 只能访问声明过的键。读写都按插件声明的 inject/optional/provide 解析,未声明即失败。
//   - 可选依赖。Cordis 没有可选依赖。有可选依赖的插件变成一个外壳 fiber:它只 inject 必需依赖,
//     监视可选依赖的提供者是否 Active,按在场集 S spawn 内层 fiber(inject 必需依赖 ∪ S);S 变了就
//     dispose 内层,按新的 S 重新 spawn。这就是 Ext/Optional.v 的"在场集变化时一律重载",只是重载的
//     是内层 fiber,外壳本身一直 Active。
//
// 服务有两种:
//   - EDSL 自己的服务只有贡献模型一种形状(docs/extensions/OPLIB.md):键 k 的服务值是 Binding,冻结部分 F 加贡献
//     多重集 C,在 Cordis 中的服务名是 svc(k)。
//   - 宿主端口:键 k 对应宿主已有的服务(如 dsh 的 tools、webServer),由 definePort(host, k, port) 声明,
//     只对声明了 host 的插件生效(插件对象的 host 字段;没有 host 的插件,同名键仍是 EDSL 键)。put 落到宿主的
//     登记 API 上,登记返回的 disposer 收进撤销栈:宿主经调用者的 ctx.effect 登记的(owned)从 fiber 上
//     摘下,只返回裸 disposer 的(bare,如 webServer.register)本来就不归任何 fiber,收进来之后同样随
//     卸载、中途失败与放弃加载撤销。宿主拒绝登记(如重名)时抛错,即演算中被拒的操作,加载失败。
//     端口默认没有冻结部分,不能 read;声明了 read 的端口(宿主服务本身作为能力交给载荷,如 dsh 的
//     credentials)read 得到 read(service)。EDSL 插件不能 provide 端口键。
//     service 为 null 的端口是环境端口(如事件总线):不对应宿主服务,不进 Cordis 的 inject,总在场。
//   - 作用域(交集生命期,EXTENSIONS.md 第 3 节):宿主的作用域(如 dsh 的 agent)由 defineScope 声明。
//     带作用域的反应 I.on(ev, h, { name, of, ports }) 的子 fiber 是本 fiber 的子 fiber(本 fiber 卸载时随之
//     撤销),同时监视作用域实例(of(载荷))的结束,结束即 dispose 子 fiber。子 fiber 里 put 到作用域端口的,
//     落到作用域实例自己的上下文上(如 agent.ctx 的 tools.restrict)。演算还保证作用域实例在效应撤销之前
//     一项也不撤销(held);作用域实例不是 EDSL 的 fiber,Cordis 上做不到这一点,见 edsl/EDSL.md 10.9。
//     按实例集合挂子 fiber I.each({ name, ports }, h)(edsl/EDSL.md 10.34、10.44):作用域的每个现有实例一个成员,按电平,
//     插件之后才装、早已出现的实例也有。键作用域的实例是有可见提供者的 EDSL 键 `${name}#${i}`,成员 inject 它,实例不在时
//     停在 PENDING,不撤;宿主作用域的实例由宿主描述的 list 列出、appear 报告,实例结束即撤成员。
//     实例条目 I.entry()(edsl/EDSL.md 10.49):带作用域的子 fiber(each 的成员与 on 的作用域子 fiber)读所在实例的条目。
//     键作用域读条目键 svc(`${name}#${i}`) 的冻结部分,条目重新提供时 Cordis 重载子 fiber;宿主作用域读宿主描述的
//     entry(ctx, 实例) 在子 fiber 加载时的快照,宿主描述的 changed(ctx, 实例, cb) 报告条目可能变了,适配层重新取,
//     不同即撤下子 fiber 按新快照重挂(演算里就是条目键重新提供、子 fiber 重新加载)。
// 贡献与提供的值经 rt.js 的 seal 包装,撤销时作废(宿主缓存的闭包随之失效)。

const { I, payload, useGate, freeze, seal, handle, release, unwrap, checkContribution, resolveContrib, chainContrib, canon,
  dataFields, dataValid, dataRecover, withCrash, sourceReq, withSources, staleSource, fromFreer, chainFreer } = require("./rt.js");
const asGen = (x) => (typeof x?.[Symbol.iterator] === "function" ? x : fromFreer(x)); // 反应的处理器可以是 freer 形式
// freer 形式的程序 (#:rewind、await、catch 的插件, EDSL.md 第 21-26 节) 在 Cordis 上分层运行 (EDSL.md 第 30 节): 程序第一次碰
// 一个依赖键 k 时, 本 fiber 的这一段到此为止, 开一个子 fiber (层) inject k, 从这个节点接着跑。k 换了提供者, Cordis 只重载
// 碰它的那一层与更深的层, 之前的效应留在上面的层里, 就是局部回卷; await k 的那一层 inject k, k 不在时停在 PENDING,
// 就是加载中途等待。根层不 inject 任何依赖。可选键的层是只看 k 的外壳 (k 来去都重载这一层)。必需依赖缺着时哪一层也不往前走,
// 已有的效应不撤, 齐了由续层接着跑。没声明 rewind 的插件只在停在 await 时这样回卷, 加载完以后依赖一变整个重新加载 (rt.js 同)。
// try 开选择点 (第 30.3 节): 层带着开着的选择点 (哪一层开的、那时那一层撤销栈的深度); 可以接住的失败交给开它的那一层,
// 那一层撤到那个深度 (连同之后开的层), 开一个续层从 handler 接着跑。par 按顺序走 (rt.js 的 chainFreer)
const freerStep = (node, ctl, stopAtPar = false) => {
  while (!node.done && (node.op.op === "par" || node.op.op === "try" || node.op.op === "endTry")) {
    if (node.op.op === "par") { if (stopAtPar) return node; node = chainFreer(node.op.branches, node.next); continue; }
    ctl(node.op);
    node = node.next(undefined);
  }
  return node;
};
// 指令碰到的、要分层的依赖键: 读、可选读、等待与 put 的键, 只算声明在 inject、optional、local 里而且不是环境端口的
const LAYER_OPS = new Set(["read", "readOpt", "await", "put"]);
const touched = (plugin, ins) => {
  if (!LAYER_OPS.has(ins.op) || typeof ins.key !== "string") return null;
  const k = ins.key;
  if (plugin.scope && plugin.scope.ports.includes(k)) return null;
  if (!plugin.inject.includes(k) && !plugin.optional.includes(k) && !(plugin.local ?? []).includes(k)) return null;
  return ambient(plugin, k) ? null : k;
};
// 回卷不跨过的项 (rt.js 的 keptBy 只留 put、读与不碰键的资源、on 登记): 回卷撤到它下面, 所以分层时它们开一个看全部依赖的层
// (kind bar)。资源与 on 不在这里: 它们不碰键, 留在执行它们的那一层, 那一层的键变了才随之重做 (edsl/EDSL.md 32 节)
const BARRIER_OPS = new Set(["each", "provide", "layer"]);
const layers = require("./layers.js");
const versions = require("./cordis-versions.js");

// 所用的 Cordis(edsl/EDSL.md 第 28 节)。适配层碰 Cordis 的内部,只对版本表里标了支持的版本成立,所以先认人:
// 身份 { name, version } 来自 useCordis 或 edsl/register.mjs(加载钩子选了哪份 Cordis,就记下它的 package.json);
// Fiber 来自 useCordis 的参数,或按身份里的入口 require(与插件、宿主 import 到的是同一个模块实例)。
// 版本不在表里、实物的代际与版本对不上、或适配层不支持这个版本,toCordis 就抛错;apply 时再核对
// fiber 是不是这份 Cordis 的(两份 Cordis 混用时对不上)
let declared = null, profile = null;
function useCordis(id) { declared = id; profile = null; return cordisProfile(); }
function cordisProfile() {
  if (profile) return profile;
  const id = declared ?? globalThis[Symbol.for("cordis-edsl.cordis")];
  if (!id) throw new Error("cordis.js: 不知道用的是哪个 Cordis: 先 useCordis({ name, version, Fiber }), 或经 edsl/register.mjs 运行");
  const Fiber = id.Fiber ?? (id.entry ? require(id.entry).Fiber : undefined);
  if (typeof Fiber !== "function") throw new Error(`cordis.js: 拿不到 ${id.name}@${id.version} 的 Fiber`);
  profile = Object.freeze({ ...versions.identify(id, Fiber.prototype, "adapter"), Fiber, from: id.source ?? null });
  return profile;
}
function checkFiber(fiber) {
  const p = cordisProfile();
  if (!(fiber instanceof p.Fiber)) throw new Error(`cordis.js: 这个 fiber 不是 ${p.key} 的 (混用了两份 Cordis)`);
}

// 内核:适配层碰 Cordis 内部的那几处,按代际各写一份(edsl/EDSL.md 第 29 节)。别处只经 K() 碰 Cordis 的 fiber:
//   is(fiber, 状态名)、live(fiber)        状态(dsh 一代是数,rc.16 一代是字符串)
//   gone(fiber)                            已处置或正在处置
//   detach(ctx, dispose)                   把 ctx.provide/plugin/on 登记在 fiber 上的 disposer 摘下,改由撤销栈负责
//   failure(fiber)                         失败的原因(带种类),没有失败时 null
//   viewFail(fiber)                        加载开始时调用:记下这次加载的视图,装上 ViewFail(视图变了就清除失败)
//   crash(fiber, err)                      Active 的 fiber 外部失败,开始卸载
//   reload(fiber)                          清除失败并重载(重新问配置、世界的回答变了时)
//   config(entry)                          条目当前的(有效)配置
//   report(ctx, err)                       报告一个不影响生命周期的错误
//   selfStatus(ctx, cb)                    看本 fiber 的状态变化 (包括离开 live), 返回 off; disposer 已摘下, 由撤销栈负责
const DSH_STATES = ["PENDING", "LOADING", "ACTIVE", "FAILED", "DISPOSED", "UNLOADING"];
const DSH_KERNEL = {
  is: (f, name) => f.state === DSH_STATES.indexOf(name),
  live: (f) => f.state === 1 || f.state === 2,
  gone: (f) => f.uid === null,
  detach(ctx, dispose) { ctx.fiber._disposables.delete(dispose); return dispose; },
  failure: (f) => f._error ?? null,
  viewFail: (f) => dshViewFail(f),
  crash: (f, err) => dshCrash(f, err),
  reload(f) { f._error = undefined; f._revision++; f._refresh(); },
  config: (entry) => entry._effectiveConfig ?? entry.config,
  report(ctx, err) { ctx.logger.error(err); },
  selfStatus: (ctx, cb) => DSH_KERNEL.detach(ctx, ctx.on("internal/status", cb)),
};
// rc.16 一代(上游 8dece7f 与 fork):失败记在 _failure = { reason },生命周期由 _advance 推进,卸载完调 _advanceInactive。
// 上游的失败一直留到 restart、update 或替换;演算的 ViewFail 是视图变了就清除。所以在 _advanceInactive 后补一步:原来的推进
// 停在 FAILED 时,失败的视图(这次加载 commit 的绑定)与现在暂存的绑定不同,就清除失败,再推进一次(齐了就重新加载,缺了就停在
// PENDING)。先到 FAILED 再清除,与演算的先 L-Unloaded 再 VClear 一致,对拍的重放据 FAILED -> PENDING/LOADING 认出 VClear。
// 卸载完的那次推进也走这里,所以失败的加载卸载期间视图变了,不用另外等。fork 的 retry-on-new-view 只在视图齐了时重试,
// 这一步在依赖消失时就清除,两者不冲突(fork 的那步看到失败已清,什么也不做)
const RC16_VIEW = Symbol("edsl.rc16.view");
const rc16View = (f, binding) => { const v = {}; for (const k of Object.keys(f._inject ?? {})) v[k] = binding?.[k]; return v; };
const rc16Changed = (f) => { const was = f[RC16_VIEW]; if (!was) return false; const now = rc16View(f, f._staged); return Object.keys({ ...was, ...now }).some((k) => was[k] !== now[k]); };
const RC16_KERNEL = {
  is: (f, name) => f.state === name,
  live: (f) => f.state === "LOADING" || f.state === "ACTIVE" || f.state === "UPDATING",
  gone: (f) => f.isDisposed,
  detach(ctx, dispose) { ctx.fiber.leak(dispose); return dispose; },
  failure: (f) => (f._failure ? f._failure.reason ?? null : null),
  viewFail(f) {
    f[RC16_VIEW] = rc16View(f, f._committed);
    if (Object.prototype.hasOwnProperty.call(f, "_advanceInactive")) return;
    const orig = f._advanceInactive;
    f._advanceInactive = function () {
      orig.call(this);
      // 先照常停在 FAILED (演算的 L-Unloaded), 视图变了再清除失败、重新推进 (VClear): FAILED -> PENDING 或 LOADING 各报一次状态
      if (this._failure && !this._disposed && this.state === "FAILED" && rc16Changed(this)) {
        this._failure = undefined;
        orig.call(this);
      }
    };
  },
  crash(f, err) {
    if (f.isDisposed || f._failure || !f._committed) return;
    f[RC16_VIEW] = rc16View(f, f._committed);
    f._failure = { reason: err };
    f._advance(); // 有生命周期在途时它的收尾看见失败而卸载
  },
  reload(f) { if (!f.isDisposed) f.restart(); },
  config: (entry) => entry.config,
  report(ctx, err) { ctx.fiber._reportError(err); },
  selfStatus: (ctx, cb) => RC16_KERNEL.detach(ctx, ctx.on("internal/status", cb)),
};
// fork (rc.16+fork) 与上游 rc.16 只差一处适配层看得见的: fork 的 f99ab14 让不再 live 的 fiber 的监听器收不到任何事件
// (离开 ACTIVE 即停止投递, 不等依赖者卸载), 本 fiber 进入 UNLOADING 的那条 internal/status 因此到不了它自己挂的监听器。
// 看自己离开的监听改挂在根上下文上 (根 fiber 一直 live), off 仍由撤销栈调
const FORK_KERNEL = {
  ...RC16_KERNEL,
  selfStatus: (ctx, cb) => rootOf(ctx).on("internal/status", cb),
};
const KERNELS = { "dsh-4.2": DSH_KERNEL, "upstream-rc16": RC16_KERNEL, "fork-rc16": FORK_KERNEL };
let kernelOf = null;
function K() {
  const p = cordisProfile();
  if (kernelOf?.key !== p.key) kernelOf = { key: p.key, k: KERNELS[p.generation] };
  if (!kernelOf.k) throw new Error(`cordis.js: 没有 ${p.generation} 一代的内核`);
  return kernelOf.k;
}

const svc = (k) => "edsl_" + String(k).replace(/[^A-Za-z0-9_]/g, "_");

// 键卫生(edsl/EDSL.md 10.18):导出名还是 svc(k),在 Cordis 里一个名字只能有一个提供者,所以导出名有多个
// 提供者时仍按 Cordis 的方式冲突(K4 还没有做,见那一节)。私有名按作用域区分:fiber 的作用域是规范路径(根是
// 实例 id,默认插件名;第 j 次 spawn 是 `${scope}/${j}`;反应子 fiber 是 `${scope}/on:${事件}#${n}`),它私有地
// 提供的名字 k 落到服务 svcPrivate(scope, k) 上,两个实例互不相干(K1、K3)。子 fiber 在 spawn 时拿到祖先私有名
// 的环境 env(名字 -> 服务名,近者覆盖远者),它的 #:local 依赖就 inject 那个服务;环境里没有的名字 inject 一个
// 永远不会出现的服务名,fiber 停在 PENDING(target 为 ⊥)。没有 exports 字段的手写程序对象按全部导出读。
const enc = (s) => String(s).replace(/[^A-Za-z0-9]/g, (c) => `_${c.codePointAt(0).toString(16)}_`);
const svcPrivate = (scope, k) => `edsl_p_${enc(scope)}__${enc(k)}`;
const svcExport = (scope, k) => `edsl_x_${enc(scope)}__${enc(k)}`;

// 导出名的多个提供者(K4,keys/theories/Scoped.v 的 select):
//   - 每个导出者把服务提供在自己作用域的服务名 svcExport(scope, k) 上,互不冲突,并在登记表里记下优先级;
//   - 每个导出名一个选择器(根上下文下的插件,第一次有人导出这个名字时建):监视候选,选出优先级唯一最高的
//     可见候选(Cordis 只在提供者 ACTIVE 之后才让 ctx.get 看到服务,正是演算的可见性);
//   - 选择器 spawn 一个别名 fiber:它 inject 胜出者的服务,把同一个 Binding 以 svc(k) 提供出去。依赖者照旧 inject
//     svc(k),贡献落在胜出者的 Binding 上。选择变了(更好的候选出现、并列、胜出者离开)就先撤掉旧别名、再按新的
//     胜出者起一个,依赖者随之卸载、重新加载,即 X-Divert / X-Leave。没有候选或最高优先级并列时不起别名,依赖者
//     停在 PENDING(target 为 ⊥);并列记进 conflicts(root)。
//   - 守卫顺着这条链:胜出者卸载时 Cordis 先等别名 fiber(它 inject 了胜出者的服务),别名 fiber 又先等依赖者,
//     与演算的 held 相同。子 fiber 也 inject svc(k),拿到的是同一个选择,即 Scoped.inherit。
// useKeys("core") 换回原来的做法(导出名直接提供在 svc(k) 上,第二个提供者照 Cordis 的方式冲突),
// 只给与核心演算的对拍用(difftest 的 edsl 写法)。
const keys = { mode: "scoped" };
function useKeys(mode) {
  if (mode !== "scoped" && mode !== "core") throw new Error(`unknown keys mode ${mode}`);
  const old = keys.mode; keys.mode = mode;
  return () => { keys.mode = old; };
}
// 根上下文。dsh 的 Cordis 自 rc.12 (dsh 0.2.3-alpha) 起把 root 换成符号键 ctx[Context.root] (Symbol.for('cordis.root')),
// 经代理读 ctx.root 会因未 inject 而抛错; 旧版 (rc.11) 只有 ctx.root。两版都支持。
const ROOT = Symbol.for("cordis.root");
const rootOf = (ctx) => ctx[ROOT] ?? ctx.root;
const exportsByRoot = new WeakMap(); // 根上下文 -> 名字 -> (服务名 -> 优先级)
const selectorsByRoot = new WeakMap(); // 根上下文 -> 名字 -> { tie }
function candidates(root, k) {
  if (!exportsByRoot.has(root)) exportsByRoot.set(root, new Map());
  const m = exportsByRoot.get(root);
  if (!m.has(k)) m.set(k, new Map());
  return m.get(k);
}
function ensureSelector(root, k) {
  if (!selectorsByRoot.has(root)) selectorsByRoot.set(root, new Map());
  const sels = selectorsByRoot.get(root);
  if (sels.has(k)) return;
  const st = { tie: false };
  sels.set(k, st);
  root.plugin({ name: `edsl-select:${k}`, apply: selectorApply(k, st) });
}
function selectorApply(k, st) {
  return (ctx) => {
    let cur = null, winner = null, queue = Promise.resolve(), dead = false;
    const pick = () => {
      const vis = [...candidates(rootOf(ctx), k)].filter(([s]) => ctx.get(s) !== undefined);
      if (vis.length === 0) { st.tie = false; return null; }
      const top = Math.max(...vis.map(([, p]) => p));
      const best = vis.filter(([, p]) => p === top);
      st.tie = best.length > 1;
      return best.length === 1 ? best[0][0] : null;
    };
    const sync = () => {
      queue = queue.then(async () => {
        if (dead) return;
        const w = pick();
        if (w === winner) return;
        if (cur) { const c = cur; cur = null; await c(); }
        if (dead) return;
        winner = w;
        if (w === null) return;
        const alias = ctx.plugin({ name: `edsl-alias:${k}`, inject: [w], apply: (c) => { c.provide(svc(k), c.get(w)); } });
        cur = detach(ctx, alias.dispose);
      }).catch((e) => K().report(ctx, e));
    };
    ctx.on("internal/service", sync);
    ctx.on("internal/status", sync);
    sync();
    return async () => {
      dead = true;
      await queue;
      if (cur) { const c = cur; cur = null; await c(); }
    };
  };
}
// 诊断:当前最高优先级并列的导出名(K4:冲突是值,不让任何 fiber 失败)
function conflicts(root) {
  const sels = selectorsByRoot.get(root);
  return sels ? [...sels].filter(([, st]) => st.tie).map(([k]) => k).sort() : [];
}
// 键作用域的实例 (each): EDSL 提供过的键名 (按根记数), 名字形如 `${name}#${i}` 且 svc(k) 现在可见 (提供者 ACTIVE;
// scoped 模式下是选择器的别名, 即导出名有唯一胜出者) 的 i, 排序后交回。服务名经 svc 编码, 认不回原来的键, 所以另记一张表
const providedByRoot = new WeakMap();
function providedKeys(root) {
  if (!providedByRoot.has(root)) providedByRoot.set(root, new Map());
  return providedByRoot.get(root);
}
function keyInstances(ctx, name) {
  const pre = `${name}#`;
  return [...providedKeys(rootOf(ctx)).keys()].filter((k) => k.startsWith(pre) && ctx.get(svc(k)) !== undefined)
    .map((k) => k.slice(pre.length)).sort();
}
const unresolvedLocal = (k) => `edsl_unresolved_local_${enc(k)}`;
const isExported = (plugin, k) => !plugin.exports || Object.hasOwn(plugin.exports, k);
// 子 fiber 的私有名环境:本 fiber 私有地提供的名字覆盖继承来的
function childEnv(plugin, kx) {
  const env = new Map(kx.env);
  for (const k of plugin.provide) if (!isExported(plugin, k)) env.set(k, svcPrivate(kx.scope, k));
  return env;
}

// EDSL 键的服务值:冻结部分 F 与贡献多重集 C(每项 { tag, value },tag 是贡献者 fiber 的作用域)。resolve 与 chain 是
// 贡献键的推导(与 rt.js 的 Manager.resolve、chain 是同一份实现,edsl/EDSL.md 10.19)。
class Binding {
  constructor(F) { this.F = F; this.C = []; }
  resolve(name, { public: pub = false, tag = null } = {}) { return resolveContrib(this.C, tag, name, pub); }
  chain(name, { public: pub = false } = {}) { return chainContrib(this.C, name, pub); }
}

// 宿主端口:host -> key -> { service: 宿主的服务名或 null(环境端口), shapes: put 值的形状或 null,
//                             put?(service, value, ctx) -> disposer, read?(service, ctx, config) -> value }
// (config: 根插件收到的 Cordis 配置; 有可选依赖时外壳原样交给内层)
const hosts = new Map();
function definePort(host, key, port) {
  if (!hosts.has(host)) hosts.set(host, new Map());
  hosts.get(host).set(key, port);
}
// 宿主的作用域:host -> name -> { ctxOf(v), alive(v), watch(ctx, v, end) -> off, ports: { name: port } }
const scopes = new Map();
function defineScope(host, name, scope) {
  if (!scopes.has(host)) scopes.set(host, new Map());
  scopes.get(host).set(name, scope);
}
const scopeOf = (plugin, name) => (plugin.host ? scopes.get(plugin.host)?.get(name) : undefined);
const once = (f) => { let done = false; return () => { if (done) return; done = true; return f(); }; };
// 宿主作用域实例的条目快照 (冻结); 宿主没有描述 entry 的作用域, 条目是 undefined (I.entry 读它即失败)
const entryOf = (sc, ctx, v) => (typeof sc.entry === "function" ? freeze(sc.entry(ctx, v)) : undefined);
const sameEntry = (a, b) => JSON.stringify(a) === JSON.stringify(b);

// 插件 plugin 的键 k 是不是端口。层目标(docs/extensions/LAYERS.md,layers.js)也是端口:环境端口(不进 inject),put 往目标的
// 所有者加一层,撤销即删这一层;与 rt.js 共用同一个所有者
const layerPorts = new Map();
function layerPort(host, k) {
  const t = layers.targetOf(host, k);
  if (!t) return undefined;
  if (!layerPorts.has(t)) layerPorts.set(t, { service: null, shapes: t.shapes, layer: t });
  return layerPorts.get(t);
}
const portOf = (plugin, k) => (plugin.host ? hosts.get(plugin.host)?.get(k) ?? layerPort(plugin.host, k) : undefined);
const ambient = (plugin, k) => portOf(plugin, k)?.service === null;
// 键在 Cordis 中的服务名
const cname = (plugin, k) => { const p = portOf(plugin, k); return p ? p.service : svc(k); };
// 交给 Cordis 的 inject:环境端口不是服务,不进 inject
const cinject = (plugin, keys) => keys.filter((k) => !ambient(plugin, k)).map((k) => cname(plugin, k));
// put 值的形状(hosts/<host>.json):某一种形状的必需字段都在,且没有多余的字段。前端在展开期/类型上
// 检查同一件事;这里再查一次,手写的程序对象也逃不过。
function checkShape(key, shapes, value) {
  if (!shapes) return;
  const fields = value && typeof value === "object" ? Object.keys(value) : [];
  const ok = shapes.some((sh) => sh.required.every((f) => fields.includes(f))
    && fields.every((f) => sh.required.includes(f) || sh.optional.includes(f)));
  if (!ok) throw new Error(`put ${key}: fields ${fields.join(",")} fit no shape of the port`);
}

// 观察钩子:只供测试(difftest 的 edsl 写法)记录事件,默认什么也不做。
// observe(event, ctx, key, value):event 为 put / unput(贡献生效 / 撤回之后)、provide(提供之后)。
const hooks = { observe: () => {} };

// 外部资源的去向,与 rt.js 的 Manager.resources() 相同(errors/Resource.v)
const resources = { next: 0, held: new Set(), released: [], leaked: [] };
// 异步获取的标记:exec 交回 { [PENDING]: promise, mod },加载循环等回答再提交
const PENDING = Symbol("edsl.pending");

// 外部读取 (errors/Async.v 的 EExt, edsl/EDSL.md 10.20): 与 rt.js 相同, 世界 world(组件名, 请求) 给回答 (可以是 promise),
// undefined 或抛错是拒绝; 按 (组件, 请求的规范序列化) 记住回答, 一次运行里同一个请求同一个回答. useWorld 换世界
// (连同记住的回答一起清掉), forgetWorld(组件名) 让这个组件下次重新问 (编排者替换组件时用).
// 世界的第三个参数是提问的 fiber 的 ctx (edsl/EDSL.md 10.57): 宿主据此找它的服务 (dsh 的世界读设置要 settings), 不是语义的一部分,
// 回答仍只由请求与外部世界决定; 重新问 (reconfigure) 时交的是第一次提问的那个 ctx.
const EXT = Symbol("edsl.ext");
// w 是包了来源请求的世界 (rt.js 的 withSources, edsl/EDSL.md 10.61): { kind: "source" } 由资源模块作答, 其余交给 world
const worldState = { world: null, w: withSources(null), answers: new Map() };
function useWorld(world) {
  for (const a of worldState.answers.values()) unwatch(a);
  const old = { ...worldState };
  worldState.world = world; worldState.w = withSources(world); worldState.answers = new Map();
  return () => { worldState.world = old.world; worldState.w = old.w; worldState.answers = old.answers; };
}
function forgetWorld(name) {
  for (const [k, a] of [...worldState.answers]) if (k.startsWith(name + "\u0000")) { worldState.answers.delete(k); unwatch(a); }
}
// 持续的外部读取 (rt.js 的 I.observe 与 Manager._watch, edsl/EDSL.md 10.58): 第一次问时经 world.watch(组件, 请求, notify, ctx) 订阅,
// 通知到来时下一轮事件循环对这个组件 reconfigure (同一轮里的多次通知并成一次; 世界常在宿主的登记调用里同步通知, 那时再读
// 宿主的表可能撞上重入). 回答被忘掉时取消订阅
function unwatch(a) {
  a.forgotten = true;
  if (a.unwatch) { try { a.unwatch(); } catch { /* 只是多一次通知 */ } }
}
const notified = new Set();
// 订阅挂在提问的 fiber 上 (dsh 的世界用 ctx.on), 随它卸载摘下, 而记住的回答活得更久: 提问的 fiber 换了就换新的 ctx 重新订阅
function watchWorld(name, a, ctx = a.ctx ?? null) {
  if (typeof worldState.world?.watch !== "function" && a.req?.kind !== "source") return;
  if (a.unwatch && a.watchFiber === (ctx?.fiber ?? null)) return;
  if (a.unwatch) { try { a.unwatch(); } catch { /* 旧的订阅已随旧 fiber 摘下 */ } }
  a.ctx = ctx; a.watchFiber = ctx?.fiber ?? null;
  a.unwatch = () => {};
  const notify = () => {
    if (a.forgotten || notified.has(name)) return;
    notified.add(name);
    setImmediate(() => { notified.delete(name); reconfigure([name]); });
  };
  try {
    const u = worldState.w.watch(name, structuredClone(a.req), notify, a.ctx ?? null);
    if (typeof u === "function") a.unwatch = u;
  } catch { /* 世界不肯订阅: 与 ext 相同 */ }
}
function askWorld(name, req, ctx = null, watch = false) {
  const key = name + "\u0000" + canon(req);
  if (worldState.answers.has(key)) { const a = worldState.answers.get(key); if (watch) watchWorld(name, a, ctx); return a; }
  const a = { req, ctx, settled: false, ok: false, value: undefined, why: undefined, done: Promise.resolve() };
  worldState.answers.set(key, a);
  if (watch && (worldState.world || req?.kind === "source")) watchWorld(name, a, ctx);
  const settle = (v) => {
    if (v === undefined) a.why = "refused";
    else { try { a.value = freeze(structuredClone(v)); a.ok = true; } catch (e) { a.why = `answer is not data (${e.message})`; } }
    a.settled = true;
  };
  const refuse = (e) => { a.why = String(e?.message ?? e); a.settled = true; };
  if (!worldState.world && req?.kind !== "source") { refuse("no world"); return a; }
  let r;
  try { r = worldState.w(name, req, ctx); } catch (e) { refuse(e); return a; }
  if (r !== null && typeof r === "object" && typeof r.then === "function") a.done = Promise.resolve(r).then(settle, refuse);
  else settle(r);
  return a;
}
// 运行期会改的配置 (edsl/EDSL.md 10.35, errors/theories/Reconfigure.v): 与 rt.js 的 Manager.reconfigure 相同。把记住的每个
// 回答重新问一遍 (names 给出时只问这些组件), 回答变了的组件才 forgetWorld 并重载它在 Cordis 上的 fiber (问过世界的那些),
// 其余不动; 失败停着的 (比如原来的回答是拒绝) 清掉失败按新世界重来。世界给出异步回答时按变了算。返回重载了的组件名。
// 重载是 Cordis 的 restart 那一步 (修订号加一再 _refresh), 先清 _error: 失败的 fiber 在 Cordis 里只有 update 才会重来,
// 而 update 要经 internal/update 的 waterfall, 可能被宿主拦下。这是适配层碰 Cordis 内部的又一处 (_revision、_refresh、_error)。
const askers = new Map(); // 组件名 -> Map<Cordis fiber, 它所在条目的 uid>
// 重新问 select 选中的回答; 回答变了的组件 forget 掉它的回答, 重载 pick 选中的问过的 fiber
function rerun(select, forget, pick) {
  const changed = new Set();
  for (const [k, a] of worldState.answers) {
    const name = k.slice(0, k.indexOf("\u0000"));
    if (!select(name, a) || !a.settled || changed.has(name) || staleSource(a.req)) continue;
    let r;
    try { r = a.local ? a.local() : worldState.world || a.req?.kind === "source" ? worldState.w(name, structuredClone(a.req), a.ctx ?? null) : undefined; } catch { r = undefined; }
    const was = a.ok ? canon(a.value) : null;
    const now = r !== null && typeof r === "object" && typeof r.then === "function" ? "<pending>"
      : r === undefined ? null : canon(r);
    if (was !== now) changed.add(name);
  }
  for (const name of changed) {
    forget(name);
    for (const [fiber, entry] of askers.get(name) ?? []) {
      if (K().gone(fiber)) { askers.get(name).delete(fiber); continue; }
      if (!pick(entry)) continue;
      K().reload(fiber);
    }
  }
  return [...changed].sort();
}
function reconfigure(names = null) {
  return rerun((name) => !names || names.includes(name), forgetWorld, () => true);
}

// 条目的配置 (edsl/EDSL.md 10.43、10.45): 外部读取 { kind: "pluginConfig", name?, default? } 由适配层作答, 回答是读它的 fiber 所在条目
// (根插件的 fiber) 当前的配置 (有 name 时只是那一项, 缺席读作 null)。配置是外部世界的一部分 (10.35), 这里把 10.43 的论证
// 落到实处: 回答与别的外部读取一样按 (组件, 请求) 记住, 另按条目区分。dsh 的 loader 改条目的 volatile 字段时不重启插件,
// 把新值提交进 effective config 里的引用 (Volatile, 经 .get() 读), 再只给条目自己的 fiber 发 loader/volatile-update; 适配层在
// 条目根上听它, 只对这个条目重问配置, 回答变了的组件重载 (reconfigureEntry)。所以重载的粒度是"读了那一项的组件", 而不是
// 整个插件 (普通字段变了 loader 照旧重挂整个条目)。
const unwrapConfig = (v) => {
  if (v !== null && typeof v === "object" && !Array.isArray(v) && typeof v.get === "function") return unwrapConfig(v.get());
  if (Array.isArray(v)) return v.map(unwrapConfig);
  if (v !== null && typeof v === "object") return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, unwrapConfig(x)]));
  return v;
};
// 持久数据 (edsl/PERSIST.md 3.4): 放在条目根 fiber 的配置里 (config.edslData)。写即 fiber.update, 正是 Cordis 默认的写即重启
// (update 的默认尾巴 restart, 宿主可以经 internal/update 拦下), 宿主的 loader 收到 internal/commit 把配置写回磁盘, 数据跨进程保留。
// 读从 config 取 (update 同步换掉 config, 重启后的加载读到新值); 不合声明时按自动迁移 τ 恢复 (rt.js 的 dataRecover)
// 宿主的 loader 提交配置时按插件的 Config 简化 (dsh 的 cordis-plugin-loader: internal/commit 里 schema.simplify(config)), Schemastery
// 的 object 简化只留声明过的键 (其余都是默认值时整份简化成 null), 条目配置里的 edslData 因此在写回 loader 与磁盘时被丢掉, 只活在内存里, 条目一重装就没了
// (checker/real/run-genui.sh, edsl/EDSL.md 20.6). 带持久数据的插件导出的 Config 经 keepData 包一层: simplify 之后把 edslData 放回去,
// 其余 (校验、默认值、volatile 标记) 照旧是原来的 Config。没有 Config (undefined) 时 loader 原样写, 不用包
function keepData(Config) {
  if (Config === undefined || Config === null) return Config;
  return new Proxy(Config, {
    get(t, p) {
      const v = Reflect.get(t, p, t);
      if (p !== "simplify" || typeof v !== "function") return typeof v === "function" ? v.bind(t) : v;
      return function (config, ...rest) {
        const out = v.call(t, config, ...rest);
        const d = config !== null && typeof config === "object" ? config.edslData : undefined;
        if (d === undefined) return out;
        // 其余都等于默认值时 Schemastery 简化成 null (整份配置省掉), 这时只留数据
        if (out === null || out === undefined) return { edslData: d };
        return typeof out === "object" ? { ...out, edslData: d } : out;
      };
    },
  });
}
// 持久数据怎样写: 默认 fiber.update (Cordis 的写即重启; loader 收到 internal/commit 改条目的选项)。可是 loader 只把根配置文件
// 里的条目写回磁盘, bundle 层插入的条目 (插件包自己的 cordis.patch.yml 插入的, EDSL 改写都是) 的改动只留在内存里, 宿主一重启
// 就没了 (checker/real/run-genui.sh)。宿主有自己的持久化时经 useDataWriter 换掉: writer(条目根 fiber, 新配置, ctx) 交回
// promise 即由它写 (写完要让条目带着新配置重启), 交回 undefined 退回 fiber.update。dsh 的见 runtime/dsh.js (configEditor)
let dataWriter = null;
function useDataWriter(f) { const old = dataWriter; dataWriter = f; return () => { dataWriter = old; }; }
function dataNow(entry, fields) { return dataRecover(fields, unwrapConfig(entry.config ?? {})?.edslData); }
function configOf(entry, req) {
  const all = unwrapConfig(K().config(entry) ?? {});
  const v = req.name === undefined ? all : all?.[req.name];
  // default: 缺席 (undefined 或 null) 时的回答, 让程序可以直接取字段 (edsl/EDSL.md 10.53)
  return v === undefined || v === null ? (req.default ?? null) : v;
}
// 条目的标识: Cordis 的 uid 只在一个根 Context 里唯一 (同一进程里可以有几个根, 测试就是这样), 所以另发一个进程内唯一的号
const entryIds = new WeakMap();
let nextEntryId = 0;
const entryId = (fiber) => { if (!entryIds.has(fiber)) entryIds.set(fiber, ++nextEntryId); return entryIds.get(fiber); };
function askConfig(name, req, entry) {
  const key = name + "\u0000" + canon(req) + "\u0000#" + entryId(entry);
  if (worldState.answers.has(key)) return worldState.answers.get(key);
  const local = () => configOf(entry, req);
  const a = { req, local, entry: entryId(entry), settled: true, ok: false, value: undefined, why: undefined, done: Promise.resolve() };
  try { a.value = freeze(structuredClone(local())); a.ok = true; } catch (e) { a.why = `config is not data (${e.message})`; }
  worldState.answers.set(key, a);
  return a;
}
function reconfigureEntry(uid) {
  const forget = (name) => {
    for (const [k, a] of [...worldState.answers]) if (a.entry === uid && k.startsWith(name + "\u0000")) worldState.answers.delete(k);
  };
  return rerun((_name, a) => a.entry === uid, forget, (entry) => entry === uid);
}
// 条目根上的监听: loader 改了 volatile 字段 (edsl/EDSL.md 10.45)。返回 disposer, 它同时丢掉这个条目记住的配置回答
// (条目卸载后不会再问; 再装是新的 fiber, 新的号)
function watchVolatile(ctx) {
  const id = entryId(ctx.fiber);
  const off = detach(ctx, ctx.on("loader/volatile-update", () => { reconfigureEntry(id); }));
  return () => {
    off();
    for (const [k, a] of [...worldState.answers]) if (a.entry === id) worldState.answers.delete(k);
  };
}
// 失败的种类 (errors/AsyncKind.v): external 外部拒绝, program 程序自己失败, operation 操作失败; 记在 Error 上,
// Cordis 把它存进 fiber._error, failureKind(fiber) 读出来. 已经带种类的不改 (最里面的那次分类算数).
function kinded(e, kind) {
  const err = e instanceof Error ? e : new Error(String(e));
  err.kind ??= kind;
  return err;
}
const failureKind = (fiber) => { const e = K().failure(fiber); return e ? (e.kind ?? "operation") : null; };
// Active 的 fiber 外部失败 (rt.js 的 Manager.crash): 与 Cordis 自己记加载失败的写法相同 (fiber.ts 的 _reload: 记下 _error,
// epoch 置为 INACTIVE), 再像 _setEpoch 那样开始卸载; 已有生命周期在途时由它的收尾看见 epoch 变了而卸载. 失败的视图是当时的
// 视图 (viewFail 的 FVIEW), 依赖换了才清除
function crashActive(fiber, why) { K().crash(fiber, kinded(new Error(`crash: ${why}`), "external")); }
function dshCrash(fiber, err) {
  if (fiber.uid === null || fiber._error || fiber._runner.epoch === "__INACTIVE__") return;
  fiber[FVIEW] = viewOf(fiber._runner.epoch);
  fiber._error = err;
  fiber._runner.epoch = "__INACTIVE__";
  if (fiber.inertia) return;
  fiber._updateState(() => { fiber.inertia = fiber._unload(); return DSH_STATES.indexOf("UNLOADING"); });
}

// ctx.provide/ctx.plugin/ctx.on 返回的 disposer 已登记在 fiber 上;摘下来,由 acc 负责
function detach(ctx, dispose) { return K().detach(ctx, dispose); }

// ViewFail:见文件头。每个 fiber 只装一次;fview 是最近一次加载开始时的 epoch,失败时它就是失败的视图
// (Cordis 只在 epoch 未变时把加载记为失败)。
// 视图只看依赖实例的 uid,不看修订号:restart() 只加修订号,而演算的 ORestart 对失败的 fiber 不起作用。
// VClear 只作用于 Inactive 的失败 fiber(演算在 L-Unloaded 时才记下 fview)。失败的加载还在卸载时
// (inertia 在途)视图变了,就等卸载完,再用 _refresh() 按当前的提供者重算一次视图,交回这里判断。
const FVIEW = Symbol("edsl.fview");
const RECHECK = Symbol("edsl.recheck");
const viewOf = (epoch) => (epoch === "__INACTIVE__" ? null : epoch.slice(epoch.indexOf(":") + 1 || epoch.length));
function recheckLater(fiber) {
  if (fiber[RECHECK]) return;
  fiber[RECHECK] = true;
  const wait = () => fiber.inertia.then(() => {
    if (fiber.uid === null) { fiber[RECHECK] = false; return; }
    if (fiber.inertia) return wait();
    fiber[RECHECK] = false;
    fiber._refresh();
  }, () => { fiber[RECHECK] = false; });
  wait();
}
function viewFail(fiber) { K().viewFail(fiber); }
function dshViewFail(fiber) {
  const installed = fiber[FVIEW] !== undefined;
  fiber[FVIEW] = viewOf(fiber._runner.epoch);
  if (installed) return;
  const setEpoch = fiber._setEpoch;
  fiber._setEpoch = function (epoch) {
    // 已 dispose 的(uid 为 null)走 Cordis 自己的卸载路径,演算里由 LRemove 移除,不必先清除
    if (this._error && this.uid !== null && viewOf(epoch) !== this[FVIEW]) {
      if (this.inertia) { recheckLater(this); return; }
      this._error = undefined;
      if (epoch === this._runner.epoch) this._updateState(() => {}); // FAILED -> PENDING
    }
    return setEpoch.call(this, epoch);
  };
}

// 耐心(edsl/EDSL.md 16,theories/ReachPatient.v):什么时候开始加载由 Cordis 决定,适配层改不了;它能做的是让组件体在
// 第一条指令之前等着,直到别的 EDSL fiber 都不在加载或卸载。等着的 fiber 什么也没执行,在演算里还是 Inactive;等的时候
// 每一轮事件循环交出一次,上游变了 Cordis 就在那次迭代上放弃它。"卸载"看 Cordis 的状态 UNLOADING(从进入它起,disposer 要先等
// 依赖者卸完才跑),"加载"是 LOADING 且已经过了闸门。只管 EDSL 的 fiber:宿主与别的插件的 fiber 不经适配层,看不到也拦不住。
// usePatient() 打开,返回还原函数;默认关闭。
// EDSL_PATIENT=1 让整个进程默认打开(check.sh 用它把真实 Cordis 上的测试在闸门下再跑一遍)
// waiting 按到达次序排队:先到先过,子 fiber 仍按 spawn 的次序加载(宿主看得到登记的先后)
const patience = { on: process.env.EDSL_PATIENT === "1", fibers: new Set(), waiting: [] };
function usePatient(on = true) { const old = patience.on; patience.on = on; return () => { patience.on = old; }; }
// 离开 Active 即作废在途事件 (rt.js 的 voidOnLeave, edsl/EDSL.md 第 18 节): 默认打开; 关掉只为对照
const voiding = { on: true };
function useVoidOnLeave(on = true) { const old = voiding.on; voiding.on = on; return () => { voiding.on = old; }; }
function othersBusy(self) {
  const k = K();
  for (const f of patience.fibers) {
    if (k.is(f, "DISPOSED")) { patience.fibers.delete(f); continue; }
    if (f === self) continue;
    if (k.is(f, "UNLOADING") || (k.is(f, "LOADING") && !patience.waiting.includes(f))) return true;
  }
  return false;
}
// 轮到 self:别人都不忙,而且排在它前面的都已不在等(放行了、被放弃了或已处置)
function myTurn(self) {
  patience.waiting = patience.waiting.filter((f) => f === self || K().is(f, "LOADING"));
  return !othersBusy(self) && patience.waiting[0] === self;
}

// 一次加载:按顺序执行指令,撤销项压入 acc(表头是最近的一项)
function makeApply(plugin, present, kx) {
  const inject = [...plugin.inject, ...present];
  const local = plugin.local ?? [];
  const localName = (k) => kx.env.get(k) ?? unresolvedLocal(k);
  // 箭头函数:普通 function 会被 Cordis 当成类(isConstructor),用 new 调用
  return (ctx, config) => {
    checkFiber(ctx.fiber);
    viewFail(ctx.fiber);
    const entry = kx.entry ?? ctx.fiber; // 所在条目的根 fiber (pluginConfig 的回答从它取)
    const entryFiber = entry; // 端口的 put 要它 (dsh 的 settings.configure 按条目根 fiber 记策略); 下面的块里 entry 另有所指
    const root = kx.root ?? plugin; // 所在条目的根插件 (它的 #:data 是这一棵的数据声明)
    const ckx = (scope) => ({ scope, env: childEnv(plugin, kx), entry, root }); // 子 fiber 的 kx
    return (async function* () {
      const acc = [];
      let dead = false;
      let loaded = false; // 程序走完了:之后才是 Active(反应只从 Active 的 fiber 起,演算的 O-React)
      yield async () => {
        dead = true;
        while (acc.length) {
          const undo = acc.shift();
          try { await undo(); } catch (e) { K().report(ctx, e); }
        }
      };
      if (patience.on) {
        const me = ctx.fiber;
        patience.fibers.add(me);
        if (othersBusy(me) || patience.waiting.length) {
          patience.waiting.push(me);
          try {
            while (!myTurn(me)) { yield; await new Promise((r) => setImmediate(r)); }
          } finally { patience.waiting = patience.waiting.filter((f) => f !== me); }
          yield; // 等过之后再交出一次:这期间上游变了的话, Cordis 在这里放弃, 一条指令也没执行
        }
      }
      if (!kx.entry) { const off = watchVolatile(ctx); acc.unshift(() => off()); } // 本 fiber 就是条目的根

      const binding = (key, own) => {
        // 带作用域的反应里的作用域端口:落到作用域实例的上下文上
        const sc = plugin.scope;
        if (sc && sc.ports.includes(key)) {
          if (sc.key) return { scoped: true, b: ctx[svc(sc.key)] }; // 键作用域:作用域实例的条目
          return { port: sc.def.ports[key], service: sc.def.ctxOf(sc.value) };
        }
        if (inject.includes(key)) {
          const port = portOf(plugin, key);
          // 分层的程序在 par 区域里读本层没有 inject 的键 (第 30.3 节): 用 ctx.get, 不经属性 (rc.16 的属性要声明)
          if (!port) return plugin.freer ? ctx.get(svc(key)) : ctx[svc(key)];
          return { port, service: port.service === null ? null : plugin.freer ? ctx.get(port.service) : ctx[port.service] };
        }
        if (local.includes(key)) return ctx[localName(key)]; // 私有依赖: 祖先的私有服务
        if (plugin.optional.includes(key)) {
          // 分层: 可选键由祖先的外壳层看着, 在场时那一层的内层 inject 了它
          if (plugin.freer && ctx.get(cname(plugin, key)) !== undefined) {
            const port = portOf(plugin, key);
            return port ? { port, service: ctx.get(port.service) } : ctx.get(svc(key));
          }
          return undefined; // 不在场的可选依赖
        }
        if (plugin.provide.includes(key)) return own;
        throw new Error(`undeclared key ${key}`);
      };
      const owned = new Map(); // 本 fiber 提供的键 -> Binding
      const lseq = new Map();  // 层目标 -> 本次加载里已有几个 put(全序的决胜)
      let spawns = kx.layer?.spawns ?? 0, reacts = kx.layer?.reacts ?? 0; // 层接着上一层的计数, 子 fiber 的作用域名同不分层时
      // 在途事件 (rt.js 的 voidOnLeave, edsl/EDSL.md 第 18 节): 程序还没开始的反应子 fiber; 本 fiber 进入 UNLOADING
      // (或失败、处置) 时处置它们, 不等撤销栈。Cordis 的状态变化经 internal/status 报出, 第一次登记反应时才开始看
      const inflight = new Set();
      let watching = false;
      const watchLeave = () => {
        if (watching) return;
        watching = true;
        const off = K().selfStatus(ctx, (fb) => {
          if (!voiding.on || fb !== ctx.fiber || !loaded || K().live(fb)) return;
          const xs = [...inflight].filter((s) => !s.started);
          inflight.clear();
          queueMicrotask(() => { for (const s of xs) if (!s.started) s.dispose(); });
        });
        acc.unshift(() => off());
      };
      // 还能挂子 fiber:程序已走完,撤销栈没开始跑,Cordis 的 fiber 也还在 LOADING/ACTIVE(进入 UNLOADING 时 internal/status
      // 先于 disposer 发出,那时 ctx.plugin 会抛 INACTIVE_EFFECT)。数值是 Cordis 的 FiberState
      const live = () => !dead && loaded && K().live(ctx.fiber);
      // 宿主作用域实例 v 上的子 fiber (each 的成员、on 的作用域子 fiber): mk(条目快照) 给出子插件, tag 是它的作用域。宿主报告条目可能
      // 变了 (changed) 或同步时 recheck, 重新取快照, 不同即撤下按新快照重挂。dispose 撤下并不再重挂 (实例结束、本 fiber 卸载)
      const hostChild = (sc, v, mk, tag) => {
        let gen = 0, cur = null, snap, over = false;
        const mount = (e) => {
          snap = e;
          const fib = ctx.plugin(toCordis(mk(snap), ckx(gen++ === 0 ? tag : `${tag}~${gen - 1}`)));
          cur = once(detach(ctx, fib.dispose));
          acc.unshift(cur);
        };
        const recheck = () => {
          if (over || !live() || !sc.alive(v) || typeof sc.entry !== "function") return;
          const next = entryOf(sc, ctx, v);
          if (sameEntry(snap, next)) return;
          snap = next; // 先记下: 撤下旧的子 fiber 会同步发 internal/status, 重入同步与 recheck
          cur();
          mount(next);
        };
        mount(entryOf(sc, ctx, v));
        if (typeof sc.changed === "function") {
          const off = detach(ctx, sc.changed(ctx, v, recheck));
          acc.unshift(() => off());
        }
        return { recheck, dispose: () => { over = true; cur(); } };
      };

      const exec = (ins) => {
        switch (ins.op) {
          case "read": case "readOpt": case "await": {
            // await k (第 26 节) 只在分层的程序里: 走到它时 k 所在的层 inject 了 k, 与 read 相同
            if (ins.op === "await" && !plugin.freer) throw new Error(`await ${ins.key} outside a freer program`);
            const b = binding(ins.key, owned.get(ins.key));
            if (!b) {
              if (ins.op === "readOpt") return null;
              throw new Error(`cannot resolve ${ins.key}`);
            }
            if (b.port) {
              if (!b.port.read) throw new Error(`host port ${ins.key} cannot be read`);
              return b.port.read(b.service, ctx, config);
            }
            return b.F;
          }
          case "put": {
            let b = binding(ins.key, owned.get(ins.key));
            if (!b) throw new Error(`cannot resolve ${ins.key}`);
            const cell = { revoked: false, who: `${plugin.name} put ${ins.key}` };
            if (b.scoped) {
              // 键作用域的端口:贡献记下端口名(与 rt.js 相同),不按普通贡献检查
              const key = plugin.scope.key;
              if (!b.b) throw new Error(`cannot resolve ${key}`);
              const entry = { tag: kx.scope, value: seal({ port: ins.key, value: ins.value }, cell) };
              const target = b.b;
              target.C.push(entry);
              hooks.observe("put", ctx, key, ins.value);
              acc.unshift(() => {
                target.C = target.C.filter((e) => e !== entry);
                cell.revoked = true;
                hooks.observe("unput", ctx, key, ins.value);
              });
              return undefined;
            }
            if (b.port?.layer) {
              // 对象目标的 put 落到几个成员上,每个成员按自己的计数取 seq(与 rt.js 相同)
              const seq = (name) => { const s = lseq.get(name) ?? 0; lseq.set(name, s + 1); return s; };
              const undo = layers.putLayer(b.port.layer, { tag: kx.scope, seq, value: seal(ins.value, cell) });
              hooks.observe("put", ctx, ins.key, ins.value);
              acc.unshift(() => {
                undo();
                cell.revoked = true;
                hooks.observe("unput", ctx, ins.key, ins.value);
              });
              return undefined;
            }
            if (b.port) {
              if (!b.port.put) throw new Error(`host port ${ins.key} takes no put`);
              checkShape(ins.key, b.port.shapes, ins.value);
              const undo = b.port.put(b.service, seal(ins.value, cell), ctx, entryFiber);
              detach(ctx, undo); // owned 的从 fiber 上摘下;bare 的本来就不在 fiber 上
              hooks.observe("put", ctx, ins.key, ins.value);
              acc.unshift(async () => {
                await undo();
                cell.revoked = true;
                hooks.observe("unput", ctx, ins.key, ins.value);
              });
              return undefined;
            }
            checkContribution(ins.value); // 不合格的贡献 (带 tag、字段类型不对) 即被拒的操作, 加载失败
            const entry = { tag: kx.scope, value: seal(ins.value, cell) }; // 标记由适配层填 (H3)
            b.C.push(entry);
            hooks.observe("put", ctx, ins.key, ins.value);
            acc.unshift(() => {
              b.C = b.C.filter((e) => e !== entry);
              cell.revoked = true;
              hooks.observe("unput", ctx, ins.key, ins.value);
            });
            return undefined;
          }
          case "provide": {
            if (!plugin.provide.includes(ins.key) || portOf(plugin, ins.key)) throw new Error(`EConflict ${ins.key}`);
            const cell = { revoked: false, who: `${plugin.name} provide ${ins.key}` };
            const b = new Binding(seal(ins.value, cell));
            const exported = isExported(plugin, ins.key);
            const scoped = keys.mode === "scoped";
            // scoped:导出名提供在自己作用域的服务名上,经选择器以 svc(k) 交给依赖者;私有名同样按作用域
            const name = !exported ? svcPrivate(kx.scope, ins.key) : scoped ? svcExport(kx.scope, ins.key) : svc(ins.key);
            owned.set(ins.key, b);
            const publish = () => {
              const withdraw = detach(ctx, ctx.provide(name, b)); // 键已被占用时抛错,即 EConflict
              const known = providedKeys(rootOf(ctx));
              known.set(ins.key, (known.get(ins.key) ?? 0) + 1);
              if (exported && scoped) {
                candidates(rootOf(ctx), ins.key).set(name, plugin.exports?.[ins.key] ?? 0);
                ensureSelector(rootOf(ctx), ins.key);
              }
              hooks.observe("provide", ctx, ins.key, b);
              return async () => {
                await withdraw();
                if (exported && scoped) candidates(rootOf(ctx), ins.key).delete(name);
                const c = known.get(ins.key) - 1;
                if (c) known.set(ins.key, c); else known.delete(ins.key);
              };
            };
            const end = () => { cell.revoked = true; owned.delete(ins.key); };
            if (!shared) {
              const unpublish = publish();
              acc.unshift(async () => { await unpublish(); end(); });
              return undefined;
            }
            // 分层: 绑定在提供者 Active 时才看得见 (rt.js 的 visible), 分层的 Active 是程序走完 (最深一层也加载完)。
            // 所以先记下, 走完时才真的 provide; 走完以前自己读得到 (owned)。提供的插件不回卷, 走完以后一变就整个重新加载
            const item = { unpublish: null, run: () => { item.unpublish = publish(); } };
            shared.pubs.add(item);
            if (shared.done) item.run();
            acc.unshift(async () => { shared.pubs.delete(item); if (item.unpublish) await item.unpublish(); end(); });
            return undefined;
          }
          case "spawn": {
            if (ins.mount) {
              // 挂进作用域实例的上下文 (rt.js 的 I.mount, edsl/EDSL.md 10.59): 子 fiber 是那个上下文的插件, inject 的服务按它解析
              // (dsh 的 agent 上下文里 tools 是 agent 那一层). 生命仍由撤销栈管: 本 fiber 撤销时处置它; 实例先结束时它随实例的
              // 上下文一起处置 (本 fiber 依赖实例, 也在卸载), 撤销栈上的处置这时什么也不做
              const sc = plugin.scope;
              if (!sc?.def) throw new Error("mount outside a scoped child of a host scope");
              if (!sc.def.mount) throw new Error(`scope ${sc.def.name ?? ""} cannot mount child plugins`);
              const target = sc.def.ctxOf(sc.value);
              if (!target || typeof target.plugin !== "function") throw new Error("mount: the scope instance has no context");
              const child = target.plugin(toCordis(ins.plugin, ckx(`${kx.scope}/${spawns++}`)));
              const dispose = once(() => { if (!K().gone(child)) return child.dispose(); });
              acc.unshift(() => dispose());
              return undefined;
            }
            const child = ctx.plugin(toCordis(ins.plugin, ckx(`${kx.scope}/${spawns++}`)));
            const dispose = detach(ctx, child.dispose);
            acc.unshift(() => dispose());
            return undefined;
          }
          case "on": {
            const react = {
              name: `${plugin.name}/on:${String(ins.event)}`, host: plugin.host, inject, local, optional: [], provide: [],
              exports: {}, body: null,
            };
            // 作用域有两种:宿主定义的(defineScope,如 dsh 的 agent),与键作用域:宿主没有定义这个名字时,作用域
            // 实例 v 是键 `${name}#${v}`(与 rt.js 相同,即 Ext/Intersect.v 的条目键),反应子 fiber 把它加进 inject,
            // Cordis 自己的依赖与守卫管它的生命期;作用域端口的 put 落在这个键的绑定上
            const sc = ins.scope ? scopeOf(plugin, ins.scope.name) : null;
            if (ins.scope && !sc && plugin.host) throw new Error(`unknown scope ${ins.scope.name}`);
            watchLeave();
            const off = detach(ctx, ctx.on(ins.event, (arg) => {
              // 只投递给 Active 的 fiber(Events.v 的 deliver,PROPERTIES.md 3.4.1):进入 UNLOADING 时就不再收,不等撤销栈
              // 走到这条登记(Cordis 要等依赖者都卸载完才跑 disposer)
              if (!live()) return;
              // 分层时只投递给走完的程序 (rt.js 的 emit 只到 Active 的 fiber, 分层的 Active 是最深一层也走完了)
              if (shared && !(shared.done && !shared.reloading)) return;
              // 宿主插件的事件载荷是宿主的对象(如 agent),不冻结
              const a = plugin.host ? arg : freeze(arg);
              // 在途事件:反应子 fiber 的程序还没开始。本 fiber 离开 Active 时处置它们(watchLeave)
              const st = { started: false, dispose: null };
              let child = { ...react, body: function* () { st.started = true; inflight.delete(st); return yield* asGen(ins.handler(a)); } };
              const tag = `${kx.scope}/on:${String(ins.event)}#${reacts++}`;
              if (sc) {
                const v = ins.scope.of(a);
                if (!sc.alive(v)) return; // 作用域实例已经不在:目标为 ⊥,不加载
                const m = hostChild(sc, v, (e) => ({ ...child, scope: { def: sc, value: v, ports: ins.scope.ports, entry: e } }), tag);
                const end = detach(ctx, sc.watch(ctx, v, () => m.dispose()));
                acc.unshift(() => end());
                st.dispose = () => m.dispose(); inflight.add(st);
                return;
              }
              if (ins.scope) {
                const key = `${ins.scope.name}#${ins.scope.of(a)}`;
                child = { ...child, inject: [...inject, key], scope: { key, ports: ins.scope.ports } };
              }
              const fib = ctx.plugin(toCordis(child, ckx(tag)));
              const dispose = once(detach(ctx, fib.dispose));
              // 反应子 fiber 在 rt.js 的撤销栈上是 spawn 项: 有它在就不回卷、不接住失败
              const sh = shared, dec = once(() => { if (sh) sh.spawned--; });
              if (sh) sh.spawned++;
              acc.unshift(() => { dec(); return dispose(); });
              st.dispose = dispose; inflight.add(st);
            }));
            acc.unshift(() => off());
            return undefined;
          }
          case "emit": {
            // 发出事件 (rt.js 的 I.emit): Cordis 的 emit 同步调用登记着的监听器, EDSL 的反应在里面起子 fiber。
            // 宿主与别的插件的监听器也收到 (它们不经适配层, 只投递给 Active 管不到它们)
            if (typeof ins.event !== "string") throw new Error("emit: event must be a string");
            ctx.emit(ins.event, freeze(ins.value));
            return undefined;
          }
          case "resource": {
            const h = withCrash(onCrash, () => ins.mod.acquire(...ins.args.map(unwrap)));
            if (h !== null && typeof h === "object" && typeof h.then === "function") return { [PENDING]: h, mod: ins.mod };
            return commit(ins.mod, h);
          }
          case "ext": {
            if (!askers.has(plugin.name)) askers.set(plugin.name, new Map());
            // 分层时记根层的 fiber: 回答变了要整个重来 (rt.js 的 reconfigure 按组件 restart), 问的那一层可能已经随失败撤了
            askers.get(plugin.name).set(shared?.fiber ?? ctx.fiber, entryId(entry));
            const a = ins.req?.kind === "pluginConfig" ? askConfig(plugin.name, ins.req, entry) : askWorld(plugin.name, structuredClone(sourceReq(ins.req)), ctx, ins.watch === true);
            if (!a.settled) return { [EXT]: a };
            if (!a.ok) throw kinded(new Error(`external: ${a.why}`), "external");
            return a.value;
          }
          case "entry": {
            const sc = plugin.scope;
            if (!sc) throw new Error("entry outside a scoped child");
            if (sc.key) {
              const b = ctx[svc(sc.key)];
              if (!b) throw new Error(`cannot resolve ${sc.key}`);
              return b.F;
            }
            if (sc.entry === undefined) throw new Error("entry: the host scope describes no entries");
            return sc.entry;
          }
          case "data": {
            const fs = dataFields(root);
            if (!fs) throw new Error("data: the root has no data declaration");
            return freeze(structuredClone(dataNow(entry, fs)));
          }
          case "updateData": {
            // 写即更新 (rt.js 的 writeData 同一条路): 校验不过丢掉, 与当前相同什么也不做, 否则写进条目根的配置并重启它
            const fs = dataFields(root);
            // 条目的根没有数据声明: 写被拒, 同校验不过 (rt.js 的 writeData 交回 rejected, 不是失败)
            if (!fs) { K().report(ctx, new Error(`${plugin.name}: updateData rejected (the root has no data declaration)`)); return undefined; }
            const cur = dataNow(entry, fs);
            const next = { ...cur, ...unwrap(ins.patch) };
            if (!dataValid(fs, next)) { K().report(ctx, new Error(`${plugin.name}: updateData rejected`)); return undefined; }
            if (canon(next) === canon(cur)) return undefined;
            const config = { ...(entry.config ?? {}), edslData: structuredClone(next) };
            let r = dataWriter ? dataWriter(entry, config, ctx) : undefined;
            if (r === undefined) r = entry.update(config);
            if (r && typeof r.then === "function") r.then(undefined, (e) => K().report(ctx, e));
            return undefined;
          }
          case "fail":
            throw kinded(new Error(ins.why), "program");
          case "each": {
            // 按实例集合挂子 fiber (edsl/EDSL.md 10.34, Ext/Each.v): 每个现有实例一个成员, 按电平。
            if (!ins.scope || typeof ins.scope.name !== "string" || !Array.isArray(ins.scope.ports ?? []))
              throw new Error("each: scope must be { name, ports }");
            const sc = scopeOf(plugin, ins.scope.name);
            if (!sc && plugin.host) throw new Error(`unknown scope ${ins.scope.name}`);
            if (sc && (typeof sc.list !== "function" || typeof sc.appear !== "function"))
              throw new Error(`each ${ins.scope.name}: the host scope cannot list its instances`);
            const ports = ins.scope.ports ?? [];
            const base = {
              name: `${plugin.name}/each:${ins.scope.name}`, host: plugin.host, inject, local, optional: [], provide: [],
              exports: {},
            };
            const members = new Map(); // 键作用域: 实例名 -> true (成员一直留着); 宿主作用域: 实例对象 -> dispose
            const spawnMember = (child, tag) => {
              const fib = ctx.plugin(toCordis(child, ckx(`${kx.scope}/each:${tag}`)));
              const dispose = once(detach(ctx, fib.dispose));
              // 成员在 rt.js 的撤销栈上是 spawn 项, 同反应子 fiber
              const sh = shared, dec = once(() => { if (sh) sh.spawned--; });
              if (sh) sh.spawned++;
              acc.unshift(() => { dec(); return dispose(); });
              return dispose;
            };
            let sync;
            if (!sc) {
              // 键作用域: 实例是有可见提供者的 EDSL 键 `${name}#${i}` (与 rt.js 的 instances 相同)。成员 inject 条目键,
              // 实例不在时 Cordis 让它停在 PENDING (演算: 依赖缺席, Inactive), 实例再出现时重新加载; 所以成员不撤,
              // 只在本 fiber 卸载时随撤销栈撤销。一次 sync 实化所有缺成员的实例 (rt.js 一步一个, 终态相同)
              sync = () => {
                for (const i of keyInstances(ctx, ins.scope.name)) {
                  if (members.has(i)) continue;
                  members.set(i, true); // 先记下: ctx.plugin 同步发 internal/status, 会重入 sync
                  const key = `${ins.scope.name}#${i}`;
                  spawnMember({ ...base, name: `${plugin.name}/each:${key}`, inject: [...inject, key],
                    body: () => asGen(ins.handler(i)), scope: { key, ports } }, key);
                }
              };
            } else {
              // 宿主作用域 (如 dsh 的 agent): 实例是宿主的对象, Cordis 的依赖管不到它的生命期, 所以实例结束即撤成员
              // (与 on #:scope 的子 fiber 相同); 同一个对象不会再出现。列出现有实例靠宿主描述的 list, 新实例靠 appear
              // 条目 (I.entry) 是成员加载时的快照; 每次同步与宿主报告 changed 时重新取, 变了即按新快照重挂成员
              let n = 0;
              sync = (extra = []) => {
                for (const v of [...sc.list(ctx), ...extra]) {
                  if (!sc.alive(v)) continue;
                  if (members.has(v)) { members.get(v)?.recheck(); continue; }
                  members.set(v, null); // 先记下: ctx.plugin 同步发 internal/status, 会重入 sync
                  const m = hostChild(sc, v, (e) => ({ ...base, body: () => asGen(ins.handler(v)), scope: { def: sc, value: v, ports, entry: e } }),
                    `${kx.scope}/each:${ins.scope.name}#${n++}`);
                  members.set(v, m);
                  const end = detach(ctx, sc.watch(ctx, v, () => { members.delete(v); m.dispose(); }));
                  acc.unshift(() => end());
                }
              };
              const off = detach(ctx, sc.appear(ctx, (v) => { if (live()) sync([v]); }));
              acc.unshift(() => off());
            }
            const run = () => { if (live() && (!shared || (shared.done && !shared.reloading))) sync(); };
            for (const ev of ["internal/service", "internal/status"]) {
              const off = detach(ctx, ctx.on(ev, run));
              acc.unshift(() => off());
            }
            // 第一次同步在 fiber 变成 ACTIVE 时 (那次 internal/status); 只从 Active 的 fiber 实化, 同 rt.js 的 _each
            return undefined;
          }
          default:
            throw new Error(`bad instruction ${ins.op}`);
        }
      };
      // 资源自己结束 (rt.js 的 withCrash 与 Manager.crash, edsl/EDSL.md 10.56): 加载中的由指令循环在下一条指令前抛出
      // (种类 external), Active 的经 crashActive 记为失败并卸载. 撤销栈已经在跑 (dead) 时资源正被释放, 不算
      let crashed = null;
      const onCrash = (why) => {
        if (dead || crashed !== null) return;
        crashed = why;
        if (loaded) crashActive(ctx.fiber, why);
      };
      const crashCheck = () => { if (crashed !== null) throw kinded(new Error(`crash: ${crashed}`), "external"); };
      // 获取入撤销栈,交回程序的是不透明句柄(rt.js 的 handle)
      const commit = (mod, h) => {
        const token = resources.next++;
        const hd = handle(h, mod);
        resources.held.add(token);
        acc.unshift(() => {
          release(hd);
          resources.held.delete(token);
          try {
            mod.release(h);
            resources.released.push(token);
          } catch (e) {
            resources.leaked.push({ token, who: plugin.name, why: String(e?.message ?? e) });
          }
        });
        return hd;
      };

      // 分层 (第 30 节): 根层定下失败怎样传上来; 层的失败交给根, 整个插件失败, 同演算 (一处失败撤掉全部效应)
      const layered = !!plugin.freer;
      const failUp = layered ? (kx.layer ? kx.layer.fail : rootFailer(plugin, ctx, kx)) : null;
      const held = new Set(kx.layer?.held ?? []); // 每次加载一份: par 层在区域里往里加键, 重做时要从层描述里的那一份重新开始
      let node = layered ? (kx.layer ? kx.layer.node : plugin.body()) : null;
      const gen = layered ? null : plugin.body();
      let last, first = true;
      let shared = kx.layer?.shared ?? null;
      if (layered && !kx.layer) {
        // 没声明 rewind 的 freer 插件只在停在 await 时回卷 (rt.js 的 _rewindKeys): 加载完以后任何声明的依赖变了都整个重新加载。
        // 两处触发: 根看到依赖的解析变了 (包括程序没碰过的键); 完成的那一层因为它的键变了被撤 (它的撤销项)。shared 每次根加载新开
        shared = { done: false, reloading: false, spawned: 0, top: !kx.entry, fiber: ctx.fiber, pubs: new Set() };
        const names = [...cinject(plugin, [...plugin.inject, ...plugin.optional]), ...localInject(plugin, kx)];
        let seen = names.map((n) => ctx.get(n));
        // spawn 过 (还有活着的子 fiber) 时 rt.js 不回卷 (_rewindKeys): 任何声明的依赖变了都整个重新加载, 停着的、声明 rewind 的也是
        shared.whole = (done = shared.done) => {
          const never = shared.spawned > 0 || !shared.top || plugin.provide.length > 0; // rt.js 的 _rewindKeys 不回卷的情形
          if (!(never || (!plugin.rewind && done)) || shared.reloading || dead || K().gone(ctx.fiber)) return;
          shared.reloading = true;
          // 推到下一轮: 触发它的可能是 Cordis 正在撤某一层 (撤销项里), 不在 Cordis 的卸载中途重新加载
          setImmediate(() => { if (!dead && !K().gone(ctx.fiber)) K().reload(ctx.fiber); });
        };
        const off = rootOf(ctx).on("internal/service", () => {
          const now = names.map((n) => ctx.get(n));
          if (now.every((v, i) => v === seen[i])) return;
          seen = now;
          shared.whole();
        });
        acc.unshift(() => { off(); });
      }
      if (layered) {
        // 必需依赖缺了就不往前走 (rt.js: 目标要求声明的依赖都解析得到, 缺一个 fiber 就停着), 已有的效应不撤。
        // 在这里停下 (本层算加载完), 它们都回来时开一个续层, 从同一个节点接着跑; 续层不 inject 什么, 依赖换提供者不重跑它
        const req = [...cinject(plugin, plugin.inject), ...localInject(plugin, kx)];
        const missing = () => req.some((n) => ctx.get(n) === undefined);
        if (missing()) {
          const off = once(rootOf(ctx).on("internal/service", () => {
            if (dead || K().gone(ctx.fiber) || missing()) return;
            off();
            const layer = { node, held, key: "+", kind: "cont", spawns, reacts, fail: failUp, shared, frames: kx.layer?.frames ?? [], opHooks: kx.layer?.opHooks ?? [] };
            const fib = ctx.plugin(buildLayer(plugin, { ...kx, entry: kx.entry ?? ctx.fiber, root: kx.root ?? plugin, layer }));
            acc.unshift(once(detach(ctx, () => { if (!K().gone(fib)) return fib.dispose(); })));
          }));
          acc.unshift(() => off());
          crashCheck(); loaded = true; return;
        }
      }
      // 选择点: 本层开的与祖先层开的 (层描述里带下来的), 内层的在后
      const frames = kx.layer?.frames ? [...kx.layer.frames] : [];
      const self = layered ? {
        // 撤到 depth (本层这之后的效应与开的层都撤掉), 开续层从 handler 接着跑, 选择点只剩 outer。本层已经撤了就不接 (返回 false)
        catchTo(depth, handler, outer) {
          if (dead || K().gone(ctx.fiber)) return false;
          while (acc.length > depth) { const u = acc.shift(); try { u(); } catch (e) { K().report(ctx, e); } }
          const layer = { node: handler, held, key: "!", kind: "cont", spawns, reacts, fail: failUp, shared, frames: outer, opHooks };
          const fib = ctx.plugin(buildLayer(plugin, { ...kx, entry: kx.entry ?? ctx.fiber, root: kx.root ?? plugin, layer }));
          acc.unshift(once(detach(ctx, () => { if (!K().gone(fib)) return fib.dispose(); })));
          return true;
        },
      } : null;
      const ctl = (op) => { if (op.op === "try") frames.push({ owner: self, depth: acc.length, handler: op.handler }); else frames.pop(); };
      // par 区域 (第 30.3 节): rt.js 把一个 par 区域当作一步, 回卷撤到区域里或者区域是撤销栈顶 (之后没有别的项) 时整个区域撤掉
      // (keptBy 的 acc[0].par)。分层时一个区域开一层 (kind par): 区域里碰到的键不另开层, 本层看着它们, 变了就重做本层;
      // 区域走完以后, 某个依赖变了, 回卷要撤掉区域之后 (本层与更深的层) 执行过的每一条指令时, 区域就成了栈顶, 也重做本层。
      // 哪些指令要撤, 按执行它的那一层持有的键判断 (那一层或更上面的层 inject 了变了的键, 它就随之重做), 在变化的那一刻算清,
      // 不等 Cordis 真的撤完; catch 撤掉的指令不算 (rt.js 的 catch 不看区域是不是栈顶)。
      // opHooks: 祖先里各 par 层的登记, 每执行一条指令各记一项 (执行它的层持有的键), 撤销时去掉
      const opHooks = [...(kx.layer?.opHooks ?? [])];
      if (layered && kx.layer?.kind === "bar") {
        // 屏障层: 撤销栈上有了不是 put/读 的项, rt.js 的回卷要撤到它下面, 不管变的是哪个依赖。所以本层看着全部声明的依赖,
        // 任何一个变了就从屏障那条指令重做本层 (必需的缺了, 重做时停在层首, 回来时开续层, 同 rt.js 等变了的键回来)
        const names = [...cinject(plugin, [...plugin.inject, ...plugin.optional]), ...localInject(plugin, kx)];
        let seen = names.map((n) => ctx.get(n)), again = false;
        const off = rootOf(ctx).on("internal/service", () => {
          const now = names.map((n) => ctx.get(n));
          if (now.every((v, i) => v === seen[i])) return;
          seen = now;
          if (again || dead || K().gone(ctx.fiber)) return;
          again = true;
          setImmediate(() => { if (!dead && !K().gone(ctx.fiber)) K().reload(ctx.fiber); });
        });
        acc.unshift(() => off());
      }
      let region = null;
      if (layered && kx.layer?.kind === "par") {
        region = { keys: new Set(), ended: false, after: new Set(), again: false, barrier: false };
        const parNode = node;
        node = chainFreer(parNode.op.branches, (v) => { region.ended = true; return parNode.next(v); });
        const redo = () => {
          if (region.again || dead || K().gone(ctx.fiber)) return;
          region.again = true;
          setImmediate(() => { if (!dead && !K().gone(ctx.fiber)) K().reload(ctx.fiber); });
        };
        opHooks.push((h) => {
          if (!region.ended) return null;
          const item = { held: h };
          region.after.add(item);
          return () => { region.after.delete(item); };
        });
        const names = [...cinject(plugin, [...plugin.inject, ...plugin.optional]), ...localInject(plugin, kx)];
        const keyOf = new Map([...plugin.inject, ...plugin.optional].map((k) => [cname(plugin, k), k]));
        let seen = names.map((n) => ctx.get(n));
        const off = rootOf(ctx).on("internal/service", () => {
          const now = names.map((n) => ctx.get(n));
          const changed = names.filter((n, i) => now[i] !== seen[i]);
          seen = now;
          if (changed.length === 0) return;
          const ks = changed.map((n) => keyOf.get(n));
          if (region.barrier || ks.some((k) => region.keys.has(k))) { redo(); return; } // 区域里有屏障: 什么变了都撤到区域下面
          if (region.ended && [...region.after].every((it) => ks.some((k) => it.held.has(k)))) redo();
        });
        acc.unshift(() => off());
      }
      // 能接住的失败 (同 rt.js 的 _catchable): 顶层插件、不提供、没有活着的 spawn、失败是程序失败或操作失败
      const catchable = (e) => layered && frames.length > 0 && shared?.top && shared.spawned === 0 && plugin.provide.length === 0 &&
        (e?.kind === "program" || e?.kind === "operation");
      try {
      while (true) {
        let ins;
        if (layered) {
          if (!first) { try { node = node.next(last); } catch (e) { throw kinded(e, "program"); } }
          first = false;
          const inRegion = region !== null && !region.ended;
          try { node = freerStep(node, ctl, !inRegion); } catch (e) { throw kinded(e, "program"); }
          if (!node.done && node.op.op === "par") {
            // 区域开一层, 从 par 节点接着跑; 本层到此加载完
            const layer = { node, held, key: "||", kind: "par", spawns, reacts, fail: failUp, shared, frames: [...frames], opHooks };
            const fib = ctx.plugin(buildLayer(plugin, { ...kx, entry: kx.entry ?? ctx.fiber, root: kx.root ?? plugin, layer }));
            acc.unshift(once(detach(ctx, () => { if (!K().gone(fib)) return fib.dispose(); })));
            crashCheck(); loaded = true; return;
          }
          if (node.done) {
            const sh = shared;
            if (sh) {
              sh.done = true;
              acc.unshift(() => { const was = sh.done; sh.done = false; if (was) sh.whole(true); });
              // 走完了: 先前记下的 provide 现在才让别人看见 (占用冲突这时才报, 整个插件失败)
              for (const it of sh.pubs) if (!it.unpublish) { try { it.run(); } catch (e) { failUp(kinded(e, "operation")); break; } }
            }
            crashCheck(); loaded = true; return;
          }
          ins = node.op;
          if (BARRIER_OPS.has(ins.op)) {
            if (inRegion) region.barrier = true;
            else if (kx.layer?.kind !== "bar") {
              // 第一次遇到屏障: 开屏障层, 从这条指令接着跑, 它持有全部声明的依赖 (之后碰键不再开层); 本层到此加载完
              const all = new Set([...plugin.inject, ...plugin.optional, ...(plugin.local ?? [])]);
              const layer = { node, held: all, key: "#", kind: "bar", spawns, reacts, fail: failUp, shared, frames: [...frames], opHooks };
              const fib = ctx.plugin(buildLayer(plugin, { ...kx, entry: kx.entry ?? ctx.fiber, root: kx.root ?? plugin, layer }));
              acc.unshift(once(detach(ctx, () => { if (!K().gone(fib)) return fib.dispose(); })));
              crashCheck(); loaded = true; return;
            }
          }
          const k = touched(plugin, ins);
          if (k !== null && !held.has(k) && region !== null && !region.ended) { held.add(k); region.keys.add(k); } // 区域里: 本层看着它
          if (k !== null && !held.has(k)) {
            // 第一次碰 k: 开一层, 从这个节点接着跑; 本层到此加载完
            const layer = { node, held: new Set([...held, k]), key: k, kind: plugin.optional.includes(k) && ins.op !== "await" ? "opt" : "req", spawns, reacts, fail: failUp, shared, frames: [...frames], opHooks };
            const fib = ctx.plugin(buildLayer(plugin, { ...kx, entry: kx.entry ?? ctx.fiber, root: kx.root ?? plugin, layer }));
            acc.unshift(once(detach(ctx, () => { if (!K().gone(fib)) return fib.dispose(); })));
            crashCheck(); loaded = true; return;
          }
          if (ins.op === "await" && binding(ins.key, owned.get(ins.key)) === undefined) {
            // 可选键先被可选读过 (这一层是看它的外壳), 现在不在: 停在这里, 它出现时外壳从那一读重开这一层
            crashCheck(); loaded = true; return;
          }
        } else {
          let r;
          try { r = gen.next(last); } catch (e) { throw kinded(e, "program"); }
          if (r.done) { crashCheck(); loaded = true; return; }
          ins = r.value;
        }
        try { last = exec(ins); } catch (e) { throw kinded(e, "operation"); }
        if (layered && ins.op === "spawn" && shared) { shared.spawned++; acc.unshift(() => { shared.spawned--; }); }
        if (layered && ins.op !== "fail") for (const h of opHooks) { const u = h(held); if (u) acc.unshift(u); }
        if (last !== null && typeof last === "object" && EXT in last) {
          // 外部读取在等回答 (rt.js 同一处): 回答到来后继续, 拒绝即加载失败 (种类 external)
          const a = last[EXT];
          await a.done;
          if (!a.ok) throw kinded(new Error(`external: ${a.why}`), "external");
          last = a.value;
        }
        if (last !== null && typeof last === "object" && PENDING in last) {
          // 异步获取(rt.js 的 Manager.step 同一处):等回答,到来后提交;拒绝即加载失败。这次迭代落地之前
          // Cordis 不会跑 disposer(卸载先等在途的迭代),所以获取总是先进撤销栈,再由卸载释放,不需要补偿。
          // 万一这个前提不成立(disposer 已经跑过),就大声报错,而不是悄悄兜底。
          const { mod } = last;
          let value;
          try { value = await last[PENDING]; } catch (e) { throw kinded(new Error(`acquire: ${e?.message ?? e}`), "operation"); }
          if (dead) throw new Error(`${plugin.name}: the undo stack ran while an acquisition was in flight`);
          last = commit(mod, value);
        }
        crashCheck();
        yield; // 一条指令一次迭代,Cordis 在下一次 next 之前检查 epoch
      }
      } catch (e) {
        if (!dead && catchable(e)) {
          // 接住: 开选择点的是本层就当场撤、开续层; 是祖先层就推到下一轮 (它要撤掉本层, 不在本层的加载中途撤)
          const top = frames[frames.length - 1], outer = frames.slice(0, -1);
          if (top.owner === self) { if (self.catchTo(top.depth, top.handler, outer)) { loaded = true; return; } }
          // 推后时开选择点的那一层已经撤了: 本层也随它撤了 (回卷或整个重新加载), 这次失败作废, 什么也不做
          else { setImmediate(() => top.owner.catchTo(top.depth, top.handler, outer)); loaded = true; return; }
        }
        if (layered && !dead) failUp(e, !kx.layer); // 根层自己的失败也要 ViewFail: 根不 inject 依赖, Cordis 看不见它们变
        throw e;
      }
    })();
  };
}

// 有可选依赖的插件:外壳按在场集 spawn 内层
function makeShell(plugin, kx) {
  return (ctx, config) => {
    checkFiber(ctx.fiber);
    let cur = null, curSet = null, queue = Promise.resolve(), dead = false;
    const watched = kx.layer ? [kx.layer.key] : plugin.optional; // 分层的可选键层只看它自己的键
    const presentSet = () => watched.filter((k) => ambient(plugin, k) || ctx.get(cname(plugin, k)) !== undefined);
    const same = (a, b) => a.length === b.length && a.every((k, i) => k === b[i]);
    // 换内层是一串异步动作,排成队列;外壳卸载时先停队列,再卸载当前的内层。
    // 内层的 disposer 从外壳 fiber 上摘下,只由这里负责,否则外壳卸载后排队的任务还可能再 spawn 一个。
    const sync = () => {
      queue = queue.then(async () => {
        if (dead) return;
        const s = presentSet();
        if (curSet && same(s, curSet)) return;
        if (cur) { const c = cur; cur = null; await c(); }
        if (dead) return;
        curSet = s;
        const inject = kx.layer ? cinject(plugin, s) : [...cinject(plugin, [...plugin.inject, ...s]), ...localInject(plugin, kx)];
        const inner = ctx.plugin({ name: plugin.name, inject, apply: makeApply(plugin, s, { ...kx, entry: kx.entry ?? ctx.fiber }) }, config);
        cur = detach(ctx, inner.dispose);
      }).catch((e) => K().report(ctx, e));
    };
    ctx.on("internal/service", sync);
    ctx.on("internal/status", sync);
    const offVolatile = kx.entry ? null : watchVolatile(ctx); // 外壳是条目的根
    sync();
    return async () => {
      dead = true;
      offVolatile?.();
      await queue;
      if (cur) { const c = cur; cur = null; await c(); }
    };
  };
}

// 私有依赖交给 Cordis 的 inject:祖先私有服务的名字
const localInject = (plugin, kx) => (plugin.local ?? []).map((k) => kx.env.get(k) ?? unresolvedLocal(k));

// toCordis(plugin, { instance }):根插件,实例 id 默认插件名;spawn 与反应时适配层自己传 { scope, env }。
// 不带选项的调用按插件对象缓存(同一个对象交给 Cordis 两次是同一个插件)。
const cache = new WeakMap();
function toCordis(plugin, opts) {
  cordisProfile();
  if (!opts) {
    let p = cache.get(plugin);
    if (!p) { p = build(plugin, { scope: plugin.name, env: new Map() }); cache.set(plugin, p); }
    return p;
  }
  return build(plugin, { scope: String(opts.scope ?? opts.instance ?? plugin.name), env: opts.env ?? new Map(), entry: opts.entry ?? null, root: opts.root ?? null });
}
function build(plugin, kx) {
  if (plugin.freer) return buildLayer(plugin, kx);
  const inject = [...cinject(plugin, plugin.inject), ...localInject(plugin, kx)];
  const apply = plugin.optional.length ? makeShell(plugin, kx) : makeApply(plugin, [], kx);
  apply.edsl = plugin; // spawn 时每次新建插件对象 (作用域不同); 观察者经它认出是哪个 EDSL 程序
  return { name: plugin.name, inject, apply };
}

// 分层 (第 30 节): 根层 inject 为空; 层 kx.layer = { node, held, key, kind, spawns, reacts, fail, shared }, kind 是 req (inject k)、
// opt (只看 k 的外壳) 或 cont (必需依赖缺过之后的续层, inject 为空)。私有依赖的层 inject 祖先私有服务的名字
function buildLayer(plugin, kx) {
  const L = kx.layer;
  let inject = [], apply;
  if (!L || L.kind === "cont" || L.kind === "par" || L.kind === "bar") apply = makeApply(plugin, [], kx); // 根层、续层、par 层与屏障层不 inject 依赖
  else if (L.kind === "opt") apply = makeShell(plugin, kx);
  else {
    inject = [(plugin.local ?? []).includes(L.key) ? kx.env.get(L.key) ?? unresolvedLocal(L.key) : cname(plugin, L.key)];
    apply = makeApply(plugin, [], kx);
  }
  apply.edsl = plugin;
  return { name: L ? `${plugin.name}~${L.key}` : plugin.name, inject, apply };
}

// 分层插件的失败 (第 30 节): 某层失败时根以同一个错误失败 (K().crash), 卸载撤掉所有层的效应, 同演算里整个 fiber 失败。
// 根不 inject 依赖, Cordis 的视图里没有它们, 所以 ViewFail 由这里做: 记下失败时各依赖的服务, 之后任何一个变了就清除失败、
// 重新加载 (K().reload)。监听挂在根上下文上 (fork 不给不 live 的 fiber 投递事件, 第 29.3 节)
function rootFailer(plugin, ctx, kx) {
  const root = ctx.fiber;
  const names = [...cinject(plugin, [...plugin.inject, ...plugin.optional]), ...localInject(plugin, kx)];
  let armed = false;
  // own: 根层自己失败 (它接着把错误抛给 Cordis, Cordis 记下失败), 这里只看依赖, 不再 crash
  return (err, own = false) => {
    if (armed || K().gone(root)) return;
    armed = true;
    const snap = () => names.map((n) => ctx.get(n));
    const was = snap();
    if (!own) K().crash(root, err);
    const off = rootOf(ctx).on("internal/service", () => {
      if (K().gone(root) || K().failure(root) === null) { off(); armed = false; return; }
      const now = snap();
      if (now.every((v, i) => v === was[i])) return;
      off(); armed = false;
      K().reload(root);
    });
  };
}

// 观察:键 k 当前的贡献(提供者 Active 时),与 rt.js 的 Manager.contributions 相同。不给 scope 是导出名当前的解析
// (选择器的别名);给了 scope 就看那个作用域自己提供的(私有名或导出名)
function contributions(ctx, key, scope) {
  const b = scope === undefined ? ctx.get(svc(key)) : ctx.get(svcPrivate(scope, key)) ?? ctx.get(svcExport(scope, key));
  return b ? b.C.map((e) => e.value) : null;
}

module.exports = { useCordis, cordisProfile, I, payload, useGate, usePatient, useVoidOnLeave, toCordis, keepData, useDataWriter, contributions, conflicts, useKeys, useWorld, forgetWorld, reconfigure, failureKind, resources, svc, hooks, Binding, definePort, defineScope };
