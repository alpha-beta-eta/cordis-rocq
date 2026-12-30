"use strict";
// cordis.js — 把 EDSL 生成的插件放到真实的 Cordis 上运行(适配层)。
//
// 生成的插件与 rt.js 用同一种形状:{ name, inject, optional, provide, body },body 是交出指令 I.* 的生成器。
// toCordis(plugin) 把它变成 Cordis 插件 { name, inject, apply },不引用 Cordis 本身,只用 apply 收到的 ctx。
//
// 支持的 Cordis 按代际分两条线(edsl/FREER.md 第 28、29、33、37 节;版本表在 cordis-versions.js):
//   通用线  dsh 带的 @deepseek-ai/cordis@4.2.1 (dsh 9e7a095, 0.3.0-rc.4)、上游 cordis@4.0.0-rc.16 (8dece7f);
//   fork 线 私有 fork 的 cordis@4.0.0-rc.16+fork.13、换上 fork 核心的 dsh 兼容包 @deepseek-ai/cordis@4.2.1+fork.14。
// 下面说的 Cordis 与演算的差别、碰内部的几处都是通用线的; fork 线见 FORK_KERNEL 与 nativeFreer。
// 碰 Cordis 内部的几处都经按代际的内核 K() 走,下面写的是共同的做法,括号里注明各代的内部。fork 的内核只用公开接口:
// 演算要的语义(失败按视图记录、串行撤销、可选依赖、回卷)在 fork 里,适配层在 fork 上不碰任何私有成员(第 33 节)。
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
//     一项也不撤销(held);作用域实例不是 EDSL 的 fiber,Cordis 上做不到这一点,见 edsl/PROTOTYPE.md 10.9。
//     按实例集合挂子 fiber I.each({ name, ports }, h)(edsl/PROTOTYPE.md 10.34、10.44):作用域的每个现有实例一个成员,按电平,
//     插件之后才装、早已出现的实例也有。键作用域的实例是有可见提供者的 EDSL 键 `${name}#${i}`,成员 inject 它,实例不在时
//     停在 PENDING,不撤;宿主作用域的实例由宿主描述的 list 列出、appear 报告,实例结束即撤成员。
//     实例条目 I.entry()(edsl/PROTOTYPE.md 10.49):带作用域的子 fiber(each 的成员与 on 的作用域子 fiber)读所在实例的条目。
//     键作用域读条目键 svc(`${name}#${i}`) 的冻结部分,条目重新提供时 Cordis 重载子 fiber;宿主作用域读宿主描述的
//     entry(ctx, 实例) 在子 fiber 加载时的快照,宿主描述的 changed(ctx, 实例, cb) 报告条目可能变了,适配层重新取,
//     不同即撤下子 fiber 按新快照重挂(演算里就是条目键重新提供、子 fiber 重新加载)。
// 贡献与提供的值经 rt.js 的 seal 包装,撤销时作废(宿主缓存的闭包随之失效)。

const { I, payload, useGate, freeze, seal, handle, release, unwrap, checkContribution, resolveContrib, chainContrib, canon,
  dataFields, dataValid, dataRecover, withCrash, sourceReq, withSources, staleSource, checkConfig } = require("./rt.js");
// 指令碰到的依赖键 (fork 线的包据此记访问): 读、可选读、等待与 put 的键, 只算声明在 inject、optional、local 里而且不是环境端口的
const LAYER_OPS = new Set(["read", "readOpt", "await", "put"]);
const touched = (plugin, ins) => {
  if (!LAYER_OPS.has(ins.op) || typeof ins.key !== "string") return null;
  const k = ins.key;
  if (plugin.scope && plugin.scope.ports.includes(k)) return null;
  if (!plugin.inject.includes(k) && !plugin.optional.includes(k) && !(plugin.local ?? []).includes(k)) return null;
  return ambient(plugin, k) ? null : k;
};
// 回卷不跨过的项 (rt.js 的 keptBy 只留 put、读与不碰键的资源、on 登记): 回卷撤到它下面, 所以 fork 线上它们的 effect 碰全部声明的依赖
// (屏障)。资源与 on 不在这里: 它们不碰键 (edsl/FREER.md 32 节)
const BARRIER_OPS = new Set(["each", "provide", "layer"]);
const layers = require("./layers.js");
const versions = require("./cordis-versions.js");

// 所用的 Cordis(edsl/FREER.md 第 28 节)。适配层碰 Cordis 的内部,只对版本表里标了支持的版本成立,所以先认人:
// 身份 { name, version } 来自 useCordis 或 edsl/register.mjs(加载钩子选了哪份 Cordis,就记下它的 package.json);
// 两样都没有时 (真实的 dsh 宿主里, 插件由宿主的加载器 import, 没有加载钩子) 从宿主进程认: hostCordis;
// Fiber 来自 useCordis 的参数,或按身份里的入口 require(与插件、宿主 import 到的是同一个模块实例)。
// 版本不在表里、实物的代际与版本对不上、或适配层不支持这个版本,toCordis 就抛错;apply 时再核对
// fiber 是不是这份 Cordis 的(两份 Cordis 混用时对不上)
let declared = null, profile = null;
function useCordis(id) { declared = id; profile = null; return cordisProfile(); }
function cordisProfile() {
  if (profile) return profile;
  const id = declared ?? globalThis[Symbol.for("cordis-edsl.cordis")] ?? hostCordis();
  if (!id) throw new Error("cordis.js: 不知道用的是哪个 Cordis: 先 useCordis({ name, version, Fiber }), 或经 edsl/register.mjs 运行, 或在 dsh 宿主里加载");
  const Fiber = id.Fiber ?? (id.entry ? require(id.entry).Fiber : undefined);
  if (typeof Fiber !== "function") throw new Error(`cordis.js: 拿不到 ${id.name}@${id.version} 的 Fiber`);
  profile = Object.freeze({ ...versions.identify(id, Fiber.prototype, "adapter"), Fiber, from: id.source ?? null, entry: id.entry ?? null });
  return profile;
}
// 宿主进程用的 Cordis: 从宿主入口 (process.argv[1], 取真实路径, npx 的 .bin 是符号链接) 往上解析 @deepseek-ai/cordis 或 cordis,
// 读它的 package.json。插件拿到的 fiber 是不是这一份, apply 时 checkFiber 照样核对。Cordis 包是纯 ESM, 这里 require 它
// (Node 的 require(esm)) 拿到的与宿主 import 的是同一个模块实例
function hostCordis() {
  const main = process.argv[1];
  if (!main) return null;
  const fs = require("node:fs"), path = require("node:path");
  let real;
  try { real = fs.realpathSync(main); } catch { return null; }
  const req = require("node:module").createRequire(real);
  for (const name of ["@deepseek-ai/cordis", "cordis"]) {
    let pj;
    try { pj = req.resolve(`${name}/package.json`); } catch { continue; }
    const pkg = JSON.parse(fs.readFileSync(pj, "utf8"));
    if (pkg.name !== name) continue;
    return { name, version: pkg.version, entry: req.resolve(name), source: `宿主进程 (${real}) 解析到的 ${path.dirname(pj)}` };
  }
  return null;
}
function checkFiber(fiber) {
  const p = cordisProfile();
  if (!(fiber instanceof p.Fiber)) throw new Error(`cordis.js: 这个 fiber 不是 ${p.key} 的 (混用了两份 Cordis)`);
}

// 内核:适配层碰 Cordis 内部的那几处,按代际各写一份(edsl/FREER.md 第 29 节)。别处只经 K() 碰 Cordis 的 fiber:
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
// 上游 rc.16(8dece7f):失败记在 _failure = { reason },生命周期由 _advance 推进,卸载完调 _advanceInactive。
// 上游的失败一直留到 restart、update 或替换;演算的 ViewFail 是视图变了就清除。所以在 _advanceInactive 后补一步:原来的推进
// 停在 FAILED 时,失败的视图(这次加载 commit 的绑定)与现在暂存的绑定不同,就清除失败,再推进一次(齐了就重新加载,缺了就停在
// PENDING)。先到 FAILED 再清除,与演算的先 L-Unloaded 再 VClear 一致,对拍的重放据 FAILED -> PENDING/LOADING 认出 VClear。
// 卸载完的那次推进也走这里,所以失败的加载卸载期间视图变了,不用另外等。fork 在核心里这样做(第 33 节)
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
// fork 的内核 (edsl/FREER.md 第 33 节): 只用公开接口, 不碰任何私有成员。演算要的语义在 fork 里:
//   - 失败按视图记录 (依赖换了实现或消失就清除) 是核心自己的, viewFail 什么也不做;
//   - 外部失败用 fiber.fail, 报告用 fiber.report, 失败的原因从 snapshot 读;
//   - 可选依赖用核心的 optional 与 fiber.present (build), freer 程序交给 fork 的 @cordisjs/freer (nativeFreer)。
// fork 的 f99ab14 (分支 fix/skip-hooks-of-inactive-fibers; 线性 main 上是 5f4539d) 让不再 live 的 fiber 的监听器收不到任何事件 (离开 ACTIVE 即停止投递, 不等依赖者卸载), 本 fiber 进入
// UNLOADING 的那条 internal/status 因此到不了它自己挂的监听器: 看自己离开的监听挂在根上下文上 (根 fiber 一直 live)
const FORK_KERNEL = {
  native: true,
  is: (f, name) => f.state === name,
  live: (f) => f.isLive,
  gone: (f) => f.isDisposed,
  detach(ctx, dispose) { ctx.fiber.leak(dispose); return dispose; },
  // 核心的 ExternalError (资源自己结束、fiber.external 的拒绝) 是外部失败 (errors/AsyncKind.v 的 external)
  failure: (f) => {
    const s = f.snapshot;
    if (s.state !== "FAILED") return null;
    const r = s.reason ?? null;
    if (r !== null && typeof r === "object" && r.kind === undefined && freerPackage().ExternalError.is(r)) {
      // 适配层的资源经 fiber.hold 的 end 结束: 原因是适配层的外部失败 (crash: ...), 报它, 与通用线相同
      if (r.what === "resource" && r.cause?.kind === "external") return r.cause;
      r.kind = "external";
    }
    return r;
  },
  viewFail: () => {},
  crash: (f, err) => { f.fail(err); },
  reload(f) { if (!f.isDisposed) f.restart(); },
  // 条目当前的有效配置 (同 dsh 一代的 _effectiveConfig: 经 Config 校验, 带默认值, volatile 字段是引用)。rc.16 一代核心不公开校验后的
  // 配置 (fiber.config 是原始的, 没有默认值), 条目根的 apply 收到的就是它, nativeFreer 在那里记下 (entryConfigs); 就地提交的
  // volatile 字段写进的正是这些引用 (runtime/dsh-fork.js 的 plugEntry), 普通更新重启时 apply 收到新的又记下
  config: (entry) => entryConfigs.get(entry) ?? entry.config,
  report(ctx, err) { ctx.fiber.report(err); },
  selfStatus: (ctx, cb) => rootOf(ctx).on("internal/status", cb),
};
// dsh 换上 fork 核心的兼容包: 核心是 fork 的, 走 fork 线; 只是兼容层把 fiber.state 换成了 4.2 的数, 状态名从快照读
const DSH_ON_FORK_KERNEL = { ...FORK_KERNEL, is: (f, name) => f.snapshot.state === name };
// fork 一代 (rc.16+fork.13): fork 线的后端 (edsl/FREER.md 第 33 节), 外部读取另走 forkExt
// dsh-4.3 用同一个内核: 适配层碰的内部 (_disposables、_setEpoch、_error、_revision、_refresh、_effectiveConfig、_unload) 与 4.2.1 相同,
// 差别只在 _unload 里多等在途的 fiber.task, 适配层不用 task (逐项核对见 edsl/FREER.md 第 38 节)
const KERNELS = { "dsh-4.2": DSH_KERNEL, "dsh-4.3": DSH_KERNEL, "upstream-rc16": RC16_KERNEL, "fork-rc16": FORK_KERNEL, "dsh-on-fork": DSH_ON_FORK_KERNEL };
let kernelOf = null;
function K() {
  const p = cordisProfile();
  if (kernelOf?.key !== p.key) kernelOf = { key: p.key, k: KERNELS[p.generation] };
  if (!kernelOf.k) throw new Error(`cordis.js: 没有 ${p.generation} 一代的内核`);
  return kernelOf.k;
}

const svc = (k) => "edsl_" + String(k).replace(/[^A-Za-z0-9_]/g, "_");

// 键卫生(edsl/PROTOTYPE.md 10.18):导出名还是 svc(k),在 Cordis 里一个名字只能有一个提供者,所以导出名有多个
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

// fiber 公布了它的贡献:Active(UPDATING 仍在提供服务,也算;dsh 一代没有这个状态)。fork 线上停在 await 的 freer 程序,核心的
// fiber 已是 ACTIVE,程序却没走完,在演算里还在加载:走完没有看 nats 里的 done。done 只在 LOADING 期间变成真,所以
// 公布总伴随一次状态变化
const ready = (f) => (K().is(f, "ACTIVE") || K().is(f, "UPDATING")) && nats.get(f)?.shared.done !== false;
// EDSL 键的服务值:冻结部分 F 与贡献多重集 C(每项 { tag, fiber, value },tag 是贡献者 fiber 的作用域)。resolve 与 chain 是
// 贡献键的推导(与 rt.js 的 Manager.resolve、chain 是同一份实现,edsl/PROTOTYPE.md 10.19)。
// 对外可见的只有已公布的贡献,给了 tag 时加上这个标记自己的(与 rt.js 的 Manager.published 相同,docs/extensions/PUBLISH.md);
// C 本身仍是全部贡献。
class Binding {
  constructor(F, root) { this.F = F; this.C = []; this.root = root; this.listeners = new Set(); this.shown = new Set(); this.off = null; }
  published(tag = null) { return this.C.filter((e) => ready(e.fiber) || (tag !== null && e.tag === tag)); }
  contributions({ tag = null } = {}) { return this.published(tag).map((e) => e.value); }
  resolve(name, { public: pub = false, tag = null } = {}) { return resolveContrib(this.published(tag), tag, name, pub); }
  chain(name, { public: pub = false, tag = null } = {}) { return chainContrib(this.published(tag), name, pub); }
  add(entry) { this.C.push(entry); this.changed(entry.fiber); }
  remove(entry) { this.C = this.C.filter((e) => e !== entry); this.changed(entry.fiber); }
  // 已公布的贡献变了就通知:fiber 提交时一次,离开时一次,已经 Active 的 fiber 增删时各一次。加载中与卸载中的增删不通知。
  // 绑定撤下后不再通知。返回 off。监听挂在根上:fork 上 fiber 自己的监听器收不到自己离开的那次事件
  onChange(listener) {
    const l = () => listener();
    this.listeners.add(l);
    if (!this.off) {
      this.shown = new Set(this.C.map((e) => e.fiber).filter(ready)); // shown: 监听者已经知道公布了的 fiber
      this.off = K().detach(this.root, this.root.on("internal/status", (f) => {
        if (this.shown.has(f) !== ready(f) && this.C.some((e) => e.fiber === f)) this.changed(f);
      }));
    }
    return () => { if (this.listeners.delete(l) && !this.listeners.size) this.close(); };
  }
  changed(f) {
    if (!this.off) return;
    const was = this.shown.has(f), now = ready(f);
    if (now) this.shown.add(f); else this.shown.delete(f);
    if (was || now) for (const l of [...this.listeners]) l();
  }
  close() { this.listeners.clear(); this.shown.clear(); const off = this.off; this.off = null; off?.(); }
}

// 宿主端口:host -> key -> { service: 宿主的服务名或 null(环境端口), shapes: put 值的形状或 null,
//                             put?(service, value, ctx) -> disposer, read?(service, ctx, config) -> value }
// (config: 根插件收到的 Cordis 配置; 有可选依赖时外壳原样交给内层)
const hosts = new Map();
function definePort(host, key, port) {
  if (!hosts.has(host)) hosts.set(host, new Map());
  hosts.get(host).set(key, port);
}
// 宿主的作用域:host -> name -> { ctxOf(v), alive(v), onEnd(ctx, v, end) -> off, ports: { name: port } }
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
const CLAIM = Symbol("edsl.claim"); // fork 线: 发出的异步获取由 acquire 指令认领, 没认领的由发出它的 effect 撤销时释放

// 外部读取 (errors/Async.v 的 EExt, edsl/PROTOTYPE.md 10.20): 与 rt.js 相同, 世界 world(组件名, 请求) 给回答 (可以是 promise),
// undefined 或抛错是拒绝; 按 (组件, 请求的规范序列化) 记住回答, 一次运行里同一个请求同一个回答. useWorld 换世界
// (连同记住的回答一起清掉), forgetWorld(组件名) 让这个组件下次重新问 (编排者替换组件时用).
// 世界的第三个参数是提问的 fiber 的 ctx (edsl/PROTOTYPE.md 10.57): 宿主据此找它的服务 (dsh 的世界读设置要 settings), 不是语义的一部分,
// 回答仍只由请求与外部世界决定; 重新问 (reconfigure) 时交的是第一次提问的那个 ctx.
const EXT = Symbol("edsl.ext");
// w 是包了来源请求的世界 (rt.js 的 withSources, edsl/PROTOTYPE.md 10.61): { kind: "source" } 由资源模块作答, 其余交给 world
const worldState = { world: null, w: withSources(null), answers: new Map() };
function useWorld(world) {
  forkForget(null);
  for (const a of worldState.answers.values()) unwatch(a);
  const old = { ...worldState };
  worldState.world = world; worldState.w = withSources(world); worldState.answers = new Map();
  return () => { worldState.world = old.world; worldState.w = old.w; worldState.answers = old.answers; };
}
function forgetWorld(name) {
  forkForget(name);
  for (const [k, a] of [...worldState.answers]) if (k.startsWith(name + "\u0000")) { worldState.answers.delete(k); unwatch(a); }
}
// 持续的外部读取 (rt.js 的 I.observe 与 Manager._watch, edsl/PROTOTYPE.md 10.58): 第一次问时经 world.subscribe(组件, 请求, notify, ctx) 订阅,
// 通知到来时下一轮事件循环对这个组件 reconfigure (同一轮里的多次通知并成一次; 世界常在宿主的登记调用里同步通知, 那时再读
// 宿主的表可能撞上重入). 回答被忘掉时取消订阅
function unwatch(a) {
  a.forgotten = true;
  if (a.unwatch) { try { a.unwatch(); } catch { /* 只是多一次通知 */ } }
}
const notified = new Set();
// 订阅挂在提问的 fiber 上 (dsh 的世界用 ctx.on), 随它卸载摘下, 而记住的回答活得更久: 提问的 fiber 换了就换新的 ctx 重新订阅
function watchWorld(name, a, ctx = a.ctx ?? null) {
  if (typeof worldState.world?.subscribe !== "function" && a.req?.kind !== "source") return;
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
    const u = worldState.w.subscribe(name, structuredClone(a.req), notify, a.ctx ?? null);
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
// 运行期会改的配置 (edsl/PROTOTYPE.md 10.35, errors/theories/Reconfigure.v): 与 rt.js 的 Manager.reconfigure 相同。把记住的每个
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
  if (K().native === true) return forkReconfigure(names);
  return rerun((name) => !names || names.includes(name), forgetWorld, () => true);
}

// 条目的配置 (edsl/PROTOTYPE.md 10.43、10.45): 外部读取 { kind: "pluginConfig", name?, default? } 由适配层作答, 回答是读它的 fiber 所在条目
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
  if (req.fields !== undefined) return checkConfig(req.fields, all); // (x <- read config): 按声明校验, 不合即抛错 (外部拒绝)
  const v = req.name === undefined ? all : all?.[req.name];
  // default: 缺席 (undefined 或 null) 时的回答, 让程序可以直接取字段 (edsl/PROTOTYPE.md 10.53)
  return v === undefined || v === null ? (req.default ?? null) : v;
}
// 条目的标识: Cordis 的 uid 只在一个根 Context 里唯一 (同一进程里可以有几个根, 测试就是这样), 所以另发一个进程内唯一的号
const entryIds = new WeakMap();
let nextEntryId = 0;
const entryId = (fiber) => { if (!entryIds.has(fiber)) entryIds.set(fiber, ++nextEntryId); return entryIds.get(fiber); };
// 取配置的一份冻结的拷贝; 抛出的错误就是拒绝的原因
function takeConfig(entry, req) {
  const v = configOf(entry, req);
  try { return freeze(structuredClone(v)); } catch (e) { throw new Error(`config is not data (${e.message})`); }
}
function askConfig(name, req, entry) {
  const key = name + "\u0000" + canon(req) + "\u0000#" + entryId(entry);
  if (worldState.answers.has(key)) return worldState.answers.get(key);
  const local = () => configOf(entry, req);
  const a = { req, local, entry: entryId(entry), settled: true, ok: false, value: undefined, why: undefined, done: Promise.resolve() };
  try { a.value = takeConfig(entry, req); a.ok = true; } catch (e) { a.why = e.message; }
  worldState.answers.set(key, a);
  return a;
}
function reconfigureEntry(uid) {
  if (K().native === true) return forkReconfigure(null, uid);
  const forget = (name) => {
    for (const [k, a] of [...worldState.answers]) if (a.entry === uid && k.startsWith(name + "\u0000")) worldState.answers.delete(k);
  };
  return rerun((_name, a) => a.entry === uid, forget, (entry) => entry === uid);
}
// 条目根上的监听: loader 改了 volatile 字段 (edsl/PROTOTYPE.md 10.45)。返回 disposer, 它同时丢掉这个条目记住的配置回答
// (条目卸载后不会再问; 再装是新的 fiber, 新的号)
function watchVolatile(ctx) {
  const id = entryId(ctx.fiber);
  const off = detach(ctx, ctx.on("loader/volatile-update", () => { reconfigureEntry(id); }));
  return () => {
    off();
    for (const [k, a] of [...worldState.answers]) if (a.entry === id) worldState.answers.delete(k);
  };
}
// fork 线的外部读取 (edsl/FREER.md 33.3): 回答由核心的 fiber.external 记住 (按 Cordis 组件; 条目的配置用 scope: 'fiber',
// 只为问的那个 fiber 记住), observe 把世界的 watch 交给它。重读是核心的 registry.reconfigure 与 fiber.reconfigure: 等回答到来再比较
// (通用线遇到异步回答就当作变了, 33.1 说的两条线之间的差别), 只重启读过变了的回答的 fiber。所以 fork 线上 reconfigure 交回 promise。
// 记下问过的 fiber 与它的 Cordis 组件 (nats 里的 out), 换世界、forgetWorld、重读都经它们找到核心记住的回答
const forkAskers = new Map(); // 组件名 -> Map<fiber, { out, entry, config }>
// 条目的配置在普通更新 (fiber.update) 之后变了, 核心按 fiber 记住的回答却还在 (只有 reconfigure 重问, 没有忘掉单个 fiber 的回答的公开
// 接口)。所以每次问都与现在的配置比: 变了就换一个新键去问。旧键的回答不再有人用, 重问时交回它自己的旧值, 不算变化
const configSlots = new WeakMap(); // fiber -> Map<请求, { n, was, answer, error }>; was 是回答 (或拒绝的原因) 的规范写法
function configSlot(fiber, entry, req) {
  if (!configSlots.has(fiber)) configSlots.set(fiber, new Map());
  const slots = configSlots.get(fiber), id = canon(req);
  const take = () => {
    try { const answer = takeConfig(entry, req); return { answer, error: null, was: canon(answer) }; }
    catch (error) { return { answer: undefined, error, was: `refused: ${error.message}` }; }
  };
  const now = take();
  let slot = slots.get(id);
  if (!slot || slot.was !== now.was) slots.set(id, slot = { n: slot ? slot.n + 1 : 0, ...now });
  const read = () => {
    if (slots.get(id) === slot) Object.assign(slot, take());
    if (slot.error) throw slot.error;
    return slot.answer;
  };
  return { key: slot.n === 0 ? id : `${id}\u0000${slot.n}`, read };
}
function forkExt(plugin, ctx, entry, ins) {
  const name = plugin.name, fiber = ctx.fiber;
  const pc = ins.req?.kind === "pluginConfig";
  const req = pc ? ins.req : structuredClone(sourceReq(ins.req));
  if (!forkAskers.has(name)) forkAskers.set(name, new Map());
  const rec = forkAskers.get(name).get(fiber) ?? { out: nats.get(fiber)?.out, entry: entryId(entry), config: false };
  if (pc) rec.config = true;
  forkAskers.get(name).set(fiber, rec);
  const slot = pc ? configSlot(fiber, entry, req) : null;
  const read = async () => {
    if (slot) return slot.read();
    if (!worldState.world && req?.kind !== "source") throw new Error("no world");
    const v = await worldState.w(name, structuredClone(req), ctx);
    if (v === undefined) throw new Error("refused");
    try { return freeze(structuredClone(v)); } catch (e) { throw new Error(`answer is not data (${e.message})`); }
  };
  // 通知到来时同通用线 (watchWorld): 下一轮对整个组件 reconfigure, 重读它记住的每个回答, 不只是订阅的这一个 (Reconfigure.v 重问全部);
  // 核心的 watch 只用来订阅与在忘掉回答时取消订阅
  const watch = !pc && ins.watch === true && (typeof worldState.world?.subscribe === "function" || req?.kind === "source")
    ? () => worldState.w.subscribe(name, structuredClone(req), () => {
      if (notified.has(name)) return;
      notified.add(name);
      setImmediate(() => { notified.delete(name); forkReconfigure([name]).catch((e) => K().report(ctx, e)); });
    }, ctx) : undefined;
  const a = { ok: false, value: undefined, why: undefined };
  a.done = fiber.external(slot ? slot.key : canon(req), read, { scope: pc ? "fiber" : "component", watch, equals: (x, y) => canon(x) === canon(y) })
    .then((v) => { a.ok = true; a.value = v; }, (e) => { a.why = String(e?.cause?.message ?? e?.cause ?? e?.message ?? e); });
  return { [EXT]: a };
}
const registryOf = (fiber) => fiber.ctx[require(cordisProfile().entry).Context.components];
function forkForget(name) {
  for (const [n, m] of forkAskers) {
    if (name !== null && n !== name) continue;
    for (const [fiber, rec] of m) if (rec.out && !fiber.isDisposed) registryOf(fiber).forget(rec.out);
    if (name !== null) forkAskers.delete(n);
  }
  if (name === null) forkAskers.clear();
}
// 交回读过变了的回答的组件名 (排好序); entry 给出时只重读这个条目的配置回答 (loader/volatile-update)
async function forkReconfigure(names, entry = null) {
  const changed = new Set();
  for (const [name, m] of forkAskers) {
    if (names && !names.includes(name)) continue;
    const outs = new Set();
    for (const [fiber, rec] of m) {
      if (fiber.isDisposed) { m.delete(fiber); continue; }
      if (entry !== null && rec.entry !== entry) continue;
      if (rec.config && (await fiber.reconfigure()).length) changed.add(name);
      if (entry === null && rec.out && !outs.has(rec.out)) {
        outs.add(rec.out);
        if ((await registryOf(fiber).reconfigure(rec.out)).length) changed.add(name);
      }
    }
  }
  return [...changed].sort();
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

// 一次加载的指令执行 (makeApply 与 fork 上的 freer 程序共用): st 是这次加载的状态, 由调用者给出:
//   push(undo)  撤销项入栈 (最近的先撤); dead  撤销已经开始; loaded  程序走完; live()  还能挂子 fiber、投递事件;
//   shared  fork 线上 fiber 的共享状态 (nativeFreer; 通用线是 null); reacts  反应的计数 (作用域名用);
//   counts  { spawns, lseq }: 还没撤的 spawn 有几个 (子 fiber 的作用域 `${scope}/${j}`)、各层目标还没撤的 put 有几个 (全序的决胜 seq).
//   撤一项就减一, 所以回卷续上、catch 撤到选择点以后接着数的, 与从头加载数到同一处的相同 (rt.js 的 _recount)
function machine(plugin, ctx, config, kx, st, inject) {
    const local = plugin.local ?? [];
    const localName = (k) => kx.env.get(k) ?? unresolvedLocal(k);
    const entry = kx.entry ?? ctx.fiber; // 所在条目的根 fiber (pluginConfig 的回答从它取)
    const entryFiber = entry; // 端口的 put 要它 (dsh 的 settings.configure 按条目根 fiber 记策略); 下面的块里 entry 另有所指
    const root = kx.root ?? plugin; // 所在条目的根插件 (它的 #:data 是这一棵的数据声明)
    const ckx = (scope) => ({ scope, env: childEnv(plugin, kx), entry, root }); // 子 fiber 的 kx
    // 子 fiber 的处置: 撤销栈负责。通常从 fiber 上摘下 (detach); fork 的 freer 程序不摘 (st.keepChildren): 摘下 (fiber.leak) 也会
    // 让核心不再把它算作子 fiber, 而有子 fiber 的程序不回卷 (rt.js 的 spawn 项)。不摘时卸载还会再调一次, 处置是幂等的
    const own = (dispose) => (st.keepChildren ? dispose : detach(ctx, dispose));
    const binding = (key, own) => {
      // 带作用域的反应里的作用域端口:落到作用域实例的上下文上
      const sc = plugin.scope;
      if (sc && sc.ports.includes(key)) {
        if (sc.key) return { scoped: true, b: ctx[svc(sc.key)] }; // 键作用域:作用域实例的条目
        return { port: sc.def.ports[key], service: sc.def.ctxOf(sc.value) };
      }
      if (inject.includes(key)) {
        const port = portOf(plugin, key);
        // freer 程序 (只在 fork 线上) 用 ctx.get, 不经属性 (rc.16 的属性要声明)
        if (!port) return plugin.freer ? ctx.get(svc(key)) : ctx[svc(key)];
        return { port, service: port.service === null ? null : plugin.freer ? ctx.get(port.service) : ctx[port.service] };
      }
      if (local.includes(key)) return ctx[localName(key)]; // 私有依赖: 祖先的私有服务
      if (plugin.optional.includes(key)) {
        // fork 线 (生成器写的插件也交给 @cordisjs/freer, machine 拿的是原来的 inject): 可选键在场时经 ctx.get 读到。
        // 通用线上外壳把在场的可选依赖并进内层的 inject, 走上面那一支, 到这里的就是不在场的
        if (K().native === true && ctx.get(cname(plugin, key)) !== undefined) {
          const port = portOf(plugin, key);
          return port ? { port, service: ctx.get(port.service) } : ctx.get(svc(key));
        }
        return undefined; // 不在场的可选依赖
      }
      if (plugin.provide.includes(key)) return own;
      throw new Error(`undeclared key ${key}`);
    };
    const owned = new Map(); // 本 fiber 提供的键 -> Binding
    const counts = st.counts;
    // 起一个子 fiber: start(kx) 装上它并交回处置; 它不在了才把这个号还回去
    const spawnChild = (start) => {
      const dispose = start(ckx(`${kx.scope}/${counts.spawns}`));
      counts.spawns++;
      st.push(async () => { try { await dispose(); } finally { counts.spawns--; } });
    };
    // 在途事件 (rt.js 的 voidOnLeave, edsl/EDSL.md 第 18 节): 程序还没开始的反应子 fiber; 本 fiber 进入 UNLOADING
    // (或失败、处置) 时处置它们, 不等撤销栈。Cordis 的状态变化经 internal/status 报出, 第一次登记反应时才开始看
    const inflight = new Set();
    let watching = false;
    const watchLeave = () => {
      if (watching) return;
      watching = true;
      const off = K().selfStatus(ctx, (fb) => {
        if (!voiding.on || fb !== ctx.fiber || !st.loaded || K().live(fb)) return;
        const xs = [...inflight].filter((s) => !s.started);
        inflight.clear();
        queueMicrotask(() => { for (const s of xs) if (!s.started) s.dispose(); });
      });
      st.push(() => off());
    };
    // 还能挂子 fiber:程序已走完,撤销栈没开始跑,Cordis 的 fiber 也还在 LOADING/ACTIVE(进入 UNLOADING 时 internal/status
    // 先于 disposer 发出,那时 ctx.plugin 会抛 INACTIVE_EFFECT)。数值是 Cordis 的 FiberState
    const live = () => st.live();
    // 本 fiber 是 Active: 程序走完了, 也没有在回卷续跑 (each 的同步、原语 cell 用)
    const active = () => live() && (!st.shared || (st.shared.done && !st.shared.reloading));
    // 宿主作用域实例 v 上的子 fiber (each 的成员、on 的作用域子 fiber): mk(条目快照) 给出子插件, tag 是它的作用域。宿主报告条目可能
    // 变了 (changed) 或同步时 recheck, 重新取快照, 不同即撤下按新快照重挂。dispose 撤下并不再重挂 (实例结束、本 fiber 卸载)
    const hostChild = (sc, v, mk, tag) => {
      let gen = 0, cur = null, snap, over = false;
      const mount = (e) => {
        snap = e;
        const fib = ctx.plugin(toCordis(mk(snap), ckx(gen++ === 0 ? tag : `${tag}~${gen - 1}`)));
        cur = once(own(fib.dispose));
        st.push(cur);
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
        st.push(() => off());
      }
      return { recheck, dispose: () => { over = true; cur(); } };
    };

    const exec = (ins) => {
      switch (ins.op) {
        case "read": case "readOpt": case "await": {
          // await k (第 26 节) 只在 freer 程序里, 也就是只在 fork 线上: 走到它时 k 在场 (不在时包停在 await 上), 与 read 相同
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
            const entry = { tag: kx.scope, fiber: ctx.fiber, value: seal({ port: ins.key, value: ins.value }, cell) };
            const target = b.b;
            target.add(entry);
            hooks.observe("put", ctx, key, ins.value);
            st.push(() => {
              target.remove(entry);
              cell.revoked = true;
              hooks.observe("unput", ctx, key, ins.value);
            });
            return undefined;
          }
          if (b.port?.layer) {
            // 对象目标的 put 落到几个成员上,每个成员按自己的计数取 seq(与 rt.js 相同)
            const seq = (name) => { const s = counts.lseq.get(name) ?? 0; counts.lseq.set(name, s + 1); return s; };
            const undo = layers.putLayer(b.port.layer, { tag: kx.scope, seq, value: seal(ins.value, cell) });
            hooks.observe("put", ctx, ins.key, ins.value);
            st.push(() => {
              undo();
              for (const l of undo.layers) counts.lseq.set(l.target, counts.lseq.get(l.target) - 1);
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
            st.push(async () => {
              await undo();
              cell.revoked = true;
              hooks.observe("unput", ctx, ins.key, ins.value);
            });
            return undefined;
          }
          checkContribution(ins.value); // 不合格的贡献 (带 tag、字段类型不对) 即被拒的操作, 加载失败
          const entry = { tag: kx.scope, fiber: ctx.fiber, value: seal(ins.value, cell) }; // 标记由适配层填 (H3)
          b.add(entry);
          hooks.observe("put", ctx, ins.key, ins.value);
          st.push(() => {
            b.remove(entry);
            cell.revoked = true;
            hooks.observe("unput", ctx, ins.key, ins.value);
          });
          return undefined;
        }
        case "provide": {
          if (!plugin.provide.includes(ins.key) || portOf(plugin, ins.key)) throw new Error(`EConflict ${ins.key}`);
          const cell = { revoked: false, who: `${plugin.name} provide ${ins.key}` };
          const b = new Binding(seal(ins.value, cell), rootOf(ctx));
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
          const end = () => { cell.revoked = true; b.close(); owned.delete(ins.key); };
          if (!st.shared) {
            const unpublish = publish();
            st.push(async () => { await unpublish(); end(); });
            return undefined;
          }
          // fork 线的 freer 程序: 绑定在提供者 Active 时才看得见 (rt.js 的 visible), 它的 Active 是程序走完。
          // 所以先记下, 走完时才真的 provide; 走完以前自己读得到 (owned)。回卷时这一项总被撤掉 (屏障: provide 碰全部依赖;
          // 核心也不留提供), 撤它要等依赖者放手, 续上以后走完时再 provide
          const item = { unpublish: null, run: () => { item.unpublish = publish(); } };
          // 当场 provide 失败 (占用冲突) 时不留在 pubs 里, 否则走完时会再 provide 一次
          if (st.shared.done || st.shared.eager) item.run();
          st.shared.pubs.add(item);
          st.push(async () => { st.shared.pubs.delete(item); if (item.unpublish) await item.unpublish(); end(); });
          return undefined;
        }
        case "spawn": {
          if (ins.mount) {
            // 挂进作用域实例的上下文 (rt.js 的 I.mount, edsl/PROTOTYPE.md 10.59): 子 fiber 是那个上下文的插件, inject 的服务按它解析
            // (dsh 的 agent 上下文里 tools 是 agent 那一层). 生命仍由撤销栈管: 本 fiber 撤销时处置它; 实例先结束时它随实例的
            // 上下文一起处置 (本 fiber 依赖实例, 也在卸载), 撤销栈上的处置这时什么也不做
            const sc = plugin.scope;
            if (!sc?.def) throw new Error("mount outside a scoped child of a host scope");
            if (!sc.def.mount) throw new Error(`scope ${sc.def.name ?? ""} cannot mount child plugins`);
            const target = sc.def.ctxOf(sc.value);
            if (!target || typeof target.plugin !== "function") throw new Error("mount: the scope instance has no context");
            spawnChild((k) => {
              const child = target.plugin(toCordis(ins.plugin, k));
              return once(() => { if (!K().gone(child)) return child.dispose(); });
            });
            return undefined;
          }
          spawnChild((k) => own(ctx.plugin(toCordis(ins.plugin, k)).dispose));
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
            // fork 线上只投递给走完的程序 (rt.js 的 emit 只到 Active 的 fiber, freer 程序的 Active 是走完)
            if (st.shared && !(st.shared.done && !st.shared.reloading)) return;
            // 宿主插件的事件载荷是宿主的对象(如 agent),不冻结
            const a = plugin.host ? arg : freeze(arg);
            // 在途事件:反应子 fiber 的程序还没开始。本 fiber 离开 Active 时处置它们(watchLeave)
            const ev = { started: false, dispose: null };
            // 处理器与插件同形: 生成器插件的是生成器; freer 插件的是 freer 程序 (只在 fork 线上), 原样交给包, 不压平成生成器。
            // 两种都在加载开始以后才算开始 (freer 的开头同 genFreer, 是一个什么也不做的 task)
            const start = () => { ev.started = true; inflight.delete(ev); return ins.handler(a); };
            let child = plugin.freer
              ? { ...react, freer: true, body: () => ({ op: freerPackage().F.I.task(async () => undefined), native: true, next: start }) }
              : { ...react, body: function* () { return yield* start(); } };
            const tag = `${kx.scope}/on:${String(ins.event)}#${st.reacts++}`;
            if (sc) {
              const v = ins.scope.of(a);
              if (!sc.alive(v)) return; // 作用域实例已经不在:目标为 ⊥,不加载
              const m = hostChild(sc, v, (e) => ({ ...child, scope: { def: sc, value: v, ports: ins.scope.ports, entry: e } }), tag);
              const end = detach(ctx, sc.onEnd(ctx, v, () => m.dispose()));
              st.push(() => end());
              ev.dispose = () => m.dispose(); inflight.add(ev);
              return;
            }
            if (ins.scope) {
              const key = `${ins.scope.name}#${ins.scope.of(a)}`;
              child = { ...child, inject: [...inject, key], scope: { key, ports: ins.scope.ports } };
            }
            const fib = ctx.plugin(toCordis(child, ckx(tag)));
            const dispose = once(own(fib.dispose));
            // 反应子 fiber 在 rt.js 的撤销栈上是 spawn 项: 有它在就不回卷、不接住失败
            const sh = st.shared, dec = once(() => { if (sh) sh.spawned--; });
            if (sh) sh.spawned++;
            st.push(() => { dec(); return dispose(); });
            ev.dispose = dispose; inflight.add(ev);
          }));
          st.push(() => off());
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
          // fork 线 (edsl/FREER.md 33.3): 资源自己结束交给核心 (fiber.hold 的 end), 提交时再接上
          const held = K().native === true ? { end: null, early: null, released: false } : null;
          const crash = held === null ? onCrash : (why) => {
            if (held.released || st.dead) return;
            const e = kinded(new Error(`crash: ${why}`), "external");
            forkEnded ??= e;
            if (held.end) held.end(e); else held.early ??= e;
          };
          const h = withCrash(crash, () => ins.mod.acquire(...ins.args.map(unwrap)), active);
          if (h !== null && typeof h === "object" && typeof h.then === "function") return { [PENDING]: h, mod: ins.mod, held };
          return commit(ins.mod, h, held);
        }
        case "ext": {
          if (K().native === true) return forkExt(plugin, ctx, entry, ins);
          if (!askers.has(plugin.name)) askers.set(plugin.name, new Map());
          askers.get(plugin.name).set(ctx.fiber, entryId(entry));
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
          // 按实例集合挂子 fiber (edsl/PROTOTYPE.md 10.34, Ext/Each.v): 每个现有实例一个成员, 按电平。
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
            const dispose = once(own(fib.dispose));
            // 成员在 rt.js 的撤销栈上是 spawn 项, 同反应子 fiber
            const sh = st.shared, dec = once(() => { if (sh) sh.spawned--; });
            if (sh) sh.spawned++;
            st.push(() => { dec(); return dispose(); });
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
                  freer: plugin.freer, body: () => ins.handler(i), scope: { key, ports } }, key);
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
                const m = hostChild(sc, v, (e) => ({ ...base, freer: plugin.freer, body: () => ins.handler(v), scope: { def: sc, value: v, ports, entry: e } }),
                  `${kx.scope}/each:${ins.scope.name}#${n++}`);
                members.set(v, m);
                const end = detach(ctx, sc.onEnd(ctx, v, () => { members.delete(v); m.dispose(); }));
                st.push(() => end());
              }
            };
            // 新实例也只从 Active 的 fiber 实化 (同下面的 run): fork 线上程序没走完 (停在 await 上) 或在重新加载时不挂,
            // 走完时 run 的那次同步经 list 补上
            const off = detach(ctx, sc.appear(ctx, (v) => { if (active()) sync([v]); }));
            st.push(() => off());
          }
          const run = () => { if (active()) sync(); };
          for (const ev of ["internal/service", "internal/status"]) {
            const off = detach(ctx, ctx.on(ev, run));
            st.push(() => off());
          }
          // 第一次同步在 fiber 变成 ACTIVE 时 (那次 internal/status); 只从 Active 的 fiber 实化, 同 rt.js 的 _each
          return undefined;
        }
        default:
          throw new Error(`bad instruction ${ins.op}`);
      }
    };
    // 资源自己结束 (rt.js 的 withCrash 与 Manager.crash, edsl/PROTOTYPE.md 10.56): 加载中的由指令循环在下一条指令前抛出
    // (种类 external), Active 的经 crashActive 记为失败并卸载. 撤销栈已经在跑 (st.dead) 时资源正被释放, 不算
    let crashed = null;
    const onCrash = (why) => {
      if (st.dead || crashed !== null) return;
      crashed = why;
      if (st.loaded) crashActive(ctx.fiber, why);
    };
    const crashCheck = () => { if (crashed !== null) throw kinded(new Error(`crash: ${crashed}`), "external"); };
    // fork 线: 本 fiber 的某个资源已自己结束 (核心随后拒绝新的效应); 异步获取回来时据此当场释放, 不丢
    let forkEnded = null;
    // 获取入撤销栈,交回程序的是不透明句柄(rt.js 的 handle)。fork 线上 (held 不是 null) 释放是核心的一个 fiber.hold:
    // 它在包的 effect 的 setup 里登记, 属于那个效应 (核心的嵌套效应), 随它撤销、随它在回卷日志里留下
    const commit = (mod, h, held = null) => {
      const token = resources.next++;
      const hd = handle(h, mod);
      resources.held.add(token);
      const undo = () => {
        if (held) held.released = true;
        release(hd);
        resources.held.delete(token);
        try {
          mod.release(h);
          resources.released.push(token);
        } catch (e) {
          resources.leaked.push({ token, who: plugin.name, why: String(e?.message ?? e) });
        }
      };
      if (held === null) { st.push(undo); return hd; }
      ctx.fiber.hold((end) => {
        held.end = end;
        if (held.early) end(held.early); // 等获取的回答时就结束了
        return null;
      }, undo, `edsl resource ${plugin.name}`);
      return hd;
    };
    // 获取回来了却提交不了 (加载已被放弃): 当场释放, 计入释放
    const discard = (mod, h) => {
      const token = resources.next++;
      try { mod.release(h); resources.released.push(token); }
      catch (e) { resources.leaked.push({ token, who: plugin.name, why: String(e?.message ?? e) }); }
    };
    return { exec, binding, owned, commit, discard, crashCheck, onCrash, ended: () => forkEnded };
}

// 一次加载:按顺序执行指令,撤销项压入 acc(表头是最近的一项)。通用线只跑生成器插件, freer 程序在 build 处拒绝 (edsl/FREER.md 第 34 节)
// present: 在场的可选依赖 (通用线; fork 线不走这里, 见 nativeFreer)
function makeApply(plugin, present, kx) {
  // 箭头函数:普通 function 会被 Cordis 当成类(isConstructor),用 new 调用
  return (ctx, config) => {
    checkFiber(ctx.fiber);
    viewFail(ctx.fiber);
    const inject = [...plugin.inject, ...present];
    return (async function* () {
      const acc = [];
      // st.loaded: 程序走完了, 之后才是 Active (反应只从 Active 的 fiber 起, 演算的 O-React)
      let st = null;
      yield async () => {
        st.dead = true;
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

      st = { push: (u) => acc.unshift(u), dead: false, loaded: false, shared: null, reacts: 0, counts: { spawns: 0, lseq: new Map() },
        live: () => !st.dead && st.loaded && K().live(ctx.fiber) };
      const { exec, commit, crashCheck } = machine(plugin, ctx, config, kx, st, inject);
      const gen = plugin.body();
      let last;
      while (true) {
        let r;
        try { r = gen.next(last); } catch (e) { throw kinded(e, "program"); }
        if (r.done) { crashCheck(); st.loaded = true; return; }
        const ins = r.value;
        try { last = exec(ins); } catch (e) { throw kinded(e, "operation"); }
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
          if (st.dead) throw new Error(`${plugin.name}: the undo stack ran while an acquisition was in flight`);
          last = commit(mod, value);
        }
        crashCheck();
        yield; // 一条指令一次迭代,Cordis 在下一次 next 之前检查 epoch
      }
    })();
  };
}

// 有可选依赖的插件:外壳按在场集 spawn 内层
function makeShell(plugin, kx) {
  return (ctx, config) => {
    checkFiber(ctx.fiber);
    let cur = null, curSet = null, queue = Promise.resolve(), dead = false;
    const watched = plugin.optional;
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
        const inject = [...cinject(plugin, [...plugin.inject, ...s]), ...localInject(plugin, kx)];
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
  // fork 线 (edsl/FREER.md 第 33 节): 生成器插件与 freer 插件都交给 fork 的 @cordisjs/freer, 每项撤销都是 fiber 的效应
  if (K().native === true) return nativeFreer(plugin, kx);
  // 通用线不跑 freer 程序 (#:rewind、try、par、await 的插件), 也不模拟它们 (edsl/FREER.md 第 34 节)
  if (plugin.freer) throw new Error(`${plugin.name}: freer programs (#:rewind, try, par, await) run only on the fork line; ${cordisProfile().key} is on the generic line (edsl/FREER.md 34)`);
  const inject = [...cinject(plugin, plugin.inject), ...localInject(plugin, kx)];
  const apply = plugin.optional.length ? makeShell(plugin, kx) : makeApply(plugin, [], kx);
  apply.edsl = plugin; // spawn 时每次新建插件对象 (作用域不同); 观察者经它认出是哪个 EDSL 程序
  return { name: plugin.name, inject, apply };
}

// fork 线 (edsl/FREER.md 第 33 节): 每个插件都交给 fork 的 @cordisjs/freer。freer 程序回卷、局部 catch、await、par 用 fork 核心的
// 就地回卷; 生成器插件经 genFreer 成为一次性的 freer 链, 不回卷、不 catch, 只是借包让每项撤销都是 fiber 的效应。适配层只做两件事: 把 EDSL 的节点译成包的节点, 把每条有效应的 EDSL 指令放进一个包的 effect (machine 执行它,
// 撤销项收进这个 effect 的撤销)。rt.js 的几条规则落在包的选项上:
//   - 回卷 (rt.js 的 _rewindKeys): 嵌套的 (spawn 出来的) 插件不回卷 (rewind: false); 声明 rewind 的总回卷;
//     其余只在停在 await 时回卷 ('await')。提供东西的也回卷 (Ext/Rewind.v 2026-12-27 起; 要核心 +fork.12): 核心不留提供,
//     依赖者放手之前什么也不撤 (rt.js 的守卫 held); 有子 fiber (spawn、反应子 fiber、each 成员) 的也回卷 (同日的 es_retire;
//     要核心 +fork.13): 核心不留子 fiber, 撤到创建它的效应时先处置它、等它移除 (rt.js 的 _undo);
//   - 局部 catch (rt.js 的 _catchable): freer 程序都接住, 嵌套的 (spawn 出来的、反应子 fiber、each 成员)、提供东西的、有子 fiber 的
//     也接 (Ext/Catch.v 2026-12-27 起; 要核心 +fork.11 的 canUndo); 外部失败 (ExternalError) 不接住;
//   - 屏障 (rt.js 的 keptBy, 第 32 节): each、provide、层目标的 put 的 effect 碰全部声明的依赖, 任何一个变了都撤到它下面;
//     put 碰它的键; 资源、on 与其余指令不碰键 (第 32 节);
//   - 提供的东西在程序走完时才看得见 (rt.js 的 visible): provide 先记下, 包的 end 时才真的 provide;
//   - 撤销后进先出: 包让核心逐个撤 (serial)。
// 每个 fiber 一份状态 (nat), 跨加载保留: 留下的效应的闭包属于创建它的那次加载, 它们读的是同一份 nat
let freerPkg = null;
function freerPackage() {
  if (freerPkg) return freerPkg;
  const p = cordisProfile();
  if (!p.entry) throw new Error("cordis.js: fork 的 freer 程序要知道 fork 核心的入口 (经 edsl/register.mjs 运行)");
  // 兼容包把 fork 核心打进了自己的 lib, freer 也打在里面 (同一个核心实例), 从入口的 freer 导出拿
  if (p.generation === "dsh-on-fork") {
    const m = require(p.entry);
    if (!m.freer) throw new Error(`cordis.js: ${p.key} 的入口没有 freer 导出`);
    freerPkg = { F: m.freer, ExternalError: m.ExternalError };
    return freerPkg;
  }
  const at = require("node:path").join(require("node:path").dirname(p.entry), "..", "..", "freer", "src", "index.ts");
  freerPkg = { F: require(at), ExternalError: require(p.entry).ExternalError };
  return freerPkg;
}
const nats = new WeakMap(); // fiber -> { shared, run }
const entryConfigs = new WeakMap(); // 条目根 fiber -> 它这次执行收到的校验后配置 (fork 一代的 K().config)
// 生成器插件的程序体 -> 一次性的 freer 链: 每个节点的 next 只调一次 (生成器插件不回卷、不 catch, 重新加载时重新调 body)。
// 生成器自己抛出的是程序失败 (同 makeApply 的 kinded(e, "program"))
// 生成器在交出第一条指令之前不执行 (同 makeApply: Cordis 的加载开始以后才第一次 next), 所以开头是一个什么也不做的 task:
// 反应的处理器子 fiber 程序还没开始时 (ev.started) 可以被作废 (第 18 节)
function genFreer(gen, F) {
  const step = (thunk) => {
    let r;
    try { r = thunk(); } catch (e) { throw kinded(e, "program"); }
    if (r.done) return { done: true };
    return { op: r.value, next: (v) => step(() => gen.next(v)) };
  };
  return { op: F.I.task(async () => undefined), native: true, next: () => step(() => gen.next()) };
}
function nativeFreer(plugin, kx) {
  const { F, ExternalError } = freerPackage();
  const isFreer = !!plugin.freer;
  const top = !kx.entry;
  const all = [...cinject(plugin, [...plugin.inject, ...plugin.optional]), ...localInject(plugin, kx)];
  // EDSL 键在 Cordis 里的名字; 不是 Cordis 的一次访问 (自己提供的键、环境端口、未声明) 时 null
  const nameOf = (k) => {
    if (touched(plugin, { op: "read", key: k }) === null) return null;
    return (plugin.local ?? []).includes(k) ? kx.env.get(k) ?? unresolvedLocal(k) : cname(plugin, k);
  };
  const external = (e) => {
    if (ExternalError.is(e) || e?.kind !== "external") return e;
    const x = new ExternalError(plugin.name, e);
    x.message = e.message; x.kind = "external";
    return x;
  };
  const natOf = (fiber) => {
    let n = nats.get(fiber);
    // eager: 生成器插件不回卷、不 catch, provide 当场让别人看见, 同 makeApply 与演算的 PProvide
    if (!n) nats.set(fiber, n = { shared: { done: false, eager: !isFreer, reloading: false, spawned: 0, top, fiber, pubs: new Set(), whole() {} }, run: null });
    return n;
  };
  // 一条有效应的指令: 包的 effect, machine 执行它, 这次执行登记的撤销项 (最近的在前) 是这个 effect 的撤销。
  // 异步获取: 这个 effect 发出获取 (交回 PENDING 标记), 下一条 acquire 指令等它落地、提交。包在两条指令之间查加载还在
  // 不在, 加载在这时被放弃, acquire 就不会开始, 发出的获取没人认领。所以没被 acquire 认领的, 这个 effect 撤销时等它
  // 落地再释放: 仍在撤销栈里自己的位置上, 核心等撤销交回的 promise (PROTOTYPE.md 10.14, FREER.md 36; Settling.v 的
  // 运行时里在途的 fiber 不 divert、不 restart, 就是这一条)
  const effectOf = (fiber, ins, keys) => F.I.effect(() => {
    const R = nats.get(fiber).run;
    const undos = [];
    R.st.push = (u) => undos.unshift(u);
    let value;
    try { R.m.crashCheck(); value = R.m.exec(ins); } catch (e) { throw external(kinded(e, "operation")); } finally { R.st.push = R.later; }
    if (value !== null && typeof value === "object" && PENDING in value) {
      const claim = value[CLAIM] = { claimed: false };
      undos.unshift(async () => {
        if (claim.claimed) return;
        claim.claimed = true;
        let h;
        try { h = await value[PENDING]; } catch { return; }
        R.m.discard(value.mod, h);
      });
    }
    return { value, dispose: async () => { for (const u of undos) { try { await u(); } catch (e) { K().report(R.ctx, e); } } } };
  }, `edsl ${ins.op}${typeof ins.key === "string" ? " " + ins.key : ""}`, keys);
  const keysOf = (ins) => {
    if (BARRIER_OPS.has(ins.op)) return all; // 屏障
    if (ins.op === "put") { const n = nameOf(ins.key); return n === null || ambient(plugin, ins.key) ? [] : [n]; }
    return [];
  };
  // 读到的服务值 -> 程序看到的值 (EDSL 键是 Binding 的冻结部分, 宿主端口按端口读)
  const post = (fiber, ins, v) => {
    if (v === null || v === undefined) {
      if (ins.op === "readOpt") return null;
      throw new Error(`cannot resolve ${ins.key}`);
    }
    const port = portOf(plugin, ins.key);
    if (port) {
      if (!port.read) throw new Error(`host port ${ins.key} cannot be read`);
      const R = nats.get(fiber).run;
      return port.read(v, R.ctx, R.config);
    }
    return v.F;
  };
  // EDSL 节点 -> 包的节点。异步的资源获取与外部读取: effect 交回待定的标记时, 外部读取接一个 task 等回答, 资源获取接一个 acquire
  const wrap = (fiber, node) => {
    if (!node || node.done) return node;
    const next = (v) => wrap(fiber, node.next(v));
    if (node.native) return { op: node.op, next }; // 已经是包的指令 (genFreer 开头的 task)
    const ins = node.op;
    switch (ins.op) {
      case "try": return { op: { op: "try", handler: wrap(fiber, ins.handler) }, next };
      case "endTry": case "fail": return { op: ins, next };
      case "par": return { op: { op: "par", branches: ins.branches.map((b) => wrap(fiber, b)) }, next };
      case "read": case "readOpt": case "await": {
        const n = nameOf(ins.key);
        if (n !== null && !ambient(plugin, ins.key)) return { op: { op: ins.op, key: n }, next: (v) => next(post(fiber, ins, v)) };
        if (ins.op === "await") throw new Error(`await ${ins.key}: not a declared dependency`);
        break;
      }
    }
    return { op: effectOf(fiber, ins, keysOf(ins)), next: (v) => pending(fiber, v, next) };
  };
  const pending = (fiber, v, next) => {
    if (v !== null && typeof v === "object" && EXT in v) {
      const a = v[EXT];
      return { op: F.I.task(async () => {
        await a.done;
        if (!a.ok) throw external(kinded(new Error(`external: ${a.why}`), "external"));
        return a.value;
      }), next };
    }
    if (v !== null && typeof v === "object" && PENDING in v) {
      // 异步获取: 包的 acquire 等回答, 落地后登记一个效应提交获取 (撤销项进这个效应, 在撤销栈里的位置对)。资源在等的时候
      // 自己结束了: 提交之后、下一条指令之前失败 (crashCheck), 同 makeApply。
      // 等的时候这次加载可能被放弃 (依赖变了、observe 的回答变了而重启、fiber 被处置): 核心等 apply 返回才处理放弃, 这期间
      // 加载在收尾 (Load.settling), 包把落地的获取照样登记进这次加载, 由卸载按后进先出撤掉, 程序不再往下走 (EDSL 10.14,
      // 演算的 may_step)。加载已经结束 (不 current 也不 settling) 或登记不成时, 包交给 release 当场释放
      const { mod } = v, p = v[PENDING], claim = v[CLAIM];
      const R0 = nats.get(fiber).run;
      const sameRun = () => {
        const R = nats.get(fiber).run;
        if (R !== R0) throw new Error("edsl acquire: a new load began before the abandoned one settled");
        return R;
      };
      return { op: F.I.acquire(async () => {
        // 认领: 发出它的 effect 撤销时不再管它 (effectOf)。effect 已经撤销 (先认领了) 的, 落地后由那边释放
        if (claim) {
          if (claim.claimed) throw kinded(new Error("acquire: the load was abandoned"), "operation");
          claim.claimed = true;
        }
        let h;
        try { h = await p; } catch (e) { throw kinded(new Error(`acquire: ${e?.message ?? e}`), "operation"); }
        // 已经开始了新的加载 (这次的早已结束): 当场释放
        if (nats.get(fiber).run !== R0) { R0.m.discard(mod, h); throw kinded(new Error("acquire: the load was abandoned"), "operation"); }
        // 等的时候本 fiber 的资源结束了: 核心不再接受提交它的效应, 获取回来的当场释放 (经 later, 它这时直接释放), 加载以外部失败结束
        const ended = R0.m.ended();
        if (ended) { R0.m.commit(mod, h); throw external(ended); }
        return h;
      }, (_ctx, h) => {
        const R = sameRun();
        const undos = [];
        R.st.push = (u) => undos.unshift(u);
        let hd;
        try { hd = R.m.commit(mod, h, v.held); } finally { R.st.push = R.later; }
        return { value: hd, dispose: async () => { for (const u of undos) await u(); } };
      }, "edsl acquire", [], (h) => R0.m.discard(mod, h)), next };
    }
    return next(v);
  };
  const c = {
    name: plugin.name,
    inject: [...cinject(plugin, plugin.inject), ...localInject(plugin, kx)],
    optional: cinject(plugin, plugin.optional),
    patient: patience.on,
    rewind: !isFreer || !top ? false : plugin.rewind ? true : "await",
    catch: isFreer,
    body: () => wrap(cur, isFreer ? plugin.body() : genFreer(plugin.body(), F)),
    // 走完: 先前记下的 provide 现在才让别人看见 (占用冲突这时才报, 整个插件失败)
    end: (ctx) => {
      // 资源在最后一条指令之后自己结束了: 加载以外部失败结束 (makeApply 走完时的 crashCheck)
      try { nats.get(ctx.fiber).run.m.crashCheck(); } catch (e) { throw external(e); }
      const sh = natOf(ctx.fiber).shared;
      sh.done = true;
      for (const it of sh.pubs) if (!it.unpublish) it.run();
      return { dispose: () => { sh.done = false; } };
    },
  };
  let cur = null; // 正在加载的 fiber: 包在 apply 里同步调用 body
  const comp = F.freer(c);
  const apply0 = comp.apply;
  const apply = (ctx, config) => {
    checkFiber(ctx.fiber);
    const fiber = ctx.fiber;
    const n = natOf(fiber);
    // 计数跟着 fiber 走: 续上时留下的效应还算着, 撤它们时减的也是这一份; 从头加载时换新的
    if (!n.counts || !(fiber.load?.pending > 0)) n.counts = { spawns: 0, lseq: new Map() };
    // 这次加载的 machine; 留下的效应与旧节点经 nats 读到它
    const st = {
      dead: false, loaded: false, shared: n.shared, reacts: 0, counts: n.counts, keepChildren: true,
      live: () => fiber.isLive && !K().is(fiber, "LOADING"),
    };
    Object.defineProperty(st, "dead", { get: () => !fiber.isLive });
    Object.defineProperty(st, "loaded", { get: () => !K().is(fiber, "LOADING") });
    // 事件到来时 (程序已走完) 才登记的撤销项: 各自是本 fiber 上的一个效应, 随卸载撤销
    const later = (u) => { try { ctx.effect(() => u, "edsl later"); } catch { Promise.resolve().then(u).catch((e) => K().report(ctx, e)); } };
    st.push = later;
    if (n.run) st.reacts = n.run.st.reacts; // 只求不重名, 接着数
    n.out = out;
    n.run = { ctx, config, st, later, m: machine(plugin, ctx, config, kx, st, plugin.inject) };
    // 本 fiber 就是条目的根。它在 freer 的标记之前登记, 回卷留下任何效应就留下它: 续跑的加载 (fork 的加载句柄,
    // edsl/FREER.md 33.2) 先认领它, 不再登记
    if (!kx.entry) {
      entryConfigs.set(fiber, config);
      const load = ctx.fiber.load;
      if (load?.pending > 0) load.adopt();
      else ctx.effect(() => watchVolatile(ctx), "edsl volatile");
    }
    cur = fiber;
    try { return apply0(ctx, config); } finally { cur = null; }
  };
  apply.edsl = plugin;
  const out = { ...comp, apply };
  return out;
}

// 观察:键 k 当前对外可见的贡献(提供者 Active 时),与 rt.js 的 Manager.contributions 相同。不给 scope 是导出名当前的解析
// (选择器的别名);给了 scope 就看那个作用域自己提供的(私有名或导出名)。给了 tag 时加上这个标记自己还没公布的;
// all 列出全部,不论公布没有(诊断与测试用)
function contributions(ctx, key, scope, { tag = null, all = false } = {}) {
  const b = scope === undefined ? ctx.get(svc(key)) : ctx.get(svcPrivate(scope, key)) ?? ctx.get(svcExport(scope, key));
  return b ? (all ? b.C.map((e) => e.value) : b.contributions({ tag })) : null;
}

module.exports = { useCordis, cordisProfile, I, payload, useGate, usePatient, useVoidOnLeave, toCordis, keepData, useDataWriter, contributions, conflicts, useKeys, useWorld, forgetWorld, reconfigure, failureKind, resources, svc, hooks, Binding, definePort, defineScope };
