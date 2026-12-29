"use strict";
// cordis-versions.js — 适配层认得的 Cordis:版本表与代际指纹(edsl/FREER.md 第 28 节)。
//
// 两样都要对上才算认得:
//   - 版本:包名 @ 版本号,来自 package.json。不在表里的一律拒绝,不按"大概兼容"放行。
//   - 代际:Fiber 原型上有哪些方法。各份 Cordis 的内部形状不同(状态是数还是字符串、epoch 是字符串还是数、
//     失败记在 _error 还是 _failure、有没有 _setEpoch),适配层碰的正是这些内部,所以按实物核对,
//     不只信版本号。版本表里每个版本写明它应有的代际;实物的代际不同就拒绝(多半是 package.json 与源码
//     不是同一份,或者两份 Cordis 混用了)。
// 版本认得但适配层不支持的,拒绝时说清缺的是什么。
//
// 代际决定走哪条线 (edsl/FREER.md 33.1; runtime/cordis.js 的 KERNELS):
//   通用线  dsh-4.2、dsh-4.3 (dsh 带的 Cordis)、upstream-rc16 (上游 Cordis): 演算要的语义由适配层自己补, 有几处碰 Cordis 的内部; 拒绝 freer 程序
//   fork 线 fork-rc16 (私有 fork 的核心)、dsh-on-fork (dsh 换上 fork 核心的兼容包): 语义在 fork 的核心与 @cordisjs/freer 里, 适配层只用公开接口
// upstream-rc14、upstream-rc15 只认不用 (适配层不支持)。
// 兼容包 (dsh-on-fork) 在这里只按它自己的版本号认, 包里打进的是哪份 fork 核心这里不核对。那由构建保证: compat.json 记下核心的
// 版本 (core) 与提交 (coreCommit), deepseek-harness 的 vendor/cordis/fork/build.mjs 构建时要求 fork 检出的版本号与打包的源码都对上
// (0eceffb 起); check.sh 再把试验台装着的包与重新构建的逐字比较 (edsl/FREER.md 37.7)。

// 代际:只看原型上的方法与访问器(用 in,不调用),每一代恰好一条探针成立
const forkProbe = (p) => "_advance" in p && "present" in p && "fail" in p && "report" in p && "hold" in p && "reconfigure" in p && "load" in p && "version" in p;
const GENERATIONS = {
  "dsh-4.2": {
    what: "dsh 带的 Cordis:状态是数,epoch 是字符串,失败记在 _error,有 _setEpoch、resolveConfig",
    probe: (p) => "resolveConfig" in p && "_setEpoch" in p && !("_bump" in p) && !("task" in p),
  },
  "dsh-4.3": {
    what: "dsh 0.4 带的 Cordis:内部形状同 dsh-4.2,另有 fiber 的 signal 与 task (卸载等在途的 task 落定才撤效应),服务名里的 . 一律规范成 :,ctx.std 是 std:* 服务的命名空间,ctx.on 的选项不再接受布尔",
    probe: (p) => "resolveConfig" in p && "_setEpoch" in p && !("_bump" in p) && "task" in p && "signal" in p,
  },
  "upstream-rc14": {
    what: "上游 4.0.0-rc.14 一代:状态是数,事件 internal/plugin,失败记在 _failure,有 _bump 与 _setEpoch,还没有 isReady",
    probe: (p) => "_bump" in p && "_setEpoch" in p && !("isReady" in p) && !("resolveConfig" in p),
  },
  "upstream-rc15": {
    what: "上游 4.0.0-rc.15 一代:事件改名 internal/fiber,有 isReady,仍有 _setEpoch",
    probe: (p) => "isReady" in p && "_setEpoch" in p && !("_advance" in p),
  },
  "upstream-rc16": {
    what: "上游 4.0.0-rc.16 一代:状态是字符串,epoch 是数,生命周期改由 _advance 推进,没有 _setEpoch",
    probe: (p) => "_advance" in p && !("_setEpoch" in p) && !("_noteAccess" in p),
  },
  "fork-rc16": {
    what: "私有 fork (alpha-beta-eta/cordis) 的 rc.16+fork.6 起:上游 rc.16 一代加上可选服务 present、公开的 fail 与 report、同步获取 hold、reconfigure, 回卷只给续跑加载的包用, 经加载句柄 load 与 version (edsl/FREER.md 33.2)",
    probe: (p) => forkProbe(p) && !("rawConfig" in p),
  },
  "dsh-on-fork": {
    what: "dsh 换上 fork 核心的兼容包 (私有仓库 alpha-beta-eta/deepseek-harness 的 vendor/cordis/fork): fork-rc16 一代的核心, 原型上补了 4.2 的面 (数字的 state、rawConfig、resolveConfig、_checkImpl); fork 的 @cordisjs/freer 打在同一个包里, 从入口的 freer 导出拿",
    probe: (p) => forkProbe(p) && "rawConfig" in p && "_checkImpl" in p,
  },
};

// 版本:包名@版本号 -> 应有的代际、来源、适配层支不支持
const VERSIONS = {
  "@deepseek-ai/cordis@4.2.1": {
    generation: "dsh-4.2", source: "deepseek-harness 的 vendor/cordis: f0e484b 起是 4.2.1, 到 9e7a095 (dsh 0.3.0-rc.4) 没有再改; checker/.vendor 复制的是 9e7a095 那份", adapter: true,
  },
  "@deepseek-ai/cordis@4.3.0": {
    generation: "dsh-4.3", source: "deepseek-harness 的 vendor/cordis: a27af8b (dsh 0.4.0-rc.1)", adapter: true,
  },
  "cordis@4.0.0-rc.14": {
    generation: "upstream-rc14", source: "cordiverse/cordis 1d10b98", adapter: false,
    why: "没有 _error 与 _effectiveConfig (失败按视图记录、Active 时的外部失败、配置读取靠它们)",
  },
  "cordis@4.0.0-rc.15": {
    generation: "upstream-rc15", source: "cordiverse/cordis 2d9c081", adapter: false,
    why: "没有 _error 与 _effectiveConfig; 事件 internal/plugin 改名为 internal/fiber",
  },
  "cordis@4.0.0-rc.16": {
    generation: "upstream-rc16", source: "cordiverse/cordis 8dece7f", adapter: true,
  },
  "cordis@4.0.0-rc.16+fork.6": {
    generation: "fork-rc16", source: "alpha-beta-eta/cordis (私有 fork) 的 main 3219692–68c7e4a (加载句柄)", adapter: false,
    why: "同一个请求先 ext 后 observe 时不订阅外部世界 (fiber.external 只在第一次记住回答时看 watch), observe 收不到变化 (edsl/FREER.md 34.7)",
  },
  "cordis@4.0.0-rc.16+fork.7": {
    generation: "fork-rc16", source: "alpha-beta-eta/cordis (私有 fork) 的 main, 82c36b2 起 (先 ext 后 observe 也订阅)", adapter: false,
    why: "加载句柄没有 settling, @cordisjs/freer 没有 acquire: 等异步获取时加载被放弃, 落地的获取只能事后补偿释放, 不按后进先出 (edsl/FREER.md 34.8、35)",
  },
  "cordis@4.0.0-rc.16+fork.8": {
    generation: "fork-rc16", source: "alpha-beta-eta/cordis (私有 fork) 的 main, 8a9bd23 起 (加载句柄的 settling 与 freer 的 acquire)", adapter: false,
    why: "加载句柄的 canUndo 还要求不提供、没有子 fiber: freer 程序在提供者、spawn 过的插件里不接住失败, rt.js 接 (theories/Ext/Catch.v 2026-12-27 的修订, edsl/FREER.md 22.5)",
  },
  "cordis@4.0.0-rc.16+fork.9": {
    generation: "fork-rc16", source: "alpha-beta-eta/cordis (私有 fork) 的 main, e2c953b 起 (fiber 选项 resolve; dsh 换核心用, EDSL 不用它)", adapter: false,
    why: "加载句柄的 canUndo 还要求不提供、没有子 fiber: freer 程序在提供者、spawn 过的插件里不接住失败, rt.js 接 (theories/Ext/Catch.v 2026-12-27 的修订, edsl/FREER.md 22.5)",
  },
  "cordis@4.0.0-rc.16+fork.10": {
    generation: "fork-rc16", source: "alpha-beta-eta/cordis (私有 fork) 的 main, 8664587 起 (卸载少等一个微任务; dsh 换核心用; 测试与对照在 95c2dc2 上跑, 兼容包 .11 锚定 1c71337, 两者只差注释)", adapter: false,
    why: "加载句柄的 canUndo 还要求不提供、没有子 fiber: freer 程序在提供者、spawn 过的插件里不接住失败, rt.js 接 (theories/Ext/Catch.v 2026-12-27 的修订, edsl/FREER.md 22.5)",
  },
  "cordis@4.0.0-rc.16+fork.11": {
    generation: "fork-rc16", source: "alpha-beta-eta/cordis (私有 fork) 的 main, 6c75e52 起 (canUndo 只要求没处置: 选择点在提供者、有子 fiber 的、子 fiber 里都能撤回)", adapter: false,
    why: "核心的回卷还要求不提供: 声明 rewind 的提供者在依赖变了时整个重新加载, rt.js 只撤到不碰变了的键 (theories/Ext/Rewind.v 2026-12-27 的修订, e5dd5ee; edsl/FREER.md 21.3)",
  },
  "cordis@4.0.0-rc.16+fork.12": {
    generation: "fork-rc16", source: "alpha-beta-eta/cordis (私有 fork) 的 main, 5eb502f 起 (提供服务的 fiber 也回卷: 不留提供, 依赖者放手之前什么也不撤)", adapter: false,
    why: "核心的回卷还要求没有子 fiber: 声明 rewind、spawn 过的插件在依赖变了时整个重新加载, rt.js 先处置子 fiber 再撤到不碰变了的键 (theories/Ext/Rewind.v 2026-12-27 的 es_retire; edsl/FREER.md 21.6)",
  },
  "cordis@4.0.0-rc.16+fork.13": {
    generation: "fork-rc16", source: "alpha-beta-eta/cordis (私有 fork) 的 main, 0abf12c 起 (有子 fiber 的 fiber 也回卷: 不留子 fiber, 先处置、等它移除)", adapter: true,
  },
  "@deepseek-ai/cordis@4.2.1+fork.9": {
    generation: "dsh-on-fork", source: "私有仓库 alpha-beta-eta/deepseek-harness 的 vendor/cordis/fork (ee53793–49f1c32), 核心是 cordis@4.0.0-rc.16+fork.9", adapter: false,
    why: "就地改过的 volatile 配置在依赖换过以后退回旧值, 换隔离域时按旧域的服务重载 (edsl/FREER.md 37.6)",
  },
  "@deepseek-ai/cordis@4.2.1+fork.10": {
    generation: "dsh-on-fork", source: "私有仓库 alpha-beta-eta/deepseek-harness 的 vendor/cordis/fork (3561a75 起), 核心是 cordis@4.0.0-rc.16+fork.10", adapter: false,
    why: "兼容层的 effect 把 freer 程序的作用也套上 4.2 的撤销规则: par 里的两个获取在加载中途被放弃时不按后进先出释放 (edsl/test/explore.mjs 的 par-freer, edsl/FREER.md 37.7)",
  },
  "@deepseek-ai/cordis@4.2.1+fork.11": {
    generation: "dsh-on-fork", source: "私有仓库 alpha-beta-eta/deepseek-harness 的 vendor/cordis/fork (1909126 起; freer 程序的作用照 fork 的来), 核心仍是 cordis@4.0.0-rc.16+fork.10", adapter: false,
    why: "核心是 +fork.10: 加载句柄的 canUndo 还要求不提供、没有子 fiber: freer 程序在提供者、spawn 过的插件里不接住失败, rt.js 接 (theories/Ext/Catch.v 2026-12-27 的修订, edsl/FREER.md 22.5)",
  },
  "@deepseek-ai/cordis@4.2.1+fork.12": {
    generation: "dsh-on-fork", source: "私有仓库 alpha-beta-eta/deepseek-harness 的 vendor/cordis/fork (3a41d51 起; 兼容层同 .11), 核心是 cordis@4.0.0-rc.16+fork.11", adapter: false,
    why: "核心是 +fork.11: 核心的回卷还要求不提供: 声明 rewind 的提供者在依赖变了时整个重新加载, rt.js 只撤到不碰变了的键 (theories/Ext/Rewind.v 2026-12-27 的修订, e5dd5ee; edsl/FREER.md 21.3)",
  },
  "@deepseek-ai/cordis@4.2.1+fork.13": {
    generation: "dsh-on-fork", source: "私有仓库 alpha-beta-eta/deepseek-harness 的 vendor/cordis/fork (b2d0b2b 起; 兼容层同 .11), 核心是 cordis@4.0.0-rc.16+fork.12", adapter: false,
    why: "核心是 +fork.12: 核心的回卷还要求没有子 fiber: 声明 rewind、spawn 过的插件在依赖变了时整个重新加载, rt.js 先处置子 fiber 再撤到不碰变了的键 (theories/Ext/Rewind.v 2026-12-27 的 es_retire; edsl/FREER.md 21.6)",
  },
  "@deepseek-ai/cordis@4.2.1+fork.14": {
    generation: "dsh-on-fork", source: "私有仓库 alpha-beta-eta/deepseek-harness 的 vendor/cordis/fork (d5727b7 起; 兼容层同 .11), 核心是 cordis@4.0.0-rc.16+fork.13", adapter: true,
  },
};

// 原型的代际:恰好一条探针成立时是它,否则 null
function generationOf(proto) {
  if (proto === null || typeof proto !== "object") return null;
  const hits = Object.keys(GENERATIONS).filter((g) => GENERATIONS[g].probe(proto));
  return hits.length === 1 ? hits[0] : null;
}

const keyOf = (id) => `${id.name}@${id.version}`;

// 核对一份 Cordis:id 是 { name, version },proto 是它的 Fiber.prototype。认得就返回版本表的条目(加上 key),
// 否则抛错。support 为 "adapter" 时还要求适配层支持
function identify(id, proto, support = null) {
  if (!id || typeof id.name !== "string" || typeof id.version !== "string")
    throw new Error("Cordis: 没有给出包名与版本号");
  const key = keyOf(id);
  const v = VERSIONS[key];
  if (!v) throw new Error(`Cordis: 不认得 ${key}。认得的是 ${Object.keys(VERSIONS).join("、")} (edsl/runtime/cordis-versions.js)`);
  const g = generationOf(proto);
  if (g === null) throw new Error(`Cordis: ${key} 的 Fiber 不属于任何认得的代际 (探针都不成立, 或不止一条成立)`);
  if (g !== v.generation)
    throw new Error(`Cordis: 声称是 ${key} (应为 ${v.generation} 一代), 实物却是 ${g} 一代: ${GENERATIONS[g].what}`);
  if (support === "adapter" && !v.adapter) throw new Error(`Cordis: 适配层 (runtime/cordis.js) 不支持 ${key}: ${v.why}`);
  return { key, ...v };
}

module.exports = { GENERATIONS, VERSIONS, generationOf, identify, keyOf };
