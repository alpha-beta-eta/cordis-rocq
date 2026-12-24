"use strict";
// cordis-versions.js — 适配层认得的 Cordis:版本表与代际指纹(edsl/EDSL.md 第 28 节)。
//
// 两样都要对上才算认得:
//   - 版本:包名 @ 版本号,来自 package.json。不在表里的一律拒绝,不按"大概兼容"放行。
//   - 代际:Fiber 原型上有哪些方法。各份 Cordis 的内部形状不同(状态是数还是字符串、epoch 是字符串还是数、
//     失败记在 _error 还是 _failure、有没有 _setEpoch),适配层碰的正是这些内部,所以按实物核对,
//     不只信版本号。版本表里每个版本写明它应有的代际;实物的代际不同就拒绝(多半是 package.json 与源码
//     不是同一份,或者两份 Cordis 混用了)。
// 版本认得但适配层不支持的,拒绝时说清缺的是什么。

// 代际:只看原型上的方法与访问器(用 in,不调用),每一代恰好一条探针成立
const GENERATIONS = {
  "dsh-4.2": {
    what: "dsh 带的 Cordis:状态是数,epoch 是字符串,失败记在 _error,有 _setEpoch、resolveConfig",
    probe: (p) => "resolveConfig" in p && "_setEpoch" in p && !("_bump" in p),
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
    what: "私有 fork(alpha-beta-eta/cordis):上游 rc.16 一代加上回卷(_noteAccess)、可选服务(present)等",
    probe: (p) => "_advance" in p && "_noteAccess" in p && "present" in p,
  },
};

const NO_ADAPTER_4X = "适配层碰的内部 (_setEpoch、_error、_revision、_refresh、_effectiveConfig、数值的 fiber 状态、字符串的 epoch) 在这一代都不在或换了形状";

// 版本:包名@版本号 -> 应有的代际、来源、适配层支不支持
const VERSIONS = {
  "@deepseek-ai/cordis@4.2.1": {
    generation: "dsh-4.2", source: "deepseek-harness 的 vendor/cordis (9e7a095 起)", adapter: true,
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
    generation: "upstream-rc16", source: "cordiverse/cordis 8dece7f", adapter: false, why: NO_ADAPTER_4X,
  },
  "cordis@4.0.0-rc.16+fork": {
    generation: "fork-rc16", source: "alpha-beta-eta/cordis (私有 fork) 的 main, 8a0f3b7 起", adapter: false,
    why: `${NO_ADAPTER_4X}; freer 程序在 fork 上经 @cordisjs/freer 运行 (edsl/EDSL.md 第 27 节)`,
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
