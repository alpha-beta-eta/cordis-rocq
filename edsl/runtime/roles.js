"use strict";
// roles.js — 载荷的角色与效应模块表,载荷 lint(lint.js)与运行时的模块闸门(gate.js)共用一份。
//
// 角色(edsl/PROTOTYPE.md 10.15):
//   closure   闭包载荷,I.lazy 引用的模块
//   resource  资源模块,resource 指令的 payload("p"):逃生口(5.2),可以直接作用于外部世界
//   worker    Worker 脚本,worker 原语的脚本:跑在自己的线程里,随 terminate 拆除
// 被载荷引用的模块继承引用者的角色;同一个模块被两种角色引用时按最严的闭包算(combine)。
//
// effect-module 规则按角色查哪些内建模块(effectModule):闭包载荷是整张 EFFECT_MODULES;资源模块不查;
// Worker 脚本只查逃出线程的 WORKER_ESCAPES(子进程、cluster 起的是操作系统进程,terminate 管不到;vm、inspector
// lint 追不到)。这里只放表与判定,不放解析:lint 要 TypeScript,闸门不要。

const { builtinModules } = require("module");

const EFFECT_MODULES = new Set(["child_process", "net", "dgram", "http", "https", "http2", "tls", "worker_threads",
  "cluster", "timers", "timers/promises", "inspector", "vm"]);
const WORKER_ESCAPES = new Set(["child_process", "cluster", "vm", "inspector"]);
const ROLES = ["closure", "resource", "worker"];

// 内建模块的规范名(去掉 node: 前缀);不是内建模块时为 null
const builtin = (m) => {
  const n = m.startsWith("node:") ? m.slice(5) : m;
  return builtinModules.includes(n) || builtinModules.includes(n.split("/")[0]) ? n : null;
};

// 角色 role 的载荷能否 require 内建模块 b(规范名):不能时返回 true
function effectModule(role, b) {
  if (role === "resource") return false;
  if (role === "worker") return WORKER_ESCAPES.has(b);
  return EFFECT_MODULES.has(b);
}

// 已有角色 old(可以是 undefined)的模块又以角色 role 被引用:合并后的角色
const combine = (old, role) => (old === undefined || old === role ? role : "closure");

module.exports = { EFFECT_MODULES, WORKER_ESCAPES, ROLES, builtin, effectModule, combine };
