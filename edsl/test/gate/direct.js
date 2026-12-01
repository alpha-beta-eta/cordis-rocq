"use strict";
// 闭包载荷 (test/gate.js): 调用期直接 require 效应模块. 闸门开着时被拒, 关着时照常 (闸门是可选的).
module.exports = (name) => () => typeof require(name === "node" ? "node:child_process" : "child_process").spawn;
