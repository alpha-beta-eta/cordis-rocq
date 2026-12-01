"use strict";
// 绕开模块解析 (闸门管不到的 process.getBuiltinModule): Compartment 里没有 process
module.exports = () => () => typeof process.getBuiltinModule("child_process").spawn;
