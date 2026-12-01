"use strict";
// 帮手模块 (test/gate.js): 模块顶层就 require child_process. 先被资源模块加载 (允许), 再被闭包载荷引用时,
// 模块缓存里的它不再运行顶层; 闸门在角色变严时重查它 require 过的东西.
const cp = require("child_process");
module.exports = () => typeof cp.spawn;
