"use strict";
// 帮手模块 (test/gate.js): 调用期 require child_process. 角色从引用它的载荷继承.
module.exports = () => typeof require("child_process").spawn;
