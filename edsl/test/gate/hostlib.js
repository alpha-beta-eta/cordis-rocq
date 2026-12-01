"use strict";
// 宿主的模块 (test/gate.js): 测试先自己加载它. 载荷之后引用它时它不归载荷, 里面的 require 闸门不管
// (宿主不受影响; 也正是"宿主已缓存的模块"这个漏洞).
module.exports = () => typeof require("child_process").spawn;
