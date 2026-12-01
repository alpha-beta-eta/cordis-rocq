"use strict";
// 间接 eval 与 Function: 求值仍在 Compartment 里, 看不到宿主的全局
module.exports = () => () => (0, eval)("typeof setTimeout") + "," + Function("return typeof process")();
