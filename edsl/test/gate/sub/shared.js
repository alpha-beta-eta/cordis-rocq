"use strict";
// 闭包载荷 (test/gate.js): 引用资源模块已经加载过的 lib/eager.js. 那个模块因此按闭包算 (lint 同),
// 它顶层的 require("child_process") 已经发生过, 闸门重查后拒绝这次 require. 放在子目录里是有意的: 见 same-dir.js.
module.exports = () => () => require("../lib/eager.js")();
