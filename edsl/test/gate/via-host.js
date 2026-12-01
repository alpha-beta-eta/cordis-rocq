"use strict";
// 闭包载荷 (test/gate.js): 调用宿主已加载的模块 hostlib.js.
module.exports = () => () => require("./hostlib.js")();
