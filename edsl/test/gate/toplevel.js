"use strict";
// 闭包载荷 (test/gate.js): 模块顶层 require 效应模块: 构造 (第一次调用) 时被拒.
const t = require("timers");
module.exports = () => () => typeof t.setTimeout;
