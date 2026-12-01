"use strict";
// 闭包载荷 (test/gate.js): 按名字 require, 用来逐个核对效应模块表 (运行时与 lint 是同一张表).
module.exports = () => (name) => typeof require(name);
