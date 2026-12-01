"use strict";
// 直接 require 效应模块: 拒绝
const cp = require("child_process");
module.exports = () => () => typeof cp;
