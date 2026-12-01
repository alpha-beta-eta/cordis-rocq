"use strict";
// 闭包载荷 (test/gate.js): 只用 lint 允许的内建模块 (fs、path、crypto), 闸门放行.
const path = require("path");
module.exports = () => (p) => [path.basename(p), typeof require("fs").readFileSync, typeof require("node:crypto").createHash].join(" ");
