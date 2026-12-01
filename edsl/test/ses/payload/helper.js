"use strict";
// 相对路径的帮手模块与允许的内建模块 (path): 照常可用, 但拿到的是包装, 改不到宿主的 path
const path = require("path");
const lib = require("./lib.js");
module.exports = (x) => () => { let mutated; try { path.join = null; mutated = "yes"; } catch (e) { mutated = "no"; }
  return lib.twice(x) + "," + path.basename("/a/b.txt") + "," + mutated; };
