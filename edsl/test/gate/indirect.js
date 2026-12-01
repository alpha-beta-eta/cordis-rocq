"use strict";
// 闭包载荷 (test/gate.js): 经帮手模块间接起进程. lint 也查得到这一种 (角色沿相对 require 传递);
// 换成 npm 包 lint 就看不到里面了, 闸门对两者一视同仁 (帮手模块继承闭包的角色).
const helper = require("./lib/spawner.js");
module.exports = () => () => helper();
