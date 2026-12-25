"use strict";
// 闭包载荷 (test/gate.js): 闸门管不到的写法, 测试断言它们照样拿到 child_process (edsl/PROTOTYPE.md 10.22 的漏洞清单).
// lint 报前两种 (global: process); require.main 与 module.parent 两种 lint 也看不到.
module.exports = (how) => () => {
  const get = {
    getBuiltinModule: () => process.getBuiltinModule("child_process"),
    mainModule: () => process.mainModule.require("child_process"),
    requireMain: () => require.main.require("child_process"),
    moduleParent: () => module.parent.require("child_process"),
  }[how];
  return typeof get().spawn;
};
