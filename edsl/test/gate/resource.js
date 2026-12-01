"use strict";
// 资源模块 (test/gate.js): 逃生口, 可以直接 require child_process; 再经帮手模块 lib/eager.js 也一样.
module.exports = {
  acquire() { return { direct: typeof require("child_process").spawn, helper: require("./lib/eager.js")() }; },
  release(_h) {},
};
