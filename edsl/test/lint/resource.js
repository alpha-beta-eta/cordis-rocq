// role: resource
// expect: module-state top-level
// 资源模块是逃生口: acquire/release 直接作用于外部世界不报 (逆是载荷义务), 模块级状态与顶层效应照报
const cp = require("child_process");
let live = 0;
setInterval(() => {}, 1000).unref();
module.exports = Object.freeze({
  acquire(cmd) { live++; return cp.spawn(cmd); },
  release(p) { live--; p.kill(); },
});
