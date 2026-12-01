"use strict";
// 闭包载荷 (test/gate.js): import() 也经同一个解析钩子 (Node 22.22.1 实测), 闸门拒绝, 兑现为拒绝.
module.exports = () => () => import("child_process").then((m) => typeof m.spawn);
