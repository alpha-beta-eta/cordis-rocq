// role: worker
// expect: effect-module effect-module dynamic
// 逃出线程的照报: 子进程与 cluster 是操作系统进程, terminate 管不到; 动态 require 追不到
const { spawn } = require("child_process");
const cluster = require("node:cluster");
const { parentPort, workerData } = require("worker_threads");
parentPort.on("message", () => { spawn("sleep", ["1000"]); require(workerData.plugin); return cluster; });
