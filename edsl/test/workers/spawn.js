"use strict";
// 测试用的 Worker 脚本: 线程里起一个子进程. 子进程是操作系统进程, terminate 管不到 (lint 因此禁 child_process).
const { parentPort } = require("worker_threads");
const { spawn } = require("child_process");
const c = spawn(process.execPath, ["-e", "setInterval(()=>{},1e9)"], { stdio: "ignore" });
parentPort.postMessage({ child: c.pid });
