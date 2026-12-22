"use strict";
// 测试用的 Worker 脚本: 经 process.getBuiltinModule 取 child_process (模块闸门看不到这种写法), 起一个长寿子进程,
// 再起一个立即退出的. 两个 pid 都报给主线程.
const { parentPort } = require("worker_threads");
const cp = process.getBuiltinModule("child_process");
const c = cp.spawn(process.execPath, ["-e", "setInterval(()=>{},1e9)"], { stdio: "ignore" });
const d = cp.execFile(process.execPath, ["-e", "0"]);
parentPort.postMessage({ child: c.pid, brief: d.pid });
