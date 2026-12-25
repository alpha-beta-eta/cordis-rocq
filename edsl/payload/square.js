"use strict";
// Worker 线程的脚本(原语 worker,edsl/PROTOTYPE.md 10.17):收到一个数,回它乘以 workerData.factor。
// 它跑在自己的线程里:顶层的监听、线程里的状态都随 terminate 拆除,所以 lint 按 worker 角色查,不按闭包查。
const { parentPort, workerData } = require("worker_threads");
parentPort.on("message", (n) => parentPort.postMessage(n * workerData.factor));
