// role: worker
// expect:
// Worker 脚本: 计时器、线程自己的全局、模块级状态、顶层效应、服务器都随 terminate 拆除, 不报
const { parentPort } = require("worker_threads");
const http = require("http");
let ticks = 0;
const cache = new Map();
globalThis.started = Date.now();
setInterval(() => { ticks++; }, 1000);
http.createServer((req, res) => res.end(String(ticks))).listen(0);
parentPort.on("message", (k) => parentPort.postMessage(cache.get(k)));
