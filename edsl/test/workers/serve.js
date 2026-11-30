"use strict";
// 测试用的 Worker 脚本: 线程里起计时器与 HTTP 服务器, 把端口告诉主线程. terminate 时它们都随线程拆除.
const { parentPort } = require("worker_threads");
const http = require("http");
setInterval(() => {}, 1000);
const srv = http.createServer((req, res) => res.end("from worker")).listen(0, "127.0.0.1", () => {
  parentPort.postMessage({ port: srv.address().port });
});
parentPort.on("message", (m) => { if (m === "chatter") setInterval(() => parentPort.postMessage("tick"), 5); });
