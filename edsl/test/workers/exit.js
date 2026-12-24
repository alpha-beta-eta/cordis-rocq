"use strict";
// 测试用的 Worker 脚本: 收到消息就以那个退出码退出 (看 crash 选项)
const { parentPort } = require("worker_threads");
parentPort.on("message", (code) => process.exit(code));
