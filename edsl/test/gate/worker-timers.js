"use strict";
// Worker 脚本 (test/gate.js): 收到消息后用计时器 (全局的与 timers 模块的) 回话, 它们随线程拆除, lint 与闸门都放行;
// 再试 child_process.
const { parentPort } = require("worker_threads");
const timers = require("timers");
parentPort.on("message", () => setTimeout(() => {
  let cp;
  try { require("child_process"); cp = "allowed"; } catch (e) { cp = e.code; }
  parentPort.postMessage({ timers: typeof timers.setInterval, cp });
}, 1));
