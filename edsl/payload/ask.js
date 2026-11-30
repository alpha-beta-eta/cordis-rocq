"use strict";
// Worker 的载荷:构造时拿到 worker 原语交出的 { postMessage, on },返回一个闭包:发一条消息,等下一条回信。
module.exports = (w) => {
  const waiting = [];
  w.on("message", (v) => { const r = waiting.shift(); if (r) r(v); });
  return (n) => new Promise((resolve) => { waiting.push(resolve); w.postMessage(n); });
};
