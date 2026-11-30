"use strict";
// 出站连接的载荷:构造时拿到 connect 原语交出的 { send, on },返回一个闭包:发一条消息,等下一条回信。
module.exports = (w) => {
  const waiting = [];
  w.on("message", (d) => { const r = waiting.shift(); if (r) r(String(d)); });
  return (text) => new Promise((resolve) => { waiting.push(resolve); w.send(text); });
};
