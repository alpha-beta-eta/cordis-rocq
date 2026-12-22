"use strict";
// tcp 原语的连接处理器:每个连接收到什么就加上前缀回什么。第一个连接到来时才构造。
module.exports = (tag) => (s) => { s.setEncoding("utf8"); s.on("data", (d) => s.write(`${tag}:${d}`)); };
