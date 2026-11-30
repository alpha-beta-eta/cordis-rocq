"use strict";
// HTTP 服务器的请求处理器:构造时拿到一句问候,返回处理器。made 记下工厂被调用的次数,hits 记下请求数。
const hello = (msg) => {
  hello.made++;
  return (req, res) => { hello.hits++; res.end(`${msg} ${req.url}`); };
};
hello.made = 0;
hello.hits = 0;
module.exports = hello;
