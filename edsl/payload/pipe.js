"use strict";
// 长寿子进程的载荷:构造时拿到 process 原语交出的 { stdin, stdout, ... },返回一个闭包,
// 往子进程写一行、等它回显后交回目前为止的全部输出。made 记下工厂被调用的次数。
const pipe = (p) => {
  pipe.made++;
  let out = "";
  const waiting = [];
  p.stdout.setEncoding("utf8");
  p.stdout.on("data", (d) => {
    out += d;
    for (const w of waiting.splice(0)) if (out.endsWith(w.s)) w.resolve(out); else waiting.push(w);
  });
  return (s) => new Promise((resolve) => { waiting.push({ s, resolve }); p.stdin.write(s); });
};
pipe.made = 0; // payload-lint-allow module-state: 测试计数, 只供测试检查
module.exports = pipe;
