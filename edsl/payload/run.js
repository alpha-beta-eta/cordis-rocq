"use strict";
// 调用期作用域的载荷:构造时拿到作用域,返回一个闭包。每次调用开一个子作用域,在里面跑一个短命的 node 子进程,
// 调用结束(兑现或拒绝)即关闭子作用域;插件卸载时作用域关闭,在途的子进程随之终止。made 记下工厂被调用的次数。
const run = (c) => {
  run.made++;
  return (script) => c.within((k) => k.run(process.execPath, ["-e", script]));
};
run.made = 0; // payload-lint-allow module-state: 测试计数, 只供测试检查
module.exports = run;
