"use strict";
// 交出 process 原语起的子进程的 pid(测试据此从外面杀掉它,看 crash 的效果)。
module.exports = (p) => () => p.pid;
