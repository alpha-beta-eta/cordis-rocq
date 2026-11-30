// role: closure
// expect: effect-module
// 工具里直接起子进程: 插件卸载后照跑. 要用调用期作用域的 c.run
const { spawn } = require("child_process");
module.exports = () => (args) => spawn("git", ["fetch", ...args]);
