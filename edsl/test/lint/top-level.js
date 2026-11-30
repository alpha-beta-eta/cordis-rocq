// role: closure
// expect: top-level top-level
// 模块顶层的效应: 载荷在第一次调用时才 require, 但 require 时这些就运行了, 不归任何 fiber
require("fs").writeFileSync("/tmp/edsl-lint-never-written", "x");
const started = Date.now();
module.exports = () => () => started;
