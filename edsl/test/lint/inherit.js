// role: closure
// expect: effect-api
// 角色沿相对 require 传递: 闭包载荷引用的辅助模块按闭包查, 它里面的计时器照报
const later = require("./lib/sleepy.js");
module.exports = () => (f) => later(f);
