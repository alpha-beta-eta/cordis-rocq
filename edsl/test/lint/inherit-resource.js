// role: resource
// expect:
// 同一个辅助模块被资源模块引用: 按逃生口查, 计时器不报
const later = require("./lib/sleepy.js");
module.exports = Object.freeze({ acquire(f) { return later(f); }, release(t) { clearTimeout(t); } });
