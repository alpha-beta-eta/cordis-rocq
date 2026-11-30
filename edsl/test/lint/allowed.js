// role: closure
// expect:
// 写了理由的例外: 不报, 列进汇总
module.exports = () => () => {
  // payload-lint-allow effect-api: 演示用, 回调只记一次日志
  setTimeout(() => {}, 1);
};
