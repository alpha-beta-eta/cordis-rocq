// role: closure
// expect: effect-api allow allow allow
// allow 要写理由, 规则要存在, 没用上的也报
module.exports = () => () => {
  setTimeout(() => {}, 1); // payload-lint-allow effect-api
  // payload-lint-allow effect-api: 下一行其实没有计时器
  return 1;
  // payload-lint-allow no-such-rule: 规则名写错
};
