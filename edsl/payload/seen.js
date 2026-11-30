"use strict";
// 文件监视器的处理器:构造时拿到一个标签,返回处理器,把收到的事件记下来。made 记下工厂被调用的次数。
const seen = (label) => {
  seen.made++;
  return (eventType, filename) => { seen.events.push([label, eventType, filename]); };
};
seen.made = 0; // payload-lint-allow module-state: 测试计数, 只供测试检查
seen.events = []; // payload-lint-allow module-state: 测试记录, 只供测试检查
module.exports = seen;
