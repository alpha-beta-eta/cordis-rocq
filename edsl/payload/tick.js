"use strict";
// 计时器的回调:载荷只拿到参数(这里是一个标签),返回一个闭包。calls 记下每次调用,made 记下工厂被调用的次数。
const tick = (label) => { tick.made++; return () => { tick.calls.push(label); }; };
tick.made = 0; // payload-lint-allow module-state: 测试计数, 只供测试检查
tick.calls = []; // payload-lint-allow module-state: 测试计数, 只供测试检查
module.exports = tick;
