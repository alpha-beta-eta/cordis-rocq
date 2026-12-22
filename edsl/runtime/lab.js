"use strict";
// lab.js — 测试用的宿主 lab:有五个层目标(docs/extensions/LAYERS.md,layers.js),落在一个普通对象上,不碰进程状态。
// 端口表在 ../hosts/lab.json,前端按同一张表检查。require 一次即声明。
//
//   knob   值层,值域 a b c:put { set, prio? } 设 state.knob
//   greet  包装层:put { wrap: (next, name) => ..., prio? } 包住 state.greet(一个函数)
//   mix    组合层(LAYERS.md 2.3):put 取五种角色之一 { observe | args | claim+run | result | around, prio? },
//          组合在 state.mix(一个函数,base 把参数原样装进数组)上
//   dial   值层,值域 a b c,外部写入成为 base(LAYERS.md 3.1):所有者装上时把 state.dial 换成访问器,外人对它的赋值只换 base,
//          层照旧胜出;最后一层撤掉时写回最新的 base,换回普通属性
//   obj    对象目标(LAYERS.md 2.5):成员 greet 与 mix,put { methods: { greet?, mix? }, prio? } 原子地落到成员上
//
// state 交给测试:测试可以直接写它,模拟"外人写过"(漂移)。
const { defineTargets } = require("./layers.js");
const table = require("../hosts/lab.json");

const state = { knob: "base", dial: "base", greet: (n) => `hello ${n}`, mix: (...a) => ["base", ...a] };

// 可拦截的槽:intercept 把 state[name] 换成访问器,读的是 raw,写交给 onWrite;宿主的 set 写 raw,绕过拦截
function slot(name) {
  let raw, on = false;
  return {
    get: () => state[name],
    set: (v) => { if (on) raw = v; else state[name] = v; },
    intercept(onWrite) {
      raw = state[name]; on = true;
      const get = () => raw;
      Object.defineProperty(state, name, { configurable: true, enumerable: true, get, set: onWrite });
      return () => {
        on = false;
        // 只在访问器还是自己装的那个时换回:外人拆掉了它(漂移),就不去盖外人的值
        if (Object.getOwnPropertyDescriptor(state, name)?.get === get)
          Object.defineProperty(state, name, { configurable: true, enumerable: true, writable: true, value: raw });
      };
    },
  };
}
defineTargets("lab", table, {
  knob: { get: () => state.knob, set: (v) => { state.knob = v; } },
  dial: slot("dial"),
  greet: { get: () => state.greet, set: (f) => { state.greet = f; } },
  mix: { get: () => state.mix, set: (f) => { state.mix = f; } },
});

module.exports = { state };
