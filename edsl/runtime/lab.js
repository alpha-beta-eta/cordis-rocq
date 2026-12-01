"use strict";
// lab.js — 测试用的宿主 lab:有四个层目标(docs/LAYERS.md,layers.js),落在一个普通对象上,不碰进程状态。
// 端口表在 ../hosts/lab.json,前端按同一张表检查。require 一次即声明。
//
//   knob   值层,值域 a b c:put { set, prio? } 设 state.knob
//   greet  包装层:put { wrap: (next, name) => ..., prio? } 包住 state.greet(一个函数)
//   mix    组合层(LAYERS.md 2.3):put 取五种角色之一 { observe | args | claim+run | result | around, prio? },
//          组合在 state.mix(一个函数,base 把参数原样装进数组)上
//   obj    对象目标(LAYERS.md 2.5):成员 greet 与 mix,put { methods: { greet?, mix? }, prio? } 原子地落到成员上
//
// state 交给测试:测试可以直接写它,模拟"外人写过"(漂移)。
const { defineTargets } = require("./layers.js");
const table = require("../hosts/lab.json");

const state = { knob: "base", greet: (n) => `hello ${n}`, mix: (...a) => ["base", ...a] };
defineTargets("lab", table, {
  knob: { get: () => state.knob, set: (v) => { state.knob = v; } },
  greet: { get: () => state.greet, set: (f) => { state.greet = f; } },
  mix: { get: () => state.mix, set: (f) => { state.mix = f; } },
});

module.exports = { state };
