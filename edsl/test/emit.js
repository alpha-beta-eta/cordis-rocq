"use strict";
// 用法: node test/emit.js out/racket/examples.js
// 发出事件 (edsl/EDSL.md 第 18 节, docs/properties/PROPERTIES.md):
// - 生成的 door、bell: 宿主的 agent/created 到 door 的反应, 它发出 door/open, bell 的反应登记一个工具;
// - 只投递给 Active (Events.v 的 deliver): 已处置或在卸载的插件收不到;
// - 离开 Active 即作废在途事件 (rt.js 的 voidOnLeave): PROPERTIES.md 3.8 节 E6 的实例 (EmitInFlight.late_processing) 照写,
//   反应者 R 提供 r 给 E, 强制重启 R 以后 E 还装着, 守卫 held 让 R 什么都撤不了; 原来 (voidOnLeave: false) 在途的
//   处理器可以在这段时间里开始, 现在一个也不开始 (EventsOrder.retired_never_runs: 处置了又不在装着的 fiber 不再运行).

const path = require("path");
const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");
const P = require(path.resolve(process.argv[2]));

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }
const names = (m) => (m.contributions("tools") ?? []).filter((c) => c.name).map((c) => c.name).sort();
const kids = (m, pre) => [...m.fibers.values()].filter((f) => f.plugin.name.startsWith(pre)).length;

check("door 的反应发出 door/open, bell 的反应登记工具", () => {
  const m = new Manager();
  m.install(P.tools_host); m.install(P.door); m.install(P.bell);
  m.settle();
  m.emit("agent/created", { agent: "a1" });
  m.settle();
  assert.deepStrictEqual(names(m).filter((n) => n === "a1"), ["a1"]);
  assert.strictEqual(kids(m, "door/on:agent/created"), 1);
  assert.strictEqual(kids(m, "bell/on:door/open"), 1);
  assert.ok(m.log.some((l) => /emit door\/open$/.test(l)), "log 里有 emit 这一步");
});

check("只投递给 Active: bell 处置以后收不到", () => {
  const m = new Manager();
  m.install(P.tools_host); m.install(P.door); const b = m.install(P.bell);
  m.settle();
  m.dispose(b);
  m.settle();
  m.emit("agent/created", { agent: "a2" });
  m.settle();
  assert.deepStrictEqual(names(m).filter((n) => n === "a2"), []);
  assert.strictEqual(kids(m, "bell/"), 0);
});

check("只投递给 Active: 在卸载的插件收不到 (不等撤销栈走到登记)", () => {
  const runs = [];
  const R = { name: "R", inject: [], local: [], optional: [], provide: ["r"],
    body: function* () { yield I.provide("r", {}); yield I.on("ev", function* (a) { runs.push(a); }); } };
  const E = { name: "E", inject: ["r"], local: [], optional: [], provide: [], body: function* () {} };
  const m = new Manager({ keys: "core" });
  const r = m.install(R); m.install(E);
  m.settle();
  m.restart(r);
  assert.strictEqual(m.fibers.get(r).phase, "unloading");
  m.emit("ev", 1);
  assert.strictEqual(kids(m, "R/on:"), 0);
});

// 反应者 R 提供 r, E 依赖 r; R 在 Active 时收到事件, 处理器子 fiber 还没开始, 然后强制重启 R
function inflight(voidOnLeave, seed) {
  const runs = [];
  const R = { name: "R", inject: [], local: [], optional: [], provide: ["r"],
    body: function* () { yield I.provide("r", {}); yield I.on("ev", function* (a) { runs.push(a); }); } };
  const E = { name: "E", inject: ["r"], local: [], optional: [], provide: [], body: function* () {} };
  const m = new Manager({ keys: "core", schedule: "eager", voidOnLeave });
  const r = m.install(R); m.install(E);
  m.settle({ seed });
  m.emit("ev", seed);
  m.restart(r);
  const voided = [...m.voided];
  m.settle({ seed });
  return { runs: runs.length, voided: voided.length };
}

check("离开 Active 即作废在途事件: 处理器一个也不开始 (300 个随机次序)", () => {
  let late = 0, voided = 0;
  for (let seed = 1; seed <= 300; seed++) {
    const off = inflight(false, seed), on = inflight(true, seed);
    late += off.runs;
    voided += on.voided;
    assert.strictEqual(on.runs, 0, `seed ${seed}`);
  }
  assert.strictEqual(voided, 300);
  console.log(`   原来 (voidOnLeave: false) ${late}/300 个次序里在途的处理器在 R 卸载期间开始了`);
  assert.ok(late > 0, "对照: 原来的在途事件会被处理 (EmitInFlight.late_processing)");
});

check("发出者自己在加载, 收不到自己的事件; 载荷冻结", () => {
  const got = [];
  const S = { name: "S", inject: [], local: [], optional: [], provide: [],
    body: function* () { yield I.on("x", function* (a) { got.push(a); }); yield I.emit("x", { n: 1 }); } };
  const m = new Manager({ keys: "core" });
  m.install(S);
  m.settle();
  assert.deepStrictEqual(got, []);
  const T = { name: "T", inject: [], local: [], optional: [], provide: [], body: function* () { yield I.emit("x", { n: 2 }); } };
  m.install(T);
  m.settle();
  assert.strictEqual(got.length, 1);
  assert.ok(Object.isFrozen(got[0]));
});

console.log(`emit: ${checks} checks pass`);
