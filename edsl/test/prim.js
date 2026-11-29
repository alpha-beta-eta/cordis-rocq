"use strict";
// 用法: node test/prim.js out/racket/examples.js
// 运行时的原语 (docs/PRIMITIVES.md) 在 runtime/rt.js 上: 生成的 ticker 插件用两个计时器, 时钟是假的.

const path = require("path");
const assert = require("assert");
const { Manager, I, prim, useClock } = require("../runtime/rt.js");
const { fakeClock } = require("./clock.js");
const tick = require("../payload/tick.js");

const P = require(path.resolve(process.argv[2]));
const clock = fakeClock();
useClock(clock);

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

const m = new Manager();
const host = m.install(P.tools_host);
const id = m.install(P.ticker);
m.settle();

check("装上: 两个计时器已排上, 回调的载荷还没有构造", () => {
  assert.strictEqual(clock.live(), 2);
  assert.strictEqual(tick.made, 0);
  assert.strictEqual(m.resources().held.length, 2);
});

check("时间前进: 单次的到时调用一次, 周期的每秒一次", () => {
  clock.advance(3000);
  assert.deepStrictEqual(tick.calls, ["once", "beat", "beat", "beat"]);
  assert.strictEqual(clock.live(), 1); // 单次的已到, 周期的还在
  assert.strictEqual(m.resources().held.length, 2); // 单次的那一项照旧在撤销栈上
});

check("卸载: 计时器全部清除, 之后不再调用; 两个获取都已释放", () => {
  m.dispose(id);
  m.settle();
  assert.strictEqual(clock.live(), 0);
  const n = tick.calls.length;
  clock.advance(5000);
  assert.strictEqual(tick.calls.length, n);
  assert.deepStrictEqual(m.resources().held, []);
  assert.strictEqual(m.resources().released.length, 2);
  assert.deepStrictEqual(m.resources().leaked, []);
});

check("宿主已把回调排进队列, 随后释放: 回调不运行", () => {
  const id2 = m.install(P.ticker);
  m.settle();
  const queued = [...clock.timers.values()].map((t) => t.f); // 相当于宿主已取出、尚未调用的回调
  m.dispose(id2);
  m.settle();
  const n = tick.calls.length;
  for (const f of queued) f();
  assert.strictEqual(tick.calls.length, n);
});

check("重启: 旧计时器清除, 新的排上", () => {
  const id3 = m.install(P.ticker);
  m.settle();
  const before = new Set(clock.timers.keys());
  m.restart(id3);
  m.settle();
  assert.strictEqual(clock.live(), 2);
  for (const k of clock.timers.keys()) assert.ok(!before.has(k));
  m.dispose(id3);
  m.settle();
  assert.strictEqual(clock.live(), 0);
});

check("获取失败 (参数在运行时才知道, 不合法): fiber 失败, 已获取的前缀照常释放", () => {
  const f = () => {};
  const bad = {
    name: "bad-delay", inject: [], optional: [], provide: [],
    *body() { yield I.resource(prim("interval"), [10, f]); yield I.resource(prim("interval"), [-1, f]); },
  };
  const b = m.install(bad);
  m.settle();
  assert.strictEqual(clock.live(), 0);
  const fib = m.fibers.get(b);
  assert.match(String(fib.error), /bad delay -1/);
  assert.deepStrictEqual(m.resources().held, []);
  m.dispose(b);
  m.settle();
});

check("不认识的原语: 运行时也拒绝 (前端在展开期/类型上已经拒绝)", () => {
  assert.throws(() => prim("cron"), /unknown primitive cron/);
  assert.throws(() => prim("toString"), /unknown primitive/);
});

m.dispose(host);
m.settle();
console.log(`${checks} checks passed`);
