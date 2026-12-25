"use strict";
// 用法: node test/mount.js
// 挂进作用域实例的上下文 (I.mount, edsl/PROTOTYPE.md 10.59) 在 runtime/rt.js 上: 演算里它就是 spawn, rt.js 没有宿主的上下文,
// 只查位置, 子 fiber 像根 fiber 一样自己解析依赖. 这里查: 父 fiber 不声明 tools, spawn 的子 fiber 卡住 (父 fiber 没声明),
// mount 的照常加载; 子插件的生命跟着成员走; 不在带作用域的子 fiber 里 mount 是失败.
// 子插件落到实例的上下文里, 由适配层在真实的 Cordis 上做, 见 test/mount.mjs.

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

function agent(id) {
  const key = `agent#${id}`;
  return { name: `agent-${id}`, inject: [], optional: [], provide: [key], exports: { [key]: 0 }, *body() { yield I.provide(key, { id }); } };
}
const tp = { name: "tp", inject: [], optional: [], provide: ["tools"], exports: { tools: 0 }, *body() { yield I.provide("tools", {}); } };
const inner = { name: "inner", inject: ["tools"], optional: [], provide: [], exports: {}, *body() { yield I.put("tools", { name: "inner_tool" }); } };
const ops = (how) => ({
  name: "ops", inject: [], optional: [], provide: [], exports: {},
  *body() { yield I.each({ name: "agent", ports: [] }, function* () { yield I[how](inner); }); },
});
const tools = (m) => (m.contributions("tools") ?? []).map((c) => c.name);

function run(how, events) {
  const m = new Manager();
  m.install(tp);
  const ids = {};
  for (const e of events) {
    const [op, x] = e.split(" ");
    if (op === "install") ids[x] = m.install(x === "ops" ? ops(how) : agent(x));
    else m.dispose(ids[x]);
    m.settle();
  }
  return { m, ids };
}

const SEQ = ["install a1", "install ops", "install a2", "dispose a1", "install a3", "dispose ops"];

check("每个实例一个子插件, 父 fiber 不声明 tools 也照常加载 (spawn 的卡住); 实例或插件结束即撤下", () => {
  const want = [[], ["inner_tool"], ["inner_tool", "inner_tool"], ["inner_tool"], ["inner_tool", "inner_tool"], []];
  for (let n = 1; n <= SEQ.length; n++) {
    assert.deepStrictEqual(tools(run("mount", SEQ.slice(0, n)).m), want[n - 1], SEQ.slice(0, n).join("; "));
    assert.deepStrictEqual(tools(run("spawn", SEQ.slice(0, n)).m), [], SEQ.slice(0, n).join("; "));
  }
  const { m } = run("spawn", SEQ.slice(0, 2));
  assert.ok([...m.fibers.values()].some((f) => f.plugin === inner && m.why(f.id).reasons.some((r) => r.kind === "undeclared")));
  const done = run("mount", SEQ).m;
  assert.ok(![...done.fibers.values()].some((f) => f.plugin === inner));
});

check("不在带作用域的子 fiber 里 mount: 失败, 不挂子插件", () => {
  const loose = { name: "loose", inject: [], optional: [], provide: [], exports: {}, *body() { yield I.mount(inner); } };
  const m = new Manager();
  m.install(tp);
  const id = m.install(loose);
  m.settle();
  assert.deepStrictEqual(m.failure(id), { kind: "operation", why: "mount outside a scoped child" });
  assert.deepStrictEqual(tools(m), []);
  // 普通反应里也不行
  const react = { name: "react", inject: [], optional: [], provide: [], exports: {}, *body() { yield I.on("x", function* () { yield I.mount(inner); }); } };
  const m2 = new Manager();
  m2.install(tp);
  m2.install(react);
  m2.settle();
  m2.emit("x", {});
  m2.settle();
  assert.ok([...m2.fibers.values()].some((f) => f.error === "mount outside a scoped child"));
  assert.deepStrictEqual(tools(m2), []);
});

console.log(`mount (rt.js): ${checks} checks passed`);
