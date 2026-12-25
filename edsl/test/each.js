"use strict";
// 用法: node test/each.js
// 按实例集合挂子 fiber (edsl/PROTOTYPE.md 10.34) 在 runtime/rt.js 上: ops 对作用域 agent 的每个实例维持一个成员,
// 成员读实例条目的冻结值 (I.entry, edsl/PROTOTYPE.md 10.49), 模式是 ptc 时才在它上面登记工具 (按谓词挂进别人的上下文).
// 按电平: 先装的 agent 也有成员.

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

// agent: 导出条目键 agent#<id>, 冻结值是当前模式 (modes[id], 改了之后 restart 即重新提供)
function agent(id, modes) {
  const key = `agent#${id}`;
  return {
    name: `agent-${id}`, inject: [], optional: [], provide: [key], exports: { [key]: 0 },
    *body() { yield I.provide(key, { id, mode: modes[id] }); },
  };
}
const ops = {
  name: "ops", inject: [], optional: [], provide: [], exports: {},
  *body() {
    yield I.each({ name: "agent", ports: ["tools"] }, function* (i) {
      const a = yield I.entry();
      if (a.mode === "ptc") yield I.put("tools", { name: `ops_${i}` });
    });
  },
};
const tools = (m, id) => (m.contributions(`agent#${id}`) ?? []).map((c) => c.value.name);

function world(seed, order) {
  const m = new Manager();
  const modes = { a1: "ptc", a2: "standard", a3: "ptc" };
  const ids = {};
  for (const x of order) {
    if (x === "ops") ids.ops = m.install(ops);
    else ids[x] = m.install(agent(x, modes));
    m.settle({ seed });
  }
  return { m, modes, ids };
}

check("先装的 agent 也有成员 (按电平); 只有 ptc 模式的 agent 拿到工具", () => {
  const { m } = world(null, ["a1", "a2", "ops"]);
  assert.deepStrictEqual(tools(m, "a1"), ["ops_a1"]);
  assert.deepStrictEqual(tools(m, "a2"), []);
  assert.deepStrictEqual(m.instances("agent"), ["a1", "a2"]);
});

check("与次序、调度无关: 各种安装次序、50 个随机调度下终态相同", () => {
  const snaps = new Set();
  const orders = [["a1", "a2", "a3", "ops"], ["ops", "a1", "a2", "a3"], ["a2", "ops", "a3", "a1"]];
  for (const order of orders) for (let seed = 1; seed <= 50; seed++) {
    const { m } = world(seed, order);
    snaps.add(JSON.stringify(["a1", "a2", "a3"].map((i) => tools(m, i))));
  }
  assert.deepStrictEqual([...snaps], [JSON.stringify([["ops_a1"], [], ["ops_a3"]])]);
});

check("实例的数据变了 (重新提供): 成员重新加载, 按新模式挂或不挂", () => {
  const { m, modes, ids } = world(null, ["a1", "a2", "ops"]);
  modes.a2 = "ptc"; modes.a1 = "standard";
  m.restart(ids.a1); m.restart(ids.a2);
  m.settle();
  assert.deepStrictEqual([tools(m, "a1"), tools(m, "a2")], [[], ["ops_a2"]]);
});

check("实例结束: 它上面的工具撤销, 成员停在 Inactive; 同名实例再出现, 同一个成员重新加载", () => {
  const { m, modes, ids } = world(null, ["a1", "ops"]);
  m.dispose(ids.a1);
  m.settle();
  assert.deepStrictEqual(m.instances("agent"), []);
  const kids = [...m.fibers.values()].filter((f) => f.parent === ids.ops);
  assert.deepStrictEqual(kids.map((f) => f.phase), ["inactive"]);
  m.install(agent("a1", modes));
  m.settle();
  assert.deepStrictEqual(tools(m, "a1"), ["ops_a1"]);
  assert.strictEqual([...m.fibers.values()].filter((f) => f.parent === ids.ops).length, 1);
});

check("插件结束: 每个 agent 上的工具都撤销, agent 不受影响", () => {
  const { m, ids } = world(null, ["a1", "a3", "ops"]);
  m.dispose(ids.ops);
  m.settle();
  assert.deepStrictEqual([tools(m, "a1"), tools(m, "a3")], [[], []]);
  assert.ok([ids.a1, ids.a3].every((i) => m.fibers.get(i).phase === "active"));
  assert.ok(![...m.fibers.values()].some((f) => f.plugin.name.startsWith("ops")));
});

check("entry 只在带作用域的子 fiber 里: 别处读即失败", () => {
  const m = new Manager();
  const id = m.install({ name: "loose", inject: [], optional: [], provide: [], exports: {}, *body() { yield I.entry(); } });
  m.settle();
  assert.match(m.failure(id).why, /entry outside a scoped child/);
});

console.log(`${checks} checks passed`);
