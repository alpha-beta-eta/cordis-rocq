"use strict";
// 用法: node test/persist.js out/racket/examples.js
// 持久数据 (edsl/PERSIST.md, edsl/EDSL.md 第 20 节), 在 rt.js 上:
// - 生成的 counter (#:data count、label、tags) 与 counter-view (#:data inherit): 冷启动读默认值;
// - 写即更新 (R2): 反应里 update-data 记下新数据, 根重启一次, 子孙读到新值;
// - 校验 (ok): 类型不对的写入丢掉, 根不动; 写回原值什么也不做 (update_revert);
// - restart 与 reset 不改数据 (数据是组件名的一部分, 不是 fiber 的状态);
// - 升级按自动迁移 τ 带过数据: 同名同类型带过去, 新字段取默认值, 类型变了的丢掉旧值 (报告出来).

const path = require("path");
const assert = require("assert");
const { Manager } = require("../runtime/rt.js");
const P = require(path.resolve(process.argv[2]));

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }
const names = (m) => (m.contributions("tools") ?? []).filter((c) => c.name).map((c) => c.name).sort();
const begins = (m, id) => m.log.filter((l) => l === `#${id} begin`).length;
const fresh = () => {
  const m = new Manager();
  m.install(P.tools_host);
  const c = m.install(P.counter);
  m.settle();
  return { m, c };
};

check("冷启动: 读默认值, 子插件 (inherit) 读根的数据", () => {
  const { m, c } = fresh();
  assert.deepStrictEqual(m.dataOf(c), { count: 0, label: "count", tags: ["demo"] });
  assert.ok(names(m).includes("count"));
  assert.strictEqual(m.fibers.get(c).phase, "active");
});

check("写即更新: 反应里 update-data, 根重启一次, 读到新值", () => {
  const { m, c } = fresh();
  const b0 = begins(m, c);
  m.emit("count/bump", { n: 5 });
  m.settle();
  assert.strictEqual(m.dataOf(c).count, 5);
  assert.strictEqual(begins(m, c) - b0, 1, "根恰好重新开始一次");
  assert.strictEqual(m.fibers.get(c).phase, "active");
  assert.ok(m.log.some((l) => /updateData restart$/.test(l)));
  assert.deepStrictEqual(m.writes.map((w) => w.data.count), [5]);
});

check("校验: 类型不对的写入丢掉, 根不动", () => {
  const { m, c } = fresh();
  const b0 = begins(m, c);
  m.emit("count/bump", { n: "five" });
  m.settle();
  assert.strictEqual(m.dataOf(c).count, 0);
  assert.strictEqual(begins(m, c), b0);
  assert.ok(m.log.some((l) => /updateData rejected$/.test(l)));
  assert.strictEqual(m.writeData(c, { nope: 1 }), "rejected", "未声明的字段");
  assert.strictEqual(m.writeData(c, { tags: [1] }), "rejected", "列表元素类型");
});

check("写回原值什么也不做 (update_revert)", () => {
  const { m, c } = fresh();
  const b0 = begins(m, c);
  m.emit("count/bump", { n: 0 });
  m.settle();
  assert.strictEqual(begins(m, c), b0);
  assert.ok(m.log.some((l) => /updateData same$/.test(l)));
  assert.deepStrictEqual(m.writes, []);
});

check("宿主一侧的写: label 改了, 子插件按新名字重新登记", () => {
  const { m, c } = fresh();
  assert.strictEqual(m.writeData(c, { label: "tally" }), "restart");
  m.settle();
  assert.ok(names(m).includes("tally"));
  assert.ok(!names(m).includes("count"));
});

check("restart 与 reset 不改数据; 数据按实例名跨 Manager 保留", () => {
  const { m, c } = fresh();
  m.emit("count/bump", { n: 7 });
  m.settle();
  m.restart(c); m.settle();
  m.reset(c); m.settle();
  assert.strictEqual(m.dataOf(c).count, 7);
  const m2 = new Manager();
  m2.data = m.data;
  m2.install(P.tools_host);
  const c2 = m2.install(P.counter);
  m2.settle();
  assert.strictEqual(m2.dataOf(c2).count, 7);
});

check("升级: 自动迁移带过同名同类型的字段, 新字段取默认值", () => {
  const { m, c } = fresh();
  m.emit("count/bump", { n: 3 });
  m.settle();
  const v2 = { ...P.counter, data: { fields: [["count", "int", 0], ["label", "string", "other"], ["loud", "bool", true]] } };
  const r = m.upgrade(c, v2);
  assert.deepStrictEqual(r, { ok: true, lost: [] });
  m.settle();
  assert.strictEqual(m.fibers.get(c).plugin, v2);
  assert.deepStrictEqual(m.dataOf(c), { count: 3, label: "count", loud: true });
  assert.strictEqual(m.fibers.get(c).phase, "active");
  assert.ok(m.log.some((l) => l === `#${c} upgrade counter`));
  assert.ok(names(m).includes("count"));
});

check("升级: 类型变了的字段丢掉旧值, 报告出来", () => {
  const { m, c } = fresh();
  m.emit("count/bump", { n: 3 });
  m.settle();
  const v2 = { ...P.counter, data: { fields: [["count", "string", "zero"], ["label", "string", "count"]] } };
  const r = m.upgrade(c, v2);
  assert.deepStrictEqual(r, { ok: true, lost: ["count"] });
  m.settle();
  assert.deepStrictEqual(m.dataOf(c), { count: "zero", label: "count" });
});

console.log(`${checks} checks`);
