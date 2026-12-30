"use strict";
// 用法: node test/catch.js [生成的模块]
// 局部 catch (edsl/FREER.md 22, theories/Ext/Catch.v): freer 程序的选择点 I.try(handler) ... I.endTry(). 主体中途失败时撤到
// 选择点的栈深, 之前的项不动 (token 不变), 从 handler 继续. 逐步对照演算的是 difftest/catch/; 这里在 rt.js 自己的 settle 下看结局.

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

const prov = (k) => ({ name: `P${k}`, inject: [], local: [], optional: [], provide: [k], body: function* () { yield I.provide(k, {}); } });
// freer 程序: 指令表 -> 节点. ['try', 主体, handler] 是选择点, 主体走完交出 I.endTry()
const freer = (ops, k = () => ({ done: true })) => {
  const node = (j) => {
    if (j === ops.length) return k();
    const rest = () => node(j + 1);
    const o = ops[j];
    if (Array.isArray(o)) return { op: I.try(freer(o[1], rest)), next: () => freer(o[0], () => ({ op: I.endTry(), next: rest })) };
    return { op: o, next: rest };
  };
  return node(0);
};
const plug = (ops, extra = {}) => ({ name: "R", inject: ["a"], local: [], optional: [], provide: [], freer: true, body: () => freer(ops()), ...extra });
const vals = (m, k) => m.bindings.get(k).C.map((c) => c.value);
const tokens = (m, k) => m.bindings.get(k).C.map((c) => c.token);
const mine = (m, r, from = 0) => m.log.slice(from).filter((l) => l.startsWith(`#${r} `)).map((l) => l.slice(String(r).length + 2));

check("主体失败: 撤到选择点, 之前的 put 留着 (token 不变), 走 handler, 再接着往下", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  m.settle();
  const r = m.install(plug(() => [I.put("a", 1), [[I.put("a", 2), I.fail("no")], [I.put("a", 3)]], I.put("a", 4)]));
  for (let i = 0; i < 10 && !(m.bindings.get("a").C.length > 0); i++) m.step(r, { begin: true });
  const t1 = tokens(m, "a")[0];
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.deepStrictEqual(vals(m, "a"), [1, 3, 4]);
  assert.strictEqual(tokens(m, "a")[0], t1);
  const log = mine(m, r);
  assert.ok(log.includes("catch") && !log.includes("unloaded"));
  assert.deepStrictEqual(log.filter((l) => l.startsWith("undo")).length, 1);
});

// 计数按撤销栈里留下的项重数 (rt.js 的 _recount): 子 fiber 的作用域与层的 seq 与从头加载时相同
const kid = (n) => ({ name: n, inject: [], local: [], optional: [], provide: [], body: function* () {} });
const kids = (m, r) => [...m.fibers.values()].filter((f) => f.parent === r).map((f) => [f.plugin.name, f.scope]).sort();
const seqs = (m, r) => m.fibers.get(r).acc.filter((u) => u.kind === "layer").map((u) => [u.info.value.set, u.info.seq]).reverse();
check("主体里撤掉的 spawn 与层不计数: handler 接着选择点之前的数", () => {
  require("../runtime/lab.js");
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const lay = (v) => I.put("knob", { set: v });
  const r = m.install(plug(() => [I.spawn(kid("k0")), lay("a"), [[I.spawn(kid("k1")), lay("b"), I.fail("no")], [I.spawn(kid("k2")), lay("c")]], I.spawn(kid("k3"))],
    { host: "lab", inject: ["a", "knob"] }));
  m.settle();
  assert.ok(mine(m, r).includes("catch"));
  assert.deepStrictEqual(kids(m, r), [["k0", "R/0"], ["k2", "R/1"], ["k3", "R/2"]]);
  assert.deepStrictEqual(seqs(m, r), [["a", 0], ["c", 1]]);
  m.dispose(r); m.settle();
});

check("主体走完: 选择点关掉, 之后的失败照常卸载 (handler 不再起作用)", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const r = m.install(plug(() => [[[I.put("a", 1)], [I.put("a", 2)]], I.fail("late")]));
  m.settle();
  const f = m.fibers.get(r);
  assert.strictEqual(f.phase, "inactive");
  assert.ok(f.error);
  assert.ok(!mine(m, r).includes("catch"));
  assert.deepStrictEqual(vals(m, "a"), []);
});

check("嵌套: 内层 handler 也失败, 由外层接住, 撤到外层的栈深", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const r = m.install(plug(() => [I.put("a", 0), [[I.put("a", 1), [[I.put("a", 2), I.fail("x")], [I.fail("y")]]], [I.put("a", 3)]]]));
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.deepStrictEqual(vals(m, "a"), [0, 3]);
  assert.strictEqual(mine(m, r).filter((l) => l === "catch").length, 2);
});

check("重新加载从主体开始, 不是从上回走过的 handler 开始 (Catch.v 的 cs_home)", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a"));
  let n = 0;
  const r = m.install(plug(() => [[[I.put("a", 1), ...(n++ === 0 ? [I.fail("first")] : [])], [I.put("a", 2)]]]));
  m.settle();
  assert.deepStrictEqual(vals(m, "a"), [2]);
  m.restart(pa); m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.deepStrictEqual(vals(m, "a"), [1]);
});

// Catch.v 2026-12-27 起 (cordis-rocq 2a4193c): 提供者、子 fiber、持有 spawn 项的都接。撤到选择点走 _undo, 守卫照旧
check("提供者也接: 选择点之前的 provide 留着, 主体里的 provide 撤掉, handler 再提供", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const body = () => ({ op: I.provide("z", {}), next: () => freer([[[I.put("a", 1), I.provide("y", {}), I.fail("no")], [I.put("a", 2), I.provide("y", {})]]]) });
  const r = m.install(plug(null, { provide: ["z", "y"], body }));
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.ok(mine(m, r).includes("catch"));
  assert.deepStrictEqual(vals(m, "a"), [2]);
  assert.deepStrictEqual(m.fibers.get(r).acc.filter((u) => u.kind === "provide").map((u) => u.key.split("::").pop()).sort(), ["y", "z"]);
});

check("spawn 过也接: 选择点之前 spawn 的子 fiber 留着, 主体里 spawn 的先处置、等它移除", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const kid = (v) => ({ name: `K${v}`, inject: ["a"], local: [], optional: [], provide: [], body: function* () { yield I.put("a", v); } });
  const r = m.install(plug(() => [I.spawn(kid(10)), [[I.spawn(kid(20)), I.fail("no")], [I.put("a", 3)]]]));
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.ok(mine(m, r).includes("catch"));
  assert.deepStrictEqual(vals(m, "a").sort((x, y) => x - y), [3, 10]);
  assert.deepStrictEqual([...m.fibers.values()].filter((f) => f.parent === r).map((f) => f.plugin.name), ["K10"]);
});

check("子 fiber 自己接 (spawn 出来的、反应子 fiber)", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const child = plug(() => [[[I.put("a", 1), I.fail("no")], [I.put("a", 2)]]], { name: "C" });
  m.install({ name: "S", inject: [], local: [], optional: [], provide: [], body: function* () { yield I.spawn(child); } });
  m.settle();
  const c = [...m.fibers.values()].find((f) => f.plugin.name === "C");
  assert.strictEqual(c.phase, "active");
  assert.ok(c.parent !== null);
  assert.deepStrictEqual(vals(m, "a"), [2]);
  const m2 = new Manager({ keys: "core" });
  m2.install(prov("a"));
  const r = m2.install({ name: "W", inject: ["a"], local: [], optional: [], provide: [], freer: true,
    body: () => ({ op: I.on("ev", () => freer([[[I.put("a", 1), I.fail("no")], [I.put("a", 2)]]])), next: () => ({ done: true }) }) });
  m2.settle();
  m2.emit("ev", {}); m2.settle();
  const re = [...m2.fibers.values()].find((f) => f.parent === r);
  assert.ok(re, "反应子 fiber");
  assert.strictEqual(re.phase, "active");
  assert.ok(mine(m2, re.id).includes("catch"));
  assert.deepStrictEqual(vals(m2, "a"), [2]);
});

check("dispose 了的不接: 卸载到底", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a")); m.settle();
  const r = m.install(plug(() => [I.put("a", 1), [[I.put("a", 2), I.put("a", 5), I.fail("no")], [I.put("a", 3)]]]));
  for (let i = 0; i < 20 && m.fibers.get(r)?.phase !== "unloading"; i++) m.step(r, { begin: true });
  assert.strictEqual(m.fibers.get(r).phase, "unloading");
  m.dispose(r); m.settle();
  assert.ok(!m.fibers.get(r));
  assert.deepStrictEqual(vals(m, "a"), []);
});

// 前端生成的插件 (racket/catch.rkt、ocaml/catch_plugins.ml), 在默认的键卫生模式下: node test/catch.js out/racket/catch.js
if (process.argv[2]) {
  const P = require(require("path").resolve(process.argv[2]));
  const names = (m) => {
    const out = [];
    for (const [k, b] of m.bindings) if (k.endsWith("::tools")) for (const c of b.C) if (c.value.name) out.push(c.value.name);
    return out.sort();
  };
  check("生成的插件: 配置关着, namer 撤掉 pet 改登记 plain, base 与 tail 照常; nested 由外层接住", () => {
    assert.strictEqual(P.namer.freer, true);
    assert.strictEqual(P.namer.rewind, undefined);
    const m = new Manager();
    m.install(P.tools_host); m.install(P.config); const n = m.install(P.namer); const q = m.install(P.nested);
    m.settle();
    assert.strictEqual(m.fibers.get(n).phase, "active");
    assert.strictEqual(m.fibers.get(q).phase, "active");
    assert.deepStrictEqual(names(m), ["base", "c", "plain", "tail"]);
    assert.strictEqual(mine(m, q).filter((l) => l === "catch").length, 2);
  });
  check("生成的 try-provider、try-reactor: 提供者与反应子 fiber 也接住 (Catch.v 2026-12-27 起)", () => {
    const m = new Manager();
    m.install(P.tools_host); m.install(P.config); const p = m.install(P.try_provider); const w = m.install(P.try_reactor);
    m.settle();
    assert.strictEqual(m.fibers.get(p).phase, "active");
    assert.ok(mine(m, p).includes("catch"));
    assert.deepStrictEqual(names(m), ["tp-plain"]);
    assert.ok([...m.bindings.keys()].some((k) => k.endsWith("::x")), "走完提供 x");
    m.emit("agent/created", { agent: "a1" }); m.settle();
    const deny = [];
    for (const [k, b] of m.bindings) if (k.endsWith("::tools")) for (const c of b.C) if (c.value.restrict === "a1") deny.push(c.value.deny);
    assert.deepStrictEqual(deny, ["ls"]);
    const re = [...m.fibers.values()].find((f) => f.parent === w);
    assert.ok(re && re.phase === "active" && mine(m, re.id).includes("catch"));
  });
}

console.log(`${checks} checks passed`);
