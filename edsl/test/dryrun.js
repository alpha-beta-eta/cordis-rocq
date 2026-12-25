"use strict";
// 用法: node test/dryrun.js [生成的模块, 如 out/racket/catch.js]
// 试运行 (edsl/FREER.md 第 23 节): Manager.dryRun 按现在的状态走一遍加载, 不改状态. 这里对照: 随机的程序与状态下, 预测的结局与
// 留下的效应, 等于紧接着让这个 fiber 单独加载 (别的 fiber 不走) 的实际结果; 试运行前后状态 (绑定、fiber、日志、编号) 不变.

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

function mulberry32(seed) {
  return function () {
    seed |= 0; seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// freer 程序: 指令表 -> 节点. ['try', 主体, handler] 是选择点
const freer = (ops, k = () => ({ done: true })) => {
  const node = (j) => {
    if (j === ops.length) return k();
    const rest = () => node(j + 1);
    const o = ops[j];
    if (Array.isArray(o)) return { op: I.try(freer(o[2], rest)), next: () => freer(o[1], () => ({ op: I.endTry(), next: rest })) };
    return { op: o, next: rest };
  };
  return node(0);
};

// 随机程序: 键 a、b 上的 put 与读, 自己的键 p 的 provide 与 put, 失败, 嵌套的选择点
function randomProg(rnd, depth = 0, len = 1 + Math.floor(rnd() * 4)) {
  const ops = [];
  for (let i = 0; i < len; i++) {
    const x = rnd();
    const k = rnd() < 0.5 ? "a" : "b";
    if (x < 0.3) ops.push(I.put(k, Math.floor(rnd() * 100)));
    else if (x < 0.45) ops.push(I.read(k));
    else if (x < 0.55) ops.push(I.provide("p", {}));
    else if (x < 0.62) ops.push(I.put("p", 7));
    else if (x < 0.75) ops.push(I.fail("f"));
    else if (depth < 2) ops.push(["try", randomProg(rnd, depth + 1), randomProg(rnd, depth + 1)]);
    else ops.push(I.put(k, 1));
  }
  return ops;
}

const prov = (k) => ({ name: `P${k}`, inject: [], local: [], optional: [], provide: [k], body: function* () { yield I.provide(k, {}); } });
const vals = (m, u) => {
  const b = m.bindings.get(u.key);
  const c = b && b.C.find((c) => c.token === u.token);
  return c ? JSON.parse(JSON.stringify(c.value)) : undefined;
};
// 实际的撤销栈 (从旧到新) 写成 dryRun 的效应的形状
function actual(m, f) {
  return [...f.acc].reverse().map((u) =>
    u.kind === "put" ? { kind: "put", name: u.name, value: vals(m, u) }
      : u.kind === "read" ? { kind: "read", name: u.name }
      : u.kind === "provide" ? { kind: "provide", name: u.key }
      : { kind: u.kind });
}
const shape = (effects) => effects.map((e) => (e.kind === "provide" ? { kind: "provide", name: e.name } : e.kind === "put" ? { kind: "put", name: e.name, value: e.value } : { kind: e.kind, name: e.name }));
const state = (m) => JSON.stringify([m.snapshot(), m.next, m.log.length]);
// 单独加载: 只走这个 fiber, 直到 Active、失败停下或走不动
function solo(m, id) {
  for (let n = 0; n < 1000; n++) {
    const f = m.fibers.get(id);
    if (f.phase === "active") return "active";
    if (f.phase === "inactive" && f.error) return "failed";
    const msg = m.step(id, { begin: true });
    if (!msg) return f.phase === "inactive" ? "blocked" : "stuck";
  }
  return "stuck";
}

check("随机程序与状态: 预测等于单独加载的结果, 试运行不改状态 (2000 例)", () => {
  const rnd = mulberry32(7);
  const seen = { active: 0, failed: 0, blocked: 0, catch: 0 };
  for (let i = 0; i < 2000; i++) {
    const m = new Manager({ keys: "core" });
    if (rnd() < 0.9) m.install(prov("a"));
    if (rnd() < 0.9) m.install(prov("b"));
    m.settle();
    const ops = randomProg(rnd);
    const provides = rnd() < 0.3;
    const plugin = { name: "R", inject: ["a", "b"], local: [], optional: [], provide: provides ? ["p"] : [], freer: true, body: () => freer(ops) };
    if (!provides) plugin.body = () => freer(ops.filter((o) => !(o.op === "provide" || (o.op === "put" && o.key === "p"))));
    const before = state(m);
    const pred = m.dryRun(plugin);
    assert.strictEqual(state(m), before, "dryRun changed the state");
    const id = m.install(plugin);
    const out = solo(m, id);
    assert.strictEqual(pred.outcome, out, `case ${i}: predicted ${pred.outcome}, actual ${out}\n${pred.steps.join("\n")}`);
    if (out === "active") assert.deepStrictEqual(shape(pred.effects), actual(m, m.fibers.get(id)), `case ${i}`);
    seen[out]++;
    if (pred.steps.includes("catch")) seen.catch++;
  }
  assert.ok(seen.active > 300 && seen.failed > 100 && seen.blocked > 50 && seen.catch > 200, JSON.stringify(seen));
});

check("已安装的 fiber: 预测它此刻从头加载, 自己现有的提供不算冲突; 效应等于它现在的撤销栈", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a")); m.install(prov("b"));
  const r = m.install({ name: "R", inject: ["a"], local: [], optional: [], provide: ["p"], freer: true,
    body: () => freer([I.provide("p", { v: 1 }), I.put("a", 3), I.read("p"), I.put("p", 4)]) });
  m.settle();
  const pred = m.dryRun(r);
  assert.strictEqual(pred.outcome, "active");
  assert.deepStrictEqual(shape(pred.effects), actual(m, m.fibers.get(r)));
});

check("ext: 没记住回答就停下 (needs-world), 世界不被问; 记住之后照回答走", () => {
  let asked = 0;
  const m = new Manager({ keys: "core", world: (name, req) => { asked++; return req.q === "ok" ? { v: 1 } : undefined; } });
  m.install(prov("a")); m.settle();
  const mk = (q) => ({ name: "E", inject: ["a"], local: [], optional: [], provide: [], freer: true,
    body: () => ({ op: I.ext({ q }), next: (x) => ({ op: I.put("a", x.v), next: () => ({ done: true }) }) }) });
  assert.strictEqual(m.dryRun(mk("ok")).outcome, "needs-world");
  assert.strictEqual(asked, 0);
  const id = m.install(mk("ok")); m.settle();
  assert.strictEqual(m.fibers.get(id).phase, "active");
  const p = m.dryRun(mk("ok"));
  assert.strictEqual(p.outcome, "active");
  assert.deepStrictEqual(shape(p.effects), [{ kind: "put", name: "a", value: 1 }]);
  assert.strictEqual(asked, 1);
});

check("资源不获取, emit 不投递: 只记下", () => {
  let acquired = 0, got = 0;
  const mod = { acquire: () => { acquired++; return {}; }, release: () => {} };
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  m.install({ name: "L", inject: ["a"], local: [], optional: [], provide: [], body: function* () { yield I.on("ev", function* () { got++; }); } });
  m.settle();
  const p = m.dryRun({ name: "S", inject: ["a"], local: [], optional: [], provide: [], body: function* () {
    const h = yield I.resource(mod, []); yield I.emit("ev", 1); yield I.put("a", h.dryRun ? "placeholder" : "real"); } });
  assert.strictEqual(p.outcome, "active");
  assert.strictEqual(acquired, 0);
  m.settle();
  assert.strictEqual(got, 0);
  assert.deepStrictEqual(p.steps, ["resource (not acquired)", "emit ev (not delivered)", "put a", "active"]);
});

// 前端生成的插件 (racket/catch.rkt、ocaml/catch_plugins.ml), 默认的键卫生模式
if (process.argv[2]) {
  const P = require(require("path").resolve(process.argv[2]));
  check("生成的插件: 装上之前就能看到 namer 会走 handler、留下 base、plain、tail", () => {
    const m = new Manager();
    m.install(P.tools_host); m.install(P.config); m.settle();
    const p = m.dryRun(P.namer);
    assert.strictEqual(p.outcome, "active");
    assert.ok(p.steps.includes("catch"));
    assert.deepStrictEqual(p.effects.filter((e) => e.kind === "put").map((e) => e.value.name), ["base", "plain", "tail"]);
    const q = m.dryRun(P.nested);
    assert.deepStrictEqual(q.effects.filter((e) => e.kind === "put").map((e) => e.value.name), ["c"]);
  });
}

console.log(`${checks} checks passed`);
