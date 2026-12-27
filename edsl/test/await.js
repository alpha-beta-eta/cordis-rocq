"use strict";
// 用法: node test/await.js [次数] [生成的模块]
// 加载中途等待 (edsl/FREER.md 26): I.await(k) 读一个键, 键不在时 fiber 停在这条指令上. 停着的 fiber 不挡耐心调度开始别的
// fiber; 键出现后, 根 freer fiber (提供东西的也是, Rewind.v 2026-12-27 起) 只撤掉碰过 k 的项, 从撤到的地方续上 (theories/Ext/Rewind.v 的 es_rewind、
// es_done、es_resume; 与可选依赖的组合是 theories/Ext/RewindOpt.v 的 ro_grow), 别的照常卸载重来. 随机对拍: 先装等待者、后装提供者, 结局与先装提供者的一次加载相同.

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

// 程序: 指令, 或 (上一步的输出) => 指令
const freer = (ops) => {
  const node = (j, prev) => {
    if (j === ops.length) return { done: true };
    const o = ops[j];
    return { op: typeof o === "function" ? o(prev) : o, next: (v) => node(j + 1, v) };
  };
  return node(0, undefined);
};
const prov = (k, v = {}) => ({ name: `P${k}`, inject: [], local: [], optional: [], provide: [k], body: function* () { yield I.provide(k, v); } });
const plug = (ops, extra = {}) => ({ name: "W", inject: ["a"], local: [], optional: ["k"], provide: [], freer: true, body: () => freer(ops), ...extra });
const vals = (m, k) => m.bindings.get(k).C.map((c) => c.value);
const tokens = (m, k) => m.bindings.get(k).C.map((c) => c.token);
const mine = (m, r) => m.log.filter((l) => l.startsWith(`#${r} `)).map((l) => l.slice(String(r).length + 2));

check("键不在: 停在 await 上, 之前的 put 留着; 提供者装上后就地续上 (token 不变, 不撤)", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const r = m.install(plug([I.put("a", 1), I.await("k"), (v) => I.put("a", v.n), I.put("a", 3)]));
  m.settle();
  const f = m.fibers.get(r);
  assert.strictEqual(f.phase, "loading");
  assert.strictEqual(f.awaiting, "k");
  assert.deepStrictEqual(vals(m, "a"), [1]);
  const t1 = tokens(m, "a")[0];
  m.install(prov("k", { n: 2 }));
  m.settle();
  assert.strictEqual(f.phase, "active");
  assert.deepStrictEqual(vals(m, "a"), [1, 2, 3]);
  assert.strictEqual(tokens(m, "a")[0], t1);
  const log = mine(m, r);
  assert.ok(log.includes("resume") && !log.some((l) => l.startsWith("undo")) && !log.includes("unloaded"));
});

check("之前读过 k (readOpt 得 null): 撤到那一读之前再续上", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const r = m.install(plug([I.put("a", 1), I.readOpt("k"), (v) => I.put("a", v === null ? "none" : "some"), I.await("k"), I.put("a", 9)]));
  m.settle();
  assert.deepStrictEqual(vals(m, "a"), [1, "none"]);
  const t1 = tokens(m, "a")[0];
  m.install(prov("k", { n: 2 }));
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.deepStrictEqual(vals(m, "a"), [1, "some", 9]);
  assert.strictEqual(tokens(m, "a")[0], t1);
  assert.deepStrictEqual(mine(m, r).filter((l) => l.startsWith("undo")), ["undo put", "undo read"]);
});

check("生成器形式: 键出现时整个卸载、重新加载; 提供者 (freer) 就地续上 (Rewind.v 2026-12-27 起)", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const r = m.install({ name: "G", inject: ["a"], local: [], optional: ["k"], provide: [],
    body: function* () { yield I.put("a", 1); const v = yield I.await("k"); yield I.put("a", v.n); } });
  const q = m.install(plug([I.put("a", 10), I.await("k"), I.provide("q", {})], { name: "Q", provide: ["q"] }));
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "loading");
  assert.strictEqual(m.fibers.get(q).phase, "loading");
  const t1 = tokens(m, "a");
  m.install(prov("k", { n: 2 }));
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.strictEqual(m.fibers.get(q).phase, "active");
  assert.ok(mine(m, r).includes("unloaded"));
  assert.ok(!mine(m, q).includes("unloaded") && mine(m, q).includes("resume"));
  assert.deepStrictEqual(tokens(m, "a").filter((t) => t1.includes(t)).length, 1); // 只留下 Q 在 await 之前的 put
  assert.ok(m.bindings.has("q"));
});

check("停着的 fiber 不挡耐心调度: 同一批里后装的提供者照常开始", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const r = m.install(plug([I.await("k"), (v) => I.put("a", v.n)]));
  m.install({ name: "slow", inject: ["a"], local: [], optional: [], provide: ["k"], body: function* () { yield I.put("a", 0); yield I.provide("k", { n: 5 }); } });
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.deepStrictEqual(vals(m, "a"), [0, 5]);
});

check("依赖的键都在时 await 就是 read; 声明以外的键失败", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a")); m.install(prov("k", { n: 4 }));
  const r = m.install(plug([I.await("k"), (v) => I.put("a", v.n)]));
  const bad = m.install(plug([I.await("zz")], { name: "B" }));
  m.settle();
  assert.deepStrictEqual(vals(m, "a"), [4]);
  assert.ok(mine(m, r).includes("await k"));
  assert.match(m.fibers.get(bad).error, /undeclared key zz/);
});

check("停着时被 dispose 或 restart: 照常卸载; 试运行说 waits; explain 说在等哪个键", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const ops = [I.put("a", 1), I.await("k"), I.put("a", 2)];
  m.settle();
  assert.strictEqual(m.dryRun(plug(ops)).outcome, "waits");
  const r = m.install(plug(ops));
  m.settle();
  assert.match(m.explain(r), /waiting for k\n\s+needs k: no fiber provides it/);
  assert.ok(m.restart(r)); m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "loading");
  assert.deepStrictEqual(vals(m, "a"), [1]);
  m.dispose(r); m.settle();
  assert.ok(!m.fibers.has(r));
  assert.deepStrictEqual(vals(m, "a"), []);
});

check("par 的分支里 await 一个不在的键: 程序失败", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const r = m.install(plug([], { body: () => ({ op: I.par([{ op: I.await("k"), next: () => ({ done: true }) }, { done: true }]), next: () => ({ done: true }) }) }));
  m.settle();
  assert.match(m.fibers.get(r).error, /await k inside a par branch/);
});

check("回卷着等必需键时可选键变了: 不卡住 (以前 _changedKeys 只看必需键, 会一直等)", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a"));
  m.install(prov("b"));
  const r = m.install(plug([I.put("a", 1), I.read("b"), I.put("a", 2)], { inject: ["a", "b"], rewind: true }));
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  const pb = [...m.fibers.values()].find((f) => f.plugin.name === "Pb").id;
  m.dispose(pb);
  m.settle();
  const f = m.fibers.get(r);
  assert.deepStrictEqual(f.wait, { ks: ["b"] });
  assert.deepStrictEqual(vals(m, "a"), [1]);
  m.install(prov("k", { n: 1 })); // 等着时可选键出现: 放弃等待 (es_give), 整个卸载再重新加载
  m.install(prov("b"));
  m.settle();
  assert.strictEqual(f.phase, "active");
  assert.ok(mine(m, r).includes("give divert"));
  assert.deepStrictEqual(vals(m, "a"), [1, 2]);
  assert.ok(pa !== undefined);
});

// ---- 随机: 先等后到 与 先到 的结局相同
const rnd = (seed) => { let a = seed >>> 0; return () => { a = (a + 0x6d2b79f5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; };
const N = Number(process.argv[2] ?? 2000);
let resumed = 0, reloaded = 0;
for (let s = 1; s <= N; s++) {
  const R = rnd(s);
  const gen = (n) => Array.from({ length: n }, () => {
    const x = R();
    if (x < 0.4) { const v = Math.floor(R() * 50); return I.put("a", v); }
    if (x < 0.55) return I.read("a");
    if (x < 0.75) return I.readOpt("k");
    return I.await("k");
  });
  const ops = [...gen(Math.floor(R() * 4)), I.await("k"), ...gen(Math.floor(R() * 4))];
  const kv = { n: Math.floor(R() * 9) };
  const extra = R() < 0.3 ? { body: function* () { for (const o of ops) yield o; } , freer: false } : {};
  const run = (late) => {
    const m = new Manager({ keys: "core" });
    m.install(prov("a"));
    if (!late) m.install(prov("k", kv));
    const r = m.install(plug(ops, extra));
    m.settle();
    if (late) { assert.strictEqual(m.fibers.get(r).phase, "loading", `seed ${s}`); m.install(prov("k", kv)); m.settle(); }
    const f = m.fibers.get(r);
    return { m, r, out: { phase: f.phase, a: vals(m, "a"), acc: f.acc.map((u) => `${u.kind} ${u.name ?? ""}`) } };
  };
  const a = run(true), b = run(false);
  assert.deepStrictEqual(a.out, b.out, `seed ${s}`);
  if (mine(a.m, a.r).includes("unloaded")) reloaded++; else resumed++;
}
check(`随机: ${N} 个程序先等后到与先到的结局相同 (就地续上 ${resumed}, 重新加载 ${reloaded})`, () => {});

if (process.argv[3]) {
  const P = require(require("path").resolve(process.argv[3]));
  check("生成的 late-namer: freer 形式; 先装停在 await config 上, config 装上后登记", () => {
    assert.strictEqual(P.late_namer.freer, true);
    const m = new Manager();
    m.install(P.tools_host);
    const r = m.install(P.late_namer);
    m.settle();
    assert.strictEqual(m.fibers.get(r).phase, "loading");
    const names = () => [...m.bindings.values()].flatMap((b) => b.C.map((c) => c.value.name)).sort();
    assert.deepStrictEqual(names(), ["early"]);
    m.install(P.config);
    m.settle();
    assert.strictEqual(m.fibers.get(r).phase, "active");
    assert.deepStrictEqual(names(), ["early", "pet"]);
    assert.ok(!mine(m, r).includes("unloaded"));
  });
}
console.log(`${checks} checks passed`);
