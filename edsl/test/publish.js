"use strict";
// 用法: node test/publish.js [随机程序数]
// 贡献在 fiber 是 Active 时才对外可见 (docs/extensions/PUBLISH.md) 在 runtime/rt.js 上: 该文第 4 节的四个例子, 读者看得到自己的贡献,
// 随机程序上逐步核对, 以及声明与不声明 rewind 落定后公布的内容相同 (theories/Ext/PublishRewind.v 的 rewind_published).

const assert = require("assert");
const { Manager, I } = require("../runtime/rt.js");

const N = Number(process.argv[2] ?? 1000);
let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

const plug = (name, fields, body) =>
  ({ name, inject: [], local: [], optional: [], provide: [], body, ...fields });
const prov = (k, inject = []) => plug(`P${k}`, { inject, provide: [k] }, function* () { yield I.provide(k, {}); });
const gen = (name, inject, ops) => plug(name, { inject }, function* () { for (const o of ops) yield o; });
// freer 程序: 指令表 -> 节点
const freer = (name, inject, ops, rewind) => {
  const node = (j) => (j === ops.length ? { done: true } : { op: ops[j], next: () => node(j + 1) });
  return plug(name, { inject, freer: true, rewind }, () => node(0));
};
const entry = (name, more = {}) => ({ name, public: true, ...more });
const read = (m, k, name, tag = null) => {
  const r = m.resolve(k, name, { public: true, tag });
  return r === null ? "unbound" : r.kind === "one" ? r.tag : r.kind;
};
const raw = (m, k) => m.bindings.get(k).C.length; // 不过滤的贡献数
// 走一个 fiber, 直到条件成立
const drive = (m, id, until) => { for (let i = 0; i < 100; i++) { if (until()) return; m.step(id); } assert.fail("drive: 条件一直不成立"); };

check("例一: 会失败的加载不让 Active 的 fiber 的名字变成冲突", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a")); m.install(gen("甲", ["a"], [I.put("a", entry("x"))])); m.settle();
  const b = m.install(gen("乙", ["a"], [I.put("a", entry("x")), I.fail("no")]));
  drive(m, b, () => raw(m, "a") === 2);
  assert.strictEqual(m.fibers.get(b).phase, "loading");
  assert.strictEqual(read(m, "a", "x"), "甲");
  assert.strictEqual(m.contributions("a").length, 1);
  assert.strictEqual(m.chain("a", "x", { public: true }).length, 1);
  m.settle();
  assert.ok(m.fibers.get(b).error);
  assert.strictEqual(read(m, "a", "x"), "甲");
});

check("例二: 提供者离开 Active, 贡献当即全部不可见, 虽然撤销被依赖者挡着", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a"));
  const p = m.install(plug("P", { inject: ["a"], provide: ["b"] },
    function* () { yield I.put("a", entry("x")); yield I.put("a", entry("y")); yield I.provide("b", {}); }));
  m.install(gen("D", ["b"], []));
  m.settle();
  assert.deepStrictEqual([read(m, "a", "x"), read(m, "a", "y")], ["P", "P"]);
  m.dispose(p);
  assert.strictEqual(m.step(p), "leave");
  assert.strictEqual(m.step(p), null); // 守卫挡着, 一项也不撤
  assert.strictEqual(raw(m, "a"), 2);
  assert.deepStrictEqual([read(m, "a", "x"), read(m, "a", "y")], ["absent", "absent"]);
  m.settle();
  assert.strictEqual(raw(m, "a"), 0);
});

check("例三: 子 fiber 各自公布, 不等父 fiber, 父 fiber 后来失败也一样", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a")); m.settle();
  const q = m.install(gen("Q", ["a"], [I.spawn(gen("C", ["a"], [I.put("a", entry("x"))])), I.fail("no")]));
  drive(m, q, () => [...m.fibers.values()].some((f) => f.parent === q));
  const c = [...m.fibers.values()].find((f) => f.parent === q);
  drive(m, c.id, () => c.phase === "active");
  assert.strictEqual(m.fibers.get(q).phase, "loading");
  assert.strictEqual(read(m, "a", "x"), c.scope);
  drive(m, q, () => m.fibers.get(q).error !== null);
  assert.strictEqual(read(m, "a", "x"), c.scope);
  m.settle();
  assert.strictEqual(read(m, "a", "x"), "absent");
});

check("例四: 依赖不再回来, 声明 rewind 与不声明公布的内容相同", () => {
  for (const rewind of [true, false]) {
    const m = new Manager({ keys: "core" });
    const pa = m.install(prov("a")); m.install(prov("b"));
    const r = m.install(freer("R", ["a", "b"], [I.put("b", entry("x")), I.put("a", entry("y"))], rewind));
    m.settle();
    assert.strictEqual(read(m, "b", "x"), "R");
    m.dispose(pa); m.settle();
    assert.strictEqual(m.fibers.get(r).phase, rewind ? "loading" : "inactive");
    assert.strictEqual(raw(m, "b"), rewind ? 1 : 0);
    assert.strictEqual(read(m, "b", "x"), "absent");
    const from = m.log.length;
    m.install(prov("a")); m.settle();
    assert.strictEqual(m.fibers.get(r).phase, "active");
    assert.strictEqual(read(m, "b", "x"), "R");
    // 留下的那份没有重做
    assert.strictEqual(m.log.slice(from).some((l) => /put b/.test(l)), !rewind);
  }
});

check("读者看得到自己还没公布的贡献, 看不到别人的; 私有名因此与不过滤时相同", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a")); m.install(gen("甲", ["a"], [I.put("a", entry("x"))])); m.settle();
  const b = m.install(gen("乙", ["a"], [I.put("a", entry("x")), I.put("a", { name: "s", v: 1 }), I.fail("no")]));
  drive(m, b, () => raw(m, "a") === 3);
  assert.strictEqual(read(m, "a", "x", "乙"), "conflict");
  assert.strictEqual(read(m, "a", "x", "丙"), "甲");
  assert.strictEqual(m.resolve("a", "s", { tag: "乙" }).kind, "one");
  assert.strictEqual(m.resolve("a", "s", { tag: "甲" }).kind, "absent");
  assert.strictEqual(m.contributions("a").length, 1);
  assert.strictEqual(m.contributions("a", { tag: "乙" }).length, 3);
  assert.strictEqual(m.chain("a", "x", { public: true, tag: "乙" }).length, 2);
});

check("守卫 when 只对看得到的贡献求值: 条件在贡献者提交时才成立", () => {
  const m = new Manager({ keys: "core" });
  m.install(prov("a")); m.install(gen("甲", ["a"], [I.put("a", entry("x", { when: "f" }))])); m.settle();
  const b = m.install(gen("乙", ["a"], [I.put("a", entry("f"))]));
  drive(m, b, () => raw(m, "a") === 2);
  assert.strictEqual(read(m, "a", "x"), "absent");
  m.settle();
  assert.strictEqual(read(m, "a", "x"), "甲");
});

// ---- 随机程序
function rng(a) { // mulberry32
  return () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
const KEYS = ["a", "b", "c"];
function world(r, { fails, spawns }) {
  const pick = (xs) => xs[Math.floor(r() * xs.length)];
  const puts = (inject, n) => Array.from({ length: n }, () => I.put(pick(inject), entry(pick(["x", "y", "z"]), { prio: Math.floor(r() * 2) })));
  const inj = () => { const s = KEYS.filter(() => r() < 0.6); return s.length ? s : [pick(KEYS)]; };
  const hosts = [prov("a"), prov("b", r() < 0.4 ? ["a"] : []), prov("c", r() < 0.4 ? ["b"] : [])];
  const rs = [];
  for (let i = 0; i < 4; i++) {
    const inject = inj(), ops = puts(inject, 1 + Math.floor(r() * 4));
    if (spawns && r() < 0.3) {
      const ci = [pick(inject)];
      ops.splice(Math.floor(r() * (ops.length + 1)), 0, I.spawn(gen(`C${i}`, ci, puts(ci, 1 + Math.floor(r() * 2)))));
    }
    if (fails && r() < 0.25) ops.splice(Math.floor(r() * (ops.length + 1)), 0, I.fail("no"));
    rs.push({ name: `R${i}`, inject, ops, freer: r() < 0.7 });
  }
  return { hosts, rs };
}
const sorted = (xs) => [...xs].sort((a, b) => a - b);

// 每个绑定上可见的 token: 经 published, 与从累加器算出的 (Active 的 fiber 持有的、落在这份提供上的 put, 即 pub_ops)
const seenTokens = (m) => new Map([...m.bindings].map(([k, b]) => [b.pid, sorted(m.published(b).map((c) => c.token))]));
function accTokens(m, pid) {
  const out = [];
  for (const f of m.fibers.values())
    if (f.phase === "active") for (const u of f.acc) if (u.kind === "put" && u.pid === pid) out.push(u.token);
  return sorted(out);
}
const act = (m) => new Set([...m.fibers.values()].filter((f) => f.phase === "active").map((f) => f.id));

check(`随机程序 ${N} 个, 逐步: 可见的贡献恰是 Active 的 fiber 持有的; 只有提交与离开改变它`, () => {
  let steps = 0, hidden = 0, commits = 0, leaves = 0, rewinds = 0, waits = 0;
  for (let s = 0; s < N; s++) {
    const r = rng(s + 1), w = world(r, { fails: true, spawns: true });
    const m = new Manager({ keys: "core" });
    const mk = [...w.hosts, ...w.rs.map((p) => (p.freer ? freer(p.name, p.inject, p.ops, true) : gen(p.name, p.inject, p.ops)))];
    const roots = mk.map((p) => ({ p, id: m.install(p) }));
    let seen = seenTokens(m), on = act(m);
    for (let i = 0; i < 160; i++) {
      if (r() < 0.06) {
        const x = roots[Math.floor(r() * roots.length)];
        if (!m.fibers.has(x.id)) x.id = m.install(x.p);
        else if (r() < 0.5) m.dispose(x.id);
        else m.restart(x.id);
      } else {
        const ids = [...m.fibers.keys()];
        if (ids.length === 0) continue;
        const msg = m.step(ids[Math.floor(r() * ids.length)]);
        if (msg === null) continue;
        if (/^rewind/.test(msg)) rewinds++;
      }
      steps++;
      const seen2 = seenTokens(m), on2 = act(m);
      for (const [pid, ts] of seen2) assert.deepStrictEqual(ts, accTokens(m, pid), `种子 ${s} 第 ${i} 步`);
      const same = on.size === on2.size && [...on].every((x) => on2.has(x));
      if (same) { for (const [pid, ts] of seen2) if (seen.has(pid)) assert.deepStrictEqual(ts, seen.get(pid), `种子 ${s} 第 ${i} 步: 没有提交也没有离开, 可见的贡献却变了`); }
      else { for (const x of on2) if (!on.has(x)) commits++; for (const x of on) if (!on2.has(x)) leaves++; }
      for (const b of m.bindings.values()) if (b.C.length > seen2.get(b.pid).length) { hidden++; break; }
      if ([...m.fibers.values()].some((f) => f.wait)) waits++;
      seen = seen2; on = on2;
    }
  }
  console.log(`  ${steps} 步, 提交 ${commits}, 离开 ${leaves}, 开始回卷 ${rewinds}; ${hidden} 个状态上有未公布的贡献, ${waits} 个状态上有 fiber 在等`);
  assert.ok(hidden > 0 && commits > 0 && leaves > 0 && rewinds > 0 && waits > 0);
});

check(`随机程序 ${N} 个, 同样的操作: 声明 rewind 与不声明, 每次落定后公布的内容相同`, () => {
  let settled = 0, waiting = 0, differ = 0;
  for (let s = 0; s < N; s++) {
    const r = rng(1e6 + s), w = world(r, { fails: false, spawns: false });
    const ms = [true, false].map((rewind) => {
      const m = new Manager({ keys: "core" });
      const ps = [...w.hosts, ...w.rs.map((p) => freer(p.name, p.inject, p.ops, rewind))];
      return { m, roots: ps.map((p) => ({ p, id: m.install(p) })) };
    });
    // 每个键上可见的 (标记, 值) 与每个名字的解析
    const view = (m) => KEYS.map((k) => { const b = m.bindings.get(k);
      return b ? [m.published(b).map((c) => JSON.stringify([c.tag, c.value])).sort(), ["x", "y", "z"].map((n) => m.resolve(k, n, { public: true }))] : null; });
    const all = (m) => KEYS.map((k) => m.bindings.get(k)?.C.length ?? -1);
    for (let i = 0; i < 6; i++) {
      if (i > 0) {
        const j = Math.floor(r() * w.hosts.length), dis = r() < 0.6;
        for (const { m, roots } of ms) {
          const x = roots[j];
          if (!m.fibers.has(x.id)) x.id = m.install(x.p); else if (dis) m.dispose(x.id); else m.restart(x.id);
        }
      }
      const seed = Math.floor(r() * 1e9);
      for (const { m } of ms) m.settle({ seed });
      assert.deepStrictEqual(view(ms[0].m), view(ms[1].m), `种子 ${s} 第 ${i} 次落定`);
      settled++;
      if ([...ms[0].m.fibers.values()].some((f) => f.wait)) waiting++;
      if (JSON.stringify(all(ms[0].m)) !== JSON.stringify(all(ms[1].m))) differ++;
    }
  }
  console.log(`  ${settled} 次落定, 其中 ${waiting} 次有 fiber 还在等, ${differ} 次未过滤的贡献数不同`);
  assert.ok(waiting > 0 && differ > 0);
});

console.log(`${checks} checks passed`);
