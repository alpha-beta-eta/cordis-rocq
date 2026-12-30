"use strict";
// 用法: node test/rewind.js
// 局部回卷 (edsl/FREER.md 21, theories/Ext/Rewind.v): freer 形式的程序在一个依赖换了提供者时只撤到不再碰它的地方,
// 留下的 put 不动 (token 不变), 那个键回来之后从撤到的节点继续. 逐步对照演算的是 difftest/rewind/; 这里在 rt.js 自己的
// settle 下看结局.

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

const prov = (k) => ({ name: `P${k}`, inject: [], local: [], optional: [], provide: [k], body: function* () { yield I.provide(k, {}); } });
// freer 程序: 指令表 -> 节点
const freer = (ops) => { const node = (j) => (j === ops.length ? { done: true } : { op: ops[j], next: () => node(j + 1) }); return node(0); };
const rew = (ops, extra = {}) => ({ name: "R", inject: ["a", "b"], local: [], optional: [], provide: [], freer: true, rewind: true, body: () => freer(ops()), ...extra });
const tokens = (m, k) => m.bindings.get(k).C.map((c) => c.token);

check("先 put b 再 put a: a 换了提供者, b 上的 put 留着, 从 put a 继续", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const r = m.install(rew(() => [I.put("b", 1), I.put("a", 2)]));
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  const tb = tokens(m, "b"), ta = tokens(m, "a");
  const from = m.log.length;
  m.restart(pa); m.settle();
  const log = m.log.slice(from).filter((l) => l.startsWith(`#${r} `));
  assert.deepStrictEqual(log, [`#${r} rewind a leave`, `#${r} undo put`, `#${r} done`, `#${r} resume`, log[4], `#${r} active`]);
  assert.match(log[4], /^#\d+ put a#\d+$/);
  assert.deepStrictEqual(tokens(m, "b"), tb);         // 留下的贡献就是原来那个
  assert.notDeepStrictEqual(tokens(m, "a"), ta);
  assert.strictEqual(m.fibers.get(r).phase, "active");
});

check("先 put a: 撤空, 从头再跑 (es_done 在空栈上)", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const r = m.install(rew(() => [I.put("a", 1), I.put("b", 2)]));
  m.settle();
  const tb = tokens(m, "b");
  m.restart(pa); m.settle();
  assert.notDeepStrictEqual(tokens(m, "b"), tb);
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.deepStrictEqual(m.bindings.get("a").C.map((c) => c.value), [1]);
});

// 计数按撤销栈里留下的项重数 (rt.js 的 _recount): 子 fiber 的作用域与层的 seq 与从头加载时相同
const idle = (n) => ({ name: n, inject: [], local: [], optional: [], provide: [], body: function* () {} });
const kids = (m, r) => [...m.fibers.values()].filter((f) => f.parent === r).map((f) => [f.plugin.name, f.scope]).sort();
const seqs = (m, r) => m.fibers.get(r).acc.filter((u) => u.kind === "layer").map((u) => [u.info.value.set, u.info.seq]).reverse();
check("回卷以后 spawn 的子 fiber, 作用域与原来相同; spawn 在读 a 之前的也撤掉重来", () => {
  for (const rewind of [true, false]) {
    const m = new Manager({ keys: "core" });
    const pa = m.install(prov("a")); m.install(prov("b"));
    const r = m.install(rew(() => [I.put("b", 1), I.spawn(idle("k0")), I.read("a"), I.spawn(idle("k1"))], { rewind }));
    m.settle();
    const want = [["k0", "R/0"], ["k1", "R/1"]];
    assert.deepStrictEqual(kids(m, r), want);
    for (let i = 0; i < 3; i++) { m.restart(pa); m.settle(); assert.deepStrictEqual(kids(m, r), want); }
  }
});

check("回卷留下前面的层: 后面重放的层 seq 接着留下的数", () => {
  require("../runtime/lab.js");
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a"));
  const r = m.install(rew(() => [I.put("knob", { set: "a" }), I.read("a"), I.put("knob", { set: "b" })], { host: "lab", inject: ["a", "knob"] }));
  m.settle();
  const want = [["a", 0], ["b", 1]];
  assert.deepStrictEqual(seqs(m, r), want);
  const from = m.log.length;
  m.restart(pa); m.settle();
  assert.ok(m.log.slice(from).includes(`#${r} resume`));
  assert.deepStrictEqual(seqs(m, r), want);
  m.dispose(r); m.settle();
});

check("等着时 a 不回来: 停在 Loading, 不挡别的 fiber 开始; restart 放弃, 全部撤走", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const r = m.install(rew(() => [I.put("b", 1), I.put("a", 2)]));
  m.settle();
  m.dispose(pa); m.settle();
  const f = m.fibers.get(r);
  assert.ok(f.wait && f.phase === "loading");
  assert.strictEqual(m.bindings.get("b").C.length, 1);
  const q = m.install({ ...prov("c"), name: "Q" }); m.settle();   // 耐心调度: 等着的 fiber 不算在加载
  assert.strictEqual(m.fibers.get(q).phase, "active");
  assert.ok(m.restart(r)); m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "inactive");
  assert.strictEqual(m.bindings.get("b").C.length, 0);
});

check("等着时留下的 b 也变了: 放弃途中撤到不碰 b, 再等两个键 (es_deeper)", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); const pb = m.install(prov("b"));
  const r = m.install(rew(() => [I.put("b", 1), I.put("a", 2)]));
  m.settle();
  m.dispose(pa); m.settle();
  m.restart(pb); m.settle();
  const f = m.fibers.get(r);
  assert.ok(m.log.some((l) => l === `#${r} give divert`) && m.log.some((l) => l === `#${r} deeper b`));
  assert.deepStrictEqual(f.wait.ks.sort(), ["a", "b"]);
  m.install(prov("a")); m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.deepStrictEqual(m.bindings.get("b").C.map((c) => c.value), [1]);
});

check("生成器写的、没标 rewind 的照常卸载", () => {
  for (const extra of [{ rewind: false }, { freer: false, body: function* () { yield I.put("b", 1); yield I.put("a", 2); } }]) {
    const m = new Manager({ keys: "core" });
    const pa = m.install(prov("a")); m.install(prov("b"));
    const r = m.install(rew(() => [I.put("b", 1), I.put("a", 2)], extra));
    m.settle();
    m.restart(pa); m.settle();
    assert.ok(!m.log.some((l) => l.startsWith(`#${r} rewind`)));
    assert.strictEqual(m.fibers.get(r).phase, "active");
  }
});

// 提供东西的插件也回卷 (Rewind.v 2026-12-27 起, cordis-rocq e5dd5ee: es_rewind 问 TotF, Kept 不留 provide 项):
// 提供项总被撤掉, 撤它要等依赖者卸载 (守卫 held, 卸载里一项也不先撤); 读 a 之前的 put 留着
const dep = { name: "D", inject: ["p", "b"], local: [], optional: [], provide: [], body: function* () { yield I.read("p"); yield I.put("b", 100); } };
check("提供 p 的插件: a 换了提供者, 依赖者先卸载, 才撤 provide; 读 a 之前的 put 留着, 续上后依赖者重新加载", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const r = m.install(rew(() => [I.put("b", 1), I.read("a"), I.provide("p", { n: 1 }), I.put("b", 2)], { provide: ["p"] }));
  const d = m.install(dep);
  m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.strictEqual(m.fibers.get(d).phase, "active");
  const tb1 = m.bindings.get("b").C.find((c) => c.value === 1).token;
  const from = m.log.length;
  m.restart(pa); m.settle();
  const log = m.log.slice(from);
  const at = (l) => { const i = log.indexOf(l); assert.ok(i >= 0, `${l} 不在 ${JSON.stringify(log)}`); return i; };
  assert.strictEqual(log.filter((l) => l.startsWith(`#${r} `))[0], `#${r} rewind a leave`);
  assert.ok(at(`#${d} unloaded`) < at(`#${r} undo provide`));             // 守卫: 依赖者卸载完才撤提供项
  assert.ok(at(`#${r} undo put`) > at(`#${d} unloaded`));                 // 提供项之上的 put 也等着 (守卫挡整个卸载)
  assert.ok(at(`#${r} done`) > at(`#${r} undo read`) && at(`#${r} resume`) > at(`#${r} done`));
  assert.ok(!log.includes(`#${r} unloaded`));
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.strictEqual(m.fibers.get(d).phase, "active");
  assert.strictEqual(m.bindings.get("b").C.find((c) => c.value === 1).token, tb1); // 读 a 之前的 put 就是原来那个
  assert.deepStrictEqual(m.bindings.get("b").C.map((c) => c.value).sort((x, y) => x - y), [1, 2, 100]);
});
check("提供 p 的插件: 依赖者在, a 消失时撤到读 a 之下等着, p 不在场, 依赖者也不在; a 回来两者都续上", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const r = m.install(rew(() => [I.put("b", 1), I.read("a"), I.provide("p", { n: 1 })], { provide: ["p"] }));
  const d = m.install(dep);
  m.settle();
  m.dispose(pa); m.settle();
  const f = m.fibers.get(r);
  assert.ok(f.wait && f.phase === "loading");
  assert.ok(!m.bindings.has("p"));
  assert.strictEqual(m.fibers.get(d).phase, "inactive");
  assert.deepStrictEqual(m.bindings.get("b").C.map((c) => c.value), [1]);
  m.install(prov("a")); m.settle();
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.strictEqual(m.fibers.get(d).phase, "active");
});

// 不碰键的资源与 on 登记 (edsl/FREER.md 32): 回卷留下它们, 从它们之后继续
const counter = () => {
  const st = { acquired: 0, released: 0 };
  st.mod = { acquire: (v, async) => { st.acquired++; return async ? Promise.resolve({ v }) : { v }; }, release: () => { st.released++; } };
  return st;
};
check("资源与 on 在读 a 之前: a 换了提供者, 资源不重新获取, 登记留着, 从读 a 继续", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const st = counter();
  const r = m.install(rew(() => [I.resource(st.mod, [1, false]), I.on("ev", () => freer([I.put("b", 9)])), I.read("a"), I.put("b", 2)]));
  m.settle();
  m.restart(pa); m.settle();
  const log = m.log.filter((l) => l.startsWith(`#${r} rewind`));
  assert.strictEqual(log.length, 1);
  assert.deepStrictEqual([st.acquired, st.released], [1, 0]);
  assert.strictEqual(m.fibers.get(r).phase, "active");
  m.emit("ev", {}); m.settle();
  assert.deepStrictEqual(m.bindings.get("b").C.map((c) => c.value).sort(), [2, 9]);
  // 有了反应子 fiber (spawn 项) 也回卷 (Rewind.v 2026-12-27 起的 es_retire): 先处置子 fiber、等它移除, 撤掉 spawn 项,
  // 资源与登记仍留着
  const from = m.log.length;
  m.restart(pa); m.settle();
  const log2 = m.log.slice(from).filter((l) => l.startsWith(`#${r} `));
  assert.strictEqual(log2[0], `#${r} rewind a leave`);
  assert.ok(log2.some((l) => l.startsWith(`#${r} retire #`)) && log2.includes(`#${r} undo spawn`) && log2.includes(`#${r} done`));
  assert.deepStrictEqual([st.acquired, st.released], [1, 0]);
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.ok(![...m.fibers.values()].some((f) => f.parent === r));
});
// spawn 过的也回卷: spawn 项不留 (Kept 只留操作), 撤到它之下才 done; 子 fiber 先处置、移除, 续上后重新 spawn
const kid = (v) => ({ name: `K${v}`, inject: ["b"], local: [], optional: [], provide: [], body: function* () { yield I.put("b", v); } });
check("spawn 在读 a 之后: 子 fiber 先处置、移除, 撤到读 a, 读 a 之前的 put 留着, 续上后重新 spawn", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const r = m.install(rew(() => [I.put("b", 1), I.read("a"), I.spawn(kid(5)), I.put("b", 2)]));
  m.settle();
  const c1 = [...m.fibers.values()].find((f) => f.parent === r).id;
  const tb1 = m.bindings.get("b").C.find((c) => c.value === 1).token;
  const from = m.log.length;
  m.restart(pa); m.settle();
  const log = m.log.slice(from);
  const at = (l) => { const i = log.indexOf(l); assert.ok(i >= 0, `${l} 不在 ${JSON.stringify(log)}`); return i; };
  assert.strictEqual(log.filter((l) => l.startsWith(`#${r} `))[0], `#${r} rewind a leave`);
  assert.ok(at(`#${r} retire #${c1}`) < at(`#${c1} unloaded`) && at(`#${c1} unloaded`) < at(`#${r} undo spawn`));
  assert.ok(at(`#${r} undo read`) < at(`#${r} done`));
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.ok(!m.fibers.has(c1));
  const kids = [...m.fibers.values()].filter((f) => f.parent === r);
  assert.strictEqual(kids.length, 1); assert.strictEqual(kids[0].phase, "active");
  assert.ok(m.bindings.get("b").C.some((c) => c.token === tb1));               // 读 a 之前的 put 没动
  assert.deepStrictEqual(m.bindings.get("b").C.map((c) => c.value).sort(), [1, 2, 5]);
});
check("spawn 在读 a 之前: spawn 项也撤, 于是撤到它之下; 之前的 put 留着", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const r = m.install(rew(() => [I.put("b", 1), I.spawn(kid(5)), I.read("a"), I.put("b", 2)]));
  m.settle();
  const tb1 = m.bindings.get("b").C.find((c) => c.value === 1).token;
  m.restart(pa); m.settle();
  const log = m.log.filter((l) => l.startsWith(`#${r} `));
  assert.ok(log.includes(`#${r} rewind a leave`) && log.includes(`#${r} undo spawn`) && log.includes(`#${r} done`));
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.ok(m.bindings.get("b").C.some((c) => c.token === tb1));
  assert.deepStrictEqual(m.bindings.get("b").C.map((c) => c.value).sort(), [1, 2, 5]);
});
check("资源在读 a 之后: 随读 a 撤掉, 重新获取", () => {
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const st = counter();
  m.install(rew(() => [I.put("b", 1), I.read("a"), I.resource(st.mod, [1, false])]));
  m.settle();
  m.restart(pa); m.settle();
  assert.deepStrictEqual([st.acquired, st.released], [2, 1]);
  assert.strictEqual(m.bindings.get("b").C.length, 1);
});

// 前端生成的 freer 插件 (racket/rewind.rkt、ocaml/rewind_plugins.ml), 在默认的键卫生模式下: node test/rewind.js out/racket/rewind.js
if (process.argv[2]) {
  const P = require(require("path").resolve(process.argv[2]));
  const contribs = (m) => {
    const out = [];
    for (const [k, b] of m.bindings) if (k.endsWith("::tools")) for (const c of b.C) out.push({ token: c.token, v: c.value });
    return out;
  };
  const named = (m, n) => contribs(m).filter((c) => c.v.name === n);
  check("生成的插件: config 换了提供者, tag 留着, 读 config 之后的重做, 反应照常", () => {
    const m = new Manager();
    m.install(P.tools_host); const cfg = m.install(P.config); const t = m.install(P.tagger);
    m.settle();
    assert.strictEqual(m.fibers.get(t).phase, "active");
    const tag = named(m, "tag")[0].token, pet = named(m, "pet")[0].token, tagged = named(m, "tagged")[0].token;
    const from = m.log.length;
    m.restart(cfg); m.settle();
    const log = m.log.slice(from).filter((l) => l.startsWith(`#${t} `)).map((l) => l.slice(String(t).length + 2));
    assert.strictEqual(log[0], "rewind config leave");
    assert.ok(log.includes("undo read") && log.includes("done") && log.includes("resume"));
    assert.ok(!log.includes("unloaded"));
    assert.strictEqual(m.fibers.get(t).phase, "active");
    assert.strictEqual(named(m, "tag")[0].token, tag);            // 读 config 之前的 put 留着
    assert.notStrictEqual(named(m, "pet")[0].token, pet);         // 按读到的值做的 put 重做了
    assert.notStrictEqual(named(m, "tagged")[0].token, tagged);
    m.emit("agent/created", { agent: "a1" }); m.settle();         // 反应的登记是续上之后重做的
    assert.ok(contribs(m).some((c) => c.v.restrict === "a1"));
  });
  check("生成的 x-maker: 提供 x 也回卷, 依赖者 x-user 先卸载才撤 x, 读 config 之前的 xm 留着 (Rewind.v 2026-12-27 起)", () => {
    const m = new Manager();
    m.install(P.tools_host); const cfg = m.install(P.config); const xm = m.install(P.x_maker); const xu = m.install(P.x_user);
    m.settle();
    assert.strictEqual(m.fibers.get(xm).phase, "active");
    assert.strictEqual(m.fibers.get(xu).phase, "active");
    const kept = named(m, "xm")[0].token, done = named(m, "xm-done")[0].token, used = named(m, "xu")[0].token;
    const from = m.log.length;
    m.restart(cfg); m.settle();
    const log = m.log.slice(from);
    const at = (l) => { const i = log.indexOf(l); assert.ok(i >= 0, `${l} 不在 ${JSON.stringify(log)}`); return i; };
    assert.strictEqual(log.filter((l) => l.startsWith(`#${xm} `))[0], `#${xm} rewind config leave`);
    assert.ok(at(`#${xu} unloaded`) < at(`#${xm} undo provide`));      // 守卫 held: 依赖者卸载完才撤提供
    assert.ok(at(`#${xu} unloaded`) < at(`#${xm} undo put`));          // 提供之上的 xm-done 也等着
    assert.ok(at(`#${xm} resume`) > at(`#${xm} done`));
    assert.ok(!log.includes(`#${xm} unloaded`));
    assert.strictEqual(m.fibers.get(xm).phase, "active");
    assert.strictEqual(m.fibers.get(xu).phase, "active");
    assert.strictEqual(named(m, "xm")[0].token, kept);
    assert.notStrictEqual(named(m, "xm-done")[0].token, done);
    assert.notStrictEqual(named(m, "xu")[0].token, used);
  });
  check("生成的 s-maker: spawn 过也回卷, 先处置 s-kid、等它移除才撤 spawn 项, 读 config 之前的 sm 留着 (Rewind.v 2026-12-27 的 es_retire)", () => {
    const m = new Manager();
    m.install(P.tools_host); const cfg = m.install(P.config); const sm = m.install(P.s_maker);
    m.settle();
    assert.strictEqual(m.fibers.get(sm).phase, "active");
    const kid = [...m.fibers.values()].find((f) => f.parent === sm).id;
    const kept = named(m, "sm")[0].token, done = named(m, "sm-done")[0].token, child = named(m, "sk")[0].token;
    const from = m.log.length;
    m.restart(cfg); m.settle();
    const log = m.log.slice(from);
    const at = (l) => { const i = log.indexOf(l); assert.ok(i >= 0, `${l} 不在 ${JSON.stringify(log)}`); return i; };
    assert.strictEqual(log.filter((l) => l.startsWith(`#${sm} `))[0], `#${sm} rewind config leave`);
    assert.ok(at(`#${sm} retire #${kid}`) < at(`#${kid} unloaded`) && at(`#${kid} unloaded`) < at(`#${sm} undo spawn`));
    assert.ok(at(`#${sm} resume`) > at(`#${sm} done`));
    assert.ok(!log.includes(`#${sm} unloaded`));
    assert.strictEqual(m.fibers.get(sm).phase, "active");
    assert.ok(!m.fibers.has(kid));
    assert.strictEqual(named(m, "sm")[0].token, kept);
    assert.notStrictEqual(named(m, "sm-done")[0].token, done);
    assert.notStrictEqual(named(m, "sk")[0].token, child);
  });
  check("生成的 freer 程序逐条交出指令 (rt.js 的 freerGen)", () => {
    const { freerGen } = require("../runtime/rt.js");
    const g = freerGen(P.tagger.body());
    const ops = [g.next().value.op, g.next().value.op, g.next({ enabled: false, prefix: "p" }).value.op, g.next().value.op];
    assert.deepStrictEqual(ops, ["put", "read", "on", "put"]);
    assert.strictEqual(g.next().done, true);
  });
}

(async () => {
  // 异步获取在提交时才进撤销栈 (rt.js 的 _mark): 留下它时从它的续点继续
  const m = new Manager({ keys: "core" });
  const pa = m.install(prov("a")); m.install(prov("b"));
  const st = counter();
  const r = m.install(rew(() => [I.resource(st.mod, [1, true]), I.read("a"), I.put("b", 2)]));
  await m.idle();
  m.restart(pa); await m.idle();
  assert.deepStrictEqual([st.acquired, st.released], [1, 0]);
  assert.strictEqual(m.fibers.get(r).phase, "active");
  assert.deepStrictEqual(m.bindings.get("b").C.map((c) => c.value), [2]);
  checks++; console.log("ok - 异步获取的资源: 回卷留下它, 从它之后继续");
  console.log(`${checks} checks passed`);
})().catch((e) => { console.error(e); process.exit(1); });
