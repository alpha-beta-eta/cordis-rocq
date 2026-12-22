"use strict";
// 用法: node test/layers.js out/racket/layers.js
// 分层 (docs/extensions/LAYERS.md, stage L2) 在 runtime/rt.js 上: 目标的实际值由所有者 (runtime/layers.js) 从存活的层推导,
// 与安装次序、调度、谁先卸载无关 (Layer.v 的 eff_perm、layer_confluence、layer_recovery); 对照覆盖式写法 (layer_vs_store).
// 宿主是测试用的 lab (runtime/lab.js): knob 是值层目标, greet 是包装层目标, 都落在 lab.state 上.

const path = require("path");
const assert = require("assert");
const { Manager, I, seal } = require("../runtime/rt.js");
const layers = require("../runtime/layers.js");

const P = require(path.resolve(process.argv[2]));
const { state } = require("../runtime/lab.js");
const original = state.greet;
const originalMix = state.mix;
const mixPayload = require("../payload/mix.js");

let checks = 0;
function check(name, f) {
  f();
  // 每项结束时所有层都已撤掉: 目标回到原样, 所有者已卸下
  assert.strictEqual(state.knob, "base", `${name}: knob left at ${state.knob}`);
  assert.strictEqual(state.dial, "base", `${name}: dial left at ${state.dial}`);
  assert.strictEqual(state.greet, original, `${name}: greet still wrapped`);
  assert.strictEqual(state.mix, originalMix, `${name}: mix still combined`);
  checks++;
  console.log(`ok - ${name}`);
}
const prog = (name, fields, body) =>
  ({ name, host: "lab", inject: [], local: [], optional: [], provide: [], exports: {}, ...fields, body });
const knobState = () => layers.layerState("lab", "knob");
const all = (m) => { for (const id of [...m.fibers.keys()]) m.dispose(id); m.settle(); };

check("值层: 单独一层即其值 (eff_val_single); 卸载后所有者写回 base 并卸下", () => {
  const m = new Manager();
  m.install(P.layer_a);
  m.settle();
  assert.strictEqual(state.knob, "a");
  assert.strictEqual(knobState().installed, true);
  assert.strictEqual(state.greet("x"), "A(hello x)");
  all(m);
  assert.strictEqual(knobState().installed, false);
});

check("两层要同一个值不算冲突 (eff_val_agree); 要不同的值时用 base 并报告各方, 按标记排好 (eff_val_conflict)", () => {
  const m = new Manager();
  m.install(P.layer_a2); m.install(P.layer_a);
  m.settle();
  assert.strictEqual(state.knob, "a");
  assert.strictEqual(knobState().conflict, false);
  const c = m.install(P.layer_c);
  m.settle();
  assert.strictEqual(state.knob, "base");
  const st = knobState();
  assert.strictEqual(st.conflict, true);
  assert.deepStrictEqual(st.parties.map((p) => [p.tag, p.set]), [["layer-a", "a"], ["layer-a2", "a"], ["layer-c", "c"]]);
  for (const id of [...m.fibers.keys()]) assert.strictEqual(m.fibers.get(id).phase, "active"); // 冲突不让 fiber 失败
  m.dispose(c);
  m.settle();
  assert.strictEqual(state.knob, "a");
  all(m);
});

check("优先级高者胜出; 冲突随之消失", () => {
  const m = new Manager();
  for (const p of [P.layer_a, P.layer_b, P.layer_hi]) m.install(p);
  m.settle();
  assert.strictEqual(state.knob, "c");
  assert.strictEqual(knobState().conflict, false);
  all(m);
});

check("layer_vs_store: A 设、B 设、先撤销 A。覆盖式写回 A 之前的值; 层的写法剩下 B 的值, 与没装过 A 相同", () => {
  // 覆盖式: 资源 acquire 记下旧值再写, release 写回旧值 (whale 改写里 dns 的写法)
  const store = { knob: "base" };
  const overwrite = (v) => { const old = store.knob; store.knob = v; return () => { store.knob = old; }; };
  const undoA = overwrite("a"); overwrite("c");
  undoA();
  assert.strictEqual(store.knob, "base"); // 只剩 B 却不是 B 的值

  const m = new Manager();
  const a = m.install(P.layer_a); m.settle();
  m.install(P.layer_hi); m.settle();
  m.dispose(a); m.settle();
  assert.strictEqual(state.knob, "c");
  assert.strictEqual(state.greet("x"), "H(hello x)");
  const shadow = new Manager(); // 影子执行: 没有 A
  all(m);
  shadow.install(P.layer_hi); shadow.settle();
  assert.strictEqual(state.knob, "c");
  assert.strictEqual(state.greet("x"), "H(hello x)");
  all(shadow);
});

check("包装层: 链按 (优先级降序, 标记, seq) 从外到内; 同一插件的两层先写的在外", () => {
  const m = new Manager();
  for (const p of [P.layer_b, P.layer_twice, P.layer_a, P.layer_hi]) m.install(p);
  m.settle();
  assert.strictEqual(state.greet("x"), "H(A(B(T1(T2(hello x)))))");
  all(m);
});

check("合流: 随机安装次序、随机调度、中途随机卸载, 终态的 knob 与 greet 只取决于存活的插件", () => {
  const ps = [P.layer_a, P.layer_b, P.layer_a2, P.layer_hi, P.layer_twice, P.layer_c];
  const seen = new Map(); // 存活集合 -> 终态
  for (let seed = 1; seed <= 300; seed++) {
    let r = seed;
    const rnd = () => { r = (r * 1103515245 + 12345) & 0x7fffffff; return r / 0x80000000; };
    const m = new Manager();
    const ids = new Map();
    const order = [...ps].sort(() => rnd() - 0.5);
    for (const p of order) {
      ids.set(p.name, m.install(p));
      // 安装之间随机走几步 (不一定落定), 让加载与卸载交错
      for (let k = Math.floor(rnd() * 6); k > 0; k--) {
        const fs = [...m.fibers.keys()];
        m.step(fs[Math.floor(rnd() * fs.length)]);
      }
    }
    const gone = order.filter(() => rnd() < 0.4);
    for (const p of gone) {
      m.dispose(ids.get(p.name));
      for (let k = Math.floor(rnd() * 4); k > 0; k--) {
        const fs = [...m.fibers.keys()];
        if (fs.length) m.step(fs[Math.floor(rnd() * fs.length)]);
      }
    }
    m.settle({ seed: seed + 1000 });
    const live = ps.filter((p) => !gone.includes(p)).map((p) => p.name).sort().join(",");
    const out = JSON.stringify([state.knob, state.greet("x"), knobState()?.parties?.map((p) => p.tag) ?? []]);
    if (seen.has(live)) assert.strictEqual(out, seen.get(live), `live ${live}`);
    else seen.set(live, out);
    all(m);
  }
  assert.ok(seen.size > 10, `only ${seen.size} live sets`);
});

check("推导只取决于层的集合 (eff_perm): 随机置换下 effVal 与 effWrap 相同", () => {
  const ls = [
    { tag: "p", prio: 0, seq: 0, set: "a", wrap: (n, x) => `p(${n(x)})` },
    { tag: "q", prio: 0, seq: 0, set: "b", wrap: (n, x) => `q(${n(x)})` },
    { tag: "q", prio: 0, seq: 1, set: "b", wrap: (n, x) => `q1(${n(x)})` },
    { tag: "r", prio: 2, seq: 0, set: "c", wrap: (n, x) => `r(${n(x)})` },
    { tag: "s", prio: 2, seq: 0, set: "c", wrap: (n, x) => `s(${n(x)})` },
  ];
  const ref = JSON.stringify([layers.effVal(ls, "base"), layers.effWrap(ls, (x) => x)("x")]);
  assert.strictEqual(ref, JSON.stringify([{ value: "c", conflict: false, parties: [] }, "r(s(p(q(q1(x)))))"]));
  for (let i = 0; i < 200; i++) {
    const perm = [...ls].sort(() => Math.random() - 0.5);
    const sub = perm.slice(0, 1 + (i % ls.length));
    assert.strictEqual(JSON.stringify([layers.effVal(perm, "base"), layers.effWrap(perm, (x) => x)("x")]), ref);
    const subRef = JSON.stringify(layers.effVal([...sub].reverse(), "base"));
    assert.strictEqual(JSON.stringify(layers.effVal(sub, "base")), subRef);
  }
});

check("蹦床: 真实对象的身份不变, 之前取到的引用照样走链; 最后一层撤掉后它调到 base", () => {
  const m = new Manager();
  const a = m.install(P.layer_a); m.settle();
  const ref = state.greet; // 装上之后取到的引用
  m.install(P.layer_hi); m.settle();
  assert.strictEqual(state.greet, ref);
  assert.strictEqual(ref("x"), "H(A(hello x))");
  m.dispose(a); m.settle();
  assert.strictEqual(ref("x"), "H(hello x)");
  all(m);
  assert.strictEqual(ref("x"), "hello x");
});

check("调用途中撤掉一层: 跳过它, 不抛 revoked, 也不打断这次调用", () => {
  const t = layers.targetOf("lab", "greet");
  const cell = { revoked: false, who: "inner" };
  let undoInner = null;
  const undoOuter = layers.putLayer(t, { tag: "o", seq: 0, value: { prio: 1, wrap: (next, x) => { undoInner(); cell.revoked = true; return `O(${next(x)})`; } } });
  undoInner = layers.putLayer(t, { tag: "i", seq: 0, value: seal({ wrap: (next, x) => `I(${next(x)})` }, cell) });
  assert.strictEqual(state.greet("x"), "O(hello x)");
  assert.strictEqual(state.greet("y"), "O(hello y)");
  undoOuter();
});

check("漂移: 外人写过目标, 所有者记下并且不覆盖外人的值, 卸载时也不写回", () => {
  const m = new Manager();
  m.install(P.layer_a); m.settle();
  state.knob = "outsider";
  const c = m.install(P.layer_hi); m.settle();
  assert.strictEqual(state.knob, "outsider");
  assert.deepStrictEqual(knobState().drift.map((d) => d.saw), ["outsider"]);
  m.dispose(c);
  all(m);
  assert.strictEqual(state.knob, "outsider");
  state.knob = "base"; // 收拾测试现场
});

check("被拒的 put (值域外、形状不对、wrap 不是函数) 是这次加载失败, 已加的层随撤销栈撤掉, 别人的层不受影响", () => {
  const m = new Manager();
  m.install(P.layer_c); m.settle();
  const bad = [
    prog("bad-value", { inject: ["greet", "knob"] }, function* () { yield I.put("greet", { wrap: (n, x) => `Z(${n(x)})` }); yield I.put("knob", { set: "z" }); }),
    prog("bad-shape", { inject: ["knob"] }, function* () { yield I.put("knob", { wrap: () => 1 }); }),
    prog("bad-wrap", { inject: ["greet"] }, function* () { yield I.put("greet", { wrap: "x" }); }),
    prog("bad-prio", { inject: ["knob"] }, function* () { yield I.put("knob", { set: "a", prio: -1 }); }),
    prog("undeclared", { inject: [] }, function* () { yield I.put("knob", { set: "a" }); }),
  ];
  for (const p of bad) {
    const id = m.install(p);
    m.settle();
    assert.ok(m.failure(id), `${p.name} should fail`);
    assert.strictEqual(m.failure(id).kind, "operation");
    assert.strictEqual(state.knob, "c");
    assert.strictEqual(state.greet("x"), "hello x");
  }
  all(m);
});

check("dsh 的层目标 dnsOrder 落在进程的 dns 解析序上: 两层同值不冲突, 卸载后恢复装上时的值", () => {
  require("../runtime/dsh.js");
  const dns = require("dns");
  const before = dns.getDefaultResultOrder();
  const want = before === "ipv4first" ? "verbatim" : "ipv4first";
  const dshProg = (name) => ({ ...prog(name, { inject: ["dnsOrder"] }, function* () { yield I.put("dnsOrder", { set: want }); }), host: "dsh" });
  const m = new Manager();
  const a = m.install(dshProg("dns-a"));
  m.install(dshProg("dns-b"));
  m.settle();
  assert.strictEqual(dns.getDefaultResultOrder(), want);
  m.dispose(a); m.settle();
  assert.strictEqual(dns.getDefaultResultOrder(), want);
  all(m);
  assert.strictEqual(dns.getDefaultResultOrder(), before);
});

// ---------------------------------------------------------------- 组合层 (LAYERS.md 2.3, Layer.v 的 L5)
const mixState = () => layers.layerState("lab", "mix");
const mixT = () => layers.targetOf("lab", "mix");
const L = (tag, seq, value) => layers.putLayer(mixT(), { tag, seq, value });

check("组合层: 改参数从外到内, 改结果从内到外, 都按全序; 基函数照常被调用", () => {
  const undo = [
    L("a", 0, { args: (...a) => [...a, "A"], prio: 1 }),
    L("b", 0, { args: (...a) => [...a, "B"] }),
    L("a", 1, { result: (r) => ["ra", ...r], prio: 1 }),
    L("b", 1, { result: (r) => ["rb", ...r] }),
  ];
  // 参数: A 层在外先改, B 后改; 结果: B 在内先改, A 在外最后改
  assert.deepStrictEqual(state.mix("x"), ["ra", "rb", "base", "x", "A", "B"]);
  for (const u of undo) u();
});

check("EDSL 插件: 认领只截走认领的调用 (comb_claim_unique); 两个同优先级认领者是冲突, 调基函数并记诊断 (comb_claim_conflict)", () => {
  const m = new Manager();
  m.install(P.mix_a);
  const b = m.install(P.mix_b);
  m.settle();
  assert.deepStrictEqual(state.mix("x"), ["A", "base", "x", "A"]);
  assert.deepStrictEqual(state.mix("B"), ["A", "B!", "B", "A"]);
  const b2 = m.install(P.mix_b2);
  m.settle();
  assert.deepStrictEqual(state.mix("B"), ["A", "base", "B", "A"]);
  const d = mixState().diag.filter((x) => x.kind === "claim-conflict");
  assert.deepStrictEqual(d[d.length - 1].parties.map((p) => p.tag), ["mix-b", "mix-b2"]);
  m.dispose(b); m.settle();
  assert.deepStrictEqual(state.mix("B"), ["A", "B2!", "B", "A"]);
  m.dispose(b2);
  all(m);
});

check("认领者中取优先级最高的: 高者截走调用, 不算冲突", () => {
  const undo = [
    L("lo", 0, { claim: (x) => x === "q", run: () => ["lo"] }),
    L("hi", 0, { claim: (x) => x === "q", run: () => ["hi"], prio: 2 }),
  ];
  const before = mixState().diag.length;
  assert.deepStrictEqual(state.mix("q"), ["hi"]);
  assert.deepStrictEqual(state.mix("r"), ["base", "r"]);
  assert.strictEqual(mixState().diag.length, before);
  for (const u of undo) u();
});

check("观察与环绕观察不改变结果 (comb_inert); 它们看到的参数分别是变换后的与原始的", () => {
  const m = new Manager();
  m.install(P.mix_a); m.settle();
  const before = state.mix("x");
  m.install(P.mix_o); m.settle();
  mixPayload.seen.length = 0;
  assert.deepStrictEqual(state.mix("x"), before);
  assert.deepStrictEqual(mixPayload.seen, ["O:x,A", "~O:x"]);
  all(m);
});

check("层截不住调用: 观察者抛错被吞下并记诊断; 环绕观察不调 go 时所有者补调, 它的返回值与异常都不算数", () => {
  const undo = [
    L("o", 0, { observe: () => { throw new Error("boom"); } }),
    L("w", 0, { around: () => "hijacked" }),
    L("v", 0, { around: (go) => { go(); throw new Error("after"); } }),
  ];
  assert.deepStrictEqual(state.mix("x"), ["base", "x"]);
  const kinds = mixState().diag.slice(-3).map((d) => d.kind).sort();
  assert.deepStrictEqual(kinds, ["around-missed-go", "around-threw", "observe-threw"]);
  for (const u of undo) u();
});

check("基函数抛错: 环绕观察吞不掉它, 异常照原样传给调用者", () => {
  const saved = state.mix;
  state.mix = () => { throw new Error("base failed"); }; // 所有者装上时记下的 base 就是它
  const undo = L("w", 0, { around: (go) => { try { return go(); } catch (_) { return "swallowed"; } } });
  assert.throws(() => state.mix("x"), /base failed/);
  undo();
  state.mix = saved;
});

check("基函数返回 thenable 时, 改结果在它完成之后作用", () => {
  const saved = state.mix;
  state.mix = (...a) => ({ then: (k) => k(["base", ...a]) }); // 同步兑现的 thenable, 免得测试要等
  const undo = [L("a", 0, { result: (r) => ["ra", ...r] }), L("b", 0, { result: (r) => ["rb", ...r] })];
  assert.deepStrictEqual(state.mix("x"), ["ra", "rb", "base", "x"]);
  for (const u of undo) u();
  state.mix = saved;
});

check("调用途中撤掉一层: 之后的角色跳过它", () => {
  let undoArgs = null;
  const undo = L("o", 0, { prio: 1, observe: () => { undoArgs(); } });
  undoArgs = L("a", 0, { result: (r) => ["late", ...r] });
  assert.deepStrictEqual(state.mix("x"), ["base", "x"]);
  undo();
});

check("组合层只取决于层的集合 (comb_perm): 随机置换下 effComb 相同", () => {
  const mk = (tag, seq, prio, v) => {
    const roles = [
      { role: "args", args: (...a) => [...a, v] },
      { role: "result", result: (r) => [v, ...r] },
      { role: "claim", claim: (x) => x === v % 3, run: (...a) => [`c${v}`, ...a] },
      { role: "observe", observe: () => {} },
    ];
    return { tag, seq, prio, live: true, ...roles[v % 4] };
  };
  let seed = 7;
  const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
  for (let run = 0; run < 200; run++) {
    const ls = [];
    for (let i = 0, n = 1 + Math.floor(rnd() * 6); i < n; i++) ls.push(mk(`t${Math.floor(rnd() * 3)}`, i, Math.floor(rnd() * 2), Math.floor(rnd() * 12)));
    const base = (...a) => ["base", ...a];
    const want = [0, 1, 2].map((x) => JSON.stringify(layers.effComb(ls, base)(x)));
    for (let k = 0; k < 5; k++) {
      const sh = [...ls].sort(() => rnd() - 0.5);
      assert.deepStrictEqual([0, 1, 2].map((x) => JSON.stringify(layers.effComb(sh, base)(x))), want);
    }
  }
});

check("被拒的组合层 put: 一层取两种角色、认领缺 run、角色不是函数, 都是这次加载失败", () => {
  const m = new Manager();
  const bad = [
    prog("two-roles", { inject: ["mix"] }, function* () { yield I.put("mix", { args: (...a) => a, result: (r) => r }); }),
    prog("claim-no-run", { inject: ["mix"] }, function* () { yield I.put("mix", { claim: () => true }); }),
    prog("not-fn", { inject: ["mix"] }, function* () { yield I.put("mix", { observe: 1 }); }),
  ];
  for (const p of bad) {
    const id = m.install(p);
    m.settle();
    assert.ok(m.failure(id), `${p.name} should fail`);
  }
  all(m);
});

// ---------------------------------------------------------------- 课题 A: 并列报告与接口检查 (docs/research/layers-advice.md)
const greetState = () => layers.layerState("lab", "greet");

check("并列 (wparties): 链上与别的插件同优先级的包装层被报告, 次序由标记决定; 只剩一个插件在该优先级时不报 (ties_nil)", () => {
  const m = new Manager();
  const only = m.install(P.layer_twice);
  m.settle();
  assert.deepStrictEqual(greetState().ties, []); // 同一插件的两层: 次序由 seq 定, 是作者写下的
  m.dispose(only); m.settle();
  m.install(P.layer_a); m.install(P.layer_b); m.install(P.layer_hi);
  const tw = m.install(P.layer_twice);
  m.settle();
  assert.deepStrictEqual(greetState().ties.map((l) => [l.tag, l.seq]),
    [["layer-a", 0], ["layer-b", 0], ["layer-twice", 0], ["layer-twice", 1]]);
  m.dispose(tw); m.settle();
  assert.deepStrictEqual(greetState().ties.map((l) => l.tag), ["layer-a", "layer-b"]);
  for (const id of [...m.fibers.keys()]) if (m.fibers.get(id).plugin.name === "layer-b") m.dispose(id);
  m.settle();
  assert.deepStrictEqual(greetState().ties, []); // layer-a 在 0, layer-hi 在 5: 次序由优先级定
  all(m);
});

check("并列 (cparties): 组合目标只看改参数与改结果两组, 各在组内看; 观察者与认领者不算", () => {
  const undo = [
    L("a", 0, { args: (...a) => a }), L("b", 0, { args: (...a) => a }),
    L("a", 1, { result: (r) => r }), L("b", 1, { result: (r) => r, prio: 1 }),
    L("c", 0, { observe: () => {} }), L("d", 0, { claim: () => false, run: () => [] }),
  ];
  assert.deepStrictEqual(mixState().ties.map((l) => [l.tag, l.seq]), [["a", 0], ["b", 0]]);
  for (const u of undo) u();
});

check("并列只取决于层的集合 (wparties_perm, cparties_perm): 随机置换下 tiesOf 相同", () => {
  let seed = 11;
  const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
  for (let run = 0; run < 200; run++) {
    const ls = [];
    for (let i = 0, n = 1 + Math.floor(rnd() * 7); i < n; i++)
      ls.push({ tag: `t${Math.floor(rnd() * 3)}`, seq: i, prio: Math.floor(rnd() * 2), role: ["args", "result", "observe"][Math.floor(rnd() * 3)] });
    for (const kind of ["wrap", "combine"]) {
      const want = JSON.stringify(layers.tiesOf(kind, ls));
      for (let k = 0; k < 5; k++) assert.strictEqual(JSON.stringify(layers.tiesOf(kind, [...ls].sort(() => rnd() - 0.5))), want);
    }
  }
});

check("目标声明 commute: true 时不报并列", () => {
  const box = { f: (x) => x };
  layers.defineTarget("lab-commute", "f", { kind: "wrap", commute: true, get: () => box.f, set: (g) => { box.f = g; } });
  const t = layers.targetOf("lab-commute", "f");
  const undo = [layers.putLayer(t, { tag: "a", seq: 0, value: { wrap: (n, x) => n(x) } }), layers.putLayer(t, { tag: "b", seq: 0, value: { wrap: (n, x) => n(x) } })];
  assert.deepStrictEqual(layers.layerState("lab-commute", "f").ties, []);
  // 目标没有声明 sig: 带 sig 的层无从核对, 也被拒
  assert.throws(() => layers.putLayer(t, { tag: "c", seq: 0, value: { wrap: (n, x) => n(x), sig: { arity: 1 } } }), /declares no sig/);
  for (const u of undo) u();
});

check("接口检查 (sig): 与端口表里目标的 sig 相同即接受; 不同、目标没有的字段、不是 record, 都是这次加载失败", () => {
  const m = new Manager();
  const ok = m.install(P.layer_sig);
  m.settle();
  assert.ok(!m.failure(ok));
  assert.strictEqual(state.greet("x"), "S(hello x)");
  const bad = [
    prog("sig-arity", { inject: ["greet"] }, function* () { yield I.put("greet", { wrap: (n, x) => n(x), sig: { arity: 2 } }); }),
    prog("sig-extra", { inject: ["greet"] }, function* () { yield I.put("greet", { wrap: (n, x) => n(x), sig: { returns: "string" } }); }),
    prog("sig-shape", { inject: ["greet"] }, function* () { yield I.put("greet", { wrap: (n, x) => n(x), sig: 1 }); }),
    prog("sig-combine", { inject: ["mix"] }, function* () { yield I.put("mix", { observe: () => {}, sig: { arity: 3 } }); }),
    prog("sig-value", { inject: ["knob"] }, function* () { yield I.put("knob", { set: "a", sig: { arity: 1 } }); }),
  ];
  for (const p of bad) {
    const id = m.install(p);
    m.settle();
    assert.ok(m.failure(id), `${p.name} should fail`);
    assert.strictEqual(state.greet("x"), "S(hello x)");
  }
  all(m);
});

// ---------------------------------------------------------------- 课题 F: 对象目标 (LAYERS.md 2.5)
check("对象目标: 一次 put 落到 greet 与 mix 两个成员上, 标记与优先级相同; 卸载时一起撤掉 (eff_other: 别的成员不受影响)", () => {
  const m = new Manager();
  m.install(P.layer_a);
  const o = m.install(P.layer_obj);
  m.settle();
  assert.strictEqual(state.greet("x"), "J(A(hello x))"); // 优先级 2 在最外
  assert.deepStrictEqual(state.mix("x"), ["J", "base", "x"]);
  const st = layers.layerState("lab", "obj");
  assert.strictEqual(st.kind, "object");
  assert.deepStrictEqual(st.methods.greet.layers.find((l) => l.tag === "layer-obj"), { tag: "layer-obj", prio: 2, seq: 0 });
  assert.deepStrictEqual(st.methods.mix.layers, [{ tag: "layer-obj", prio: 2, seq: 0, role: "result" }]);
  m.dispose(o); m.settle();
  assert.strictEqual(state.greet("x"), "A(hello x)");
  assert.deepStrictEqual(state.mix("x"), ["base", "x"]);
  all(m);
});

check("对象目标的 put 是原子的: 一个成员被拒, 哪个成员上都没有这一层, 加载失败", () => {
  const m = new Manager();
  const seen = [];
  const bad = [
    { mix: { args: (...a) => a, result: (r) => r } },            // 一层两种角色
    { mix: { observe: 1 } },                                     // 角色不是函数
    { mix: { observe: () => {}, sig: { arity: 2 } } },           // sig 不符
    { mix: { observe: () => {}, prio: 1 } },                     // 成员带 prio
    { knob: { set: "a" } },                                      // 不是成员
  ];
  for (const [i, methods] of bad.entries()) {
    const p = prog(`obj-bad-${i}`, { inject: ["obj"] }, function* () {
      yield I.put("obj", { methods: { greet: { wrap: (n, x) => { seen.push(i); return n(x); } }, ...methods } });
    });
    const id = m.install(p);
    m.settle();
    assert.ok(m.failure(id), `bad ${i} should fail`);
    assert.strictEqual(state.greet("x"), "hello x");
    const gs = layers.layerState("lab", "greet");
    assert.ok(!gs || gs.layers.length === 0, `bad ${i}: greet still has a layer`);
  }
  assert.deepStrictEqual(seen, []); // 被拒的 greet 成员从来没有进链
  for (const [k, v] of [{ methods: {} }, { methods: { greet: { wrap: (n, x) => n(x) } }, extra: 1 }, { methods: 1 }].entries()) {
    const id = m.install(prog(`obj-shape-${k}`, { inject: ["obj"] }, function* () { yield I.put("obj", v); }));
    m.settle();
    assert.ok(m.failure(id));
  }
  all(m);
});

check("对象目标与直接 put 共用成员的 seq: 同一插件在 greet 上的两层不打平, 也不算并列", () => {
  const m = new Manager();
  m.install(prog("both", { inject: ["greet", "obj"] }, function* () {
    yield I.put("greet", { wrap: (n, x) => `D(${n(x)})` });
    yield I.put("obj", { methods: { greet: { wrap: (n, x) => `O(${n(x)})` } } });
  }));
  m.settle();
  assert.deepStrictEqual(layers.layerState("lab", "greet").layers.map((l) => l.seq), [0, 1]);
  assert.strictEqual(state.greet("x"), "D(O(hello x))");
  assert.deepStrictEqual(layers.layerState("lab", "greet").ties, []);
  all(m);
});

// ---------------------------------------------------------------- 课题 C: 外部写入成为 base (LAYERS.md 3.1)
const dialState = () => layers.layerState("lab", "dial");
const dialProg = (name, set, prio = 0) => prog(name, { inject: ["dial"] }, function* () { yield I.put("dial", { set, prio }); });

check("外部写入成为 base: 层装着时外人的赋值只换 base 并记下, 层照旧胜出 (eff_val_base); 最后一层撤掉后留下最新的 base", () => {
  const m = new Manager();
  const a = m.install(dialProg("dial-a", "a"));
  m.settle();
  assert.strictEqual(state.dial, "a");
  state.dial = "c"; // 外人写
  assert.strictEqual(state.dial, "a");
  assert.deepStrictEqual(dialState().external.map((e) => e.saw), ["c"]);
  assert.deepStrictEqual(dialState().drift, []);
  assert.strictEqual(dialState().base, "c");
  m.dispose(a); m.settle();
  assert.strictEqual(state.dial, "c");
  state.dial = "b"; // 所有者已卸下: 普通赋值
  assert.strictEqual(state.dial, "b");
  assert.strictEqual(Object.getOwnPropertyDescriptor(state, "dial").writable, true);
  state.dial = "base";
  all(m);
});

check("冲突时实际值就是 base (eff_val_base_shows): 外人的写入立刻生效; 冲突消失后层再胜出", () => {
  const m = new Manager();
  m.install(dialProg("dial-a", "a"));
  const b = m.install(dialProg("dial-b", "b"));
  m.settle();
  assert.strictEqual(state.dial, "base");
  state.dial = "c";
  assert.strictEqual(state.dial, "c");
  m.dispose(b); m.settle();
  assert.strictEqual(state.dial, "a");
  all(m);
  assert.strictEqual(state.dial, "c");
  state.dial = "base";
});

check("绕过写入口的外部写入仍是漂移: 所有者记下并停手", () => {
  const m = new Manager();
  m.install(dialProg("dial-a", "a"));
  m.settle();
  Object.defineProperty(state, "dial", { configurable: true, enumerable: true, writable: true, value: "b" }); // 拆掉了访问器
  m.install(dialProg("dial-hi", "c", 3));
  m.settle();
  assert.strictEqual(state.dial, "b");
  assert.deepStrictEqual(dialState().drift.map((d) => d.saw), ["b"]);
  all(m);
  assert.strictEqual(state.dial, "b"); // 卸下时既不写回, 也不把访问器装回去盖掉外人的值
  state.dial = "base";
});

check("包装目标也可以: 外人重新定义函数, 换的是 base, 层照旧包在外面 (Emacs 重新定义函数时保留 advice)", () => {
  const box = { f: (x) => `f ${x}` };
  let raw, on = false;
  layers.defineTarget("lab-ext", "f", {
    kind: "wrap", external: "base",
    get: () => box.f, set: (g) => { if (on) raw = g; else box.f = g; },
    intercept(onWrite) {
      raw = box.f; on = true;
      Object.defineProperty(box, "f", { configurable: true, get: () => raw, set: onWrite });
      return () => { on = false; Object.defineProperty(box, "f", { configurable: true, writable: true, value: raw }); };
    },
  });
  const t = layers.targetOf("lab-ext", "f");
  const undo = layers.putLayer(t, { tag: "w", seq: 0, value: { wrap: (n, x) => `W(${n(x)})` } });
  assert.strictEqual(box.f("x"), "W(f x)");
  box.f = (x) => `g ${x}`;
  assert.strictEqual(box.f("x"), "W(g x)");
  assert.throws(() => { box.f = 1; }, /must be a function/);
  undo();
  assert.strictEqual(box.f("x"), "g x");
});

check("外部写入的策略要宿主给出 intercept; 只接受 \"base\"", () => {
  const impl = { get: () => 1, set: () => {} };
  assert.throws(() => layers.defineTarget("lab-bad", "x", { kind: "value", external: "base", ...impl }), /needs an intercept/);
  assert.throws(() => layers.defineTarget("lab-bad", "y", { kind: "value", external: "drift", ...impl }), /must be "base"/);
});

// ---------------------------------------------------------------- 课题 B: 相对声明 (LAYERS.md 2.6)
check("相对声明: layer-out (优先级 0) 声明在 layer-hi 之外, 就排在优先级 5 的 layer-hi 外面; 只有它往外挪, layer-a 仍在 layer-hi 之内", () => {
  const m = new Manager();
  m.install(P.layer_a);
  const out = m.install(P.layer_out);
  m.settle();
  assert.strictEqual(state.greet("x"), "A(K(hello x))"); // layer-hi 不在场: 声明不起作用, 按全序
  const hi = m.install(P.layer_hi);
  m.settle();
  assert.strictEqual(state.greet("x"), "K(H(A(hello x)))");
  assert.deepStrictEqual(greetState().cycle, []);
  m.dispose(hi); m.settle();
  assert.strictEqual(state.greet("x"), "A(K(hello x))");
  m.dispose(out);
  all(m);
});

check("成环: 两层互相声明在对方之外, 环在全序最大的那一层处打破并报告; 次序只取决于集合", () => {
  const t = layers.targetOf("lab", "greet");
  const w = (l) => (n, x) => `${l}(${n(x)})`;
  const u1 = layers.putLayer(t, { tag: "p", seq: 0, value: { wrap: w("P"), outside: ["q"] } });
  const u2 = layers.putLayer(t, { tag: "q", seq: 0, value: { wrap: w("Q"), outside: ["p"] } });
  const got = state.greet("x");
  assert.deepStrictEqual(greetState().cycle.map((l) => l.tag), ["q"]);
  u1(); u2();
  const v2 = layers.putLayer(t, { tag: "q", seq: 0, value: { wrap: w("Q"), outside: ["p"] } });
  const v1 = layers.putLayer(t, { tag: "p", seq: 0, value: { wrap: w("P"), outside: ["q"] } });
  assert.strictEqual(state.greet("x"), got);
  v1(); v2();
});

check("相对声明的排序 (cchain_perm, cchain_plain, cchain_respects): 随机置换不变; 没有声明的层保持全序; 没打破环时声明都满足", () => {
  let seed = 23;
  const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
  for (let run = 0; run < 300; run++) {
    const ls = [];
    for (let i = 0, n = 1 + Math.floor(rnd() * 7); i < n; i++) {
      const l = { tag: `t${Math.floor(rnd() * 4)}`, seq: i, prio: Math.floor(rnd() * 3) };
      if (rnd() < 0.4) l.outside = [`t${Math.floor(rnd() * 4)}`];
      ls.push(l);
    }
    const { order, broken } = layers.orderOf(ls);
    for (let k = 0; k < 5; k++) {
      const o = layers.orderOf([...ls].sort(() => rnd() - 0.5));
      assert.deepStrictEqual(o.order, order);
      assert.deepStrictEqual(o.broken, broken);
    }
    const plain = (xs) => xs.filter((l) => !l.outside);
    assert.deepStrictEqual(plain(order), plain(layers.chainOf(ls)));
    if (broken.length === 0)
      for (const a of ls) for (const b of ls)
        if (a.tag !== b.tag && (a.outside ?? []).includes(b.tag)) assert.ok(order.indexOf(a) < order.indexOf(b));
    if (ls.every((l) => !l.outside)) assert.deepStrictEqual(order, layers.chainOf(ls));
  }
});

check("同一插件的层之间不看相对声明: 照旧按 seq, 先写的在外", () => {
  const t = layers.targetOf("lab", "greet");
  const w = (l) => (n, x) => `${l}(${n(x)})`;
  const u = [
    layers.putLayer(t, { tag: "p", seq: 0, value: { wrap: w("P0") } }),
    layers.putLayer(t, { tag: "p", seq: 1, value: { wrap: w("P1"), outside: ["p"] } }),
  ];
  assert.strictEqual(state.greet("x"), "P0(P1(hello x))");
  for (const f of u) f();
});

check("组合目标也按相对声明排: 声明在外的改参数层先改", () => {
  const undo = [
    L("a", 0, { args: (...a) => [...a, "A"], prio: 2 }),
    L("b", 0, { args: (...a) => [...a, "B"], outside: ["a"] }),
  ];
  assert.deepStrictEqual(state.mix("x"), ["base", "x", "B", "A"]);
  for (const u of undo) u();
});

check("被拒的相对声明: outside 不是标记的列表; 值层没有 outside; inside 不提供", () => {
  const m = new Manager();
  const bad = [
    prog("out-str", { inject: ["greet"] }, function* () { yield I.put("greet", { wrap: (n, x) => n(x), outside: "layer-a" }); }),
    prog("out-num", { inject: ["greet"] }, function* () { yield I.put("greet", { wrap: (n, x) => n(x), outside: [1] }); }),
    prog("out-value", { inject: ["knob"] }, function* () { yield I.put("knob", { set: "a", outside: ["x"] }); }),
    prog("inside", { inject: ["greet"] }, function* () { yield I.put("greet", { wrap: (n, x) => n(x), inside: ["x"] }); }),
  ];
  for (const p of bad) {
    const id = m.install(p);
    m.settle();
    assert.ok(m.failure(id), `${p.name} should fail`);
  }
  all(m);
});

// ---------------------------------------------------------------- 所有者的增量推导 (docs/research/retractable-folds.md 课题 1)
// 所有者不再每次从全部层重算: 值层维护按优先级分格、按值计重数的索引, 包装层与组合层缓存排好的链.
// 这里逐步核对它与纯的参照 (effVal、orderOf、effWrap、effComb) 在存活层上相同, 包括实际值的身份与冲突各方的次序.
check("增量推导: 随机增删层, 每步所有者的实际值、冲突、各方等于 effVal; 缓存的链等于 orderOf; 调用等于 effWrap、effComb", () => {
  const box = { v: "base", w: (x) => `w ${x}`, c: (...a) => ["base", ...a] };
  const base = { v: box.v, w: box.w, c: box.c };
  for (const k of ["v", "w", "c"])
    layers.defineTarget("lab-inc", k, { kind: { v: "value", w: "wrap", c: "combine" }[k], get: () => box[k], set: (x) => { box[k] = x; } });
  let seed = 7;
  const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
  const pick = (n) => Math.floor(rnd() * n);
  const who = (l) => [l.tag, l.prio, l.seq];
  let conflicts = 0, agree = 0, topEmptied = 0, steps = 0;
  for (let run = 0; run < 60; run++) {
    const live = { v: [], w: [], c: [] }; // 按加入的次序, 与所有者的 Set 相同
    const undo = new Map();
    const seq = new Map();
    for (let op = 0; op < 120; op++) {
      const k = "vwc"[pick(3)];
      const t = layers.targetOf("lab-inc", k);
      if (live[k].length && pick(5) < 2) {
        const i = pick(live[k].length);
        const l = live[k][i];
        const before = k === "v" ? Math.max(...live.v.map((m) => m.prio)) : 0;
        undo.get(l)();
        live[k].splice(i, 1);
        if (k === "v" && live.v.length && Math.max(...live.v.map((m) => m.prio)) < before) topEmptied++;
      } else {
        const tag = `t${pick(4)}`, prio = pick(3);
        const s = seq.get(`${k}${tag}`) ?? 0;
        seq.set(`${k}${tag}`, s + 1);
        const n = pick(3);
        // 同一个规范序列化可以是不同的对象: 所有者写出的必须是 effVal 取的那一个 (最早加入的)
        const value = k === "v" ? { set: [n, `s${n}`, { n }][pick(3)], prio }
          : k === "w" ? { wrap: (next, x) => `${tag}.${s}(${next(x)})`, prio, ...(pick(3) === 0 ? { outside: [`t${pick(4)}`] } : {}) }
          : [{ args: (...a) => [...a, `${tag}.${s}`] }, { result: (r) => [`${tag}.${s}`, ...r] }, { claim: (a) => a === n, run: () => [`${tag}.${s}`] }][pick(3)];
        if (k === "c") Object.assign(value, { prio, ...(pick(3) === 0 ? { outside: [`t${pick(4)}`] } : {}) });
        const u = layers.putLayer(t, { tag, seq: s, value });
        undo.set(u.layers[0].layer, u);
        live[k].push(u.layers[0].layer);
      }
      steps++;
      // 值层
      const sv = layers.layerState("lab-inc", "v");
      const ev = layers.effVal(live.v, base.v);
      if (live.v.length === 0) assert.strictEqual(box.v, base.v);
      else {
        assert.strictEqual(sv.value, ev.value);
        assert.strictEqual(box.v, ev.value);
        assert.strictEqual(sv.conflict, ev.conflict);
        assert.deepStrictEqual(sv.parties, ev.parties);
        assert.deepStrictEqual(sv.layers.map(who), layers.chainOf(live.v).map(who));
        if (ev.conflict) conflicts++;
        const top = live.v.filter((l) => l.prio === Math.max(...live.v.map((m) => m.prio)));
        if (!ev.conflict && top.length > 1) agree++;
      }
      // 包装层与组合层: 缓存的链与 orderOf 相同, 调用与参照相同
      for (const kk of ["w", "c"]) {
        const st = layers.layerState("lab-inc", kk);
        if (live[kk].length === 0) { assert.strictEqual(box[kk], base[kk]); continue; }
        const o = layers.orderOf(live[kk]);
        assert.deepStrictEqual(st.layers.map(who), o.order.map(who));
        assert.deepStrictEqual(st.cycle.map(who), o.broken.map(who));
      }
      if (live.w.length) assert.strictEqual(box.w("x"), layers.effWrap(live.w, base.w)("x"));
      if (live.c.length) for (const a of [0, 1, 2]) assert.deepStrictEqual(box.c(a), layers.effComb(live.c, base.c)(a));
    }
    for (const k of ["v", "w", "c"]) for (const l of [...live[k]]) undo.get(l)();
    for (const k of ["v", "w", "c"]) assert.strictEqual(box[k], base[k]);
  }
  assert.ok(conflicts > 100 && agree > 100 && topEmptied > 50, `coverage: conflicts ${conflicts}, agree ${agree}, top emptied ${topEmptied}`);
});

check("缓存的链与进行中的调用: 调用途中加的层这次看不到, 下次调用才看到; 途中撤掉的层跳过, 别的层次序照旧", () => {
  const t = layers.targetOf("lab", "greet");
  const w = (l) => (n, x) => `${l}(${n(x)})`;
  let added = null;
  const uB = layers.putLayer(t, { tag: "b", seq: 0, value: { wrap: w("B") } });
  const uC = layers.putLayer(t, { tag: "c", seq: 0, value: { wrap: w("C") } });
  const uA = layers.putLayer(t, { tag: "a", seq: 0, value: { wrap: (n, x) => {
    if (!added) { added = layers.putLayer(t, { tag: "d", seq: 0, value: { wrap: w("D"), outside: ["a"] } }); uB(); }
    return `A(${n(x)})`;
  } } });
  assert.strictEqual(state.greet("x"), "A(C(hello x))");
  assert.strictEqual(state.greet("x"), "D(A(C(hello x)))");
  uA(); uC(); added();
});

console.log(`${checks} checks passed`);
