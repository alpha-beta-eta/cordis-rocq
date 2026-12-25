"use strict";
// 用法: node test/par.js [次数] [生成的模块]
// fiber 内的并发 (edsl/FREER.md 25, theories/Ext/Par.v): freer 程序的 I.par([分支...]). 每个 fiber 上分支都交错着走 (根、子 fiber、提供者; 只有分支里嵌套的 par 依次走),
// 一个分支等外部回答时别的分支照走, 撤销栈共用. 演算里一次加载走出的交错是一个顺序程序 (Par.v 的 ps_pick 在 Inactive
// 时换成它). 这里的对拍: 随机程序在随机的分支挑法、随机的异步回答下跑, 从日志取出走出的交错, 把程序里的 par 换成这个
// 顺序交错, 在不交错的运行时下再跑一遍 (rt.js 的顺序部分由 difftest/rt 对拍演算), 比较这个 fiber 的每一步、结局与绑定.

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

let checks = 0;
function check(name, f) { return Promise.resolve(f()).then(() => { checks++; console.log(`ok - ${name}`); }); }

// 程序: 指令, { par: [分支...] }, { try: [主体, handler] }
const freer = (ops, k = () => ({ done: true })) => {
  const node = (j) => {
    if (j === ops.length) return k();
    const rest = () => node(j + 1);
    const o = ops[j];
    if (o.par) return { op: I.par(o.par.map((b) => freer(b))), next: rest };
    if (o.try) return { op: I.try(freer(o.try[1], rest)), next: () => freer(o.try[0], () => ({ op: I.endTry(), next: rest })) };
    return { op: o, next: rest };
  };
  return node(0);
};
const prov = (k) => ({ name: `P${k}`, inject: [], local: [], optional: [], provide: [k], body: function* () { yield I.provide(k, {}); } });
const plug = (ops, extra = {}) => ({ name: "R", inject: ["a"], local: [], optional: [], provide: [], freer: true, body: () => freer(ops()), ...extra });
const vals = (m, k) => m.bindings.get(k).C.map((c) => c.value);
const mine = (m, r) => m.log.filter((l) => l.startsWith(`#${r} `)).map((l) => l.slice(String(r).length + 2));
// 世界: 请求 { n } 回答 n * 10, n = 7 拒绝; slow 里的请求要等 release()
// delay 给出时慢的回答按定时器到来 (随机对拍用), 否则等 release()
function world(slow = new Set(), delay = null) {
  const gates = [];
  const w = (name, req) => {
    if (req.n === 7) return undefined;
    if (!slow.has(req.n)) return req.n * 10;
    if (delay) return new Promise((res) => setTimeout(() => res(req.n * 10), delay()));
    return new Promise((res) => gates.push(() => res(req.n * 10)));
  };
  w.release = () => { while (gates.length) gates.shift()(); };
  return w;
}

async function main() {
  const N = Number(process.argv[2] ?? 2000);

  await check("轮流交错, 全走完再接着往下", () => {
    const m = new Manager({ keys: "core" });
    m.install(prov("a"));
    const r = m.install(plug(() => [I.put("a", 0), { par: [[I.put("a", 1), I.put("a", 2)], [I.put("a", 10), I.put("a", 20), I.put("a", 30)]] }, I.put("a", 99)]));
    m.settle();
    assert.strictEqual(m.fibers.get(r).phase, "active");
    assert.deepStrictEqual(vals(m, "a"), [0, 1, 10, 2, 20, 30, 99]);
    assert.ok(mine(m, r).includes("join"));
  });

  await check("一个分支等外部回答时别的分支照走", async () => {
    const w = world(new Set([1]));
    const m = new Manager({ keys: "core", world: w });
    m.install(prov("a"));
    const r = m.install(plug(() => [{ par: [[I.ext({ n: 1 }), I.put("a", "A")], [I.put("a", 1), I.put("a", 2), I.put("a", 3)]] }]));
    m.settle();
    assert.deepStrictEqual(vals(m, "a"), [1, 2, 3]);
    assert.strictEqual(m.fibers.get(r).phase, "loading");
    w.release(); await m.idle();
    assert.deepStrictEqual(vals(m, "a"), [1, 2, 3, "A"]);
    assert.strictEqual(m.fibers.get(r).phase, "active");
  });

  await check("分支失败: 在途的回答先落地, 再整个失败, 撤光", async () => {
    const w = world(new Set([1]));
    const m = new Manager({ keys: "core", world: w });
    m.install(prov("a"));
    const r = m.install(plug(() => [I.put("a", 0), { par: [[I.ext({ n: 1 }), I.put("a", "A")], [I.put("a", 1), I.fail("b")]] }]));
    m.settle();
    const f = m.fibers.get(r);
    assert.strictEqual(f.phase, "loading");
    assert.deepStrictEqual(vals(m, "a"), [0, 1]);
    w.release(); await m.idle();
    assert.strictEqual(f.phase, "inactive");
    assert.strictEqual(f.error, "b");
    assert.deepStrictEqual(vals(m, "a"), []);
    const log = mine(m, r);
    assert.ok(log.indexOf("[t0] ext answered") > log.indexOf("[t1] fail: b (after in-flight)"));
    assert.ok(!log.some((l) => l.includes('"A"') || l === "[t0] put a"));
  });

  await check("par 外的 try 接住分支的失败: 各分支的项都撤掉, 走 handler", () => {
    const m = new Manager({ keys: "core" });
    m.install(prov("a"));
    const r = m.install(plug(() => [I.put("a", 0), { try: [[{ par: [[I.put("a", 1), I.put("a", 2)], [I.put("a", 10), I.fail("x")]] }], [I.put("a", "h")]] }, I.put("a", 9)]));
    m.settle();
    assert.strictEqual(m.fibers.get(r).phase, "active");
    assert.deepStrictEqual(vals(m, "a"), [0, "h", 9]);
    assert.ok(mine(m, r).includes("catch"));
  });

  await check("分支里的 try: 程序失败", () => {
    const m = new Manager({ keys: "core" });
    m.install(prov("a"));
    const r = m.install(plug(() => [{ par: [[{ try: [[I.put("a", 1)], []] }], [I.put("a", 2)]] }]));
    m.settle();
    const f = m.fibers.get(r);
    assert.strictEqual(f.phase, "inactive");
    assert.match(f.error, /try inside a par branch/);
    assert.strictEqual(m.failure(r).kind, "program");
  });

  await check("提供者与子 fiber 上也交错 (Par.v 的 ps_pick 对任何 Inactive fiber 成立)", () => {
    const m = new Manager({ keys: "core" });
    m.install(prov("a"));
    const body = () => [{ par: [[I.put("a", 1), I.put("a", 2)], [I.put("a", 10), I.put("a", 20)]] }];
    const p = m.install(plug(body, { name: "Q", provide: ["q"], body: () => freer([...body(), I.provide("q", {})]) }));
    m.settle();
    assert.strictEqual(m.fibers.get(p).phase, "active");
    assert.deepStrictEqual(vals(m, "a"), [1, 10, 2, 20]);
    assert.ok(mine(m, p).includes("par 2"));
    assert.ok(mine(m, p).includes("join"));
    const child = plug(body, { name: "C" });
    const m2 = new Manager({ keys: "core" });
    m2.install(prov("a"));
    m2.install({ name: "S", inject: [], local: [], optional: [], provide: [], body: function* () { yield I.spawn(child); } });
    m2.settle();
    assert.deepStrictEqual(vals(m2, "a"), [1, 10, 2, 20]);
  });

  await check("依赖变了: 等在途的回答落地再转去卸载; 之后重新加载", async () => {
    const w = world(new Set([1]));
    const m = new Manager({ keys: "core", world: w });
    const pa = m.install(prov("a"));
    const r = m.install(plug(() => [{ par: [[I.ext({ n: 1 }), I.put("a", "A")], [I.put("a", 1)]] }]));
    m.settle();
    m.restart(pa); m.settle();
    const f = m.fibers.get(r);
    assert.strictEqual(f.phase, "loading");
    w.release(); await m.idle();
    const log = mine(m, r);
    assert.ok(log.indexOf("divert") > log.indexOf("[t0] ext answered"));
    assert.strictEqual(f.phase, "active");
    assert.deepStrictEqual(vals(m, "a"), [1, "A"]);
  });

  await check("restart 在途: 落地之后才放弃", async () => {
    const w = world(new Set([1]));
    const m = new Manager({ keys: "core", world: w });
    m.install(prov("a"));
    const r = m.install(plug(() => [{ par: [[I.ext({ n: 1 })], [I.put("a", 1)]] }]));
    m.settle();
    assert.ok(m.restart(r));
    m.settle();
    assert.strictEqual(m.fibers.get(r).phase, "loading");
    w.release(); await m.idle();
    const log = mine(m, r);
    assert.ok(log.indexOf("restart") > log.indexOf("[t0] ext answered"));
    assert.strictEqual(m.fibers.get(r).phase, "active");
  });

  // ---- 随机对拍
  const rnd = (seed) => { let a = seed >>> 0; return () => { a = (a + 0x6d2b79f5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; };
  const gen = (R, depth, inBranch) => {
    const n = Math.floor(R() * 4);
    const ops = [];
    for (let i = 0; i < n; i++) {
      const x = R();
      if (x < 0.3) ops.push(I.put("a", Math.floor(R() * 100)));
      else if (x < 0.4) ops.push(I.read("a"));
      else if (x < 0.6) ops.push(I.ext({ n: Math.floor(R() * 9) }));
      else if (x < 0.67) ops.push(I.fail(`f${Math.floor(R() * 9)}`));
      else if (x < 0.85 && depth > 0) ops.push({ par: Array.from({ length: 2 + Math.floor(R() * 2) }, () => gen(R, depth - 1, true)) });
      else if (depth > 0 && !(inBranch && R() < 0.8)) ops.push({ try: [gen(R, depth - 1, inBranch), gen(R, depth - 1, inBranch)] });
    }
    return ops;
  };
  // 交错 choices (分支下标的队列) 换掉程序里的 par: 一个按队列逐条交出各分支指令的顺序程序
  // 分支里: 嵌套的 par 依次走 (rt.js 的 chainFreer), try 是程序失败 (noTryInPar)
  const chain = (bs, k) => {
    const go = (i, nd) => nd === undefined ? (i < bs.length ? go(i + 1, bs[i]) : k(undefined)) : nd.done ? go(i, undefined)
      : { op: nd.op, next: (v) => go(i, nd.next(v)) };
    return go(0, undefined);
  };
  const lazy = (th) => { let n; const g = () => (n ??= th()); return { get done() { return g().done; }, get op() { return g().op; }, get next() { return g().next; } }; };
  const sequential = (node, q) => {
    if (node.done) return node;
    const { op } = node;
    if (op.op === "par") {
      const cur = op.branches.slice();
      const go = () => {
        // 先把各分支走到下一条指令 (嵌套的 par 依次展开): 没有指令了的分支不占选择
        for (let j = 0; j < cur.length; j++) while (!cur[j].done && cur[j].op.op === "par") cur[j] = chain(cur[j].op.branches, cur[j].next);
        if (cur.every((b) => b.done)) return sequential(node.next(undefined), q);
        const i = q.length > 0 ? q[0] : cur.findIndex((b) => !b.done);
        if (q.length > 0) q.shift();
        const b = cur[i];
        if (b.op.op === "try" || b.op.op === "endTry") return { op: I.fail("exception: try inside a par branch"), next: null };
        return { op: b.op, next: (v) => { cur[i] = b.next(v); return go(); } };
      };
      return go();
    }
    // handler 要等到真的转去时才取交错 (它里面的 par 用的是之后的选择)
    if (op.op === "try") return { op: I.try(lazy(() => sequential(op.handler, q))), next: (v) => sequential(node.next(v), q) };
    return { op, next: (v) => sequential(node.next(v), q) };
  };
  // 分支里走出的指令: 立即走完的那一步, 在途的落地的那一步; 推迟的失败排在之后落地的回答后面
  const choicesOf = (log) => {
    const q = [], held = [];
    for (const l of log) {
      const mm = /^\[t(\d+)\] (.*)$/.exec(l);
      if (mm) {
        const [, i, msg] = mm;
        if (msg === "branch done" || / \(pending\)$/.test(msg) || /^par \d+ \(in order\)$/.test(msg)) continue;
        if (/\(after in-flight\)$/.test(msg)) held.push(+i); else q.push(+i);
      } else if (/^fail: /.test(l) && held.length > 0) { q.push(held[0]); held.length = 0; } // 先失败的那个算数, 之后落地失败的丢掉
    }
    return q;
  };
  const norm = (log) => log.filter((l) => !/\(after in-flight\)$/.test(l)).map((l) => l.replace(/^\[t\d+\] /, "").replace(/[#@]\d+/g, ""))
    .filter((l) => !/^(par \d+( \(in order\))?|join|branch done|ext \(pending\))$/.test(l));
  const state = (m, r) => {
    const f = m.fibers.get(r);
    return { phase: f.phase, error: f.error, kind: f.failKind, a: vals(m, "a"), acc: f.acc.map((u) => `${u.kind} ${u.name ?? ""}`) };
  };
  // 程序跑在哪种 fiber 上: 根、提供者 (程序走完再 provide q; 不接住失败)、spawn 出来的子 fiber (不接住失败)。
  // 两边装法相同, 只换程序体; 子 fiber 按名字找
  const ROLES = ["root", "provider", "child"];
  const install = (m, role, body) => {
    if (role === "root") return m.install(plug(null, { body }));
    if (role === "provider") return m.install(plug(null, { name: "Q", provide: ["q"], body: () => { const n = body(); const k = (nd) => nd.done ? { op: I.provide("q", {}), next: () => ({ done: true }) } : { op: nd.op, next: (v) => k(nd.next(v)) }; return k(n); } }));
    const child = plug(null, { name: "C", body });
    m.install({ name: "S", inject: [], local: [], optional: [], provide: [], body: function* () { yield I.spawn(child); } });
    return null;
  };
  const fiberOf = (m, role, r) => (role === "child" ? [...m.fibers].find(([, f]) => f.plugin.name === "C")?.[0] : r);
  let agree = 0, inter = 0, failed = 0, caught = 0, waited = 0;
  const byRole = { root: 0, provider: 0, child: 0 }, interBy = { root: 0, provider: 0, child: 0 };
  for (let s = 1; s <= N; s++) {
    const R = rnd(s);
    const ops = gen(R, 3, false);
    const slow = new Set([...Array(9).keys()].filter(() => R() < 0.4));
    const w = world(slow, () => Math.floor(R() * 3));
    const role = ROLES[s % 3];
    byRole[role]++;
    const m = new Manager({ keys: "core", world: w, threads: s });
    m.install(prov("a"));
    await m.idle(); // 子 fiber 要等 S 加载完才 spawn
    const i1 = install(m, role, () => freer(ops));
    await m.idle();
    const rr = fiberOf(m, role, i1);
    const log = mine(m, rr);
    const q = choicesOf(log);
    const m2 = new Manager({ keys: "core", world: world() });
    m2.install(prov("a"));
    m2.settle();
    const i2 = install(m2, role, () => sequential(freer(ops), q.slice()));
    m2.settle();
    const r2 = fiberOf(m2, role, i2);
    const a = { log: norm(log), ...state(m, rr) }, b = { log: norm(mine(m2, r2)), ...state(m2, r2) };
    try { assert.deepStrictEqual(a, b); }
    catch (e) { console.error(`seed ${s} (${role})`, JSON.stringify(ops), JSON.stringify(q), JSON.stringify(log)); throw e; }
    agree++;
    if (log.some((l) => /^\[t1\]/.test(l))) { inter++; interBy[role]++; }
    if (log.some((l) => /^\[t\d+\] ext \(pending\)$/.test(l))) waited++;
    if (a.phase === "inactive") failed++;
    if (log.includes("catch")) caught++;
  }
  await check(`随机对拍: ${agree}/${N} 与走出的交错的顺序程序一致 (根 ${byRole.root}、提供者 ${byRole.provider}、子 fiber ${byRole.child}; 交错了 ${inter}, 其中根 ${interBy.root}、提供者 ${interBy.provider}、子 fiber ${interBy.child}, 分支等过回答 ${waited}, 失败 ${failed}, 接住 ${caught})`, () => {});

  await check("试运行与独自加载一致 (轮流挑法, 同步世界)", () => {
    let n = 0;
    for (let s = 1; s <= Math.min(N, 1000); s++) {
      const R = rnd(s + 100000);
      const ops = gen(R, 3, false);
      const m = new Manager({ keys: "core", world: world() });
      m.install(prov("a"));
      m.settle();
      for (let i = 0; i < 9; i++) m.ask("R", { n: i });
      const pred = m.dryRun(plug(() => ops));
      const r = m.install(plug(() => ops));
      m.settle();
      const f = m.fibers.get(r);
      const got = f.phase === "active" ? "active" : "failed";
      assert.strictEqual(pred.outcome, got, `seed ${s}`);
      if (got === "active") assert.deepStrictEqual(pred.effects.map((e) => `${e.kind} ${e.name ?? ""}`), f.acc.map((u) => `${u.kind} ${u.name ?? ""}`).reverse(), `seed ${s}`);
      n++;
    }
    assert.ok(n > 0);
  });
  if (process.argv[3]) {
    const P = require(require("path").resolve(process.argv[3]));
    await check("生成的 gatherer: freer 形式; left 在等回答时 right 先登记, 两个都到了再登记 gathered", async () => {
      assert.strictEqual(P.gatherer.freer, true);
      let open;
      const gate = new Promise((res) => { open = res; });
      const w = (name, req) => req.ask === "left" ? gate.then(() => "L") : "R";
      const m = new Manager({ world: w });
      m.install(P.tools_host);
      const g = m.install(P.gatherer);
      m.settle();
      const names = () => [...m.bindings.values()].flatMap((b) => b.C.map((c) => c.value.name));
      assert.deepStrictEqual(names(), ["right"]);
      assert.strictEqual(m.fibers.get(g).phase, "loading");
      open(); await m.idle();
      assert.deepStrictEqual(names(), ["right", "left", "gathered"]);
      assert.strictEqual(m.fibers.get(g).phase, "active");
    });
    await check("生成的 par-provider: 提供者里也交错; 两个分支走完才提供 api", async () => {
      assert.strictEqual(P.par_provider.freer, true);
      let open;
      const gate = new Promise((res) => { open = res; });
      const w = (name, req) => req.ask === "p-left" ? gate.then(() => "L") : "R";
      const m = new Manager({ world: w });
      m.install(P.tools_host);
      const g = m.install(P.par_provider);
      m.settle();
      const names = () => [...m.bindings.values()].flatMap((b) => b.C.map((c) => c.value.name));
      const api = () => m.bindings.has("par-provider::api") ? 1 : 0; // 提供的键在提供时才有绑定
      assert.deepStrictEqual(names(), ["p-right"]);
      assert.strictEqual(api(), 0);
      open(); await m.idle();
      assert.deepStrictEqual(names(), ["p-right", "p-left"]);
      assert.strictEqual(api(), 1);
      assert.strictEqual(m.fibers.get(g).phase, "active");
    });
    await check("生成的 par-reactor: 反应里的 par, 两个分支各登记一条限制", async () => {
      assert.strictEqual(P.par_reactor.freer, true);
      const m = new Manager();
      m.install(P.tools_host);
      m.install(P.par_reactor);
      m.settle();
      m.emit("agent/created", { agent: "a1" }); m.settle();
      const deny = [...m.bindings.values()].flatMap((b) => b.C.map((c) => c.value)).filter((v) => v.restrict === "a1").map((v) => v.deny);
      assert.deepStrictEqual(deny.sort(), ["ls", "rm"]);
    });
  }
  console.log(`${checks} checks passed`);
}
main().catch((e) => { console.error(e); process.exit(1); });
