"use strict";
// 用法: node test/patient.js
// 耐心调度 (edsl/EDSL.md 16, theories/ReachPatient.v): 只在没有别的生命周期步可走、也没有 fiber 在加载或卸载时才开始加载。
// - theories/Counterexamples/ReachSpawn.v 的两个反例 twice (一个输入, 加载失败时持有子 fiber) 与 twice_rank (两个输入, 没有失败) 照原样写成
//   手写插件 (核心键, 同演算): 原来的调度 (eager) 在某些随机次序下让 D 开始两次, 与真实 Cordis 一样 (checker/reach/);
//   耐心调度在每个次序下 D 至多开始一次 (twice 里一次也不开始: A 加载时它 spawn 的 G、P 只能等着, A 失败就把它们撤走).
// - 随机组件表 (有秩, 带 spawn 与失败): 落定之后施加一批输入 (插入、处置、重启), 再耐心地落定, 每个 fiber 至多开始一次
//   (reach_L4_patient), 每次开始与转为 Active 时整个上游都是当前的 (fresh_begin_patient、fresh_done_patient).

const assert = require("assert");
const { I, Manager } = require("../runtime/rt.js");

const plug = (name, { inject = [], provide = [], body } = {}) => ({
  name, inject, local: [], optional: [], provide,
  body: body ?? function* () { for (const k of provide) yield I.provide(k, { kind: name }); },
});

let checks = 0;
function check(name, f) { f(); checks++; console.log(`ok - ${name}`); }

// 每个 fiber 开始加载的次数 (log 里从 from 起的 "#id begin")
function begins(m, from = 0) {
  const n = new Map();
  for (const l of m.log.slice(from)) { const x = /^#(\d+) begin$/.exec(l); if (x) n.set(+x[1], (n.get(+x[1]) ?? 0) + 1); }
  return n;
}
const maxBegins = (m, from) => Math.max(0, ...begins(m, from).values());

// ReachSpawn.twice: A spawn G、P 后失败; G 提供 j; Y 依赖 j 并 spawn P; P 提供 k; D 依赖 k. 落定后插入 A.
function twice(schedule, seed) {
  const G = plug("G", { provide: ["j"] });
  const P = plug("P", { provide: ["k"] });
  const A = plug("A", { body: function* () { yield I.spawn(G); yield I.spawn(P); yield I.fail("A fails"); } });
  const Y = plug("Y", { inject: ["j"], body: function* () { yield I.spawn(P); } });
  const D = plug("D", { inject: ["k"] });
  const m = new Manager({ keys: "core", schedule });
  m.install(Y); const d = m.install(D);
  m.settle({ seed });
  const from = m.log.length;
  m.install(A);
  m.settle({ seed });
  return begins(m, from).get(d) ?? 0;
}

// ReachSpawn.twice_rank: X 提供 x 并 spawn P; P 提供 k; D 依赖 k; R 依赖 x. 落定后重启 X、插入 D.
function twiceRank(schedule, seed) {
  const P = plug("P", { provide: ["k"] });
  const X = plug("X", { provide: ["x"], body: function* () { yield I.provide("x", {}); yield I.spawn(P); } });
  const R = plug("R", { inject: ["x"] });
  const D = plug("D", { inject: ["k"] });
  const m = new Manager({ keys: "core", schedule });
  const x = m.install(X); m.install(R);
  m.settle({ seed });
  const from = m.log.length;
  m.restart(x); const d = m.install(D);
  m.settle({ seed });
  return begins(m, from).get(d) ?? 0;
}

const SEEDS = 500;
for (const [name, scen] of [["twice", twice], ["twice_rank", twiceRank]]) {
  check(`${name}: 原来的调度在某些次序下让 D 开始两次 (同真实 Cordis)`, () => {
    let bad = 0;
    for (let s = 0; s < SEEDS; s++) if (scen("eager", s) >= 2) bad++;
    assert.ok(bad > 0, "没有找到让 D 开始两次的次序");
    console.log(`  eager: ${bad}/${SEEDS} 个次序里 D 开始两次`);
  });
  check(`${name}: 耐心调度在每个次序下 D 至多开始一次`, () => {
    const seen = new Set();
    for (let s = 0; s < SEEDS; s++) { const n = scen("patient", s); assert.ok(n <= 1, `seed ${s}: ${n}`); seen.add(n); }
    console.log(`  patient: D 开始的次数 ${[...seen].sort().join("、")}`);
  });
}

// ---------------------------------------------------------------- 随机组件表
function rng(seed) {
  return () => { seed |= 0; seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}

// 组件 c_i 只依赖、只 spawn 编号更大的组件提供的键与组件 (秩是编号的倒序), 偶尔加载失败
function table(r) {
  const n = 4 + Math.floor(r() * 8);
  const ps = [];
  for (let i = n - 1; i >= 0; i--) {
    const later = ps.slice();
    const provide = r() < 0.6 ? [`k${i}`] : [];
    const inject = [...new Set(later.filter(() => r() < 0.3).flatMap((p) => p.provide))];
    const kids = later.filter((p) => r() < 0.2 && p.provide.length === 0 || r() < 0.1);
    const fails = r() < 0.1;
    const name = `c${i}`;
    ps.unshift(plug(name, { inject, provide, body: function* () {
      for (const k of inject) yield I.read(k);
      for (const kid of kids) yield I.spawn(kid);
      for (const k of provide) yield I.provide(k, { kind: name });
      if (fails) yield I.fail(`${name} fails`);
    } }));
  }
  return ps;
}

// Fresh: f 的视图里每个依赖仍在记下的 pid 下绑着, 提供者 Active, 提供者的视图等于它的目标, 沿上游递归
function fresh(m, f, seen = new Set()) {
  if (seen.has(f.id)) return true;
  seen.add(f.id);
  for (const pid of Object.values(f.view ?? {})) {
    if (pid === null) continue;
    const k = m.byPid.get(pid);
    const b = k === undefined ? undefined : m.bindings.get(k);
    if (!b || b.pid !== pid) return false;
    const o = m.fibers.get(b.owner);
    if (!o || o.phase !== "active") return false;
    if (JSON.stringify(m.target(o)) !== JSON.stringify(o.view)) return false;
    if (!fresh(m, o, seen)) return false;
  }
  return true;
}

check("随机组件表: 一批输入之后耐心地落定, 每个 fiber 至多开始一次, 开始与转为 Active 时上游都是当前的", () => {
  let runs = 0, inputs = 0, beganOnce = 0, freshChecks = 0, eagerTwice = 0, eagerStale = 0;
  for (let t = 0; t < 400; t++) {
    const r = rng(t);
    const ps = table(r);
    for (const schedule of ["patient", "eager"]) {
      const r2 = rng(t * 7919 + 1);
      const m = new Manager({ keys: "core", schedule });
      const ids = [];
      for (const p of ps) if (r2() < 0.7) { try { ids.push(m.install(p)); } catch (_) {} }
      m.settle({ seed: t });
      for (let round = 0; round < 3; round++) {
        const from = m.log.length;
        // 一批输入: 插入、处置、重启
        const k = 1 + Math.floor(r2() * 3);
        for (let i = 0; i < k; i++) {
          const x = r2();
          const live = [...m.fibers.values()].filter((f) => f.parent === null && !f.disposed);
          if (x < 0.4) { const p = ps[Math.floor(r2() * ps.length)]; try { ids.push(m.install(p)); } catch (_) {} }
          else if (x < 0.7 && live.length) { m.dispose(live[Math.floor(r2() * live.length)].id); }
          else if (live.length) m.restart(live[Math.floor(r2() * live.length)].id);
          inputs++;
        }
        // 耐心地落定, 每一步之后在开始与转为 Active 处查 Fresh
        if (schedule === "patient") {
          m.settle({ seed: t + round, onStep: (id, msg) => {
            if (msg !== "begin" && msg !== "active") return;
            assert.ok(fresh(m, m.fibers.get(id)), `table ${t} round ${round}: fiber ${id} ${msg} with a stale upstream`);
            freshChecks++;
          } });
          const mb = maxBegins(m, from);
          assert.ok(mb <= 1, `table ${t} round ${round}: a fiber began ${mb} times`);
          beganOnce++;
        } else {
          // 对照: 同一个 Fresh 检查在原来的调度下报出过时的上游, 说明检查不是空的
          m.settle({ seed: t + round, onStep: (id, msg) => {
            if ((msg === "begin" || msg === "active") && !fresh(m, m.fibers.get(id))) eagerStale++;
          } });
          if (maxBegins(m, from) >= 2) eagerTwice++;
        }
        runs++;
      }
    }
  }
  console.log(`  ${runs} 批输入 (${inputs} 个输入), 耐心调度 ${beganOnce} 批都至多开始一次, ${freshChecks} 次 Fresh 检查; 对照: 原来的调度 ${eagerTwice} 批里有 fiber 开始两次, ${eagerStale} 次开始或转为 Active 时上游过时`);
});

// KeysPatient.Counter (keys/theories/KeysPatient.v, edsl/EDSL.md 19.2): P 导出 z; H 依赖 z, 以优先级 1 导出 svc; L 以优先级 0 导出 svc;
// D 依赖 svc. 落定后重启 P: H 跟着下去, 等 P 时没有 target. 只靠耐心 (以及原来只等"有 target 的更高导出者"的规则) D 先按 L 开始,
// P、H 上来以后再开始一次; 等导出者 (KPatient) 时 D 等到 H 上来才开始, 只一次, 也不走退路.
function counter(opts, seed) {
  const xp = (name, { inject = [], exports = {} } = {}) => ({
    name, inject, local: [], optional: [], provide: Object.keys(exports), exports,
    body: function* () { for (const k of Object.keys(exports)) yield I.provide(k, { kind: name }); },
  });
  const D = xp("D", { inject: ["svc"] }), L = xp("L", { exports: { svc: 0 } });
  const H = xp("H", { inject: ["z"], exports: { svc: 1 } }), P = xp("P", { exports: { z: 0 } });
  const m = new Manager(opts);
  const d = m.install(D); m.install(L); m.install(H); const p = m.install(P);
  m.settle();
  assert.equal(m.fibers.get(d).phase, "active");
  const from = m.log.length;
  assert.ok(m.restart(p));
  m.settle({ seed });
  return { m, d: begins(m, from).get(d) ?? 0, max: maxBegins(m, from) };
}
check("KeysPatient.Counter: 只靠耐心 D 开始两次, 等导出者时一次", () => {
  const off = counter({ providersFirst: false }, null);
  assert.equal(off.d, 2, "对照: 不等导出者, 按编号次序 D 先开始");
  for (let seed = 0; seed < 50; seed++) {
    const on = counter({}, seed);
    assert.equal(on.max, 1, `seed ${seed}: 有 fiber 开始了 ${on.max} 次`);
    assert.equal(on.m.fallbacks, 0, `seed ${seed}: 走了退路`);
    assert.equal(on.m.fibers.get(0).phase, "active");
  }
});

console.log(`${checks} checks passed`);
