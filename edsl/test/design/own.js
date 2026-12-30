"use strict";
// 用法: node test/design/own.js [例数] [种子]
// 设计实验 (edsl/PARTS.md 第 5 节), 不在 check.sh 里. 规则 "父插件声明了的导出名就继承, 没声明的自己选", 在 rt.js 的键卫生模式上
// 用子类试, rt.js 不改. 随机的组件树、输入与调度, 几种方式:
//   cons        父插件都声明了 (kSub) 时, 与现在的 Manager 日志逐条相同
//   own         合流 (同一串输入, 四种调度, 停下来相同) 与重装 (与只装末尾还在的根、从头加载相同)
//   rewind      同 own, 另让被 spawn 的插件也回卷
//   bad-own     对照: 选过以后不看是否过时; bad-rewind 对照: 子 fiber 续上时从头跑, 留下的项重复. 两个都应当查出不同
// 秩: 名字 x0 < x1 < x2 < x3, 导出 xi 的组件只依赖更低的. 同一棵树里的兄弟可以导出给兄弟用.
// 比较时连作用域一起比: 回卷以后重新 spawn 的子 fiber 作用域应与从头加载时相同 (PARTS.md 5.4).
const { I, Manager: M0 } = require("../../runtime/rt.js");
const N = +(process.argv[2] ?? 1000), SEED = +(process.argv[3] ?? 1);
let MODE = "own", childRewinds = 0;
class Own extends M0 {
  _declares(f, name) { const p = this.fibers.get(f.parent); return p && [...p.plugin.inject, ...p.plugin.optional].includes(name); }
  resolveGlobal(f, name) {
    if (!this.scoped || f.parent === null || this._declares(f, name)) return super.resolveGlobal(f, name);
    const old = f.view?.[name], sel = this.select(name);
    if (MODE === "bad-own" && old != null && sel.cands.some((c) => c.pid === old)) return old;
    return sel.pid;
  }
  staleInherited(f, name) { return f.parent !== null && !this._declares(f, name) ? false : super.staleInherited(f, name); }
  _rewindKeys(f) {
    if (!MODE.endsWith("rewind") || f.parent === null) return super._rewindKeys(f);
    if (!(f.plugin.rewind || f.awaiting) || !f.plugin.freer || f.disposed) return null;
    const ks = this._changedKeys(f);
    if (ks.length) childRewinds++;
    return ks.length ? ks : null;
  }
  _resumeFrom(f, ks, drop, msg) {
    const r = super._resumeFrom(f, ks, drop, msg);
    if (MODE === "bad-rewind" && f.parent !== null) { f.gen = this._startBody(f); f.last = undefined; }
    return r;
  }
}
let seed = SEED;
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const int = (n) => Math.floor(rnd() * n), pick = (xs) => xs[int(xs.length)];
const X = ["x0", "x1", "x2", "x3"];
let cid = 0;
const freer = (ops, env = {}, j = 0) => j === ops.length ? { done: true } : { op: ops[j].f ? ops[j].f(env) : ops[j], next: (o) => freer(ops, ops[j].x ? { ...env, [ops[j].x]: o?.v ?? null } : env, j + 1) };
// comp(lo, depth, declared): 秩至少 lo 的组件. exports 至多一个名字; sub 为真时子的依赖父都声明
function comp(lo, depth, sub, allowed) {
  const name = `c${cid++}`;
  const exp = rnd() < 0.5 && lo < 4 ? lo + int(4 - lo) : null;          // 导出 x_exp
  const top = exp ?? 4;
  let deps = X.slice(0, top).filter((x) => rnd() < 0.4 && (!sub || allowed.includes(x)));
  const opt = deps.filter(() => rnd() < 0.3); deps = deps.filter((d) => !opt.includes(d));
  const kids = [], nk = depth > 0 ? int(3) : 0;
  // 子高于父: 父依赖的名字的导出者不能是子 (子的导出名高于父的依赖)
  const mine = [...deps, ...opt], hi = mine.length ? Math.max(...mine.map((d) => X.indexOf(d))) + 1 : 0;
  for (let i = 0; i < nk; i++) kids.push(comp(Math.max(lo, hi), depth - 1, sub, mine));
  const ops = [];
  for (const d of mine) { ops.push({ x: d, f: () => (opt.includes(d) ? I.readOpt(d) : I.read(d)) }); ops.push(...(opt.includes(d) ? [] : [{ f: (e) => I.put(d, `${name}:${JSON.stringify(e)}`) }])); }
  for (let i = ops.length - 1; i > 0; i--) if (rnd() < 0.3 && !ops[i].x && ops[i - 1] && !ops[i - 1].x) [ops[i], ops[i - 1]] = [ops[i - 1], ops[i]];
  kids.forEach((k) => ops.splice(int(ops.length + 1), 0, I.spawn(k)));
  if (exp !== null) ops.push({ f: (e) => I.provide(X[exp], { v: `${name}` , e: JSON.stringify(e) }) });
  const rew = MODE.endsWith("rewind") && rnd() < 0.7;
  return { name, inject: deps, optional: opt, local: [], provide: exp !== null ? [X[exp]] : [], exports: exp !== null ? { [X[exp]]: int(4) } : {},
    ...(rew || MODE.endsWith("rewind") ? { freer: true, rewind: rew, body: () => freer(ops) } : { body: function* () { let e = {}; for (const o of ops) { const r = yield o.f ? o.f(e) : o; if (o.x) e = { ...e, [o.x]: r?.v ?? null }; } } }) };
}
const snap = (m) => { // 只比 Active 的 fiber 与它们的贡献, 再加失败与并列: 停着等的读作没加载
  const act = [...m.fibers.values()].filter((f) => f.phase === "active").map((f) => f.scope).sort();
  const C = [...m.bindings].filter(([k]) => m.fibers.get(m.bindings.get(k).owner)?.phase === "active").map(([k, b]) => [k, JSON.stringify(b.F), m.published(b).map((c) => c.value).sort()]).sort((a, b) => (a[0] < b[0] ? -1 : 1));
  return JSON.stringify({ act, C, tie: m.conflicts(), fail: [...m.fibers.values()].filter((f) => f.error).map((f) => f.scope + f.error).sort() });
};
function one(i, inc) {
  cid = 0;
  const comps = Array.from({ length: 2 + int(4) }, () => comp(0, 2, MODE === "cons", X));
  const evs = Array.from({ length: 2 + int(8) }, () => ({ e: pick(["toggle", "toggle", "restart"]), c: int(comps.length), settle: rnd() < 0.5 }));
  const go = (Mk, schedule, sd) => {
    const m = new Mk({ schedule }), id = {}, S = () => m.settle({ seed: sd, limit: 60000 });
    comps.forEach((c, j) => { id[j] = m.install(c); });
    for (const { e, c, settle } of evs) {
      if (e === "restart") { if (id[c] !== undefined) m.restart(id[c]); }
      else if (id[c] !== undefined) { m.dispose(id[c]); delete id[c]; }
      else { S(); id[c] = m.install(comps[c]); }
      if (settle) S();
    }
    S();
    return { m, alive: Object.keys(id).map(Number) };
  };
  if (MODE === "cons") {
    const a = go(M0, "patient", i), b = go(Own, "patient", i);
    return inc(JSON.stringify(a.m.log) === JSON.stringify(b.m.log) ? "日志逐条相同" : "日志不同");
  }
  const r0 = go(Own, "patient", null), s0 = snap(r0.m);
  for (const f of r0.m.fibers.values()) if (f.parent !== null && f.phase === "active") inc(f.plugin.inject.some((n) => !r0.m._declares(f, n)) ? "自己选了的子 fiber" : "别的子 fiber");
  const same = [["patient", i + 1], ["eager", i + 1], ["eager", 7 * i + 3]].every(([sch, sd]) => snap(go(Own, sch, sd).m) === s0);
  inc(same ? "合流 同" : "合流 不同");
  const f = new Own({});
  for (const j of r0.alive) f.install(comps[j]);
  f.settle({ limit: 60000 });
  inc(snap(f) === s0 ? "重装 同" : "重装 不同");
}
for (MODE of ["cons", "own", "rewind", "bad-own", "bad-rewind"]) {
  const cnt = {}; seed = SEED; childRewinds = 0;
  for (let i = 0; i < N; i++) one(i, (k) => { cnt[k] = (cnt[k] ?? 0) + 1; });
  console.log(JSON.stringify({ MODE, N, childRewinds, ...cnt }));
}

// keys/DESIGN.md 2.5 末的循环 (现在的规则): p 依赖 y, 又 spawn 一个导出 y 且优先级更高的 e. 选择过时, p 重载时撤掉 e, 选择又回去
{
  const base = { local: [], optional: [] };
  const E = (name, prio) => ({ ...base, name, inject: [], provide: ["y"], exports: { y: prio }, body: function* () { yield I.provide("y", { v: name }); } });
  const p = { ...base, name: "p", inject: ["y"], provide: [], exports: {}, body: function* () { yield I.read("y"); yield I.spawn(E("e", 5)); } };
  const m = new M0(); m.install(E("e0", 1)); m.install(p);
  try { m.settle({ limit: 5000 }); console.log("循环: 停下了"); }
  catch (e) { console.log(`循环: ${e.message}, 5000 步里 p 开始了 ${m.log.filter((l) => l.startsWith("#1 begin")).length} 次`); }
}
