"use strict";
// 用法: node test/design/p7.js [例数]
// 设计实验 (edsl/PARTS.md 第 8 节 P-7), 不在 check.sh 里. 等待与依赖块的对应, 在 rt.js 上随机检验 (keys: core).
// 同一串步骤写成两种程序:
//   wait  (x <- read k #:wait) 就地等; 可选再声明 #:rewind
//   block 每个 wait 处开一个依赖块: 外层 provide 环境 + spawn, 块 inject k 与余下用到的键
// 同一串输入 (提供者装上、离开、重启, 每步之间停或不停), 停下来以后比: held (还占着的贡献与资源, 多重集) 与
// published (贡献者是 Active 的那些). 输出每行一个 JSON.
const N = +(process.argv[2] ?? 3000);
const { I, Manager } = require("../../runtime/rt.js");
let REW = false, FAIL = false;
let seed = 1;
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const pick = (xs) => xs[Math.floor(rnd() * xs.length)];
const REQ = ["a", "b"], OPT = ["k", "j"];
const live = new Set(); let tok = 0;
const mod = { acquire: (n, v) => { const h = { n, v, t: ++tok }; live.add(h); return h; }, release: (h) => { live.delete(h); } };
// <step> ::= {t:put,k,from} | {t:read,k,x} | {t:res,n,from} | {t:wait,k,x} | {t:fail,x}
function gen() {
  const steps = [], vars = []; let n = 0; const waited = [];
  const len = 2 + Math.floor(rnd() * 5);
  for (let i = 0; i < len; i++) {
    const c = rnd();
    if (c < 0.3) { const k = pick(OPT); steps.push({ t: "wait", k, x: ++n }); vars.push(n); waited.push(k); }
    else if (c < 0.45) { const k = pick([...REQ, ...waited]); steps.push({ t: "read", k, x: ++n }); vars.push(n); }
    else if (c < 0.6) steps.push({ t: "res", n: ++n, from: vars.length ? pick(vars) : 0 });
    else if (FAIL && c < 0.68 && vars.length) steps.push({ t: "fail", x: pick(vars) });
    else steps.push({ t: "put", k: pick([...REQ, ...waited]), n: ++n, from: vars.length ? pick(vars) : 0 });
  }
  return steps;
}
const val = (env, x) => (x ? env[x] : 0);
const ins = (s, env) => s.t === "put" ? I.put(s.k, `${s.n}:${val(env, s.from)}`) : s.t === "res" ? I.resource(mod, [s.n, val(env, s.from)]) : I.read(s.k);
const freer = (steps, env, i = 0) => {
  if (i === steps.length) return { done: true };
  const s = steps[i];
  if (s.t === "fail") return env[s.x] % 3 === 0 ? { op: I.fail("x"), next: null } : freer(steps, env, i + 1);
  return { op: s.t === "wait" ? I.await(s.k) : ins(s, env), next: (o) => freer(steps, s.x ? { ...env, [s.x]: o.v } : env, i + 1) };
};
const waitP = (steps) => ({ name: "W", inject: REQ, local: [], optional: OPT, provide: [], freer: true, rewind: REW, body: () => freer(steps, {}) });
function blockP(steps, have = new Set(), name = "B", envKey = null) {
  const cut = steps.findIndex((s) => s.t === "wait" && !have.has(s.k));
  const head = cut < 0 ? steps : steps.slice(0, cut);
  const used = new Set(name === "B" ? REQ : []);
  for (const s of steps) if (s.k && (s.k === "a" || s.k === "b" || have.has(s.k))) used.add(s.k);
  const child = cut < 0 ? null : blockP(steps.slice(cut).map((s, i) => (i === 0 ? { ...s, t: "read" } : s)), new Set([...have, steps[cut].k]), name + "/w", `env:${name}`);
  if (name !== "B") used.add([...have].at(-1));
  return { name, inject: [...used], local: envKey ? [envKey] : [], optional: [], provide: child ? [`env:${name}`] : [],
    body: function* () {
      let env = envKey ? { ...(yield I.read(envKey)).env } : {};
      for (const s of head) {
        if (s.t === "fail") { if (env[s.x] % 3 === 0) yield I.fail("x"); continue; }
        const o = yield s.t === "wait" ? I.read(s.k) : ins(s, env); if (s.x) env = { ...env, [s.x]: o.v };
      }
      if (child) { yield I.provide(`env:${name}`, { env }); yield I.spawn(child); }
    } };
}
const events = () => Array.from({ length: 3 + Math.floor(rnd() * 8) }, () => ({ e: pick(["up", "up", "down", "restart", "change"]), k: pick([...REQ, ...OPT]), settle: rnd() < 0.6 }));
function run(plugin, evs, schedSeed) {
  const m = new Manager({ keys: "core" }); live.clear(); let ver = 0; const id = {};
  const prov = (k) => { const v = ++ver; return { name: `P${k}`, inject: [], local: [], optional: [], provide: [k], body: function* () { yield I.provide(k, { v }); } }; };
  for (const k of REQ) id[k] = m.install(prov(k));
  const r = m.install(plugin); m.settle({ seed: schedSeed });
  const up = [];
  for (const { e, k, settle } of evs) {
    if (e === "up") { if (id[k] === undefined) id[k] = m.install(prov(k)); }
    else if (id[k] !== undefined && e === "down") { m.dispose(id[k]); id[k] = undefined; m.settle({ seed: schedSeed }); }
    else if (id[k] !== undefined && e === "restart") m.restart(id[k]);
    else if (id[k] !== undefined) { m.dispose(id[k]); m.settle({ seed: schedSeed }); id[k] = m.install(prov(k)); }
    if (settle) m.settle({ seed: schedSeed });
  }
  m.settle({ seed: schedSeed });
  const see = (pub) => [...m.bindings].filter(([k]) => !k.startsWith("env")).flatMap(([k, b]) => (pub ? m.published(b) : b.C).map((c) => `${k}=${c.value}`)).sort();
  const failed = [...m.fibers.values()].some((f) => f.error);
  return { held: JSON.stringify([see(false), [...live].map((h) => `${h.n}:${h.v}`).sort()]), pub: JSON.stringify(see(true)), reqUp: REQ.every((k) => id[k] !== undefined), phase: m.fibers.get(r).phase, failed,
    fibers: [...m.fibers.values()].map((f) => `${f.plugin.name} ${f.phase}`) };
}
for (const [rew, fail] of [[false, false], [true, false], [false, true]]) {
  REW = rew; FAIL = fail; seed = 1;
  const cnt = {};
  const inc = (k) => { cnt[k] = (cnt[k] ?? 0) + 1; };
  for (let i = 0; i < N; i++) {
    const steps = gen(), evs = events(), sd = i % 3 ? i : null;
    const w = run(waitP(steps), evs, sd), b = run(blockP(steps), evs, sd);
    const tag = `${w.reqUp ? "必需键齐" : "缺必需键"}, ${w.failed || b.failed ? "有失败" : "无失败"}`;
    inc(`${tag}: held ${w.held === b.held ? "同" : "不同"}`);
    inc(`${tag}: published ${w.pub === b.pub ? "同" : `不同 (wait 停在 ${w.phase})`}`);
  }
  console.log(JSON.stringify({ N, rewind: rew, fail, cnt }, null, 1));
}

// 必需键 b 不在时留下什么取决于历史: 从未有过 b, 与有过又走了
for (const had of [false, true]) {
  const P = (k) => ({ name: "P" + k, inject: [], local: [], optional: [], provide: [k], body: function* () { yield I.provide(k, { v: 0 }); } });
  REW = true;
  const m = new Manager({ keys: "core" }); m.install(P("a"));
  const w = m.install(waitP([{ t: "put", k: "a", n: 1, from: 0 }, { t: "read", k: "b", x: 2 }]));
  if (had) { const b = m.install(P("b")); m.settle(); m.dispose(b); }
  m.settle();
  console.log(JSON.stringify({ hadB: had, W: m.fibers.get(w).phase, onA: m.bindings.get("a").C.map((c) => c.value) }));
}
