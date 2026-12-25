// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/explore.mjs [场景...]
// 环境变量: K (注入的微任务深度上限; 默认 auto: 先用 SAT 量出放行闸门或发出操作之后状态最后一次变化的深度 d, 取 d + 1), OPS (一条调度里宿主操作的个数上限, 默认 2), PRUNE (1: 按可观察指纹剪枝),
//           MAX (节点数上限, 默认 200000, 到了就停下并报 truncated), ONLY (只重放这一条调度, JSON)
//           SAMPLE (>0: 随机抽 SAMPLE 条调度代替穷举, 种子 SEED, 默认 1), SAT (>0: 量出放行一道闸门或发出一个操作之后, 别的微任务最后一次运行在第几步, 报 settleDepth; K 要不小于它), DUMP (1: 结束时打出每个平静结果)
//
// 确定性调度器: 穷举适配层 + 核心 (+ freer 包) 在"外部事件"与"宿主操作"之间的交错 (edsl/FREER.md 36)。
// JS 里 promise 链的次序是确定的, 不确定性只来自外面: 异步获取什么时候回来, 宿主什么时候处置、重启、换提供者。
// 这里每个异步获取都是一道闸门 (gate), 只有调度器放行它才回来; 宿主操作也由调度器发出, 可以在放行一道闸门之后
// 隔 k 个微任务再发, 或者反过来, 发出操作之后隔 k 个微任务放行闸门。一条调度是这些决定的序列 (JSON), 从头重放,
// 深度优先地穷举所有调度 (无状态的模型检查: 每个节点都从头跑一遍)。
//
// 每个节点检查:
//   - 释放次序: 同一个 fiber 的资源后进先出, 没有重复释放, 没有释放没获取过的;
//   - 没有未处理的 rejection;
//   - 平静 (没有在等的闸门) 时, 结果只取决于用了哪些操作: 依赖者没处置、提供者在 (或不依赖) 时 ACTIVE 且每个资源
//     恰好占一份, 否则不 ACTIVE、什么也不占 (演算的合流: quiet 状态由组件表决定);
//   - 平静时再全部处置: 什么也不占。
// 抽样检查确定性: 同一条调度重放两次, 轨迹必须相同。
//
// 输出: stdout 每行一个 JSON (violation / summary), 进度走 stderr。

import { createRequire } from 'node:module'
import { createHash } from 'node:crypto'
import { promiseHooks } from 'node:v8'
import { Context } from '@deepseek-ai/cordis'
import { STATES, LINE, PROFILE } from './gen.mjs'

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { I } = require('../runtime/rt.js')

let K = process.env.K === undefined ? 'auto' : Number(process.env.K)
const OPS = Number(process.env.OPS ?? 2)
const PRUNE = process.env.PRUNE === '1'
const MAX = Number(process.env.MAX ?? 1000000)
const SAMPLE = Number(process.env.SAMPLE ?? 0) // >0: 不穷举, 随机走 SAMPLE 条调度 (种子 SEED), 结果标为抽样
const SEED = Number(process.env.SEED ?? 1)
const DUMP = process.env.DUMP === '1' // 1: 结束时把每个平静结果 (轨迹) 各打一行 { type: 'outcome', trace }
let SAT = Number(process.env.SAT ?? 0) // >0: 每个节点上量放行闸门之后状态最后一次变化在第几个微任务 (看到 SAT 个为止)
const identity = globalThis[Symbol.for('cordis-edsl.cordis')]

// ---------- 场景 ----------
// <scenario> ::= { name, line: 'any' | 'fork', dep: bool, resources: [name ...], dependent: (res) -> plugin }
// res(name) 交回一条异步获取指令
const node = (ops) => (ops.length === 0 ? { done: true } : { op: ops[0], next: () => node(ops.slice(1)) })
const meta = (name, inject) => ({ name, inject, local: [], optional: [], provide: [], exports: {} })
const SCENARIOS = {
  // 不依赖什么, 一个异步获取
  single: { line: 'any', dep: false, resources: ['A'],
    dependent: (res) => ({ ...meta('D', []), body: function* () { yield res('A') } }) },
  // 依赖提供者的键 k, 依次两个异步获取
  pair: { line: 'any', dep: true, resources: ['A', 'B'],
    dependent: (res) => ({ ...meta('D', ['k']), body: function* () { yield res('A'); yield res('B') } }) },
  // freer 程序: 两个获取在 par 的两个分支里, 之后再一个
  'par-freer': { line: 'fork', dep: true, resources: ['A', 'B', 'C'],
    dependent: (res) => ({ ...meta('D', ['k']), freer: true,
      body: () => node([I.par([node([res('A')]), node([res('B')])]), res('C')]) }) },
}
const provider = (name) => ({ ...meta(name, []), provide: ['k'], exports: { k: 0 }, body: function* () { yield I.provide('k', { n: 1 }) } })

// ---------- 一次运行 ----------
const drain = async () => { for (let i = 0; i < 6; i++) await new Promise((r) => setImmediate(r)) }
// 调度器自己的微任务链: 派生的 promise 记下来, 数外来的 promise 反应任务时不算它们
const mine = new WeakSet()
let foreign = 0
promiseHooks.onBefore((p) => { if (!mine.has(p)) foreign++ })
const micro = (k) => { let q = Promise.resolve(); for (let i = 0; i < k; i++) { q = q.then(() => {}); mine.add(q) } return q }

let current = null
process.on('unhandledRejection', (e) => { if (current) current.violations.push({ kind: 'unhandled', message: String(e?.message ?? e) }) })

async function run(scn, schedule) {
  const st = { trace: [], violations: [], gates: new Map(), counts: {}, live: [], released: new Set(), used: {}, seq: 0 }
  current = st
  const v = (kind, extra) => st.violations.push({ kind, ...extra })
  const mod = {
    acquire(name) {
      const n = (st.counts[name] = (st.counts[name] ?? 0) + 1)
      const gate = `${name}${n}`
      return new Promise((resolve) => st.gates.set(gate, () => {
        st.gates.delete(gate)
        const h = { name, gate, id: ++st.seq }
        st.live.push(h); st.trace.push(['acq', gate])
        resolve(h)
      }))
    },
    release(h) {
      st.trace.push(['rel', h.gate])
      if (st.released.has(h.id)) return v('double-release', { gate: h.gate })
      st.released.add(h.id)
      const i = st.live.indexOf(h)
      if (i < 0) return v('release-unknown', { gate: h.gate })
      if (i !== st.live.length - 1) v('order', { released: h.gate, live: st.live.map((x) => x.gate) })
      st.live.splice(i, 1)
    },
  }
  const res = (name) => I.resource(mod, [name])
  const root = new Context()
  const f = {}
  f.P = scn.dep ? root.plugin(toCordis(provider('P'))) : null
  f.D = root.plugin(toCordis(scn.dependent(res)))
  await drain()

  const ops = {
    disposeD: { on: () => !st.used.disposeD, run: () => f.D.dispose() },
    restartD: { on: () => !st.used.disposeD && !st.used.restartD && typeof f.D.restart === 'function', run: () => f.D.restart() },
    ...(scn.dep ? {
      disposeP: { on: () => !st.used.disposeP, run: () => f.P.dispose() },
      replugP: { on: () => st.used.disposeP && !st.used.replugP, run: () => { f.P2 = root.plugin(toCordis(provider('P2'))) } },
    } : {}),
  }
  const opsUsed = () => Object.keys(st.used).length
  const doOp = (o) => {
    if (!ops[o]?.on() || opsUsed() >= OPS) return false
    st.used[o] = true; st.trace.push(['op', o])
    try { ops[o].run() } catch (e) { v('op-threw', { op: o, message: String(e?.message ?? e) }) }
    return true
  }
  const open = (g) => { const r = st.gates.get(g); if (!r) return false; st.trace.push(['gate', g]); r(); return true }

  for (const d of schedule) {
    let ok = true
    if (d.t === 'gate') ok = open(d.g)
    else if (d.t === 'op') ok = doOp(d.o)
    else if (d.t === 'gate+op') { ok = open(d.g); if (ok) { await micro(d.k); ok = doOp(d.o) } }
    else if (d.t === 'op+gate') { ok = doOp(d.o); if (ok) { await micro(d.k); ok = open(d.g) } }
    else if (d.t === 'sat') {
      // 放行 g (或发出操作 o) 之后, 调度器一步一个微任务往前走, 记下每一步之前跑了几个外来的 promise 反应任务。
      // 微任务队列先进先出: 某一步之前一个外来任务也没跑, 队列里就没有别人的任务了, 系统在微任务这一层停下。
      // 窗口是最后一次有外来任务的那一步: 注入点再往后, 看到的都是同一个状态 (宏任务另算, 场景里没有)
      const before = foreign
      ok = d.g !== undefined ? open(d.g) : doOp(d.o)
      if (ok) {
        // 一条纯 then 链, 每一步记下外来任务的累计数 (每步都 await 的话, await 自己的续延也算成外来的)
        const rec = [foreign - before]
        let q = Promise.resolve()
        for (let i = 0; i < d.n; i++) { q = q.then(() => { rec.push(foreign - before) }); mine.add(q) }
        await q
        st.sat = rec.map((x, i) => (i === 0 ? x : x - rec[i - 1]))
      }
    }
    if (!ok) { current = null; return { invalid: d } }
    await drain()
  }

  const gates = [...st.gates.keys()].sort()
  const enabledOps = opsUsed() >= OPS ? [] : Object.keys(ops).filter((o) => ops[o].on())
  const state = (x) => (x ? STATES[x.state] : null)
  const snapshot = { D: state(f.D), live: st.live.map((x) => x.gate), gates, used: Object.keys(st.used).sort() }

  if (gates.length === 0) {
    // 平静: 结果只取决于用了哪些操作
    const providerPresent = !scn.dep || !st.used.disposeP || st.used.replugP
    const expectActive = !st.used.disposeD && providerPresent
    const held = st.live.map((x) => x.name).sort()
    if (expectActive) {
      if (snapshot.D !== 'ACTIVE' || JSON.stringify(held) !== JSON.stringify(scn.resources)) v('quiet-state', { expect: 'ACTIVE', ...snapshot })
    } else if (snapshot.D === 'ACTIVE' || held.length) v('quiet-state', { expect: 'not ACTIVE, nothing held', ...snapshot })
    // 再全部处置: 什么也不占
    for (const x of [f.D, f.P, f.P2]) if (x && !x.isDisposed) { try { x.dispose() } catch {} }
    await drain()
    if (st.gates.size) v('teardown-gates', { gates: [...st.gates.keys()] })
    if (st.live.length) v('teardown-held', { live: st.live.map((x) => x.gate) })
  } else {
    for (const x of [f.D, f.P, f.P2]) if (x && !x.isDisposed) { try { x.dispose() } catch {} }
    // 还有在等的闸门: 放行它们, 再 drain, 让这一支不留下悬着的 promise
    while (st.gates.size) { for (const g of [...st.gates.keys()]) st.gates.get(g)?.(); await drain() }
  }
  current = null
  return { gates, enabledOps, snapshot, trace: st.trace, violations: st.violations, sat: st.sat }
}

// ---------- 穷举 ----------
// 注入深度不按可观察的状态约简: 快照看不见排着的续延, 那样约简在 par-freer 上漏掉过修复前的缺口 (FREER.md 36)
function children(r) {
  const out = []
  for (const g of r.gates) out.push({ t: 'gate', g })
  for (const o of r.enabledOps) out.push({ t: 'op', o })
  for (const g of r.gates) for (const o of r.enabledOps) for (let k = 0; k <= K; k++) {
    out.push({ t: 'gate+op', g, o, k })
    out.push({ t: 'op+gate', o, g, k })
  }
  return out
}

// 线性同余, 只为抽样可重放
let rs = SEED >>> 0
const rand = () => { rs = (Math.imul(rs, 1664525) + 1013904223) >>> 0; return rs / 2 ** 32 }
async function explore(name, measuring = false) {
  const scn = { name, ...SCENARIOS[name] }
  const stats = { scenario: name, mode: SAMPLE && !measuring ? 'sample' : 'exhaustive', samples: 0, seed: SAMPLE ? SEED : undefined, nodes: 0, quiet: 0, outcomes: 0, settleDepth: 0, settleOpen: false, pruned: 0, violations: 0, determinismChecks: 0, maxDepth: 0, truncated: false }
  const seen = new Set()
  const outcomes = new Set() // 平静节点上不同的轨迹: K 加大时不再增长, 说明微任务深度够了
  const found = new Map() // 每种违例只报最短的一条调度
  const t0 = Date.now()
  const stack = [[]]
  while (stack.length) {
    if (stats.nodes >= MAX) { stats.truncated = true; break }
    const schedule = stack.pop()
    const r = await run(scn, schedule)
    if (r.invalid) continue
    stats.nodes++
    stats.maxDepth = Math.max(stats.maxDepth, schedule.length)
    if (r.gates.length === 0) { stats.quiet++; outcomes.add(JSON.stringify(r.trace)) }
    if (stats.nodes % 97 === 0) {
      const again = await run(scn, schedule)
      stats.determinismChecks++
      if (JSON.stringify(again.trace) !== JSON.stringify(r.trace))
        r.violations.push({ kind: 'nondeterministic', first: r.trace, second: again.trace })
    }
    for (const x of r.violations) {
      stats.violations++
      const key = x.kind
      if (!found.has(key) || found.get(key).schedule.length > schedule.length) found.set(key, { ...x, schedule, trace: r.trace })
    }
    if (SAT) {
      for (const x of [...r.gates.map((g) => ({ g })), ...r.enabledOps.map((o) => ({ o }))]) {
        const m = await run(scn, [...schedule, { t: 'sat', ...x, n: SAT }])
        if (m.invalid) continue
        let last = 0
        for (let i = 1; i < m.sat.length; i++) if (m.sat[i] > 0) last = i
        if (last > stats.settleDepth) stats.settleDepth = last
        if (last >= SAT) stats.settleOpen = true
      }
    }
    if (PRUNE) {
      const fp = JSON.stringify(r.snapshot)
      if (seen.has(fp)) { stats.pruned++; continue }
      seen.add(fp)
    }
    const cs = children(r)
    if (SAMPLE && !measuring) {
      // 抽样: 每个节点随机取一个孩子走到底, 走到底以后从根重新开始, 共 SAMPLE 条
      if (cs.length) stack.push([...schedule, cs[Math.floor(rand() * cs.length)]])
      else if (++stats.samples < SAMPLE) stack.push([])
    } else for (let i = cs.length - 1; i >= 0; i--) stack.push([...schedule, cs[i]])
    if (stats.nodes % 1000 === 0) process.stderr.write(`${name}: ${stats.nodes} 个节点, 深度 ${stats.maxDepth}, 栈 ${stack.length}, ${((Date.now() - t0) / 1000).toFixed(1)}s\n`)
  }
  stats.outcomes = outcomes.size
  if (DUMP && !measuring) for (const o of [...outcomes].sort()) console.log(JSON.stringify({ type: 'outcome', scenario: name, trace: JSON.parse(o) }))
  stats.outcomeDigest = createHash('sha256').update([...outcomes].sort().join('\n')).digest('hex').slice(0, 16)
  stats.seconds = Number(((Date.now() - t0) / 1000).toFixed(1))
  for (const x of found.values()) console.log(JSON.stringify({ type: 'violation', scenario: name, ...x }))
  console.log(JSON.stringify({ type: measuring ? 'window' : 'summary', cordis: identity && `${identity.name}@${identity.version}`, source: identity?.source, line: LINE, K, OPS, PRUNE, ...stats }))
  return stats
}

if (process.env.ONLY) {
  const [name, schedule] = JSON.parse(process.env.ONLY)
  const r = await run({ name, ...SCENARIOS[name] }, schedule)
  console.log(JSON.stringify({ type: 'replay', scenario: name, schedule, ...r }))
  process.exit(0)
}
const names = process.argv.slice(2).length ? process.argv.slice(2) : Object.keys(SCENARIOS)
let bad = 0
const total = [] // 最后一行: 每个场景的 K、节点数、违例数, 跳过的也记下
for (const name of names) {
  if (!SCENARIOS[name]) throw new Error(`没有场景 ${name}, 有: ${Object.keys(SCENARIOS)}`)
  if (SCENARIOS[name].line === 'fork' && LINE !== 'fork') { console.log(JSON.stringify({ type: 'skip', scenario: name, why: 'freer 程序只在 fork 线上' })); total.push({ scenario: name, skipped: true }); continue }
  let k = K
  if (K === 'auto') {
    // 先量窗口: K = 0 穷举一遍, 每个节点上放行每道闸门、发出每个操作, 逐个微任务看状态最后一次变化在哪
    const [k0, sat0] = [K, SAT]
    K = 0; SAT = 200
    const m = await explore(name, true)
    K = k0; SAT = sat0
    if (m.settleOpen) throw new Error(`${name}: 放行之后 200 步还有外来的微任务`)
    k = m.settleDepth + 1
    process.stderr.write(`${name}: 窗口深度 ${m.settleDepth}, 取 K = ${k}\n`)
  }
  const kk = K; K = k
  const s = await explore(name)
  K = kk
  if (s.violations || s.truncated) bad++
  total.push({ scenario: name, mode: s.mode, K: k, nodes: s.nodes, violations: s.violations, truncated: s.truncated })
}
console.log(JSON.stringify({ type: 'total', cordis: identity && `${identity.name}@${identity.version}`, OPS, scenarios: total }))
process.exit(bad ? 1 : 0)
