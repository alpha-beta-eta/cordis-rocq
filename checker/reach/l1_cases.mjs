// L1 在真实 Cordis 上: 随机的组件表, 落定, 施加一个输入, 落定, 查波及集外的 fiber. 运行方式见 README.md.
//   ROUNDS=次数 SEED=种子 (缺省 400 与 1)
import { Context } from 'cordis'
import { l1Monitor, settle, allFibers } from './l1.mjs'

const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
let seed = Number(process.env.SEED ?? 1)
const rnd = (k) => { seed = (seed * 1103515245 + 12345) % 2147483648; return (seed >>> 8) % k } // 低位周期太短

// 组件表: 每个键至多一个提供者; 依赖只指向编号更小的组件提供的键 (有秩); 子组件编号更大、只有一个父组件.
function table() {
  const n = 4 + rnd(9)
  const keys = Array.from({ length: n }, (_, i) => `k${i}`)
  const comps = []
  for (let i = 0; i < n; i++) comps.push({ i, provide: [], inject: [], spawn: [], parent: null, delay: rnd(3) ? 0 : 1 + rnd(4), slowDispose: rnd(4) === 0 })
  for (const k of keys) if (rnd(3)) comps[rnd(n)].provide.push(k)
  for (const c of comps) {
    for (const d of comps) if (d.i < c.i && d.provide.length && rnd(4) === 0) c.inject.push(d.provide[rnd(d.provide.length)])
    c.inject = [...new Set(c.inject)]
  }
  for (const c of comps) if (c.i > 0 && rnd(4) === 0) {
    const p = comps[rnd(c.i)]
    if (!c.inject.some((k) => p.provide.includes(k))) { c.parent = p.i; p.spawn.push(c.i) }
  }
  return comps
}

function plugins(comps) {
  const ps = []
  for (const c of comps) {
    const apply = async (ctx) => {
      for (const k of c.provide) ctx.provide(k, { from: c.i })
      for (const j of c.spawn) ctx.plugin(ps[j])
      if (c.slowDispose) ctx.effect(() => async () => { await sleep(2) })
      if (c.delay) await sleep(c.delay)
    }
    Object.defineProperty(apply, 'name', { value: `C${c.i}` })
    ps.push(c.inject.length ? { name: `C${c.i}`, inject: c.inject, apply } : apply)
  }
  return ps
}

const ROUNDS = Number(process.env.ROUNDS ?? 400)
const tally = { rounds: 0, violations: 0, refreshedOutside: 0, outsideFibers: 0, byInput: {} }
const shown = []
for (let round = 0; round < ROUNDS; round++) {
  const comps = table()
  const ps = plugins(comps)
  const root = new Context()
  root.on('internal/error', () => {})
  const top = comps.filter((c) => c.parent === null)
  const held = top.filter(() => rnd(5) !== 0) // 先装的; 其余留作插入
  const fibers = new Map()
  for (const c of held) fibers.set(c.i, root.plugin(ps[c.i], {}))
  await settle(root)
  const mon = l1Monitor(root)
  mon.mark()
  const rest = top.filter((c) => !held.includes(c))
  const kind = ['restart', 'dispose', 'update', 'insert'][rnd(rest.length ? 4 : 3)]
  let seedFiber = null
  if (kind === 'insert') {
    seedFiber = root.plugin(ps[rest[rnd(rest.length)].i], {})
  } else {
    if (!fibers.size) continue
    seedFiber = [...fibers.values()][rnd(fibers.size)]
    if (kind === 'restart') seedFiber.restart()
    else if (kind === 'dispose') seedFiber.dispose()
    else seedFiber.update({ v: round })?.catch?.(() => {})
  }
  await settle(root)
  const r = mon.check(seedFiber)
  tally.rounds++
  tally.byInput[kind] = (tally.byInput[kind] ?? 0) + 1
  tally.outsideFibers += r.outside.length
  tally.refreshedOutside += r.refreshed.length
  if (r.violations.length) {
    tally.violations++
    if (shown.length < 5) shown.push({ round, kind, seed: seedFiber && `${seedFiber.runtime?.name}#${seedFiber.uid}`, table: comps.map(({ i, provide, inject, spawn }) => ({ i, provide, inject, spawn })), ...r })
  }
  for (const f of allFibers(root)) f.dispose?.()
}
console.log(JSON.stringify(tally))

// 对照: 检测器要能报出违反. W 不依赖任何键, 却监听 status 事件, 别的 fiber 一动就重启自己 (一个反应, 演算里归 ReachReact).
{
  const root = new Context()
  root.on('internal/error', () => {})
  const E = (ctx) => { ctx.provide('e', {}) }
  let armed = false
  const W = (ctx) => { ctx.on('internal/status', (f) => { if (armed && f !== ctx.fiber && f.uid !== ctx.fiber.uid) { armed = false; ctx.fiber.restart() } }) }
  const fe = root.plugin(E)
  root.plugin(W)
  await settle(root)
  const mon = l1Monitor(root)
  mon.mark()
  armed = true
  fe.restart()
  await settle(root)
  const r = mon.check(fe)
  console.log(`control: ${r.violations.length ? 'flagged ' + r.violations.map((v) => `${v.fiber} (${v.why.join(', ')})`).join('; ') : 'NOT FLAGGED'}`)
}
for (const s of shown) console.log(JSON.stringify(s, null, 1))
process.exit(0)
