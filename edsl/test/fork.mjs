// 用法 (WSL, node 22 以上): FORK=/mnt/d/cordis-fork node edsl/test/fork.mjs [次数] [种子]
// 先在 fork 里 corepack yarn build (要 packages/core/lib 与 packages/freer/lib)。
// 对拍: 同一个随机 freer 程序, 一边在 rt.js 上跑, 一边经 fork 的 @cordisjs/freer 在真 Cordis (fork 的核心, rewind: true) 上跑,
// 比较每一步之后的阶段、键 a、b 上贡献的值 (按次序) 与这一步撤掉了几项。程序用读、可选读、await、put、fail、try、par;
// 事件是可选键 k 出现、提供者 a 或 b 重启、b 消失又回来。rt.js 那边声明 rewind, 两边都在依赖变了时只撤到第一次碰它之后。
// par 的区域里没有续点: rt.js 整个重新加载, fork 从头再跑程序、按位置接管留下的效应 (撤的项更少), 所以带 par 的程序不比撤销数。

import { createRequire } from 'node:module'
import assert from 'node:assert'

const require = createRequire(import.meta.url)
const { I, Manager } = require('../runtime/rt.js')
const FORK = process.env.FORK ?? '/mnt/d/cordis-fork'
const { Context, FiberState } = await import(`${FORK}/packages/core/lib/index.js`)
const F = await import(`${FORK}/packages/freer/lib/index.js`)
// 严格认人 (edsl/FREER.md 第 28 节): 构建出来的核心必须是 fork 的版本, 实物是 fork 一代
{
  const versions = require('../runtime/cordis-versions.js')
  const { Fiber } = await import(`${FORK}/packages/core/lib/index.js`)
  const pkg = JSON.parse(await (await import('node:fs/promises')).readFile(`${FORK}/packages/core/package.json`, 'utf8'))
  const v = versions.identify(pkg, Fiber.prototype)
  if (v.key !== 'cordis@4.0.0-rc.16+fork.13') throw new Error(`fork.mjs 要 fork 的核心, ${FORK} 是 ${v.key}`)
  // package.json 的版本号说的是源码; 跑的却是 lib。lib 比源码 (或 package.json) 旧, 就是没重新构建, 认出的版本不作数
  const fs = await import('node:fs')
  const newest = (dir) => fs.readdirSync(dir, { withFileTypes: true, recursive: true })
    .filter((e) => e.isFile()).reduce((m, e) => Math.max(m, fs.statSync(`${e.parentPath}/${e.name}`).mtimeMs), 0)
  for (const pkgName of ['core', 'freer']) {
    const root = `${FORK}/packages/${pkgName}`
    const src = Math.max(newest(`${root}/src`), fs.statSync(`${root}/package.json`).mtimeMs)
    if (fs.statSync(`${root}/lib/index.js`).mtimeMs < src)
      throw new Error(`fork.mjs: ${root}/lib 比源码旧, 先在 fork 里 corepack yarn build`)
  }
}

const N = Number(process.argv[2] ?? 500)
let seed = Number(process.argv[3] ?? 1)
const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648 }
const pick = (xs) => xs[Math.floor(rnd() * xs.length)]

// 语句树: 两边从同一棵树建节点
function gen(depth, inPar) {
  const n = 1 + Math.floor(rnd() * (inPar ? 3 : 5))
  const out = []
  for (let i = 0; i < n; i++) {
    const r = rnd()
    if (r < 0.32) out.push({ t: 'put', key: pick(['a', 'b']) })
    else if (r < 0.44) out.push({ t: 'read' })
    else if (r < 0.54) out.push({ t: 'readOpt' })
    else if (r < 0.62 && !inPar) out.push({ t: 'await' })
    else if (r < 0.67) out.push({ t: 'fail' })
    else if (r < 0.82 && !inPar && depth > 0) out.push({ t: 'try', body: gen(depth - 1, false), handler: gen(depth - 1, false) })
    else if (r < 0.92 && !inPar && depth > 0) out.push({ t: 'par', branches: [gen(0, true), gen(0, true), ...(rnd() < 0.3 ? [gen(0, true)] : [])] })
    else out.push({ t: 'put', key: 'a' })
  }
  return out
}
// 给 put 编号, 值可以区分
function number(stmts, c = { n: 0 }) {
  for (const s of stmts) {
    if (s.t === 'put' || s.t === 'readOpt' || s.t === 'await') s.v = `v${c.n++}`
    if (s.body) { number(s.body, c); number(s.handler, c) }
    if (s.branches) for (const b of s.branches) number(b, c)
  }
  return stmts
}
const hasPar = (stmts) => stmts.some((s) => s.t === 'par' || (s.body && (hasPar(s.body) || hasPar(s.handler))))

const DONE = { done: true }
function build(stmts, k = () => DONE, i = 0) {
  if (i === stmts.length) return k()
  const s = stmts[i]
  const rest = () => build(stmts, k, i + 1)
  switch (s.t) {
    case 'put': return { op: I.put(s.key, s.v), next: rest }
    case 'read': return { op: I.read('b'), next: rest }
    case 'readOpt': return { op: I.readOpt('k'), next: (v) => ({ op: I.put('a', `${s.v}${v === null ? '-' : '+'}`), next: rest }) }
    case 'await': return { op: I.await('k'), next: (v) => ({ op: I.put('a', `${s.v}k${v.n}`), next: rest }) }
    case 'fail': return { op: I.fail('boom'), next: rest }
    case 'try': return { op: I.try(build(s.handler, rest)), next: () => build(s.body, () => ({ op: I.endTry(), next: rest })) }
    case 'par': return { op: I.par(s.branches.map((b) => build(b))), next: rest }
  }
  throw new Error(s.t)
}

const EVENTS = ['k', 'restart a', 'restart b', 'drop b', 'back b']

// rt.js
function rtRun(stmts, kFirst, events) {
  const m = new Manager({ keys: 'core' })
  const prov = (k, v = {}) => ({ name: `P${k}`, inject: [], local: [], optional: [], provide: [k], body: function* () { yield I.provide(k, v) } })
  const ids = {}
  ids.a = m.install(prov('a'))
  ids.b = m.install(prov('b'))
  if (kFirst) ids.k = m.install(prov('k', { n: 7 }))
  const w = m.install({ name: 'W', inject: ['a', 'b'], local: [], optional: ['k'], provide: [], freer: true, rewind: true, body: () => build(stmts) })
  const snap = () => {
    m.settle()
    const f = m.fibers.get(w)
    let phase = f.error !== null ? 'failed' : f.phase === 'active' ? 'active' : f.phase === 'loading' && f.awaiting ? 'awaiting' : 'pending'
    if (!ids.b && (phase === 'failed' || phase === 'pending')) phase = 'blocked'
    const vals = (k) => (m.bindings.get(k)?.C ?? []).map((c) => c.value)
    const undos = m.log.filter((l) => l.startsWith(`#${w} undo put`)).length
    return { phase, a: vals('a'), b: vals('b'), undos }
  }
  const out = [snap()]
  for (const e of events) {
    if (e === 'k') { if (!ids.k) ids.k = m.install(prov('k', { n: 7 })) }
    else if (e === 'restart a') m.restart(ids.a)
    else if (e === 'restart b') { if (ids.b) m.restart(ids.b) }
    else if (e === 'drop b') { if (ids.b) { m.dispose(ids.b); ids.b = null } }
    else if (e === 'back b') { if (!ids.b) ids.b = m.install(prov('b')) }
    out.push(snap())
  }
  return out
}

// fork
const tick = () => new Promise((r) => setTimeout(r, 0))
async function settle() { for (let i = 0; i < 12; i++) await tick() }
async function forkRun(stmts, kFirst, events) {
  const root = new Context()
  const stores = {}
  let undos = 0
  const prov = (k, extra = {}) => root.plugin({
    name: `P${k}`,
    apply(ctx) { const v = { items: [], ...extra }; stores[k] = v; ctx.provide(k, v) },
  })
  const fibers = {}
  fibers.a = prov('a')
  fibers.b = prov('b')
  if (kFirst) fibers.k = prov('k', { n: 7 })
  const put = (ins) => F.I.effect((ctx) => {
    const list = ctx[ins.key].items
    list.push(ins.value)
    return { dispose: () => { list.splice(list.lastIndexOf(ins.value), 1); undos++ } }
  }, `put ${ins.key} ${ins.value}`, [ins.key])
  await settle() // 提供者先到 Active (rt.js 的 providersFirst)
  const w = root.plugin(F.freer({ name: 'W', inject: ['a', 'b'], optional: ['k'], ops: { put }, body: () => build(stmts) }))
  const snap = async () => {
    await settle()
    const st = w.state
    let phase = st === FiberState.FAILED ? 'failed' : st === FiberState.ACTIVE ? (F.inspect(w).awaiting ? 'awaiting' : 'active') : 'pending'
    // b 不在时: rt.js 按 ViewFail 清除失败、停在 Inactive; fork 的 retry-on-new-view 等必需服务齐了才重试, 这期间仍是 FAILED。
    // b 回来后两边都重新加载, 所以这时只比"在等 b"
    if (!fibers.b && (phase === 'failed' || phase === 'pending')) phase = 'blocked'
    const vals = (k) => (fibers[k] && fibers[k].state === FiberState.ACTIVE ? [...stores[k].items] : [])
    const r = { phase, a: vals('a'), b: vals('b'), undos }
    return r
  }
  const out = [await snap()]
  for (const e of events) {
    if (e === 'k') { if (!fibers.k) fibers.k = prov('k', { n: 7 }) }
    else if (e === 'restart a') fibers.a.restart()
    else if (e === 'restart b') { if (fibers.b) fibers.b.restart() }
    else if (e === 'drop b') { if (fibers.b) { await fibers.b.dispose(); fibers.b = null } }
    else if (e === 'back b') { if (!fibers.b) fibers.b = prov('b') }
    out.push(await snap())
  }
  const inspection = F.inspect(w)
  await root.registry?.dispose?.()
  return { out, inspection }
}

let ok = 0, fewer = 0, resumed = 0, started = 0, reran = 0, caught = 0, withPar = 0
const bad = []
for (let c = 0; c < N; c++) {
  const stmts = number(gen(2, false))
  const kFirst = rnd() < 0.25
  const events = Array.from({ length: 1 + Math.floor(rnd() * 3) }, () => pick(EVENTS))
  const par = hasPar(stmts)
  if (par) withPar++
  const want = rtRun(stmts, kFirst, events)
  const { out: got, inspection } = await forkRun(stmts, kFirst, events)
  resumed += inspection.resumed; started += inspection.started; reran += inspection.reran; caught += inspection.caught
  // 每一步的撤销数是累计值; 带 par 的程序不比
  // 带 par 的程序: 停着等的时候留下多少前缀也不比 (rt.js 留下的项落在 par 区域里就整个重新加载, fork 留着), 只比 Active 与 await 时的
  const strip = (xs) => xs.map((x, i) => {
    const y = { ...x, undos: par && !process.env.PAR_UNDOS ? 0 : x.undos - (i ? xs[i - 1].undos : 0) }
    if (par && !process.env.PAR_UNDOS && (x.phase === 'blocked' || x.phase === 'pending')) { y.a = y.b = '-' }
    return y
  })
  try {
    // 撤销数: fork 不多于 rt.js。rt.js 从最后一项留下的项之后续上, 这中间若有 catch 过的主体会再走一遍 (多撤多做);
    // fork 从撤到的那条指令续上 (连同那时开着的选择点)
    const g = strip(got), w = strip(want)
    g.forEach((x, i) => { assert.ok(x.undos <= w[i].undos, 'more undos'); if (x.undos < w[i].undos) fewer++; x.undos = w[i].undos })
    assert.deepStrictEqual(g, w)
    ok++
  } catch (e) {
    bad.push({ c, stmts, kFirst, events, want: strip(want), got: strip(got) })
  }
}
console.log(`${ok}/${N} agree (带 par ${withPar}; fork 上 ${resumed} 次就地续上, ${started} 次从头跑 (其中 ${reran} 次留着效应却没有续点), ${caught} 次 catch; fork 撤得更少的步 ${fewer})`)
if (bad.length) {
  bad.sort((x, y) => JSON.stringify(x.stmts).length - JSON.stringify(y.stmts).length)
  for (const b of bad.slice(0, Number(process.env.SHOW ?? 1))) console.log(JSON.stringify(b))
  process.exit(1)
}
