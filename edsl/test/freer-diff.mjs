// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/freer-diff.mjs [用例数] [种子]
// fork 线 (edsl/EDSL.md 第 33 节) 与 rt.js 对拍: 随机的 freer 程序 (必需键 a、b、c, 可选键 k、j; put a、读、可选读、await、
// 按读到的值 put 或失败, spawn、par、try, 一半声明 rewind), 随机的几组依赖变化 (换提供者、消失、出现; 一组两个时中间不等平静, 即加载中途变),
// 另有资源、ext/observe、on、each、provide、data、私有依赖 (见 program 前的注释).
// 每组之后比较键 a 上的贡献 (多重集)、作用域端口 e 上的值、插件是否失败、还占着的资源与持久数据.
// rt.js 按演算做局部回卷、加载中途等待与 ViewFail; fork 线上是 fork 的核心与 @cordisjs/freer.
// 通用线拒绝 freer 程序 (第 34 节), 在通用线上这里只检查拒绝.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'
import { GEN, LINE, FIBER_EVENT, STATES, commits, rejectsFreer } from './gen.mjs'

const require = createRequire(import.meta.url)
const rt = require('../runtime/rt.js')
const ad = require('../runtime/cordis.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const N = Number(process.argv[2] ?? 300)
// mulberry32: 原先的线性同余生成器换个种子只是同一条序列错开几位, 不同的种子跑出相同的例子
let seed = Number(process.argv[3] ?? 1) | 0
const rnd = () => {
  seed = (seed + 0x6d2b79f5) | 0
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed)
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296
}
const pick = (xs) => xs[Math.floor(rnd() * xs.length)]
const turn = () => new Promise((r) => setImmediate(r))
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const offKeys = ad.useKeys('core')

// 程序: 一串步骤。必需键 a、b、c (a 也是 put 的键), 可选键 k、j。读之后的步骤可以按读到的值 put, 或在值是 3 的倍数时失败。
// 结构: spawn 一个子插件 (读 b, 往 a 上 put); par 两三个分支 (分支里没有 await、try、spawn、par, 同分析的规则);
// try 主体与 handler (主体里可以有 par、await, 嵌套一层 try; 主体里失败得多一些, 好让 handler 走到)。
// 别的指令 (第 30.5 节): resource (同步或异步获取, 两边各数获取与释放)、ext 与 observe (世界的回答随"版本"变, observe 订阅)、
// on (反应读 b 往 a 上 put)、each (键作用域 inst 的每个实例一个成员, 读条目, 往 a 与作用域端口 e 上 put)、provide p (另有
// 消费者读 p 往 a 上 put)、data 与 updateData (#:data, 写即重启)、私有依赖 q (插件由一个私有地提供 q 的父插件 spawn)
const REQ = ['a', 'b', 'c'], OPT = ['k', 'j'], INST = ['inst#1', 'inst#2']
const FEAT = new Set((process.env.FEAT ?? 'spawn,par,try,res,ext,on,each,provide,data,local').split(','))
function program() {
  let tag = 0
  const flags = {
    provides: FEAT.has('provide') && rnd() < 0.2, data: FEAT.has('data') && rnd() < 0.25, nested: FEAT.has('local') && rnd() < 0.2,
  }
  let upd = false
  const simple = (failBias = 0, ctx = {}) => {
    const r = rnd()
    if (r < 0.25 - failBias) return { k: 'put', v: ++tag }
    if (r < 0.45 - failBias) return { k: 'read', key: flags.nested && rnd() < 0.3 ? 'q' : pick(['b', 'b', 'c', 'a']) }
    if (r < 0.57 - failBias) return { k: 'readOpt', key: pick(OPT) }
    if (r < 0.8 - failBias) return { k: 'putv', base: 100 * ++tag }
    if (r < 0.97) return { k: 'failIf3', v: ++tag }
    return { k: 'fail' }
  }
  // 反应与成员的程序: 只有 put、读、按读到的值 put
  const small = (len) => Array.from({ length: len }, () => (rnd() < 0.4 ? { k: 'read', key: 'b' } : rnd() < 0.5 ? { k: 'put', v: ++tag } : { k: 'putv', base: 100 * ++tag }))
  const seq = (len, ctx) => {
    const out = []
    for (let i = 0; i < len; i++) {
      const r = rnd()
      if (ctx.inPar) out.push(simple())
      else if (r < 0.1) out.push({ k: 'await', key: pick(OPT) })
      else if (r < 0.16 && !ctx.noSpawn && FEAT.has('spawn')) out.push({ k: 'spawn', v: ++tag })
      else if (r < 0.23 && FEAT.has('par')) out.push({ k: 'par', branches: Array.from({ length: 2 + Math.floor(rnd() * 2) }, () => seq(1 + Math.floor(rnd() * 3), { inPar: true })) })
      else if (r < 0.31 && (ctx.depth ?? 0) < 2 && FEAT.has('try')) out.push({ k: 'try', body: seq(1 + Math.floor(rnd() * 4), { ...ctx, depth: (ctx.depth ?? 0) + 1, inTry: true }), handler: seq(1 + Math.floor(rnd() * 2), { inPar: true }) })
      else if (r < 0.37 && FEAT.has('res')) out.push({ k: 'res', v: ++tag, async: rnd() < 0.5 })
      else if (r < 0.43 && FEAT.has('ext')) out.push({ k: 'ext', x: 1 + Math.floor(rnd() * 9), watch: rnd() < 0.4 })
      else if (r < 0.47 && !ctx.inTry && !ctx.depth && FEAT.has('on')) out.push({ k: 'on', handler: small(1 + Math.floor(rnd() * 3)) })
      else if (r < 0.51 && !ctx.inTry && !ctx.depth && FEAT.has('each')) out.push({ k: 'each', handler: [...small(Math.floor(rnd() * 2)), { k: 'pute', base: 100 * ++tag }] })
      else if (r < 0.55 && flags.data) out.push({ k: 'data' })
      else if (r < 0.58 && flags.data && !upd && !ctx.inTry && !ctx.depth) { upd = true; out.push({ k: 'upd', v: 1 + Math.floor(rnd() * 3) }) }
      else out.push(simple(ctx.inTry ? 0.12 : 0))
    }
    return out
  }
  const ops = seq(2 + Math.floor(rnd() * 7), {})
  if (flags.provides) ops.splice(Math.floor(rnd() * (ops.length + 1)), 0, { k: 'provide' })
  ops.rewind = rnd() < 0.5 // 声明 rewind 的随时局部回卷; 不声明的只在停在 await 时回卷, 加载完以后依赖一变整个重新加载
  Object.assign(ops, flags)
  return ops
}
const uses = (ops, k) => ops.some((o) => o.k === k || (o.body && uses(o.body, k)) || (o.handler && Array.isArray(o.handler) && uses(o.handler, k)) || (o.branches && o.branches.some((b) => uses(b, k))))
const usesWatch = (ops) => ops.some((o) => (o.k === 'ext' && o.watch) || (o.body && usesWatch(o.body)) || (o.branches && o.branches.some(usesWatch)))

// 每一边一份外部环境: 资源模块 (数获取、释放, 记下活着的), 世界 (回答随版本变, observe 订阅)
function environment() {
  const env = { acquired: 0, released: 0, live: new Map(), ver: 0, watchers: new Set(), puts: 0 }
  env.mod = {
    acquire(v, async) {
      env.acquired++
      const h = { v }
      const take = () => { env.live.set(v, (env.live.get(v) ?? 0) + 1); return h }
      return async ? new Promise((r) => setImmediate(() => r(take()))) : take()
    },
    release(h) { env.released++; const c = env.live.get(h.v) - 1; if (c > 0) env.live.set(h.v, c); else env.live.delete(h.v) },
  }
  env.world = (name, req) => {
    if (typeof req?.x !== 'number') return undefined
    if (req.x === 7) return undefined // 拒绝: 外部失败 (不能 catch)
    const ans = { n: req.x + 10 * env.ver }
    return req.x % 2 ? new Promise((r) => setImmediate(() => r(ans))) : ans
  }
  env.world.watch = (name, req, notify) => { env.watchers.add(notify); return () => env.watchers.delete(notify) }
  env.bump = () => { env.ver++; for (const n of [...env.watchers]) n() }
  env.liveList = () => [...env.live].flatMap(([v, c]) => Array(c).fill(v)).sort((x, y) => x - y)
  return env
}

// 编成 freer 节点: compile(步骤, 上一次读到的值, 之后的续体)
const freer = (ops, I, env) => {
  const nOf = (prev) => (prev && typeof prev === 'object' && typeof prev.n === 'number' ? prev.n : 0)
  const child = (v) => ({ name: `C${v}`, inject: ['a', 'b'], local: [], optional: [], provide: [], exports: {},
    body: function* () { const b = yield I.read('b'); yield I.put('a', 1000 * v + b.n) } })
  const done = () => ({ done: true })
  const compile = (seq, prev, k) => {
    if (seq.length === 0) return k(prev)
    const [o, ...rest] = seq
    const go = (p) => compile(rest, p, k)
    const n = nOf(prev)
    switch (o.k) {
      case 'put': return { op: I.put('a', o.v), next: () => go(prev) }
      case 'putv': return { op: I.put('a', o.base + n), next: () => go(prev) }
      case 'pute': return { op: I.put('e', o.base + n), next: () => go(prev) }
      case 'failIf3': return { op: n > 0 && n % 3 === 0 ? I.fail('three') : I.put('a', o.v), next: () => go(prev) }
      case 'fail': return { op: I.fail('always'), next: () => go(prev) }
      case 'read': return { op: I.read(o.key), next: (v) => go(v) }
      case 'readOpt': return { op: I.readOpt(o.key), next: (v) => go(v) }
      case 'await': return { op: I.await(o.key), next: (v) => go(v) }
      case 'spawn': return { op: I.spawn(child(o.v)), next: () => go(prev) }
      case 'par': return { op: I.par(o.branches.map((b) => compile(b, prev, done))), next: () => go(prev) }
      case 'try': return {
        op: I.try(compile(o.handler, prev, go)),
        next: () => compile(o.body, prev, (p) => ({ op: I.endTry(), next: () => go(p) })),
      }
      case 'res': return { op: I.resource(env.mod, [o.v, o.async]), next: () => go(prev) }
      case 'ext': return { op: o.watch ? I.observe({ x: o.x }) : I.ext({ x: o.x }), next: (v) => go(v) }
      case 'on': return { op: I.on('ev', (arg) => compile(o.handler, arg, done)), next: () => go(prev) }
      case 'each': return { op: I.each({ name: 'inst', ports: ['e'] }, () => ({ op: I.entry(), next: (v) => compile(o.handler, v, done) })), next: () => go(prev) }
      case 'provide': return { op: I.provide('p', { n: 40 + n }), next: () => go(prev) }
      case 'data': return { op: I.data(), next: (v) => go(v) }
      case 'upd': return { op: I.updateData({ n: o.v }), next: () => go(prev) }
    }
    throw new Error(`op ${o.k}`)
  }
  return compile(ops, undefined, done)
}
const W = (ops, I, env) => ({
  name: 'W', inject: [...REQ], local: ops.nested ? ['q'] : [], optional: [...OPT], provide: ops.provides ? ['p'] : [],
  exports: ops.provides ? { p: 0 } : {}, ...(ops.data ? { data: { fields: [['n', 'int', 0]] } } : {}),
  freer: true, rewind: !!ops.rewind, body: () => freer(ops, I, env),
})
const P = (I, k, v, name) => ({ name, inject: [], local: [], optional: [], provide: [k], exports: { [k]: 0 }, body: function* () { yield I.provide(k, v) } })
// 私有依赖: 父插件私有地提供 q (不导出), 再 spawn W
const Parent = (I, w) => ({ name: 'P0', inject: [], local: [], optional: [], provide: ['q'], exports: {}, body: function* () { yield I.provide('q', { n: 77 }); yield I.spawn(w) } })
// provide 的消费者: 读 p 往 a 上 put
const Consumer = (I) => ({ name: 'Cp', inject: ['p', 'a'], local: [], optional: [], provide: [], exports: {}, body: function* () { const p = yield I.read('p'); yield I.put('a', 5000 + p.n) } })

// 动作: 依赖的一串变化, 分成几组; 一组里的动作之间不等系统平静 (加载中途变), 每组之后比较。
// 程序用到 each 时还有实例 inst#1、inst#2 的来去, 用到 on 时有 emit, 用到 observe 时有世界换版本 (bump)
function script(ops) {
  const keys = ['a', 'b', 'b', 'c', 'k', 'k', 'j']
  if (uses(ops, 'each')) keys.push(...INST, ...INST)
  const groups = []
  const len = 2 + Math.floor(rnd() * 4)
  for (let i = 0; i < len; i++) {
    const g = []
    const size = rnd() < 0.3 ? 2 : 1
    for (let q = 0; q < size; q++) {
      const r = rnd()
      if (r < 0.15 && uses(ops, 'on')) g.push({ op: 'emit', key: 'ev' })
      else if (r < 0.3 && usesWatch(ops)) g.push({ op: 'bump', key: 'world' })
      else g.push({ op: pick(['swap', 'drop', 'add', 'add']), key: pick(keys) })
    }
    groups.push(g)
  }
  return groups
}
const sorted = (xs) => [...xs].sort((x, y) => x - y)

// 两边共用的驱动: world 给 install(插件)、dispose(句柄)、settle()、snap()、emit()
async function drive(world, init, groups, ops) {
  let n = 1
  const prov = {}
  const add = (k) => { prov[k] = world.install(P(world.I, k, { n: n++ }, `P${k}${n}`)) }
  for (const k of [...REQ, ...OPT, ...INST]) if (init[k]) add(k)
  if (ops.provides) world.install(Consumer(world.I))
  const wp = W(ops, world.I, world.env)
  const w = ops.nested ? world.install(Parent(world.I, wp)) : world.installRoot(wp)
  await world.settle()
  const rows = [world.snap(w)]
  let ev = 0
  const dropped = new Set() // 这一组里撤掉、可能还在卸载的键: 同组里再装它的提供者之前先等平静
  for (const g of groups) {
    for (const { op, key } of g) {
      if (op === 'emit') { world.emit('ev', { n: ++ev }); continue }
      if (op === 'bump') { world.env.bump(); continue }
      // 换提供者 (swap) 时等旧的卸完: rt.js 不让新提供者在旧的还没卸完时装上, Cordis 上这时装上的新提供者接不过服务。
      // 单独撤掉 (drop) 不等: 同组的下一个变化落在它卸载的中途
      if ((op === 'swap' || op === 'drop') && prov[key] != null) { world.dispose(prov[key]); prov[key] = null; dropped.add(key); if (op === 'swap') await world.settle() }
      if ((op === 'swap' || op === 'add') && prov[key] == null) { if (dropped.has(key)) await world.settle(); add(key) }
    }
    dropped.clear()
    await world.settle()
    rows.push(world.snap(w))
  }
  return { rows, teardown: async () => { world.dispose(w); for (const k in prov) if (prov[k] != null) world.dispose(prov[k]); await world.settle() } }
}

// rt.js 一边走过的事件 (覆盖)
const seenRt = { catch: 0, par: 0, spawn: 0, rewind: 0, resource: 0, ext: 0, react: 0, each: 0 }
const onStep = (id, msg) => {
  if (msg === 'catch') seenRt.catch++
  else if (/^par \d+$/.test(msg)) seenRt.par++
  else if (msg.startsWith('spawn ')) seenRt.spawn++
  else if (msg.startsWith('rewind ')) seenRt.rewind++
  else if (msg.startsWith('resource #')) seenRt.resource++
  else if (msg.startsWith('ext answered')) seenRt.ext++
}
// rt.js 一边每次比较时在场的: 活着的反应子 fiber 与 each 成员 (按快照数)
const seen = (m) => {
  const fs = [...m.fibers.values()].filter((f) => f.phase === 'active')
  if (fs.some((f) => f.plugin.name.includes('/on:'))) seenRt.react++
  if (fs.some((f) => f.plugin.name.includes('/each:'))) seenRt.each++
}
async function onRt(ops, groups, init) {
  const env = environment()
  const m = new rt.Manager({ keys: 'core', world: env.world })
  const W0 = () => [...m.fibers.values()].find((f) => f.plugin.name === 'W')
  const world = {
    I: rt.I, ops, env, install: (p) => m.install(p), installRoot: (p) => m.install(p), dispose: (id) => m.dispose(id),
    settle: async () => { await m.idle({ onStep }) }, emit: (e, v) => { m.emit(e, v) },
    snap: (w) => (seen(m), {
      a: sorted(m.bindings.get('a')?.C.map((c) => c.value) ?? []),
      e: INST.map((i) => sorted(m.bindings.get(i)?.C.map((c) => c.value?.value ?? c.value) ?? [])),
      failed: ops.nested ? null : m.fibers.get(w).error !== null, res: env.liveList(),
      ...(ops.data ? { data: m.dataOf(w)?.n ?? null } : {}),
    }),
  }
  const r = await drive(world, init, groups, ops)
  return { rows: r.rows, env }
}

async function onCordis(ops, groups, init) {
  const env = environment()
  const restoreWorld = ad.useWorld(env.world)
  const root = new Context()
  root.on('internal/error', () => {})
  const fibers = new Set()
  root.on(FIBER_EVENT, (f) => fibers.add(f))
  const { plug } = commits(root)
  const settle = async () => {
    for (let round = 0; round < 400; round++) {
      for (let i = 0; i < 4; i++) await turn()
      if ([...fibers].every((f) => !f.inertia && !['LOADING', 'UNLOADING'].includes(STATES[f.state]))) { await sleep(2); if ([...fibers].every((f) => !f.inertia)) return }
      await sleep(5)
    }
    throw new Error('Cordis did not settle')
  }
  const world = {
    I: ad.I, ops, env, install: (p) => root.plugin(ad.toCordis(p)), installRoot: (p) => plug(ad.toCordis(p)), dispose: (f) => f.dispose(), settle,
    emit: (e, v) => root.emit(e, v),
    snap: (w) => ({
      a: sorted(ad.contributions(root, 'a') ?? []),
      e: INST.map((i) => sorted((ad.contributions(root, i) ?? []).map((c) => c?.value ?? c))),
      failed: ops.nested ? null : ad.failureKind(w) !== null, res: env.liveList(),
      ...(ops.data ? { data: ops.nested ? null : w.config?.edslData?.n ?? 0 } : {}), // 嵌套时 W 不是条目的根, 数据声明不算数 (rt.js 同)
    }),
  }
  const { rows, teardown } = await drive(world, init, groups, ops)
  // 拆掉这一例的世界: 不拆的话, 某一例里没停下的重新加载会带进后面所有的例子
  await teardown()
  restoreWorld()
  stats.fibers = Math.max(stats.fibers, fibers.size)
  return { rows, env }
}
const stats = { fibers: 0 }

const show1 = (o) => (o.k === 'put' ? `put ${o.v}` : o.k === 'putv' ? `put ${o.base}+n` : o.k === 'failIf3' ? `fail if 3|n else put ${o.v}`
  : o.k === 'fail' ? 'fail' : o.k === 'spawn' ? `spawn C${o.v}` : o.k === 'par' ? `par(${o.branches.map(showSeq).join(' || ')})`
    : o.k === 'try' ? `try{${showSeq(o.body)}} catch{${showSeq(o.handler)}}` : o.k === 'res' ? `resource ${o.v}${o.async ? ' (async)' : ''}`
      : o.k === 'ext' ? `${o.watch ? 'observe' : 'ext'} ${o.x}` : o.k === 'on' ? `on ev {${showSeq(o.handler)}}` : o.k === 'each' ? `each inst {entry; ${showSeq(o.handler)}}`
        : o.k === 'pute' ? `put e ${o.base}+n` : o.k === 'provide' ? 'provide p' : o.k === 'data' ? 'data' : o.k === 'upd' ? `updateData n=${o.v}` : `${o.k} ${o.key}`)
const showSeq = (ops) => ops.map(show1).join('; ')
const show = (ops) => (ops.rewind ? '[rewind] ' : '') + (ops.provides ? '[provide p] ' : '') + (ops.data ? '[data] ' : '') + (ops.nested ? '[nested, local q] ' : '') + showSeq(ops)
const showG = (groups) => groups.map((g) => g.map(({ op, key }) => `${op} ${key}`).join(' & ')).join(', ')
const showI = (init) => [...REQ, ...OPT, ...INST].filter((k) => init[k]).join(' ') || '-'
// fork 线上 freer 程序交给 @cordisjs/freer (edsl/EDSL.md 第 33 节), 它在 par 区域上续得比 rt.js 细: 回卷之后留下的
// 最后一项落在 par 区域里时, rt.js 把整个区域撤掉 (keptBy 的 acc[0].par), 包留着它、从区域之后那条访问续上 (EDSL.md 27.3 第 2 条)。
// 两边续上以后结果相同, 不同只在停着等的时候。所以只在这一代、只对带 par 的程序, 一行里 Cordis 留下的 a 可以多于 rt.js
// (多重集包含 rt.js 的), 其余字段照样要相等; 放宽了的行数记在 relaxed, 输出里报
const hasPar = (ops) => ops.some((o) => o.k === 'par' || (o.k === 'try' && (hasPar(o.body) || hasPar(o.handler))))
const superset = (big, small) => { const m = [...big]; for (const x of small) { const i = m.indexOf(x); if (i < 0) return false; m.splice(i, 1) } return true }
let relaxed = 0
function relax(ops, b, a) {
  if (GEN !== 'fork-rc16' || !hasPar(ops)) return b
  return b.map((r, i) => {
    const q = a[i]
    if (!q || JSON.stringify(r) === JSON.stringify(q) || !superset(r.a, q.a)) return r
    if (JSON.stringify({ ...r, a: q.a }) !== JSON.stringify(q)) return r
    relaxed++
    return { ...r, a: q.a }
  })
}
let agree = 0, failedRuns = 0
const cover = { partial: 0, cleared: 0, redone: 0 }
const seenOut = { port: 0, consumer: 0, data: 0, local: 0 }
const counts = { rtAcq: 0, cAcq: 0, more: 0, fewer: 0 }
if (LINE === 'generic') {
  rejectsFreer(ad.toCordis, W(Object.assign([{ k: 'put', v: 1 }], { rewind: true }), ad.I, environment()))
  offKeys()
  out(`freer-diff (${GEN}): 通用线拒绝 freer 程序`)
  process.exit(0)
}
for (let i = 0; i < N; i++) {
  const ops = program(), groups = script(ops)
  const init = Object.fromEntries([...REQ, ...OPT, ...INST].map((k) => [k, rnd() < (REQ.includes(k) ? 0.8 : 0.5)]))
  const desc = `${show(ops)} | 初始在: ${showI(init)} | ${showG(groups)}`
  if (process.env.ONLY && Number(process.env.ONLY) !== i) continue // 只跑一例 (前面的例子照样生成, 种子对得上)
  if (process.env.TRACE) out(`case ${i}: ${desc}`)
  const ra = await onRt(ops, groups, init)
  const rb = await onCordis(ops, groups, init)
  const a = ra.rows, b = rb.rows
  // 次数: 资源的获取 (rt.js 与 Cordis 各多少); 适配层重做得多时 Cordis 多
  counts.rtAcq += ra.env.acquired; counts.cAcq += rb.env.acquired
  if (rb.env.acquired > ra.env.acquired) counts.more++
  if (rb.env.acquired < ra.env.acquired) counts.fewer++
  try {
    assert.deepStrictEqual(relax(ops, b, a), a)
  } catch (e) {
    out(`case ${i}: ${desc}`)
    out(`  rt.js : ${JSON.stringify(a)}`)
    out(`  Cordis: ${JSON.stringify(b)}`)
    process.exit(1)
  }
  agree++
  if (a.some((r) => r.failed)) failedRuns++
  // 结果里看得见的: 端口 e 上有值、消费者读到 p (5000+)、数据写过 (非 0)、读到私有的 q (77 结尾)
  for (const r of a) {
    if (r.e.some((x) => x.length > 0)) seenOut.port++
    if (r.a.some((x) => x >= 5000 && x < 6000)) seenOut.consumer++
    if (r.data) seenOut.data++
    if (r.a.some((x) => x % 100 === 77)) seenOut.local++
  }
  // 覆盖: 一步之间 a 变了但留下一部分 (局部回卷或停着), 整个清空, 整个重做 (新旧没有交集且都不空)
  for (let r = 1; r < a.length; r++) {
    const p = a[r - 1].a, q = a[r].a
    if (JSON.stringify(p) === JSON.stringify(q)) continue
    const common = q.filter((x) => p.includes(x)).length
    if (q.length === 0) cover.cleared++
    else if (common > 0) cover.partial++
    else if (p.length > 0) cover.redone++
  }
}
offKeys()
out(`freer-diff (${GEN}): ${agree}/${N} agree (${GEN === 'fork-rc16' ? `par 区域上包留得多的行 ${relaxed}; ` : ''}其中 ${failedRuns} 个经历过失败, 一例最多 ${stats.fibers} 个 fiber; 变化的步里留下一部分 ${cover.partial}、清空 ${cover.cleared}、整个换掉 ${cover.redone}; rt.js 一边 catch ${seenRt.catch} 次、par 交错 ${seenRt.par} 次、spawn ${seenRt.spawn} 次、回卷 ${seenRt.rewind} 次、资源获取 ${seenRt.resource} 次、外部回答 ${seenRt.ext} 次; 快照里有反应子 fiber 的 ${seenRt.react}、有 each 成员的 ${seenRt.each}、端口 e 有值的 ${seenOut.port}、消费者读到 p 的 ${seenOut.consumer}、数据写过的 ${seenOut.data}、读到私有 q 的 ${seenOut.local}; 资源获取 rt.js ${counts.rtAcq} 次、Cordis ${counts.cAcq} 次, Cordis 多的 ${counts.more} 例、少的 ${counts.fewer} 例)`)
process.exit(0)
