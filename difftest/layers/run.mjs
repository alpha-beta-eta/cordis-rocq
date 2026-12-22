// 分层的对拍 (JS 一侧, docs/extensions/LAYERS.md stage L3): 随机的插件与随机调度在 edsl/runtime/rt.js 上运行, 宿主是 lab
// (knob 值层, greet 包装层, mix 组合层). 每走一步记下累加器里存活的层, 以及所有者写到真实对象上的值, 交给 replay.ml 在
// ExtractLayer.v 抽取的 eff_val、lparties、eff_wrap 上核对 (所有者的不变式: 真实对象等于存活层的 eff).
// 同一个调度下, 每个插件还以覆盖式写法 (资源: acquire 记旧值再写, release 写回旧值) 写一个普通变量, 落定时检查
// 它是否等于某个存活写者的值 (没有存活写者时是 base); 覆盖式的错误终态个数写到 stderr.
// 用法: node run.mjs [运行次数, 默认 2000] [种子, 默认 1]
//
// 实例与 ExtractLayer.v 对齐: 标记 p0..p5 -> 0..5, 目标 knob -> 0, greet -> 1; 值层的值 a b c -> 0 1 2, base -> 99;
// 包装层的标签是全局唯一的编号, 包装写成 (next, x) => `${id}(${next(x)})`.
// 组合层 mix -> 2: 层的值 v = 5 * 编号 + 角色, 角色与 ExtractLayer.v 的 lrole 相同 (0 观察, 1 参数变成 2a + v (不可交换, 才看得出次序), 2 认领 a mod 3 = v mod 3
// 并返回 [v, a], 3 结果前面加 v, 4 环绕观察); base 返回 ["base", a], "base" 记作 99. 每步对 a = 0..5 各调一次.
// 对象目标 obj (课题 F): 一次 put 落到 greet 与 mix 中的一个或两个上; 快照里按 rt.js 层项的 members 展开成各成员上的层.
// 相对声明 (课题 B): greet 与 mix 的层值都是 5 * (10 * 插件 + j) + 角色 (greet 的角色位是 0); v / 5 是 3 的倍数的层声明
// outside: [插件 (插件号 + 1) mod 3] (插件 0、1、2 可以成环), 与 ExtractLayer.v 的 louter 相同. 每步核对是否打破了环 (c=greet,mix).
// 外部写入 (课题 C): dial (目标 3) 是值层, 外部写入成为 base; 随机插入外人对 lab.state.dial 的赋值, 记下最新的一次 (b),
// 每步核对 dial 的真实值 (d) 等于存活层以 b 为 base 的 eff_val.
// 并列 (课题 A): 所有者报告的 greet 与 mix 的并列各方, 记作 t:p:s, 与 Layer.v 的 wparties、cparties 比较.
// 输出: case <i> | S k=<n> g=<id,...|-> p=<t:p:s:v,...|-> m=<r0/r1/.../r5> t=<t:p:s,...|-> u=<t:p:s,...|-> d=<n> b=<n> c=<0|1>,<0|1> L=<t:n:p:s:v,...|-> | end

import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { Manager, I } = require('../../edsl/runtime/rt.js')
const layers = require('../../edsl/runtime/layers.js')
const { state } = require('../../edsl/runtime/lab.js')

const N = Number(process.argv[2] ?? 2000)
let seed = Number(process.argv[3] ?? 1)
const rnd = () => {
  seed |= 0; seed = (seed + 0x6d2b79f5) | 0
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed)
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296
}
const pick = (n) => Math.floor(rnd() * n)
const VAL = { a: 0, b: 1, c: 2, base: 99 }
const out = []
const labels = new WeakMap() // 包装函数 -> 标签
const mixV = new WeakMap()   // 组合层的 put 值 -> v
const NAME = { knob: 0, greet: 1, mix: 2, dial: 3 }
let extBase = 'base' // 最近一次外部写入 (没有时是初值)
const outsideOf = (v) => (Math.floor(v / 5) % 3 === 0 ? { outside: [`p${(Math.floor(v / 50) + 1) % 3}`] } : {})
function mixLayer(v, prio) {
  switch (v % 5) {
    case 0: return { observe: () => {}, prio, ...outsideOf(v) }
    case 1: return { args: (a) => [2 * a + v], prio, ...outsideOf(v) }
    case 2: return { claim: (a) => a % 3 === v % 3, run: (a) => [v, a], prio, ...outsideOf(v) }
    case 3: return { result: (r) => [v, ...r], prio, ...outsideOf(v) }
    default: return { around: (go) => go(), prio, ...outsideOf(v) }
  }
}
let steps = 0, storeWrong = 0, storeRuns = 0

const store = { x: 'base' }
const storeMod = {
  acquire(v) { const old = store.x; store.x = v; return { old, v } },
  release(h) { store.x = h.old },
}

function snapshot(m) {
  const live = []
  for (const f of m.fibers.values())
    for (const u of f.acc) {
      if (u.kind !== 'layer') continue
      if (u.info.key !== 'obj') { live.push(u.info); continue }
      for (const mb of u.info.members) live.push({ key: mb.key, tag: u.info.tag, prio: mb.prio, seq: mb.seq, value: u.info.value.methods[mb.key] })
    }
  const lv = (l) => (l.key === 'knob' || l.key === 'dial' ? VAL[l.value.set] : l.key === 'greet' ? labels.get(l.value.wrap) : mixV.get(l.value))
  const L = live.map((l) => `${l.tag.slice(1)}:${NAME[l.key]}:${l.prio}:${l.seq}:${lv(l)}`)
  const mres = [0, 1, 2, 3, 4, 5].map((a) => state.mix(a).map((x) => (x === 'base' ? 99 : x)).join(','))
  const g = [...state.greet('').matchAll(/(\d+)\(/g)].map((x) => x[1])
  const st = layers.layerState('lab', 'knob')
  const p = st ? st.parties.map((q) => `${q.tag.slice(1)}:${q.prio}:${q.seq}:${VAL[q.set]}`) : []
  const broke = (name) => ((layers.layerState('lab', name)?.cycle ?? []).length ? 1 : 0)
  const tie = (name) => (layers.layerState('lab', name)?.ties ?? []).map((q) => `${q.tag.slice(1)}:${q.prio}:${q.seq}`).join(',') || '-'
  out.push(`S k=${VAL[state.knob]} g=${g.join(',') || '-'} p=${p.join(',') || '-'} m=${mres.join('/')} t=${tie('greet')} u=${tie('mix')} d=${VAL[state.dial]} b=${VAL[extBase]} c=${broke('greet')},${broke('mix')} L=${L.join(',') || '-'}`)
  steps++
}

for (let run = 0; run < N; run++) {
  out.push(`case ${run}`)
  const K = 2 + pick(4)
  const plugins = []
  for (let i = 0; i < K; i++) {
    const ops = []
    for (let j = 0, n = 1 + pick(3); j < n; j++) {
      const c = pick(5)
      if (c === 4) ops.push({ key: 'dial', set: 'abc'[pick(3)], prio: pick(3) })
      else if (c === 3) {
        const o = { key: 'obj', prio: pick(3) }
        if (pick(2) === 0) o.id = 5 * (i * 10 + j)
        if (o.id === undefined || pick(2) === 0) o.v = 5 * (i * 10 + j) + pick(5)
        ops.push(o)
      } else if (c === 0) ops.push({ key: 'knob', set: 'abc'[pick(3)], prio: pick(3) })
      else if (c === 1) ops.push({ key: 'greet', id: 5 * (i * 10 + j), prio: pick(3) })
      else ops.push({ key: 'mix', v: 5 * (i * 10 + j) + pick(5), prio: pick(3) })
    }
    const fails = pick(7) === 0
    plugins.push({
      name: `p${i}`, host: 'lab', inject: ['knob', 'greet', 'mix', 'obj', 'dial'], local: [], optional: [], provide: [], exports: {},
      *body() {
        for (const o of ops) {
          if (o.key === 'dial') {
            yield I.put('dial', { set: o.set, prio: o.prio })
          } else if (o.key === 'knob') {
            yield I.put('knob', { set: o.set, prio: o.prio })
            yield I.resource(storeMod, [o.set])
          } else if (o.key === 'obj') {
            const methods = {}
            if (o.id !== undefined) {
              const id = o.id
              const wrap = (next, x) => `${id}(${next(x)})`
              labels.set(wrap, id)
              methods.greet = { wrap, ...outsideOf(id) }
            }
            if (o.v !== undefined) {
              const { prio: _, ...val } = mixLayer(o.v, 0)
              mixV.set(val, o.v)
              methods.mix = val
            }
            yield I.put('obj', { methods, prio: o.prio })
          } else if (o.key === 'mix') {
            const val = mixLayer(o.v, o.prio)
            mixV.set(val, o.v)
            yield I.put('mix', val)
          } else {
            const id = o.id
            const wrap = (next, x) => `${id}(${next(x)})`
            labels.set(wrap, id)
            yield I.put('greet', { wrap, prio: o.prio, ...outsideOf(id) })
          }
        }
        if (fails) yield I.fail('planned')
      },
    })
  }
  const m = new Manager()
  const ids = new Map()
  for (let op = 0; op < 60; op++) {
    const c = pick(10)
    const p = plugins[pick(K)]
    if (c === 0) { if (!ids.has(p.name)) { try { ids.set(p.name, m.install(p)) } catch (_) {} } }
    else if (c === 1) { const id = ids.get(p.name); if (id !== undefined) { m.dispose(id); ids.delete(p.name) } }
    else if (c === 2) { const id = ids.get(p.name); if (id !== undefined) m.restart(id) }
    else if (c === 3) { const id = ids.get(p.name); if (id !== undefined) m.reset(id) }
    else if (c === 4 && pick(2) === 0) { extBase = 'abc'[pick(3)]; state.dial = extBase; snapshot(m) } // 外人写 dial
    else {
      const fs = [...m.fibers.keys()]
      if (fs.length && m.step(fs[pick(fs.length)])) snapshot(m)
    }
  }
  for (const p of plugins) if (!ids.has(p.name) && pick(2) === 0) { try { ids.set(p.name, m.install(p)) } catch (_) {} }
  while (true) {
    const fs = [...m.fibers.keys()].sort(() => rnd() - 0.5)
    let moved = false
    for (const id of fs) if (m.step(id)) { snapshot(m); moved = true; break }
    if (!moved) break
  }
  // 覆盖式写法的终态: 应当是某个存活写者写的值, 没有存活写者时是 base
  const held = []
  for (const f of m.fibers.values()) for (const u of f.acc) if (u.kind === 'resource' && u.mod === storeMod) held.push(u.handle.v)
  storeRuns++
  if (held.length === 0 ? store.x !== 'base' : !held.includes(store.x)) storeWrong++
  for (const id of [...m.fibers.keys()]) m.dispose(id)
  m.settle()
  if (state.dial !== extBase || layers.layerState('lab', 'dial')?.installed) throw new Error(`run ${run}: dial not back to the last external write`)
  state.dial = 'base'; extBase = 'base'
  if (state.knob !== 'base' || layers.layerState('lab', 'knob')?.installed || layers.layerState('lab', 'greet')?.installed || layers.layerState('lab', 'mix')?.installed)
    throw new Error(`run ${run}: owner not back to base`)
  store.x = 'base'
  out.push('end')
  if (out.length > 100000) { process.stdout.write(out.join('\n') + '\n'); out.length = 0 }
}
process.stdout.write(out.join('\n') + '\n')
process.stderr.write(`runs ${N}, snapshots ${steps}; overwrite: wrong final value in ${storeWrong} of ${storeRuns} runs\n`)
