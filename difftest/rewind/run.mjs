// 局部回卷的对拍: 在 edsl/runtime/rt.js 上跑下面的组件库与脚本, 每走一步记一个事件和事件之后的快照, 交给 replay
// 在 ExtractRewind.v 抽取的可执行 EStep (theories/Ext/Rewind.v) 上逐步对照.
// 用法: node run.mjs <最大脚本长度> [种子, 逗号分隔, 默认 o,1,2,3]   (o: 按编号调度, 数字: 随机调度的种子)
//
// 组件的程序写成 freer 形式 (rt.js 的 freerGen): 节点 { op, next }, 回卷之后从撤销栈里记下的节点继续.
// 标了 rewind 的组件在 rt.js 里能局部回卷 (根 fiber; 提供的、spawn 过的也能, Rewind.v 2026-12-27 起), 其余照常卸载.
//
// 输出 (replay 读):
//   case <id>/<种子>, comp <c> <deps> <provs> <body> <rewind 0|1>, keys <ks>
//   ev <事件> | F <id>=<状态>[!] ... | B <k>=<owner>:<v>,<v> ...     (! 表示已 dispose)
//   状态: PENDING FAILED LOADING ACTIVE UNLOADING, 回卷中的另有 REWINDING (PRew) WAITING (PWait) GIVING (PGive)
//   事件: insert <id> <c> | refuse <c> | dispose <id> <0|1> | restart <id> <0|1>
//         begin | divert | leave | undo | unloaded | remove <id> | retire <id> <child>
//         step <id> done | step <id> put <k> <v> | step <id> read <k> | step <id> provide <k> | step <id> spawn <child>
//         rewind <id> <ks> <divert|leave> | done <id> | resume <id> | give <id> | deeper <id> <ks>
//   settled | stuck
//   end

import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { I, Manager } = require('../../edsl/runtime/rt.js')

// 组件库. 键 0、1 由 c0、c1 提供, 键 2 由 c4 提供 (c4 自己依赖 0).
// c2、c3、c5、c8 能回卷: 依赖两个键, 按不同的次序在上面 put; c6 先 spawn c7 再在 1 上 put, 1 换了就撤空:
// spawn 项不留, 先处置子 fiber (es_retire)、等它移除再撤 (Rewind.v 2026-12-27 起, 原来不能回卷).
export const LIB = [
  { deps: [], provs: [0], body: [['provide', 0]] },
  { deps: [], provs: [1], body: [['provide', 1]] },
  { deps: [0, 1], provs: [], body: [['op', 0, 1], ['op', 1, 2]], rewind: true },
  { deps: [0, 1], provs: [], body: [['op', 1, 3], ['op', 0, 4]], rewind: true },
  { deps: [0], provs: [2], body: [['provide', 2], ['op', 0, 5]] },
  { deps: [2, 1], provs: [], body: [['op', 1, 6], ['op', 2, 7]], rewind: true },
  { deps: [1], provs: [], body: [['spawn', 7], ['op', 1, 8]], rewind: true },
  { deps: [0], provs: [], body: [['op', 0, 9]] },
  { deps: [0, 1], provs: [], body: [['op', 1, 10], ['op', 1, 11], ['op', 0, 12]], rewind: true },
  // 读 (rt.js 的 freer 插件的读入栈, 逆是恒等): c9 读 0 之后在 1 上 put, 0 换了就要撤过这个 put 与读;
  // c10 在 0 上 put、读 1、再在 0 上 put, 1 换了就撤到第一个 put, 从读 1 处续上
  { deps: [0, 1], provs: [], body: [['read', 0], ['op', 1, 13]], rewind: true },
  { deps: [0, 1], provs: [], body: [['op', 0, 14], ['read', 1], ['op', 0, 15]], rewind: true },
  // 提供的回卷组件 (Rewind.v e5dd5ee: es_rewind 问 TotF, Kept 不留提供项): c11 在 1 上 put、读 0、提供 3、再在 1 上 put,
  // 0 换了就撤到第一个 put, 提供项要等依赖者 c12 卸载 (守卫 held); c13 先提供 4 再在 0 上 put, 0 换了就撤空, 从头提供
  { deps: [0, 1], provs: [3], body: [['op', 1, 16], ['read', 0], ['provide', 3], ['op', 1, 17]], rewind: true },
  { deps: [3, 1], provs: [], body: [['op', 1, 18]] },
  { deps: [0, 1], provs: [4], body: [['provide', 4], ['op', 0, 19]], rewind: true },
  // spawn 过的回卷组件 (es_retire): c14 在 1 上 put、读 0、spawn c7、再在 1 上 put; 0 换了就撤到第一个 put,
  // 途中处置子 fiber c7 (它也依赖 0, 自己也在卸载)、等它移除才撤 spawn 项
  { deps: [0, 1], provs: [], body: [['op', 1, 20], ['read', 0], ['spawn', 7], ['op', 1, 21]], rewind: true },
]

// 脚本: 每个动作之后 settle. 动作是 insert c、dispose i、restart i (i 是第 i 次 insert).
// 先是长度至多 maxLen 的所有脚本; 再是先装好两个提供者 (c0、c1) 之后再走至多 maxLen 步的脚本,
// 这样等待中的 fiber 被 restart、dispose、留下的键变了 (es_give、es_deeper) 也在可及的长度之内
export function* cases(maxLen) {
  let id = 0
  const pre = [{ op: 'insert', c: 0 }, { op: 'insert', c: 1 }]
  function* go(script, ins, lim = maxLen) {
    if (script.length > 0) yield { id: id++, script }
    if (script.length === lim) return
    for (let c = 0; c < LIB.length; c++) yield* go([...script, { op: 'insert', c }], ins + 1, lim)
    for (let i = 0; i < ins; i++) {
      yield* go([...script, { op: 'dispose', i }], ins, lim)
      yield* go([...script, { op: 'restart', i }], ins, lim)
    }
  }
  yield* go([], 0)
  yield* go(pre, 2, pre.length + maxLen)
}

function mulberry32(seed) {
  return function () {
    seed |= 0; seed = (seed + 0x6d2b79f5) | 0
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

// freer 程序: 指令表 -> 节点. 输出不用 (put、provide、spawn 的输出都是 undefined)
// RT_MUTANT 是对拍的自检 (README): 故意改坏 rt.js 的回卷, 对拍应当查出
const MUT = process.env.RT_MUTANT ?? ''
const freer = (instr, defs) => {
  const node = (j) => {
    if (j === instr.length) return { done: true }
    const [kind, ...args] = instr[j]
    const op = kind === 'op' ? I.put(`${args[0]}`, args[1])
      : kind === 'read' ? I.read(`${args[0]}`)
      : kind === 'provide' ? I.provide(`${args[0]}`, {})
      : kind === 'spawn' ? I.spawn(defs[args[0]])
      : null
    return { op, next: () => node(j + 1) }
  }
  return node(0)
}

const out = []
function runCase(tc, seed) {
  const m = new Manager({ keys: 'core', schedule: process.env.RT_SCHEDULE ?? 'patient' })
  if (MUT === 'restart-body') {
    // 回卷之后不从记下的节点继续, 而是从头再跑 (留下的 put 再做一遍): 生成器做得到的也就是这样
    const orig = m._resumeFrom.bind(m)
    m._resumeFrom = (f, ...a) => {
      if (f.acc.length > 0) f.acc[0] = { ...f.acc[0], at: { next: () => f.plugin.body() } }
      return orig(f, ...a)
    }
  }
  if (MUT === 'no-read-stack') {
    // 读不入栈 (生成器插件的做法): 按换掉的键上读到的值做的 put 会被当成留下的效应
    const orig = m._run1.bind(m)
    m._run1 = (f) => { const r = orig(f); if (f.acc[0]?.kind === 'read') f.acc.shift(); return r }
  }
  if (MUT === 'no-kept') {
    // 不等撤到只剩留下的键: 一回卷就当撤完了 (Kept 不成立时也 done)
    const orig = m.step.bind(m)
    m.step = (id, o) => { const f = m.fibers.get(id); if (f?.rew) f.rew.ks = []; return orig(id, o) }
  }
  if (MUT === 'resume-early') {
    // 等着的 fiber 不看去掉的键回没回来就继续
    m._waitStep = function (f) { f.view = this.target(f) ?? f.view; f.wait = null; return 'resume' }
  }
  if (MUT === 'no-held') {
    // 回卷中的 fiber 不看守卫 held: 依赖者还解析着它的提供时就撤 (提供项与它之上的项)
    const orig = m._undo.bind(m)
    m._undo = (f) => {
      if (!f.rew) return orig(f)
      const rb = m.resolvedBy; m.resolvedBy = () => false
      try { return orig(f) } finally { m.resolvedBy = rb }
    }
  }
  if (MUT === 'no-retire') {
    // 回卷中撤 spawn 项时不处置子 fiber、不等它移除, 只丢掉这一项 (演算的 LUndo 要子 fiber 已不在)
    const orig = m._undo.bind(m)
    m._undo = (f) => {
      if (!f.rew || f.acc[0]?.kind !== 'spawn' || !m.fibers.has(f.acc[0].child)) return orig(f)
      f.acc.shift(); return 'undo spawn'
    }
  }
  const rnd = seed === null ? null : mulberry32(seed)
  const lines = []
  const seen = []
  const inserted = []
  const keys = [...new Set(LIB.flatMap(c => [...c.deps, ...c.provs]))].sort((a, b) => a - b)
  const defs = []
  LIB.forEach((comp, c) => {
    defs.push({
      name: `c${c}`, c, inject: comp.deps.map(String), optional: [], provide: comp.provs.map(String),
      freer: true, rewind: !!comp.rewind, body: () => freer(comp.body, defs),
    })
  })

  function snapshot() {
    const f = seen.map(id => {
      const g = m.fibers.get(id)
      if (!g) return `${id}=DISPOSED`
      const st = g.rew ? 'REWINDING' : g.wait ? 'WAITING' : g.give ? 'GIVING'
        : g.phase === 'inactive' ? (g.error ? 'FAILED' : 'PENDING') : g.phase.toUpperCase()
      return `${id}=${st}${g.disposed ? '!' : ''}`
    })
    const b = keys.filter(k => m.bindings.has(`${k}`)).map(k => {
      const bd = m.bindings.get(`${k}`)
      const vs = bd.C.map(c => c.value).sort((x, y) => x - y)
      return `${k}=${bd.owner}:${vs.join(',') || '.'}`
    })
    return `| F ${f.join(' ')} | B ${b.join(' ')}`
  }
  const log = (ev) => lines.push(`ev ${ev} ${snapshot()}`)

  function act(a) {
    if (a.op === 'insert') {
      let id = null
      try { id = m.install(defs[a.c]) } catch (_) { lines.push(`ev refuse ${a.c} ${snapshot()}`) }
      inserted.push(id)
      if (id !== null) { seen.push(id); log(`insert ${id} ${a.c}`) }
      return
    }
    const id = inserted[a.i]
    if (id === null || id === undefined) return
    const f = m.fibers.get(id)
    if (a.op === 'dispose') { m.dispose(id); log(`dispose ${id} ${f ? 1 : 0}`) }
    else { const ok = m.restart(id); log(`restart ${id} ${ok ? 1 : 0}`) }
  }

  function describe(id, msg) {
    let r
    if (['begin', 'divert', 'leave', 'unloaded', 'remove', 'done', 'resume'].includes(msg)) return `${msg} ${id}`
    if (msg === 'give divert') return `give ${id}`
    if (msg === 'active') return `step ${id} done`
    if (msg.startsWith('undo ')) return `undo ${id}`
    if ((r = /^rewind (\S+) (divert|leave)$/.exec(msg))) return `rewind ${id} ${r[1]} ${r[2]}`
    if ((r = /^deeper (\S+)$/.exec(msg))) return `deeper ${id} ${r[1]}`
    if ((r = /^retire #(\d+)$/.exec(msg))) return `retire ${id} ${r[1]}`
    if ((r = /^read (\S+)$/.exec(msg))) return `step ${id} read ${r[1]}`
    if (/^put /.test(msg)) {
      const u = m.fibers.get(id).acc[0]
      return `step ${id} put ${u.key} ${m.bindings.get(u.key).C.at(-1).value}`
    }
    if ((r = /^provide (.+)@\d+$/.exec(msg))) return `step ${id} provide ${r[1]}`
    if ((r = /^spawn c\d+#(\d+)$/.exec(msg))) { seen.push(Number(r[1])); return `step ${id} spawn ${r[1]}` }
    throw new Error(`unknown rt message ${msg}`)
  }

  // rt.settle 的调度 (耐心: 先走开始以外的步, 都走不动且没有 fiber 在加载或卸载时才开始; 等着的 fiber 不算在加载)
  function settle() {
    for (let n = 0; n < 5000; n++) {
      const ids = [...m.fibers.keys()].sort((a, b) => a - b)
      if (rnd) {
        for (let i = ids.length - 1; i > 0; i--) {
          const j = Math.floor(rnd() * (i + 1)); [ids[i], ids[j]] = [ids[j], ids[i]]
        }
      }
      const pass = (begin) => {
        for (const id of ids) {
          if (!m.fibers.get(id)) continue
          const msg = m.step(id, { begin })
          if (msg) { log(describe(id, msg)); return true }
        }
        return false
      }
      let moved = pass(false)
      if (!moved && ![...m.fibers.values()].some(f => (f.phase === 'loading' && !f.wait) || f.phase === 'unloading'))
        moved = pass(true)
      if (!moved) { lines.push('settled'); return true }
    }
    lines.push('stuck')
    return false
  }

  for (const a of tc.script) {
    act(a)
    if (!settle()) break
  }

  const ser = (body) => body.map(i => i.join('.')).join(';') || '-'
  const comps = LIB.map((comp, c) =>
    `comp ${c} ${comp.deps.join(',') || '-'} ${comp.provs.join(',') || '-'} ${ser(comp.body)} ${comp.rewind ? 1 : 0}`)
  out.push(`case ${tc.id}/${seed ?? 'o'}`, ...comps, `keys ${keys.join(',')}`, ...lines, 'end')
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const maxLen = Number(process.argv[2] ?? 3)
  const seeds = (process.argv[3] ?? 'o,1,2,3').split(',').map(s => (s === 'o' ? null : Number(s)))
  for (const tc of cases(maxLen)) {
    for (const seed of seeds) runCase(tc, seed)
    if (out.length > 50000) { process.stdout.write(out.join('\n') + '\n'); out.length = 0 }
  }
  process.stdout.write(out.join('\n') + '\n')
}
