// 局部 catch 的对拍: 在 edsl/runtime/rt.js 上跑下面的组件库与脚本, 每走一步记一个事件和事件之后的快照, 交给 replay
// 在 ExtractCatch.v 抽取的可执行 CStep (theories/Ext/Catch.v) 上逐步对照.
// 用法: node run.mjs <最大脚本长度> [种子, 逗号分隔, 默认 o,1,2,3]   (o: 按编号调度, 数字: 随机调度的种子)
//
// 组件的程序写成 freer 形式, 带选择点 ['try', j, 主体, handler]: 节点 { op: I.try(handler 节点), next: () => 主体 },
// 主体走完是 { op: I.endTry(), next: () => 后续 }, handler 走完直接接后续.
//
// 输出 (replay 读):
//   case <id>/<种子>, comp <c> <deps> <provs> <body>, keys <ks>
//   ev <事件> | F <id>=<状态>[!] ... | B <k>=<owner>:<v>,<v> ...     (! 表示已 dispose)
//   状态: PENDING FAILED LOADING ACTIVE UNLOADING
//   事件: insert <id> <c> | refuse <c> | dispose <id> <0|1> | restart <id> <0|1>
//         begin | divert | leave | undo | unloaded | remove <id> | retire <id> <child>
//         step <id> done | step <id> fail | step <id> put <k> <v> | step <id> read <k> | step <id> provide <k>
//         step <id> spawn <child> <c>
//         catch <id> <j> | reset <id>   (rt 的 clear: 失败的 fiber 的视图变了, 清掉错误)
//   settled | stuck
//   end
//   body 的写法: 指令用 ; 分开, op.k.v read.k provide.k spawn.c fail, 选择点 try.j ; 主体 ; else ; handler ; end

import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { I, Manager } = require('../../edsl/runtime/rt.js')

// 组件库. 键 0、1 由 c0、c1 提供, 键 2 由 c8 提供 (c8 自己依赖 0), 键 3 由 c10, 键 4 由 c11.
// Catch.v 2026-12-27 起提供者、持有 spawn 项的、子 fiber 都接 (c8、c10–c13).
export const LIB = [
  { deps: [], provs: [0], body: [['provide', 0]] },
  { deps: [], provs: [1], body: [['provide', 1]] },
  // 主体失败, 撤掉 put 0 2, 留下 put 0 1, 走 handler
  { deps: [0], provs: [], body: [['op', 0, 1], ['try', 0, [['op', 0, 2], ['fail']], [['op', 0, 3]]], ['op', 0, 4]] },
  // 嵌套: 内层 handler 也失败, 由外层接住 (撤到外层的栈深)
  { deps: [0, 1], provs: [], body: [['try', 0, [['op', 1, 5], ['try', 1, [['op', 0, 6], ['fail']], [['fail']]]], [['op', 1, 7]]], ['op', 0, 8]] },
  // 失败在选择点之后: 选择点已经关了, 整个卸载
  { deps: [0], provs: [], body: [['try', 0, [['op', 0, 9]], [['op', 0, 10]]], ['fail']] },
  // 读: 主体读 1 再 put, handler 读 0 再 put
  { deps: [0, 1], provs: [], body: [['op', 0, 11], ['try', 0, [['read', 1], ['op', 1, 12], ['fail']], [['read', 0], ['op', 1, 13]]]] },
  // 栈深 0 处接住, handler 是空的
  { deps: [], provs: [], body: [['try', 0, [['fail']], []]] },
  // 两个先后的选择点, 第二个接住时留下第一个 handler 的 put
  { deps: [1], provs: [], body: [['try', 0, [['op', 1, 14], ['fail']], [['op', 1, 15]]], ['try', 1, [['op', 1, 16], ['fail']], [['op', 1, 17]]]] },
  // 提供者也接: 撤到选择点, 选择点之前的 provide 留着, 键 2 一直在 (提供者走完以前别人看不见它)
  { deps: [0], provs: [2], body: [['provide', 2], ['try', 0, [['op', 0, 18], ['fail']], [['op', 0, 19]]]] },
  { deps: [2], provs: [], body: [['op', 2, 20]] },
  // 在自己提供的键上 put: 主体的 put 撤掉, 选择点之前的留下
  { deps: [], provs: [3], body: [['provide', 3], ['op', 3, 21], ['try', 0, [['op', 3, 22], ['fail']], [['op', 3, 23]]]] },
  // provide 在主体里: 失败时撤掉, handler 再提供
  { deps: [0], provs: [4], body: [['try', 0, [['provide', 4], ['op', 0, 24], ['fail']], [['provide', 4]]]] },
  // spawn 过也接: 选择点之前 spawn 的子 fiber 留着, 主体里 spawn 的先处置
  { deps: [0], provs: [], body: [['spawn', 13], ['try', 0, [['spawn', 13], ['fail']], [['op', 0, 25]]]] },
  // 子 fiber 自己接
  { deps: [0], provs: [], body: [['try', 0, [['op', 0, 26], ['fail']], [['op', 0, 27]]]] },
]

// 脚本: 每个动作之后 settle. 动作是 insert c、dispose i、restart i (i 是第 i 次 insert).
// 先是长度至多 maxLen 的所有脚本; 再是先装好两个提供者 (c0、c1) 之后再走至多 maxLen 步的脚本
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

// RT_MUTANT 是对拍的自检 (README): 故意改坏 rt.js 的 catch, 对拍应当查出
const MUT = process.env.RT_MUTANT ?? ''

// freer 程序: 指令表与后续 (返回节点的函数) -> 节点. handler 节点上记下选择点的编号 j, 给 catch 事件用
const freer = (instr, k) => {
  const node = (i) => {
    if (i === instr.length) return k()
    const [kind, ...args] = instr[i]
    const rest = () => node(i + 1)
    if (kind === 'try') {
      const [j, b, h] = args
      const handler = freer(h, rest)
      const tagged = { ...handler, j }
      const end = () => ({ op: I.endTry(), next: rest })
      return { op: I.try(tagged), next: () => freer(b, end) }
    }
    const op = kind === 'op' ? I.put(`${args[0]}`, args[1])
      : kind === 'read' ? I.read(`${args[0]}`)
      : kind === 'provide' ? I.provide(`${args[0]}`, {})
      : kind === 'spawn' ? I.spawn(DEFS[args[0]])
      : kind === 'fail' ? I.fail('caught?')
      : null
    return { op, next: rest }
  }
  return node(0)
}
const DONE = () => ({ done: true })
let DEFS = [] // 这次运行的插件定义 (spawn 用)

const out = []
function runCase(tc, seed) {
  const m = new Manager({ keys: 'core', schedule: process.env.RT_SCHEDULE ?? 'patient' })
  if (MUT === 'no-undo') {
    // 一失败就转去 handler, 不撤主体做过的项
    const orig = m._run.bind(m)
    m._run = (f) => { const r = orig(f); if (f.catching) f.catching.depth = f.acc.length; return r }
  }
  if (MUT === 'wrong-depth') {
    // 记的栈深多一项: 主体的第一项留下了
    const orig = m._ctl.bind(m)
    m._ctl = (f) => { const c = orig(f); return (ins) => { c(ins); if (ins.op === 'try') f.frames.at(-1).depth += 1 } }
  }
  if (MUT === 'keep-child') {
    // 撤到选择点时不处置主体 spawn 的子 fiber, 只把 spawn 项丢掉
    const orig = m._undo.bind(m)
    m._undo = (f) => { if (f.catching && f.acc[0]?.kind === 'spawn') { f.acc.shift(); return 'undo spawn' } return orig(f) }
  }
  const rnd = seed === null ? null : mulberry32(seed)
  const lines = []
  const seen = []
  const inserted = []
  const keys = [...new Set(LIB.flatMap(c => [...c.deps, ...c.provs]))].sort((a, b) => a - b)
  const defs = LIB.map((comp, c) => ({
    name: `c${c}`, c, inject: comp.deps.map(String), optional: [], provide: comp.provs.map(String),
    freer: true, body: () => freer(comp.body, DONE),
  }))
  DEFS = defs

  function snapshot() {
    const f = seen.map(id => {
      const g = m.fibers.get(id)
      if (!g) return `${id}=DISPOSED`
      const st = g.phase === 'inactive' ? (g.error ? 'FAILED' : 'PENDING') : g.phase.toUpperCase()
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
    if (['begin', 'divert', 'leave', 'unloaded', 'remove'].includes(msg)) return `${msg} ${id}`
    if (msg === 'clear') return `reset ${id}`
    if (msg === 'catch') return `catch ${id} ${m.fibers.get(id).gen.at().j}`
    if (msg === 'active') return `step ${id} done`
    if (msg.startsWith('fail: ')) return `step ${id} fail`
    if (msg.startsWith('undo ')) return `undo ${id}`
    if ((r = /^retire #(\d+)$/.exec(msg))) return `retire ${id} ${r[1]}`
    if ((r = /^read (\S+)$/.exec(msg))) return `step ${id} read ${r[1]}`
    if (/^put /.test(msg)) {
      const u = m.fibers.get(id).acc[0]
      return `step ${id} put ${u.key} ${m.bindings.get(u.key).C.at(-1).value}`
    }
    if ((r = /^provide (.+)@\d+$/.exec(msg))) return `step ${id} provide ${r[1]}`
    if ((r = /^spawn c(\d+)#(\d+)$/.exec(msg))) { seen.push(Number(r[2])); return `step ${id} spawn ${r[2]} ${r[1]}` }
    throw new Error(`unknown rt message ${msg}`)
  }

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
      if (!moved && ![...m.fibers.values()].some(f => f.phase === 'loading' || f.phase === 'unloading'))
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

  const ser = (body) => body.map(i => i[0] === 'try'
    ? [`try.${i[1]}`, ser(i[2]), 'else', ser(i[3]), 'end'].filter(x => x !== '').join(';')
    : i.join('.')).join(';')
  const comps = LIB.map((comp, c) =>
    `comp ${c} ${comp.deps.join(',') || '-'} ${comp.provs.join(',') || '-'} ${ser(comp.body) || '-'}`)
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
