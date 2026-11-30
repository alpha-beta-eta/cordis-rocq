// 在 edsl/runtime/rt.js 的键卫生模式上跑 gen.mjs 的用例 (KEYSEXT_LIB=optional | intersect), 每走一步记一个事件和
// 事件之后的快照, 交给 replay 在 KeysOptional.v 的 kostep 或 KeysIntersect.v 的 kistep 上逐步对照.
// 用法: KEYSEXT_LIB=... node run.mjs <最大脚本长度> [种子, 逗号分隔, 默认 o,1,2,3]
//
// 与 ../keys/run.mjs 的差别:
//   - optional: 组件声明 optional; 程序先 readOpt 可选名, 按在不在场选 body 或 bodyP. readOpt 不是演算的一步,
//     记成 `read <id> <0|1>`, replay 核对它与演算 begin 时选定的在场集合一致;
//   - intersect: 组件的程序先 on('ev', 处理器, { name: 'a', of: 载荷.agent }), 处理器族照组件库展开; on 也不是演算的
//     一步, 记成 `noop <id>`. emit e 之后, 每个新建的反应子 fiber 记一行 `react <父> <子> <i> <e>`, 即一次 K-React;
//   - 名字 10 + e 在 rt.js 里写成 `a#e`.
//
// 输出 (replay 读):
//   mode optional|intersect
//   case <id>/<种子>, comp <c> <deps> <opt> <privs> <exports> <body> <bodyP> <handlers> <inst>, keys <名字>
//   ev <事件> | F <id>=<状态>[!] ... | B <键>=<owner>:<v>,<v> ...
//   事件: 同 ../keys/run.mjs, 外加 read <id> <0|1>、noop <id>、react <父> <子> <i> <e>
//   settled | stuck
//   end

import { createRequire } from 'node:module'
import { LIB, KEYS, MODE, cases } from './gen.mjs'

const require = createRequire(import.meta.url)
const { I, Manager } = require('../../edsl/runtime/rt.js')

const maxLen = Number(process.argv[2] ?? 3)
const seeds = (process.argv[3] ?? 'o,1,2,3').split(',').map(s => (s === 'o' ? null : Number(s)))
const STATE = { loading: 'LOADING', active: 'ACTIVE', unloading: 'UNLOADING' }
const nm = (y) => (y >= 10 ? `a#${y - 10}` : `${y}`)
const out = [`mode ${MODE}`]

function mulberry32(seed) {
  return function () {
    seed |= 0; seed = (seed + 0x6d2b79f5) | 0
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

// 指令序列 -> 生成器里的 yield
function* instrs(defs, list, st, base = 0) {
  for (let j = 0; j < list.length; j++) {
    const [kind, ...args] = list[j]
    st.next = base + j + 1
    if (kind === 'op') yield I.put(nm(args[0]), args[1])
    else if (kind === 'provide') yield I.provide(nm(args[0]), {})
    else if (kind === 'spawn') yield I.spawn(defs[args[0]])
  }
  st.next = base + list.length + 1
}

function runCase(tc, seed) {
  const m = new Manager()
  const rnd = seed === null ? null : mulberry32(seed)
  const lines = []
  const seen = []
  const inserted = []
  const armed = tc.script.filter(a => a.at)
  const fired = new Set()

  function snapshot() {
    const f = seen.map(id => {
      const g = m.fibers.get(id)
      if (!g) return `${id}=DISPOSED`
      const st = g.phase === 'inactive' ? (g.error ? 'FAILED' : 'PENDING') : STATE[g.phase]
      return `${id}=${st}${g.disposed ? '!' : ''}`
    })
    const b = [...m.bindings.keys()].sort().map(key => {
      const bd = m.bindings.get(key)
      const vs = bd.C.map(c => c.value).sort((x, y) => x - y)
      return `${key}=${bd.owner}:${vs.join(',') || '.'}`
    })
    return `| F ${f.join(' ')} | B ${b.join(' ')}`
  }
  const log = (ev) => lines.push(`ev ${ev} ${snapshot()}`)

  const defs = []
  LIB.forEach((comp, c) => {
    const exportNames = Object.keys(comp.exports).map(Number)
    defs.push({
      name: `c${c}`, c,
      inject: comp.deps.filter(([t]) => t === 'g').map(([, k]) => nm(k)),
      local: comp.deps.filter(([t]) => t === 'l').map(([, k]) => nm(k)),
      optional: (comp.opt ?? []).map(nm),
      provide: [...comp.privs, ...exportNames].map(nm),
      exports: Object.fromEntries(Object.entries(comp.exports).map(([k, p]) => [nm(Number(k)), p])),
      body: () => {
        const st = { next: 0 }
        const g = (function* () {
          for (const off of comp.handlers ?? []) {
            yield I.on('ev', function* (a) { yield* instrs(defs, LIB[off + a.agent].body, { next: 0 }) },
              { name: 'a', of: (a) => a.agent, ports: [] })
          }
          let list = comp.body
          if ((comp.opt ?? []).length) {
            const v = yield I.readOpt(nm(comp.opt[0]))
            if (v !== null) list = comp.bodyP
          }
          yield* instrs(defs, list, st)
        })()
        g.st = st
        return g
      },
    })
  })

  function act(a) {
    if (a.op === 'insert') {
      let id = null
      try { id = m.install(defs[a.c], { instance: String(LIB[a.c].inst) }) } catch (_) { lines.push(`ev refuse ${a.c} ${snapshot()}`) }
      inserted.push(id)
      if (id !== null) { seen.push(id); log(`insert ${id} ${a.c}`) }
    } else if (a.op === 'emit') {
      const before = m.next
      m.emit('ev', { agent: a.e })
      for (let id = before; id < m.next; id++) {
        const ch = m.fibers.get(id)
        if (!ch) continue
        seen.push(id)
        log(`react ${ch.parent} ${id} 0 ${a.e}`)
      }
    } else {
      const id = inserted[a.i]
      if (id === null || id === undefined) return
      const f = m.fibers.get(id)
      if (a.op === 'dispose') { m.dispose(id); log(`dispose ${id} ${f ? 1 : 0}`) }
      else if (a.op === 'restart') log(`restart ${id} ${m.restart(id) ? 1 : 0}`)
      else throw new Error(`unknown action ${a.op}`)
    }
  }

  function fire(f) {
    if (f.phase !== 'loading' || !f.gen?.st || f.plugin.c === undefined) return
    const j = f.gen.st.next
    for (const a of armed) {
      if (fired.has(a) || a.at[0] !== f.plugin.c || a.at[1] !== j) continue
      fired.add(a)
      act(a)
    }
  }

  function describe(id, msg) {
    if (msg === 'clear' || msg === 'begin' || msg === 'divert' || msg === 'leave' || msg === 'unloaded' || msg === 'remove') return `${msg} ${id}`
    if (msg === 'active') return `step ${id} done`
    if (msg.startsWith('fail:')) return `step ${id} fail`
    if (msg === 'undo on') return `noop ${id}` // 处理器登记的撤销项: 演算里处理器是组件的一部分, 没有这一项
    if (msg.startsWith('undo ')) return `undo ${id}`
    let r
    if ((r = /^retire #(\d+)$/.exec(msg))) return `retire ${id} ${r[1]}`
    if (/^readOpt .* = null$/.test(msg)) return `read ${id} 0`
    if (/^read /.test(msg)) return `read ${id} 1`
    if (/^on /.test(msg)) return `noop ${id}`
    if (/^put /.test(msg)) {
      const key = m.fibers.get(id).acc[0].key
      return `step ${id} put ${key} ${m.bindings.get(key).C.at(-1).value}`
    }
    if ((r = /^provide .+@(\d+)$/.exec(msg))) return `step ${id} provide ${m.byPid.get(Number(r[1]))}`
    if ((r = /^spawn c\d+#(\d+)$/.exec(msg))) { seen.push(Number(r[1])); return `step ${id} spawn ${r[1]}` }
    throw new Error(`unknown rt message ${msg}`)
  }

  function settle() {
    for (let n = 0; n < 20000; n++) {
      const ids = [...m.fibers.keys()].sort((a, b) => a - b)
      if (rnd) {
        for (let i = ids.length - 1; i > 0; i--) {
          const j = Math.floor(rnd() * (i + 1)); [ids[i], ids[j]] = [ids[j], ids[i]]
        }
      }
      let moved = false
      for (const id of ids) {
        const f = m.fibers.get(id)
        if (!f) continue
        fire(f)
        const msg = m.step(id)
        if (msg) { log(describe(id, msg)); moved = true; break }
      }
      if (!moved) { lines.push('settled'); return true }
    }
    lines.push('stuck')
    return false
  }

  for (const a of tc.script) {
    if (a.at) continue
    act(a)
    if (!settle()) break
  }

  const L = (l) => (l && l.length ? l.map(i => i.join('.')).join(';') : '-')
  const comps = LIB.map((comp, c) => {
    const deps = comp.deps.map(([t, k]) => `${t}${k}`).join(',') || '-'
    const opt = (comp.opt ?? []).join(',') || '-'
    const privs = comp.privs.join(',') || '-'
    const exps = Object.entries(comp.exports).map(([k, p]) => `${k}:${p}`).join(',') || '-'
    const handlers = (comp.handlers ?? []).join(',') || '-'
    return `comp ${c} ${deps} ${opt} ${privs} ${exps} ${L(comp.body)} ${L(comp.bodyP)} ${handlers} ${comp.inst}`
  })
  out.push(`case ${tc.id}/${seed ?? 'o'}`, ...comps, `keys ${KEYS.join(',')}`, ...lines, 'end')
}

for (const tc of cases(maxLen)) {
  for (const seed of seeds) runCase(tc, seed)
  if (out.length > 50000) { process.stdout.write(out.join('\n') + '\n'); out.length = 0 }
}
process.stdout.write(out.join('\n') + '\n')
