// 在 edsl/runtime/rt.js 的键卫生模式 (keys: "scoped", 默认) 上跑 gen.mjs 的用例, 每走一步记一个事件和事件之后的
// 快照, 交给 replay 在 keys/theories/Scoped.v 的 kstep 上逐步对照.
// 用法: node run.mjs <最大脚本长度> [种子, 逗号分隔, 默认 o,1,2,3]
//
// 与 ../rt/run.mjs 的差别:
//   - 插件带 local、exports, 按 inst 以实例 id 安装 (根的作用域 [Rt inst]);
//   - 键是 rt 的完整键 `${作用域}::${名字}` (作用域 `inst/j/...`), replay 把演算的 (scope, 名字) 读成同样的串;
//   - put / provide 的事件带完整的键: 名字解析 (私有依赖、导出名的选择) 也在对照之内.
//
// 输出 (replay 读):
//   case <id>/<种子>, comp <c> <deps> <privs> <exports> <body> <inst>, keys <名字>
//   ev <事件> | F <id>=<状态>[!] ... | B <键>=<owner>:<v>,<v> ...
//   事件: insert <id> <c> | refuse <c> | dispose <id> <0|1> | restart <id> <0|1>
//         begin <id> | divert <id> | leave <id> | unloaded <id> | remove <id> | undo <id> | retire <id> <child>
//         step <id> done | step <id> put <键> <v> | step <id> provide <键> | step <id> spawn <child> | step <id> fail
//   settled | stuck
//   end

import { createRequire } from 'node:module'
// KEYS_LIB=ext: gen-ext.mjs 的组件库带外部读取, 每个用例带一个世界 (WORLDS[tc.world]); 回答了的读取记 step <id> ext
const { LIB, KEYS, cases, WORLDS } = await import(process.env.KEYS_LIB === 'ext' ? './gen-ext.mjs' : './gen.mjs')
// 组件体的序列化: 指令以 ; 分隔, 字段以 . 分隔, 外部读取写成 ext.e[分支 0][分支 1] (与 ../rt/run.mjs 相同)
const ser = (instrs) => instrs.map(i => (i[0] === 'ext' ? `ext.${i[1]}[${ser(i[2])}][${ser(i[3])}]` : i.join('.'))).join(';')

const require = createRequire(import.meta.url)
const { I, Manager } = require('../../edsl/runtime/rt.js')

const maxLen = Number(process.argv[2] ?? 3)
const seeds = (process.argv[3] ?? 'o,1,2,3').split(',').map(s => (s === 'o' ? null : Number(s)))
const STATE = { loading: 'LOADING', active: 'ACTIVE', unloading: 'UNLOADING' }
const out = []

function mulberry32(seed) {
  return function () {
    seed |= 0; seed = (seed + 0x6d2b79f5) | 0
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

function runCase(tc, seed) {
  // 世界 (errors/Async.v): 组件 c 对请求 { e } 的回答是 { r }
  const world = WORLDS && tc.world !== undefined
    ? (name, req) => { const r = WORLDS[tc.world](Number(name.slice(1)), req.e); return r === null ? undefined : { r } }
    : null
  const m = new Manager({ world }) // 键卫生模式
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
      inject: comp.deps.filter(([t]) => t === 'g').map(([, k]) => `${k}`),
      local: comp.deps.filter(([t]) => t === 'l').map(([, k]) => `${k}`),
      optional: [],
      provide: [...comp.privs, ...exportNames].map(String),
      exports: Object.fromEntries(Object.entries(comp.exports)),
      body: () => {
        const st = { next: 0 }
        const g = (function* () {
          // st.next: 交出下一条指令之后是第几条 (中途动作挂在"第 j 条之前"); 外部读取按回答走进一个分支
          const walk = function* (instrs) {
            for (const [kind, ...args] of instrs) {
              st.next++
              if (kind === 'op') yield I.put(`${args[0]}`, args[1])
              else if (kind === 'provide') yield I.provide(`${args[0]}`, {})
              else if (kind === 'spawn') yield I.spawn(defs[args[0]])
              else if (kind === 'ext') { const a = yield I.ext({ e: args[0] }); yield* walk(a.r === 0 ? args[1] : args[2]); return }
            }
          }
          yield* walk(comp.body)
          st.next = Infinity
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
    if (f.phase !== 'loading' || !f.gen?.st) return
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
    if (msg === 'ext answered') return `step ${id} ext`
    if (msg.startsWith('fail:')) return `step ${id} fail`
    if (msg.startsWith('undo ')) return `undo ${id}`
    let r
    if ((r = /^retire #(\d+)$/.exec(msg))) return `retire ${id} ${r[1]}`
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

  const comps = LIB.map((comp, c) => {
    const deps = comp.deps.map(([t, k]) => `${t}${k}`).join(',') || '-'
    const privs = comp.privs.join(',') || '-'
    const exps = Object.entries(comp.exports).map(([k, p]) => `${k}:${p}`).join(',') || '-'
    const body = ser(comp.body) || '-'
    return `comp ${c} ${deps} ${privs} ${exps} ${body} ${comp.inst}`
  })
  out.push(`case ${tc.id}/${seed ?? 'o'}`, ...(world ? [`world ${tc.world}`] : []), ...comps, `keys ${KEYS.join(',')}`, ...lines, 'end')
}

for (const tc of cases(maxLen)) {
  for (const seed of seeds) runCase(tc, seed)
  if (out.length > 50000) { process.stdout.write(out.join('\n') + '\n'); out.length = 0 }
}
process.stdout.write(out.join('\n') + '\n')
