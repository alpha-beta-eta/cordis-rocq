// 在真实的 Cordis 上跑测试用例, 记下每个生命周期事件和事件发生时的状态快照, 写成 replay 读的文本格式.
// 用法 (WSL): node --import ../../edsl/register.mjs run.mjs <cases.json> <out.txt> [i/N]
// 所测的 Cordis 由加载钩子选 (CORDIS_ENTRY), 驱动按它的代际读状态与事件 (见下面的 DRIVERS).
// 给出 i/N 时只跑编号模 N 余 i 的用例 (并行用).
//
// cases.json 是 { lib: [组件], cases: [用例] }, 用例里没有 comps 时用 lib. 用例:
//   { id, comps: [{ deps: [k], provs: [k], body: [instr] }], script: [action] }
//   instr:  ['op', k, x, v]  在键 k 的登记表上登记 x ↦ v (演算的 POp k (Register x v))
//           ['provide', k]   提供键 k, 初值是空登记表 (PProvide k ∅)
//           ['spawn', c]     在加载中装上组件 c (PSpawn c)
//           ['fail']         加载失败 (PFail)
//   action: { op: 'insert', c } | { op: 'dispose' | 'restart' | 'reset', i }   (i: 第 i 次 insert 的 fiber)
//           加上 at: [c, j] 时, 这个动作在组件 c 的 fiber 第一次走到第 j 条指令之前同步执行 (加载中途),
//           否则按顺序执行, 每个动作之后等 Cordis 落定.
//
// 组件 c 生成一个 Cordis 插件: inject 声明的依赖 (服务名 s<k>), apply 是 async 函数,
// 每条指令之前 await 一次 (让出事件循环, 别的 fiber 和编排动作可以插进来).
// 键 k 的服务值是 Reg: 一张登记表, register 在名字已占用时抛错, 返回的 disposer 删掉这一项.

import fs from 'node:fs'
import { createRequire } from 'node:module'
import * as cordis from '@deepseek-ai/cordis'
const { Context, Fiber } = cordis

// 所测的 Cordis 先认人 (edsl/FREER.md 第 28 节): 版本在版本表里, 实物是那一代, 否则不跑. 驱动按代际读 Cordis:
//   state     fiber 的状态: dsh、rc.14、rc.15 是数, rc.16 一代是名字本身
//   fiber     新 fiber 的事件: dsh 与 rc.14 是 internal/plugin, rc.15 起 internal/fiber
//   gone(f)   开始处置: rc.16 之前 uid 置为 null, rc.16 一代 isDisposed
//   registry  服务表 (有 store 的那个对象): dsh 与 rc.14 是 ctx.reflect, rc.15 起 ctx[Context.services]
//   mutants   能种的变异 (按 dsh 的内部写的, 只在 dsh 上)
const versions = createRequire(import.meta.url)('../../edsl/runtime/cordis-versions.js')
const CORDIS = versions.identify(globalThis[Symbol.for('cordis-edsl.cordis')], Fiber.prototype)
const byUid = (f) => f.uid === null
const DRIVERS = {
  'dsh-4.2': { fiber: 'internal/plugin', gone: byUid, registry: (root) => root.reflect, mutants: true },
  'dsh-4.3': { fiber: 'internal/plugin', gone: byUid, registry: (root) => root.reflect, mutants: true },
  'upstream-rc14': { fiber: 'internal/plugin', gone: byUid, registry: (root) => root.reflect },
  'upstream-rc15': { fiber: 'internal/fiber', gone: byUid, registry: (root) => root[Context.services] },
  'upstream-rc16': { fiber: 'internal/fiber', gone: (f) => f.isDisposed, registry: (root) => root[Context.services] },
  'fork-rc16': { fiber: 'internal/fiber', gone: (f) => f.isDisposed, registry: (root) => root[Context.services] },
}
const D = DRIVERS[CORDIS.generation]
if (!D) throw new Error(`difftest: 驱动没有 ${CORDIS.generation} 一代 (${CORDIS.key})`)

// edsl 写法: 插件写成 EDSL 的程序, 经 edsl/runtime/cordis.js (适配层) 变成 Cordis 插件.
const edsl = createRequire(import.meta.url)('../../edsl/runtime/cordis.js')
edsl.useKeys('core') // 对拍的是核心演算: 导出名直接提供在 svc(k) 上 (适配层的键卫生另见 edsl/test/keys.mjs)

// 变异 (检查测试本身): DIFFTEST_MUTANT 给出时, 往 Cordis 或测试服务里种一个已知的错误,
// 用来确认 replay 能发现它. 正常运行时不设.
//   leak     服务的 disposer 不删登记项
//   fifo     卸载时按登记顺序 (而不是逆序) 启动 disposer
//   noguard  依赖者不登记到提供者的 dependents 里, 提供者卸载时不等依赖者
const MUTANT = process.env.DIFFTEST_MUTANT
const STYLE = process.env.DIFFTEST_STYLE ?? 'fn'
if (!['fn', 'gen', 'edsl'].includes(STYLE)) throw new Error(`unknown style ${STYLE}`)
// DIFFTEST_LIB=intersect: 用例来自 ../rt/gen-intersect.mjs (带载荷的反应, Ext/Intersect.v), 只用 edsl 写法.
// 组件的 reacts 是处理器族 e ↦ b + e, 写成带键作用域的反应 (适配层的键作用域: 实例 e 是键 agent#e);
// 脚本多一种动作 emit e (root.emit('agent', { agent: e })), 起的反应子 fiber 记成 react <门> 0 <e> <子>.
const LIBNAME = process.env.DIFFTEST_LIB ?? 'core'
if (!['core', 'intersect'].includes(LIBNAME)) throw new Error(`unknown lib ${LIBNAME}`)
if (LIBNAME === 'intersect' && STYLE !== 'edsl') throw new Error('DIFFTEST_LIB=intersect needs DIFFTEST_STYLE=edsl')
const { SCOPE } = LIBNAME === 'intersect' ? await import('../rt/gen-intersect.mjs') : {}
// 演算的键 <-> EDSL 的键: 作用域实例的条目键 base + e 是 `${name}#${e}` (服务名里 # 换成 _)
const rk = (k) => (SCOPE && k > SCOPE.base ? `${SCOPE.name}#${k - SCOPE.base}` : `${k}`)
const ck = (key) => {
  const m = SCOPE && new RegExp(`^${SCOPE.name}[#_]([0-9]+)$`).exec(key)
  return m ? SCOPE.base + Number(m[1]) : Number(key)
}
// DIFFTEST_SCHED=ctl (T2, docs/research/verification.md): 测试服务的操作与它的逆都是 promise, 何时完成由测试决定.
// 登记 (与名字已占用时的拒绝) 在放行时生效, 撤销也在放行时生效; 插件等登记完成再走下一条指令. 用例的 sched
// 是一串选择: 事件循环空下来而有在途的操作时, 放行一个, 选择 0 放最早发起的, 1 放最晚发起的; 选择用完之后
// 一律放最早的. Cordis 卸载时并发启动全部 disposer (Promise.all), 放行次序于是决定撤销完成的次序.
const SCHED = process.env.DIFFTEST_SCHED === 'ctl'
if (SCHED && STYLE === 'edsl') throw new Error('DIFFTEST_SCHED=ctl needs DIFFTEST_STYLE=fn or gen (the adapter keeps its own undo stack)')
// 作用域端口的贡献记着端口名 ({ port, value })
const cv = (v) => (v !== null && typeof v === 'object' ? v.value : v)
if (MUTANT && !D.mutants) throw new Error(`DIFFTEST_MUTANT 只在 dsh 上 (变异按 dsh 的内部写), 这里是 ${CORDIS.key}`)
if (MUTANT === 'fifo') {
  cordis.DisposableList.prototype.clear = function () {
    const values = [...this.map.values()]
    this.map.clear()
    return values
  }
} else if (MUTANT === 'noguard') {
  const reload = Fiber.prototype._reload
  Fiber.prototype._reload = function () {
    const task = reload.call(this)
    for (const impl of Object.values(this.committed ?? {})) impl.dependents.delete(this)
    return task
  }
} else if (MUTANT && MUTANT !== 'leak') {
  throw new Error(`unknown mutant ${MUTANT}`)
}

// UPDATING (上游 #398 起): 已加载的 fiber 正在处理一次 update, 演算里它仍是 Active.
// 状态是数时按这张表取名字 (dsh、rc.14、rc.15), 是字符串时就是名字 (rc.16 一代)
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING', 'UPDATING']
const stateName = (s) => (typeof s === 'number' ? STATES[s] ?? String(s) : s)
// 失败记录: dsh 分支是 _error, 上游 #401 起是 _failure.
const failed = (fiber) => (fiber._error ?? fiber._failure) ? 1 : 0
const [casesFile, outFile, shard] = process.argv.slice(2)
const [si, sn] = (shard ?? '0/1').split('/').map(Number)
const { lib, cases: all } = JSON.parse(fs.readFileSync(casesFile, 'utf8'))
const { withScheds } = SCHED ? await import('./gen.mjs') : {}
const cases = all.filter((_, i) => i % sn === si).map(tc => ({ comps: lib, ...tc }))
// 轨迹逐个用例写出 (T2 每个脚本跑 8 遍, 全攒在内存里撑不住)
const fd = fs.openSync(outFile, 'w')

// Cordis 把插件的错误打到 logger; 测试里不要这些输出.
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const turn = () => new Promise(r => setImmediate(r))

async function runCase(tc) {
  const root = new Context()
  const lines = []
  const ids = new WeakMap() // fiber -> 编号 (按创建顺序, 卸载后 uid 变 null, 所以不用 uid)
  const fibers = []         // 编号 -> fiber
  const inserted = []       // 第 i 次 insert 的 fiber (wrapped)
  const armed = (tc.script ?? []).filter(a => a.at)
  const keys = [...new Set(tc.comps.flatMap(c => [...c.deps, ...c.provs]))].sort((a, b) => a - b)
  const names = [...new Set(tc.comps.flatMap(c => c.body.filter(i => i[0] === 'op').map(i => i[2])))].sort((a, b) => a - b)
  const idOf = (fiber) => ids.get(fiber) ?? '?'

  // 在途的服务操作 (SCHED): 放行时才执行 f, 它的结果或异常交给发起者
  const pending = []
  const choices = [...(tc.sched ?? '')]
  const hold = (f) => new Promise((resolve, reject) => {
    pending.push(() => { try { resolve(f()) } catch (e) { reject(e) } })
  })
  function release() {
    if (!pending.length) return false
    const i = (choices.length ? choices.shift() : '0') === '1' ? pending.length - 1 : 0
    pending.splice(i, 1)[0]()
    return true
  }

  class Reg {
    constructor(k) { this.k = k; this.map = new Map() }
    register(caller, x, v) {
      if (SCHED) return hold(() => this.registerNow(caller, x, v))
      return this.registerNow(caller, x, v)
    }
    registerNow(caller, x, v) {
      if (this.map.has(x)) {
        log(`op ${caller} ${this.k} ${x} ${v} 0`)
        throw new Error(`name ${x} taken`)
      }
      this.map.set(x, v)
      log(`op ${caller} ${this.k} ${x} ${v} 1`)
      const undo = () => {
        if (MUTANT !== 'leak') this.map.delete(x)
        log(`undo ${caller} ${this.k} ${x}`)
      }
      return SCHED ? () => hold(undo) : undo
    }
  }

  function snapshot() {
    const f = fibers.map((fiber, id) => `${id}=${stateName(fiber.state)}${D.gone(fiber) ? '!' : ''}`)
    const b = []
    const store = D.registry(root).store
    for (const sym of Reflect.ownKeys(store)) {
      const impl = store[sym]
      if (impl?.value instanceof edsl.Binding) {
        // 贡献多重集: 排好序的贡献, 空时为 .
        const vs = impl.value.C.map(e => cv(e.value)).sort((a, b) => a - b)
        b.push(`${ck(impl.name.slice('edsl_'.length))}=${idOf(impl.ctx.fiber)}:${vs.join('/') || '.'}`)
        continue
      }
      if (!(impl?.value instanceof Reg)) continue
      const vals = names.map(x => impl.value.map.has(x) ? impl.value.map.get(x) : '-')
      b.push(`${impl.value.k}=${idOf(impl.ctx.fiber)}:${vals.join('/') || '.'}`)
    }
    return `| F ${f.join(' ')} | B ${b.join(' ')}`
  }
  function log(ev) { lines.push(`ev ${ev} ${snapshot()}`) }

  // 撤回: provide 的 disposer 从 store 里删掉 impl. 用 Proxy 接住删除.
  const reflect = D.registry(root)
  const rawStore = reflect.store
  reflect.store = new Proxy(rawStore, {
    deleteProperty(target, key) {
      const impl = target[key]
      delete target[key]
      if (impl?.value instanceof Reg) log(`withdraw ${idOf(impl.ctx.fiber)} ${impl.value.k}`)
      if (impl?.value instanceof edsl.Binding) log(`withdraw ${idOf(impl.ctx.fiber)} ${ck(impl.name.slice('edsl_'.length))}`)
      return true
    },
  })

  const defs = []
  const compOf = new Map() // apply -> 组件编号
  const fired = new Set()
  async function gate(c, j) {
    for (const a of armed) {
      if (fired.has(a) || a.at[0] !== c || a.at[1] !== j) continue
      fired.add(a)
      act(a)
    }
    await turn()
  }
  // edsl 写法: 贡献生效, 撤回与提供由适配层的观察钩子报告; op k x v 写成 put(k, x).
  edsl.hooks.observe = (ev, ctx, k, v) => {
    const me = idOf(ctx.fiber)
    if (ev === 'put') log(`op ${me} ${ck(k)} ${v} ${v} 1`)
    else if (ev === 'unput') log(`undo ${me} ${ck(k)} ${v}`)
    else if (ev === 'provide') log(`provide ${me} ${ck(k)}`)
  }
  const progs = [] // edsl 写法: 组件 c 的 EDSL 插件
  // 适配层的插件体是同步的生成器, 中途动作在交出第 j 条指令之前同步执行 (不让出事件循环)
  const gateSync = (c, j) => {
    for (const a of armed) {
      if (fired.has(a) || a.at[0] !== c || a.at[1] !== j) continue
      fired.add(a)
      act(a)
    }
  }
  // 反应子 fiber 的程序: 组件 rc 的指令, 作用域实例的条目键经作用域端口 put (与 rt/run.mjs 相同)
  const reaction = (rc) => function* () {
    for (const [kind, ...args] of tc.comps[rc].body) {
      if (kind === 'op') yield edsl.I.put(args[0] > SCOPE.base ? SCOPE.port : rk(args[0]), args[1])
      else if (kind === 'fail') yield edsl.I.fail('PFail')
      else throw new Error(`reaction instruction ${kind}`)
    }
  }
  if (STYLE === 'edsl') {
    tc.comps.forEach((comp, c) => {
      progs.push({
        name: `c${c}`, inject: comp.deps.map(rk), optional: [], provide: comp.provs.map(rk),
        *body() {
          // 处理器族 e ↦ b + e: 带键作用域的反应, 作用域实例是载荷 e. on 不是演算的指令 (处理器是组件静态的一部分)
          for (const b of comp.reacts ?? [])
            yield edsl.I.on('agent', (ev) => reaction(b + ev.agent)(), { name: SCOPE.name, of: (ev) => ev.agent, ports: [SCOPE.port] })
          for (let j = 0; j < comp.body.length; j++) {
            gateSync(c, j)
            const [kind, ...args] = comp.body[j]
            if (kind === 'op') yield edsl.I.put(rk(args[0]), args[1])
            else if (kind === 'provide') yield edsl.I.provide(rk(args[0]), {})
            else if (kind === 'spawn') yield edsl.I.spawn(progs[args[0]])
            else if (kind === 'fail') yield edsl.I.fail('PFail')
          }
          gateSync(c, comp.body.length)
        },
      })
    })
    progs.forEach((p, c) => {
      const def = edsl.toCordis(p)
      compOf.set(p, c) // 适配层 spawn 时新建插件对象 (键卫生: 作用域不同), apply.edsl 指回 EDSL 程序
      defs.push(def)
    })
  }
  if (STYLE !== 'edsl') tc.comps.forEach((comp, c) => {
    // 两种写法 (DIFFTEST_STYLE):
    //   fn   apply 是 async 函数, 操作经 ctx.effect 登记逆. Cordis 让整个函数跑完 (差异 h 的"落地").
    //   gen  apply 返回 async 生成器, 每个操作 yield 它的逆. Cordis 在两次迭代之间检查 epoch,
    //        变了就停 (放弃剩下的操作), 这是 EDSL 的写法 (edsl/EDSL.md).
    const instr = (ctx, me, [kind, ...args]) => {
      if (kind === 'op') {
        const [k, x, v] = args
        return ctx[`s${k}`].register(me, x, v)
      } else if (kind === 'provide') {
        const [k] = args
        ctx.provide(`s${k}`, new Reg(k))
        log(`provide ${me} ${k}`)
      } else if (kind === 'spawn') {
        ctx.plugin(defs[args[0]])
      } else if (kind === 'fail') {
        throw new Error('PFail')
      }
    }
    const apply = STYLE === 'gen'
      ? (ctx) => { // 箭头函数: 普通 function 会被 Cordis 当成类 (isConstructor) 用 new 调用
        const me = idOf(ctx.fiber)
        return (async function* () {
          for (let j = 0; j < comp.body.length; j++) {
            await gate(c, j)
            const undo = SCHED ? await instr(ctx, me, comp.body[j]) : instr(ctx, me, comp.body[j])
            if (undo) yield undo
          }
          await gate(c, comp.body.length)
        })()
      }
      : async function (ctx) {
        const me = idOf(ctx.fiber)
        for (let j = 0; j < comp.body.length; j++) {
          await gate(c, j)
          if (comp.body[j][0] === 'op') {
            // SCHED: 效应的 setup 是在途的登记, 等它完成 (被拒时这里抛出, 加载失败) 再走下一条
            let setup
            ctx.effect(() => (setup = instr(ctx, me, comp.body[j])), 'op')
            if (SCHED) await setup
          } else instr(ctx, me, comp.body[j])
        }
        await gate(c, comp.body.length)
      }
    compOf.set(apply, c)
    defs.push({ name: `c${c}`, inject: comp.deps.map(k => `s${k}`), apply })
  })

  let emitting = null // 正在 emit 的载荷: 这期间新建的、父 fiber 已知的 fiber 是反应子 fiber
  root.on(D.fiber, (fiber) => {
    if (ids.has(fiber)) return // 卸载时也发这个事件
    const cb = fiber.runtime?.callback
    const c = compOf.get(cb?.edsl ?? cb)
    if (c === undefined && emitting !== null && ids.has(fiber.parent.fiber)) {
      ids.set(fiber, fibers.length)
      fibers.push(fiber)
      log(`react ${ids.get(fiber.parent.fiber)} 0 ${emitting} ${ids.get(fiber)}`)
      return
    }
    if (c === undefined) return
    ids.set(fiber, fibers.length)
    fibers.push(fiber)
    const parent = fiber.parent.fiber
    const p = ids.has(parent) ? ids.get(parent) : '-'
    log(`create ${ids.get(fiber)} ${c} ${p}`)
  })
  root.on('internal/status', (fiber, old) => {
    if (!ids.has(fiber)) return
    log(`status ${ids.get(fiber)} ${stateName(old)} ${stateName(fiber.state)} ${failed(fiber)}`)
  })

  function act(a) {
    try {
      if (a.op === 'emit') {
        emitting = a.e
        try { root.emit('agent', { agent: a.e }) } finally { emitting = null }
      } else if (a.op === 'insert') {
        inserted.push(root.plugin(defs[a.c]))
      } else {
        const fiber = inserted[a.i]
        if (!fiber) return
        log(`orch ${a.op} ${idOf(fiber.ctx.fiber)}`)
        let r
        if (a.op === 'dispose') r = fiber.dispose()
        else if (a.op === 'restart') r = fiber.restart()
        else if (a.op === 'reset') r = fiber.update(fiber.config)
        Promise.resolve(r).catch(() => {})
      }
    } catch (e) {
      lines.push(`throw ${a.op} ${a.op === 'insert' ? '-' : idOf(inserted[a.i]?.ctx.fiber)} ${String(e?.message ?? e).replace(/\s+/g, '_')}`)
    }
  }

  async function settle() {
    for (let round = 0; round < 200; round++) {
      for (let i = 0; i < 10; i++) await turn()
      if (release()) continue
      if (fibers.every(f => !f.inertia)) {
        lines.push('settled')
        return true
      }
    }
    lines.push('stuck')
    return false
  }

  for (const a of tc.script ?? []) {
    if (a.at) continue
    act(a)
    if (!await settle()) break
  }
  if (!(tc.script ?? []).some(a => !a.at)) await settle()

  const comps = tc.comps.map((comp, c) => {
    const body = comp.body.map(([k, ...xs]) => [k, ...xs].join('.')).join(';') || '-'
    const reacts = comp.reacts ? ` ${comp.reacts.join(',')}` : ''
    return `comp ${c} ${comp.deps.join(',') || '-'} ${comp.provs.join(',') || '-'} ${body}${reacts}`
  })
  if (pending.length) lines.push('stuck')
  fs.writeSync(fd, [`case ${tc.id}`, ...(STYLE === 'edsl' ? ['service listeners'] : []), ...comps, `keys ${keys.join(',') || '-'}`, `names ${names.join(',') || '-'}`, ...lines, 'end'].join('\n') + '\n')
}

for (const tc of cases) {
  if (SCHED) for (const t of withScheds(tc)) await runCase(t)
  else await runCase(tc)
}
fs.closeSync(fd)
process.exit(0)
