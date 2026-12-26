// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/patient.mjs
// 适配层的耐心闸门 (runtime/cordis.js 的 usePatient, edsl/EDSL.md 16): theories/Counterexamples/ReachSpawn.v 的两个反例写成 EDSL 程序, 经适配层
// 放到真实的 Cordis 上 (dsh 自带的版本), 与 checker/reach/ 的 twice.mjs、twice_rank.mjs 同一个时序. 数 D 的组件体执行了几次
// (演算的 L-Begin 之后的程序), 另数 Cordis 调了几次 apply (Cordis 自己的"开始加载").
// - 闸门关着 (默认): twice_rank 同 checker/reach/, D 的组件体执行两次; twice 在适配层上只执行一次 (见 EAGER).
// - 闸门开着: 组件体只执行一次或不执行; Cordis 仍可能多调一次 apply, 那一次停在闸门前, 一条指令也没执行就被放弃.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { I, toCordis, usePatient, useWorld, useKeys, svc } = require('../runtime/cordis.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))

const plug = (name, { inject = [], provide = [], body } = {}) => ({
  name, inject, local: [], optional: [], provide,
  body: body ?? function* () { for (const k of provide) yield I.provide(k, { kind: name }) },
})
// D: 数组件体执行的次数与 Cordis 调 apply 的次数
function counted(p) {
  const n = { body: 0, apply: 0 }
  const q = { ...p, body: function* () { n.body++; yield* p.body() } }
  const c = toCordis(q)
  const apply = c.apply
  return { n, cordis: { ...c, apply: (ctx, cfg) => { n.apply++; return apply(ctx, cfg) } } }
}
// 外部世界: 请求 { wait: ms } 过 ms 之后回答 (加载在途, 同 twice.mjs 里的 sleep)
const world = (_name, req) => (req && typeof req.wait === 'number' ? sleep(req.wait).then(() => true) : true)

// ReachSpawn.twice: A spawn G、P 后 (50ms) 失败; G 提供 j; Y 依赖 j, 100ms 后 spawn P; P 提供 k; D 依赖 k. 插入 A.
async function twice() {
  const G = plug('G', { provide: ['j'] })
  const P = plug('P', { provide: ['k'] })
  const A = plug('A', { body: function* () { yield I.spawn(G); yield I.spawn(P); yield I.ext({ wait: 50 }); yield I.fail('A fails') } })
  const Y = plug('Y', { inject: ['j'], body: function* () { yield I.ext({ wait: 100 }); yield I.spawn(P) } })
  const D = counted(plug('D', { inject: ['k'] }))
  const root = new Context()
  root.on('internal/error', () => {})
  root.plugin(toCordis(Y)); root.plugin(D.cordis)
  await sleep(10)
  root.plugin(toCordis(A))
  await sleep(400)
  return D.n
}

// ReachSpawn.twice_rank: X 提供 x 并 spawn P; P 提供 k; D 依赖 k; R 依赖 x, 卸载要 50ms (R 不是 EDSL 插件: EDSL 写不出慢的撤销).
// 重启 X、插入 D.
async function twiceRank() {
  const P = plug('P', { provide: ['k'] })
  const X = plug('X', { provide: ['x'], body: function* () { yield I.provide('x', {}); yield I.spawn(P) } })
  const D = counted(plug('D', { inject: ['k'] }))
  const R = { name: 'R', inject: [svc('x')], apply(ctx) { ctx.effect(() => async () => { await sleep(50) }) } }
  const root = new Context()
  root.on('internal/error', () => {})
  const fx = root.plugin(toCordis(X)); root.plugin(R)
  await sleep(20)
  fx.restart()
  root.plugin(D.cordis)
  await sleep(300)
  return D.n
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

// 闸门关着时组件体执行的次数. twice 在适配层上本来就只有一次: 适配层每条指令交出一次, A 失败撤走 G 时 Y 还在等外部读取,
// Cordis 在 Y spawn P 之前就放弃了它 (checker/reach/twice.mjs 里 Y 是一段 await 之后直接 spawn, Cordis 插不进去).
// 演算里的窗口在 A 的 LIFO 撤销中间 (P 已移除、G 还没撤), 适配层里那只是几个微任务.
// fork 线 (edsl/FREER.md 33.5) 的生成器插件交给 @cordisjs/freer, 开头多一步, Y 在 A 撤销的窗口里 spawn 了 P: 同演算的窗口, 两个场景都是 2 次
const { cordisProfile } = require('../runtime/cordis.js')
const forkLine = ['fork-rc16', 'dsh-on-fork'].includes(cordisProfile().generation) // fork 线: fork 的核心与兼容包
const EAGER = forkLine ? { twice: 2, twice_rank: 2 } : { twice: 1, twice_rank: 2 }
const offWorld = useWorld(world)
const offKeys = useKeys('core')
for (const [name, scen] of [['twice', twice], ['twice_rank', twiceRank]]) {
  await check(`${name}: 闸门关着 (对照)`, async () => {
    const n = await scen()
    out(`  apply ${n.apply} 次, 组件体 ${n.body} 次`)
    assert.strictEqual(n.body, EAGER[name])
  })
  await check(`${name}: 闸门开着时 D 的组件体至多执行一次`, async () => {
    const off = usePatient()
    try {
      const n = await scen()
      out(`  apply ${n.apply} 次, 组件体 ${n.body} 次`)
      assert.ok(n.body <= 1)
    } finally { off() }
  })
}
offKeys(); offWorld()
out(`${checks} checks passed`)
process.exit(0)
