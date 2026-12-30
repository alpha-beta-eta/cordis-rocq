// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/freer.mjs
// freer 程序在 fork 线上 (edsl/FREER.md 第 33 节, 交给 fork 的 @cordisjs/freer) 的场景. 通用线拒绝 freer 程序 (第 34 节),
// 在通用线上这里只检查拒绝. 下面每条都是演算的要求:
// - 回卷: 声明 rewind 的, 依赖换了提供者, 只撤碰它的那一层及更深的, 之前的 put 不撤 (同 rt.js 的局部回卷, theories/Ext/Rewind.v);
//   不声明的只在停在 await 时这样回卷, 加载完以后依赖一变整个重新加载 (同 rt.js 的 _rewindKeys);
// - await: 键不在时那一层停在 PENDING, 之前的 put 留着, 键出现即续上; 键再消失, 撤回到 await;
// - 可选读: 不在时读到 null, 出现时从那一读重开;
// - 失败: 任一层失败, 整个插件失败, 全部撤销 (同演算); 依赖换了提供者即清除失败、重新加载 (ViewFail);
// - 计数: 每一项 put 做了几次、撤了几次, 与预期的最少次数相同;
// - 生成的 par-provider、par-reactor (racket/catch.rkt): 提供者与反应里的 par (FREER.md 25.4、34.3), 同 test/par.js 在 rt.js 上查的.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'
import { GEN, LINE, gone, rejectsFreer } from './gen.mjs'

const require = createRequire(import.meta.url)
const { I, toCordis, useKeys, useWorld, contributions, hooks, failureKind, svc } = require('../runtime/cordis.js')
const layers = require('../runtime/layers.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const offKeys = useKeys('core')

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

// 程序: 指令, 或 (上一步的输出) => 指令
const freer = (ops) => {
  const node = (j, prev) => {
    if (j === ops.length) return { done: true }
    const o = ops[j]
    return { op: typeof o === 'function' ? o(prev) : o, next: (v) => node(j + 1, v) }
  }
  return node(0, undefined)
}
const prov = (k, v = {}, name = `P${k}`) => ({ name, inject: [], local: [], optional: [], provide: [k], exports: { [k]: 0 }, body: function* () { yield I.provide(k, v) } })
const plug = (ops, { inject = ['a'], optional = [], rewind = false } = {}) => ({ name: 'W', inject, local: [], optional, provide: [], exports: {}, freer: true, rewind, body: () => freer(ops) })

if (LINE === 'generic') {
  rejectsFreer(toCordis, plug([I.put('a', 1), I.read('b')], { inject: ['a', 'b'], rewind: true }))
  rejectsFreer(toCordis, plug([I.put('a', 1)]))
  offKeys()
  out(`freer (${GEN}): 通用线拒绝 freer 程序`)
  process.exit(0)
}

// 每个值 put 了几次、撤了几次
function scene() {
  const root = new Context()
  root.on('internal/error', () => {})
  const puts = new Map(), unputs = new Map()
  hooks.observe = (ev, ctx, k, v) => {
    if (ev === 'put') puts.set(v, (puts.get(v) ?? 0) + 1)
    if (ev === 'unput') unputs.set(v, (unputs.get(v) ?? 0) + 1)
  }
  // 全部贡献: 停着等的程序留下的还没对外可见 (docs/extensions/PUBLISH.md)
  const vals = () => contributions(root, 'a', undefined, { all: true }) ?? []
  return { root, puts, unputs, vals }
}
const settle = () => sleep(60)

await check('回卷: b 换了提供者, 只撤读 b 之后的 put, 第一项不撤不重做', async () => {
  const { root, puts, unputs, vals } = scene()
  root.plugin(toCordis(prov('a')))
  const pb = root.plugin(toCordis(prov('b', { n: 2 })))
  root.plugin(toCordis(plug([I.put('a', 1), I.read('b'), (v) => I.put('a', v.n), I.put('a', 3)], { inject: ['a', 'b'], rewind: true })))
  await settle()
  assert.deepStrictEqual(vals(), [1, 2, 3])
  pb.dispose()
  await settle()
  assert.deepStrictEqual(vals(), [1], '读 b 的那一层停下, 前面的留着')
  root.plugin(toCordis(prov('b', { n: 5 }, 'Pb2')))
  await settle()
  assert.deepStrictEqual(vals(), [1, 5, 3])
  assert.strictEqual(puts.get(1), 1); assert.strictEqual(unputs.get(1), undefined)
  assert.strictEqual(puts.get(3), 2); assert.strictEqual(unputs.get(3), 1)
})

await check('不声明 rewind: 加载完以后 b 消失即整个卸下, b 回来从头重做', async () => {
  const { root, puts, unputs, vals } = scene()
  root.plugin(toCordis(prov('a')))
  const pb = root.plugin(toCordis(prov('b', { n: 2 })))
  root.plugin(toCordis(plug([I.put('a', 1), I.read('b'), (v) => I.put('a', v.n), I.put('a', 3)], { inject: ['a', 'b'] })))
  await settle()
  assert.deepStrictEqual(vals(), [1, 2, 3])
  pb.dispose()
  await settle()
  assert.deepStrictEqual(vals(), [], '缺了必需的 b, 什么也不剩')
  root.plugin(toCordis(prov('b', { n: 5 }, 'Pb2')))
  await settle()
  assert.deepStrictEqual(vals(), [1, 5, 3])
  assert.strictEqual(puts.get(1), 2); assert.strictEqual(unputs.get(1), 1)
})

await check('不声明 rewind: 停在 await 时照样局部回卷, 之前的 put 不撤', async () => {
  const { root, puts, unputs, vals } = scene()
  root.plugin(toCordis(prov('a')))
  const pb = root.plugin(toCordis(prov('b', { n: 2 })))
  root.plugin(toCordis(plug([I.put('a', 1), I.await('k'), (v) => I.put('a', v.n)], { inject: ['a', 'b'], optional: ['k'] })))
  await settle()
  assert.deepStrictEqual(vals(), [1])
  pb.dispose()
  await settle()
  assert.deepStrictEqual(vals(), [1], 'b 缺了只是不往前走')
  root.plugin(toCordis(prov('k', { n: 4 })))
  await settle()
  assert.deepStrictEqual(vals(), [1], 'b 还缺着, k 来了也不走')
  root.plugin(toCordis(prov('b', { n: 6 }, 'Pb2')))
  await settle()
  assert.deepStrictEqual(vals(), [1, 4])
  assert.strictEqual(puts.get(1), 1); assert.strictEqual(unputs.get(1), undefined)
})

await check('await: 键不在时停着, 之前的 put 留着; 出现即续上, 消失即撤回 await', async () => {
  const { root, puts, unputs, vals } = scene()
  root.plugin(toCordis(prov('a')))
  const w = root.plugin(toCordis(plug([I.put('a', 1), I.await('k'), (v) => I.put('a', v.n)], { optional: ['k'], rewind: true })))
  await settle()
  assert.deepStrictEqual(vals(), [1])
  assert.ok(!gone(w))
  const pk = root.plugin(toCordis(prov('k', { n: 2 })))
  await settle()
  assert.deepStrictEqual(vals(), [1, 2])
  pk.dispose()
  await settle()
  assert.deepStrictEqual(vals(), [1])
  root.plugin(toCordis(prov('k', { n: 7 }, 'Pk2')))
  await settle()
  assert.deepStrictEqual(vals(), [1, 7])
  assert.strictEqual(puts.get(1), 1); assert.strictEqual(unputs.get(1), undefined)
})

await check('可选读: 不在时读到 null, 出现时从那一读重开', async () => {
  const { root, puts, unputs, vals } = scene()
  root.plugin(toCordis(prov('a')))
  root.plugin(toCordis(plug([I.put('a', 1), I.readOpt('k'), (v) => I.put('a', v === null ? 0 : v.n)], { optional: ['k'], rewind: true })))
  await settle()
  assert.deepStrictEqual(vals(), [1, 0])
  root.plugin(toCordis(prov('k', { n: 4 })))
  await settle()
  assert.deepStrictEqual(vals(), [1, 4])
  assert.strictEqual(puts.get(1), 1); assert.strictEqual(unputs.get(0), 1)
})

await check('先可选读、后 await 同一个键: 键不在时停在 await, 出现时从那一读重开', async () => {
  const { root, vals } = scene()
  root.plugin(toCordis(prov('a')))
  root.plugin(toCordis(plug([I.put('a', 1), I.readOpt('k'), I.put('a', 2), I.await('k'), (v) => I.put('a', v.n)], { optional: ['k'] })))
  await settle()
  assert.deepStrictEqual(vals(), [1, 2])
  root.plugin(toCordis(prov('k', { n: 9 })))
  await settle()
  assert.deepStrictEqual(vals(), [1, 2, 9])
})

await check('失败: 一层失败, 整个插件失败、全部撤销; b 换了提供者即重新加载', async () => {
  const { root, vals } = scene()
  root.plugin(toCordis(prov('a')))
  const pb = root.plugin(toCordis(prov('b', { n: 2 })))
  const w = root.plugin(toCordis(plug([I.put('a', 1), I.read('b'), (v) => (v.n === 2 ? I.fail('bad b') : I.put('a', v.n))], { inject: ['a', 'b'] })))
  await settle()
  assert.deepStrictEqual(vals(), [], '第一项也撤了')
  assert.strictEqual(failureKind(w), 'program')
  pb.dispose()
  root.plugin(toCordis(prov('b', { n: 3 }, 'Pb2')))
  await settle()
  assert.strictEqual(failureKind(w), null)
  assert.deepStrictEqual(vals(), [1, 3])
})

await check('卸载: 全部撤销, 什么也不剩', async () => {
  const { root, vals } = scene()
  root.plugin(toCordis(prov('a')))
  root.plugin(toCordis(prov('b', { n: 2 })))
  const w = root.plugin(toCordis(plug([I.put('a', 1), I.read('b'), (v) => I.put('a', v.n)], { inject: ['a', 'b'] })))
  await settle()
  assert.deepStrictEqual(vals(), [1, 2])
  w.dispose()
  await settle()
  assert.deepStrictEqual(vals(), [])
})

// 子 fiber 的作用域 (贡献的标记) 与层的 seq: 回卷、整个重新加载、catch 以后都与从头加载数到同一处的相同, 同 test/rewind.js、test/catch.js
const kid = (n) => ({ name: n, inject: ['h'], local: [], optional: [], provide: [], exports: {}, body: function* () { yield I.put('h', n) } })
const tags = (root) => Object.fromEntries(root.get(svc('h')).C.map((e) => [e.value, e.tag]))
for (const [what, rewind] of [['回卷', true], ['整个重新加载', false]])
  await check(`${what}以后 spawn 的子 fiber, 作用域与原来相同`, async () => {
    const { root } = scene()
    root.plugin(toCordis(prov('h')))
    let pa = root.plugin(toCordis(prov('a')))
    root.plugin(toCordis(plug([I.spawn(kid('k0')), I.read('a'), I.spawn(kid('k1'))], { rewind })))
    await settle()
    assert.deepStrictEqual(tags(root), { k0: 'W/0', k1: 'W/1' })
    for (let i = 0; i < 3; i++) {
      pa.dispose()
      await settle()
      pa = root.plugin(toCordis(prov('a')))
      await settle()
      assert.deepStrictEqual(tags(root), { k0: 'W/0', k1: 'W/1' })
    }
  })

await check('catch: 主体里撤掉的 spawn 与层不计数, handler 接着选择点之前的数; 重新加载后相同', async () => {
  require('../runtime/lab.js')
  const { root } = scene()
  root.plugin(toCordis(prov('h')))
  let pa = root.plugin(toCordis(prov('a')))
  const lay = (v) => I.put('knob', { set: v })
  const seq = (ops, k) => { const node = (j) => (j === ops.length ? k() : { op: ops[j], next: () => node(j + 1) }); return node(0) }
  const rest = () => seq([I.spawn(kid('k3'))], () => ({ done: true }))
  const body = () => seq([I.read('a'), I.spawn(kid('k0')), lay('a')], () => ({
    op: I.try(seq([I.spawn(kid('k2')), lay('c')], rest)),
    next: () => seq([I.spawn(kid('k1')), lay('b'), I.fail('no')], rest),
  }))
  const w = root.plugin(toCordis({ ...plug([], { inject: ['a', 'knob'], rewind: true }), host: 'lab', body }))
  const layerSeqs = () => layers.layerState('lab', 'knob').parties.map((p) => [p.set, p.seq])
  const want = [{ k0: 'W/0', k2: 'W/1', k3: 'W/2' }, [['a', 0], ['c', 1]]]
  await settle()
  assert.deepStrictEqual([tags(root), layerSeqs()], want)
  pa.dispose()
  await settle()
  pa = root.plugin(toCordis(prov('a')))
  await settle()
  assert.deepStrictEqual([tags(root), layerSeqs()], want)
  w.dispose()
  await settle()
})

// 前端生成的 par-provider 与 par-reactor, 与 test/par.js 在 rt.js 上的两项相同
const G = require('../out/racket/catch.js')
const toolNames = (root) => (contributions(root, 'tools', undefined, { all: true }) ?? []).map((c) => c.name).filter((n) => n !== undefined)

await check('生成的 par-provider: 提供者里也交错; 两个分支走完才提供 api', async () => {
  let open
  const gate = new Promise((r) => { open = r })
  const restore = useWorld((name, req) => (req?.ask === 'p-left' ? gate.then(() => 'L') : 'R'))
  const root = new Context()
  root.on('internal/error', () => {})
  root.plugin(toCordis(G.tools_host))
  const p = root.plugin(toCordis(G.par_provider))
  await settle()
  assert.deepStrictEqual(toolNames(root), ['p-right'], 'p-left 等回答时 p-right 先登记')
  assert.strictEqual(contributions(root, 'api'), null, '还没走完, 不提供')
  open()
  await settle()
  assert.deepStrictEqual(toolNames(root), ['p-right', 'p-left'])
  assert.notStrictEqual(contributions(root, 'api'), null, '走完即提供')
  assert.strictEqual(failureKind(p), null)
  p.dispose()
  await settle()
  assert.deepStrictEqual(toolNames(root), [])
  restore()
})

await check('生成的 par-reactor: 反应里的 par, 两个分支各登记一条限制; 卸载即撤', async () => {
  const root = new Context()
  root.on('internal/error', () => {})
  root.plugin(toCordis(G.tools_host))
  const p = root.plugin(toCordis(G.par_reactor))
  await settle()
  root.emit('agent/created', { agent: 'a1' })
  await settle()
  const deny = () => (contributions(root, 'tools') ?? []).filter((c) => c.restrict === 'a1').map((c) => c.deny).sort()
  assert.deepStrictEqual(deny(), ['ls', 'rm'])
  p.dispose()
  await settle()
  assert.deepStrictEqual(deny(), [])
})

await check('生成的 try-provider、try-reactor: 提供者与反应子 fiber 也接住 (Ext/Catch.v 2026-12-27 起, 核心 +fork.11)', async () => {
  const root = new Context()
  root.on('internal/error', () => {})
  root.plugin(toCordis(G.tools_host))
  root.plugin(toCordis(G.config))
  const p = root.plugin(toCordis(G.try_provider))
  const w = root.plugin(toCordis(G.try_reactor))
  await settle()
  assert.deepStrictEqual(toolNames(root), ['tp-plain'])
  assert.notStrictEqual(contributions(root, 'x'), null, '走完即提供 x')
  assert.strictEqual(failureKind(p), null)
  root.emit('agent/created', { agent: 'a1' })
  await settle()
  const deny = () => (contributions(root, 'tools') ?? []).filter((c) => c.restrict === 'a1').map((c) => c.deny).sort()
  assert.deepStrictEqual(deny(), ['ls'])
  w.dispose(); p.dispose()
  await settle()
  assert.deepStrictEqual(deny(), [])
  assert.deepStrictEqual(toolNames(root), [])
})

// 前端生成的 x-maker 与 x-user (racket/rewind.rkt), 与 test/rewind.js 在 rt.js 上的那项相同
const R = require('../out/racket/rewind.js')
await check('生成的 x-maker: 提供 x 也回卷 (Ext/Rewind.v 2026-12-27 起, 核心 +fork.12); x-user 先卸载才撤, xm 不撤不重做', async () => {
  const root = new Context()
  root.on('internal/error', () => {})
  const puts = new Map(), unputs = new Map(), undone = []
  hooks.observe = (ev, ctx, k, v) => {
    const n = v?.name
    if (n === undefined) return
    if (ev === 'put') puts.set(n, (puts.get(n) ?? 0) + 1)
    if (ev === 'unput') { unputs.set(n, (unputs.get(n) ?? 0) + 1); undone.push(n) }
  }
  root.plugin(toCordis(R.tools_host))
  const cfg = root.plugin(toCordis(R.config))
  const xm = root.plugin(toCordis(R.x_maker))
  root.plugin(toCordis(R.x_user))
  await settle()
  assert.deepStrictEqual(toolNames(root).sort(), ['xm', 'xm-done', 'xu'])
  cfg.dispose()
  await settle()
  assert.deepStrictEqual(toolNames(root), ['xm'], '读 config 之前的 xm 留着')
  assert.strictEqual(contributions(root, 'x'), null, '回卷不留提供')
  assert.deepStrictEqual(undone, ['xu', 'xm-done'], '依赖者先卸载, 才撤提供之上的 xm-done')
  root.plugin(toCordis({ ...R.config, name: 'config2' }))
  await settle()
  assert.deepStrictEqual(toolNames(root).sort(), ['xm', 'xm-done', 'xu'])
  assert.strictEqual(puts.get('xm'), 1); assert.strictEqual(unputs.get('xm'), undefined)
  assert.strictEqual(puts.get('xm-done'), 2); assert.strictEqual(puts.get('xu'), 2)
  assert.strictEqual(failureKind(xm), null)
})

// 前端生成的 s-maker (racket/rewind.rkt), 与 test/rewind.js 在 rt.js 上的那项相同
await check('生成的 s-maker: spawn 过也回卷 (Ext/Rewind.v 2026-12-27 的 es_retire, 核心 +fork.13); s-kid 先处置、移除才撤, sm 不撤不重做', async () => {
  const root = new Context()
  root.on('internal/error', () => {})
  const puts = new Map(), unputs = new Map(), undone = []
  hooks.observe = (ev, ctx, k, v) => {
    const n = v?.name
    if (n === undefined) return
    if (ev === 'put') puts.set(n, (puts.get(n) ?? 0) + 1)
    if (ev === 'unput') { unputs.set(n, (unputs.get(n) ?? 0) + 1); undone.push(n) }
  }
  root.plugin(toCordis(R.tools_host))
  const cfg = root.plugin(toCordis(R.config))
  const sm = root.plugin(toCordis(R.s_maker))
  await settle()
  assert.deepStrictEqual(toolNames(root).sort(), ['sk', 'sm', 'sm-done'])
  cfg.dispose()
  await settle()
  assert.deepStrictEqual(toolNames(root), ['sm'], '读 config 之前的 sm 留着, 子 fiber 不留')
  assert.deepStrictEqual(undone, ['sm-done', 'sk'], '后进先出: sm-done, 再处置 s-kid')
  root.plugin(toCordis({ ...R.config, name: 'config2' }))
  await settle()
  assert.deepStrictEqual(toolNames(root).sort(), ['sk', 'sm', 'sm-done'])
  assert.strictEqual(puts.get('sm'), 1); assert.strictEqual(unputs.get('sm'), undefined)
  assert.strictEqual(puts.get('sm-done'), 2); assert.strictEqual(puts.get('sk'), 2)
  assert.strictEqual(failureKind(sm), null)
})

offKeys()
hooks.observe = () => {}
out(`freer (${GEN}): ${checks} checks passed`)
process.exit(0)
