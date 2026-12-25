// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/keys.mjs edsl/out/racket/examples.js
// 键卫生经适配层在真实的 Cordis 上 (edsl/PROTOTYPE.md 10.18): 私有名按实例区分, 私有依赖由祖先满足, 父 fiber 等子 fiber.
// 导出名多个提供者 (K4) 经每个导出名的选择器与别名 fiber 实现 (runtime/cordis.js).

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, contributions, conflicts } = require('../runtime/cordis.js')
const { I } = require('../runtime/rt.js')
const P = require(path.resolve(process.argv[2]))

import { STATES, FIBER_EVENT, gone, failure } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)
const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 50; i++) await turn() }

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }
const root = new Context()

await check('私有名按实例区分: 两个 vault 实例各有各的 secret, 各自的 reader 只往自己的 secret 里写', async () => {
  const v1 = root.plugin(toCordis(P.vault, { instance: 'v1' }))
  const v2 = root.plugin(toCordis(P.vault, { instance: 'v2' }))
  await settle()
  assert.strictEqual(STATES[v1.state], 'ACTIVE')
  assert.strictEqual(STATES[v2.state], 'ACTIVE')
  assert.deepStrictEqual(contributions(root, 'secret', 'v1'), [{ reader: 'vault' }])
  assert.deepStrictEqual(contributions(root, 'secret', 'v2'), [{ reader: 'vault' }])
  assert.strictEqual(contributions(root, 'secret'), null) // 没有导出, 导出名空间里没有它
  v1.dispose(); v2.dispose()
  await settle()
})

await check('私有依赖只能由祖先满足: vault-reader 单独装上时停在 PENDING', async () => {
  const v = root.plugin(toCordis(P.vault, { instance: 'v3' }))
  const r = root.plugin(toCordis(P.vault_reader))
  await settle()
  assert.strictEqual(STATES[r.state], 'PENDING')
  r.dispose(); v.dispose()
  await settle()
})

await check('父 fiber 卸载时, 私有服务撤销之前 reader 已经退出 (差异 e: 私有依赖是真依赖)', async () => {
  let reader = null
  const offP = root.on(FIBER_EVENT, (fiber) => { if (fiber.name === 'vault-reader') reader ??= fiber })
  const v = root.plugin(toCordis(P.vault, { instance: 'v4' }))
  await settle()
  offP()
  assert.ok(reader && STATES[reader.state] === 'ACTIVE')
  // 私有服务被撤掉的那一刻, reader 应当已经退出 (Cordis 卸载提供者前等依赖者, 私有依赖在依赖者集合里)
  let readerAtWithdraw = null
  const offS = root.on('internal/service', () => {
    if (readerAtWithdraw === null && contributions(root, 'secret', 'v4') === null) readerAtWithdraw = STATES[reader.state]
  })
  v.dispose()
  await settle()
  offS()
  assert.strictEqual(contributions(root, 'secret', 'v4'), null)
  assert.ok(readerAtWithdraw === 'DISPOSED' || gone(reader), `reader was ${readerAtWithdraw} when secret was withdrawn`)
})

const names = (cs) => (cs ?? []).map((c) => c.name)

await check('导出名按优先级选 (K4): tools-mirror (优先级 1) 出现后两个导出者都 ACTIVE, 依赖者改绑到它; 它离开后改回', async () => {
  const h = root.plugin(toCordis(P.tools_host))
  const sh = root.plugin(toCordis(P.shell))
  await settle()
  assert.deepStrictEqual(names(contributions(root, 'tools')), ['ls', 'cat'])
  const mir = root.plugin(toCordis(P.tools_mirror))
  await settle()
  assert.strictEqual(STATES[h.state], 'ACTIVE')
  assert.strictEqual(STATES[mir.state], 'ACTIVE')
  assert.strictEqual(STATES[sh.state], 'ACTIVE')
  assert.deepStrictEqual(names(contributions(root, 'tools', 'tools-mirror')), ['ls', 'cat'])
  assert.deepStrictEqual(names(contributions(root, 'tools', 'tools-host')), [])
  assert.deepStrictEqual(names(contributions(root, 'tools')), ['ls', 'cat']) // 导出名的解析就是 mirror
  mir.dispose()
  await settle()
  assert.deepStrictEqual(names(contributions(root, 'tools', 'tools-host')), ['ls', 'cat'])
  sh.dispose(); h.dispose()
  await settle()
})

await check('导出名并列是值, 不是失败 (K4): 两个同优先级的导出者都 ACTIVE, 依赖者停在 PENDING, conflicts 报告; 一方离开即解析', async () => {
  const other = { name: 'tools-other', inject: [], local: [], optional: [], provide: ['tools'], exports: { tools: 0 },
    *body() { yield I.provide('tools', { kind: 'other' }) } }
  const h = root.plugin(toCordis(P.tools_host))
  const o = root.plugin(toCordis(other))
  const sh = root.plugin(toCordis(P.shell))
  await settle()
  assert.strictEqual(STATES[h.state], 'ACTIVE')
  assert.strictEqual(STATES[o.state], 'ACTIVE')
  assert.strictEqual(STATES[sh.state], 'PENDING')
  assert.deepStrictEqual(conflicts(root), ['tools'])
  o.dispose()
  await settle()
  assert.strictEqual(STATES[sh.state], 'ACTIVE')
  assert.deepStrictEqual(conflicts(root), [])
  sh.dispose(); h.dispose()
  await settle()
})

await check('守卫顺着选择器链: 胜出者卸载时, 它的服务撤掉之前依赖者已经退出', async () => {
  const h = root.plugin(toCordis(P.tools_host))
  const sh = root.plugin(toCordis(P.shell))
  await settle()
  let shellAtWithdraw = null
  const off = root.on('internal/service', () => {
    if (shellAtWithdraw === null && contributions(root, 'tools', 'tools-host') === null) shellAtWithdraw = STATES[sh.state]
  })
  h.dispose()
  await settle()
  off()
  assert.ok(shellAtWithdraw !== null && shellAtWithdraw !== 'ACTIVE', `shell was ${shellAtWithdraw} when tools-host withdrew tools`)
  assert.strictEqual(STATES[sh.state], 'PENDING')
  sh.dispose()
  await settle()
})

await check('子 fiber 与父 fiber 拿到同一个选择: pet 与 pet-helper 跟着更好的导出者一起改绑', async () => {
  const h = root.plugin(toCordis(P.tools_host))
  const pet = root.plugin(toCordis(P.pet))
  await settle()
  assert.ok(names(contributions(root, 'tools', 'tools-host')).includes('pet-help'))
  const mir = root.plugin(toCordis(P.tools_mirror))
  await settle()
  assert.ok(names(contributions(root, 'tools', 'tools-mirror')).includes('pet-help'))
  assert.ok(!names(contributions(root, 'tools', 'tools-host')).includes('pet-help'))
  mir.dispose(); pet.dispose(); h.dispose()
  await settle()
})

// 组合 (keys/theories/KeysOptional.v、KeysIntersect.v; edsl/PROTOTYPE.md 10.36): 同一串事件在 rt.js 与适配层上走, 每步之后
// 的观察相同. 导出名 cfg 由 lo (优先级 0)、hi 与 hi2 (优先级 1) 提供; 作用域实例 agent#a1 由 a-lo、a-hi 提供.
const { Manager } = require('../runtime/rt.js')
const exporter = (name, key, prio) => ({ name, inject: [], local: [], optional: [], provide: [key], exports: { [key]: prio },
  *body() { yield I.provide(key, { who: name }) } })
// 可选依赖读导出名: 父 fiber 与它 spawn 的子 fiber 各把读到的提供者登记进 tools
const optChild = { name: 'opt-child', inject: ['tools'], local: [], optional: ['cfg'], provide: [], exports: {},
  *body() { const c = yield I.readOpt('cfg'); yield I.put('tools', { name: 'child', who: c === null ? null : c.who }) } }
const opt = { name: 'opt', inject: ['tools'], local: [], optional: ['cfg'], provide: [], exports: {},
  *body() { const c = yield I.readOpt('cfg'); yield I.put('tools', { name: 'parent', who: c === null ? null : c.who }); yield I.spawn(optChild) } }
// 带作用域的反应: 子 fiber 自己在导出名空间里选 agent#a1, 限制登记在胜出者上
const gate = { name: 'gate', inject: [], local: [], optional: [], provide: [], exports: {},
  *body() { yield I.on('agent/created', function* () { yield I.put('restrict', { deny: ['rm'] }) }, { name: 'agent', of: (ev) => ev.agent, ports: ['restrict'] }) } }

async function both(steps, observe) {
  const m = new Manager()
  const ids = {}, fs = {}
  const rtTrace = [], cdTrace = []
  for (const [op, p] of steps) {
    if (op === 'install') ids[p.name] = m.install(p)
    else if (op === 'dispose') m.dispose(ids[p.name])
    else m.emit(op, p)
    m.settle()
    rtTrace.push(observe((k, sc) => (sc === undefined ? m.contributions(k) : (m.bindings.get(`${sc}::${k}`)?.C ?? null)?.map((c) => c.value) ?? null)))
  }
  for (const [op, p] of steps) {
    if (op === 'install') fs[p.name] = root.plugin(toCordis(p))
    else if (op === 'dispose') fs[p.name].dispose()
    else root.emit(op, p)
    await settle()
    cdTrace.push(observe((k, sc) => contributions(root, k, sc)))
  }
  for (const f of Object.values(fs)) f.dispose()
  await settle()
  return [rtTrace, cdTrace]
}

await check('可选依赖 × 键卫生: 父子两个 fiber 读到同一个胜出者; 更好的出现即改读; 并列读作缺席 (不 PENDING); 与 rt.js 逐步相同', async () => {
  const lo = exporter('lo', 'cfg', 0), hi = exporter('hi', 'cfg', 1), hi2 = exporter('hi2', 'cfg', 1)
  const obs = (get) => JSON.stringify((get('tools') ?? []).map((v) => `${v.name}:${v.who}`).sort())
  const [r, c] = await both([['install', P.tools_host], ['install', opt], ['install', lo], ['install', hi], ['install', hi2],
    ['dispose', hi], ['dispose', hi2], ['dispose', lo]], obs)
  assert.deepStrictEqual(c, r)
  assert.deepStrictEqual(r.map((x) => JSON.parse(x)), [[], ['child:null', 'parent:null'], ['child:lo', 'parent:lo'], ['child:hi', 'parent:hi'],
    ['child:null', 'parent:null'], ['child:hi2', 'parent:hi2'], ['child:lo', 'parent:lo'], ['child:null', 'parent:null']])
})

await check('带作用域的反应 × 键卫生: 反应子 fiber 自己选作用域实例; 更好的实例出现, 限制随之改登记; 并列时不登记; 与 rt.js 逐步相同', async () => {
  const alo = exporter('a-lo', 'agent#a1', 0), ahi = exporter('a-hi', 'agent#a1', 1), ahi2 = exporter('a-hi2', 'agent#a1', 1)
  const obs = (get) => JSON.stringify(['a-lo', 'a-hi', 'a-hi2'].map((sc) => (get('agent#a1', sc) ?? []).length))
  const [r, c] = await both([['install', alo], ['install', gate], ['agent/created', { agent: 'a1' }], ['install', ahi],
    ['install', ahi2], ['dispose', ahi2], ['dispose', ahi]], obs)
  assert.deepStrictEqual(c, r)
  assert.deepStrictEqual(r.map((x) => JSON.parse(x)), [[0, 0, 0], [0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 0], [0, 1, 0], [1, 0, 0]])
})

console.log(`${checks} checks passed`)
process.exit(0)
