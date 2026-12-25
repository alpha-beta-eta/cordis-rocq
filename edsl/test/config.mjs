// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/config.mjs
// 运行期会改的配置 (edsl/PROTOTYPE.md 10.35, 10.44) 经适配层在真实的 Cordis 上: 与 test/config.js 同样的程序与检查,
// reconfigure 只重载回答变了的组件 (连同依赖它所提供的键的子树), 其余的贡献连对象都不换; 每一项的终态与 rt.js 相同.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { I, toCordis, contributions, useWorld, reconfigure, failureKind } = require('../runtime/cordis.js')
const { Manager } = require('../runtime/rt.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const turn = () => new Promise((r) => setImmediate(r))
import { STATES, FIBER_EVENT, gone, failure } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const MODES = ['ptc', 'cordis', 'minimal']
const sw = (m) => ({
  name: `mode-${m}`, inject: [], optional: [], provide: [`mode.${m}`], exports: { [`mode.${m}`]: 0 },
  *body() { const on = yield I.ext({ kind: 'config', name: m }); yield I.provide(`mode.${m}`, { on }) },
})
const consumer = (m) => ({
  name: `ops-${m}-consumer`, inject: ['tools'], optional: [], provide: [], exports: {},
  *body() { yield I.put('tools', { name: `ops_${m}` }) },
})
const wrap = (m) => ({
  name: `ops-${m}`, inject: [`mode.${m}`, 'tools'], optional: [], provide: [], exports: {},
  *body() { const s = yield I.read(`mode.${m}`); if (s.on) yield I.spawn(consumer(m)) },
})
const toolsHost = {
  name: 'tools-host', inject: [], optional: [], provide: ['tools'], exports: { tools: 0 },
  *body() { yield I.provide('tools', {}) },
}
const progs = [toolsHost, ...MODES.flatMap((m) => [sw(m), wrap(m)])]

async function setup(cfg) {
  const world = (c, req) => (req.kind === 'config' ? cfg[req.name] : undefined)
  useWorld(world)
  const root = new Context()
  const fibers = new Set()
  root.on(FIBER_EVENT, (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 500; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia)) return
    }
    throw new Error('Cordis did not settle')
  }
  const ids = {}
  for (const p of progs) ids[p.name] = root.plugin(toCordis(p))
  await settle()
  const m = new Manager({ world })
  for (const p of progs) m.install(p)
  m.settle()
  return { root, settle, ids, m }
}
const ctools = (root) => (contributions(root, 'tools') ?? []).map((v) => v.name).sort()
const rtools = (m) => m.contributions('tools').map((v) => v.name).sort()

await check('初始配置: 开着的模式才有工具 (与 rt.js 相同)', async () => {
  const { root, m } = await setup({ ptc: true, cordis: false, minimal: true })
  assert.deepStrictEqual(ctools(root), ['ops_minimal', 'ops_ptc'])
  assert.deepStrictEqual(ctools(root), rtools(m))
})

await check('改一个开关: 只重载读它的组件与它的子树, 别的模式的贡献对象不换', async () => {
  const cfg = { ptc: true, cordis: false, minimal: true }
  const { root, settle, m } = await setup(cfg)
  const before = new Map(contributions(root, 'tools').map((v) => [v.name, v]))
  cfg.cordis = true
  assert.deepStrictEqual(await reconfigure(), ['mode-cordis'])
  await settle()
  assert.deepStrictEqual(m.reconfigure(), ['mode-cordis'])
  m.settle()
  assert.deepStrictEqual(ctools(root), ['ops_cordis', 'ops_minimal', 'ops_ptc'])
  assert.deepStrictEqual(ctools(root), rtools(m))
  const after = new Map(contributions(root, 'tools').map((v) => [v.name, v]))
  assert.strictEqual(after.get('ops_ptc'), before.get('ops_ptc'))
  assert.strictEqual(after.get('ops_minimal'), before.get('ops_minimal'))
})

await check('回答没变: 什么也不重载, 贡献对象都不换', async () => {
  const { root, settle } = await setup({ ptc: true, cordis: false, minimal: true })
  const before = contributions(root, 'tools').slice()
  assert.deepStrictEqual(await reconfigure(), [])
  await settle()
  assert.deepStrictEqual(contributions(root, 'tools'), before)
})

await check('关掉: consumer 撤下; 原来拒绝的项给出回答后, FAILED 的开关按新世界重来', async () => {
  const cfg = { ptc: true, cordis: false }
  const { root, settle, ids, m } = await setup(cfg)
  assert.strictEqual(STATES[ids['mode-minimal'].state], 'FAILED')
  assert.strictEqual(failureKind(ids['mode-minimal'].ctx.fiber), 'external')
  cfg.ptc = false; cfg.minimal = true
  assert.deepStrictEqual(await reconfigure(), ['mode-minimal', 'mode-ptc'])
  await settle()
  assert.deepStrictEqual(m.reconfigure(), ['mode-minimal', 'mode-ptc'])
  m.settle()
  assert.deepStrictEqual(ctools(root), ['ops_minimal'])
  assert.deepStrictEqual(ctools(root), rtools(m))
  assert.strictEqual(STATES[ids['mode-minimal'].state], 'ACTIVE')
})

await check('只问给出的组件: names 之外的变化留到下次', async () => {
  const cfg = { ptc: true, cordis: false, minimal: true }
  const { root, settle } = await setup(cfg)
  cfg.ptc = false; cfg.minimal = false
  assert.deepStrictEqual(await reconfigure(['mode-minimal']), ['mode-minimal'])
  await settle()
  assert.deepStrictEqual(ctools(root), ['ops_ptc'])
  assert.deepStrictEqual(await reconfigure(), ['mode-ptc'])
  await settle()
  assert.deepStrictEqual(ctools(root), [])
})

out(`${checks} checks passed`)
