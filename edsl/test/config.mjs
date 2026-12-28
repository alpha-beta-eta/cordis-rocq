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

// 条目自己的配置 (pluginConfig): 普通更新 (fiber.update) 重启插件, 重启后读到新值. fork 线曾把第一次的回答一直记在 fiber 上
const loads = []
const configured = {
  name: 'configured', inject: ['tools'], optional: [], provide: [], exports: {},
  *body() {
    const mode = yield I.ext({ kind: 'pluginConfig', name: 'mode' })
    loads.push(mode)
    if (mode === null) yield I.fail('no mode')
    yield I.put('tools', { name: `mode_${mode}` })
  },
}
await check('更新条目配置: 运行着的与失败的都按新配置重来; 之后 reconfigure 没有变化就不再重载', async () => {
  const { root, settle } = await setup({ ptc: false, cordis: false, minimal: false })
  const f = root.plugin(toCordis(configured), { mode: 'a' })
  await settle()
  assert.deepStrictEqual(ctools(root), ['mode_a'])
  for (const mode of ['b', 'a']) {
    await f.update({ mode }); await settle()
    assert.deepStrictEqual(ctools(root), [`mode_${mode}`])
  }
  await Promise.resolve(f.update({})).catch(() => {}); await settle() // 4.2.1 的 update 随加载失败而拒绝
  assert.strictEqual(STATES[f.state], 'FAILED')
  await f.update({ mode: 'c' }); await settle()
  assert.deepStrictEqual(ctools(root), ['mode_c'])
  const n = loads.length
  assert.deepStrictEqual(await reconfigure(), [])
  await settle()
  assert.strictEqual(loads.length, n)
})

// 带声明的读 (x <- read config): 校验在适配层, 不合即外部失败; 换一种错误与改对都按新配置重来
const typed = {
  name: 'typed', inject: ['tools'], optional: [], provide: [], exports: {},
  *body() {
    const c = yield I.ext({ kind: 'pluginConfig', fields: [['mode', 'string'], ['n', 'int', 3]] })
    yield I.put('tools', { name: `${c.mode}_${c.n}` })
  },
}
await check('(read config): 补默认值; 缺字段、类型不对都是外部失败, 写明字段; 更新配置后重来', async () => {
  const { root, settle } = await setup({ ptc: false, cordis: false, minimal: false })
  const f = root.plugin(toCordis(typed), {})
  Promise.resolve(f).catch(() => {})
  const update = async (c) => { await Promise.resolve(f.update(c)).catch(() => {}); await settle() }
  const refused = (re) => {
    assert.strictEqual(STATES[f.state], 'FAILED')
    assert.strictEqual(failureKind(f.ctx.fiber), 'external')
    assert.match(String(failure(f)?.message ?? failure(f)), re)
    assert.deepStrictEqual(ctools(root), [])
  }
  await settle(); refused(/config: mode is missing \(string\)$/)
  await update({ mode: 1, n: 'x' }); refused(/config: mode must be string, got number; n must be int, got string$/)
  await update({ mode: 'a', other: 1 }); assert.deepStrictEqual(ctools(root), ['a_3'])
  await update({ mode: 'a', n: 4 }); assert.deepStrictEqual(ctools(root), ['a_4'])
  await update({ n: 4 }); refused(/config: mode is missing/)
  await update({ mode: 'b', n: null }); assert.deepStrictEqual(ctools(root), ['b_3'])
})

out(`${checks} checks passed`)
