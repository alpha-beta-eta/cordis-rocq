// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/ops.mjs
// dsh-ops 0.5.5 宿主半侧的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/ops 装) 在真实的 Cordis 上, 宿主服务是桩.
// 真实的 dsh-ops 要宿主的内部模块 (@deepseek-ai/dsh-scope、dsh-app-boot), 桩上跑不起来; 这里的"原插件"是
// fixtures/ops-shape.mjs, 与 dsh-ops 0.5.5 同形 (同样的子插件、inject 回调、监听器、段、provide、typert、预设、
// agent.ctx.plugin), 所以检查的是程序与引擎; 与真实插件的对照在真实宿主上 (checker/real/run-ops.sh).
// 检查: 装上 (十一个子 fiber、7 个段带实例序号、监听器、一个 tools/change、服务 opsSettings、typert、异步的预设);
// 读到的服务都声明了; 模式表的总线; tools/change 把同一个 args 数组交给两个回调; agent 的子 fiber 随 agent
// 结束与插件卸载而撤; 一个服务换实例只重载依赖它的子 fiber; 段名被占时只有那个子 fiber FAILED, 换实例后恢复;
// 卸载无残留; 再装.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
import { Context } from '@deepseek-ai/cordis'

const here = path.dirname(fileURLToPath(import.meta.url))
process.env.OPS_ORIG = path.join(here, 'fixtures', 'ops-shape.mjs')
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { edsl_ops } = require('../out/racket/dsh.js')
const engine = require('../dsh/ops/engine.cjs')
const { probe } = await import('./fixtures/ops-shape.mjs')

const turn = () => new Promise((r) => setImmediate(r))
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })

const CHILDREN = ['preset', 'settings', 'minimal', 'standard', 'standard-discovery', 'standard-replace', 'ptc', 'ops-ptc',
  'cordis', 'cordis-discovery', 'cordis-replace'].map((n) => `edsl-ops-${n}`)
const T4_CHILDREN = CHILDREN.filter((n) => !/preset|settings|replace/.test(n))
const SECTIONS = ['dsh-ops:discovery-tools', 'dsh-ops:discovery-tools:2', 'dsh-ops:discovery-tools:3',
  'dsh-ops:repository-tooling:mode-cordis', 'dsh-ops:repository-tooling:mode-ptc', 'dsh-ops:repository-tooling:mode-ptc:2',
  'dsh-ops:repository-tooling:mode-standard']
const base = (n) => n.replace(/:\d+$/, '')
const COUNTS = { 'agent/created': 9, 'agent/disposed': 9, 'session/disposed': 7, 'session/event': 16, 'system-prompt/assemble': 7, 'system-prompt/change': 2 }

function host() {
  const root = new Context()
  const fibers = new Set()
  root.on('internal/plugin', (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 400; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia && f.state !== 1)) return
      await new Promise((r) => setTimeout(r, 20))
    }
    throw new Error('Cordis did not settle')
  }
  // systemPrompt.section: 段名唯一, 重名抛错 (同 dsh 的 systemPrompt). taken 里的族名当作已被占 (实例序号只增不减,
  // 测试猜不到下一个序号, 所以整族占住)
  const sections = new Map()
  const taken = new Set()
  const systemPrompt = {
    getSectionOrder: () => 500,
    section(def) {
      if (sections.has(def.name) || taken.has(base(def.name))) throw new Error(`prompt section "${def.name}" is already registered`)
      sections.set(def.name, def)
      return () => { if (sections.get(def.name) === def) sections.delete(def.name) }
    },
  }
  // typert.register: package+face 唯一, owned (这里交回 disposer)
  const typerts = new Map()
  const typert = {
    register(c) {
      const k = `${c.package}/${c.face}`
      if (typerts.has(k)) throw new Error(`typert: ${k} is already registered`)
      typerts.set(k, c)
      return () => { if (typerts.get(k) === c) typerts.delete(k) }
    },
  }
  // agentPresets.register: 异步, 交回 release 的 promise
  const presets = new Map()
  const agentPresets = {
    async register(def) {
      if (presets.has(def.id)) throw new Error(`Duplicate agent preset: ${def.id}`)
      presets.set(def.id, def)
      return async () => { if (presets.get(def.id) === def) presets.delete(def.id) }
    },
  }
  // agents: 活着的 agent; 每个 agent 的上下文是根上一个插件的 ctx (原插件对它调 agent.ctx.plugin)
  const live = new Map()
  const agents = { list: () => [...live.values()] }
  const createAgent = async (id) => {
    let agent
    const owner = root.plugin({ name: `agent-${id}`, apply: (ctx) => { agent = { id, ctx }; live.set(id, agent) } })
    await settle()
    root.emit('agent/created', { agent })
    await settle()
    return { agent, end: async () => { live.delete(id); root.emit('agent/disposed', { agent }); await owner.dispose(); await settle() } }
  }
  const tools = { ctx: { root }, register: () => () => {}, get: () => undefined }
  const values = {
    tools, systemPrompt, typert, agentPresets, agents,
    subprocess: { spawn: () => { throw new Error('no subprocess in the test') } },
    sandboxPolicy: { kind: 'policy-1' },
    sessionProjections: { stateOf: () => undefined },
    ptcRuntime: {},
  }
  const svc = {}
  for (const [k, v] of Object.entries(values)) svc[k] = root.plugin(provider(k, v))
  const listeners = (ev) => (root.events._hooks?.[ev] ?? []).length
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && f.uid !== null)
  // 有可选依赖的插件是外壳加内层 (适配层的 makeShell), 看最内层的那个
  const state = (n) => STATES[named(n).at(-1)?.state]
  const reprovide = async (k, v = values[k]) => {
    svc[k].dispose()
    await settle()
    svc[k] = root.plugin(provider(k, v))
    await settle()
  }
  return { root, settle, sections, taken, typerts, presets, live, createAgent, values, listeners, named, state, reprovide }
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
let c = h.root.plugin(toCordis(edsl_ops))
await h.settle()
await new Promise((r) => setTimeout(r, 20)) // 预设在 inject 回调结束之后异步登记
const installed = () => {
  assert.strictEqual(h.state('edsl-ops'), 'ACTIVE')
  for (const n of CHILDREN) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.deepStrictEqual([...h.sections.keys()].map(base).sort(), SECTIONS.map(base).sort())
  for (const [ev, n] of Object.entries(COUNTS)) assert.strictEqual(h.listeners(ev), n, ev)
  assert.strictEqual(h.listeners('tools/change'), 1)
  assert.strictEqual(h.listeners('internal/dispatch'), 0)
  assert.strictEqual(h.root.get('opsSettings')?.kind, 'ops-settings')
  assert.deepStrictEqual([...h.typerts.keys()], ['dsh-ops/host'])
  assert.deepStrictEqual([...h.presets.keys()], ['ops-ptc'])
}

await check('装上: 外层与十一个子 fiber ACTIVE; 7 个段 (族名加实例序号), 监听器, 一个 tools/change, opsSettings, typert, 预设', () => {
  installed()
  assert.deepStrictEqual([...h.sections.keys()].sort(), SECTIONS)
})

await check('读到的服务都声明了 (门在 consumer 的 ctx 上读 agentPresets、sessionProjections); 没有越出的登记', async () => {
  const a = await h.createAgent('a0')
  assert.deepStrictEqual([...probe.gateReads].sort(), ['agentPresets', 'sessionProjections'])
  await a.end()
  assert.deepStrictEqual(engine.undeclared(), [])
  assert.deepStrictEqual(engine.stray(), [])
})

await check('模式表走引擎的总线: 一个 consumer 发 dsh-ops/modes, 九个回调的门都收到; 宿主上没有这个事件的监听器', () => {
  assert.strictEqual(h.listeners('dsh-ops/modes'), 0)
  const before = probe.modes
  probe.consumers['consumer-ptc'].emit('dsh-ops/modes')
  assert.strictEqual(probe.modes - before, 9)
})

await check('tools/change: 外层的监听器把同一个 args 数组交给两个 [tools] 回调, 形状同 internal/dispatch', () => {
  probe.dispatch.length = 0
  h.root.emit('tools/change', { scope: undefined })
  assert.deepStrictEqual(probe.dispatch.map(([who]) => who).sort(), ['consumer-cordis/2', 'consumer-standard/2'])
  assert.strictEqual(probe.dispatch[0][1], probe.dispatch[1][1])
  assert.deepStrictEqual(probe.dispatch[0][1], [{ scope: undefined }])
})

await check('agent: 出现即在它的上下文里挂子 fiber (九个回调各一个), 结束即撤', async () => {
  const a = await h.createAgent('a1')
  assert.strictEqual(probe.attached.size, 9)
  await a.end()
  assert.strictEqual(probe.attached.size, 0)
})

await check('sandboxPolicy 换实例: 只有依赖它的七个子 fiber 重载 (段换成新的实例序号), 外层与别的子 fiber 不动', async () => {
  const a = await h.createAgent('a2')
  const before = new Map(CHILDREN.map((n) => [n, h.named(n).at(-1)]))
  await h.reprovide('sandboxPolicy', { kind: 'policy-2' })
  for (const n of CHILDREN) {
    const same = h.named(n).at(-1) === before.get(n)
    assert.strictEqual(same, !T4_CHILDREN.includes(n), n)
    assert.strictEqual(h.state(n), 'ACTIVE', n)
  }
  assert.deepStrictEqual([...h.sections.keys()].map(base).sort(), SECTIONS.map(base).sort())
  assert.ok([...h.sections.keys()].some((n) => /:\d+$/.test(n) && Number(n.split(':').at(-1)) > 3))
  assert.strictEqual(probe.attached.size, 9) // 重载的回调对已有的 agent 重新挂上
  await a.end()
  assert.strictEqual(probe.attached.size, 0)
})

await check('卸载: 段, 监听器, 服务, typert, 预设, agent 上的子 fiber 都没有残留', async () => {
  const a = await h.createAgent('a3')
  assert.strictEqual(probe.attached.size, 9)
  c.dispose()
  await h.settle()
  assert.strictEqual(probe.attached.size, 0)
  assert.strictEqual(h.sections.size, 0)
  for (const ev of [...Object.keys(COUNTS), 'tools/change']) assert.strictEqual(h.listeners(ev), 0, ev)
  assert.strictEqual(h.root.get('opsSettings'), undefined)
  assert.strictEqual(h.typerts.size, 0)
  assert.strictEqual(h.presets.size, 0)
  await a.end()
})

await check('再装: 全部重新登记 (段的实例序号接着数, 同原插件)', async () => {
  c = h.root.plugin(toCordis(edsl_ops))
  await h.settle()
  await new Promise((r) => setTimeout(r, 20))
  installed()
  c.dispose()
  await h.settle()
  assert.strictEqual(h.sections.size + h.typerts.size + h.presets.size, 0)
})

await check('段名被占时装上: 只有 cordis 的子 fiber FAILED, 别的照常; systemPrompt 换实例后恢复', async () => {
  h.taken.add('dsh-ops:repository-tooling:mode-cordis')
  c = h.root.plugin(toCordis(edsl_ops))
  await h.settle()
  assert.strictEqual(h.state('edsl-ops-cordis'), 'FAILED')
  for (const n of CHILDREN.filter((n) => n !== 'edsl-ops-cordis')) assert.strictEqual(h.state(n), 'ACTIVE', n)
  h.taken.clear()
  await h.reprovide('systemPrompt')
  for (const n of CHILDREN) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.deepStrictEqual([...h.sections.keys()].map(base).sort(), SECTIONS.map(base).sort())
  c.dispose()
  await h.settle()
  assert.strictEqual(h.sections.size + h.typerts.size + h.presets.size + probe.attached.size, 0)
  assert.deepStrictEqual(engine.undeclared(), [])
  assert.deepStrictEqual(engine.stray(), [])
})

out(`${checks} checks passed`)
process.exit(0)
