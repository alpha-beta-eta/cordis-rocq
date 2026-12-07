// 用法 (WSL, 仓库根目录下, 先跑 check.sh 生成 out/): node --no-warnings --import ./checker/register.mjs edsl/test/each.mjs
// 按实例集合挂子 fiber (docs/EDSL.md 10.34, 10.44) 经适配层在真实的 Cordis 上。
//   - 键作用域: 与 test/each.js 同一个程序, 同样的检查; 另外每一项都在 rt.js 上走同一串事件, 终态相同。
//   - 宿主作用域: dsh 的 agent (桩同 test/scope.mjs, 另有 agents 服务列出现有的 agent), 按电平: 先建的 agent 也有成员。
//   - 实例条目 (I.entry, docs/EDSL.md 10.49): 键作用域读条目键; 宿主作用域读 dsh 给的 { preset }, 会话换预设即按新条目重挂。

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { I, toCordis, contributions } = require('../runtime/cordis.js')
const { Manager } = require('../runtime/rt.js')
require('../runtime/dsh.js')
const { edsl_dsh_each, edsl_dsh_each_preset } = require('../out/racket/dsh.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const turn = () => new Promise((r) => setImmediate(r))
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']

function host() {
  const root = new Context()
  const fibers = new Set()
  root.on('internal/plugin', (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 500; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia)) return
    }
    throw new Error('Cordis did not settle')
  }
  return { root, fibers, settle }
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

// ---- 键作用域 (与 test/each.js 相同的程序) ----

function agent(id, modes) {
  const key = `agent#${id}`
  return {
    name: `agent-${id}`, inject: [], optional: [], provide: [key], exports: { [key]: 0 },
    *body() { yield I.provide(key, { id, mode: modes[id] }) },
  }
}
const ops = {
  name: 'ops', inject: [], optional: [], provide: [], exports: {},
  *body() {
    yield I.each({ name: 'agent', ports: ['tools'] }, function* (i) {
      const a = yield I.entry()
      if (a.mode === 'ptc') yield I.put('tools', { name: `ops_${i}` })
    })
  },
}

// 同一串事件在两边各走一遍: install x / dispose x / mode x m (改模式再 restart) / ops-off
async function both(events) {
  const modes = { a1: 'ptc', a2: 'standard', a3: 'ptc' }
  const cm = { ...modes }, rm = { ...modes }
  const h = host(), m = new Manager()
  const cf = {}, rf = {}
  // Cordis 一侧每个 agent 一个插件对象 (toCordis 按对象缓存), 改模式后 restart 即重新提供
  const cplug = {}
  for (const e of events) {
    const [op, x, v] = e.split(' ')
    if (op === 'install') {
      if (x === 'ops') { cf.ops = h.root.plugin(toCordis(ops)); rf.ops = m.install(ops) }
      else { cplug[x] ??= toCordis(agent(x, cm)); cf[x] = h.root.plugin(cplug[x]); rf[x] = m.install(agent(x, rm)) }
    } else if (op === 'dispose') { cf[x].dispose(); m.dispose(rf[x]) }
    else if (op === 'mode') { cm[x] = v; rm[x] = v; cf[x].restart(); m.restart(rf[x]) }
    await h.settle(); m.settle()
  }
  const view = (get) => ['a1', 'a2', 'a3'].map((i) => (get(i) ?? []).map((c) => c.value.name))
  const cv = view((i) => contributions(h.root, `agent#${i}`))
  const rv = view((i) => m.contributions(`agent#${i}`))
  assert.deepStrictEqual(cv, rv, `Cordis 与 rt.js 不同: ${events.join('; ')}`)
  return { h, m, cf, rf, view: cv }
}

await check('键作用域: 先装的 agent 也有成员; 只有 ptc 模式的 agent 拿到工具 (与 rt.js 相同)', async () => {
  const { view } = await both(['install a1', 'install a2', 'install ops'])
  assert.deepStrictEqual(view, [['ops_a1'], [], []])
})

await check('键作用域: 三种安装次序终态相同, 都与 rt.js 相同', async () => {
  const views = new Set()
  for (const order of [['a1', 'a2', 'a3', 'ops'], ['ops', 'a1', 'a2', 'a3'], ['a2', 'ops', 'a3', 'a1']]) {
    const { view } = await both(order.map((x) => `install ${x}`))
    views.add(JSON.stringify(view))
  }
  assert.deepStrictEqual([...views], [JSON.stringify([['ops_a1'], [], ['ops_a3']])])
})

await check('键作用域: 实例的数据变了, 成员重新加载, 按新模式挂或不挂', async () => {
  const { view } = await both(['install a1', 'install a2', 'install ops', 'mode a2 ptc', 'mode a1 standard'])
  assert.deepStrictEqual(view, [[], ['ops_a2'], []])
})

await check('键作用域: 实例结束, 成员停在 PENDING; 同名实例再出现, 同一个成员重新加载', async () => {
  const { h, cf, view } = await both(['install a1', 'install ops', 'dispose a1', 'install a1'])
  assert.deepStrictEqual(view, [['ops_a1'], [], []])
  const members = [...h.fibers].filter((f) => f.uid !== null && f.parent === cf.ops.ctx && f !== cf.ops)
  assert.strictEqual(members.length, 1)
  // 中间那一步: 实例不在时成员 PENDING
  const r = await both(['install a1', 'install ops', 'dispose a1'])
  const ms = [...r.h.fibers].filter((f) => f.uid !== null && f.parent === r.cf.ops.ctx && f !== r.cf.ops)
  assert.deepStrictEqual(ms.map((f) => STATES[f.state]), ['PENDING'])
})

await check('键作用域: 插件结束, 每个 agent 上的工具都撤销, agent 照常', async () => {
  const { cf, view } = await both(['install a1', 'install a3', 'install ops', 'dispose ops'])
  assert.deepStrictEqual(view, [[], [], []])
  assert.ok([cf.a1, cf.a3].every((f) => STATES[f.state] === 'ACTIVE'))
})

// ---- 宿主作用域: dsh 的 agent ----

function dshHost() {
  const h = host()
  const restrictions = []
  const tools = {
    restrict(filter) {
      const entry = { agent: this.agentId, filter }
      restrictions.push(entry)
      return () => { const i = restrictions.indexOf(entry); if (i >= 0) restrictions.splice(i, 1) }
    },
  }
  const live = new Map() // id -> agent
  // preset: 会话头的 agentPreset (dsh.js 的条目按它取, 没有 agentPresets 与会话投影时)
  const spawnAgent = async (id, preset) => {
    let agent
    const session = { header: preset === undefined ? {} : { agentPreset: preset } }
    const fiber = h.root.plugin({
      name: `agent-${id}`,
      apply: (ctx) => {
        agent = { id, session, ctx: { get: (n) => (n === 'tools' ? { ...tools, agentId: id } : ctx.get(n)), fiber: ctx.fiber } }
        live.set(id, agent)
        ctx.effect(() => () => { live.delete(id); h.root.emit('agent/disposed', { agent }) })
      },
    })
    await h.settle()
    h.root.emit('agent/created', { agent })
    await h.settle()
    return { agent, fiber }
  }
  // agents 服务: 列出现有的 agent
  const agents = h.root.plugin({ name: 'agents', apply: (ctx) => { ctx.provide('agents', { list: () => [...live.values()] }) } })
  // 会话选了别的预设 (同 dsh: 改会话状态, 再发 session/event)
  const select = async (agent, preset) => {
    agent.session.header.agentPreset = preset
    h.root.emit('session/event', agent.session, { type: 'agent-preset/selected' })
    await h.settle()
  }
  return { ...h, restrictions, spawnAgent, agents, live, select }
}

const gate = {
  name: 'gate-each', host: 'dsh', inject: [], optional: [], provide: [],
  *body() {
    yield I.each({ name: 'agent', ports: ['restrict'] }, function* (a) {
      if (a.id !== 'skip') yield I.put('restrict', { deny: ['mcp__windows__Screenshot'] })
    })
  },
}
const restricted = (h) => h.restrictions.map((r) => r.agent).sort()

await check('宿主作用域: 先建的 agent 也有成员 (按电平), 之后建的也有; 谓词写在成员里', async () => {
  const h = dshHost()
  await h.settle()
  await h.spawnAgent('a1')
  await h.spawnAgent('skip')
  h.root.plugin(toCordis(gate))
  await h.settle()
  assert.deepStrictEqual(restricted(h), ['a1'])
  await h.spawnAgent('a2')
  assert.deepStrictEqual(restricted(h), ['a1', 'a2'])
})

await check('宿主作用域: agent 结束只撤它的成员; 插件结束全撤, agent 照常', async () => {
  const h = dshHost()
  await h.settle()
  const a1 = await h.spawnAgent('a1')
  const g = h.root.plugin(toCordis(gate))
  await h.settle()
  const a2 = await h.spawnAgent('a2')
  a1.fiber.dispose()
  await h.settle()
  assert.deepStrictEqual(restricted(h), ['a2'])
  g.dispose()
  await h.settle()
  assert.deepStrictEqual(restricted(h), [])
  assert.strictEqual(STATES[a2.fiber.state], 'ACTIVE')
  assert.ok(![...h.fibers].some((f) => f.uid !== null && String(f.runtime?.name ?? '').startsWith('gate-each')))
})

await check('宿主作用域: 停用再启用, 已有的 agent 重新有成员 (dsh-ops 的"再启用"不再靠载荷)', async () => {
  const h = dshHost()
  await h.settle()
  await h.spawnAgent('a1')
  const g = h.root.plugin(toCordis(gate))
  await h.settle()
  g.dispose()
  await h.settle()
  assert.deepStrictEqual(restricted(h), [])
  h.root.plugin(toCordis(gate))
  await h.settle()
  await h.spawnAgent('a2')
  assert.deepStrictEqual(restricted(h), ['a1', 'a2'])
})

await check('宿主作用域: 没有 agents 服务时只有之后建的 agent 有成员, agents 出现后补上', async () => {
  const h = dshHost()
  h.agents.dispose()
  await h.settle()
  await h.spawnAgent('a1')
  h.root.plugin(toCordis(gate))
  await h.settle()
  await h.spawnAgent('a2')
  assert.deepStrictEqual(restricted(h), ['a2'])
  h.root.plugin({ name: 'agents2', apply: (ctx) => { ctx.provide('agents', { list: () => [...h.live.values()] }) } })
  await h.settle()
  assert.deepStrictEqual(restricted(h), ['a1', 'a2'])
})

await check('生成的 edsl-dsh-each (racket/dsh.rkt) 在 Cordis 上: 先建与后建的 agent 都拿到限制', async () => {
  const h = dshHost()
  await h.settle()
  await h.spawnAgent('a1')
  h.root.plugin(toCordis(edsl_dsh_each))
  await h.settle()
  await h.spawnAgent('a2')
  assert.deepStrictEqual(h.restrictions.map((r) => [r.agent, r.filter.deny]).sort(),
    [['a1', ['edsl_demo_echo']], ['a2', ['edsl_demo_echo']]])
})

// ---- 实例条目 ----

// 只有预设是 ptc 的 agent 受限; 成员加载了几次记在 mounts 里
let mounts = 0
const byPreset = {
  name: 'gate-preset', host: 'dsh', inject: [], optional: [], provide: [],
  *body() {
    yield I.each({ name: 'agent', ports: ['restrict'] }, function* (a) {
      const e = yield I.entry()
      mounts++
      if (e.preset === 'ptc') yield I.put('restrict', { deny: ['mcp__windows__Screenshot'] })
    })
  },
}

await check('宿主作用域的条目: 成员读 { preset }, 按谓词挂; 先建与后建的 agent 一样', async () => {
  const h = dshHost()
  await h.settle()
  await h.spawnAgent('a1', 'ptc')
  await h.spawnAgent('a2', 'standard')
  await h.spawnAgent('a3')
  h.root.plugin(toCordis(byPreset))
  await h.settle()
  await h.spawnAgent('a4', 'ptc')
  assert.deepStrictEqual(restricted(h), ['a1', 'a4'])
})

await check('宿主作用域的条目: 会话换预设即按新条目重挂成员; 别的会话事件、条目没变时不动', async () => {
  const h = dshHost()
  await h.settle()
  const a1 = await h.spawnAgent('a1', 'standard')
  const a2 = await h.spawnAgent('a2', 'ptc')
  h.root.plugin(toCordis(byPreset))
  await h.settle()
  mounts = 0
  await h.select(a1.agent, 'ptc')
  assert.deepStrictEqual(restricted(h), ['a1', 'a2'])
  assert.strictEqual(mounts, 1) // 只有 a1 的成员重挂
  await h.select(a2.agent, 'standard')
  assert.deepStrictEqual(restricted(h), ['a1'])
  h.root.emit('session/event', a1.agent.session, { type: 'message' })
  await h.settle()
  assert.strictEqual(mounts, 2)
  a1.fiber.dispose()
  await h.settle()
  await h.select(a1.agent, 'standard') // 已结束的 agent: 不再重挂
  assert.strictEqual(mounts, 2)
  assert.deepStrictEqual(restricted(h), [])
})

await check('宿主作用域的条目: agentPresets 的 composedPreset 先于会话头; 卸载后无残留', async () => {
  const h = dshHost()
  const composed = new Map()
  h.root.plugin({ name: 'presets', apply: (ctx) => { ctx.provide('agentPresets', { composedPreset: (c) => composed.get(c) }) } })
  await h.settle()
  const a1 = await h.spawnAgent('a1', 'standard')
  composed.set(a1.agent.ctx, 'ptc')
  const g = h.root.plugin(toCordis(byPreset))
  await h.settle()
  assert.deepStrictEqual(restricted(h), ['a1'])
  g.dispose()
  await h.settle()
  assert.deepStrictEqual(restricted(h), [])
  assert.ok(![...h.fibers].some((f) => f.uid !== null && String(f.runtime?.name ?? '').startsWith('gate-preset')))
})

await check('on #:scope 的子 fiber 也读条目; 别处 entry 即加载失败', async () => {
  const h = dshHost()
  await h.settle()
  const react = {
    name: 'react-preset', host: 'dsh', inject: [], optional: [], provide: [],
    *body() {
      yield I.on('agent/created', function* () {
        const e = yield I.entry()
        if (e.preset === 'ptc') yield I.put('restrict', { deny: ['x'] })
      }, { name: 'agent', of: (p) => p.agent, ports: ['restrict'] })
    },
  }
  h.root.plugin(toCordis(react))
  await h.settle()
  await h.spawnAgent('a1', 'ptc')
  await h.spawnAgent('a2', 'standard')
  assert.deepStrictEqual(restricted(h), ['a1'])
  const loose = h.root.plugin(toCordis({ name: 'loose', inject: [], optional: [], provide: [], *body() { yield I.entry() } }))
  await h.settle()
  assert.strictEqual(STATES[loose.state], 'FAILED')
})

await check('生成的 edsl-dsh-each-preset (racket/dsh.rkt, 用 entry) 在 Cordis 上: 只有 minimal 预设的 agent 受限, 换预设即跟上', async () => {
  const h = dshHost()
  await h.settle()
  const a1 = await h.spawnAgent('a1', 'minimal')
  await h.spawnAgent('a2', 'standard')
  h.root.plugin(toCordis(edsl_dsh_each_preset))
  await h.settle()
  assert.deepStrictEqual(restricted(h), ['a1'])
  await h.select(a1.agent, 'standard')
  assert.deepStrictEqual(restricted(h), [])
})

out(`${checks} checks passed`)
