// 用法 (WSL, 仓库根目录下, 先跑 check.sh 生成 out/): node --no-warnings --import ./checker/register.mjs edsl/test/mount.mjs
// 挂进作用域实例的上下文 (I.mount, edsl/EDSL.md 10.59) 经适配层在真实的 Cordis 上: dsh 的 agent 桩各有自己的 tools
// (agent 的上下文 isolate 了 tools, 同 dsh 的 agent.ctx), 根上另有一个全局的 tools.
//   - 生成的 edsl-dsh-mount (racket/dsh.rkt): 每个 agent 挂一个子插件, 工具登记在那个 agent 自己的 tools 上, 全局的不动;
//   - agent 结束: 它那份随 agent 的上下文撤下, 别的 agent 照常; 插件结束: 每个 agent 上的都撤下, agent 照常;
//   - 停用再启用, 先建的 agent 重新挂上;
//   - spawn 对照: 同样的成员写 spawn, 子插件跑在本插件的上下文里, 工具落到全局的 tools 上;
//   - 不能挂的作用域与不在作用域里: 失败, 什么也不登记.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { I, toCordis } = require('../runtime/cordis.js')
require('../runtime/dsh.js')
const { edsl_dsh_mount, edsl_dsh_agent_tool } = require('../out/racket/dsh.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const turn = () => new Promise((r) => setImmediate(r))
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

// tools 服务桩: register 登记, 返回撤销
function toolsService(owner) {
  const defs = []
  return {
    owner, defs,
    register(def) { defs.push(def); return () => { const i = defs.indexOf(def); if (i >= 0) defs.splice(i, 1) } },
    restrict() { return () => {} },
    getAll() { return [...defs] },
  }
}

function dshHost() {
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
  const global = toolsService('global')
  root.plugin({ name: 'global-tools', apply: (ctx) => { ctx.provide('tools', global) } })
  const live = new Map()
  const spawnAgent = async (id) => {
    let agent
    const own = toolsService(id)
    const fiber = root.plugin({
      name: `agent-${id}`,
      apply: (ctx) => {
        const actx = ctx.isolate('tools')
        actx.plugin({ name: `agent-${id}-tools`, apply: (c) => { c.provide('tools', own) } })
        agent = { id, session: { header: {} }, ctx: actx, tools: own }
        live.set(id, agent)
        ctx.effect(() => () => { live.delete(id); root.emit('agent/disposed', { agent }) })
      },
    })
    await settle()
    root.emit('agent/created', { agent })
    await settle()
    return { agent, fiber }
  }
  root.plugin({ name: 'agents', apply: (ctx) => { ctx.provide('agents', { list: () => [...live.values()] }) } })
  return { root, fibers, settle, global, spawnAgent, live }
}
const names = (svc) => svc.defs.map((d) => d.name)

await check('生成的 edsl-dsh-mount: 先建与后建的 agent 各在自己的 tools 上拿到工具, 全局的 tools 不动', async () => {
  const h = dshHost()
  await h.settle()
  const a1 = await h.spawnAgent('a1')
  h.root.plugin(toCordis(edsl_dsh_mount))
  await h.settle()
  const a2 = await h.spawnAgent('a2')
  assert.deepStrictEqual(names(a1.agent.tools), ['edsl_agent_echo'])
  assert.deepStrictEqual(names(a2.agent.tools), ['edsl_agent_echo'])
  assert.deepStrictEqual(names(h.global), [])
  // 子插件是 agent 上下文里的插件
  const kids = [...h.fibers].filter((f) => f.uid !== null && f.runtime?.name === 'edsl-dsh-agent-tool')
  assert.strictEqual(kids.length, 2)
  assert.ok(kids.every((f) => STATES[f.state] === 'ACTIVE'))
})

await check('agent 结束只撤它那份; 插件结束全撤, agent 照常', async () => {
  const h = dshHost()
  await h.settle()
  const a1 = await h.spawnAgent('a1')
  const a2 = await h.spawnAgent('a2')
  const p = h.root.plugin(toCordis(edsl_dsh_mount))
  await h.settle()
  a1.fiber.dispose()
  await h.settle()
  assert.deepStrictEqual(names(a1.agent.tools), [])
  assert.deepStrictEqual(names(a2.agent.tools), ['edsl_agent_echo'])
  p.dispose()
  await h.settle()
  assert.deepStrictEqual(names(a2.agent.tools), [])
  assert.strictEqual(STATES[a2.fiber.state], 'ACTIVE')
  assert.ok(![...h.fibers].some((f) => f.uid !== null && f.runtime?.name === 'edsl-dsh-agent-tool'))
})

await check('停用再启用: 先建的 agent 重新挂上, 不重复', async () => {
  const h = dshHost()
  await h.settle()
  const a1 = await h.spawnAgent('a1')
  const p = h.root.plugin(toCordis(edsl_dsh_mount))
  await h.settle()
  p.dispose()
  await h.settle()
  h.root.plugin(toCordis(edsl_dsh_mount))
  await h.settle()
  assert.deepStrictEqual(names(a1.agent.tools), ['edsl_agent_echo'])
})

await check('spawn 对照: 子插件跑在本插件的上下文里, 工具落到全局的 tools 上', async () => {
  const h = dshHost()
  await h.settle()
  const a1 = await h.spawnAgent('a1')
  const viaSpawn = {
    name: 'via-spawn', host: 'dsh', inject: ['tools'], optional: [], provide: [],
    *body() { yield I.each({ name: 'agent', ports: ['restrict'] }, function* () { yield I.spawn(edsl_dsh_agent_tool) }) },
  }
  h.root.plugin(toCordis(viaSpawn))
  await h.settle()
  assert.deepStrictEqual(names(a1.agent.tools), [])
  assert.deepStrictEqual(names(h.global), ['edsl_agent_echo'])
})

await check('不在作用域里 mount 与挂进不能挂的作用域: 失败, 什么也不登记', async () => {
  const h = dshHost()
  await h.settle()
  const a1 = await h.spawnAgent('a1')
  const loose = { name: 'loose', host: 'dsh', inject: [], optional: [], provide: [], *body() { yield I.mount(edsl_dsh_agent_tool) } }
  const f1 = h.root.plugin(toCordis(loose))
  // 键作用域的成员: 没有宿主的上下文
  const keyed = {
    name: 'keyed', inject: [], optional: [], provide: [],
    *body() { yield I.each({ name: 'agent', ports: [] }, function* () { yield I.mount(edsl_dsh_agent_tool) }) },
  }
  const k = h.root.plugin(toCordis({ name: 'agent-k', inject: [], optional: [], provide: ['agent#k'], exports: { 'agent#k': 0 }, *body() { yield I.provide('agent#k', {}) } }))
  h.root.plugin(toCordis(keyed))
  await h.settle()
  assert.strictEqual(STATES[f1.state], 'FAILED')
  assert.ok([...h.fibers].some((f) => f.uid !== null && String(f.runtime?.name ?? '').startsWith('keyed/') && STATES[f.state] === 'FAILED'))
  assert.deepStrictEqual(names(a1.agent.tools), [])
  assert.deepStrictEqual(names(h.global), [])
  void k
})

out(`mount (Cordis): ${checks} checks passed`)
