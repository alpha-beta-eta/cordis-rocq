// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/view.mjs
// deep-view 0.1.2 宿主半侧的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/view 装) 在真实的 Cordis 上, 宿主服务是桩.
// 业务逻辑是原插件的发布包, 从 $PLUGINS_ROOT/deep-view/0.1.2/package 读 (或 $VIEW_ORIG 指向 src/host/install.js).
// 检查: 程序登记的工具定义与原插件 defineTool 的结果逐字段相同; 工具、监听器、路由共享同一个待答视图的存储;
// 回答经路由走到 sessionController 与 sessions; agents 出现只重载工具子 fiber, 之后非根 agent 被拒;
// 工具名被占时只有工具子 fiber 失败 (原插件吞掉错误), 路由照常, 占位撤走后恢复; sessionController 消失时只有
// 路由撤下; 卸载无残留; 再装.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, STATES, dshRoot, gone, hooks, listeners as listenerCount, incarnations, stateName } from './gen.mjs'

process.env.DSH_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-view-'))
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { edsl_deep_view } = require('../out/racket/dsh.js')
const ORIG = process.env.VIEW_ORIG ?? path.join(process.env.PLUGINS_ROOT ?? '/mnt/d/dsh-plugins', 'deep-view', '0.1.2', 'package', 'src', 'host', 'install.js')

const turn = () => new Promise((r) => setImmediate(r))
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })

function host() {
  const root = dshRoot()
  const fibers = new Set()
  root.on(FIBER_EVENT, (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 400; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia && STATES[f.state] !== 'LOADING')) return
      await new Promise((r) => setTimeout(r, 20))
    }
    throw new Error('Cordis did not settle')
  }
  const table = (what) => {
    const m = new Map()
    return {
      m,
      take(key, entry) {
        if (m.has(key)) throw new Error(`duplicate ${what} "${key}"`)
        m.set(key, entry)
        return () => { if (m.get(key) === entry) m.delete(key) }
      },
    }
  }
  const toolTable = table('tool')
  const fetchTable = table('fetch route')
  const tools = () => ({ register(def) { return toolTable.take(def.name, def) } })
  const connection = { fetch: { register(route) { return fetchTable.take(route.path, route) } } }
  const followups = []
  const flushed = []
  const live = new Map() // sessionId -> agent
  const sessionController = {
    async resolveAgent(id) {
      const agent = live.get(id)
      return agent ? { agent } : { error: { message: 'not live' } }
    },
  }
  const sessions = { async flush(session) { flushed.push(session.id) } }
  const listeners = (ev) => listenerCount(root, ev)
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && !gone(f))
  const state = (n) => stateName(named(n).at(-1), n)
  return { root, fibers, settle, toolTable, fetchTable, tools, connection, sessionController, sessions, followups, flushed, live, listeners, named, state }
}

async function viaRoute(h, body) {
  const route = h.fetchTable.m.get('/api/deep-view')
  assert.ok(route, '/api/deep-view 已登记')
  const res = await route.fetch(new Request('http://dsh.internal/api/deep-view', { method: 'POST', body: JSON.stringify(body) }))
  assert.strictEqual(res.status, 200)
  return res.json()
}
const agentOf = (id, sid, h) => {
  const agent = { id, session: { id: sid }, followup: (m) => h.followups.push({ sid, m }) }
  return agent
}
const OPTIONS_VIEW = { type: 'options', id: 'pick', options: [{ label: 'A' }, { label: 'B' }] }

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
const inc = incarnations(h.root) // 判断重载用化身, 不用 fiber 对象 (gen.mjs)
const svc = {
  tools: h.root.plugin(provider('tools', h.tools())),
  connection: h.root.plugin(provider('connection', h.connection)),
  sessionController: h.root.plugin(provider('sessionController', h.sessionController)),
  sessions: h.root.plugin(provider('sessions', h.sessions)),
}
const c = h.root.plugin(toCordis(edsl_deep_view))
await h.settle()
const outer = () => inc(h.named('edsl-deep-view').at(-1))
const outerFiber = outer()
const toolFiber = () => inc(h.named('edsl-deep-view-tool').at(-1))
const apiFiber = () => inc(h.named('edsl-deep-view-api').at(-1))

await check('装上: 外层与两个子 fiber ACTIVE; 工具 show_view、路由 /api/deep-view、一个 session/event 监听器', async () => {
  for (const n of ['edsl-deep-view', 'edsl-deep-view-tool', 'edsl-deep-view-api']) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.deepStrictEqual([...h.toolTable.m.keys()], ['show_view'])
  assert.deepStrictEqual([...h.fetchTable.m.keys()], ['/api/deep-view'])
  const r = h.fetchTable.m.get('/api/deep-view')
  assert.deepStrictEqual([r.methods, r.requestBody], [['POST'], 'buffered'])
  assert.strictEqual(h.listeners('session/event'), 1)
})

await check('程序写出的工具定义与原插件 defineTool 的结果逐字段相同 (只多出的是原插件的闭包)', async () => {
  const { install } = await import(ORIG)
  let def
  const noop = () => {}
  install({ get: () => undefined, logger: { warn: noop }, on: () => noop, effect: (f) => { f() },
    tools: { register(d) { def = d } }, connection: { fetch: { register: noop } } }, {})
  const mine = h.toolTable.m.get('show_view')
  assert.deepStrictEqual(Object.keys(mine).sort(), Object.keys(def).sort())
  for (const k of ['name', 'description', 'parameters']) assert.deepStrictEqual(mine[k], def[k], k)
  assert.deepStrictEqual(mine.output.schema, def.output.schema)
  assert.deepStrictEqual(Object.keys(mine.output).sort(), Object.keys(def.output).sort())
  assert.deepStrictEqual(await mine.output.render({}, 'x'), def.output.render({}, 'x'))
  assert.deepStrictEqual(await mine.output.presentationMeta({}, 'x'), { owner: 'deep-view' })
})

await check('工具、路由、监听器共享存储: 交互视图待答, 经路由读到; 用户发消息, 监听器撤掉它', async () => {
  const tool = h.toolTable.m.get('show_view')
  const a = agentOf('a1', 's1', h)
  assert.strictEqual(await tool.execute({ view: { type: 'text', text: 'hi' } }, { agent: a }), 'The view is on screen.')
  let concluded = false
  const said = await tool.execute({ title: 'T', view: OPTIONS_VIEW }, { agent: a, callId: 'c1', concludeTurn: () => { concluded = true } })
  assert.match(said, /answer arrives/)
  assert.ok(concluded)
  const pending = await viaRoute(h, { op: 'pending', sessionId: 's1' })
  assert.strictEqual(pending.ok, true)
  assert.strictEqual(pending.value.callId, 'c1')
  const [onEvent] = hooks(h.root, 'session/event').map((x) => x.callback ?? x)
  onEvent({ id: 's1' }, { type: 'user/message', data: { source: { kind: 'user' } } })
  await new Promise((r) => setTimeout(r, 50))
  assert.strictEqual((await viaRoute(h, { op: 'pending', sessionId: 's1' })).value, null)
})

await check('回答经路由走到 sessionController 与 sessions: 待答视图被领走, agent 收到后续消息, 会话 flush', async () => {
  const tool = h.toolTable.m.get('show_view')
  const a = agentOf('a2', 's2', h)
  h.live.set('s2', a)
  await tool.execute({ view: OPTIONS_VIEW }, { agent: a, callId: 'c2' })
  const { value: rec } = await viaRoute(h, { op: 'pending', sessionId: 's2' })
  const r = await viaRoute(h, { op: 'reply', sessionId: 's2', viewId: rec.id, action: 'pick', values: { selected: ['B'] } })
  assert.deepStrictEqual(r, { ok: true, value: true })
  assert.strictEqual(h.followups.at(-1).sid, 's2')
  assert.deepStrictEqual(h.flushed, ['s2'])
  const again = await viaRoute(h, { op: 'reply', sessionId: 's2', viewId: rec.id, action: 'pick', values: { selected: ['B'] } })
  assert.strictEqual(again.error.code, 'deep-view/stale')
})

await check('agents 出现: 只有工具子 fiber 重载, 之后非根 agent 的交互视图被拒; 路由与外层不动', async () => {
  const before = { tool: toolFiber(), api: apiFiber() }
  const roots = []
  const agents = { get: (id) => roots.find((x) => x.id === id), roots: () => roots }
  svc.agents = h.root.plugin(provider('agents', agents))
  await h.settle()
  assert.strictEqual(h.state('edsl-deep-view-tool'), 'ACTIVE')
  assert.notStrictEqual(toolFiber(), before.tool, '工具子 fiber 重载了')
  assert.strictEqual(apiFiber(), before.api)
  assert.strictEqual(outer(), outerFiber)
  const tool = h.toolTable.m.get('show_view')
  const said = await tool.execute({ view: OPTIONS_VIEW }, { agent: agentOf('sub', 's3', h) })
  assert.match(said, /only works in a root session/)
  const root = agentOf('r', 's4', h)
  roots.push(root)
  assert.match(await tool.execute({ view: OPTIONS_VIEW }, { agent: root }), /answer arrives/)
  svc.agents.dispose()
  await h.settle()
  assert.strictEqual(h.state('edsl-deep-view-tool'), 'ACTIVE')
})

await check('sessionController 消失: 只有路由子 fiber 停下, 路由撤下; 工具与监听器照常; 回来后路由恢复', async () => {
  svc.sessionController.dispose()
  await h.settle()
  assert.strictEqual(h.state('edsl-deep-view-api'), 'PENDING')
  assert.strictEqual(h.fetchTable.m.size, 0)
  assert.strictEqual(h.state('edsl-deep-view-tool'), 'ACTIVE')
  assert.ok(h.toolTable.m.has('show_view'))
  assert.strictEqual(h.listeners('session/event'), 1)
  svc.sessionController = h.root.plugin(provider('sessionController', h.sessionController))
  await h.settle()
  assert.strictEqual(h.state('edsl-deep-view-api'), 'ACTIVE')
  assert.ok(h.fetchTable.m.has('/api/deep-view'))
})

await check('卸载: 工具、路由、监听器都没有残留; 旧的工具与路由处理器调用即抛错', async () => {
  const oldTool = h.toolTable.m.get('show_view')
  const oldRoute = h.fetchTable.m.get('/api/deep-view')
  c.dispose()
  await h.settle()
  assert.strictEqual(h.toolTable.m.size, 0)
  assert.strictEqual(h.fetchTable.m.size, 0)
  assert.strictEqual(h.listeners('session/event'), 0)
  await assert.rejects(async () => oldTool.execute({ view: { type: 'text', text: 'x' } }, {}))
  await assert.rejects(async () => oldRoute.fetch(new Request('http://x/', { method: 'POST', body: '{}' })))
})

await check('工具名被占时装上: 只有工具子 fiber FAILED (原插件吞掉错误只告警), 路由与监听器照常; 占位撤走、tools 换实例后恢复', async () => {
  const release = h.toolTable.take('show_view', { name: 'show_view', squatter: true })
  const c2 = h.root.plugin(toCordis(edsl_deep_view))
  await h.settle()
  assert.strictEqual(h.state('edsl-deep-view'), 'ACTIVE')
  assert.strictEqual(h.state('edsl-deep-view-tool'), 'FAILED')
  assert.strictEqual(h.state('edsl-deep-view-api'), 'ACTIVE')
  assert.ok(h.fetchTable.m.has('/api/deep-view'))
  assert.strictEqual(h.listeners('session/event'), 1)
  assert.strictEqual(h.toolTable.m.get('show_view').squatter, true)
  release()
  svc.tools.dispose()
  await h.settle()
  svc.tools = h.root.plugin(provider('tools', h.tools()))
  await h.settle()
  assert.strictEqual(h.state('edsl-deep-view-tool'), 'ACTIVE')
  assert.ok(!h.toolTable.m.get('show_view').squatter)
  c2.dispose()
  await h.settle()
  assert.strictEqual(h.toolTable.m.size + h.fetchTable.m.size + h.listeners('session/event'), 0)
})

out(`${checks} checks passed`)
process.exit(0)
