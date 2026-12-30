// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/compare.mjs
// dsh-agent-compare 3.3.0 宿主半侧的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/compare 装) 在真实的 Cordis 上,
// 宿主服务是桩. 业务逻辑是原插件的发布包, 从 $PLUGINS_ROOT/dsh-agent-compare/3.3.0/package 读 (或 $COMPARE_ORIG 指向
// lib/host/index.js). 检查: 程序登记的工具与命令定义与原插件的逐字段相同; 工具、命令、路由共享同一个比较器;
// 路由经子 fiber 读到的 connection 鉴权; 调用期读的服务 (sessionController) 经 live 子 fiber 放进原插件的 ctx, 它出现
// 只重载 live; tools、commands、webServer 消失各只停下对应的子 fiber, 比较器 (外层) 不动; 工具名被占时只有那个工具的
// 子 fiber 失败, 而原插件整个失败; 卸载无残留.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import http from 'node:http'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, STATES, dshRoot, gone, listeners as listenerCount, incarnations, stateName } from './gen.mjs'

process.env.AGENT_COMPARE_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-compare-'))
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
// COMPARE_PARTS=1: 用依赖块写的那一版 (edsl/racket/parts/compare.rkt), 只有子插件的名字不同: 外层/块名
// COMPARE_PARTS=late: 调用期的服务用 #:late 的那一版 (edsl/racket/parts/late-dsh.rkt): live 换成每个服务一个 late-* 块, 在场的才 ACTIVE
const LATE = process.env.COMPARE_PARTS === 'late'
const PARTS = LATE || process.env.COMPARE_PARTS === '1'
const { edsl_agent_compare } = require(LATE ? '../out/racket/late-dsh.js' : PARTS ? '../out/racket/compare.js' : '../out/racket/dsh.js')
const real = (n) => (PARTS ? n.replace(/^edsl-agent-compare-/, 'edsl-agent-compare/') : n)
const ORIG = process.env.COMPARE_ORIG ?? path.join(process.env.PLUGINS_ROOT ?? '/mnt/d/dsh-plugins', 'dsh-agent-compare', '3.3.0', 'package', 'lib', 'host', 'index.js')

const turn = () => new Promise((r) => setImmediate(r))
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
// 放 sessionController 的子 fiber: 手写的 live 一直在, late 块随服务来去 (开头没有这个服务)
const LIVE = LATE ? 'edsl-agent-compare-late-sessionController' : 'edsl-agent-compare-live'
const NAMES = ['edsl-agent-compare', ...(LATE ? [] : [LIVE]), 'edsl-agent-compare-start', 'edsl-agent-compare-status',
  'edsl-agent-compare-ab', 'edsl-agent-compare-api']
const ROUTE = '/agent-compare/api'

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
  const commandTable = table('command')
  const routeTable = table('route')
  const tools = () => ({ register(def) { return toolTable.take(def.name, def) } })
  const commands = () => ({ register(def) { return commandTable.take(def.name, def) } })
  const webServer = () => ({ register(r) { return routeTable.take(r.path, r) } })
  const gate = { reject: false }
  const connection = { requestRejection: () => (gate.reject ? 'forbidden' : undefined) }
  const agentList = []
  const agents = { create() { throw new Error('the test starts no candidates') }, list: () => agentList }
  const listeners = (ev) => listenerCount(root, ev)
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === real(n) && !gone(f))
  const state = (n) => stateName(named(n).at(-1), n)
  return { root, fibers, settle, toolTable, commandTable, routeTable, tools, commands, webServer, gate, connection, agents, agentList, listeners, named, state }
}

const agentOf = (sid, origin) => ({
  id: `a-${sid}`,
  session: { id: sid, header: origin ? { origin } : {}, seq: 0, snapshotEvents: () => [] },
  ctx: { get: () => undefined },
})

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
const inc = incarnations(h.root) // 判断重载用化身, 不用 fiber 对象 (gen.mjs)
// 真的 HTTP 服务, 把请求交给当时登记在 /agent-compare/api 上的处理器 (原插件的处理器读 node 的 req/res)
const server = http.createServer((req, res) => {
  const r = h.routeTable.m.get(ROUTE)
  if (!r || r.kind !== 'prefix' || !req.url.startsWith(ROUTE + '/')) { res.writeHead(404); res.end(); return }
  Promise.resolve(r.handler(req, res)).catch((e) => { res.writeHead(599); res.end(String(e?.message)) })
})
await new Promise((r) => server.listen(0, '127.0.0.1', r))
const base = `http://127.0.0.1:${server.address().port}`
async function api(method, body = {}) {
  const res = await fetch(`${base}${ROUTE}/${method}`, { method: 'POST', body: JSON.stringify(body) })
  return { status: res.status, body: res.status === 404 ? null : await res.json() }
}

const svc = {
  tools: h.root.plugin(provider('tools', h.tools())),
  agents: h.root.plugin(provider('agents', h.agents)),
  commands: h.root.plugin(provider('commands', h.commands())),
  webServer: h.root.plugin(provider('webServer', h.webServer())),
  connection: h.root.plugin(provider('connection', h.connection)),
}
const c = h.root.plugin(toCordis(edsl_agent_compare))
await h.settle()
const fiber = (n) => inc(h.named(n).at(-1))
const outerFiber = fiber('edsl-agent-compare')

await check('装上: 外层与五个子 fiber ACTIVE; 两个工具、命令 /ab、前缀路由 /agent-compare/api、两个中间件式监听器', async () => {
  for (const n of NAMES) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.deepStrictEqual([...h.toolTable.m.keys()].sort(), ['agent_compare_start', 'agent_compare_status'])
  assert.deepStrictEqual([...h.commandTable.m.keys()], ['ab'])
  assert.deepStrictEqual([...h.routeTable.m.keys()], [ROUTE])
  assert.strictEqual(h.routeTable.m.get(ROUTE).kind, 'prefix')
  assert.strictEqual(h.listeners('system-prompt/assemble'), 1)
  assert.strictEqual(h.listeners('agent/pre-step'), 1)
})

await check('程序写出的工具与命令定义与原插件的逐字段相同 (只多出的是原插件的闭包)', async () => {
  const mod = await import(ORIG)
  const defs = []
  const injects = []
  const noop = () => {}
  const ctx = {
    get: (n) => (n === 'agents' ? h.agents : undefined),
    logger: { warn: noop, info: noop, error: noop, debug: noop },
    on: () => noop, effect: (f) => { f() }, inject: (names, cb) => { injects.push(cb) },
    tools: { register(d) { defs.push(d) } },
  }
  await mod.apply(ctx, {})
  for (const def of defs) {
    const mine = h.toolTable.m.get(def.name)
    assert.deepStrictEqual(Object.keys(mine).sort(), Object.keys(def).sort())
    for (const k of ['name', 'description', 'parameters']) assert.deepStrictEqual(mine[k], def[k], k)
    assert.deepStrictEqual(mine.output.schema, def.output.schema)
    assert.deepStrictEqual(Object.keys(mine.output).sort(), Object.keys(def.output).sort())
    assert.deepStrictEqual(await mine.output.render({}, { a: 1 }), def.output.render({}, { a: 1 }))
  }
  let cmd
  injects[0]({ commands: { register(d) { cmd = d } }, effect: (f) => { f() } })
  const mine = h.commandTable.m.get('ab')
  assert.deepStrictEqual(Object.keys(mine).sort(), Object.keys(cmd).sort())
  for (const k of ['name', 'description', 'input']) assert.deepStrictEqual(mine[k], cmd[k], k)
})

await check('工具、命令、路由共享同一个比较器; 路由用子 fiber 读到的 connection 鉴权; 非主对话被拒', async () => {
  const status = h.toolTable.m.get('agent_compare_status')
  assert.deepStrictEqual(await status.execute({}, { agent: agentOf('s1') }), { error: 'no such run' })
  assert.match((await status.execute({}, { agent: agentOf('s1', 'subagent') })).error, /delegated/)
  const start = h.toolTable.m.get('agent_compare_start')
  assert.match((await start.execute({ task: 'x' }, { agent: agentOf('s1', 'subagent') })).error, /cannot start another/)
  const ab = h.commandTable.m.get('ab')
  assert.deepStrictEqual(await ab.handler({ commandId: 'c', agent: agentOf('s1', 'subagent'), rawInput: '' }),
    { kind: 'error', text: '候选或子 Agent 不能再发起比较' })
  assert.deepStrictEqual(await api('version'), { status: 200, body: { ok: true, value: { pluginVersion: '3.3.0' } } })
  assert.strictEqual((await api('list', {})).body.ok, true)
  h.gate.reject = true
  assert.deepStrictEqual(await api('version'), { status: 403, body: { ok: false, error: 'forbidden' } })
  h.gate.reject = false
})

await check('调用期的服务: 没有 sessionController 时按 agents.list 找会话; 它出现只重载 live 子 fiber, 之后经它找会话', async () => {
  const before = Object.fromEntries(NAMES.map((n) => [n, fiber(n)]))
  assert.strictEqual((await api('preferences', { sessionId: 's2' })).status, 503)
  h.agentList.push(agentOf('s2'))
  const p = await api('preferences', { sessionId: 's2' })
  assert.strictEqual(p.status, 200)
  assert.strictEqual(p.body.ok, true)
  const asked = []
  svc.sessionController = h.root.plugin(provider('sessionController', {
    async resolveAgent(id) { asked.push(id); return { agent: agentOf(id) } },
  }))
  await h.settle()
  for (const n of NAMES) {
    assert.strictEqual(h.state(n), 'ACTIVE', n)
    if (n === LIVE) assert.notStrictEqual(fiber(n), before[n], 'live 重载了')
    else assert.strictEqual(fiber(n), before[n], `${n} 没动`)
  }
  assert.strictEqual((await api('preferences', { sessionId: 's3' })).status, 200)
  assert.deepStrictEqual(asked, ['s3'])
  if (LATE) assert.strictEqual(h.state(LIVE), 'ACTIVE')
  svc.sessionController.dispose()
  await h.settle()
  if (LATE) assert.strictEqual(h.state(LIVE), 'PENDING')
  assert.strictEqual((await api('preferences', { sessionId: 's4' })).status, 503)
  assert.deepStrictEqual(asked, ['s3'])
})

await check('tools、commands、webServer 消失: 各只停下对应的子 fiber, 外层的比较器不动; 回来后恢复', async () => {
  svc.tools.dispose()
  await h.settle()
  assert.strictEqual(h.state('edsl-agent-compare-start'), 'PENDING')
  assert.strictEqual(h.state('edsl-agent-compare-status'), 'PENDING')
  assert.strictEqual(h.toolTable.m.size, 0)
  assert.strictEqual(fiber('edsl-agent-compare'), outerFiber)
  assert.strictEqual((await api('version')).status, 200)
  svc.tools = h.root.plugin(provider('tools', h.tools()))
  svc.commands.dispose()
  svc.webServer.dispose()
  await h.settle()
  assert.strictEqual(h.state('edsl-agent-compare-ab'), 'PENDING')
  assert.strictEqual(h.state('edsl-agent-compare-api'), 'PENDING')
  assert.strictEqual(h.commandTable.m.size + h.routeTable.m.size, 0)
  assert.strictEqual(h.toolTable.m.size, 2)
  if (!LATE) assert.strictEqual(h.state(LIVE), 'ACTIVE')
  else assert.strictEqual(h.state('edsl-agent-compare-late-commands'), 'PENDING')
  assert.strictEqual(fiber('edsl-agent-compare'), outerFiber)
  svc.commands = h.root.plugin(provider('commands', h.commands()))
  svc.webServer = h.root.plugin(provider('webServer', h.webServer()))
  await h.settle()
  for (const n of NAMES) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.strictEqual(fiber('edsl-agent-compare'), outerFiber)
  assert.strictEqual((await api('version')).status, 200)
})

await check('卸载: 工具、命令、路由、监听器都没有残留; 旧的处理器调用即抛错', async () => {
  const oldTool = h.toolTable.m.get('agent_compare_status')
  const oldCmd = h.commandTable.m.get('ab')
  const oldRoute = h.routeTable.m.get(ROUTE)
  c.dispose()
  await h.settle()
  assert.strictEqual(h.toolTable.m.size + h.commandTable.m.size + h.routeTable.m.size, 0)
  assert.strictEqual(h.listeners('system-prompt/assemble') + h.listeners('agent/pre-step'), 0)
  await assert.rejects(async () => oldTool.execute({}, { agent: agentOf('s1') }))
  await assert.rejects(async () => oldCmd.handler({ agent: agentOf('s1', 'subagent') }))
  assert.throws(() => oldRoute.handler({}, {}))
})

await check('工具名被占时装上: 只有那个工具的子 fiber FAILED, 另一个工具、/ab、路由照常; 原插件同样情形整个 FAILED', async () => {
  const release = h.toolTable.take('agent_compare_start', { name: 'agent_compare_start', squatter: true })
  const c2 = h.root.plugin(toCordis(edsl_agent_compare))
  await h.settle()
  assert.strictEqual(h.state('edsl-agent-compare-start'), 'FAILED')
  for (const n of NAMES.filter((x) => x !== 'edsl-agent-compare-start')) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.ok(h.toolTable.m.has('agent_compare_status'))
  assert.ok(h.commandTable.m.has('ab'))
  assert.strictEqual((await api('version')).status, 200)
  c2.dispose()
  await h.settle()
  assert.strictEqual(h.commandTable.m.size + h.routeTable.m.size, 0)
  const mod = await import(ORIG)
  const o = h.root.plugin(mod, {})
  await h.settle()
  assert.strictEqual(h.state('agent-compare'), 'FAILED')
  assert.strictEqual(h.commandTable.m.size + h.routeTable.m.size, 0)
  assert.ok(!h.toolTable.m.has('agent_compare_status'))
  o.dispose()
  release()
  await h.settle()
  assert.strictEqual(h.toolTable.m.size + h.listeners('system-prompt/assemble') + h.listeners('agent/pre-step'), 0)
})

out(`${checks} checks passed`)
server.close()
process.exit(0)
