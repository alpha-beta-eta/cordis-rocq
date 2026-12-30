// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/skills.mjs
// @michengai/dsh-skills-manager 1.5.0 宿主半侧的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/skills 装) 在真实的 Cordis 上,
// 宿主服务是桩. 业务逻辑是原插件的发布包, 从 $PLUGINS_ROOT/michengai__dsh-skills-manager/1.5.0/package 读 (或 $SM_ORIG).
// 检查: 登记工具、48 条路由、全局 provider、每个已有 agent 上的 provider; 工具定义与原插件逐字段相同; 建技能经共享的
// 管理器写盘, 之后经 events 的发射器发 commands/change; 守卫要确认, sandboxPolicy (调用期读) 给 danger-full-access 时放行,
// 它出现只重载 live; agent 来去时 provider 跟着登记与撤销; tools、skills、connection 消失各只停下对应的子 fiber; 工具名被占
// 只坏工具子 fiber, 原插件整个失败; 卸载无残留.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { createRequire } from 'node:module'
import { pathToFileURL } from 'node:url'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, STATES, dshRoot, gone, hooks, listeners as listenerCount, stateName, incarnations } from './gen.mjs'

process.env.DSH_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-skills-'))
process.env.HOME = process.env.USERPROFILE = process.env.DSH_HOME
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
// SM_LATE=1: 调用期的服务用 #:late 的那一版 (edsl/racket/parts/late-dsh.rkt): 没有手写的 live, 每个服务一个 late-* 块, 在场的才 ACTIVE
const LATE = process.env.SM_LATE === '1'
const { edsl_skills_manager } = require(LATE ? '../out/racket/late-dsh.js' : '../out/racket/dsh.js')
const sub = (n) => `edsl-skills-manager${LATE ? '/' : '-'}${n}`
const ORIG = process.env.SM_ORIG ?? path.join(process.env.PLUGINS_ROOT ?? '/mnt/d/dsh-plugins', 'michengai__dsh-skills-manager', '1.5.0', 'package', 'lib', 'index.js')
process.env.SM_ORIG = ORIG

const turn = () => new Promise((r) => setImmediate(r))
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
// 放 sandboxPolicy 的子 fiber: 手写的 live 一直在, late 块随服务来去 (开头没有这个服务)
const LIVE = sub(LATE ? 'late-sandboxPolicy' : 'live')
const NAMES = ['edsl-skills-manager', ...(LATE ? [] : [LIVE]), sub('tool'), sub('provider'), sub('routes')]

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
  const providers = new Set()
  const skillsService = (set) => ({ registerProvider(f) { const e = { f }; set.add(e); return () => set.delete(e) } })
  const tools = () => ({ register(def) { return toolTable.take(def.name, def) } })
  const connection = () => ({ fetch: { register(route) { return fetchTable.take(route.path, route) } } })
  const agentList = []
  const agentOf = (id) => {
    const own = new Set()
    return { id, own, ctx: { get: (n) => (n === 'skills' ? skillsService(own) : undefined) }, session: { id: `s-${id}`, header: {} } }
  }
  const agents = { list: () => agentList }
  const sessions = { list: () => [], get: () => undefined }
  const listeners = (ev) => listenerCount(root, ev)
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && !gone(f))
  const state = (n) => stateName(named(n).at(-1), n)
  return { root, fibers, settle, toolTable, fetchTable, providers, skillsService, tools, connection, agentList, agentOf, agents, sessions, listeners, named, state }
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
const a1 = h.agentOf('a1')
h.agentList.push(a1)
const svc = {
  tools: h.root.plugin(provider('tools', h.tools())),
  connection: h.root.plugin(provider('connection', h.connection())),
  skills: h.root.plugin(provider('skills', h.skillsService(h.providers))),
  sessions: h.root.plugin(provider('sessions', h.sessions)),
  agents: h.root.plugin(provider('agents', h.agents)),
}
const c = h.root.plugin(toCordis(edsl_skills_manager))
await h.settle()
const inc = incarnations(h.root) // 判断重载用化身, 不用 fiber 对象 (gen.mjs)
const fiber = (n) => inc(h.named(n).at(-1))
const outerFiber = fiber('edsl-skills-manager')
const EVENTS = ['agent-preset/selected', 'agent/created', 'agent/disposed', 'tools/pre-execute']

await check('装上: 外层与各子 fiber ACTIVE; 工具 create_skill、48 条路由、一个全局 provider、已有 agent 上一个 provider、四个监听器', async () => {
  for (const n of NAMES) assert.strictEqual(h.state(n), 'ACTIVE', n)
  // #:late: 在场的 sessions 已取到, 不在的各自等着, 不影响别的
  if (LATE) for (const [k, st] of [['sessions', 'ACTIVE'], ['workspaceRegistry', 'PENDING'], ['agentPresets', 'PENDING'], ['sandboxPolicy', 'PENDING'], ['sessionProjections', 'PENDING']]) assert.strictEqual(h.state(sub(`late-${k}`)), st, k)
  assert.deepStrictEqual([...h.toolTable.m.keys()], ['create_skill'])
  assert.strictEqual(h.fetchTable.m.size, 48)
  assert.ok(h.fetchTable.m.has('/api/michengai/dsh-skills-manager/state'))
  assert.strictEqual(h.providers.size, 1)
  assert.strictEqual(a1.own.size, 1)
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 1, ev)
})

await check('程序写出的工具定义、48 条路由的方法与请求体方式都与原插件的逐字段相同 (只多出的是原插件的闭包)', async () => {
  const mod = await import(pathToFileURL(ORIG).href)
  let def
  const routes = []
  const noop = () => {}
  mod.apply({ get: () => undefined, on: () => noop, effect: (f) => { f() }, emit: noop, logger: { warn: noop },
    skills: { registerProvider: () => noop }, tools: { register(d) { def = d } }, connection: { fetch: { register(r) { routes.push(r); return noop } } } }, undefined)
  const plain = ({ fetch, ...r }) => r
  assert.deepStrictEqual([...h.fetchTable.m.values()].map(plain), routes.map(plain))
  const mine = h.toolTable.m.get('create_skill')
  assert.deepStrictEqual(Object.keys(mine).sort(), Object.keys(def).sort())
  for (const k of ['name', 'description', 'parameters']) assert.deepStrictEqual(mine[k], def[k], k)
  assert.deepStrictEqual(mine.output.schema, def.output.schema)
  assert.deepStrictEqual(await mine.output.render({}, { name: 'x', path: '/p' }), def.output.render({}, { name: 'x', path: '/p' }))
  assert.deepStrictEqual(await mine.presentCall({ name: 'x' }), def.presentCall({ name: 'x' }))
})

await check('建技能: 经共享的管理器写进 DSH_HOME/skills, 之后经 events 的发射器发 commands/change; 路由 /state 列出它', async () => {
  const seen = []
  const off = h.root.on('commands/change', () => seen.push('commands/change'))
  const r = await h.toolTable.m.get('create_skill').execute({ name: 'Edsl Probe', description: 'probe skill', body: '# probe\n' })
  assert.notStrictEqual(r?.ok, false, JSON.stringify(r))
  assert.ok(fs.existsSync(r.path), r.path)
  assert.deepStrictEqual(seen, ['commands/change'])
  off()
  const res = await h.fetchTable.m.get('/api/michengai/dsh-skills-manager/state').fetch(new Request('http://dsh.internal/api/michengai/dsh-skills-manager/state'))
  assert.strictEqual(res.status, 200)
  assert.match(await res.text(), /edsl-probe/)
})

await check('守卫: 平常要用户确认; sandboxPolicy (调用期读) 出现只重载 live, 给 danger-full-access 时放行; sessions 不在时手写的 live 一起停下, #:late 不受影响; 消失后又要确认', async () => {
  const guard = hooks(h.root, 'tools/pre-execute').map((x) => x.callback ?? x)[0]
  const exec = { name: 'create_skill', agent: { session: { header: {} } } }
  assert.strictEqual((await guard(exec, () => 'next')).kind, 'ask')
  assert.strictEqual(await guard({ name: 'other' }, () => 'next'), 'next')
  const before = Object.fromEntries(NAMES.map((n) => [n, fiber(n)]))
  svc.sandboxPolicy = h.root.plugin(provider('sandboxPolicy', { resolve: () => ({ mode: 'danger-full-access' }) }))
  await h.settle()
  for (const n of NAMES) {
    assert.strictEqual(h.state(n), 'ACTIVE', n)
    if (n === LIVE) assert.notStrictEqual(fiber(n), before[n])
    else assert.strictEqual(fiber(n), before[n], `${n} 没动`)
  }
  if (LATE) assert.strictEqual(h.state(LIVE), 'ACTIVE')
  assert.strictEqual(await guard(exec, () => 'next'), 'next')
  // sessions 不在: 手写的 live 必需它, 于是 sandboxPolicy 也取不到; #:late 各管各的, 照常放行
  svc.sessions.dispose()
  await h.settle()
  assert.strictEqual(fiber('edsl-skills-manager'), before['edsl-skills-manager'])
  if (LATE) assert.strictEqual(await guard(exec, () => 'next'), 'next')
  else assert.strictEqual((await guard(exec, () => 'next')).kind, 'ask')
  svc.sessions = h.root.plugin(provider('sessions', h.sessions))
  await h.settle()
  assert.strictEqual(await guard(exec, () => 'next'), 'next')
  svc.sandboxPolicy.dispose()
  await h.settle()
  if (LATE) assert.strictEqual(h.state(LIVE), 'PENDING')
  assert.strictEqual((await guard(exec, () => 'next')).kind, 'ask')
})

await check('agent 来去: agent/created 时在它的 skills 上登记 provider, agent/disposed 时撤销', async () => {
  const a2 = h.agentOf('a2')
  h.root.emit('agent/created', { agent: a2 })
  assert.strictEqual(a2.own.size, 1)
  h.root.emit('agent/disposed', { agent: a2 })
  assert.strictEqual(a2.own.size, 0)
})

await check('tools、skills、connection 消失: 各只停下对应的子 fiber, 外层与别的子 fiber 不动; 回来后恢复', async () => {
  for (const [name, child, gone] of [
    ['tools', sub('tool'), () => h.toolTable.m.size === 0 && h.listeners('tools/pre-execute') === 0],
    ['skills', sub('provider'), () => h.providers.size === 0],
    ['connection', sub('routes'), () => h.fetchTable.m.size === 0],
  ]) {
    svc[name].dispose()
    await h.settle()
    assert.strictEqual(h.state(child), 'PENDING', child)
    assert.ok(gone(), `${name} 的登记撤下`)
    for (const n of NAMES.filter((x) => x !== child)) assert.strictEqual(h.state(n), 'ACTIVE', `${n} (${name} 消失时)`)
    assert.strictEqual(fiber('edsl-skills-manager'), outerFiber)
    assert.strictEqual(a1.own.size, 1)
    svc[name] = h.root.plugin(provider(name, name === 'tools' ? h.tools() : name === 'skills' ? h.skillsService(h.providers) : h.connection()))
    await h.settle()
    for (const n of NAMES) assert.strictEqual(h.state(n), 'ACTIVE', n)
  }
  assert.strictEqual(h.toolTable.m.size + h.providers.size + h.fetchTable.m.size, 1 + 1 + 48)
})

await check('卸载: 工具、路由、两层 provider、监听器都没有残留; 旧的工具与路由调用即抛错', async () => {
  const oldTool = h.toolTable.m.get('create_skill')
  const oldRoute = h.fetchTable.m.get('/api/michengai/dsh-skills-manager/state')
  c.dispose()
  await h.settle()
  assert.strictEqual(h.toolTable.m.size + h.fetchTable.m.size + h.providers.size + a1.own.size, 0)
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 0, ev)
  await assert.rejects(async () => oldTool.execute({ name: 'x', description: 'x', body: 'x' }))
  await assert.rejects(async () => oldRoute.fetch(new Request('http://dsh.internal/x')))
})

await check('工具名被占时装上: 只有工具子 fiber FAILED, 路由、provider、监听器照常; 原插件同样情形整个 FAILED, 什么都不在', async () => {
  const release = h.toolTable.take('create_skill', { name: 'create_skill', squatter: true })
  const c2 = h.root.plugin(toCordis(edsl_skills_manager))
  await h.settle()
  assert.strictEqual(h.state(sub('tool')), 'FAILED')
  for (const n of NAMES.filter((x) => x !== sub('tool'))) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.strictEqual(h.fetchTable.m.size, 48)
  assert.strictEqual(h.providers.size, 1)
  assert.strictEqual(a1.own.size, 1)
  c2.dispose()
  await h.settle()
  const o = h.root.plugin(await import(pathToFileURL(ORIG).href), {})
  await h.settle()
  assert.strictEqual(STATES[o.state], 'FAILED')
  assert.strictEqual(h.fetchTable.m.size + h.providers.size + a1.own.size, 0)
  o.dispose()
  release()
  await h.settle()
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 0, ev)
})

out(`${checks} checks passed`)
process.exit(0)
