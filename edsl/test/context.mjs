// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/context.mjs
// dsh-context 0.87.1 宿主半侧的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/context 装) 在真实的 Cordis 上, 宿主服务是桩.
// 业务逻辑是原插件的发布包, 从 $PLUGINS_ROOT/dsh-context/0.87.1/package 读 (或 $CONTEXT_ORIG).
// 检查: 登记与原插件相同 (15 条路由, 3 个投影, 2 个提示段, 6 个监听器, agent/pre-step 排在最前); 原插件读的服务都声明了;
// 工具归因不运行 (tools.register 不被替换, 没有 internal/get 监听); 卸载无残留 (路由, 投影, 段, 监听, 计时器);
// 再装; 撞名时只有那一条路由的子 fiber FAILED, 别的照常, 服务换实例后恢复; 可选依赖出现时重载.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, STATES, dshRoot, gone, hooks, listeners as listenerCount, stateName, loadLog } from './gen.mjs'

process.env.DSH_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-context-'))
// 原插件的版本路由与价格表会去请求 npm 与 DeepSeek 的接口: 一律答 503, 不连外网
globalThis.fetch = async () => new Response('', { status: 503 })
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { edsl_context } = require('../out/racket/dsh.js')
const engine = require('../dsh/context/engine.cjs')

const turn = () => new Promise((r) => setImmediate(r))
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
const timeouts = () => process.getActiveResourcesInfo().filter((x) => x === 'Timeout').length

const API = '/api/dsh-context/'
const ROUTES = ['version', 'balance', 'recom', 'skills', 'fleet', 'attachment', 'facts', 'history', 'backfill',
  'detail', 'delta', 'commands', 'heads', 'snapshot', 'overview'].map((r) => API + r).sort()
const PROJECTIONS = ['contextActivity', 'contextHeaders', 'contextTimeline']
const SECTIONS = ['dsh-context:prompt-prefix', 'dsh-context:prompt-suffix']
const CHILDREN = ['version', 'balance', 'recom', 'skills', 'fleet', 'attachment', 'detail', 'delta', 'facts', 'history',
  'commands', 'heads', 'sweep', 'backfill', 'backfill-runner', 'snapshot', 'overview', 'prompt'].map((n) => `edsl-context-${n}`)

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
  // connection.fetch.register: 精确路径, 重名抛错 (同 dsh 的 rpc-host.ts)
  const routes = new Map()
  const connection = {
    fetch: {
      register(r) {
        if (routes.has(r.path)) throw new Error(`connection: exact Fetch route "${r.path}" is already registered`)
        routes.set(r.path, r)
        return () => { if (routes.get(r.path) === r) routes.delete(r.path) }
      },
    },
  }
  // sessionProjections.register: 按 key 引用计数共享, 异步交出句柄 (同 session-projection 的 register)
  const projections = new Map(), handles = []
  const sessionProjections = {
    register(def) {
      const cur = projections.get(def.key)
      if (cur && cur.def.stateVersion !== def.stateVersion) throw new Error(`stateVersion mismatch on ${def.key}`)
      if (cur) cur.refs++; else projections.set(def.key, { def, refs: 1 })
      let live = true
      const handle = {
        async dispose() {
          if (!live) return
          live = false
          const e = projections.get(def.key)
          if (--e.refs === 0) projections.delete(def.key)
        },
        stateOf: () => undefined,
      }
      // 拿一个对象去兑现 promise 时要读它的 then: 宿主这边一次 (Promise.resolve), 改写的 onHandle 兑现原插件
      // register 拿到的那个 promise 又一次。所以读了两次, 就说明句柄交到了原插件手里
      let reads = 0
      Object.defineProperty(handle, 'then', { get() { reads++; return undefined } })
      handles.push({ key: def.key, reads: () => reads })
      return Promise.resolve(handle)
    },
    snapshot: async () => undefined,
    restore: () => undefined,
    hydrate: () => undefined,
  }
  // systemPrompt.section: 按段名登记, 返回 disposer
  const sections = new Map()
  const systemPrompt = {
    getSectionOrder: (name) => ({ HARNESS_IDENTITY: 100, DEPLOYMENT_PERSONA_SUFFIX: 900 })[name] ?? 500,
    section(def) {
      if (!Number.isFinite(def.order)) throw new TypeError(`prompt section "${def.name}" order must be a finite number`)
      const list = sections.get(def.name) ?? []
      list.push(def)
      sections.set(def.name, list)
      return () => { list.splice(list.indexOf(def), 1); if (list.length === 0) sections.delete(def.name) }
    },
  }
  // tools: 只用来检查归因不替换 register
  const toolsRegister = () => () => {}
  const tools = { register: toolsRegister, layers: { global: { tools: { entries: () => [] } } } }
  const values = {
    connection, sessionProjections, systemPrompt, tools,
    sessions: { get: () => undefined },
    sessionQuery: { listSessions: async () => [], observeSession: async () => undefined },
    sessionProjectionCache: { cachedSnapshot: async () => undefined, coldSnapshot: async () => undefined },
    sessionPersistence: { open: async () => undefined },
    storageDomain: { get: () => undefined },
  }
  const svc = {}
  for (const [k, v] of Object.entries(values)) svc[k] = root.plugin(provider(k, v))
  const listeners = (ev) => listenerCount(root, ev)
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && !gone(f))
  // 有可选依赖的插件是外壳加内层 (适配层的 makeShell), 看最内层的那个
  const state = (n) => stateName(named(n).at(-1), n)
  const post = (p, body = {}) => routes.get(p).fetch(new Request('http://x' + p, { method: 'POST', body: JSON.stringify(body) }))
  return { root, fibers, settle, routes, projections, handles, sections, tools, toolsRegister, values, svc, listeners, named, state, post }
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
// 已有的一个 agent/pre-step 监听器: 原插件用 prepend 排在它前面
const hostPreStep = async (_input, next) => next()
h.root.on('agent/pre-step', hostPreStep)
const t0 = timeouts()
const dumpLoads = loadLog(h.root)
const c = h.root.plugin(toCordis(edsl_context))
await h.settle()
dumpLoads()

await check('装上: 外层与十八个子 fiber ACTIVE; 15 条路由, 3 个投影 (句柄交回), 2 个提示段, 6 个监听器', () => {
  assert.strictEqual(h.state('edsl-context'), 'ACTIVE')
  for (const n of CHILDREN) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.deepStrictEqual([...h.routes.keys()].sort(), ROUTES)
  for (const r of h.routes.values()) {
    assert.deepStrictEqual(r.methods, ['POST'])
    assert.strictEqual(r.requestBody, 'buffered')
  }
  assert.deepStrictEqual([...h.projections.keys()].sort(), PROJECTIONS)
  assert.deepStrictEqual([...h.projections.values()].map((e) => e.def.stateVersion).sort((a, b) => a - b), [1, 7, 47])
  assert.deepStrictEqual(h.handles.map((x) => [x.key, x.reads()]).sort(), PROJECTIONS.map((k) => [k, 2]))
  assert.deepStrictEqual([...h.sections.keys()].sort(), SECTIONS)
  assert.strictEqual(h.sections.get('dsh-context:prompt-prefix')[0].order < 100, true)
  assert.strictEqual(h.listeners('agent/pre-step'), 2)
  assert.strictEqual(h.listeners('session/event'), 1)
  assert.strictEqual(h.listeners('session/disposed'), 3)
  assert.strictEqual(h.listeners('session/created'), 1)
})

await check('原插件读到的服务都在程序里声明了: 每条路由各调两次 (空请求、带会话 id) 之后, 没有读作缺席的名字', async () => {
  let timer
  const late = new Promise((r) => { timer = setTimeout(r, 1500, 'timeout') })
  for (const p of ROUTES)
    for (const body of [{}, { sessionId: 's1', id: 's1' }])
      await Promise.race([Promise.resolve(h.post(p, body)).catch(() => {}), late])
  clearTimeout(timer)
  assert.deepStrictEqual(engine.undeclared(), [])
})

await check('工具归因不运行: tools.register 没被替换, 没有 internal/get 监听', () => {
  assert.strictEqual(h.tools.register, h.toolsRegister)
  assert.strictEqual(h.listeners('internal/get'), 0)
})

await check('业务照常: backfill 路由应答, agent/pre-step 在宿主的监听器之前看到决定并补上消息 id', async () => {
  const res = await h.post(API + 'backfill')
  assert.strictEqual(res.status, 200)
  const body = await res.json()
  assert.strictEqual(body.ok, true)
  const [first, second] = hooks(h.root, 'agent/pre-step')
  assert.strictEqual(second.callback.name, 'hostPreStep')   // Cordis 存的是同名的包装
  const decision = await first.callback({}, async () => ({ kind: 'enter', messages: [{ role: 'user' }] }))
  assert.strictEqual(typeof decision.messages[0].id, 'string')
})

await check('调用期读的可选服务出现 (settings): 外层重载, 登记照旧; 旧处理器调用即抛错', async () => {
  const old = h.routes.get(API + 'backfill').fetch
  const s = h.root.plugin(provider('settings', { get: () => undefined }))
  await h.settle()
  assert.deepStrictEqual([...h.routes.keys()].sort(), ROUTES)
  assert.notStrictEqual(h.routes.get(API + 'backfill').fetch, old)
  await assert.rejects(async () => old(new Request('http://x/', { method: 'POST', body: '{}' })))
  assert.deepStrictEqual([...h.projections.keys()].sort(), PROJECTIONS)
  for (const e of h.projections.values()) assert.strictEqual(e.refs, 1)
  s.dispose()
  await h.settle()
  assert.deepStrictEqual([...h.routes.keys()].sort(), ROUTES)
})

await check('卸载: 路由, 投影, 段, 监听器, 计时器都没有残留', async () => {
  c.dispose()
  await h.settle()
  assert.strictEqual(h.routes.size, 0)
  assert.strictEqual(h.projections.size, 0)
  assert.strictEqual(h.sections.size, 0)
  assert.strictEqual(h.listeners('agent/pre-step'), 1)
  for (const ev of ['session/event', 'session/disposed', 'session/created']) assert.strictEqual(h.listeners(ev), 0, ev)
  assert.strictEqual(timeouts(), t0)
})

await check('再装: 全部重新登记; 再卸载无残留', async () => {
  const c2 = h.root.plugin(toCordis(edsl_context))
  await h.settle()
  assert.deepStrictEqual([...h.routes.keys()].sort(), ROUTES)
  assert.deepStrictEqual([...h.projections.keys()].sort(), PROJECTIONS)
  c2.dispose()
  await h.settle()
  assert.strictEqual(h.routes.size + h.projections.size + h.sections.size, 0)
  assert.strictEqual(timeouts(), t0)
})

await check('facts 被占时装上: 只有 facts 的子 fiber FAILED, 别的 14 条路由照常; connection 换实例后恢复', async () => {
  const squat = h.values.connection.fetch.register({ path: API + 'facts', methods: ['POST'], requestBody: 'buffered', fetch: () => new Response('squat') })
  const c3 = h.root.plugin(toCordis(edsl_context))
  await h.settle()
  assert.strictEqual(h.state('edsl-context-facts'), 'FAILED')
  for (const n of CHILDREN.filter((n) => n !== 'edsl-context-facts')) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.strictEqual(await (await h.post(API + 'facts')).text(), 'squat')
  assert.deepStrictEqual([...h.routes.keys()].sort(), ROUTES)
  assert.strictEqual((await h.post(API + 'backfill')).status, 200)
  squat()
  h.svc.connection.dispose()
  await h.settle()
  h.svc.connection = h.root.plugin(provider('connection', h.values.connection))
  await h.settle()
  assert.strictEqual(h.state('edsl-context-facts'), 'ACTIVE')
  assert.deepStrictEqual([...h.routes.keys()].sort(), ROUTES)
  assert.notStrictEqual(await (await h.post(API + 'facts')).text(), 'squat')
  c3.dispose()
  await h.settle()
  assert.strictEqual(h.routes.size + h.projections.size + h.sections.size, 0)
})

fs.rmSync(process.env.DSH_HOME, { recursive: true, force: true })
out(`${checks} checks passed`)
process.exit(0)
