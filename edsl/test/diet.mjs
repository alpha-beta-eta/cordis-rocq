// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/diet.mjs
// dsh-token-diet 0.1.0 宿主半侧的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/diet 装) 在真实的 Cordis 上, 宿主服务是桩.
// 业务逻辑是原插件的发布包, 从 $PLUGINS_ROOT/dsh-token-diet/0.1.0/package 读 (或 $DIET_ORIG).
// 检查: 没有 connection 时载体是 webServer 的 prefix 路由, 有了就换成 RPC 通道, 消失时退回路由, 都只重载载体;
// 通道与守卫共享原插件的同一个预算服务; 晚到的 sessionPersistence 让外层重载并扫描; 卸载无残留; 再装;
// 通道被占时只有载体失败, 监听器照常, 占位撤走、webServer 换实例后恢复.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, STATES, dshRoot, gone, hooks, listeners as listenerCount, incarnations, stateName } from './gen.mjs'

process.env.DSH_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-diet-'))
// 原插件的价格表与汇率会去请求 models.dev 与汇率源: 一律答 503, 不连外网
let fetches = 0
globalThis.fetch = async () => { fetches++; return new Response('', { status: 503 }) }
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { edsl_token_diet } = require('../out/racket/dsh.js')

const turn = () => new Promise((r) => setImmediate(r))
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
const EVENTS = ['session/event', 'session/created', 'agent/pre-step']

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
  // webServer 的 prefix 路由与 connection 的 RPC 通道共用一张表: 宿主的 rpc.handle 用调用者的 webServer 登记同一条
  // prefix 路由 (client/connection/src/rpc-host.ts), 所以通道与路由同名即撞
  const prefixes = new Map()
  const take = (p, entry) => {
    if (prefixes.has(p)) throw new Error(`duplicate prefix route "${p}"`)
    prefixes.set(p, entry)
    return () => { if (prefixes.get(p) === entry) prefixes.delete(p) }
  }
  const webServer = () => ({
    host: '127.0.0.1',
    register(route) {
      if (route.kind !== 'prefix') throw new Error(`unexpected route kind ${route.kind}`)
      return take(route.path, { kind: 'route', handler: route.handler })
    },
  })
  const connection = {
    rpc: {
      handle(channel, handler) { return take(channel, { kind: 'rpc', handler }) },
    },
  }
  const listed = []
  const sessionPersistence = { list: async () => { listed.push(1); return [] }, open: async () => undefined }
  const listeners = (ev) => listenerCount(root, ev)
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && !gone(f))
  // 有可选依赖的插件是外壳加内层 (适配层的 makeShell), 看最内层的那个
  const state = (n) => stateName(named(n).at(-1), n)
  return { root, fibers, settle, prefixes, webServer, connection, sessionPersistence, listed, listeners, named, state }
}

// webServer 的 prefix 路由: 按原插件的信任栅栏造一个本机 POST
async function viaRoute(handler, endpoint, payload = {}) {
  const body = Buffer.from(JSON.stringify({ type: 'client-request', method: endpoint, rpcId: 7, payload }))
  const request = {
    method: 'POST',
    url: `/token-diet/${endpoint}`,
    headers: { host: '127.0.0.1:7777', 'content-type': 'application/json' },
    async *[Symbol.asyncIterator]() { yield body },
  }
  const res = { status: 0, body: '', headersSent: false, writeHead(s) { this.status = s; this.headersSent = true }, end(b) { this.body = b ?? '' } }
  await handler(request, res)
  assert.strictEqual(res.status, 200, res.body)
  return JSON.parse(res.body).result
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
const inc = incarnations(h.root) // 判断重载用化身, 不用 fiber 对象 (gen.mjs)
const ws = h.root.plugin(provider('webServer', h.webServer()))
const c = h.root.plugin(toCordis(edsl_token_diet))
await h.settle()

const outer = () => inc(h.named('edsl-token-diet').at(-1))
let outerFiber = outer()

await check('装上 (没有 connection): 外层与载体 ACTIVE; 载体是 webServer 的 prefix 路由 /token-diet; 三个监听器', async () => {
  assert.strictEqual(h.state('edsl-token-diet'), 'ACTIVE')
  assert.strictEqual(h.state('edsl-token-diet-carrier'), 'ACTIVE')
  assert.deepStrictEqual([...h.prefixes.keys()], ['/token-diet'])
  assert.strictEqual(h.prefixes.get('/token-diet').kind, 'route')
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 1, ev)
  const r = await viaRoute(h.prefixes.get('/token-diet').handler, 'indexStatus')
  assert.strictEqual(r.ok, true)
})

await check('connection 出现: 只有载体重载, 换成 RPC 通道 (先撤路由再登记, 不撞); 外层与监听器不动', async () => {
  const before = h.listeners('agent/pre-step')
  const conn = h.root.plugin(provider('connection', h.connection))
  await h.settle()
  assert.strictEqual(h.state('edsl-token-diet-carrier'), 'ACTIVE')
  assert.strictEqual(h.prefixes.get('/token-diet').kind, 'rpc')
  assert.strictEqual(outer(), outerFiber, '外层没有重载')
  assert.strictEqual(h.listeners('agent/pre-step'), before)
  const r = await h.prefixes.get('/token-diet').handler('indexStatus', {})
  assert.strictEqual(r.ok, true)
  h.conn = conn
})

await check('通道与守卫共享同一个预算服务: 预算为 0 的会话被守卫挂起, 经通道 dismissBudget 放行即拒绝这一步', async () => {
  const rpc = h.prefixes.get('/token-diet').handler
  assert.strictEqual((await rpc('setBudget', { sessionId: 's1', limit: 0, currency: 'USD' })).ok, true)
  const [preStep] = hooks(h.root, 'agent/pre-step').map((x) => x.callback ?? x)
  let proceeded = false
  const ac = new AbortController()
  const verdict = preStep({ agent: { id: 's1' }, signal: ac.signal }, async () => { proceeded = true })
  await new Promise((r) => setTimeout(r, 50))
  assert.strictEqual((await rpc('dismissBudget', { sessionId: 's1' })).ok, true)
  assert.deepStrictEqual(await verdict, { kind: 'reject' })
  assert.strictEqual(proceeded, false)
  // 没有预算的会话照常放行
  await preStep({ agent: { id: 's2' }, signal: ac.signal }, async () => { proceeded = true })
  assert.strictEqual(proceeded, true)
})

await check('connection 消失: 载体退回 webServer 路由 (原插件留着指向旧 connection 的 disposer); 外层不动', async () => {
  h.conn.dispose()
  await h.settle()
  assert.strictEqual(h.state('edsl-token-diet-carrier'), 'ACTIVE')
  assert.strictEqual(h.prefixes.get('/token-diet').kind, 'route')
  assert.strictEqual(outer(), outerFiber)
})

await check('sessionPersistence 晚到: 外层重载 (原插件这时永远不扫描), 新的索引读它; 载体随之重载', async () => {
  const sp = h.root.plugin(provider('sessionPersistence', h.sessionPersistence))
  await h.settle()
  await new Promise((r) => setTimeout(r, 100))
  assert.strictEqual(h.state('edsl-token-diet'), 'ACTIVE')
  assert.notStrictEqual(outer(), outerFiber, '外层重载了')
  outerFiber = outer()
  assert.ok(h.listed.length >= 1, '新的索引调用了 sessionPersistence.list')
  assert.strictEqual(h.state('edsl-token-diet-carrier'), 'ACTIVE')
  assert.deepStrictEqual([...h.prefixes.keys()], ['/token-diet'])
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 1, ev)
  h.sp = sp
})

await check('卸载: 路由与通道, 监听器都没有残留; 旧处理器调用即抛错', async () => {
  const old = h.prefixes.get('/token-diet').handler
  c.dispose()
  await h.settle()
  assert.strictEqual(h.prefixes.size, 0)
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 0, ev)
  await assert.rejects(async () => old({}, {}))
})

const c2 = h.root.plugin(toCordis(edsl_token_diet))
await h.settle()
await check('再装: 全部重新登记; 再卸载无残留', async () => {
  assert.strictEqual(h.state('edsl-token-diet-carrier'), 'ACTIVE')
  assert.deepStrictEqual([...h.prefixes.keys()], ['/token-diet'])
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 1, ev)
  c2.dispose()
  await h.settle()
  assert.strictEqual(h.prefixes.size, 0)
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 0, ev)
})

await check('通道被占时装上: 只有载体 FAILED, 外层与监听器照常; 占位撤走、webServer 换实例后恢复', async () => {
  const release = h.prefixes.set('/token-diet', { kind: 'squatter' }) && (() => h.prefixes.delete('/token-diet'))
  const c3 = h.root.plugin(toCordis(edsl_token_diet))
  await h.settle()
  assert.strictEqual(h.state('edsl-token-diet'), 'ACTIVE')
  assert.strictEqual(h.state('edsl-token-diet-carrier'), 'FAILED')
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 1, ev)
  assert.strictEqual(h.prefixes.get('/token-diet').kind, 'squatter')
  release()
  ws.dispose()
  await h.settle()
  h.root.plugin(provider('webServer', h.webServer()))
  await h.settle()
  assert.strictEqual(h.state('edsl-token-diet-carrier'), 'ACTIVE')
  assert.strictEqual(h.prefixes.get('/token-diet').kind, 'route')
  c3.dispose()
  await h.settle()
  assert.strictEqual(h.prefixes.size, 0)
})

out(`${checks} checks passed (外网请求 ${fetches} 次, 都由桩答 503)`)
process.exit(0)
