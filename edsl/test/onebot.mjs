// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/onebot.mjs
// dsh-onebot-qq 0.11.0 主条目的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/onebot 装) 在真实的 Cordis 上, 宿主服务是桩,
// NapCat 是一个本地的 WebSocket 服务 (正向模式, 插件连它). 业务逻辑是原插件的发布包, 要连同依赖装好 ($OB_ORIG 指向
// 装好的 lib/index.js; 原插件的 peer 依赖取宿主的包). 检查: 配置经 pluginConfig 读 (连哪个 NapCat、谁是管理员); 斜杠命令
// 经原插件的桥回复; 调用期的服务 (llm) 换实例只重载 live, QQ 连接不断, 回复用新服务; 它消失时 live 停下, 连接仍在,
// 命令照常回复 (列不出模型); agents 换实例外层重载, 连接重建; 条目配置改了整个重载, 连到新的 NapCat; 卸载无残留;
// 原插件在 llm 换实例时整个重载, 连接断开重连.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { createRequire } from 'node:module'
import { pathToFileURL } from 'node:url'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, STATES, dshRoot, gone, listeners as listenerCount, stateName, incarnations } from './gen.mjs'

process.env.DSH_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-onebot-'))
process.env.HOME = process.env.USERPROFILE = process.env.DSH_HOME
const out = console.log
if (!process.env.OB_DEBUG) for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
// OB_LATE=1: 调用期的服务用 #:late 的那一版 (edsl/racket/parts/late-dsh.rkt): 没有手写的 live, 每个服务一个块
const LATE = process.env.OB_LATE === '1'
const { edsl_onebot_qq } = require(LATE ? '../out/racket/late-dsh.js' : '../out/racket/dsh.js')
const ORIG = process.env.OB_ORIG
if (!ORIG) throw new Error('set OB_ORIG to an installed dsh-onebot-qq@0.11.0 lib/index.js')
const { WebSocketServer } = createRequire(ORIG)('ws')

const turn = () => new Promise((r) => setImmediate(r))
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
const LIVE = LATE ? 'edsl-onebot-qq/late-llm' : 'edsl-onebot-qq-live' // 放 llm 的子 fiber
const NAMES = ['edsl-onebot-qq', LIVE]
const EVENTS = ['session/event', 'session/flush']
const ADMIN = 10001

async function until(cond, what, ms = 8000) {
  const end = Date.now() + ms
  while (!cond()) {
    if (Date.now() > end) throw new Error(`timed out waiting for ${what}`)
    await sleep(20)
  }
}

// 本地的 NapCat: 记下连接、关闭与收到的动作, 每个动作回 ok
async function napcat() {
  const wss = new WebSocketServer({ host: '127.0.0.1', port: 0 })
  await new Promise((r) => wss.once('listening', r))
  const n = { url: `ws://127.0.0.1:${wss.address().port}`, opened: 0, closed: 0, sock: null, actions: [] }
  wss.on('connection', (s) => {
    n.opened++
    n.sock = s
    s.on('message', (m) => {
      const f = JSON.parse(String(m))
      n.actions.push(f)
      s.send(JSON.stringify({ status: 'ok', retcode: 0, data: { message_id: n.actions.length }, echo: f.echo }))
    })
    s.on('close', () => { n.closed++; if (n.sock === s) n.sock = null })
  })
  n.close = () => new Promise((r) => wss.close(r))
  // 管理员发一条私聊, 等插件回一条 send_msg, 交回它的正文
  n.say = async (text) => {
    const before = n.actions.length
    n.sock.send(JSON.stringify({ time: Math.floor(Date.now() / 1000), self_id: 99, post_type: 'message', message_type: 'private',
      sub_type: 'friend', message_id: Math.floor(Math.random() * 1e9), user_id: ADMIN, message: [{ type: 'text', data: { text } }],
      raw_message: text, font: 0, sender: { user_id: ADMIN, nickname: 'admin' } }))
    await until(() => n.actions.slice(before).some((a) => a.action === 'send_msg'), `reply to ${text}`)
    const reply = n.actions.slice(before).find((a) => a.action === 'send_msg')
    return reply.params.message.map((seg) => seg.data?.text ?? '').join('')
  }
  return n
}

function host() {
  const root = dshRoot()
  const fibers = new Set()
  root.on(FIBER_EVENT, (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 400; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia && STATES[f.state] !== 'LOADING')) return
      await sleep(20)
    }
    throw new Error('Cordis did not settle')
  }
  const listeners = (ev) => listenerCount(root, ev)
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && !gone(f))
  const state = (n) => stateName(named(n).at(-1), n)
  return { root, settle, listeners, named, state }
}

const llmOf = (p, m) => ({ listProviders: () => [{ id: p }], listModels: async () => [{ id: m }] })
const stubs = () => ({
  agents: { create: async () => { throw new Error('no agents in this test') }, resume: async () => { throw new Error('no agents') } },
  sessions: { flush: async () => {} },
  agentPresets: { list: () => [], get: () => undefined },
  sessionPersistence: {},
  workspaceRegistry: {},
  commands: { list: () => [] },
  agentDefaultModel: { currentSelection: () => ({ provider: 'p1', model: 'm1' }), saveSelection: async () => {} },
  llm: llmOf('p1', 'm1'),
  tools: { register: () => () => {} },
  systemPrompt: { section: () => () => {} },
})

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
const nc = await napcat()
const svc = {}
for (const [k, v] of Object.entries(stubs())) svc[k] = h.root.plugin(provider(k, v))
const config = { url: nc.url, adminUsers: [String(ADMIN)], sttEnabled: false, mediaDir: path.join(process.env.DSH_HOME, 'media') }
let c = h.root.plugin(toCordis(edsl_onebot_qq), config)
await h.settle()
await until(() => nc.opened === 1, 'the plugin to dial NapCat')
const inc = incarnations(h.root) // 判断重载用化身, 不用 fiber 对象 (gen.mjs)
const fiber = (n) => inc(h.named(n).at(-1))

await check('装上: 外层与 live ACTIVE; 按条目配置连上那个 NapCat; session/event、session/flush 各一个监听器', async () => {
  for (const n of NAMES) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.strictEqual(nc.opened, 1)
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 1, ev)
})

await check('斜杠命令: /help 经原插件的桥回复管理员; /model 列出 llm 的模型 (live 交的服务, 桥在构造时存下的是转发对象)', async () => {
  assert.match(await nc.say('/help'), /可用命令/)
  const m = await nc.say('/model')
  assert.match(m, /当前模型：p1\/m1/)
  assert.match(m, /p1: m1/)
})

await check('llm 换实例: 只重载 live, 外层不动, QQ 连接不断; /model 用新的 llm', async () => {
  const outer = fiber('edsl-onebot-qq'), live = fiber(LIVE)
  svc.llm.dispose()
  await h.settle() // 先等旧的提供者卸载完 (换实例之间要 settle, 见 test/skills.mjs)
  svc.llm = h.root.plugin(provider('llm', llmOf('p2', 'm2')))
  await h.settle()
  for (const n of NAMES) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.strictEqual(fiber('edsl-onebot-qq'), outer)
  assert.notStrictEqual(fiber(LIVE), live)
  await sleep(200)
  assert.deepStrictEqual([nc.opened, nc.closed], [1, 0])
  assert.match(await nc.say('/model'), /p2: m2/)
})

await check('llm 消失: live 停下, 外层与连接照常; /model 照常回复, 只是列不出模型; llm 回来后恢复', async () => {
  const outer = fiber('edsl-onebot-qq')
  svc.llm.dispose()
  await h.settle()
  assert.strictEqual(h.state(LIVE), 'PENDING')
  // #:late 各管各的: 别的服务不受 llm 影响
  if (LATE) for (const k of ['commands', 'agentDefaultModel']) assert.strictEqual(h.state(`edsl-onebot-qq/late-${k}`), 'ACTIVE', k)
  assert.strictEqual(fiber('edsl-onebot-qq'), outer)
  assert.strictEqual(h.state('edsl-onebot-qq'), 'ACTIVE')
  const m = await nc.say('/model')
  assert.doesNotMatch(m, /p2: m2/)
  assert.deepStrictEqual([nc.opened, nc.closed], [1, 0])
  svc.llm = h.root.plugin(provider('llm', llmOf('p3', 'm3')))
  await h.settle()
  assert.strictEqual(h.state(LIVE), 'ACTIVE')
  assert.match(await nc.say('/model'), /p3: m3/)
})

await check('agents 换实例: 外层重载 (桥存下的 agent 属于它), QQ 连接断开重建, 监听器仍各一个', async () => {
  const outer = fiber('edsl-onebot-qq')
  svc.agents.dispose()
  await h.settle() // 先等旧的提供者卸载完 (换实例之间要 settle, 见 test/skills.mjs)
  svc.agents = h.root.plugin(provider('agents', stubs().agents))
  await h.settle()
  await until(() => nc.opened === 2 && nc.closed === 1, 'the reconnect')
  for (const n of NAMES) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.notStrictEqual(fiber('edsl-onebot-qq'), outer)
  assert.strictEqual(nc.closed, 1)
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 1, ev)
  assert.match(await nc.say('/help'), /可用命令/)
})

const nc2 = await napcat()
await check('条目配置改了 (pluginConfig 是外部世界): 整个重载, 断开旧的 NapCat, 连到配置里新的那个', async () => {
  c.update({ ...config, url: nc2.url })
  await h.settle()
  await until(() => nc2.opened === 1 && nc.closed === 2, 'the switch to the new NapCat')
  for (const n of NAMES) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.strictEqual(nc.opened, 2)
  assert.match(await nc2.say('/help'), /可用命令/)
})

await check('卸载: 连接关闭, 监听器没有残留, 不再重连', async () => {
  c.dispose()
  await h.settle()
  await until(() => nc2.closed === 1, 'the close')
  for (const ev of EVENTS) assert.strictEqual(h.listeners(ev), 0, ev)
  await sleep(1500)
  assert.deepStrictEqual([nc.opened, nc2.opened], [2, 1])
})

await check('原插件对照: llm 换实例时整个重载, QQ 连接断开重连', async () => {
  const mod = await import(pathToFileURL(ORIG).href)
  const nc3 = await napcat()
  const o = h.root.plugin(mod, { ...config, url: nc3.url })
  await h.settle()
  await until(() => nc3.opened === 1, 'the original to dial')
  assert.match(await nc3.say('/model'), /p3: m3/)
  svc.llm.dispose()
  await h.settle() // 先等旧的提供者卸载完 (换实例之间要 settle, 见 test/skills.mjs)
  svc.llm = h.root.plugin(provider('llm', llmOf('p4', 'm4')))
  await h.settle()
  await until(() => nc3.opened === 2 && nc3.closed === 1, 'the original to reconnect')
  assert.strictEqual(nc3.closed, 1)
  assert.match(await nc3.say('/model'), /p4: m4/)
  o.dispose()
  await h.settle()
  await until(() => nc3.closed === 2, 'the original to close')
  await nc3.close()
})

await nc.close()
await nc2.close()
out(`${checks} checks passed`)
process.exit(0)
