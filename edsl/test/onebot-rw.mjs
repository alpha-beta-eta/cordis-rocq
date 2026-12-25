// 用法 (WSL, 仓库根目录下): OB_ORIG=... node --no-warnings --import ./edsl/register.mjs edsl/test/onebot-rw.mjs
// dsh-onebot-qq 0.11.0 主条目的三种写法走同一组场景 (edsl/FREER.md 第 31 节), 宿主服务是桩, NapCat 是本地的 WebSocket 服务:
//   split  现有的改写 edsl-onebot-qq: 外层建引擎 (QQ 连接), 经私有键交给 live 子 fiber, live 读调用期的服务;
//   rw     edsl-onebot-qq-rw: 照原插件的 apply 写成一个 #:rewind 程序, 调用期的服务用 await 等. 它是 freer 程序, 只在 fork 线上跑
//          (第 34 节); dsh 带的 Cordis 是通用线, 拒绝它, 在那里只检查拒绝. 三方对照在 fork 线上跑, 宿主剖面是 runtime/dsh-fork.js (33.8);
//   orig   原插件.
// 每一步记下 NapCat 上连接的建立与断开次数, 以及 /model 的回复; 打一张表. 断言: rw 每一步的连接次数与 split 相同;
// 调用期的服务 (llm、commands) 换实例或消失时 rw 与 split 都不断线, 原插件断线重连; llm 还没有时 rw 与 split 已经连上.
// 另记各写法的 fiber 数.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { createRequire } from 'node:module'
import { pathToFileURL } from 'node:url'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, GEN, LINE, STATES, dshRoot, gone, rejectsFreer } from './gen.mjs'

process.env.DSH_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-onebot-rw-'))
process.env.HOME = process.env.USERPROFILE = process.env.DSH_HOME
const out = console.log
if (!process.env.OB_DEBUG) for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { edsl_onebot_qq, edsl_onebot_qq_rw } = require('../out/racket/dsh.js')
const ORIG = process.env.OB_ORIG
if (!ORIG) throw new Error('set OB_ORIG to an installed dsh-onebot-qq@0.11.0 lib/index.js')
const { WebSocketServer } = createRequire(ORIG)('ws')

const turn = () => new Promise((r) => setImmediate(r))
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const ADMIN = 10001

async function until(cond, what, ms = 8000) {
  const end = Date.now() + ms
  while (!cond()) {
    if (Date.now() > end) throw new Error(`timed out waiting for ${what}`)
    await sleep(20)
  }
}

// 本地的 NapCat (同 test/onebot.mjs)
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

const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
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

// 一种写法一套宿主: 自己的根上下文、桩服务与 NapCat
async function run(kind) {
  const root = dshRoot()
  root.on('internal/error', () => {})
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
  const nc = await napcat()
  const svc = {}
  const s = stubs()
  for (const [k, v] of Object.entries(s)) if (k !== 'llm') svc[k] = root.plugin(provider(k, v))
  const config = { url: nc.url, adminUsers: [String(ADMIN)], sttEnabled: false, mediaDir: path.join(process.env.DSH_HOME, `media-${kind}`) }
  const plugin = kind === 'orig' ? await import(pathToFileURL(ORIG).href) : toCordis(kind === 'rw' ? edsl_onebot_qq_rw : edsl_onebot_qq)
  const rows = []
  const conn = () => `${nc.opened}/${nc.closed}`
  const live = () => [...fibers].filter((f) => !gone(f)).length
  const model = async () => (nc.sock ? (await nc.say('/model')).match(/p\d: m\d/)?.[0] ?? '无模型' : '未连')
  const step = async (name, f) => { await f(); await settle(); await sleep(300); rows.push({ name, conn: conn(), model: await model(), fibers: live() }) }
  const swap = async (k, v) => { svc[k].dispose(); await settle(); svc[k] = root.plugin(provider(k, v)) }

  const c = root.plugin(plugin, config)
  await step('装上, llm 还没有', async () => {})
  await step('llm 出现', async () => { svc.llm = root.plugin(provider('llm', llmOf('p1', 'm1'))) })
  await step('llm 换实例', async () => { await swap('llm', llmOf('p2', 'm2')) })
  await step('commands 换实例', async () => { await swap('commands', s.commands) })
  await step('llm 消失', async () => { svc.llm.dispose() })
  await step('llm 回来', async () => { svc.llm = root.plugin(provider('llm', llmOf('p3', 'm3'))) })
  await step('agents 换实例', async () => { await swap('agents', s.agents) })
  await step('卸载', async () => { c.dispose() })
  await nc.close()
  return rows
}

if (LINE === 'generic') {
  rejectsFreer(toCordis, edsl_onebot_qq_rw)
  out(`onebot-rw (${GEN}): 通用线拒绝 edsl-onebot-qq-rw (freer 程序)`)
  process.exit(0)
}
const R = {}
for (const kind of ['split', 'rw', 'orig']) R[kind] = await run(kind)

// 表: 每一步三种写法的 连接建立/断开 (累计)、/model 的回复、活着的 fiber 数
out(`# Cordis ${GEN}; 每格: 连接建立/断开 (累计) · /model · fiber 数`)
out('| 步骤 | split | rw | orig |')
out('|---|---|---|---|')
R.split.forEach((r, i) => out(`| ${r.name} | ${['split', 'rw', 'orig'].map((k) => `${R[k][i].conn} · ${R[k][i].model} · ${R[k][i].fibers}`).join(' | ')} |`))

let checks = 0
const check = (name, f) => { f(); checks++; out(`ok - ${name}`) }
const at = (kind, name) => R[kind].find((r) => r.name === name)
check('rw 每一步的连接次数与 /model 回复都与 split 相同', () => {
  assert.deepStrictEqual(R.rw.map((r) => [r.name, r.conn, r.model]), R.split.map((r) => [r.name, r.conn, r.model]))
})
check('llm 还没有时 rw 与 split 已经连上, /model 列不出模型; 原插件还没连', () => {
  for (const k of ['split', 'rw']) assert.deepStrictEqual([at(k, '装上, llm 还没有').conn, at(k, '装上, llm 还没有').model], ['1/0', '无模型'], k)
  assert.strictEqual(at('orig', '装上, llm 还没有').conn, '0/0')
})
check('调用期的服务换实例、消失、回来: rw 不断线, 原插件每次断线重连', () => {
  for (const name of ['llm 出现', 'llm 换实例', 'commands 换实例', 'llm 消失', 'llm 回来']) assert.strictEqual(at('rw', name).conn, '1/0', name)
  assert.deepStrictEqual(['llm 换实例', 'commands 换实例', 'llm 回来'].map((n) => at('orig', n).conn), ['2/1', '3/2', '4/3'])
})
check('agents 换实例: 三者都重建连接 (桥存下的 agent 属于引擎)', () => {
  assert.strictEqual(at('rw', 'agents 换实例').conn, '2/1')
  assert.strictEqual(at('orig', 'agents 换实例').conn, '5/4')
})
check('卸载: 三者的连接全部关闭', () => {
  for (const k of ['split', 'rw', 'orig']) {
    const r = at(k, '卸载')
    const [o, cl] = r.conn.split('/').map(Number)
    assert.strictEqual(o, cl, k)
  }
})
out(`${checks} checks passed`)
process.exit(0)
