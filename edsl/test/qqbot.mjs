// 用法 (WSL, 仓库根目录下, 先跑 check.sh 生成 out/): node --no-warnings --import ./edsl/register.mjs edsl/test/qqbot.mjs
// @tencent-connect/dsh-qqbot 0.5.5 宿主半侧的 EDSL 改写 (edsl/dsh/qqbot, edsl/PROTOTYPE.md 10.47) 在真实的 Cordis 上, 宿主服务是桩:
//   tools          register(def) 记下生效的工具, 重名即抛错; 经调用者的 ctx.effect (owned, 同 dsh)。每个服务实例一张表:
//                  tools 换了实例, 旧表上的登记不再算数 (同 dsh 的 ToolsService)
//   webServer      register(route) 记下生效的路由, 路径被占即抛错, 返回 disposer
//   userQuestions  ask(request) 走 user-questions/request 的 waterfall, 最里层 NO_PROVIDER (同 dsh-user-questions)
//   agents         get(id) 交一个活的桩 agent (followup 记下来), 会话管理器于是不 resume、不 create
//   llm、attachments  只够 describe-image 登记
// QQ 一侧是回环上的假网关 (取 token、/gateway、WebSocket 的 Hello/Identify/READY 与下发事件, 发出的消息记下来), 原插件的
// QQ Bot SDK 照常连上它; 私聊消息由测试下发, 会话管理器照常建会话, 提问照常经 QQ 发出、经 QQ 回答。原插件 (QQBOT_ORIG,
// 或 DSH_HOME 下装好的, 或 ~/.cache/cordis-check/qqbot-orig) 在同样的桩上跑, 逐项对照。

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import { createRequire } from 'node:module'
import assert from 'node:assert'
import http from 'node:http'
import os from 'node:os'
import fs from 'node:fs'
import path from 'node:path'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, STATES, dshRoot, failure, gone, hooks, listeners as listenerCount } from './gen.mjs'

const require = createRequire(import.meta.url)
const { load, original: origPath } = require('../dsh/qqbot/engine.cjs')
// 原插件的位置按真正的 HOME 找 (下面换掉 HOME 之前定下来)
process.env.QQBOT_ORIG = origPath()
if (!fs.existsSync(process.env.QQBOT_ORIG)) throw new Error(`no original at ${process.env.QQBOT_ORIG}`)
// 原插件在 HOME 下写模型偏好与富媒体目录: 换成一次性的目录
const HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'qqbot-test-'))
process.env.HOME = HOME
process.env.DSH_HOME = path.join(HOME, '.dsh')
delete process.env.QQBOT_APPID
delete process.env.QQBOT_SECRET

const { toCordis, forgetWorld } = require('../runtime/cordis.js')
require('../runtime/dsh.js')
const { edsl_qqbot } = require('../out/racket/dsh.js')
const { WebSocketServer } = createRequire(origPath())('ws')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const turn = () => new Promise((r) => setImmediate(r))
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const TRACKER = Symbol.for('cordis.tracker')
const ROUTES = ['/qqbot/im-qqbot/bind', '/qqbot/im-qqbot/bind/refresh', '/qqbot/im-qqbot/bind/manual', '/qqbot/im-qqbot/bind/unbind', '/qqbot/im-qqbot/config']
const EVENTS = ['system-prompt/assemble', 'session/event', 'agent/assistant-stream', 'approval/request', 'user-questions/request']
const BASE = { appId: 'A1', appSecret: 'S1', streaming: false }

// ── 假 QQ 网关 ──
const gw = { sockets: new Set(), identifies: 0, tokens: [], posts: [], seq: 0, n: 0 }
const server = http.createServer(async (req, res) => {
  let body = ''
  for await (const c of req) body += c
  const json = (v) => { res.writeHead(200, { 'content-type': 'application/json' }); res.end(JSON.stringify(v)) }
  if (req.url === '/app/getAppAccessToken') {
    gw.tokens.push(JSON.parse(body || '{}').appId)
    return json({ access_token: 'T', expires_in: 7200 })
  }
  if (req.url.startsWith('/gateway')) return json({ url: `ws://127.0.0.1:${server.address().port}/ws` })
  gw.posts.push({ method: req.method, url: req.url, body: body ? JSON.parse(body) : null })
  json({ id: `r${++gw.n}`, timestamp: new Date().toISOString() })
})
const wss = new WebSocketServer({ server, path: '/ws' })
wss.on('connection', (ws) => {
  gw.sockets.add(ws)
  ws.on('close', () => gw.sockets.delete(ws))
  ws.on('message', (data) => {
    const p = JSON.parse(String(data))
    if (p.op === 2) {
      gw.identifies++
      ws.send(JSON.stringify({ op: 0, s: ++gw.seq, t: 'READY', d: { version: 1, session_id: 'sess', user: { id: 'bot', username: 'bot', bot: true }, shard: [0, 1] } }))
    } else if (p.op === 1) ws.send(JSON.stringify({ op: 11 }))
  })
  ws.send(JSON.stringify({ op: 10, d: { heartbeat_interval: 41250 } }))
})
await new Promise((r) => server.listen(0, '127.0.0.1', r))
process.env.QQBOT_BASE_URL = process.env.QQBOT_TOKEN_BASE_URL = `http://127.0.0.1:${server.address().port}`
const c2c = (user, content) => {
  for (const ws of gw.sockets) {
    const s = ++gw.seq
    ws.send(JSON.stringify({ op: 0, s, t: 'C2C_MESSAGE_CREATE', id: `ev${s}`, d: { id: `m${s}`, author: { id: user, user_openid: user }, content, timestamp: new Date().toISOString() } }))
  }
}
const sentTo = (user, text) => gw.posts.filter((p) => p.url === `/v2/users/${user}/messages` && JSON.stringify(p.body).includes(text)).length
async function until(pred, what, ms = 5000) {
  const end = Date.now() + ms
  while (!pred()) {
    if (Date.now() > end) throw new Error(`timed out waiting for ${what}`)
    await sleep(20)
  }
}

const original = await load()

function host({ userQuestions = true } = {}) {
  const root = dshRoot()
  const fibers = new Set()
  root.on(FIBER_EVENT, (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 500; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia)) return
    }
    throw new Error('Cordis did not settle')
  }
  const table = () => {
    const m = new Map()
    return {
      m,
      add(key, v) {
        if (m.has(key)) throw new Error(`${key} is taken`)
        m.set(key, v)
        return () => { if (m.get(key) === v) m.delete(key) }
      },
    }
  }
  const routes = table()
  let tools = null
  const followups = []
  const agentOf = new Map()
  const owned = (name, methods) => ({ [TRACKER]: { associate: name, property: 'ctx' }, ...methods })
  const make = {
    // 每个实例一张表 (同 dsh: 服务换了实例, 新实例上没有旧的登记)
    tools: () => {
      tools = table()
      const mine = tools
      return owned('tools', { register(def) { return this.ctx.effect(() => mine.add(def.name, def)) }, get: (n) => mine.m.get(n) })
    },
    webServer: () => ({ register: (route) => routes.add(route.path, route) }),
    agents: () => ({
      get(id) {
        if (!agentOf.has(id)) {
          agentOf.set(id, { id, status: 'idle', session: {}, followup(m) { followups.push([id, m]) }, whenIdle: async () => {}, cancel() {} })
        }
        return agentOf.get(id)
      },
      create: async () => { throw new Error('agents.create should not be needed') },
      resume: async () => { throw new Error('agents.resume should not be needed') },
    }),
    userQuestions: (ctx) => ({
      async ask(request) {
        return ctx.waterfall('user-questions/request', request, () => Promise.reject(Object.assign(new Error('no user-questions answerer accepted the request'), { code: 'NO_PROVIDER' })))
      },
    }),
    llm: () => ({ stream: async function* () {}, listProviders: () => [], listModels: () => [] }),
    attachments: () => ({ saveImage: async () => { throw new Error('no store') } }),
  }
  const inst = {}
  const svc = (name) => root.plugin({ name, apply: (ctx) => { inst[name] = make[name](ctx); ctx.provide(name, inst[name]) } })
  const fibs = {}
  for (const n of ['tools', 'webServer', 'agents', ...(userQuestions ? ['userQuestions'] : [])]) fibs[n] = svc(n)
  // 浏览器一侧的应答者 (排在后面): QQ 没截走的提问由它答 web
  root.plugin({ name: 'web-answerer', apply: (ctx) => { ctx.on('user-questions/request', (req) => ({ answers: req.questions.map((q) => ({ id: q.id, selected: ['web'] })) })) } })
  let entry = null
  const install = (which, config = BASE) => {
    const p = which === 'edsl' ? { ...toCordis(edsl_qqbot), Config: original.Config } : original
    entry = root.plugin(p, { ...config })
    return entry
  }
  const listeners = (event) => listenerCount(root, event)
  const errors = () => [...fibers].filter((x) => !gone(x) && STATES[x.state] === 'FAILED').map((x) => `${x.runtime?.name ?? x.name}: ${failure(x)?.stack ?? failure(x)}`)
  const failed = () => [...fibers].filter((x) => !gone(x) && STATES[x.state] === 'FAILED').map((x) => x.runtime?.name ?? x.name)
  return {
    root, fibers, settle, fibs, svc, install, listeners, errors, failed, followups, inst,
    get tools() { return tools.m }, routes: routes.m, get entry() { return entry },
  }
}

const newHost = async (o) => { const h = host(o); await h.settle(); return h }

// 用户 user 发一条私聊, 等会话建好 (桩 agent 收到 followup), 交出会话 id
async function chat(h, user, text) {
  const before = h.followups.length
  c2c(user, text)
  await until(() => h.followups.length > before, `followup for ${user}`)
  return h.followups.at(-1)[0]
}
const QUESTION = (tag) => ({ id: 'q1', header: 'pick', question: `选哪个 ${tag}?`, options: [{ label: 'A', description: 'a' }, { label: 'B', description: 'b' }], multiSelect: false })
// 对会话 id 提问: QQ 收到题目就答 "2"; 没收到 (落到浏览器一侧) 就等它的回答
async function ask(h, id, user, tag) {
  const p = h.inst.userQuestions.ask({ questions: [QUESTION(tag)], agent: { id } })
  let viaQQ = false
  const end = Date.now() + 3000
  let settled = false
  p.then(() => { settled = true }, () => { settled = true })
  while (!settled && Date.now() < end) {
    if (sentTo(user, tag)) { viaQQ = true; c2c(user, '2'); break }
    await sleep(20)
  }
  return { viaQQ, answer: await p }
}
async function connected(h, n) {
  await until(() => gw.identifies >= n, 'bot identify')
}
async function stop(h) {
  h.entry.dispose()
  await h.settle()
  await until(() => gw.sockets.size === 0, 'bot disconnect')
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }
async function both(f) { for (const which of ['orig', 'edsl']) await f(which) }

await check('装上: 同样的工具 (定义逐字段相同)、绑定页五条路由、根上的四个监听器; 改写多一个 user-questions/request 应答者, 不改 userQuestions.ask', async () => {
  const seen = {}
  await both(async (which) => {
    const h = await newHost()
    const askBefore = h.inst.userQuestions.ask
    const n = gw.identifies
    h.install(which)
    await h.settle()
    assert.deepStrictEqual(h.errors(), [], which)
    await connected(h, n + 1)
    seen[which] = {
      tools: [...h.tools.values()].map((d) => [d.name, d.description, JSON.stringify(d.parameters), JSON.stringify(d.output?.schema), Object.keys(d).join(',')]),
      routes: [...h.routes.values()].map((r) => `${r.kind} ${r.path}`),
      listeners: EVENTS.slice(0, 4).map((e) => h.listeners(e)),
    }
    out(`  ${which}: user-questions/request 监听器 ${h.listeners('user-questions/request') - 1}, userQuestions.ask ${h.inst.userQuestions.ask === askBefore ? '未改动' : h.inst.userQuestions.ask.name}`)
    if (which === 'orig') assert.strictEqual(h.inst.userQuestions.ask.name, 'qqRoutedAsk')
    else {
      assert.strictEqual(h.inst.userQuestions.ask, askBefore)
      assert.strictEqual(h.listeners('user-questions/request'), 2)
    }
    await stop(h)
  })
  assert.deepStrictEqual(seen.edsl, seen.orig)
  assert.deepStrictEqual(seen.orig.routes, ROUTES.map((p) => `exact ${p}`))
  assert.deepStrictEqual(seen.orig.tools.map((t) => t[0]), ['qqbot_send_file'])
})

await check('QQ 会话的提问经 QQ 发出、经 QQ 回答; 别的会话的提问交给浏览器一侧; 两边相同', async () => {
  const seen = {}
  await both(async (which) => {
    const h = await newHost()
    const n = gw.identifies
    h.install(which)
    await h.settle()
    await connected(h, n + 1)
    const id = await chat(h, 'U1', '你好')
    const qq = await ask(h, id, 'U1', `${which}-1`)
    const other = await ask(h, 'not-a-qq-session', 'U1', `${which}-2`)
    seen[which] = { qq, other }
    await stop(h)
  })
  assert.deepStrictEqual(seen.orig.qq, { viaQQ: true, answer: { answers: [{ id: 'q1', selected: ['B'] }] } })
  assert.deepStrictEqual(seen.orig.other, { viaQQ: false, answer: { answers: [{ id: 'q1', selected: ['web'] }] } })
  assert.deepStrictEqual(seen.edsl, seen.orig)
})

await check('重载之后 (条目停掉再装上): 原插件的问答通道失效, QQ 会话的提问落到浏览器一侧; 改写的照常经 QQ', async () => {
  const seen = {}
  await both(async (which) => {
    const h = await newHost()
    let n = gw.identifies
    h.install(which)
    await h.settle()
    await connected(h, n + 1)
    const first = h.inst.userQuestions.ask
    await stop(h)
    n = gw.identifies
    h.install(which)
    await h.settle()
    assert.deepStrictEqual(h.errors(), [], which)
    await connected(h, n + 1)
    const id = await chat(h, 'U2', '又来了')
    const r = await ask(h, id, 'U2', `${which}-reload`)
    seen[which] = [r.viaQQ, r.answer.answers[0].selected[0], h.inst.userQuestions.ask === first]
    out(`  ${which}: 经 QQ ${r.viaQQ}, 回答 ${r.answer.answers[0].selected[0]}${which === 'orig' ? `, userQuestions.ask 还是第一个实例的闭包 ${h.inst.userQuestions.ask === first}` : ''}`)
    await stop(h)
  })
  assert.deepStrictEqual(seen.orig, [false, 'web', true])
  assert.deepStrictEqual(seen.edsl, [true, 'B', true])
})

await check('卸载: 两边的工具、路由、监听器都撤掉, bot 断开; 原插件留下 userQuestions.ask 的补丁, 改写不留', async () => {
  const seen = {}
  await both(async (which) => {
    const h = await newHost()
    const askBefore = h.inst.userQuestions.ask
    const n = gw.identifies
    h.install(which)
    await h.settle()
    await connected(h, n + 1)
    await stop(h)
    seen[which] = { tools: h.tools.size, routes: h.routes.size, listeners: EVENTS.map((e) => h.listeners(e)), patched: h.inst.userQuestions.ask !== askBefore }
  })
  assert.deepStrictEqual(seen.orig, { tools: 0, routes: 0, listeners: [0, 0, 0, 0, 1], patched: true })
  assert.deepStrictEqual(seen.edsl, { tools: 0, routes: 0, listeners: [0, 0, 0, 0, 1], patched: false })
})

await check('tools 换实例: 原插件不 inject tools, 新实例上没有它的工具; 改写只重载 send-file 子 fiber, bot 不重连', async () => {
  const seen = {}
  await both(async (which) => {
    const h = await newHost()
    const n = gw.identifies
    h.install(which)
    await h.settle()
    await connected(h, n + 1)
    h.fibs.tools.dispose()
    await h.settle()
    h.fibs.tools = h.svc('tools')
    await h.settle()
    await sleep(100)
    seen[which] = [[...h.tools.keys()], gw.identifies - n]
    await stop(h)
  })
  assert.deepStrictEqual(seen.orig, [[], 1])
  assert.deepStrictEqual(seen.edsl, [['qqbot_send_file'], 1])
})

await check('userQuestions 晚到: 原插件 apply 那一刻没有它, 问答通道就不装; 改写的问答子 fiber 等它出现', async () => {
  const seen = {}
  await both(async (which) => {
    const h = await newHost({ userQuestions: false })
    const n = gw.identifies
    h.install(which)
    await h.settle()
    await connected(h, n + 1)
    h.fibs.userQuestions = h.svc('userQuestions')
    await h.settle()
    const id = await chat(h, 'U3', '晚到')
    const r = await ask(h, id, 'U3', `${which}-late`)
    seen[which] = [r.viaQQ, r.answer.answers[0].selected[0]]
    await stop(h)
  })
  assert.deepStrictEqual(seen.orig, [false, 'web'])
  assert.deepStrictEqual(seen.edsl, [true, 'B'])
})

await check('vision 开着时的 qqbot_describe_image: llm、attachments 晚到, 原插件不登记; 改写等它们出现时登记、消失时撤掉, bot 不重连', async () => {
  const seen = {}
  const config = { ...BASE, vision: { enabled: true, provider: 'p', model: 'm' } }
  await both(async (which) => {
    const h = await newHost()
    const n = gw.identifies
    h.install(which, config)
    await h.settle()
    await connected(h, n + 1)
    const before = [...h.tools.keys()].sort()
    const llm = h.svc('llm'), att = h.svc('attachments')
    await h.settle()
    const after = [...h.tools.keys()].sort()
    llm.dispose()
    await h.settle()
    const gone = [...h.tools.keys()].sort()
    att.dispose()
    seen[which] = [before, after, gone, gw.identifies - n]
    await stop(h)
  })
  assert.deepStrictEqual(seen.orig, [['qqbot_send_file'], ['qqbot_send_file'], ['qqbot_send_file'], 1])
  assert.deepStrictEqual(seen.edsl, [['qqbot_send_file'], ['qqbot_describe_image', 'qqbot_send_file'], ['qqbot_send_file'], 1])
  // 装上时 llm、attachments 都在: 两边都有, 定义相同
  const defs = {}
  await both(async (which) => {
    const h = await newHost()
    h.svc('llm'); h.svc('attachments')
    await h.settle()
    const n = gw.identifies
    h.install(which, config)
    await h.settle()
    await connected(h, n + 1)
    const d = h.tools.get('qqbot_describe_image')
    defs[which] = d && [d.description, JSON.stringify(d.parameters), JSON.stringify(d.output.schema)]
    await stop(h)
  })
  assert.ok(defs.orig)
  assert.deepStrictEqual(defs.edsl, defs.orig)
})

await check('凭据: 配置写 __FROM_ENV__ 时两边都取环境变量; 没有凭据时改写的外层加载失败 (不跑扫码绑定)', async () => {
  // 环境变量是外部世界的事实, 一次运行里记住回答; 这里中途改了它, 像编排者那样让外层重新问 (forgetWorld)
  const env = (on) => {
    if (on) { process.env.QQBOT_APPID = 'ENV-APP'; process.env.QQBOT_SECRET = 'ENV-SECRET' } else { delete process.env.QQBOT_APPID; delete process.env.QQBOT_SECRET }
    forgetWorld('edsl-qqbot')
  }
  env(true)
  try {
    await both(async (which) => {
      const h = await newHost()
      const n = gw.identifies, t = gw.tokens.length
      h.install(which, { appId: '__FROM_ENV__', appSecret: '__FROM_ENV__', streaming: false })
      await h.settle()
      assert.deepStrictEqual(h.errors(), [], which)
      await connected(h, n + 1)
      assert.deepStrictEqual(gw.tokens.slice(t), ['ENV-APP'], which)
      await stop(h)
    })
  } finally {
    env(false)
  }
  const h = await newHost()
  h.install('edsl', { appId: '__FROM_ENV__', appSecret: '__FROM_ENV__' })
  await h.settle()
  assert.deepStrictEqual(h.failed(), ['edsl-qqbot'])
  assert.match(h.errors()[0], /no credentials/)
  assert.strictEqual(h.routes.size, 0)
  h.entry.dispose()
  await h.settle()
})

await check('载荷的 user-questions/request 应答者在条目卸载后作废', async () => {
  const h = await newHost()
  const n = gw.identifies
  h.install('edsl')
  await h.settle()
  await connected(h, n + 1)
  const hook = hooks(h.root, 'user-questions/request').find((x) => x.ctx?.fiber?.runtime?.name !== 'web-answerer')
  const fn = hook.callback
  await stop(h)
  await assert.rejects(async () => fn({ questions: [], agent: { id: 'x' } }, () => 'next'))
})

wss.close()
server.close()
fs.rmSync(HOME, { recursive: true, force: true })
out(`${checks} checks passed`)
process.exit(0)
