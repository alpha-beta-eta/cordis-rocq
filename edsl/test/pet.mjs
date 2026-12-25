// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/pet.mjs
// dsh-pet 0.4.9 的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/pet 装) 在真实的 Cordis 上, 宿主服务是桩.
// 业务逻辑是原插件随包发布的源码, 从 $PLUGINS_ROOT/dsh-pet/0.4.9/package 读 (或 $PET_ROOT).
// 检查: 登记与原插件相同 (命令的元数据取自源码); 卸载无残留 (路由, 命令, 监听, 语音实现, 计时器);
// 再装时语音实现重新登记 (原插件的 ensure*Provider 留着第一次的); 中途撞名时已登记的部分撤销;
// 外部读取"有没有图形显示"决定拉不拉起桌面 Helper; 可选依赖出现时重载.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, STATES, dshRoot, failure, gone, listeners as listenerCount } from './gen.mjs'

// 原插件的数据写到临时的 DSH_HOME; 应用模式下 startHelper 什么也不做 (不探测, 不下载 Electron),
// 这里只看 Helper 资源获取了没有
process.env.DSH_HOME = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-pet-'))
process.env.DSH_PET_IN_PROCESS = '1'
// 不连外网: 原插件的轮询在装上时就按 IP 定位并请求天气 (loops.ts -> environment.ts; ip-api.com, ipwho.is, uapis.cn).
// 真去请求时, 卸载那一刻连接可能还在, undici 的连接超时时钟就被算成残留的计时器, 结果取决于网络快慢.
// 这里一律答 503: 原插件对 4xx/5xx 不重试
// (fetch-json.ts), 所以也不会留下重试的等待. 请求在卸载后是否停止不在 EDSL 的保证里 (edsl/EDSL.md 5.2).
const fetched = []
globalThis.fetch = async (url) => { fetched.push(String(url)); return new Response('', { status: 503 }) }
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const P = await import('../dsh/pet/index.mjs')
const { useWorld, resources, svc } = require('../runtime/cordis.js')
const { dshWorld } = require('../runtime/dsh.js')
const engine = require('../dsh/pet/engine.cjs')
const S = await engine.load()

const turn = () => new Promise((r) => setImmediate(r))
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
const timeouts = () => process.getActiveResourcesInfo().filter((x) => x === 'Timeout').length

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
  const routes = new Map(), commands = new Map()
  const ws = {
    port: 3000, getOrigin: () => 'http://127.0.0.1:3000',
    register(r) {
      if (routes.has(r.path)) throw new Error(`duplicate route "${r.path}"`)
      routes.set(r.path, r)
      return () => { if (routes.get(r.path) === r) routes.delete(r.path) }
    },
  }
  const cmds = {
    register(d) {
      if (commands.has(d.name)) throw new Error(`command "${d.name}" is already registered in this scope`)
      commands.set(d.name, d)
      return () => { if (commands.get(d.name) === d) commands.delete(d.name) }
    },
  }
  const svcs = {
    webServer: root.plugin(provider('webServer', ws)),
    agentDefaultModel: root.plugin(provider('agentDefaultModel', { currentSelection: () => ({ provider: 'deepseek', model: 'x' }) })),
    credentials: root.plugin(provider('credentials', { resolve: async () => null })),
    llm: root.plugin(provider('llm', {})),
    commands: root.plugin(provider('commands', cmds)),
    connection: root.plugin(provider('connection', { authenticatedUrl: () => 'http://127.0.0.1:3000/' })),
  }
  const listeners = (ev) => listenerCount(root, ev)
  const pet = () => [...fibers].filter((f) => f.runtime?.name === 'edsl-pet' || f.name === 'edsl-pet')
  const inner = () => pet().filter((f) => !gone(f)).at(-1)
  return { root, fibers, settle, routes, commands, svcs, listeners, pet, inner }
}

// 一次请求: 记下状态码与响应体
async function get(h, url) {
  const route = h.routes.get('/dsh-pet-7340')
  if (!route) return { status: 404 }
  const res = { statusCode: 200, headers: {}, body: '', destroyed: false, writableEnded: false,
    on() {}, off() {},
    writeHead(code, hd) { this.statusCode = code; Object.assign(this.headers, hd ?? {}) },
    setHeader(k, v) { this.headers[k] = v },
    end(b) { this.body = b === undefined ? '' : String(b); this.writableEnded = true } }
  await route.handler({ method: 'GET', url, headers: { host: '127.0.0.1:3000' }, on() {} }, res)
  return { status: res.statusCode, body: res.body }
}

// 原插件登记的命令元数据: 在只记录的 ctx 上跑源码里的三个 register*
function originalCommands() {
  const defs = new Map()
  const ctx = { effect: (f) => { f() }, commands: { register: (d) => { defs.set(d.name, d); return () => {} } } }
  const dummy = () => {}
  S.registerBalanceCommand({ ctx, effectivePetList: dummy, refreshBalance: dummy, sleep: {}, sleepRefusalText: dummy })
  S.registerPetCommand({ ctx, effectivePetList: dummy, petDisplayName: dummy, resolveActivePetId: dummy, setActivePetId: dummy })
  S.registerChatCommand({ ctx, chatWithPet: dummy, log: {}, publishWhisper: dummy, resolveActivePetId: dummy, sleep: {}, sleepRefusalText: dummy })
  return defs
}
const voiceIds = () => S.listCatalog().providers.map((v) => v.id)
const speechIds = () => S.listSpeechCatalog().providers.map((v) => v.id)

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }
const baseTimeouts = timeouts()
const heldBefore = resources.held.size

{
  const h = host()
  const pet = h.root.plugin(P)
  await h.settle()
  let firstHandler, firstTts

  await check('装上: 路由 1 条, 命令 3 个 (元数据与源码相同), 会话监听 2 + 1 个, petApi7340 已提供, 内置语音实现已登记', async () => {
    assert.strictEqual(STATES[h.inner().state], 'ACTIVE')
    assert.deepStrictEqual([...h.routes.keys()], ['/dsh-pet-7340'])
    assert.strictEqual(h.routes.get('/dsh-pet-7340').kind, 'prefix')
    assert.deepStrictEqual([...h.commands.keys()], ['balance', 'pet', 'chat'])
    const orig = originalCommands()
    for (const [name, d] of h.commands) {
      assert.strictEqual(d.description, orig.get(name).description, name)
      assert.deepStrictEqual(d.input, orig.get(name).input, name)
    }
    assert.strictEqual(h.listeners('session/event'), 2)
    assert.strictEqual(h.listeners('agent/error'), 1)
    const api = h.root.get(svc('petApi7340')).F
    assert.strictEqual(typeof api.voice.register, 'function')
    assert.ok(voiceIds().length >= 2 && speechIds().length >= 2, `voices ${voiceIds()} speech ${speechIds()}`)
    assert.deepStrictEqual(api.voice.list(), S.listCatalog())
    firstHandler = h.routes.get('/dsh-pet-7340').handler
    firstTts = S.resolveSpeechProvider('deepseek')
    assert.ok(firstTts)
  })

  await check('业务照常: 路由由源码的处理器应答 (/config 200), 命令 handler 可调', async () => {
    const r = await get(h, '/dsh-pet-7340/config')
    assert.strictEqual(r.status, 200, r.body.slice(0, 200))
    const body = JSON.parse(r.body)
    assert.notStrictEqual(body.ok, false, r.body.slice(0, 200)) // 失败也是 200 加 { ok: false }
    assert.ok(body.main, r.body.slice(0, 200))
    const res = await h.commands.get('pet').handler({ rawInput: '' })
    assert.ok(res && typeof res.kind === 'string')
  })

  await check('卸载: 路由, 命令, 监听, 语音实现都没有残留, 计时器回到装上之前; 宿主缓存的旧处理器调用即抛错', async () => {
    pet.dispose()
    await h.settle()
    assert.strictEqual(h.routes.size, 0)
    assert.strictEqual(h.commands.size, 0)
    assert.strictEqual(h.listeners('session/event'), 0)
    assert.strictEqual(h.listeners('agent/error'), 0)
    assert.deepStrictEqual(voiceIds(), [])
    assert.deepStrictEqual(speechIds(), [])
    assert.strictEqual(timeouts(), baseTimeouts)
    assert.strictEqual(resources.held.size, heldBefore)
    await assert.rejects(async () => firstHandler({ method: 'GET', url: '/dsh-pet-7340/config', headers: {}, on() {} }, { on() {}, off() {} }), /revoked/)
  })

  await check('再装: 语音实现重新登记, 用的是这次激活的闭包 (原插件的 ensure*Provider 留着第一次的)', async () => {
    const again = h.root.plugin(P)
    await h.settle()
    assert.strictEqual(STATES[h.inner().state], 'ACTIVE')
    const asr = S.resolveSpeechProvider('deepseek')
    assert.ok(asr)
    assert.notStrictEqual(asr, firstTts)
    assert.ok(voiceIds().length >= 2)
    again.dispose()
    await h.settle()
    assert.deepStrictEqual(voiceIds(), [])
  })

  await check('撞名: 别人先登记了 /chat, 内层失败, 已登记的路由, 命令, 监听与语音实现全部撤销; 撤掉占位后重装即正常', async () => {
    const squat = h.root.plugin({ name: 'squatter', inject: ['commands'], apply: (ctx) => { ctx.effect(() => ctx.commands.register({ name: 'chat', description: 'x', handler: () => ({ kind: 'success', text: '' }) })) } })
    await h.settle()
    const p2 = h.root.plugin(P)
    await h.settle()
    assert.strictEqual(STATES[h.inner().state], 'FAILED')
    assert.match(failure(h.inner()).message, /already registered/)
    assert.strictEqual(h.routes.size, 0)
    assert.deepStrictEqual([...h.commands.keys()], ['chat'])
    assert.strictEqual(h.listeners('session/event'), 0)
    assert.deepStrictEqual(voiceIds(), [])
    assert.strictEqual(timeouts(), baseTimeouts)
    squat.dispose(); p2.dispose()
    await h.settle()
    const p3 = h.root.plugin(P)
    await h.settle()
    assert.strictEqual(STATES[h.inner().state], 'ACTIVE')
    assert.strictEqual(h.commands.size, 3)
    p3.dispose()
    await h.settle()
  })

  await check('外部读取: 世界说没有图形显示 (且没设 DSH_PET_DESKTOP_FORCE) 时不获取 Helper 资源, 说有时获取', async () => {
    const held = async (display) => {
      const restore = useWorld((c, req) => (req.kind === 'display' ? display : dshWorld(c, req)))
      const p = h.root.plugin(P)
      await h.settle()
      const n = resources.held.size - heldBefore
      p.dispose()
      await h.settle()
      restore()
      return n
    }
    const without = await held(false)
    const withDisplay = await held(true)
    assert.strictEqual(withDisplay, without + 1, `held ${without} / ${withDisplay}`)
  })

  await check('可选依赖: deepseekAccount 出现时内层重载 (新的处理器), 消失时再重载', async () => {
    const p = h.root.plugin(P)
    await h.settle()
    const before = h.routes.get('/dsh-pet-7340').handler
    const acct = h.root.plugin(provider('deepseekAccount', { getBalance: async () => null }))
    await h.settle()
    assert.strictEqual(STATES[h.inner().state], 'ACTIVE')
    const during = h.routes.get('/dsh-pet-7340').handler
    assert.notStrictEqual(during, before)
    acct.dispose()
    await h.settle()
    assert.notStrictEqual(h.routes.get('/dsh-pet-7340').handler, during)
    p.dispose()
    await h.settle()
    assert.strictEqual(h.routes.size, 0)
    assert.deepStrictEqual(voiceIds(), [])
  })
}

out(`${checks} checks passed (外网请求 ${fetched.length} 次, 都由桩答 503: ${[...new Set(fetched.map((u) => new URL(u).host))].join(" ") || "无"})`)
process.exit(0)
