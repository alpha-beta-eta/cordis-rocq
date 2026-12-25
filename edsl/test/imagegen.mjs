// 用法 (WSL, 仓库根目录下, 先跑 check.sh 生成 out/): node --no-warnings --import ./edsl/register.mjs edsl/test/imagegen.mjs
// dsh-image-gen 0.11.4 宿主半侧的 EDSL 改写 (edsl/dsh/imagegen, edsl/PROTOTYPE.md 10.46) 在真实的 Cordis 上, 宿主服务是桩:
//   tools         register(def) 记下生效的工具, 重名即抛错; 经调用者的 ctx.effect (owned, 同 dsh)
//   webServer     register(route) 记下生效的路由, 路径被占即抛错, 返回 disposer
//   systemPrompt  context(def) 记下生效的动态上下文, 重名即抛错; owned
//   attachments、credentials、connection、settings  只够原插件启动与这里调到的路由用
//   配置提交      像 loader 那样把 volatile 字段提交进条目的配置 (不重挂, 引用经 cosmokit 的写入符号就地换值)
// 原插件 (IMAGEGEN_ORIG 或 PLUGINS_ROOT 下的发布包) 在同样的桩上跑, 逐项对照. 订阅登录那一项会在 1455 端口起原插件的
// OAuth 回调服务器 (只听回环), 结束前关掉.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import net from 'node:net'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
require('../runtime/dsh.js')
const { edsl_image_gen } = require('../out/racket/dsh.js')
const { load, closeLogin } = require('../dsh/imagegen/engine.cjs')
const original = await load()

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const turn = () => new Promise((r) => setImmediate(r))
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
const B = '/plugins/dsh-image-gen/'
const TOOLS = ['canvas_state', 'view_canvas', 'generate_image', 'generate_images', 'edit_image', 'find_inspiration']
const CONTEXTS = ['dsh-image-gen:image-defaults', 'dsh-image-gen:canvas']
const LOGIN = B + 'subscription-login'
const HEALTH = B + 'settings-health'
const CRED_EVENTS = ['credentials/reference-updated', 'credentials/record-updated']
const WRITE = Symbol.for('cosmokit.volatile.write')
const TRACKER = Symbol.for('cordis.tracker')

function host() {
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
  const tools = table(), routes = table(), contexts = table()
  // tools 与 systemPrompt 的登记像 dsh 的那样是 owned: 经调用者的 ctx.effect, 调用者的 fiber 撤销 (含失败) 时撤掉。
  // 服务对象带 Cordis 的 tracker, 经 ctx.tools 取到时 this.ctx 是调用者的 ctx。webServer.register 是 bare
  const owned = (name, methods) => ({ [TRACKER]: { associate: name, property: 'ctx' }, ...methods })
  const svcs = {
    tools: owned('tools', { register(def) { return this.ctx.effect(() => tools.add(def.name, def)) } }),
    webServer: { register: (route) => routes.add(route.path, route) },
    systemPrompt: owned('systemPrompt', {
      context(def) { return this.ctx.effect(() => contexts.add(def.name, def)) },
      section(def) { return this.ctx.effect(() => contexts.add(def.name, def)) },
    }),
    attachments: {
      imageLimits: { maxImageBytes: 1 << 20, mediaTypes: ['image/png'] },
      readImage: async () => { throw new Error('no image') },
      saveImage: async () => { throw new Error('no store') },
      readImageRequest: async () => { throw new Error('no image') },
    },
    credentials: { resolve: async () => undefined, set: async () => {}, unset: async () => {} },
    connection: { requestRejection: () => undefined },
    settings: { describe: () => [] },
  }
  const svc = (name) => root.plugin({ name, apply: (ctx) => { ctx.provide(name, svcs[name]) } })
  const fibs = Object.fromEntries(Object.keys(svcs).map((n) => [n, svc(n)]))
  let entry = null
  const install = (which, config = { provider: 'google' }) => {
    const p = which === 'edsl' ? { ...toCordis(edsl_image_gen), Config: original.Config } : original
    entry = root.plugin(p, { ...config })
    return entry
  }
  // loader 提交 volatile 字段: 新配置进条目, 引用就地换值 (与 genui.mjs 的 commit 相同), 发事件
  const commit = (patch) => {
    const F = entry.ctx.fiber
    const next = { ...F.config, ...patch }
    F.config = next
    const resolved = entry.resolveConfig(next)
    // 与 cordis-plugin-loader 的 _commitVolatile 相同: 运行中的引用经 cosmokit 的写入符号就地换值 (updateVolatile)
    const live = F.effectiveConfig ?? F._effectiveConfig
    for (const [k, v] of Object.entries(resolved)) {
      const cur = live?.[k]
      if (cur && typeof cur[WRITE] === 'function' && v && typeof v.get === 'function') cur[WRITE](v.get())
    }
    const self = Object.create(F.ctx)
    self[Context.filter] = (owner) => owner.fiber === F
    F.ctx.emit(self, 'loader/volatile-update', Object.keys(patch).map((k) => [k]))
  }
  const listeners = (event) => (root.events._hooks?.[event] ?? []).length
  const failed = () => [...fibers].filter((x) => x.uid !== null && STATES[x.state] === 'FAILED').map((x) => x.runtime?.name ?? x.name)
  const errors = () => [...fibers].filter((x) => x.uid !== null && STATES[x.state] === 'FAILED').map((x) => `${x.runtime?.name ?? x.name}: ${x._error?.stack ?? x._error}`)
  return { errors, root, fibers, settle, tools: tools.m, routes: routes.m, contexts: contexts.m, fibs, svc, install, commit, listeners, failed }
}

async function call(h, path, method = 'GET', body) {
  const route = h.routes.get(path)
  assert.ok(route, `no route ${path}`)
  const chunks = body === undefined ? [] : [Buffer.from(JSON.stringify(body))]
  const req = { method, url: path, headers: { 'content-type': 'application/json' }, async *[Symbol.asyncIterator]() { yield* chunks } }
  const res = {
    status: 200, body: '', headers: {}, headersSent: false, writableEnded: false, destroyed: false,
    writeHead(s, hd) { this.status = s; Object.assign(this.headers, hd ?? {}); this.headersSent = true },
    setHeader(k, v) { this.headers[k] = v },
    set statusCode(s) { this.status = s }, get statusCode() { return this.status },
    end(b) { this.body = b ?? ''; this.writableEnded = true },
  }
  await route.handler(req, res)
  await h.settle()
  return { status: res.status, body: res.body ? JSON.parse(res.body) : null }
}
const listening = (port) => new Promise((resolve) => {
  const s = net.connect(port, '127.0.0.1')
  s.on('connect', () => { s.destroy(); resolve(true) })
  s.on('error', () => resolve(false))
})
const ctxText = (h, name) => { const d = h.contexts.get(name); return d ? (typeof d.text === 'function' ? d.text() : d.text) : null }

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }
async function both(f) { for (const which of ['orig', 'edsl']) await f(which) }

const ref = {}
await check('装上: 同样的六个工具 (定义逐字段相同)、21 条路由、两段动态上下文与 credentials 上的两个监听器', async () => {
  const seen = {}
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    assert.deepStrictEqual(h.errors(), [], which)
    assert.deepStrictEqual([...h.tools.keys()], TOOLS, which)
    assert.strictEqual(h.routes.size, 21, which)
    assert.deepStrictEqual([...h.contexts.keys()].sort(), [...CONTEXTS].sort(), which)
    for (const e of CRED_EVENTS) assert.strictEqual(h.listeners(e), 1, `${which} ${e}`)
    seen[which] = {
      tools: [...h.tools.values()].map((d) => [d.name, d.description, JSON.stringify(d.parameters), JSON.stringify(d.output.schema), Object.keys(d).join(','), Object.keys(d.output).join(',')]),
      routes: [...h.routes.values()].map((r) => `${r.kind} ${r.path}`).sort(),
      contexts: CONTEXTS.map((n) => [h.contexts.get(n).order, ctxText(h, n)]),
      health: await call(h, HEALTH),
    }
  })
  assert.deepStrictEqual(seen.edsl, seen.orig)
  ref.defaults = seen.orig.contexts[0][1]
})

await check('配置热更新 (volatile 字段, 不重挂): 两边的提示上下文都换成新的提供方, 工具与路由对象不换', async () => {
  const end = {}
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    const tool = h.tools.get('generate_image'), route = h.routes.get(HEALTH)
    h.commit({ provider: 'openai' })
    await h.settle()
    const t = ctxText(h, 'dsh-image-gen:image-defaults')
    end[which] = [t !== ref.defaults && /openai/i.test(t), h.tools.get('generate_image') === tool, h.routes.get(HEALTH) === route]
  })
  assert.deepStrictEqual(end, { orig: [true, true, true], edsl: [true, true, true] })
})

await check('systemPrompt 换实例三次 (审计 R1): 原插件在根上每次多挂一个 credentials 子 fiber, 监听器累积到 4 份; 改写始终 1 份', async () => {
  const end = {}
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    for (let i = 0; i < 3; i++) { h.fibs.systemPrompt.restart(); await h.settle() }
    assert.deepStrictEqual([...h.contexts.keys()].sort(), [...CONTEXTS].sort(), which)
    end[which] = CRED_EVENTS.map((e) => h.listeners(e))
  })
  assert.deepStrictEqual(end, { orig: [4, 4], edsl: [1, 1] })
})

await check('tools 换实例: 原插件整个重载 (路由重新登记); 改写只重载六个工具子 fiber, 路由与上下文不动', async () => {
  const end = {}
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    const route = h.routes.get(HEALTH), c = h.contexts.get(CONTEXTS[1])
    h.fibs.tools.restart()
    await h.settle()
    assert.deepStrictEqual([...h.tools.keys()], TOOLS, which)
    end[which] = [h.routes.get(HEALTH) === route, h.contexts.get(CONTEXTS[1]) === c]
  })
  assert.deepStrictEqual(end, { orig: [false, false], edsl: [true, true] })
})

await check('webServer 换实例: 两边都只重新登记路由, 工具不动', async () => {
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    const tool = h.tools.get('edit_image'), route = h.routes.get(HEALTH)
    h.fibs.webServer.restart()
    await h.settle()
    assert.strictEqual(h.routes.size, 21, which)
    assert.notStrictEqual(h.routes.get(HEALTH), route, which)
    assert.strictEqual(h.tools.get('edit_image'), tool, which)
  })
})

await check('要求宿主准入 (requireHostAdmission): connection 不在时路由答 503, 回来后放行; 两边相同', async () => {
  await both(async (which) => {
    const h = host()
    h.install(which, { provider: 'google', requireHostAdmission: true })
    await h.settle()
    assert.strictEqual((await call(h, HEALTH)).status, 200, which)
    h.fibs.connection.dispose()
    await h.settle()
    assert.strictEqual((await call(h, HEALTH)).status, 503, which)
    h.fibs.connection = h.svc('connection')
    await h.settle()
    assert.strictEqual((await call(h, HEALTH)).status, 200, which)
  })
})

// 改写先跑: 原插件的回调服务器卸载后还占着 1455 端口 (最长 10 分钟), 先跑它改写就起不来服务器了
await check('订阅登录起 OAuth 回调服务器 (审计 R2): 卸载后原插件的还在听, 改写的随之关掉', async () => {
  const end = {}
  for (const which of ['edsl', 'orig']) {
    const h = host()
    const f = h.install(which)
    await h.settle()
    const r = await call(h, LOGIN, 'POST', { provider: 'chatgpt-sub' })
    assert.strictEqual(r.status, 200, which)
    const redirect = new URL(r.body.url).searchParams.get('redirect_uri')
    await sleep(100)
    const before = await listening(1455)
    f.dispose()
    await h.settle()
    await sleep(300)
    end[which] = [redirect, before, await listening(1455)]
    if (which === 'orig') { closeLogin(redirect); await sleep(300) }
  }
  assert.deepStrictEqual(end, {
    edsl: ['http://localhost:1455/auth/callback', true, false],
    orig: ['http://localhost:1455/auth/callback', true, true],
  })
  assert.strictEqual(await listening(1455), false, 'the original login server was not closed by the test')
})

await check('工具名被占时装上: 原插件整个 FAILED、路由全无; 改写只有那个工具的子 fiber FAILED, 别的照常', async () => {
  const end = {}
  await both(async (which) => {
    const h = host()
    const squat = h.root.plugin({ name: 'squatter', inject: ['tools'], apply: (ctx) => { ctx.tools.register({ name: 'edit_image' }) } })
    await h.settle()
    const off = () => squat.dispose()
    const f = h.install(which)
    await h.settle()
    end[which] = [STATES[f.state], h.routes.size, h.tools.size, h.failed().length]
    off()
  })
  assert.deepStrictEqual(end, { orig: ['FAILED', 0, 1, 1], edsl: ['ACTIVE', 21, 6, 1] })
})

await check('卸载: 两边都不剩工具、路由、上下文与监听器; 再装照常', async () => {
  await both(async (which) => {
    const h = host()
    const f = h.install(which)
    await h.settle()
    h.fibs.systemPrompt.restart()
    await h.settle()
    f.dispose()
    await h.settle()
    assert.deepStrictEqual([h.tools.size, h.routes.size, h.contexts.size, ...CRED_EVENTS.map((e) => h.listeners(e))], [0, 0, 0, 0, 0], which)
    h.install(which)
    await h.settle()
    assert.deepStrictEqual([h.tools.size, h.routes.size, h.contexts.size], [6, 21, 2], which)
  })
})

out(`${checks} checks passed`)
process.exit(0)
