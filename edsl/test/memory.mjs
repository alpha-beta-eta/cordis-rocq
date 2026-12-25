// 用法 (WSL, 仓库根目录下, 先跑 check.sh 生成 out/): node --no-warnings --import ./edsl/register.mjs edsl/test/memory.mjs
// dsh-prime-memory 0.26.72 宿主半侧的 EDSL 改写 (edsl/dsh/memory, edsl/PROTOTYPE.md 10.48) 在真实的 Cordis 上, 宿主服务是桩:
//   tools / commands / webServer   register 记下生效的登记 (重名抛错), 交回撤销它的 disposer; 每个实例一张新表
//   sessionProjections             register 异步交回句柄 (dispose 撤掉)
//   settings                       configure 按条目根 fiber 记设置页策略; update(ns, patch) 像 loader 那样把 patch 提交进条目
//                                  的配置, 只给条目自己的 fiber 发 loader/volatile-update
//   llm / systemPrompt / connection / agents / agentDefaultModel   最小的桩 (这里不跑蒸馏)
// 原插件 (PRIME_MEMORY_ORIG, 或 ~/.cache/cordis-check/pm-orig 下连同依赖装好的发布包) 在同样的桩上跑, 逐项对照.
// 记忆引擎启动几次, 数的是它写进数据目录 memory.log 的"插件就绪"行.
// 原插件的安装: npm install --ignore-scripts --legacy-peer-deps dsh-prime-memory@0.26.72 到 ~/.cache/cordis-check/pm-orig, 再把
// node_modules/@deepseek-ai/ 下的 dsh-llm、dsh-tools、dsh-home-paths 链到 ~/.cache/cordis-check/dsh-host 里的同名包.
// DEBUG=1 时不吞 warn/error (h.dump() 列出各 fiber 的状态与错误).

import { createRequire } from 'node:module'
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { PassThrough } from 'node:stream'
import { Context } from '@deepseek-ai/cordis'
import { updateVolatile } from '@deepseek-ai/cosmokit'

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
require('../runtime/dsh.js')
const { edsl_prime_memory } = require('../out/racket/dsh.js')
const { load } = require('../dsh/memory/engine.cjs')
const original = await load()

const out = console.log
for (const level of (process.env.DEBUG ? ['log', 'info', 'debug'] : ['log', 'info', 'warn', 'error', 'debug'])) console[level] = () => {}
const TRACKER = Symbol.for('cordis.tracker')
const turn = () => new Promise((r) => setImmediate(r))
const ROUTE = '/dsh-memory/rpc'
const CORE = ['memory_search', 'conversation_search', 'memory_read_scene', 'memory_receipts', 'memory_slot_list', 'memory_slot_write', 'memory_slot_close']
const DEFAULT_TOOLS = [...CORE, 'memory_room_admin', 'memory_room_review', 'memory_write', 'memory_search_graph', 'memory_expand_graph_node',
  'memory_ruminate', 'memory_conflicts', 'memory_conflicts_rejected', 'memory_resolve_conflict'].sort()
const GRAPH = ['memory_search_graph', 'memory_expand_graph_node']
const LEGACY = ['memory_add', 'memory_import', 'memory_delete', 'memory_update', 'memory_ruminate_cancel', 'memory_ruminate_status']
const HOOKS = ['llm/adapters-updated', 'session/event', 'agent/created', 'agent/disposed', 'agent/pre-step', 'internal/service', 'loader/volatile-update']

function table(kind) {
  const m = new Map()
  return {
    m,
    register(def) {
      const k = kind === 'route' ? def.path : def.name ?? def.key
      if (m.has(k)) throw new Error(`${kind} ${k} is taken`)
      m.set(k, def)
      return () => { if (m.get(k) === def) m.delete(k) }
    },
  }
}

function host() {
  const root = new Context()
  const fibers = new Set()
  root.on('internal/plugin', (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 1500; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia)) { await new Promise((r) => setTimeout(r, 30)); if ([...fibers].every((f) => !f.inertia)) return }
      await new Promise((r) => setTimeout(r, 20))
    }
    throw new Error('Cordis did not settle')
  }
  const dataDir = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-memory-'))
  const now = {} // 各服务当前的实例 (桩)
  const presentations = new Map()
  const existing = [] // agents.list(): 装上之前就有的 agent
  const agent = (id) => {
    const contexts = new Map() // 召回上下文等: 名字 -> 登记次数 (撤销即减)
    const a = { id, contexts, ctx: { systemPrompt: { context(def) { contexts.set(def.name, (contexts.get(def.name) ?? 0) + 1); return () => contexts.set(def.name, contexts.get(def.name) - 1) } } } }
    existing.push(a)
    return a
  }
  let entry = null
  const commit = (patch) => {
    const F = entry.ctx.fiber
    const next = { ...F.config, ...patch }
    F.config = next
    // 同 loader: 新值写进原来的 volatile 引用 (原插件与适配层拿着的是同一个引用), 不换引用
    const fresh = entry.resolveConfig(next)
    for (const k of Object.keys(patch)) updateVolatile(F._effectiveConfig[k], fresh[k])
    const self = Object.create(F.ctx)
    self[Context.filter] = (owner) => owner.fiber === F
    F.ctx.emit(self, 'loader/volatile-update', Object.keys(patch).map((k) => [k]))
  }
  // owned (同 dsh): 登记经调用者的 ctx.effect, 调用者卸载即撤销; 服务要带 tracker, this.ctx 才是调用者
  const owned = (name, t) => ({ m: t.m, [TRACKER]: { associate: name, property: 'ctx' }, register(def) { return this.ctx.effect(() => t.register(def)) } })
  const makers = {
    tools: () => owned('tools', table('tool')),
    commands: () => owned('commands', table('command')),
    webServer: () => table('route'),
    // 同一个 key 宿主按引用计数共享 (runtime/dsh.js 的说明), 不是冲突
    sessionProjections: () => {
      const m = new Map()
      return {
        m,
        [TRACKER]: { associate: 'sessionProjections', property: 'ctx' },
        async register(def) {
          const c = m.get(def.key) ?? { def, n: 0 }
          c.n++
          m.set(def.key, c)
          let live = true
          const dispose = () => { if (live && --c.n === 0 && m.get(def.key) === c) m.delete(def.key); live = false }
          this.ctx.effect(() => dispose)
          return { dispose, stateOf: () => undefined }
        },
      }
    },
    settings: () => ({
      configure(p, owner) {
        const f = owner.ctx.fiber
        if (presentations.has(f)) throw new Error('already configured')
        presentations.set(f, p)
        return () => { if (presentations.get(f) === p) presentations.delete(f) }
      },
      describe: () => [],
      get: () => entry?.ctx.fiber.config,
      async update(ns, patch) { commit(patch) },
    }),
    llm: () => ({ listProviders: () => [], listModels: async () => [] }),
    systemPrompt: () => ({ context: () => () => {} }),
    connection: () => ({}),
    agents: () => ({ list: () => existing, get: (id) => existing.find((a) => a.id === id) }),
    agentDefaultModel: () => ({ currentSelection: () => ({ provider: 'p', model: 'm' }) }),
  }
  const svcFibers = {}
  const start = (name) => {
    const value = makers[name]()
    now[name] = value
    svcFibers[name] = root.plugin({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
  }
  const stop = async (name) => { const f = svcFibers[name]; delete svcFibers[name]; delete now[name]; await f.dispose(); await settle() }
  const restart = async (name) => { await stop(name); start(name) }
  for (const name of Object.keys(makers)) start(name)
  const install = (which, config = {}) => {
    const p = which === 'edsl' ? { ...toCordis(edsl_prime_memory), Config: original.Config } : original
    entry = root.plugin(p, { dataDir, ...config })
    return entry
  }
  const tools = () => [...(now.tools?.m.keys() ?? [])].sort()
  // memory.log 每 500ms 刷一次盘
  const starts = async () => {
    await new Promise((r) => setTimeout(r, 700))
    try { return (fs.readFileSync(path.join(dataDir, 'memory.log'), 'utf8').match(/分层蒸馏记忆插件就绪/g) ?? []).length } catch { return 0 }
  }
  const hooks = () => Object.fromEntries(HOOKS.map((e) => [e, (root.events._hooks[e] ?? []).filter((h) => !String(h.ctx?.fiber?.runtime?.name ?? '').startsWith('stub-')).length]))
  const presentation = () => (entry ? presentations.get(entry.ctx.fiber) ?? null : null)
  const dump = () => [...fibers].map((f) => `${f.runtime?.name ?? f.name ?? '?'} state=${f.state} ${f._error ? String(f._error?.stack ?? f._error).slice(0, 400) : ''}`).join(' || ')
  return { dump, root, settle, now, start, stop, restart, agent, install, tools, starts, hooks, presentation, commit, get entry() { return entry } }
}

async function rpc(h, method, body = {}) {
  const route = h.now.webServer.m.get(ROUTE)
  assert.ok(route, 'no rpc route')
  const req = new PassThrough()
  req.method = 'POST'
  req.url = `${ROUTE}/${method}`
  req.headers = { host: '127.0.0.1:8080', 'content-type': 'application/json' }
  const res = { status: 0, body: '', writeHead(s) { this.status = s }, end(b) { this.body = b ?? '' } }
  const done = route.handler(req, res)
  req.end(JSON.stringify(body))
  await done
  return { status: res.status, body: JSON.parse(res.body) }
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }
async function both(f) { const r = {}; for (const which of ['orig', 'edsl']) r[which] = await f(which); return r }
async function fresh(which, config) {
  const h = host()
  h.install(which, config)
  await h.settle()
  assert.strictEqual(h.entry.state, 2 /* ACTIVE */, `${which} is not active`)
  return h
}
const live = (h, patch) => h.commit({ live: { ...h.entry.ctx.fiber.config.live, ...patch } })

await check('装上: 两边工具、路由、命令、投影、设置页策略相同; 原插件在根上的两个 internal/service 监听器与三个 volatile-update 监听器改写不登记', async () => {
  const r = await both(async (which) => {
    const h = await fresh(which)
    assert.deepStrictEqual(h.tools(), DEFAULT_TOOLS, which)
    assert.deepStrictEqual([...h.now.webServer.m.keys()], [ROUTE], which)
    assert.deepStrictEqual([...h.now.commands.m.keys()], ['memory'], which)
    assert.strictEqual(h.now.commands.m.get('memory').definitionId, 'dsh-prime-memory', which)
    assert.deepStrictEqual([...h.now.sessionProjections.m.keys()].sort(), ['memoryRecall', 'memorySlots'], which)
    assert.deepStrictEqual(h.presentation(), { auto: false }, which)
    assert.strictEqual((await h.starts()), 1, which)
    const s = await rpc(h, 'stats')
    assert.strictEqual(s.status, 200, which)
    assert.strictEqual(s.body.ok, true, `${which}: ${JSON.stringify(s.body).slice(0, 200)}`)
    return h.hooks()
  })
  assert.strictEqual(r.orig['internal/service'], 2)
  // 改写这边的 internal/service 与 volatile-update 是适配层自己的, 不是载荷的: 有可选依赖的插件 (根读 webStartup, agents 与
  // default-model 两个子 fiber) 各有一个外壳等可选依赖出现, 条目根上一个在条目改 volatile 字段时重问配置. 原插件的那两处补挂不再登记
  assert.strictEqual(r.edsl['internal/service'], 3)
  assert.strictEqual(r.edsl['loader/volatile-update'], 1)
  assert.strictEqual(r.orig['loader/volatile-update'], 3)
  for (const e of HOOKS.slice(0, 5)) assert.strictEqual(r.edsl[e], r.orig[e], e)
})

await check('tools 换实例: 两边工具都登记到新实例上; 原插件整个记忆引擎重启, 改写不', async () => {
  const r = await both(async (which) => {
    const h = await fresh(which)
    await h.restart('tools')
    await h.settle()
    assert.deepStrictEqual(h.tools(), DEFAULT_TOOLS, which)
    return (await h.starts())
  })
  assert.deepStrictEqual(r, { orig: 2, edsl: 1 })
})

await check('llm、webServer 换实例: 原插件各重启一次引擎, 改写不; 换实例后路由在新实例上、照常回答', async () => {
  const r = await both(async (which) => {
    const h = await fresh(which)
    await h.restart('llm')
    await h.settle()
    await h.restart('webServer')
    await h.settle()
    assert.deepStrictEqual([...h.now.webServer.m.keys()], [ROUTE], which)
    assert.strictEqual((await rpc(h, 'stats')).body.ok, true, which)
    return (await h.starts())
  })
  assert.deepStrictEqual(r, { orig: 3, edsl: 1 })
})

await check('live 开关 (volatile): 关掉 graph 组、打开 legacy 组, 两边工具一样增减, 都不重启引擎', async () => {
  await both(async (which) => {
    const h = await fresh(which)
    live(h, { toolGraph: false })
    await h.settle()
    assert.deepStrictEqual(h.tools(), DEFAULT_TOOLS.filter((t) => !GRAPH.includes(t)), which)
    live(h, { toolLegacy: true })
    await h.settle()
    assert.deepStrictEqual(h.tools(), [...DEFAULT_TOOLS.filter((t) => !GRAPH.includes(t)), ...LEGACY].sort(), which)
    live(h, { toolGraph: true, toolLegacy: false })
    await h.settle()
    assert.deepStrictEqual(h.tools(), DEFAULT_TOOLS, which)
    assert.strictEqual((await h.starts()), 1, which)
  })
})

await check('启动时 live 里关了 graph: 两边一开始就没有 graph 组 (改写的 settings 转发者让原插件从一开始读条目配置)', async () => {
  await both(async (which) => {
    const h = await fresh(which, { live: { toolGraph: false } })
    assert.deepStrictEqual(h.tools(), DEFAULT_TOOLS.filter((t) => !GRAPH.includes(t)), which)
  })
})

await check('capture、recall 关掉: 两边根上的监听器一样少 (改写按同样的条件不登记那两段)', async () => {
  const r = await both(async (which) => {
    const h = await fresh(which, { capture: { enabled: false }, recall: { enabled: false } })
    return h.hooks()
  })
  for (const e of HOOKS.slice(0, 5)) assert.strictEqual(r.edsl[e], r.orig[e], e)
  assert.ok(r.edsl['agent/pre-step'] < 4)
})

await check('没有 llm、tools 时: 原插件等着不启动; 改写的记忆引擎照常启动 (路由在), 服务出现后工具登记上', async () => {
  const r = await both(async (which) => {
    const h = host()
    await h.stop('llm')
    await h.stop('tools')
    h.install(which)
    await h.settle()
    const before = { starts: await h.starts(), route: h.now.webServer.m.has(ROUTE) }
    h.start('tools')
    h.start('llm')
    await h.settle()
    assert.deepStrictEqual(h.tools(), DEFAULT_TOOLS, which)
    return before
  })
  assert.deepStrictEqual(r, { orig: { starts: 0, route: false }, edsl: { starts: 1, route: true } })
})

await check('装上之前已有的 agent: 两边都给它补挂一次召回上下文; agents 换实例时原插件不重跑 (不 inject 它), 改写的引擎也不重起、不重复补挂', async () => {
  await both(async (which) => {
    const h = host()
    const a = h.agent('a1')
    h.install(which)
    await h.settle()
    assert.strictEqual(a.contexts.get('memory:profile'), 1, which)
    await h.restart('agents')
    await h.settle()
    assert.strictEqual(a.contexts.get('memory:profile'), 1, which)
    assert.strictEqual(await h.starts(), 1, which)
    await h.entry.dispose()
    await h.settle()
    assert.strictEqual(a.contexts.get('memory:profile'), 0, which)
  })
})

await check('settings 换实例: 改写只重登记设置页策略; 两边策略都在新实例上', async () => {
  const r = await both(async (which) => {
    const h = await fresh(which)
    await h.restart('settings')
    await h.settle()
    assert.deepStrictEqual(h.presentation(), { auto: false }, which)
    return (await h.starts())
  })
  assert.deepStrictEqual(r, { orig: 1, edsl: 1 })
})

await check('卸载: 两边什么都不留 (工具、路由、命令、投影、设置页策略、根上的监听器)', async () => {
  await both(async (which) => {
    const h = await fresh(which)
    h.entry.dispose()
    await h.settle()
    assert.deepStrictEqual(h.tools(), [], which)
    assert.strictEqual(h.now.webServer.m.size + h.now.commands.m.size + h.now.sessionProjections.m.size, 0, which)
    assert.strictEqual(h.presentation(), null, which)
    for (const [e, n] of Object.entries(h.hooks())) assert.strictEqual(n, 0, `${which} ${e}`)
  })
})

out(`${checks} checks passed`)
process.exit(0)
