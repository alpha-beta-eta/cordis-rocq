// 用法 (WSL, 仓库根目录下, 先跑 check.sh 生成 out/): node --no-warnings --import ./edsl/register.mjs edsl/test/genui.mjs
// dsh-genui 0.3.4 宿主半侧的 EDSL 改写 (edsl/dsh/genui, edsl/PROTOTYPE.md 10.45) 在真实的 Cordis 上, 宿主服务是桩:
//   systemPrompt  section(def) 记下生效的段, 段名被占即抛错, 返回撤销它的 disposer
//   webServer     register(route) 记下生效的路由, 路径被占即抛错, 返回裸 disposer
//   settings      describe() 列出条目, update(ns, patch) 记下写入, 再像 loader 那样把 patch 提交进条目的配置,
//                 给条目自己的 fiber 发 loader/volatile-update (只有 volatile 字段, 不重挂条目)
// 原插件 (GENUI_ORIG 或 PLUGINS_ROOT 下的发布包) 在同样的桩上跑, 逐项对照.
// 改写的档位是外层的持久数据 (edsl/EDSL.md 20.6): POST 经 events 发事件, 外层的反应 update-data, 写即重启外层, 数据经
// fiber.update 写进条目配置的 edslData (这里记下 internal/commit, 真实宿主上 loader 据此写回); 不经 settings.

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, keepData } = require('../runtime/cordis.js')
require('../runtime/dsh.js')
const { edsl_genui } = require('../out/racket/dsh.js')
const { load } = require('../dsh/genui/engine.cjs')
const original = await load()

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const turn = () => new Promise((r) => setImmediate(r))
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
const CONFIG = { sectionOrder: 80, sectionName: 'genui:cards', promptEnabled: true, showPromptToggle: true }
const PROMPT = '/api/dsh-genui/prompt'
const RUNTIME = '/dsh-genui/runtime.js'
const ROUTES = [PROMPT, RUNTIME, '/dsh-genui/runtime.js.map']

function host({ settings: withSettings = true } = {}) {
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
  const sections = new Map()
  const routes = new Map()
  const writes = []
  const commits = [] // internal/commit 收到的配置 (改写写数据)
  root.on('internal/commit', (fiber, config) => { commits.push(config) })
  let entry = null // 被测的条目 (Cordis fiber) 与它的 id
  const systemPrompt = {
    section(def) {
      if (sections.has(def.name)) throw new Error(`section ${def.name} is taken`)
      sections.set(def.name, def)
      return () => { if (sections.get(def.name) === def) sections.delete(def.name) }
    },
  }
  const webServer = {
    register(route) {
      if (routes.has(route.path)) throw new Error(`route ${route.path} is taken`)
      routes.set(route.path, route)
      return () => { if (routes.get(route.path) === route) routes.delete(route.path) }
    },
  }
  // loader 提交 volatile 字段: 新配置进条目, 只给条目自己的 fiber 发事件
  const commit = (patch) => {
    const F = entry.fiber.ctx.fiber
    const next = { ...F.config, ...patch }
    F.config = next
    F._effectiveConfig = entry.fiber.resolveConfig(next) // 经条目的 Config 解析: volatile 字段又是引用
    const self = Object.create(F.ctx)
    self[Context.filter] = (owner) => owner.fiber === F
    F.ctx.emit(self, 'loader/volatile-update', Object.keys(patch).map((k) => [k]))
  }
  const settings = {
    describe: () => (entry ? [{ ns: entry.id, value: { promptMode: entry.fiber.ctx.fiber.config.promptMode } }] : []),
    async update(ns, patch) {
      writes.push([ns, patch])
      if (ns !== entry.id) throw new Error(`no entry ${ns}`)
      commit(patch)
    },
  }
  const svc = (name, value) => root.plugin({ name, apply: (ctx) => { ctx.provide(name, value) } })
  const fibs = {
    systemPrompt: svc('systemPrompt', systemPrompt),
    webServer: svc('webServer', webServer),
    settings: withSettings ? svc('settings', settings) : null,
  }
  const install = (which, config = CONFIG) => {
    // 改写同 dsh/genui/index.mjs: 带着原插件的 Config, 于是档位字段到适配层时也是 Volatile 引用
    const p = which === 'edsl' ? { ...toCordis(edsl_genui), Config: original.Config } : original
    entry = { id: which === 'edsl' ? 'edsl-genui' : 'genui', fiber: root.plugin(p, { ...config }) }
    return entry.fiber
  }
  return { root, fibers, settle, sections, routes, writes, commits, fibs, svc, settings, systemPrompt, install, commit }
}

// 调路由: 交回 { status, body }
async function call(h, method, body) {
  const route = h.routes.get(PROMPT)
  assert.ok(route, 'no prompt route')
  const chunks = body === undefined ? [] : [Buffer.from(JSON.stringify(body))]
  const req = { method, async *[Symbol.asyncIterator]() { yield* chunks } }
  const res = { status: 0, body: '', writeHead(s) { this.status = s }, end(b) { this.body = b ?? '' } }
  await route.handler(req, res)
  await h.settle()
  return { status: res.status, body: res.body ? JSON.parse(res.body) : null }
}
const text = (h) => h.sections.get('genui:cards')?.text ?? null

// 三档的文本以原插件为准: 在原插件上依次切档记下
const TEXT = {}
{
  const h = host()
  h.install('orig')
  await h.settle()
  TEXT.standard = text(h)
  for (const m of ['mini', 'plus']) { await call(h, 'POST', { mode: m }); TEXT[m] = text(h) }
  assert.ok(TEXT.standard && TEXT.mini && TEXT.plus && new Set(Object.values(TEXT)).size === 3)
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }
async function both(f) { for (const which of ['orig', 'edsl']) await f(which) }

await check('装上: 两边都是 standard 那一段 (同名同次序同文本) 与同样的三条路由; GET 报告 standard、已持久', async () => {
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    assert.deepStrictEqual([...h.sections.keys()], ['genui:cards'], which)
    assert.strictEqual(h.sections.get('genui:cards').order, 80)
    assert.strictEqual(text(h), TEXT.standard, which)
    assert.deepStrictEqual([...h.routes.keys()].sort(), [...ROUTES].sort(), which)
    assert.deepStrictEqual((await call(h, 'GET')).body, { mode: 'standard', showPromptToggle: true, persisted: true }, which)
  })
})

await check('POST plus: 两边都换成 plus 那一段; 原插件写给 settings, 改写写进自己的数据 (提交 edslData), 写即重启外层', async () => {
  const end = {}
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    const runtime = h.routes.get(RUNTIME)
    const r = await call(h, 'POST', { mode: 'plus' })
    assert.deepStrictEqual(r, { status: 200, body: { mode: 'plus', showPromptToggle: true } }, which)
    assert.strictEqual(text(h), TEXT.plus, which)
    assert.deepStrictEqual((await call(h, 'GET')).body, { mode: 'plus', showPromptToggle: true, persisted: true }, which)
    end[which] = { settings: h.writes.map(([, p]) => p), data: h.commits.map((c) => c.edslData), runtimeKept: h.routes.get(RUNTIME) === runtime }
  })
  assert.deepStrictEqual(end, {
    orig: { settings: [{ promptMode: 'plus', promptEnabled: true, showPromptToggle: true }], data: [], runtimeKept: true },
    // 代价: 写即重启外层 (R2), 运行时路由也重新登记; 原来经 volatile 配置时只重载提示与端点两个子 fiber
    edsl: { settings: [], data: [{ chosen: true, mode: 'plus', show: true }], runtimeKept: false },
  })
})

await check('POST off 撤段, 再 POST mini 回来; 只改 showPromptToggle: 原插件不重放段, 改写写即重启 (段重放); 改写写回原值不动', async () => {
  const end = {}
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    await call(h, 'POST', { mode: 'off' })
    assert.strictEqual(text(h), null, which)
    await call(h, 'POST', { mode: 'mini' })
    assert.strictEqual(text(h), TEXT.mini, which)
    const def = h.sections.get('genui:cards')
    const r = await call(h, 'POST', { showPromptToggle: false })
    assert.deepStrictEqual(r.body, { mode: 'mini', showPromptToggle: false }, which)
    assert.strictEqual(text(h), TEXT.mini, which)
    const showKept = h.sections.get('genui:cards') === def
    const def2 = h.sections.get('genui:cards'), n = h.commits.length
    await call(h, 'POST', { mode: 'mini' })
    end[which] = [showKept, h.sections.get('genui:cards') === def2, h.commits.length - n]
  })
  assert.deepStrictEqual(end, { orig: [true, true, 0], edsl: [false, true, 0] })
})

await check('settings 离开再回来 (审计 C3): 原插件退回 standard, 改写仍是写进配置的 plus', async () => {
  const end = {}
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    await call(h, 'POST', { mode: 'plus' })
    h.fibs.settings.dispose()
    await h.settle()
    h.fibs.settings = h.svc('settings', h.settings)
    await h.settle()
    end[which] = [text(h) === TEXT.plus ? 'plus' : text(h) === TEXT.standard ? 'standard' : text(h), (await call(h, 'GET')).body.mode]
  })
  assert.deepStrictEqual(end, { orig: ['standard', 'standard'], edsl: ['plus', 'plus'] })
})

await check('没有 settings: 原插件在内存里换段 (重载即丢), 报告未持久; 改写照常写进自己的数据', async () => {
  const end = {}
  await both(async (which) => {
    const h = host({ settings: false })
    h.install(which)
    await h.settle()
    const g = (await call(h, 'GET')).body
    const r = await call(h, 'POST', { mode: 'plus' })
    end[which] = [g.persisted, r.status, text(h) === TEXT.plus ? 'plus' : 'standard']
  })
  assert.deepStrictEqual(end, { orig: [false, 200, 'plus'], edsl: [true, 200, 'plus'] })
})

// 原插件的 Config 把 promptMode、promptEnabled、showPromptToggle 标成 volatile (extra('volatile', true)), dsh 的 schemastery
// 因此交给 apply 的是 Volatile 引用 (值经 .get() 读), 原插件却直接比较 config.promptEnabled !== false、isGenuiPromptMode(config.promptMode),
// 读不到写进配置的档位: 重启之后总是 standard. 改写的外部读取经适配层解开引用.
await check('配置里已有档位 (上次写进去的 plus, 或 promptEnabled 为 false): 改写照它装上; 原插件读到的是引用, 仍是 standard', async () => {
  const end = {}
  await both(async (which) => {
    const tiers = []
    for (const config of [{ ...CONFIG, promptMode: 'plus' }, { ...CONFIG, promptEnabled: false }]) {
      const h = host()
      h.install(which, config)
      await h.settle()
      tiers.push(text(h) === TEXT.plus ? 'plus' : text(h) === TEXT.standard ? 'standard' : text(h))
    }
    end[which] = tiers
  })
  assert.deepStrictEqual(end, { orig: ['standard', 'standard'], edsl: ['plus', null] })
})

await check('改写的数据随条目配置走: 带着提交过的配置重装即是 plus; 选过的数据优先于配置里的档位字段', async () => {
  const h = host()
  h.install('edsl')
  await h.settle()
  await call(h, 'POST', { mode: 'plus' })
  const saved = h.commits.at(-1)
  const h2 = host()
  h2.install('edsl', saved)
  await h2.settle()
  assert.strictEqual(text(h2), TEXT.plus)
  const h3 = host()
  h3.install('edsl', { ...CONFIG, promptMode: 'mini', edslData: { chosen: true, mode: 'off', show: false } })
  await h3.settle()
  assert.strictEqual(text(h3), null)
  assert.deepStrictEqual((await call(h3, 'GET')).body, { mode: 'off', showPromptToggle: false, persisted: true })
})

await check('systemPrompt 换实例: 原插件整个重载 (路由重新登记), 改写只重载提示子 fiber (路由不动)', async () => {
  const end = {}
  await both(async (which) => {
    const h = host()
    h.install(which)
    await h.settle()
    const runtime = h.routes.get(RUNTIME)
    h.fibs.systemPrompt.restart()
    await h.settle()
    assert.strictEqual(text(h), TEXT.standard, which)
    end[which] = h.routes.get(RUNTIME) === runtime
  })
  assert.deepStrictEqual(end, { orig: false, edsl: true })
})

await check('段名被占时装上: 原插件整个 FAILED、路由全无; 改写只有提示子 fiber FAILED, 路由与外层照常; 占位撤掉后恢复', async () => {
  const end = {}
  await both(async (which) => {
    const h = host()
    const off = h.systemPrompt.section({ name: 'genui:cards', order: 1, text: 'squatter' })
    const f = h.install(which)
    await h.settle()
    const failed = [...h.fibers].filter((x) => x.uid !== null && STATES[x.state] === 'FAILED').map((x) => x.runtime?.name ?? x.name)
    end[which] = [STATES[f.state], h.routes.size, failed.length]
    off()
    if (which === 'edsl') {
      // 视图没变, 失败不清除 (ViewFail); systemPrompt 换实例即重来
      h.fibs.systemPrompt.restart()
      await h.settle()
      assert.strictEqual(text(h), TEXT.standard)
    }
  })
  assert.deepStrictEqual(end, { orig: ['FAILED', 0, 1], edsl: ['ACTIVE', 3, 1] })
})

await check('卸载: 两边都不剩段与路由; 再装照常', async () => {
  await both(async (which) => {
    const h = host()
    const f = h.install(which)
    await h.settle()
    await call(h, 'POST', { mode: 'mini' })
    f.dispose()
    await h.settle()
    assert.deepStrictEqual([h.sections.size, h.routes.size], [0, 0], which)
    h.install(which)
    await h.settle()
    assert.strictEqual(h.routes.size, 3, which)
  })
})

await check('loader 写回配置按 Config 简化 (internal/commit 里 schema.simplify): 原插件的 Config 丢掉 edslData, keepData 包过的留下', async () => {
  // 真实宿主上 (checker/real/run-genui.sh) 数据只活在内存里、条目重装即丢, 原因在这一步; dsh/genui/index.mjs 导出的是包过的
  const C = original.Config
  assert.strictEqual(typeof C?.simplify, 'function', 'the original Config is not Schemastery')
  const data = { chosen: true, mode: 'plus', show: false }
  const raw = { ...CONFIG, edslData: data }
  const plus = { ...CONFIG, promptMode: 'plus', edslData: data }
  // 其余都是默认值时整份简化成 null; 有别的非默认字段时只留声明过的键. 两种都丢掉 edslData
  assert.strictEqual(C.simplify(raw), null)
  assert.deepStrictEqual(C.simplify(plus), { promptMode: 'plus' })
  const K = keepData(C)
  assert.deepStrictEqual(K.simplify(raw), { edslData: data })
  assert.deepStrictEqual(K.simplify(plus), { promptMode: 'plus', edslData: data })
  assert.strictEqual(K.simplify(CONFIG), null)
  // 解析照旧 (volatile 字段是新包的引用, 比读出来的值)
  const [k, c] = [K(CONFIG), C(CONFIG)]
  for (const f of ['promptMode', 'promptEnabled', 'showPromptToggle']) assert.strictEqual(k[f].get(), c[f].get(), f)
  assert.deepStrictEqual([k.sectionName, k.sectionOrder], [c.sectionName, c.sectionOrder])
})

out(`${checks} checks passed`)
