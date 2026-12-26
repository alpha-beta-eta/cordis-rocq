// 用法 (WSL, 仓库根目录下): WE_ORIG=<装好的 dsh-plugin-wallpaper-engine>/lib/index.js \
//   node --no-warnings --import ./edsl/register.mjs edsl/test/wallpaper.mjs
// dsh-plugin-wallpaper-engine 1.4.3 主行的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/wallpaper 装) 在真实的 Cordis 上,
// 宿主服务是桩. 业务逻辑是原插件的发布包; 它静态 import 子包, 所以要装好的依赖树 (npm install dsh-plugin-wallpaper-engine@1.4.3),
// WE_ORIG 指向其中的 lib/index.js. 子包行 (fonts、mascot-avatar、fx) 用原插件的, 经改写提供的 wallpaperEngineHost 装上.
// 检查: 登记 9 条路由与服务; 子包行经服务登记自己的路由; 设置路由在调用期读 loader; loader 出现只重载设置路由的子 fiber;
// webServer 消失只停下路由的子 fiber, 服务不动, 只 inject 服务的 fx 照常 (原插件主行这时停下, fx 跟着停下);
// 一条路由被占只坏它那一族 (原插件吞掉撞名, 被占的路由由占位者答); 卸载无残留, 子包行停下.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import http from 'node:http'
import { createRequire } from 'node:module'
import { pathToFileURL } from 'node:url'
import { Context } from '@deepseek-ai/cordis'
import { FIBER_EVENT, STATES, dshRoot, gone, stateName, incarnations } from './gen.mjs'

const ORIG = process.env.WE_ORIG
if (!ORIG) throw new Error('set WE_ORIG')
process.env.HOME = process.env.USERPROFILE = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-we-'))
process.env.DSH_WE_SKIP_HOST_CHECK = '1' // 主行的 profile 侧自检读 ~/.dsh 下的 profile, 这里没有 profile
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { edsl_wallpaper_engine } = require('../out/racket/dsh.js')
const nm = path.resolve(path.dirname(ORIG), '..', '..')
const sub = async (name) => import(pathToFileURL(path.join(nm, name, 'lib', 'index.js')).href)

const turn = () => new Promise((r) => setImmediate(r))
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
const FAMILIES = ['edsl-wallpaper-engine-diag', 'edsl-wallpaper-engine-presets', 'edsl-wallpaper-engine-settings',
  'edsl-wallpaper-engine-cachedir', 'edsl-wallpaper-engine-rope']
const NAMES = ['edsl-wallpaper-engine', ...FAMILIES]
const MINE = ['/wallpaper-engine/client-diag', '/diag', '/wallpaper-engine/diag', '/wallpaper-engine/diag-log',
  '/wallpaper-engine/glass-presets', '/wallpaper-engine/settings', '/wallpaper-engine/cache-dir',
  '/wallpaper-engine/cache-dir/browse', '/wallpaper-engine/rope-art']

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
  const routes = new Map()
  const webServer = () => ({
    register(r) {
      if (routes.has(r.path)) throw new Error(`webserver: duplicate route ${r.path}`)
      routes.set(r.path, r)
      return () => { if (routes.get(r.path) === r) routes.delete(r.path) }
    },
    registerUpgrade() { return () => {} },
  })
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && !gone(f))
  const state = (n) => stateName(named(n).at(-1), n)
  return { root, fibers, settle, routes, webServer, named, state }
}

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
// 真的 HTTP 服务, 把请求交给当时登记的路由 (精确匹配优先, 再按最长前缀)
const server = http.createServer((req, res) => {
  const p = new URL(req.url, 'http://x').pathname
  let r = h.routes.get(p)
  if (!r || (r.kind ?? 'exact') !== 'exact' && r.path !== p) r = undefined
  r ??= [...h.routes.values()].filter((x) => x.kind === 'prefix' && (p === x.path || p.startsWith(x.path + '/')))
    .sort((a, b) => b.path.length - a.path.length)[0]
  if (!r) { res.writeHead(404); res.end(); return }
  Promise.resolve(r.handler(req, res)).catch((e) => { res.writeHead(599); res.end(String(e?.message)) })
})
await new Promise((r) => server.listen(0, '127.0.0.1', r))
const base = `http://127.0.0.1:${server.address().port}`
const get = async (p) => { const res = await fetch(base + p); return { status: res.status, text: await res.text() } }

const sidebar = { entries: () => [{ options: { name: 'dsh-better-sidebar', id: 'better-sidebar' }, disabled: false }] }
const svc = { webServer: h.root.plugin(provider('webServer', h.webServer())) }
const c = h.root.plugin(toCordis(edsl_wallpaper_engine))
const subs = {}
for (const n of ['dsh-plugin-wallpaper-engine-fonts', 'dsh-plugin-wallpaper-engine-mascot-avatar', 'dsh-plugin-wallpaper-engine-fx'])
  subs[n] = h.root.plugin(await sub(n), {})
await h.settle()
const inc = incarnations(h.root) // 判断重载用化身, 不用 fiber 对象 (gen.mjs)
const fiber = (n) => inc(h.named(n).at(-1))
const outerFiber = fiber('edsl-wallpaper-engine')
const subRoutes = () => [...h.routes.keys()].filter((p) => !MINE.includes(p))

await check('装上: 外层与五族路由的子 fiber ACTIVE; 9 条路由 (kind 与原插件相同); 服务 wallpaperEngineHost 有七个面', async () => {
  for (const n of NAMES) assert.strictEqual(h.state(n), 'ACTIVE', n)
  for (const p of MINE) assert.ok(h.routes.has(p), p)
  assert.deepStrictEqual(MINE.map((p) => h.routes.get(p).kind),
    ['exact', 'exact', 'exact', 'exact', 'prefix', 'prefix', 'exact', 'prefix', 'prefix'])
  const host = h.root.get('wallpaperEngineHost')
  assert.deepStrictEqual(Object.keys(host).sort(), ['apply', 'handOff', 'http', 'ids', 'keyNames', 'keys', 'schema'])
})

await check('原插件的子包行经改写提供的服务装上, 登记自己的路由 (fonts、mascot-avatar) ; fx 只 inject 服务', async () => {
  for (const n of Object.keys(subs)) assert.strictEqual(h.state(n), 'ACTIVE', n)
  const extra = subRoutes()
  assert.ok(extra.some((p) => p.includes('fontsets')), `fonts 的路由: ${extra.join(' ')}`)
  assert.ok(extra.some((p) => p.includes('mascot') || p.includes('avatar')), `mascot-avatar 的路由: ${extra.join(' ')}`)
})

await check('路由答得上: 设置路由在调用期读 loader, 没有 loader 时 betterSidebar 为假; 诊断与缓存目录照常', async () => {
  const s = await get('/wallpaper-engine/settings')
  assert.strictEqual(s.status, 200)
  assert.strictEqual(JSON.parse(s.text).betterSidebar, false)
  assert.strictEqual((await get('/wallpaper-engine/diag-log')).status, 200)
  assert.notStrictEqual((await get('/wallpaper-engine/rope-art/none.png')).status, 599)
})

await check('loader 出现: 只重载设置路由的子 fiber, 之后 betterSidebar 为真; 外层、别的族、子包行不动; 消失后回到假', async () => {
  const before = Object.fromEntries([...NAMES, ...Object.keys(subs)].map((n) => [n, fiber(n)]))
  svc.loader = h.root.plugin(provider('loader', sidebar))
  await h.settle()
  for (const n of Object.keys(before)) {
    assert.strictEqual(h.state(n), 'ACTIVE', n)
    if (n === 'edsl-wallpaper-engine-settings') assert.notStrictEqual(fiber(n), before[n], '设置路由重载了')
    else assert.strictEqual(fiber(n), before[n], `${n} 没动`)
  }
  assert.strictEqual(JSON.parse((await get('/wallpaper-engine/settings')).text).betterSidebar, true)
  svc.loader.dispose()
  await h.settle()
  assert.strictEqual(JSON.parse((await get('/wallpaper-engine/settings')).text).betterSidebar, false)
})

await check('webServer 消失: 只停下路由的子 fiber 与 inject webServer 的子包行, 外层与服务不动, fx 照常; 原插件主行这时连同 fx 一起停下', async () => {
  const fx = fiber('dsh-plugin-wallpaper-engine-fx')
  const service = h.root.get('wallpaperEngineHost')
  svc.webServer.dispose()
  await h.settle()
  for (const n of FAMILIES) assert.strictEqual(h.state(n), 'PENDING', n)
  assert.strictEqual(h.routes.size, 0)
  assert.strictEqual(fiber('edsl-wallpaper-engine'), outerFiber)
  assert.strictEqual(h.root.get('wallpaperEngineHost'), service)
  assert.strictEqual(h.state('dsh-plugin-wallpaper-engine-fx'), 'ACTIVE', 'webServer 不在时 fx 照常 (服务没撤)')
  svc.webServer = h.root.plugin(provider('webServer', h.webServer()))
  await h.settle()
  for (const n of [...NAMES, ...Object.keys(subs)]) assert.strictEqual(h.state(n), 'ACTIVE', n)
  for (const p of MINE) assert.ok(h.routes.has(p), p)
  assert.strictEqual(fiber('dsh-plugin-wallpaper-engine-fx'), fx)
  // 原插件主行: 它 inject webServer, webServer 换实例时整行重载, 服务撤销再提供, fx 跟着重载
  c.dispose()
  await h.settle()
  const o = h.root.plugin(await import(pathToFileURL(ORIG).href), {})
  await h.settle()
  assert.strictEqual(h.state('dsh-plugin-wallpaper-engine-fx'), 'ACTIVE')
  const fx2 = fiber('dsh-plugin-wallpaper-engine-fx')
  svc.webServer.dispose()
  await h.settle()
  assert.strictEqual(h.state('dsh-plugin-wallpaper-engine-fx'), 'PENDING', '原插件主行随 webServer 卸下, 服务撤销')
  svc.webServer = h.root.plugin(provider('webServer', h.webServer()))
  await h.settle()
  assert.strictEqual(h.state('dsh-plugin-wallpaper-engine-fx'), 'ACTIVE')
  // 同一个 fiber 重新加载了一次 (化身是 "fiber 号.加载次数"; 6d08023 换成化身时这里仍按相等比, 那样要求没有重载, 与上面的 PENDING 矛盾)
  const [id2, n2] = fx2.split('.'), [id3, n3] = fiber('dsh-plugin-wallpaper-engine-fx').split('.')
  assert.strictEqual(id3, id2)
  assert.strictEqual(Number(n3), Number(n2) + 1)
  o.dispose()
  await h.settle()
})

await check('路由被占时装上 (/diag): 只有诊断那一族 FAILED, 别的族、服务、子包行照常; 原插件吞掉撞名, 全部 ACTIVE, /diag 由占位者答', async () => {
  const squat = { kind: 'exact', path: '/diag', handler: (req, res) => { res.writeHead(200); res.end('squatter') } }
  h.routes.set('/diag', squat)
  const c2 = h.root.plugin(toCordis(edsl_wallpaper_engine))
  await h.settle()
  assert.strictEqual(h.state('edsl-wallpaper-engine-diag'), 'FAILED')
  for (const n of NAMES.filter((x) => x !== 'edsl-wallpaper-engine-diag')) assert.strictEqual(h.state(n), 'ACTIVE', n)
  for (const n of Object.keys(subs)) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.ok(!h.routes.has('/wallpaper-engine/diag-log'), '诊断族的另外三条一并不在')
  assert.strictEqual((await get('/wallpaper-engine/settings')).status, 200)
  c2.dispose()
  await h.settle()
  const o = h.root.plugin(await import(pathToFileURL(ORIG).href), {})
  await h.settle()
  assert.strictEqual(STATES[o.state], 'ACTIVE')
  assert.strictEqual((await get('/diag')).text, 'squatter')
  assert.ok(h.routes.has('/wallpaper-engine/diag-log'))
  o.dispose()
  await h.settle()
  h.routes.delete('/diag')
})

await check('卸载: 9 条路由与服务都不在, 子包行停在 PENDING、它们的路由撤下; 旧的路由处理器调用即抛错; 再装后子包行回来', async () => {
  const c3 = h.root.plugin(toCordis(edsl_wallpaper_engine))
  await h.settle()
  const old = h.routes.get('/wallpaper-engine/settings')
  c3.dispose()
  await h.settle()
  assert.strictEqual(h.routes.size, 0)
  assert.strictEqual(h.root.get('wallpaperEngineHost'), undefined)
  for (const n of Object.keys(subs)) assert.strictEqual(h.state(n), 'PENDING', n)
  assert.throws(() => old.handler({}, {}))
  const c4 = h.root.plugin(toCordis(edsl_wallpaper_engine))
  await h.settle()
  for (const n of [...NAMES, ...Object.keys(subs)]) assert.strictEqual(h.state(n), 'ACTIVE', n)
  c4.dispose()
  for (const s of Object.values(subs)) s.dispose()
  await h.settle()
  assert.strictEqual(h.routes.size, 0)
})

out(`${checks} checks passed`)
server.close()
process.exit(0)
