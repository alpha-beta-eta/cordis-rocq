// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/net.mjs edsl/out/racket/examples.js
// 原语 listen 与 connect 在真实的 Cordis 上 (经 runtime/cordis.js 的异步获取): 与 rt.js 用同一份实现.

import assert from 'node:assert'
import path from 'node:path'
import http from 'node:http'
import net from 'node:net'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, resources, contributions } = require('../runtime/cordis.js')
const { I, prim } = require('../runtime/rt.js')
const { wsServer } = require('./wsserver.js')
const P = require(path.resolve(process.argv[2]))

const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
// 异步获取要等真实的 I/O, 让出事件循环若干次不够, 按时间等
const settle = async (ms = 100) => { await sleep(ms) }
const get = (url) => new Promise((resolve, reject) => {
  const req = http.get(url, { agent: false }, (res) => { let s = ''; res.on('data', (d) => (s += d)); res.on('end', () => resolve(s)) })
  req.on('error', reject)
})
const refused = (url) => get(url).then(() => false, (e) => e.code === 'ECONNREFUSED' || e.code === 'ECONNRESET')
const freePort = () => new Promise((r) => { const s = net.createServer().listen(0, '127.0.0.1', () => { const p = s.address().port; s.close(() => r(p)) }) })
const bindable = (port) => new Promise((r) => {
  const s = net.createServer()
  s.once('error', () => r(false))
  s.listen(port, '127.0.0.1', () => s.close(() => r(true)))
})

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

const root = new Context()
let host = root.plugin(toCordis(P.tools_host))
const w = root.plugin(toCordis(P.web))
await settle()
const tool = (n) => contributions(root, 'tools').find((c) => c.name === n)

await check('listen: 装上后可以访问, 端口由系统选', async () => {
  assert.strictEqual(STATES[w.state], 'ACTIVE')
  assert.strictEqual(await get(tool('web').exec() + 'x'), 'hello /x')
})

await check('依赖 (tools) 离开: 插件撤回, 服务器停止; 依赖回来, 起一个新的', async () => {
  const url = tool('web').exec()
  host.dispose()
  await settle()
  assert.ok(await refused(url))
  host = root.plugin(toCordis(P.tools_host))
  await settle()
  assert.strictEqual(await get(tool('web').exec() + 'y'), 'hello /y')
})

// rt.js 在这里走补偿 (test/net.js); dsh 自带的 Cordis 卸载时先等在途的那次迭代, 所以获取照常提交、再按
// 撤销栈释放, 适配层的补偿分支走不到. 两条路的结果相同: 获取过的端口都已释放.
await check('等绑定的回答时卸载: Cordis 先等这次获取提交, 再按撤销栈释放; 端口空出, 没有残留', async () => {
  const port = await freePort()
  const before = resources.released.length + resources.compensated.length, held = resources.held.size
  let issued = false
  const f = root.plugin(toCordis({ name: 'late', inject: [], optional: [], provide: [],
    *body() { issued = true; yield I.resource(prim('listen'), [port, (req, res) => res.end('late')]) } }))
  while (!issued) await sleep(1) // 获取已经发出, 回答还没有到
  f.dispose()
  await settle()
  assert.strictEqual(resources.released.length + resources.compensated.length, before + 1)
  assert.strictEqual(resources.held.size, held)
  assert.ok(await bindable(port))
})

await check('固定端口被占: 后来的获取被拒, fiber 停在 FAILED', async () => {
  const port = await freePort()
  const body = (n) => ({ name: n, inject: [], optional: [], provide: [],
    *body() { yield I.resource(prim('listen'), [port, (req, res) => res.end(n)]) } })
  const a = root.plugin(toCordis(body('a')))
  await settle()
  const b = root.plugin(toCordis(body('b')))
  await settle()
  assert.strictEqual(STATES[a.state], 'ACTIVE')
  assert.strictEqual(STATES[b.state], 'FAILED')
  assert.strictEqual(await get(`http://127.0.0.1:${port}/`), 'a')
  b.dispose(); a.dispose()
  await settle()
  assert.ok(await bindable(port))
})

const srv = wsServer(18644)
await srv.ready

await check('connect: 连上后收发; 插件卸载即由客户端发起关闭', async () => {
  const l = root.plugin(toCordis(P.link))
  await settle()
  assert.strictEqual(STATES[l.state], 'ACTIVE')
  assert.strictEqual(await tool('link').exec('hi'), 'echo:hi')
  const c = [...srv.conns][0]
  l.dispose()
  await settle()
  assert.ok(c.closedByClient)
  assert.strictEqual(srv.conns.size, 0)
})

await check('connect 连不上: fiber 停在 FAILED', async () => {
  const port = await freePort()
  const f = root.plugin(toCordis({ name: 'nowhere', inject: [], optional: [], provide: [],
    *body() { yield I.resource(prim('connect'), [`ws://127.0.0.1:${port}/`]) } }))
  await settle()
  assert.strictEqual(STATES[f.state], 'FAILED')
  f.dispose()
})

await check('插件卸载: 每个提交的获取都已释放, 没有泄漏', async () => {
  w.dispose()
  await settle()
  assert.deepStrictEqual([...resources.held], [])
  assert.deepStrictEqual(resources.leaked, [])
})

await srv.close()
console.log(`${checks} checks passed`)
process.exit(0)
