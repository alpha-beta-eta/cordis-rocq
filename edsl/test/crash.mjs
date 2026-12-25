// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/crash.mjs edsl/out/racket/examples.js
// edsl/PROTOTYPE.md 10.56 在真实的 Cordis 上 (经 runtime/cordis.js): tcp, crash (Active 时与加载中), connect 的重连. 与 rt.js
// (test/crash.js) 用同一份原语实现; 这里看的是适配层把 crash 记成 Cordis 的失败: 状态 FAILED, 种类 external, 依赖换了才清除.

import assert from 'node:assert'
import path from 'node:path'
import net from 'node:net'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, resources, contributions, failureKind } = require('../runtime/cordis.js')
const { I, prim } = require('../runtime/rt.js')
const { wsServer } = require('./wsserver.js')
const P = require(path.resolve(process.argv[2]))

import { STATES, FIBER_EVENT, gone, failure } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const settle = async (ms = 100) => { await sleep(ms) }
const until = async (f, ms = 5000) => { const t0 = Date.now(); while (!f()) { if (Date.now() - t0 > ms) throw new Error('超时'); await sleep(10) } }
const alive = (pid) => { try { process.kill(pid, 0); return true } catch (e) { return e.code !== 'ESRCH' } }
const talk = (port, text) => new Promise((resolve, reject) => {
  const s = net.connect(port, '127.0.0.1', () => s.write(text))
  s.setEncoding('utf8')
  s.once('data', (d) => { s.end(); resolve(d) })
  s.once('error', reject)
})

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

const root = new Context()
const host = root.plugin(toCordis(P.tools_host))
await settle()
const tool = (n) => contributions(root, 'tools').find((c) => c.name === n)

await check('tcp: 连接交给处理器; 卸载即停止监听', async () => {
  const e = root.plugin(toCordis(P.echo))
  await settle()
  assert.strictEqual(STATES[e.state], 'ACTIVE')
  const port = Number(tool('echo').exec().split(':')[1])
  assert.strictEqual(await talk(port, 'hi'), 'echo:hi')
  e.dispose()
  await settle()
  await assert.rejects(talk(port, 'x'), (err) => err.code === 'ECONNREFUSED')
})

await check('process 带 crash, Active 时子进程退出: fiber FAILED (种类 external), 工具撤回; 卸载时终止的不算', async () => {
  const b = root.plugin(toCordis(P.backend))
  await settle()
  assert.strictEqual(STATES[b.state], 'ACTIVE')
  const pid = tool('backend').exec()
  process.kill(pid, 'SIGKILL')
  await until(() => STATES[b.state] === 'FAILED')
  assert.strictEqual(failureKind(b), 'external')
  // fork 线上资源经 fiber.hold 结束, 失败是核心的 ExternalError (what 为 resource), 适配层的 crash 在它的 cause 里 (edsl/FREER.md 33.3)
  const why = failure(b)
  assert.match(String((why.what === 'resource' ? why.cause : why).message), /^crash: process exited/)
  assert.strictEqual(tool('backend'), undefined)
  // 同一个视图下失败一直有效: 无关的服务变化不让它重来
  const other = root.plugin(toCordis({ name: 'other', inject: [], optional: [], provide: ['unrelated'], *body() { yield I.provide('unrelated', {}) } }))
  await settle()
  assert.strictEqual(STATES[b.state], 'FAILED')
  other.dispose()
  b.dispose()
  await settle()
})

await check('crash 的失败对视图有效: 依赖换了提供者即清除, 重新加载 (新进程)', async () => {
  const svc = (kind) => toCordis({ name: `svc-${kind}`, inject: [], optional: [], provide: ['svc'], *body() { yield I.provide('svc', { kind }) } })
  let s = root.plugin(svc('one'))
  let pid = null
  const dep = root.plugin(toCordis({ name: 'dep', inject: ['svc'], optional: [], provide: [],
    *body() {
      yield I.read('svc')
      const p = yield I.resource(prim('process'), [process.execPath, ['-e', 'process.stdin.resume()'], { crash: true }])
      yield I.put('svc', { pid: I.lazy('payload/pid.js', [p]) })
    } }))
  await settle()
  assert.strictEqual(STATES[dep.state], 'ACTIVE')
  const fiber = dep
  pid = contributions(root, 'svc')[0].pid()
  process.kill(pid, 'SIGKILL')
  await until(() => STATES[dep.state] === 'FAILED')
  s.dispose()
  s = root.plugin(svc('two'))
  await until(() => STATES[dep.state] === 'ACTIVE')
  assert.strictEqual(failureKind(fiber), null)
  const pid2 = contributions(root, 'svc')[0].pid()
  assert.notStrictEqual(pid2, pid)
  dep.dispose(); s.dispose()
  await settle()
  await until(() => !alive(pid2))
})

await check('crash 发生在加载中 (还有指令要走): 加载在下一条指令前失败, 种类 external, 前缀照常释放', async () => {
  let go
  const gate = new Promise((r) => { go = r })
  const slow = { acquire: () => gate, release: () => {} }
  // 包一层记下 process 原语交出的东西 (获取仍在适配层的 withCrash 里, crash 照样认得所在 fiber)
  let proc = null
  const rec = { acquire: (...a) => (proc = prim('process').acquire(...a)), release: (p) => prim('process').release(p) }
  const before = resources.released.length
  const f = root.plugin(toCordis({ name: 'mid', inject: [], optional: [], provide: [],
    *body() {
      yield I.resource(rec, [process.execPath, ['-e', 'process.stdin.resume()'], { crash: true }])
      yield I.resource(slow, [])
    } }))
  await settle()
  assert.strictEqual(STATES[f.state], 'LOADING')
  const fiber = f
  const child = proc.pid
  process.kill(child, 'SIGKILL')
  await sleep(100)
  go('slow')
  await until(() => STATES[f.state] === 'FAILED')
  assert.strictEqual(failureKind(fiber), 'external')
  assert.strictEqual(resources.released.length, before + 2)
  f.dispose()
  await settle()
})

const srv = wsServer(18644)
await srv.ready

await check('connect 的重连: 断开后重试连上, Active 不变; 都连不上才最终关闭, 带 crash 时 FAILED', async () => {
  const l = root.plugin(toCordis(P.relink))
  await settle()
  assert.strictEqual(STATES[l.state], 'ACTIVE')
  assert.strictEqual(await tool('relink').exec('a'), 'echo:a')
  const old = [...srv.conns][0]
  srv.dropAll()
  await until(() => srv.conns.size === 1 && ![...srv.conns].includes(old))
  await sleep(50)
  assert.strictEqual(await tool('relink').exec('b'), 'echo:b')
  assert.strictEqual(STATES[l.state], 'ACTIVE')
  await srv.close()
  await until(() => STATES[l.state] === 'FAILED')
  assert.strictEqual(failureKind(l), 'external')
  assert.strictEqual(tool('relink'), undefined)
  l.dispose()
  await settle()
})

await check('全部卸载: 每个提交的获取都已释放, 没有泄漏', async () => {
  host.dispose()
  await settle()
  assert.deepStrictEqual([...resources.held], [])
  assert.deepStrictEqual(resources.leaked, [])
})

console.log(`${checks} checks passed`)
process.exit(0)
