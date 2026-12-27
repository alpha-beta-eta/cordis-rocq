// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/crash.mjs edsl/out/racket/examples.js
// edsl/PROTOTYPE.md 10.56 在真实的 Cordis 上 (经 runtime/cordis.js): tcp, crash (Active 时与加载中), connect 的重连. 与 rt.js
// (test/crash.js) 用同一份原语实现; 这里看的是适配层把 crash 记成 Cordis 的失败: 状态 FAILED, 种类 external, 依赖换了才清除.

import assert from 'node:assert'
import path from 'node:path'
import net from 'node:net'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, resources, contributions, failureKind, useWorld } = require('../runtime/cordis.js')
const { I, prim } = require('../runtime/rt.js')
const { wsServer } = require('./wsserver.js')
const P = require(path.resolve(process.argv[2]))

import { STATES, FIBER_EVENT, gone, failure, LINE } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)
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

// observe 的回答变了即重启 (fork 线是核心的 rereadWorld 调 fiber.restart), 这次加载里还在等的异步获取回来时加载可能已被放弃:
// 回来的要进这次加载的撤销栈, 由卸载按后进先出释放。fork 线原先漏掉它, 卸载以后还占着一份 (edsl/FREER.md 34.8、35, freer-diff 种子 5 第 225 例)
const observer = (mod, freer) => {
  const steps = (I) => [I.observe({ x: 2 }), I.resource(mod, [1, false]), I.resource(mod, [2, true])]
  const node = (ops) => (ops.length === 0 ? { done: true } : { op: ops[0], next: () => node(ops.slice(1)) })
  return { name: freer ? 'observer-freer' : 'observer', inject: [], local: [], optional: ['k'], provide: [], exports: {},
    ...(freer ? { freer: true, body: () => node(steps(I)) } : { body: function* () { for (const o of steps(I)) yield o } }) }
}
for (const freer of LINE === 'fork' ? [false, true] : [false]) {
  await check(`observe 的回答变了而重启, 中途的异步获取也释放; 每个资源只占一份, 卸载后都放了${freer ? ' (freer 程序)' : ''}`, async () => {
    const live = new Map(), order = []
    const mod = {
      acquire(v, async) { const h = { v }; const take = () => { live.set(v, (live.get(v) ?? 0) + 1); return h }; return async ? new Promise((r) => setImmediate(() => r(take()))) : take() },
      release(h) { order.push(h.v); const c = live.get(h.v) - 1; if (c > 0) live.set(h.v, c); else live.delete(h.v) },
    }
    let ver = 0
    const watchers = new Set()
    const world = (name, req) => ({ n: req.x + 10 * ver })
    world.subscribe = (name, req, notify) => { watchers.add(notify); return () => watchers.delete(notify) }
    const restore = useWorld(world)
    const prov = (name) => ({ name, inject: [], local: [], optional: [], provide: ['k'], exports: { k: 0 }, body: function* () { yield I.provide('k', { n: 1 }) } })
    const held = () => [...live].sort((x, y) => x[0] - y[0])
    let pk = root.plugin(toCordis(prov('Pk1')))
    const f = root.plugin(toCordis(observer(mod, freer)))
    await settle(200)
    assert.deepStrictEqual(held(), [[1, 1], [2, 1]])
    // 回答变了 (重启) 之后不等平静就撤掉 k: 重启的那次加载在等资源 2 的时候被放弃
    ver++
    for (const n of [...watchers]) n()
    pk.dispose()
    await settle(200)
    pk = root.plugin(toCordis(prov('Pk2')))
    await settle(200)
    assert.deepStrictEqual(held(), [[1, 1], [2, 1]], '每个资源只占一份')
    f.dispose(); pk.dispose()
    await settle(200)
    assert.deepStrictEqual(held(), [], '卸载后都放了')
    // 每次撤销都是后进先出, 落地的获取也在撤销栈里自己的位置上 (edsl/FREER.md 35)
    assert.deepStrictEqual(order, order.map((_, i) => (i % 2 === 0 ? 2 : 1)), `释放次序 ${order}`)
    restore()
  })
}

await check('全部卸载: 每个提交的获取都已释放, 没有泄漏', async () => {
  host.dispose()
  await settle()
  assert.deepStrictEqual([...resources.held], [])
  assert.deepStrictEqual(resources.leaked, [])
})

console.log(`${checks} checks passed`)
process.exit(0)
