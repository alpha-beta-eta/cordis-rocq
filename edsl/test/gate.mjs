// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/gate.mjs edsl/out/racket/examples.js
// 运行时的模块闸门 (runtime/gate.js, docs/EDSL.md 10.22) 在真实的 Cordis 上 (经 runtime/cordis.js): 适配层加载载荷用的是
// rt.js 的同一份 I.lazy 与 payload, 不同的是环境: checker/register.mjs 装了异步钩子, 又给 Module._resolveFilename 打了补丁,
// Worker 线程在 Node 22 上不能同时有两种钩子 (gate.js 的 workerOptions). 这里查闸门在这个环境里照样起作用.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { I, toCordis, contributions, resources, useGate } = require('../runtime/cordis.js')
const { prim, prims, payload, unwrap } = require('../runtime/rt.js')
const gate = require('../runtime/gate.js')
const P = require(path.resolve(process.argv[2]))

const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const settle = () => sleep(50)
const within = (pr, ms = 5000) => {
  let t
  return Promise.race([pr, new Promise((_, rej) => { t = setTimeout(() => rej(new Error('超时')), ms) })]).finally(() => clearTimeout(t))
}
const refused = (f, what) => assert.throws(f, (e) => e.code === 'ERR_EDSL_GATE' && e.message.includes(what), `应被闸门拒绝: ${what}`)

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

const plugin = (name, body) => ({ name, inject: ['tools'], local: [], optional: [], provide: [], exports: {}, body })
// 适配层不交出句柄: 包一层 acquire, 线程一起来就接住它的消息与错误 (与 worker.mjs 同法)
const threads = []
const acquire = prims.worker.acquire
prims.worker.acquire = (...a) => {
  const w = acquire(...a)
  const t = { w, message: new Promise((r) => w.on('message', r)), error: new Promise((r) => w.on('error', r)) }
  threads.push(t)
  return w
}
let hatch = null
const probe = plugin('gate-probe', function* () {
  yield I.resource(prim('worker'), ['test/gate/worker-timers.js'])
  yield I.resource(prim('worker'), ['test/workers/spawn.js'])
  const r = yield I.resource(payload('test/gate/resource.js'), [])
  yield I.put('tools', { name: 'direct', public: true, prio: 0, exec: I.lazy('test/gate/direct.js', []) })
  yield I.put('tools', { name: 'indirect', public: true, prio: 0, exec: I.lazy('test/gate/indirect.js', []) })
  yield I.put('tools', { name: 'any', public: true, prio: 0, exec: I.lazy('test/gate/any.js', []) })
  hatch = unwrap(r)
})

if (!gate.active()) useGate()
const root = new Context()
root.plugin(toCordis(P.tools_host))
const p = root.plugin(toCordis(probe))
await settle()
const tool = (name) => contributions(root, 'tools').find((c) => c.name === name)

await check('装上: 三个获取都在 (两个线程、一个资源模块); 资源模块经帮手模块 require child_process 放行', () => {
  assert.strictEqual(resources.held.size, 3)
  assert.deepStrictEqual(hatch, { direct: 'function', helper: 'function' })
})

await check('闭包载荷: 直接与经帮手模块 require child_process 都被拒; 宿主 (这个测试、Cordis、checker 的钩子) 照常', () => {
  refused(() => tool('direct').exec(), 'closure payload test/gate/direct.js may not require "child_process"')
  refused(() => tool('indirect').exec(), 'test/gate/lib/spawner.js')
  assert.strictEqual(tool('any').exec('fs'), 'object')
  assert.strictEqual(typeof require('child_process').spawn, 'function')
})

await check('Worker 脚本 (checker 的 --import 不传进线程): 计时器放行, child_process 被拒; 顶层起子进程的脚本报错退出', async () => {
  const [w, s] = threads
  w.w.postMessage('go')
  assert.deepStrictEqual(await within(w.message), { timers: 'function', cp: 'ERR_EDSL_GATE' })
  assert.match(await within(s.error), /gate: worker script test\/workers\/spawn\.js may not require "child_process"/)
  await within(s.w.exited)
})

await check('卸载: 线程 terminate, 获取全部释放, 没有泄漏', async () => {
  p.dispose()
  await settle()
  await within(threads[0].w.exited)
  assert.deepStrictEqual([...resources.held], [])
  assert.deepStrictEqual(resources.leaked, [])
})

console.log(`${checks} checks passed`)
process.exit(0)
