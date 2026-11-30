// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/worker.mjs edsl/out/racket/examples.js
// 原语 worker 在真实的 Cordis 上 (经 runtime/cordis.js): 与 rt.js 用同一份实现.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, resources, contributions } = require('../runtime/cordis.js')
const { prims } = require('../runtime/rt.js')
const P = require(path.resolve(process.argv[2]))

const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const settle = () => sleep(50)
const within = (pr, ms = 3000) => {
  let t
  return Promise.race([pr, new Promise((_, rej) => { t = setTimeout(() => rej(new Error('超时')), ms) })]).finally(() => clearTimeout(t))
}
// 适配层不交出句柄: 包一层 acquire, 把交出去的句柄记下来, 用来看线程是否退出
const made = []
const acquire = prims.worker.acquire
prims.worker.acquire = (...a) => { const w = acquire(...a); made.push(w); return w }

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

const root = new Context()
let host = root.plugin(toCordis(P.tools_host))
const p = root.plugin(toCordis(P.pool))
await settle()
const tool = () => contributions(root, 'tools').find((c) => c.name === 'square')

await check('装上: 工具经消息与线程往返', async () => {
  assert.strictEqual(made.length, 1)
  assert.strictEqual(await within(tool().exec(6)), 18)
})

await check('依赖 (tools) 离开: 插件撤回, 线程 terminate; 依赖回来, 起一个新线程', async () => {
  host.dispose()
  await settle()
  await within(made[0].exited)
  host = root.plugin(toCordis(P.tools_host))
  await settle()
  assert.strictEqual(made.length, 2)
  assert.strictEqual(await within(tool().exec(2)), 6)
})

await check('插件卸载: 线程 terminate, 每个获取都已释放, 没有泄漏', async () => {
  p.dispose()
  await settle()
  await within(made[1].exited)
  assert.deepStrictEqual([...resources.held], [])
  assert.deepStrictEqual(resources.leaked, [])
})

console.log(`${checks} checks passed`)
process.exit(0)
