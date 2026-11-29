// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/prim.mjs edsl/out/racket/examples.js
// 运行时的原语在真实的 Cordis 上 (经 runtime/cordis.js): 与 rt.js 用同一份实现, 时钟是假的.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, resources } = require('../runtime/cordis.js')
const { useClock } = require('../runtime/rt.js')
const { fakeClock } = require('./clock.js')
const tick = require('../payload/tick.js')
const P = require(path.resolve(process.argv[2]))

const clock = fakeClock()
useClock(clock)
const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 50; i++) await turn() }

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

const root = new Context()
let host = root.plugin(toCordis(P.tools_host))
const t = root.plugin(toCordis(P.ticker))
await settle()

await check('装上: 两个计时器, 回调按时调用', () => {
  assert.strictEqual(clock.live(), 2)
  clock.advance(2000)
  assert.deepStrictEqual(tick.calls, ['once', 'beat', 'beat'])
})

await check('插件卸载: 计时器全部清除, 之后不再调用', async () => {
  t.dispose()
  await settle()
  assert.strictEqual(clock.live(), 0)
  clock.advance(5000)
  assert.strictEqual(tick.calls.length, 3)
  assert.deepStrictEqual([...resources.held], [])
})

await check('依赖 (tools) 离开: 插件撤回, 计时器随之清除; 依赖回来, 计时器重新排上', async () => {
  const t2 = root.plugin(toCordis(P.ticker))
  await settle()
  assert.strictEqual(clock.live(), 2)
  host.dispose()
  await settle()
  assert.strictEqual(clock.live(), 0)
  host = root.plugin(toCordis(P.tools_host))
  await settle()
  assert.strictEqual(clock.live(), 2)
  t2.dispose()
  await settle()
  assert.strictEqual(clock.live(), 0)
})

console.log(`${checks} checks passed`)
process.exit(0)
