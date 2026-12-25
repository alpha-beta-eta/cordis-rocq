// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/ext.mjs edsl/out/racket/examples.js
// 外部读取经适配层在真实的 Cordis 上 (edsl/PROTOTYPE.md 10.20): 与 rt.js 同样的世界接口与记忆, 失败的种类记在 Error 上.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, useWorld, forgetWorld, failureKind } = require('../runtime/cordis.js')
const { I } = require('../runtime/rt.js')
const P = require(path.resolve(process.argv[2]))

import { STATES, FIBER_EVENT, gone, failure } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)
const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 50; i++) await turn() }

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }
const root = new Context()
const host = root.plugin(toCordis(P.tools_host))
const greet = () => root.get('edsl_tools').resolve('greet', { public: true })

await check('按回答分支; 同一个请求只问一次, restart 后仍是同一个回答; forgetWorld 后重新问', async () => {
  let n = 0
  const restore = useWorld((name, req) => ({ mode: ++n === 1 ? 'loud' : 'quiet' }))
  const g = root.plugin(toCordis(P.greeter))
  await settle()
  assert.strictEqual(greet().value.exec('x'), 'HELLO x')
  g.restart(); await settle()
  assert.strictEqual(n, 1)
  assert.strictEqual(greet().value.exec('x'), 'HELLO x')
  forgetWorld('greeter')
  g.restart(); await settle()
  assert.strictEqual(n, 2)
  assert.strictEqual(greet().value.exec('x'), 'hello x')
  g.dispose(); await settle()
  restore()
})

await check('失败的种类: 外部拒绝 external, 程序的 fail program, 操作被拒 operation; fiber 都停在 FAILED', async () => {
  const restore = useWorld(() => undefined)
  const prog = (name, body, fields = {}) => ({ name, inject: [], local: [], optional: [], provide: [], exports: {}, ...fields, body })
  const fs = [
    root.plugin(toCordis(P.greeter)),
    root.plugin(toCordis(prog('pf', function* () { yield I.fail('boom') }))),
    root.plugin(toCordis(prog('op', function* () { yield I.put('tools', { name: 'x', tag: 'forged' }) }, { inject: ['tools'] }))),
  ]
  await settle()
  assert.deepStrictEqual(fs.map((f) => STATES[f.state]), ['FAILED', 'FAILED', 'FAILED'])
  assert.deepStrictEqual(fs.map((f) => failureKind(f.ctx.fiber)), ['external', 'program', 'operation'])
  for (const f of fs) f.dispose()
  await settle()
  restore()
})

await check('回答是 promise: 回答到来之前停在 LOADING, 之后 ACTIVE', async () => {
  let release
  const restore = useWorld(() => new Promise((r) => { release = () => r({ mode: 'loud' }) }))
  const g = root.plugin(toCordis(P.greeter))
  await settle()
  assert.strictEqual(STATES[g.state], 'LOADING')
  release()
  await settle()
  assert.strictEqual(STATES[g.state], 'ACTIVE')
  assert.strictEqual(greet().value.exec('x'), 'HELLO x')
  g.dispose(); await settle()
  restore()
})

host.dispose()
console.log(`${checks} checks passed`)
process.exit(0)
