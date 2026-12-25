// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/contrib.mjs edsl/out/racket/examples.js
// 贡献键经适配层在真实的 Cordis 上 (edsl/PROTOTYPE.md 10.19): Binding 的 resolve、chain 与 rt.js 是同一份实现,
// 标记由适配层按贡献者的作用域填.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { I } = require('../runtime/rt.js')
const P = require(path.resolve(process.argv[2]))

import { STATES, FIBER_EVENT, gone, failure } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)
const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 50; i++) await turn() }
const tags = (xs) => xs.map((x) => x.tag)
const contributor = (name, values) => ({ name, inject: ['tools'], local: [], optional: [], provide: [], exports: {},
  *body() { for (const v of values) yield I.put('tools', v) } })

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }
const root = new Context()
const tools = () => root.get('edsl_tools')

await check('公开名按优先级解析, 链高者在前; 标记是贡献者的作用域 (子 fiber 是 pet/0)', async () => {
  const fs = [P.tools_host, P.shell, P.shell_plus, P.pet].map((p) => root.plugin(toCordis(p)))
  await settle()
  assert.strictEqual(tools().resolve('ls', { public: true }).tag, 'shell-plus')
  assert.deepStrictEqual(tags(tools().chain('ls', { public: true })), ['shell-plus', 'shell'])
  assert.strictEqual(tools().resolve('pet-help', { public: true }).tag, 'pet/0')
  fs[2].dispose()
  await settle()
  assert.strictEqual(tools().resolve('ls', { public: true }).tag, 'shell')
  for (const f of fs) f.dispose()
  await settle()
})

await check('冲突是值; 私有名按标记隔离; 带 tag 的贡献在 Cordis 上同样被拒 (FAILED)', async () => {
  const h = root.plugin(toCordis(P.tools_host))
  const a = root.plugin(toCordis(contributor('a', [{ name: 'dup', public: true }, { name: 'state', v: 'a' }])))
  const b = root.plugin(toCordis(contributor('b', [{ name: 'dup', public: true }, { name: 'state', v: 'b' }])))
  const bad = root.plugin(toCordis(contributor('forger', [{ name: 'dup', public: true, tag: 'a' }])))
  await settle()
  assert.strictEqual(STATES[a.state], 'ACTIVE')
  assert.strictEqual(STATES[b.state], 'ACTIVE')
  assert.strictEqual(STATES[bad.state], 'FAILED')
  const r = tools().resolve('dup', { public: true })
  assert.strictEqual(r.kind, 'conflict')
  assert.deepStrictEqual(tags(r.parties), ['a', 'b'])
  assert.strictEqual(tools().resolve('state', { tag: 'a' }).value.v, 'a')
  assert.strictEqual(tools().resolve('state', { tag: 'b' }).value.v, 'b')
  for (const f of [bad, b, a, h]) f.dispose()
  await settle()
})

console.log(`${checks} checks passed`)
process.exit(0)
