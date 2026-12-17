// 教程 (../TUTORIAL.md) 第 8 节: 同样的插件经适配层 runtime/cordis.js 放到真实的 Cordis 上.
// 用法 (WSL, 仓库根目录下, 先跑过 checker/setup.sh):
//   node --no-warnings --import ./checker/register.mjs edsl/tutorial/cordis.mjs edsl/out/racket/tutorial.js

import { createRequire } from 'node:module'
import assert from 'node:assert'
import path from 'node:path'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, contributions } = require('../runtime/cordis.js')
const P = require(path.resolve(process.argv[2]))

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const turn = () => new Promise((r) => setImmediate(r))
const root = new Context()
const fibers = new Set()
root.on('internal/plugin', (f) => fibers.add(f))
async function settle() {
  for (let round = 0; round < 500; round++) {
    for (let i = 0; i < 5; i++) await turn()
    if ([...fibers].every((f) => !f.inertia)) return
  }
  throw new Error('Cordis did not settle')
}
const tool = (name) => (contributions(root, 'tools') ?? []).find((c) => c.name === name)
const names = () => (contributions(root, 'tools') ?? []).map((c) => c.name).sort()

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

root.plugin(toCordis(P.tools_host))
const greeter = root.plugin(toCordis(P.greeter))
const journal = root.plugin(toCordis(P.journal))
await settle()
await check('8. 真实的 Cordis 上: greeter 与 journal 的工具都在', () => assert.deepStrictEqual(names(), ['greet', 'list', 'write']))
await check('8. 可选依赖缺席时走缺席的分支', () => assert.strictEqual(tool('greet').exec('Ann'), 'Hello, Ann!'))
const settings = root.plugin(toCordis(P.settings))
await settle()
await check('8. settings 来了, greeter 重新加载', () => assert.strictEqual(tool('greet').exec('Ann'), 'Hi, Ann!'))
const write = tool('write').exec
write('buy milk')
await check('8. 两个工具共用一份资源', () => assert.strictEqual(tool('list').exec(), 'buy milk'))
journal.dispose()
await settle()
await check('8. 卸载 journal: 工具撤掉, 旧闭包作废', () => {
  assert.deepStrictEqual(names(), ['greet'])
  assert.throws(() => write('x'), /revoked/)
})
settings.dispose()
greeter.dispose()
await settle()
await check('8. 全部卸载后什么也不剩', () => assert.deepStrictEqual(names(), []))
out(`# ${checks} checks passed`)
