// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/world.mjs edsl/out/racket/examples.js
// dsh 的世界 (runtime/dsh.js 的 dshWorld, edsl/PROTOTYPE.md 10.57、10.58) 在真实的 Cordis 上: 读设置从提问的 fiber 的 ctx 取 settings
// 服务 (桩); observe 的读设置在 loader/config-update 时重新问, observe 的工具表 (生成的 lister) 在 tools/change 时重新问;
// ext 不随之重载; 读文件经 world.js.

import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
require('../runtime/dsh.js') // 装上 dsh 的世界
const { toCordis, failureKind } = require('../runtime/cordis.js')
const { I } = require('../runtime/rt.js')

import { STATES, FIBER_EVENT, gone, failure } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const settle = async (ms = 50) => { await sleep(ms) }

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

const rows = { greeter: { mode: 'loud', token: 's3cret' } }
const settings = {
  describe({ redactSecrets } = {}) {
    return Object.entries(rows).map(([ns, value]) => ({ ns, value: redactSecrets ? { ...value, token: '<redacted>' } : value }))
  },
}
const root = new Context()
root.plugin({ name: 'settings', apply: (ctx) => { ctx.provide('settings', settings) } })
const seen = {}
let loads = {}
// 读一次, 交给载荷外的观察点 (这里直接记下回答)
const reader = (name, req, op = 'ext') => toCordis({ name, inject: [], optional: [], provide: [],
  *body() { const v = yield I[op](req); loads[name] = (loads[name] ?? 0) + 1; seen[name] = v } })
await settle()

await check('setting: 回答是脱敏后的值; field 取一项', async () => {
  const a = root.plugin(reader('whole', { kind: 'setting', ns: 'greeter' }))
  const b = root.plugin(reader('mode', { kind: 'setting', ns: 'greeter', field: 'mode' }))
  await settle()
  assert.deepStrictEqual(seen.whole, { mode: 'loud', token: '<redacted>' })
  assert.strictEqual(seen.mode, 'loud')
  a.dispose(); b.dispose()
  await settle()
})

await check('observe 读设置, 宿主发出 loader/config-update: 回答变了的重载, 只改了密钥的不动; ext 读的不随之重载', async () => {
  loads = {}
  const a = root.plugin(reader('mode', { kind: 'setting', ns: 'greeter', field: 'mode' }, 'observe'))
  const b = root.plugin(reader('token', { kind: 'setting', ns: 'greeter', field: 'token' }, 'observe'))
  const c = root.plugin(reader('once', { kind: 'setting', ns: 'greeter', field: 'mode' }))
  await settle()
  assert.deepStrictEqual(loads, { mode: 1, token: 1, once: 1 })
  rows.greeter = { ...rows.greeter, mode: 'quiet', token: 'changed-but-redacted' }
  root.emit('loader/config-update')
  await settle()
  assert.strictEqual(seen.mode, 'quiet')
  assert.strictEqual(seen.once, 'loud')
  assert.deepStrictEqual(loads, { mode: 2, token: 1, once: 1 })
  assert.strictEqual(STATES[a.state], 'ACTIVE')
  a.dispose(); b.dispose(); c.dispose()
  rows.greeter = { mode: 'loud', token: 's3cret' }
  await settle()
})

await check('observe 读工具表 (生成的 lister): tools/change 之后回答变了即重载, 工具交出新的列表; 前缀之外的变化不重载', async () => {
  const P = require(path.resolve(process.argv[2]))
  const names = ['mcp__a', 'zeta']
  const tools = {
    defs: [],
    getAll() { return [...names.map((name) => ({ name })), ...this.defs] },
  }
  const svc = root.plugin({ name: 'tools-svc', apply: (ctx) => {
    ctx.provide('tools', tools)
  } })
  // lister 往 tools 端口 put: 这里不是 dsh 宿主, tools 是普通的 EDSL 键, 由 tools_host 提供
  const th = root.plugin(toCordis(P.tools_host))
  await settle()
  const l = root.plugin(toCordis(P.lister))
  await settle()
  assert.strictEqual(STATES[l.state], 'ACTIVE')
  const lister = () => root.get('edsl_tools').resolve('lister', { public: true }).value.exec('x')
  assert.strictEqual(lister(), 'mcp__a x')
  names.push('mcp__b')
  root.emit('tools/change')
  await settle()
  assert.strictEqual(lister(), 'mcp__a,mcp__b x')
  names.push('other')
  root.emit('tools/change')
  await settle()
  assert.strictEqual(lister(), 'mcp__a,mcp__b x')
  l.dispose(); th.dispose(); svc.dispose()
  await settle()
})

await check('file: 不存在答 null; 相对路径拒绝, fiber FAILED (种类 external)', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-world-'))
  const p = path.join(dir, 'motd.txt')
  fs.writeFileSync(p, 'hi')
  const a = root.plugin(reader('motd', { kind: 'file', path: p }))
  const b = root.plugin(reader('gone', { kind: 'file', path: path.join(dir, 'nope') }))
  const c = root.plugin(reader('rel', { kind: 'file', path: 'motd.txt' }))
  await settle()
  assert.strictEqual(seen.motd, 'hi')
  assert.strictEqual(seen.gone, null)
  assert.strictEqual(STATES[c.state], 'FAILED')
  assert.strictEqual(failureKind(c), 'external')
  a.dispose(); b.dispose(); c.dispose()
  fs.rmSync(dir, { recursive: true })
})

console.log(`${checks} checks passed`)
process.exit(0)
