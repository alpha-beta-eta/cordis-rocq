// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/world.mjs
// dsh 的世界 (runtime/dsh.js 的 dshWorld, edsl/EDSL.md 10.57) 在真实的 Cordis 上: 读设置从提问的 fiber 的 ctx 取 settings 服务
// (桩), 宿主发出 loader/config-update 时对读过设置的组件 reconfigure; 读文件经 world.js. 程序是手写的.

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

const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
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
const reader = (name, req) => toCordis({ name, inject: [], optional: [], provide: [],
  *body() { const v = yield I.ext(req); loads[name] = (loads[name] ?? 0) + 1; seen[name] = v } })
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

await check('宿主发出 loader/config-update: 读过设置、回答变了的组件重载, 没变的不动', async () => {
  loads = {}
  const a = root.plugin(reader('mode', { kind: 'setting', ns: 'greeter', field: 'mode' }))
  const b = root.plugin(reader('token', { kind: 'setting', ns: 'greeter', field: 'token' }))
  await settle()
  assert.deepStrictEqual(loads, { mode: 1, token: 1 })
  rows.greeter = { ...rows.greeter, mode: 'quiet', token: 'changed-but-redacted' }
  root.emit('loader/config-update')
  await settle()
  assert.strictEqual(seen.mode, 'quiet')
  assert.deepStrictEqual(loads, { mode: 2, token: 1 })
  assert.strictEqual(STATES[a.state], 'ACTIVE')
  a.dispose(); b.dispose()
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
