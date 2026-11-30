// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/proc.mjs edsl/out/racket/examples.js
// 原语 process 在真实的 Cordis 上 (经 runtime/cordis.js): 与 rt.js 用同一份实现, 起的是真实的进程.

import assert from 'node:assert'
import path from 'node:path'
import fs from 'node:fs'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, resources, contributions } = require('../runtime/cordis.js')
const P = require(path.resolve(process.argv[2]))

const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 50; i++) await turn() }
const alive = (pid) => { try { process.kill(pid, 0); return true } catch (e) { return e.code !== 'ESRCH' } }
async function gone(pid, ms = 3000) {
  for (const end = Date.now() + ms; Date.now() < end;) {
    if (!alive(pid)) return true
    await new Promise((r) => setTimeout(r, 20))
  }
  return false
}
// 调用 daemon 工具: 回显经过当前的子进程
const ask = async () => {
  const t = contributions(root, 'tools').find((c) => c.name === 'daemon')
  assert.ok(t, 'daemon 工具不在')
  return t.exec('x')
}
const pids = () => new Set(Object.keys(owned()))
// 适配层不交出句柄; 用 /proc 找环境里带 EDSL_TAG=daemon: 的进程
function owned() {
  const r = {}
  for (const d of fs.readdirSync('/proc')) {
    if (!/^\d+$/.test(d)) continue
    try {
      if (fs.readFileSync(`/proc/${d}/environ`, 'latin1').split('\0').includes('EDSL_TAG=daemon:')) r[d] = true
    } catch {}
  }
  return r
}

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

const root = new Context()
let host = root.plugin(toCordis(P.tools_host))
const d = root.plugin(toCordis(P.daemon))
await settle()

let first
await check('装上: 一个子进程, 工具经它的管道回显', async () => {
  first = pids()
  assert.strictEqual(first.size, 1)
  assert.strictEqual(await ask(), 'daemon:x')
})

await check('依赖 (tools) 离开: 插件撤回, 子进程随之终止; 依赖回来, 起一个新的', async () => {
  host.dispose()
  await settle()
  for (const p of first) assert.ok(await gone(Number(p)))
  assert.strictEqual(pids().size, 0)
  host = root.plugin(toCordis(P.tools_host))
  await settle()
  const now = pids()
  assert.strictEqual(now.size, 1)
  for (const p of now) assert.ok(!first.has(p))
  assert.strictEqual(await ask(), 'daemon:x')
})

await check('插件卸载: 子进程终止, 每个获取都已释放, 没有泄漏', async () => {
  const now = pids()
  d.dispose()
  await settle()
  for (const p of now) assert.ok(await gone(Number(p)))
  assert.deepStrictEqual([...resources.held], [])
  assert.strictEqual(resources.released.length, 2)
  assert.deepStrictEqual(resources.leaked, [])
})

console.log(`${checks} checks passed`)
process.exit(0)
