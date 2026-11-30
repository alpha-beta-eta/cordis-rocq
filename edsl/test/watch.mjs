// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/watch.mjs edsl/out/racket/examples.js
// 原语 watch 在真实的 Cordis 上 (经 runtime/cordis.js): 与 rt.js 用同一份实现, 用真实的文件系统.

import assert from 'node:assert'
import path from 'node:path'
import fs from 'node:fs'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, resources } = require('../runtime/cordis.js')
const seen = require('../payload/seen.js')
const P = require(path.resolve(process.argv[2]))
const DIR = '/tmp/edsl-watch'

const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const settle = () => sleep(50)
async function waitFor(cond, ms = 3000) {
  for (const end = Date.now() + ms; Date.now() < end; await sleep(10)) if (cond()) return true
  return false
}
const saw = (f) => seen.events.some((e) => e[2] === f)

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

fs.rmSync(DIR, { recursive: true, force: true })
fs.mkdirSync(DIR, { recursive: true })
const root = new Context()
let host = root.plugin(toCordis(P.tools_host))
const w = root.plugin(toCordis(P.watcher))
await settle()

await check('装上: 文件变化交给处理器', async () => {
  fs.writeFileSync(path.join(DIR, 'a.txt'), '1')
  assert.ok(await waitFor(() => saw('a.txt')))
})

await check('依赖 (tools) 离开: 插件撤回, 监视器关闭; 依赖回来, 重新监视', async () => {
  host.dispose()
  await settle()
  fs.writeFileSync(path.join(DIR, 'b.txt'), '2')
  await sleep(200)
  assert.ok(!saw('b.txt'))
  host = root.plugin(toCordis(P.tools_host))
  await settle()
  fs.writeFileSync(path.join(DIR, 'c.txt'), '3')
  assert.ok(await waitFor(() => saw('c.txt')))
})

await check('插件卸载: 监视器关闭, 每个获取都已释放, 没有泄漏', async () => {
  w.dispose()
  await settle()
  fs.writeFileSync(path.join(DIR, 'd.txt'), '4')
  await sleep(200)
  assert.ok(!saw('d.txt'))
  assert.deepStrictEqual([...resources.held], [])
  assert.deepStrictEqual(resources.leaked, [])
})

fs.rmSync(DIR, { recursive: true, force: true })
console.log(`${checks} checks passed`)
process.exit(0)
