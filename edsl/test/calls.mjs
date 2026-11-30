// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/calls.mjs edsl/out/racket/examples.js
// 调用期作用域在真实的 Cordis 上 (经 runtime/cordis.js): 与 rt.js 用同一份实现, 起的是真实的进程.

import assert from 'node:assert'
import path from 'node:path'
import fs from 'node:fs'
import os from 'node:os'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, resources, contributions } = require('../runtime/cordis.js')
const P = require(path.resolve(process.argv[2]))

const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 50; i++) await turn() }
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const alive = (pid) => { try { process.kill(pid, 0); return true } catch (e) { return e.code !== 'ESRCH' } }
async function gone(pid, ms = 3000) {
  for (const end = Date.now() + ms; Date.now() < end;) { if (!alive(pid)) return true; await sleep(20) }
  return false
}
const within = (pr, ms = 3000) =>
  Promise.race([pr, new Promise((_, rej) => setTimeout(() => rej(new Error('调用没有结束')), ms).unref())])
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'edsl-calls-'))
// 起一个孙进程, 把子进程与孙进程的 pid 写进文件 f, 之后一直运行
const forever = (f) =>
  `const c=require("child_process").spawn(process.execPath,["-e","setInterval(()=>{},1e9)"],{stdio:"ignore"});` +
  `require("fs").writeFileSync(${JSON.stringify(f)},process.pid+" "+c.pid);setInterval(()=>{},1e9)`
async function readPids(f, ms = 3000) {
  for (const end = Date.now() + ms; Date.now() < end; await sleep(20))
    if (fs.existsSync(f)) { const s = fs.readFileSync(f, 'utf8'); if (s.includes(' ')) return s.split(' ').map(Number) }
  throw new Error(`no ${f}`)
}

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

const root = new Context()
let host = root.plugin(toCordis(P.tools_host))
const r = root.plugin(toCordis(P.runner))
await settle()
const tool = () => contributions(root, 'tools').find((c) => c.name === 'run')

await check('一次调用: 短命子进程跑完, 交回输出', async () => {
  const out = await tool().exec("process.stdout.write('ok')")
  assert.strictEqual(out.stdout, 'ok')
  assert.strictEqual(out.code, 0)
})

await check('依赖 (tools) 离开时有在途调用: 插件撤回, 在途的子进程与孙进程终止; 依赖回来, 工具重新可用', async () => {
  const f = path.join(tmp, 'a.pids')
  const call = tool().exec(forever(f))
  const [pid, g] = await readPids(f)
  host.dispose()
  await settle()
  const out = await within(call)
  assert.strictEqual(out.signal, 'SIGKILL')
  assert.ok(await gone(pid))
  assert.ok(await gone(g), '孙进程还在')
  host = root.plugin(toCordis(P.tools_host))
  await settle()
  assert.strictEqual((await tool().exec("process.stdout.write('back')")).stdout, 'back')
})

await check('插件卸载时有在途调用: 子进程终止, 每个获取都已释放, 没有泄漏', async () => {
  const f = path.join(tmp, 'b.pids')
  const call = tool().exec(forever(f))
  const [pid, g] = await readPids(f)
  r.dispose()
  await settle()
  assert.strictEqual((await within(call)).signal, 'SIGKILL')
  assert.ok(await gone(pid))
  assert.ok(await gone(g), '孙进程还在')
  assert.deepStrictEqual([...resources.held], [])
  assert.strictEqual(resources.released.length, 2)
  assert.deepStrictEqual(resources.leaked, [])
})

fs.rmSync(tmp, { recursive: true, force: true })
console.log(`${checks} checks passed`)
process.exit(0)
