// 用法 (WSL, 仓库根目录下, 先生成 out/racket/testwatch.js): node --no-warnings --import ./edsl/register.mjs edsl/test/testwatch.mjs
// 测试看守 (edsl/dsh/testwatch) 在真实的 Cordis 上: 文件监视与子进程是真的, tools 与 webServer 是桩.
import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面
import { createRequire } from 'node:module'
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { FIBER_EVENT, STATES, dshRoot, failure } from './gen.mjs'

const require = createRequire(import.meta.url)
const { toCordis, resources } = require('../runtime/cordis.js')
require('../runtime/dsh.js')
const { testwatch } = require('../out/racket/testwatch.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const turn = () => new Promise((r) => setImmediate(r))
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
async function until(cond, what, ms = 8000) {
  for (const end = Date.now() + ms; Date.now() < end; await sleep(20)) if (await cond()) return
  throw new Error(`timed out: ${what}`)
}
const osWatchers = () => process.getActiveResourcesInfo().filter((x) => x === 'FSEventWrap').length
const alive = (pid) => { try { process.kill(pid, 0); return !/^State:\s+Z/m.test(fs.readFileSync(`/proc/${pid}/status`, 'utf8')) } catch { return false } }

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'testwatch-'))
process.on('exit', () => fs.rmSync(tmp, { recursive: true, force: true }))
let n = 0
// 一个项目目录与一个宿主. script 是测试命令 (node -e), 每次运行先往 dir 之外的 log 追加一行自己的 pid
function host(script, config = {}) {
  const dir = path.join(tmp, `p${++n}`), log = path.join(tmp, `log${n}`)
  fs.mkdirSync(path.join(dir, 'src'), { recursive: true })
  const command = [process.execPath, '-e', `require("fs").appendFileSync(${JSON.stringify(log)}, process.pid + "\\n");${script}`]
  const root = dshRoot()
  const fibers = new Set()
  root.on(FIBER_EVENT, (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 500; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia)) return
    }
    throw new Error('Cordis did not settle')
  }
  const table = (key) => {
    const m = new Map()
    return [m, (d) => { if (m.has(d[key])) throw new Error(`${d[key]} is taken`); m.set(d[key], d); return () => { if (m.get(d[key]) === d) m.delete(d[key]) } }]
  }
  const [tools, register] = table('name')
  const [routes, route] = table('path')
  const svc = (name, value) => root.plugin({ name, apply: (ctx) => { ctx.provide(name, value) } })
  svc('tools', { register })
  const web = () => svc('webServer', { register: route })
  const entry = root.plugin(toCordis(testwatch), { dir, command, ...config })
  const pids = () => (fs.existsSync(log) ? fs.readFileSync(log, 'utf8').trim().split('\n').map(Number) : [])
  const call = (name, args = {}) => tools.get(name).execute(args, {})
  const page = async () => {
    let body = ''
    await routes.get('/testwatch').handler({}, { setHeader() {}, end(s) { body = s } })
    return body
  }
  return { root, dir, settle, tools, routes, web, entry, pids, call, page, runs: () => pids().length }
}
const TOOLS = ['testwatch_pause', 'testwatch_run', 'testwatch_status']
let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

await check('装上: 三个工具都在, 没有 webServer 也照常; 不会一装上就跑', async () => {
  const h = host('console.log("fine")')
  await h.settle()
  assert.deepStrictEqual([...h.tools.keys()].sort(), TOOLS)
  assert.match(await h.call('testwatch_status'), /watching: yes[^]*no result yet/)
  assert.strictEqual(h.runs(), 0)
  h.entry.dispose(); await h.settle()
})

await check('改文件: 一批改动只跑一次, 结果带文件名; 忽略 node_modules; 状态页来去不丢结果; 卸载不留监视器', async () => {
  const h = host('console.log("fine")')
  await h.settle()
  for (const f of ['a.js', 'b.js', 'src/c.js']) fs.writeFileSync(path.join(h.dir, f), '1')
  await until(async () => /last result: passed/.test(await h.call('testwatch_status')), 'the first run')
  await sleep(500)
  assert.strictEqual(h.runs(), 1)
  const s = await h.call('testwatch_status')
  assert.match(s, /passed \(exit code 0\)[^]*a\.js, b\.js, src\/c\.js[^]*fine/)
  fs.mkdirSync(path.join(h.dir, 'node_modules')); fs.writeFileSync(path.join(h.dir, 'node_modules', 'x.js'), '1')
  await sleep(700)
  assert.strictEqual(h.runs(), 1)
  const w = h.web(); await h.settle()
  assert.strictEqual(await h.page(), `${s}\n`)
  w.dispose(); await h.settle()
  assert.strictEqual(h.routes.size, 0)
  assert.strictEqual(await h.call('testwatch_status'), s)
  h.entry.dispose(); await h.settle()
  assert.strictEqual(h.tools.size, 0)
  assert.strictEqual(osWatchers(), 0)
})

await check('失败的测试: 报退出码与输出; 同时要求两次只跑一次', async () => {
  const h = host('console.error("boom"); setTimeout(() => process.exit(3), 200)')
  await h.settle()
  const [a, b] = await Promise.all([h.call('testwatch_run'), h.call('testwatch_run')])
  assert.match(a, /failed \(exit code 3\)[^]*boom/)
  assert.strictEqual(a, b)
  assert.strictEqual(h.runs(), 1)
  h.entry.dispose(); await h.settle()
})

await check('命令启动不了: 结果是 error, 插件不倒', async () => {
  const h = host('', { command: ['/no/such/command'] })
  await h.settle()
  assert.match(await h.call('testwatch_run'), /last result: error[^]*cannot start/)
  assert.strictEqual(STATES[h.entry.state], 'ACTIVE')
  h.entry.dispose(); await h.settle()
})

await check('运行中卸载: 子进程终止, 在途的调用被拒, 旧工具作废', async () => {
  const h = host('setInterval(() => {}, 1000)')
  await h.settle()
  const old = h.tools.get('testwatch_run')
  const pending = h.call('testwatch_run').then(() => 'done', (e) => e.message)
  await until(() => h.runs() === 1, 'the child to start')
  const [pid] = h.pids()
  assert.ok(alive(pid))
  h.entry.dispose(); await h.settle()
  await until(() => !alive(pid), 'the child to die')
  assert.match(await pending, /stopped/)
  await assert.rejects(async () => old.execute({}, {}), /revoked/)
  assert.strictEqual(osWatchers(), 0)
})

await check('暂停: 不再自动跑, 仍能手动跑; 恢复后又自动跑', async () => {
  const h = host('')
  await h.settle()
  await h.call('testwatch_pause', { paused: true }); await h.settle()
  assert.match(await h.call('testwatch_status'), /watching: paused/)
  assert.strictEqual(osWatchers(), 0)
  fs.writeFileSync(path.join(h.dir, 'a.js'), '1')
  await sleep(700)
  assert.strictEqual(h.runs(), 0)
  assert.match(await h.call('testwatch_run'), /passed/)
  await h.call('testwatch_pause', { paused: false }); await h.settle()
  fs.writeFileSync(path.join(h.dir, 'a.js'), '2')
  await until(() => h.runs() === 2, 'the run after resuming')
  h.entry.dispose(); await h.settle()
})

await check('测试自己往监视的目录写文件: 跑两次就停, 并说明', async () => {
  const h = host('require("fs").writeFileSync("report.txt", String(Date.now()))')
  await h.settle()
  fs.writeFileSync(path.join(h.dir, 'a.js'), '1')
  await sleep(3500)
  assert.ok(h.runs() <= 3, `${h.runs()} runs`)
  assert.match(await h.call('testwatch_status'), /seem to write into the watched directory/)
  h.entry.dispose(); await h.settle()
})

await check('缺配置: 加载失败, 说明缺什么, 什么也不登记', async () => {
  const h = host('', { command: undefined })
  await h.settle()
  assert.strictEqual(STATES[h.entry.state], 'FAILED')
  assert.match(String(failure(h.entry)?.message ?? failure(h.entry)), /config: command is missing \(list string\)/)
  assert.strictEqual(h.tools.size, 0)
  h.entry.dispose(); await h.settle()
})

await check('配置类型不对: 一次列出全部问题; ignore 换掉默认的忽略目录', async () => {
  const h = host('', { dir: 7, command: 'npm test' })
  await h.settle()
  assert.match(String(failure(h.entry)?.message ?? failure(h.entry)), /dir must be string, got number; command must be list string, got string/)
  await h.entry.update({ dir: h.dir, command: ['true'], ignore: ['skip'] })
  await h.settle()
  fs.mkdirSync(path.join(h.dir, 'skip')); await sleep(100)
  fs.writeFileSync(path.join(h.dir, 'skip', 'a.js'), '1')
  await sleep(600)
  assert.match(await h.call('testwatch_status'), /no result yet/)
  fs.mkdirSync(path.join(h.dir, 'out'))
  await until(async () => /last result: passed/.test(await h.call('testwatch_status')), 'a run for out/')
  h.entry.dispose(); await h.settle()
})

await check('缺配置失败以后补上配置: 就地恢复', async () => {
  const h = host('', { command: undefined })
  await h.settle()
  assert.strictEqual(STATES[h.entry.state], 'FAILED')
  await h.entry.update({ dir: h.dir, command: ['true'] })
  await h.settle()
  assert.strictEqual(STATES[h.entry.state], 'ACTIVE')
  assert.match(await h.call('testwatch_run'), /passed/)
  h.entry.dispose(); await h.settle()
})

assert.deepStrictEqual([resources.held.size, resources.leaked.length], [0, 0])
out(`${checks} checks passed`)
process.exit(0)
