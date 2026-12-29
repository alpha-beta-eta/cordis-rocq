// 用法 (WSL, 仓库根目录下, 先生成 out/racket/testwatch.js): node --no-warnings --import ./edsl/register.mjs edsl/test/testwatch.mjs
// 测试看守 (edsl/dsh/testwatch) 在真实的 Cordis 上: 文件监视与子进程是真的, tools 与 webServer 是桩.
// 宿主是测试工具 (runtime/testkit.js) 的. TESTWATCH_DIST 给了时测 pack.mjs 打好的那份, 不经这个仓库的运行时.
import { createRequire } from 'node:module'
import assert from 'node:assert'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { pathToFileURL } from 'node:url'

const require = createRequire(import.meta.url)
const DIST = process.env.TESTWATCH_DIST && path.resolve(process.env.TESTWATCH_DIST)
const { createHost, lifecycle } = require(DIST ? path.join(DIST, 'edsl/runtime/testkit.js') : '../runtime/testkit.js')
const plugin = await import(DIST ? pathToFileURL(path.join(DIST, 'index.mjs')) : '../dsh/testwatch/index.mjs')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const osWatchers = () => process.getActiveResourcesInfo().filter((x) => x === 'FSEventWrap').length
const alive = (pid) => { try { process.kill(pid, 0); return !/^State:\s+Z/m.test(fs.readFileSync(`/proc/${pid}/status`, 'utf8')) } catch { return false } }

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'testwatch-'))
process.on('exit', () => fs.rmSync(tmp, { recursive: true, force: true }))
let n = 0
// 一个项目目录与一个宿主. script 是测试命令 (node -e), 每次运行先往 dir 之外的 log 追加一行自己的 pid
async function host(script, config = {}) {
  const dir = path.join(tmp, `p${++n}`), log = path.join(tmp, `log${n}`)
  fs.mkdirSync(path.join(dir, 'src'), { recursive: true })
  const command = [process.execPath, '-e', `require("fs").appendFileSync(${JSON.stringify(log)}, process.pid + "\\n");${script}`]
  const h = createHost({ services: ['tools'] })
  const entry = await h.install(plugin, { dir, command, ...config })
  const pids = () => (fs.existsSync(log) ? fs.readFileSync(log, 'utf8').trim().split('\n').map(Number) : [])
  return Object.assign(h, { dir, entry, pids, runs: () => pids().length })
}
const TOOLS = ['testwatch_pause', 'testwatch_run', 'testwatch_status']
let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

await check('装上: 三个工具都在, 没有 webServer 也照常; 不会一装上就跑', async () => {
  const h = await host('console.log("fine")')
  assert.deepStrictEqual(h.registered(), { tools: TOOLS })
  assert.match(await h.call('testwatch_status'), /watching: yes[^]*no result yet/)
  assert.strictEqual(h.runs(), 0)
  await h.close()
})

await check('改文件: 一批改动只跑一次, 结果带文件名; 忽略 node_modules; 状态页来去不丢结果; 卸载不留监视器', async () => {
  const h = await host('console.log("fine")')
  for (const f of ['a.js', 'b.js', 'src/c.js']) fs.writeFileSync(path.join(h.dir, f), '1')
  await h.until(async () => /last result: passed/.test(await h.call('testwatch_status')), 'the first run')
  await sleep(500)
  assert.strictEqual(h.runs(), 1)
  const s = await h.call('testwatch_status')
  assert.match(s, /passed \(exit code 0\)[^]*a\.js, b\.js, src\/c\.js[^]*fine/)
  fs.mkdirSync(path.join(h.dir, 'node_modules')); fs.writeFileSync(path.join(h.dir, 'node_modules', 'x.js'), '1')
  await sleep(700)
  assert.strictEqual(h.runs(), 1)
  await h.start('webServer')
  assert.strictEqual((await h.request('/testwatch')).body, `${s}\n`)
  await h.stop('webServer')
  assert.deepStrictEqual(h.registered(), { tools: TOOLS })
  assert.strictEqual(await h.call('testwatch_status'), s)
  await h.close()
})

await check('失败的测试: 报退出码与输出; 同时要求两次只跑一次', async () => {
  const h = await host('console.error("boom"); setTimeout(() => process.exit(3), 200)')
  const [a, b] = await Promise.all([h.call('testwatch_run'), h.call('testwatch_run')])
  assert.match(a, /failed \(exit code 3\)[^]*boom/)
  assert.strictEqual(a, b)
  assert.strictEqual(h.runs(), 1)
  await h.close()
})

await check('命令启动不了: 结果是 error, 插件不倒', async () => {
  const h = await host('', { command: ['/no/such/command'] })
  assert.match(await h.call('testwatch_run'), /last result: error[^]*cannot start/)
  assert.strictEqual(h.entry.state, 'ACTIVE')
  await h.close()
})

await check('运行中卸载: 子进程终止, 在途的调用被拒, 旧工具作废', async () => {
  const h = await host('setInterval(() => {}, 1000)')
  const old = h.tool('testwatch_run')
  const pending = h.call('testwatch_run').then(() => 'done', (e) => e.message)
  await h.until(() => h.runs() === 1, 'the child to start')
  const [pid] = h.pids()
  assert.ok(alive(pid))
  await h.close()
  await h.until(() => !alive(pid), 'the child to die')
  assert.match(await pending, /stopped/)
  await assert.rejects(async () => old.execute({}, {}), /revoked/)
  assert.strictEqual(osWatchers(), 0)
})

await check('暂停: 不再自动跑, 仍能手动跑; 恢复后又自动跑', async () => {
  const h = await host('')
  await h.call('testwatch_pause', { paused: true }); await h.settle()
  assert.match(await h.call('testwatch_status'), /watching: paused/)
  assert.strictEqual(osWatchers(), 0)
  fs.writeFileSync(path.join(h.dir, 'a.js'), '1')
  await sleep(700)
  assert.strictEqual(h.runs(), 0)
  assert.match(await h.call('testwatch_run'), /passed/)
  await h.call('testwatch_pause', { paused: false }); await h.settle()
  fs.writeFileSync(path.join(h.dir, 'a.js'), '2')
  await h.until(() => h.runs() === 2, 'the run after resuming')
  await h.close()
})

await check('测试自己往监视的目录写文件: 跑两次就停, 并说明', async () => {
  const h = await host('require("fs").writeFileSync("report.txt", String(Date.now()))')
  fs.writeFileSync(path.join(h.dir, 'a.js'), '1')
  await sleep(3500)
  assert.ok(h.runs() <= 3, `${h.runs()} runs`)
  assert.match(await h.call('testwatch_status'), /seem to write into the watched directory/)
  await h.close()
})

await check('缺配置: 加载失败, 说明缺什么, 什么也不登记', async () => {
  const h = await host('', { command: undefined })
  assert.strictEqual(h.entry.state, 'FAILED')
  assert.match(String(h.entry.failure?.message ?? h.entry.failure), /config: command is missing \(list string\)/)
  assert.deepStrictEqual(h.registered(), {})
  await h.close()
})

await check('配置类型不对: 一次列出全部问题; ignore 换掉默认的忽略目录', async () => {
  const h = await host('', { dir: 7, command: 'npm test' })
  assert.match(String(h.entry.failure?.message ?? h.entry.failure), /dir must be string, got number; command must be list string, got string/)
  await h.entry.update({ dir: h.dir, command: ['true'], ignore: ['skip'] })
  await h.settle()
  fs.mkdirSync(path.join(h.dir, 'skip')); await sleep(100)
  fs.writeFileSync(path.join(h.dir, 'skip', 'a.js'), '1')
  await sleep(600)
  assert.match(await h.call('testwatch_status'), /no result yet/)
  fs.mkdirSync(path.join(h.dir, 'out'))
  await h.until(async () => /last result: passed/.test(await h.call('testwatch_status')), 'a run for out/')
  await h.close()
})

await check('缺配置失败以后补上配置: 就地恢复', async () => {
  const h = await host('', { command: undefined })
  assert.strictEqual(h.entry.state, 'FAILED')
  await h.entry.update({ dir: h.dir, command: ['true'] })
  await h.settle()
  assert.strictEqual(h.entry.state, 'ACTIVE')
  assert.match(await h.call('testwatch_run'), /passed/)
  await h.close()
})

await check('通用的生命周期检查: 重装, 服务重启, 服务晚到', async () => {
  const dir = path.join(tmp, 'life'); fs.mkdirSync(dir)
  const { registered } = await lifecycle(plugin, { services: ['tools', 'webServer'], config: { dir, command: ['true'] } })
  assert.deepStrictEqual(registered, { tools: TOOLS, routes: ['exact /testwatch'] })
})

out(`${checks} checks passed`)
process.exit(0)
