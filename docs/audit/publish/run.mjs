// 用法: node run.mjs <cordis-check 的检出> <插件目录> <输出 json> [并行数]
// 每个插件在 cordis-check 的桩宿主上装一遍、卸一遍 (各一个进程), 由 probe.mjs 记下登记发生时 fiber 的状态。
import { spawn } from 'node:child_process'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { pathToFileURL } from 'node:url'

const [check, dir, out, jobs = 12] = process.argv.slice(2)
const u = f => pathToFileURL(path.resolve(check, f)).href
const { resolvePlugin } = await import(u('src/plugins.mjs'))
const { DEFAULT_HOST } = await import(u('src/scenarios.mjs'))
const { runEnv } = await import(u('src/env.mjs'))
const work = fs.mkdtempSync(path.join(os.tmpdir(), 'publish-'))
// exec.mjs 的副本: 相对的 import 改成绝对的, root 与 host 建好之后插一行
{
  const s = fs.readFileSync(path.resolve(check, 'src/exec.mjs'), 'utf8').replace(/from '\.\/([\w.-]+)'/g, (_, f) => `from '${u(`src/${f}`)}'`)
  const at = 'const host = makeHost(world)\n'
  if (s.split(at).length !== 2) throw new Error('exec.mjs 变了, 找不到插入点')
  fs.writeFileSync(path.join(work, 'exec.mjs'), s.replace(at, `${at}globalThis[Symbol.for('publish.probe')](root, world, host)\n`))
}
const names = fs.readdirSync(dir, { withFileTypes: true }).filter(e => e.isDirectory()).map(e => e.name).sort()

async function one(name) {
  let main
  try { main = resolvePlugin(path.join(dir, name)) } catch (e) { return { name, error: `没有宿主入口: ${e.message}` } }
  const f = k => path.join(work, `${name}.${k}`)
  fs.writeFileSync(f('in'), JSON.stringify({ platform: 'linux', host: DEFAULT_HOST, actions: [
    { op: 'snap', label: 'before' }, { op: 'install', plugin: path.join(dir, name), id: 'p' }, { op: 'snap', label: 'loaded' },
    { op: 'dispose', id: 'p' }, { op: 'snap', label: 'after' }] }))
  const err = await new Promise((done) => {
    const c = spawn(process.execPath, ['--no-warnings', '--import', u('src/register.mjs'), '--import', new URL('./probe.mjs', import.meta.url).href,
      path.join(work, 'exec.mjs'), f('in'), f('out'), f('home')], { stdio: ['ignore', 'ignore', 'pipe'], env: { ...runEnv({}), CORDIS_CHECK_PUBLISH_OUT: f('probe') } })
    let s = ''
    c.stderr.on('data', d => { s += d })
    const t = setTimeout(() => c.kill('SIGKILL'), 50000)
    c.on('exit', (code, sig) => { clearTimeout(t); done(code === 0 ? '' : `${code ?? sig}: ${s.slice(-600)}`) })
  })
  const read = k => { try { return JSON.parse(fs.readFileSync(f(k), 'utf8')) } catch { return null } }
  const o = read('out'), p = read('probe')
  let version
  for (let d = path.dirname(main.main); d !== path.dirname(d); d = path.dirname(d)) { try { version = JSON.parse(fs.readFileSync(path.join(d, 'package.json'), 'utf8')).version; if (version) break } catch {} }
  return { name, version, main: path.relative(dir, main.main), error: err || undefined, steps: o?.steps, errors: o?.errors, fibers: o?.snaps?.loaded?.world?.['cordis.fibers'],
    net: o?.trace?.filter(t => /connect|fetch|listen|spawn|exec|http/i.test(t.site ?? '')).slice(0, 40), probe: p }
}
const results = [], todo = [...names]
await Promise.all(Array.from({ length: Number(jobs) }, async () => { while (todo.length) results.push(await one(todo.shift())) }))
results.sort((a, b) => (a.name < b.name ? -1 : 1))
fs.writeFileSync(out, JSON.stringify(results))
fs.rmSync(work, { recursive: true, force: true })
console.log(`${results.length} 个目录, ${results.filter(r => r.probe).length} 个有记录; 出错: ${results.filter(r => r.error).map(r => `${r.name} (${r.error.replace(/\s+/g, ' ').slice(0, 90)})`).join('; ')}`)
