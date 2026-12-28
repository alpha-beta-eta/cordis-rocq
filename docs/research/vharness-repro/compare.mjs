// 比较两个宿主上同一批场景的驱动记录 (host.sh 的输出目录), 逐步比, 自动判定.
// 用法: node compare.mjs <对照目录> <被比目录>
// 比之前去掉每次都会变的东西 (端口, 令牌, 进程号, /tmp 路径, 错误的栈), 名字列表按集合比;
// process 场景只看相对同一宿主空载 (defect-base) 时的增量, 不比句柄数 (随时刻变).
// 退出码: 全部一致为 0.
import fs from 'node:fs'
import path from 'node:path'
const [A, B] = process.argv.slice(2)
const read = (dir, n) => { try { return JSON.parse(fs.readFileSync(path.join(dir, 'runs', n, 'out.json'), 'utf8')) } catch { return null } }
const text = s => s.replace(/127\.0\.0\.1:\d+/g, '127.0.0.1:PORT').replace(/\/tmp\/cordis-real-[\w-]+/g, 'ROOT')
  .replace(/[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f-]{22}/g, 'UUID').replace(/[A-Za-z0-9_-]{32,}/g, 'TOKEN').replace(/\bpid \d+/g, 'PID').replace(/\d{4}-\d\d-\d\dT[\d:.]+Z/g, 'TIME')
const norm = (v, key) => {
  if (typeof v === 'string') return key === 'error' ? text(v).split('\n')[0] : text(v)
  if (Array.isArray(v)) { const xs = v.map(x => norm(x)); return ['names', 'missing', 'owners'].includes(key) ? xs.sort() : xs }
  if (v && typeof v === 'object') return Object.fromEntries(Object.keys(v).sort().filter(k => !['handles', 'host', 'pid', 'ppid', 'ts', 'time', 'at', 't'].includes(k)).map(k => [k, norm(v[k], k)]))
  return v
}
const ANALYTICS = ['desktop-product-telemetry', 'product-analytics'] // veriDSH 在 web 上也开, dsh 不开
const num = x => typeof x === 'number' ? x : x?.length ?? 0
const delta = (e, base, other) => {
  // 宿主自带哪些条目是产品配置 (veriDSH 换了品牌条目等), 只比两边都有的
  if (e.op === 'entries') { const ids = new Set(other.filter(x => x.op === 'entries').flatMap(x => x.entries.map(i => i.id)))
    return { ...e, entries: e.entries.filter(i => ids.has(i.id)).map(({ id, name, state }) => ({ id, name, ...(ANALYTICS.includes(id) ? {} : { state }) })).sort((x, y) => x.id < y.id ? -1 : 1) } }
  if (e.op !== 'proc' || !base) return e
  const b = base.find(x => x.op === 'proc')
  return { ...e, globals: e.globals.filter(g => !b.globals.includes(g)).sort(), dns: `${b.dns}>${e.dns}`,
    listeners: Object.fromEntries(Object.entries(e.listeners).map(([k, n]) => [k, num(n) - num(b.listeners[k])]).filter(([, n]) => n)) }
}
const names = [...new Set([A, B].flatMap(d => fs.readdirSync(path.join(d, 'runs'))))].sort()
const [ba, bb] = [A, B].map(d => read(d, 'defect-base'))
let same = 0, bad = 0
for (const n of names) {
  const a = read(A, n), b = read(B, n)
  const done = x => x?.at(-1)?.op === 'done'
  if (!done(a) || !done(b)) { console.log(`INCOMPLETE ${n}: ${done(a) ? 'ok' : 'no result'} / ${done(b) ? 'ok' : 'no result'}`); bad++; continue }
  const strip = (x, base, other) => x.map(e => JSON.stringify(norm(n === 'defect-base' && e.op === 'proc' ? { op: 'proc' } : delta(e, base, other))))
  const xs = strip(a, ba, b), ys = strip(b, bb, a)
  const diffs = []
  for (let i = 0; i < Math.max(xs.length, ys.length); i++) if (xs[i] !== ys[i]) diffs.push([i, xs[i], ys[i]])
  if (!diffs.length) { same++; console.log(`same       ${n} (${xs.length} steps)`); continue }
  bad++
  console.log(`DIFFERENT  ${n}: ${diffs.length} of ${xs.length} steps`)
  for (const [i, x, y] of diffs.slice(0, Number(process.env.SHOW ?? 4))) console.log(`  step ${i}\n    - ${x?.slice(0, 700)}\n    + ${y?.slice(0, 700)}`)
}
console.log(`${same}/${names.length} scenarios step-for-step the same`)
process.exitCode = bad ? 1 : 0
