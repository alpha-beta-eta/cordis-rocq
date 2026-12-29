// 真实宿主上插件的间接依赖: 从 pnpm-lock.yaml 收进 plugins.json, 装完以后按它核对.
//   node locks/pins.mjs collect <pnpm-lock.yaml>...   合并成 plugins.json (同一个包在各锁文件里的依赖不一致就失败)
//   node locks/pins.mjs verify <pnpm-lock.yaml>       装出的每个包的版本, 完整性哈希与依赖都要和 plugins.json 相同;
//                                                     有不同退出码为 1. 清单里没有的包 (稿子以外的插件) 只提示, 退出码 0
// 安装时按清单选版本的是 pnpmfile.cjs. 解析 YAML 借用宿主 node_modules 里的 js-yaml / yaml (YAML_FROM 指定目录).
import fs from 'node:fs'
import path from 'node:path'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'

const here = path.dirname(fileURLToPath(import.meta.url))
const FILE = process.env.PINS ?? path.join(here, 'plugins.json')   // 新版本插件的清单是 plugins-latest.json
const from = process.env.YAML_FROM ?? path.join(process.env.HOME, '.cache/cordis-check/dsh-host')
const req = createRequire(path.join(from, 'package.json'))
const parse = (() => {
  try { return req('yaml').parse } catch {}
  return req('js-yaml').load
})()
const bare = s => { const i = s.indexOf('('); return i < 0 ? s : s.slice(0, i) }   // 去掉 peer 后缀
const sorted = o => Object.fromEntries(Object.entries(o).sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0))

// 锁文件 -> { '名字@版本': { integrity, deps: { 依赖名: 版本 | 'npm:别名目标@版本' } } }
function read(file) {
  const lock = parse(fs.readFileSync(file, 'utf8')), out = {}
  for (const [key, snap] of Object.entries(lock.snapshots ?? {})) {
    const id = bare(key), deps = {}
    for (const [n, v] of Object.entries({ ...snap?.dependencies, ...snap?.optionalDependencies })) {
      const b = bare(v)
      deps[n] = b.lastIndexOf('@') > 0 ? `npm:${b}` : b
    }
    out[id] = { integrity: lock.packages[id]?.resolution?.integrity ?? null, deps: { ...out[id]?.deps, ...deps } }
  }
  return out
}
const differ = (a, b) => {
  if (a.integrity !== b.integrity) return `integrity ${a.integrity} / ${b.integrity}`
  // peer 依赖随同装的包出现或缺席, 只比两边都有的
  for (const n of Object.keys(a.deps)) if (n in b.deps && a.deps[n] !== b.deps[n]) return `${n} ${a.deps[n]} / ${b.deps[n]}`
}

const [cmd, ...files] = process.argv.slice(2)
if (cmd === 'collect' && files.length) {
  const all = {}, bad = []
  for (const f of files) for (const [id, p] of Object.entries(read(f))) {
    const d = all[id] && differ(all[id], p)
    if (d) bad.push(`${id}: ${d} (${f})`)
    all[id] = { integrity: p.integrity, deps: sorted({ ...p.deps, ...all[id]?.deps }) }
  }
  if (bad.length) { console.error(bad.join('\n')); process.exitCode = 1 } else {
  fs.writeFileSync(FILE, JSON.stringify({ packages: sorted(all) }, null, 1) + '\n')
  console.log(`${files.length} lockfiles, ${Object.keys(all).length} packages, ${Object.values(all).filter(p => !p.integrity).length} without integrity`) }
} else if (cmd === 'verify' && files.length === 1) {
  const pins = JSON.parse(fs.readFileSync(FILE, 'utf8')).packages
  const got = Object.entries(read(files[0])), bad = [], unknown = []
  for (const [id, p] of got) {
    if (!pins[id]) { unknown.push(id); continue }
    const d = differ(pins[id], p)
    if (d) bad.push(`${id}: ${d}`)
  }
  console.log(`== locked: ${got.length - unknown.length - bad.length}/${got.length} packages match locks/${path.basename(FILE)}`)
  if (unknown.length) console.log(`   not in the manifest: ${unknown.join(', ')}`)
  if (bad.length) { console.log(bad.map(b => `   differs: ${b}`).join('\n')); process.exitCode = 1 }
} else { console.error('usage: pins.mjs collect <pnpm-lock.yaml>... | verify <pnpm-lock.yaml>'); process.exit(2) }
