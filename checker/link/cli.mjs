// 链接期检查的命令行. 用法 (node 22):
//   node cli.mjs check 清单...                 整张表做一次检查 (CheckedIn), 打印秩与问题
//   node cli.mjs link 状态.json 清单... [--out 新状态.json]
//                                              在已检查的表上加新组件 (link_checked), 过了才写出新状态
//   node cli.mjs dsh [插件名...]               以 dsh 宿主自带的插件为 S, 把 scan.mjs 扫到的真实插件逐个装上
// 清单可以是 JSON (清单数组, 或 { members } 状态), EDSL 的 .ast (旁边的 .analysis 给出逐组件检查; 只有 .analysis 时
// 私有名也当成提供), 或 scan.mjs 的 reports/scan.json.
// 选项: --conflicts warn   提供集合相交只作诊断 (键卫生之下的导出名); 缺省是错误 (差异 c)
//       --spec 规格.json   服务的 G: { covers: { 键: 'all' | [[a, b], ...] } }
import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { checkIn, link, emptyState, fromAnalysis, fromEdsl, fromHostGraph, fromScan } from './link.mjs'

const here = path.dirname(fileURLToPath(import.meta.url))
const args = process.argv.slice(2)
const opt = (name) => { const i = args.indexOf(name); if (i < 0) return null; const v = args[i + 1]; args.splice(i, 2); return v }
const sev = opt('--conflicts') ?? 'error'
const specFile = opt('--spec')
const out = opt('--out')
const spec = specFile ? JSON.parse(fs.readFileSync(specFile, 'utf8')) : undefined
const [cmd, ...rest] = args

function load(file) {
  const text = fs.readFileSync(file, 'utf8')
  if (file.endsWith('.ast')) { const a = file.replace(/\.ast$/, '.analysis'); return fromEdsl(text, fs.existsSync(a) ? fs.readFileSync(a, 'utf8') : '') }
  if (file.endsWith('.analysis')) return fromAnalysis(text)
  const j = JSON.parse(text)
  if (Array.isArray(j)) return j
  if (j.rows) return fromScan(j)
  if (j.members) return j.members
  throw new Error(`${file}: not a manifest list, a state, or a scan report`)
}

function show(r) {
  for (const e of r.errors) console.log(`  error   ${e.kind}: ${e.msg}`)
  for (const w of r.warnings) if (w.kind !== 'local') console.log(`  warning ${w.kind}: ${w.msg}`)
  const unattested = r.warnings.filter((w) => w.kind === 'local').length
  if (unattested) console.log(`  note    ${unattested} component(s) without a per-component check (ProvOK, Bounded)`)
}

if (cmd === 'check') {
  const r = checkIn(rest.flatMap(load), { spec, conflicts: sev })
  console.log(r.ok ? 'OK' : 'FAIL')
  show(r)
  if (r.rank) for (const [n, k] of Object.entries(r.rank).sort((a, b) => a[1] - b[1] || a[0].localeCompare(b[0]))) console.log(`  rank ${n} = ${k}`)
  process.exit(r.ok ? 0 : 1)
} else if (cmd === 'link') {
  const [stateFile, ...files] = rest
  const state = fs.existsSync(stateFile) ? JSON.parse(fs.readFileSync(stateFile, 'utf8')) : emptyState()
  const r = link(state, files.flatMap(load), { spec, conflicts: sev })
  console.log(`${r.ok ? 'OK' : 'FAIL'} (${r.mode})`)
  show(r)
  for (const b of r.below ?? []) console.log(`  below   ${b.msg}`)
  if (r.ok && out) fs.writeFileSync(out, JSON.stringify(r.state, null, 2) + '\n')
  process.exit(r.ok ? 0 : 1)
} else if (cmd === 'dsh') {
  const graph = JSON.parse(fs.readFileSync(path.join(here, '../lib/host-graph.json'), 'utf8'))
  const scan = JSON.parse(fs.readFileSync(path.join(here, '../reports/scan.json'), 'utf8'))
  const host = fromHostGraph(graph)
  const base = checkIn(host, { spec, conflicts: sev })
  console.log(`host: ${host.length} plugins, ${base.ok ? 'OK' : 'FAIL'}, rank bound ${base.Rb}`)
  show(base)
  let state = { members: host, rank: base.rank ?? {}, Rb: base.Rb ?? 0 }
  // scan.mjs 是 lint, 有误报; 核实过的更正放在 dsh-overrides.json, 每条写明理由
  const overrides = JSON.parse(fs.readFileSync(path.join(here, 'dsh-overrides.json'), 'utf8'))
  const plugins = fromScan(scan).map((m) => {
    const o = overrides[m.name]
    if (!o) return m
    const { why, ...fields } = o
    console.log(`override ${m.name}: ${Object.keys(fields).join(', ')} (${why.split('; ')[0]})`)
    return { ...m, ...fields }
  })
  const wanted = rest.length ? rest : scan.rows.map((r) => r.plugin)
  const counts = { incremental: 0, rerank: 0, refused: 0 }
  for (const name of wanted) {
    const group = plugins.filter((m) => m.name === name || m.name === `${name}/inject`)
    const r = link(state, group, { spec, conflicts: sev })
    counts[r.ok ? r.mode : 'refused']++
    console.log(`${name}: ${r.ok ? 'OK' : 'FAIL'} (${r.mode})`)
    show(r)
    for (const b of r.below ?? []) console.log(`  below   ${b.msg}`)
    if (r.ok) state = r.state
  }
  console.log(`linked one at a time: ${counts.incremental} incremental, ${counts.rerank} with a new rank, ${counts.refused} refused; rank bound ${state.Rb}`)
} else {
  console.log('usage: node cli.mjs check FILE... | link STATE FILE... [--out STATE] | dsh [PLUGIN...]  [--conflicts warn] [--spec FILE]')
  process.exit(2)
}
