// 汇总 ablation.sh 的输出: 每个配置的见证, 按根因去重后的已确认缺陷, 桩伪象, 未归类的新见证, 以及运行成本.
//   node ablation-report.mjs <输出目录>      写 reports/ablation.md 与 reports/ablation.json
//
// 根因与真实宿主上的结果取自 ablation-defects.json (基准的 50 个见证, 与论文附录 A 一致).
// 不在其中的见证列为"未归类", 要逐个人工判定, 不计入已确认缺陷.

import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'

const here = path.dirname(fileURLToPath(import.meta.url))
const dir = path.resolve(process.argv[2] ?? '')
const map = JSON.parse(fs.readFileSync(path.join(here, 'ablation-defects.json'), 'utf8'))
const baseline50 = new Set(Object.keys(map.witnesses))
const ORDER = ['plain', 'plain-fault', 'no-fault-restart', 'no-fault', 'no-restart', 'no-late', 'full']
const LABEL = {
  plain: 'install/dispose/reinstall only',
  'plain-fault': 'install/dispose/reinstall + fault injection',
  'no-fault-restart': 'full − fault injection − provider restart',
  'no-fault': 'full − fault injection',
  'no-restart': 'full − provider restart',
  'no-late': 'full − late service',
  full: 'full (all templates + pair)',
}
const read = f => { try { return JSON.parse(fs.readFileSync(f, 'utf8')) } catch { return undefined } }

const configs = {}
for (const c of ORDER) {
  const all = read(path.join(dir, c, 'all', 'summary-check.json'))
  if (!all) continue
  const pair = read(path.join(dir, c, 'pair', 'summary-pair.json'))
  // 单独重跑的插件 (mobile/ 与 solo-*/, 见 ablation-solo.sh) 用单独运行的结果替换并行运行里的结果.
  const solos = fs.readdirSync(path.join(dir, c)).filter(d => d === 'mobile' || d.startsWith('solo-'))
    .map(d => read(path.join(dir, c, d, 'summary-check.json'))).filter(Boolean)
  const slug = s => s.replace(/[^A-Za-z0-9_.-]+/g, '_')
  const soloPrefixes = solos.flatMap(s => s.args.map(a => slug(a) + '-'))
  const pooled = n => !soloPrefixes.some(p => n.startsWith(p))
  const parts = [all, ...solos, pair].filter(Boolean)
  const witnesses = [...all.witnesses.filter(pooled), ...solos.flatMap(s => s.witnesses), ...(pair?.witnesses ?? [])]
  const unstable = [...all.unstable.filter(pooled), ...solos.flatMap(s => s.unstable), ...(pair?.unstable ?? [])]
  const defects = new Set(), artifacts = new Set(), unclassified = [], renamed = []
  for (const w of witnesses) {
    let ds = map.witnesses[w]
    if (!ds) {
      // 最短故障点换了位置 (第 k 次调用的 k 不同) 但差异与基准的见证逐行相同时, 归到同一根因.
      const rule = Object.entries(map.samePrefix ?? {}).find(([p]) => w.startsWith(p))
      if (rule) { ds = rule[1]; renamed.push(w) }
    }
    if (!ds) { unclassified.push(w); continue }
    for (const d of ds) (d.startsWith('X-') ? artifacts : defects).add(d)
  }
  configs[c] = {
    label: LABEL[c], templates: all.templates, pair: !!pair,
    witnesses: witnesses.sort(), unstable: unstable.sort(), unclassified, renamed, solo: solos.flatMap(s => s.args),
    defects: [...defects].sort(), artifacts: [...artifacts].sort(),
    inconclusive: all.inconclusive,
    cost: {
      runs: parts.reduce((s, p) => s + p.runs, 0),
      workerMin: parts.reduce((s, p) => s + p.workerMs, 0) / 60000,
      wallMin: parts.reduce((s, p) => s + p.wallMs, 0) / 60000,
      jobs: all.jobs,
    },
  }
}

const plainDefects = new Set(configs.plain?.defects ?? [])
const fullDefects = new Set(configs.full?.defects ?? [])
const lines = ['# 基线与消融 (checker/ablation.sh)', '',
  `输出目录: \`${dir}\`。同一批插件 (基准时的版本), 同一份 dsh 源码 (fcc0ad46), 同样的快照与判据, 只改用哪些模板。`,
  '"已确认缺陷": 按根因去重, 且真实宿主上复现 (R 或 D, 见 ablation-defects.json)。"新增": 相对只装上卸载再装的基线。', '',
  '| 配置 | 见证 | 不稳定 | 桩伪象 | 未归类 | 已确认缺陷 | 相对基线新增 | 相对完整配置缺少 | 运行次数 | 子进程分钟 | 墙钟分钟 |',
  '|---|---|---|---|---|---|---|---|---|---|---|']
for (const c of ORDER) {
  const r = configs[c]
  if (!r) continue
  const gained = r.defects.filter(d => !plainDefects.has(d))
  const lost = [...fullDefects].filter(d => !r.defects.includes(d))
  lines.push(`| ${c}: ${r.label} | ${r.witnesses.length} | ${r.unstable.length} | ${r.artifacts.length} | ${r.unclassified.length} | ${r.defects.length} | ${gained.length} | ${lost.length} | ${r.cost.runs} | ${r.cost.workerMin.toFixed(1)} | ${r.cost.wallMin.toFixed(1)} |`)
}
lines.push('')
for (const c of ORDER) {
  const r = configs[c]
  if (!r) continue
  const lost = [...fullDefects].filter(d => !r.defects.includes(d))
  lines.push(`## ${c}`, '', `模板: ${r.templates.join(', ')}${r.pair ? ', pair' : ''}; 并行 ${r.cost.jobs}`, '')
  if (c !== 'full' && lost.length) lines.push(`- 相对完整配置缺少: ${lost.join(', ')}`)
  if (c !== 'plain') lines.push(`- 相对基线新增: ${r.defects.filter(d => !plainDefects.has(d)).join(', ') || '(无)'}`)
  if (r.solo.length) lines.push(`- 单独重跑: ${r.solo.join(', ')}`)
  if (r.renamed.length) lines.push(`- 最短故障点不同, 按 samePrefix 归入基准的根因: ${r.renamed.join(', ')}`)
  if (r.unclassified.length) lines.push(`- 未归类 (不在基准的 50 个里): ${r.unclassified.join(', ')}`)
  if (r.unstable.length) lines.push(`- 不稳定: ${r.unstable.join(', ')}`)
  if (r.inconclusive.length) lines.push(`- 无结论 (装不上): ${r.inconclusive.join(', ')}`)
  lines.push('')
}
if (configs.full) {
  const f = new Set(configs.full.witnesses)
  lines.push('## 完整配置与基准的 50 个见证', '',
    `- 基准有, 这次没有: ${[...baseline50].filter(w => !f.has(w)).join(', ') || '(无)'}`,
    `- 这次有, 基准没有: ${[...f].filter(w => !baseline50.has(w)).join(', ') || '(无)'}`, '')
}
fs.mkdirSync(path.join(here, 'reports'), { recursive: true })
fs.writeFileSync(path.join(here, 'reports', 'ablation.md'), lines.join('\n') + '\n')
fs.writeFileSync(path.join(here, 'reports', 'ablation.json'), JSON.stringify(configs, null, 2) + '\n')
console.log(lines.join('\n'))
