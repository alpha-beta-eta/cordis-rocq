// 归类 pairs.sh 的输出: node pairs-report.mjs <输出目录>    写 <输出目录>/pairs.md, 并打印计数.
import fs from 'node:fs'
import path from 'node:path'

const dir = path.resolve(process.argv[2])
// 这些事件由各监听器依次处理同一份数据 (waterfall), 先后可能影响行为. 分派方式按 dsh 0.2.2-rc.5 的源码判断.
const WATERFALL = new Set(['agent/pre-step', 'system-prompt/assemble', 'tools/pre-execute', 'approval/request', 'user-questions/request'])
const groups = { same: [], service: [], order: [], other: [], unstable: [], inconclusive: [] }
const chained = []
for (const n of fs.readdirSync(dir).filter(n => n.includes('+')).sort()) {
  let s
  try { s = JSON.parse(fs.readFileSync(path.join(dir, n, 'summary-pair.json'), 'utf8')) } catch { groups.inconclusive.push(n); continue }
  if (s.inconclusive.length || !s.pair || s.pair.only) { groups.inconclusive.push(n); continue }
  if (s.unstable.length) { groups.unstable.push(n); continue }
  const { tables, process: proc, events } = s.pair
  if (!tables.length && !proc) groups.same.push(n)
  else if (tables.includes('cordis.services')) groups.service.push(n)
  else if (!proc && tables.every(t => t === 'cordis.listeners')) {
    groups.order.push(n)
    const w = events.filter(e => WATERFALL.has(e))
    if (w.length) chained.push(`${n}: ${w.join(', ')}`)
  } else groups.other.push(n)
}
const total = Object.values(groups).reduce((s, g) => s + g.length, 0)
const rows = [['落定状态相同', groups.same], ['服务归属不同', groups.service], ['只有监听器先后不同', groups.order],
  ['其他差异', groups.other], ['不稳定', groups.unstable], ['无结论', groups.inconclusive]]
const lines = ['# 两两组合的安装次序 (checker/pairs.sh)', '', `共 ${total} 对, 每对两种次序。`, '', '| 结果 | 对数 |', '|---|---|',
  ...rows.map(([l, g]) => `| ${l} | ${g.length} |`), '', `只有监听器先后不同的 ${groups.order.length} 对里, 涉及依次处理同一份数据的事件的有 ${chained.length} 对。`, '',
  ...rows.slice(1).filter(([, g]) => g.length).flatMap(([l, g]) => [`## ${l}`, '', ...g.map(n => `- ${n}`), '']),
  '## 涉及依次处理同一份数据的事件', '', ...chained.map(c => `- ${c}`)]
fs.writeFileSync(path.join(dir, 'pairs.md'), lines.join('\n') + '\n')
console.log(lines.slice(2, 14).join('\n'))
