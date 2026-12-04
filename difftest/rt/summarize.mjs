// 汇总 rt 对拍的结果: 按分歧种类与细节 (去掉编号) 归组, 每组给出脚本最短的见证和它到分歧为止的事件.
// 用法: node summarize.mjs <rt.txt> <trace.txt> <最大脚本长度>
import fs from 'node:fs'
const LIBS = { intersect: './gen-intersect.mjs', keys: '../keys/gen.mjs', ext: './gen-ext.mjs', keysext: '../keysext/gen.mjs', 'keys-ext': '../keys/gen-ext.mjs' }
const { cases, describe } = await import(LIBS[process.env.RT_LIB] ?? '../cordis/gen.mjs')

const [resFile, traceFile, maxLen] = process.argv.slice(2)
const res = fs.readFileSync(resFile, 'utf8').trim().split('\n')
const results = res.map(l => {
  const [id, verdict, ev, kind, ...rest] = l.split(' ')
  return { id, ok: verdict === 'ok', ev: Number(ev), kind, detail: rest.join(' ') }
})

const scripts = new Map()
for (const tc of cases(Number(maxLen))) scripts.set(tc.id, tc.script)
const script = (id) => scripts.get(id.split('/')[0])

const groups = new Map()
for (const r of results) {
  if (r.ok) continue
  const key = `${r.kind}: ${r.detail.replace(/\d+/g, 'N')}`
  const g = groups.get(key) ?? []
  g.push(r)
  groups.set(key, g)
}

// 每组的最短见证; 轨迹只留这些用例 (长度 4 的轨迹超过 512 MB, 整份读进一个字符串会超出 Node 的上限, 所以流式读)
for (const g of groups.values()) g.sort((a, b) => script(a.id).length - script(b.id).length || a.ev - b.ev)
const wanted = new Set([...groups.values()].map(g => g[0].id))
const trace = new Map()
if (wanted.size > 0) {
  const { createInterface } = await import('node:readline')
  let cur = null
  for await (const line of createInterface({ input: fs.createReadStream(traceFile), crlfDelay: Infinity })) {
    if (line.startsWith('case ')) { cur = line.slice(5); if (wanted.has(cur)) trace.set(cur, []); else cur = null }
    else if (cur && (line.startsWith('ev ') || line === 'settled' || line === 'stuck')) trace.get(cur).push(line)
  }
}

const ok = results.filter(r => r.ok).length
const lines = [
  process.env.RT_LIB === 'keys' ? '# rt.js (键卫生) 与 keys/Scoped.v 逐步对拍' : '# rt.js 与演算逐步对拍',
  '',
  `运行 (用例 × 种子): ${results.length}, 一致 ${ok}, 分歧 ${results.length - ok}`,
  '',
]
for (const [key, g] of [...groups].sort((a, b) => b[1].length - a[1].length)) {

  const w = g[0]
  lines.push(`## ${key}`, '', `${g.length} 次. 最短见证 ${w.id}: \`${describe(script(w.id))}\``, '', '```')
  for (const [i, l] of (trace.get(w.id) ?? []).slice(0, w.ev).entries()) lines.push(`${i + 1 === w.ev ? '>>' : '  '} ${l}`)
  lines.push(`   => ${w.detail}`, '```', '')
}
process.stdout.write(lines.join('\n') + '\n')
