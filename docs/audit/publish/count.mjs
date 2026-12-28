// 用法: node count.mjs <run.mjs 写出的 json>
// 按登记发生时 fiber 的状态计数, 并列出登记之后加载里还有等待的 fiber。
import fs from 'node:fs'

const R = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'))
const state = {}, plugins = {}, wait = [], lookups = {}, unload = [], failed = []
for (const r of R) {
  const { calls, status, fibers } = r.probe ?? { calls: [], status: [], fibers: [] }
  const regs = calls.filter(c => c.kind === 'call' && c.uid != null)
  for (const c of regs) { state[c.state] = (state[c.state] ?? 0) + 1; (plugins[c.state] ??= new Set()).add(r.name) }
  for (const c of calls) if (c.kind === 'lookup') { const k = `${r.name} ${r.version} ${c.site} ${c.state}`; lookups[k] = (lookups[k] ?? 0) + 1 }
  for (const uid of new Set(regs.map(c => c.uid))) {
    const mine = regs.filter(c => c.uid === uid), st = status.filter(s => s.uid === uid)
    const name = `${r.name} ${r.version} / ${fibers.find(f => f.uid === uid)?.name}`
    const at = to => st.find(s => s.to === to)?.t
    if (st.some(s => s.to === 'FAILED')) failed.push(name)
    // micro: 同步的 apply 是 1 或 2, 更大说明 apply 是异步函数; later: 过一轮事件循环还在加载
    const slow = mine.filter(c => c.state === 'LOADING' && (c.micro > 2 || c.later === 'LOADING'))
    if (slow.length) wait.push(`${name}: ${slow.length} 项, 最多 ${Math.max(...slow.map(c => c.micro))} 个微任务, ${slow.filter(c => c.later === 'LOADING').length} 项过一轮事件循环仍在加载, 从第一项到 Active ${(at('ACTIVE') - slow[0].t).toFixed(1)} ms`)
    if (at('UNLOADING') !== undefined) unload.push([at('DISPOSED') - at('UNLOADING'), name])
  }
}
unload.sort((a, b) => b[0] - a[0])
console.log('插件', R.length, '有登记的', new Set(Object.values(plugins).flatMap(s => [...s])).size)
for (const k in state) console.log(`登记时 ${k}: ${state[k]} 项, ${plugins[k].size} 个插件`)
console.log('登记之后还有等待:\n  ' + wait.join('\n  '))
console.log('查表与读端口:\n  ' + Object.entries(lookups).map(([k, n]) => `${k} x${n}`).join('\n  '))
console.log('登记过而失败的 fiber:', failed.join('; ') || '无')
console.log(`卸载 ${unload.length} 个 fiber, 最长:`, unload.slice(0, 4).map(([t, n]) => `${n} ${t.toFixed(1)} ms`).join('; '))
