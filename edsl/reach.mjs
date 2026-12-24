// 波及范围的静态诊断 (edsl/EDSL.md 第 14 节第 5 项, 结果见第 19 节): 对 EDSL 生成的一张组件表, 回答"改了 X (重载、重启或处置
// X) 会重启谁、至多几次、至多多少步". 按 docs/properties/LOCALITY.md 3.1、3.2 节:
//
// - 波及集 Cone(X) (L1、L2): 含 X、声明了集合中某个组件可能导出的名字的组件 (依赖或可选依赖)、集合中组件的 spawn 后代, 取最小的
//   这样的集合. 按组件表静态计算, 是实际走步集合的上近似: 波及集之外 Active 的 fiber 一步也不走 (ReachFrame.v), 波及集之外
//   拥有的绑定不变 (ReachState.v). 键卫生之下私有的名字只给后代, 后代本来就在集合里.
// - 至多一次 (L4): 单个输入之后, 耐心的调度下每个 fiber 至多开始加载一次 (ReachPatient.reach_L4_patient, 含 spawn);
//   rt.js 默认耐心 (第 16 节). 按秩调度或 Cordis 自己的调度没有这条 (ReachSpawn 的两个反例). 这条只对核心证过; 键卫生下
//   导出名有低优先级的候选时, 提供者重启期间依赖者可以先按低优先级的选择加载、提供者上来以后再重来一次, 耐心也挡不住.
//   rt.js 因此在耐心调度里先开始提供者 (providersFirst, 第 19 节), test/reach.mjs 在五张表上对照, 没有证明.
// - 步数 (L3): ReachCost.reach_L3_bound 的粗界 Lb(c, Rb+1). c(r) 是波及集中秩为 r 的组件个数 (每个组件按一个 fiber 计; spawn 出
//   多个实例的另计, 见 instances), Kb 取波及集中最长的启动路径 (分析器的 maxlen), A = Kb + 波及集中的反应登记数 (反应在撤销列表上
//   压 spawn 项), M = 2A + 6Kb + 24, Lb(c, 0) = 0, Lb(c, r+1) = Lb(c, r) + M·c(r) + Lb(c, r)·M·(c(r) + Lb(c, r)).
//   Rb 是整张表的秩上界, 所以界随表的高度平方增长, 很粗 (LOCALITY.md 3.2 节末); 这里照实算出来, 并给出它的位数.
//
// 波及集不含反应 (L1 的执行不含 O-React) 与 each 的成员 (它们随实例出现).
// 用法 (node 22): node reach.mjs out/racket/dsh.ast [--json]
import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseSexp, header } from './cert.mjs'
import { checkIn, fromEdsl } from '../checker/link/link.mjs'

const uniq = (xs) => [...new Set(xs)].sort()

// 体里的 spawn 与反应登记数 (反应体里的 spawn 不算: 那是反应子 fiber 的, 不是启动程序的)
function shape(body) {
  const out = { spawns: [], reacts: 0 }
  const walk = (p) => {
    if (!Array.isArray(p)) return
    switch (p[0]) {
      case 'done': case 'fail': return
      case 'read': case 'read?': case 'await': case 'ext': case 'observe': return walk(p[3])
      case 'entry': case 'data': case 'update-data': return walk(p[2])
      case 'put': case 'provide': case 'emit': return walk(p[3])
      case 'spawn': case 'mount': out.spawns.push(p[1].str); return walk(p[2])
      case 'resource': case 'loop': return walk(p[4])
      case 'if': walk(p[2]); return walk(p[3])
      case 'seq': case 'try': walk(p[1]); return walk(p[2])
      case 'par': p.slice(1).forEach((b) => walk(b)); return
      case 'on': case 'each': out.reacts++; return walk(p[p.length - 1])
      default: throw new Error(`unknown form ${p[0]}`)
    }
  }
  walk(body)
  return out
}

function maxlens(analysisText) {
  const m = new Map()
  for (const line of (analysisText ?? '').split('\n')) {
    const x = /^([^:\s]+): paths=\d+ maxlen=(\d+) /.exec(line.trim())
    if (x) m.set(x[1], +x[2])
  }
  return m
}

// ReachCost 的 Lb
export function lb(c, levels, M) {
  let L = 0n
  for (let r = 0; r < levels; r++) {
    const cr = BigInt(c[r] ?? 0)
    L = L + M * cr + L * M * (cr + L)
  }
  return L
}

export function table(astText, analysisText = '') {
  const comps = parseSexp(astText).map(header)
  const by = new Map(comps.map((c) => [c.name, { ...c, ...shape(c.body) }]))
  const len = maxlens(analysisText)
  const link = checkIn(fromEdsl(astText, analysisText), { conflicts: 'warn' })
  const rank = link.rank ?? {}
  const Rb = link.Rb ?? Math.max(0, ...Object.values(rank))
  const globals = (q) => [...q.inject, ...q.optional]
  // 依赖者: 声明了 m 导出的名字
  const dependents = (m) => comps.filter((q) => q.name !== m.name && globals(q).some((k) => m.exports.includes(k))).map((q) => q.name)
  const cone = (x) => {
    const seen = new Set([x]), work = [x]
    while (work.length) {
      const n = work.pop()
      const m = by.get(n)
      if (!m) continue
      for (const q of [...dependents(m), ...m.spawns]) if (!seen.has(q)) { seen.add(q); work.push(q) }
    }
    return [...seen].filter((n) => by.has(n)).sort()
  }
  const spawned = new Set(comps.flatMap((c) => by.get(c.name).spawns))
  const roots = comps.filter((c) => !spawned.has(c.name)).map((c) => c.name)
  return { comps, by, len, rank, Rb, cone, roots, linkOk: link.ok }
}

export function diagnose(astText, analysisText = '') {
  const t = table(astText, analysisText)
  return t.comps.map(({ name }) => {
    const Z = t.cone(name)
    const c = []
    for (const n of Z) { const r = t.rank[n] ?? 0; c[r] = (c[r] ?? 0) + 1 }
    const Kb = Math.max(0, ...Z.map((n) => t.len.get(n) ?? 0))
    const A = Kb + Z.reduce((a, n) => a + t.by.get(n).reacts, 0)
    const M = BigInt(2 * A + 6 * Kb + 24)
    const bound = lb(c, t.Rb + 1, M)
    return { name, root: t.roots.includes(name), cone: Z, byRank: Array.from(c, (x) => x ?? 0), Kb, A, Rb: t.Rb, bound }
  })
}

export function render(ds, file) {
  const out = [`# 波及范围: ${file}`, '',
    '改了一个组件 (重载、重启或处置它) 之后, 只有波及集里的组件会走步 (L1), 波及集之外拥有的绑定不变 (L2); 耐心的调度下 (rt.js 默认)',
    '波及集里每个 fiber 至多重新开始加载一次 (L4; 核心已证, 键卫生下的优先级回退靠 rt.js 先开始提供者, 只有对照);',
    '步数不超过 L3 的粗界 (ReachCost, 依赖整张表的秩上界, 很粗). 不含反应与 each 的成员.', '']
  for (const d of ds) {
    const digits = d.bound.toString().length
    out.push(`- ${d.name}${d.root ? '' : ' (子组件)'}: 波及 ${d.cone.length} 个组件, 每个至多一次` +
      (d.cone.length > 1 ? ` (${d.cone.filter((n) => n !== d.name).join(', ')})` : '') +
      `; 步数界 ${digits <= 12 ? d.bound : `约 10^${digits - 1}`} (按秩 ${d.byRank.join('/')}, Kb ${d.Kb}, A ${d.A}, Rb ${d.Rb})`)
  }
  return out.join('\n') + '\n'
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2)
  const json = args.includes('--json')
  for (const f of args.filter((a) => a !== '--json')) {
    const a = f.replace(/\.ast$/, '.analysis')
    const ds = diagnose(fs.readFileSync(f, 'utf8'), fs.existsSync(a) ? fs.readFileSync(a, 'utf8') : '')
    process.stdout.write(json ? JSON.stringify(ds, (k, v) => (typeof v === 'bigint' ? v.toString() : v), 2) + '\n' : render(ds, path.basename(f)))
  }
}
