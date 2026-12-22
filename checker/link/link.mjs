// 链接期检查 (docs/LEDGER.md 第 7 节, docs/CONTRACT.md 第 4 节): 整张组件表才知道的三项义务,
// 由宿主或插件市场在装插件时检查.
//
// 对应 theories/OpenWorld.v:
//   checkIn(L)       = CheckedIn L 里要看整张表的部分: 秩 (ck_rank, ck_rb: Above 无环), Covers (ck_cov);
//                      逐组件的部分 (ck_prov 即 ProvOK, ck_bnd 即 Bounded) 由 EDSL 分析器给出, 这里只读它的结论 (local);
//                      另查 SpawnClosed (spawn 出的组件也在表里) 与提供集合两两不相交 (差异 c, 见下).
//   link(S, P)       = link_checked: S 已检查过 (带着它的秩 rS 与上界 RS), P 自己检查, 再查 Compat S P:
//                      cp_below (P 的新组件不在 S 的组件之下: S 的组件既不依赖 P 提供的键, 也不由 P spawn),
//                      cp_cov (S 与 P 之间的操作对被覆盖). 都过了, S ++ P 就过, 秩是 link_rank:
//                      S 的组件秩不变, P 的新组件秩为 RS + 1 + rP. 这一步只看 P 与 P 碰到的那部分 S.
//                      cp_below 不过时 (例如新装的插件提供了已装插件在等的服务), 增量证书给不出, 就对 S ++ P 整体重查秩;
//                      定理只要求有一个秩, 重查过了也就过了, 只是已装组件的秩会变.
//
// 提供集合两两不相交不在 CheckedIn 里 (OpenWorld.v 头注释: 同时装上的两个提供者有一个失败 EConflict, 合流定理已排除),
// 但演算的 O-Insert 在插入时就拒绝它, 而真实 Cordis 要到运行时 provide 才抛错 (DESIGN.md 差异 c). 所以照样报出来;
// 键卫生之下 (EDSL 的导出名) 冲突是值、按优先级选, 那时用 conflicts: 'warn'.
//
// 清单 (manifest): { name, inject: [键], optional: [键], provide: [键], spawn: [组件名], ops: { 键: [操作] }, local }
//   local: true = 逐组件检查 (ProvOK, Bounded) 已过; false = 没过; null/缺省 = 没查过.
// 服务规格 (spec): { covers: { 键: 'all' | [[a, b], ...] } }; 没写的键按 'all' (EDSL 取 G 为全关系).

const uniq = (xs) => [...new Set(xs)]
const norm = (m) => ({
  name: m.name,
  inject: uniq(m.inject ?? []),
  optional: uniq(m.optional ?? []),
  provide: uniq(m.provide ?? []),
  spawn: uniq(m.spawn ?? []),
  ops: m.ops ?? {},
  local: m.local ?? null,
})

const deps = (c) => [...c.inject, ...c.optional]
const disj = (c, d) => !c.provide.some((k) => d.provide.includes(k))

// Above c d: c 提供 d 依赖 (含可选依赖) 的键, 或 c spawn d (Progress.Above)
export function aboveWhy(c, d) {
  const keys = c.provide.filter((k) => deps(d).includes(k))
  if (keys.length) return `${c.name} provides ${keys.join(', ')} that ${d.name} declares`
  if (c.spawn.includes(d.name)) return `${c.name} spawns ${d.name}`
  return null
}

function covered(spec, k, a, b) {
  const g = spec?.covers?.[k] ?? 'all'
  if (g === 'all') return true
  return g.some(([x, y]) => (x === a && y === b) || (x === b && y === a))
}

// c 与 d 在键 k 上可能相遇、却没被覆盖的操作对 (ck_cov / cp_cov 的一个实例)
function uncovered(spec, c, d) {
  if (!disj(c, d)) return []
  const out = []
  for (const k of Object.keys(c.ops)) {
    for (const a of c.ops[k] ?? []) for (const b of d.ops[k] ?? []) {
      if (!covered(spec, k, a, b)) out.push({ kind: 'uncovered', key: k, ops: [a, b], components: [c.name, d.name],
        msg: `key ${k}: ${c.name}'s ${a} and ${d.name}'s ${b} are not covered by the service's G` })
    }
  }
  return out
}

function conflicts(L, sev, only) {
  const out = []
  for (let i = 0; i < L.length; i++) for (let j = i + 1; j < L.length; j++) {
    const c = L[i], d = L[j]
    if (only && !only(c, d)) continue
    const ks = c.provide.filter((k) => d.provide.includes(k))
    if (ks.length) out.push({ kind: 'conflict', severity: sev, keys: ks, components: [c.name, d.name],
      msg: `${c.name} and ${d.name} both provide ${ks.join(', ')}` })
  }
  return out
}

// 秩: 无环时取最长前驱链的长度 (Above c d 蕴涵 rank c < rank d); 有环时给出一个见证环
function ranks(L) {
  const by = new Map(L.map((c) => [c.name, c]))
  const preds = new Map(L.map((d) => [d.name, L.filter((c) => c !== d && aboveWhy(c, d)).map((c) => c.name)]))
  for (const d of L) if (aboveWhy(d, d)) preds.get(d.name).push(d.name) // 自己提供自己依赖的键, 或 spawn 自己
  const rank = new Map()
  const state = new Map()
  let cycle = null
  const visit = (n, stack) => {
    if (cycle) return 0
    if (state.get(n) === 'done') return rank.get(n)
    if (state.get(n) === 'open') {
      const i = stack.indexOf(n)
      cycle = [...stack.slice(i), n].reverse() // 沿 Above 的方向: 提供者在前
      return 0
    }
    state.set(n, 'open')
    let r = 0
    for (const p of preds.get(n)) r = Math.max(r, visit(p, [...stack, n]) + 1)
    state.set(n, 'done')
    rank.set(n, r)
    return r
  }
  for (const c of [...L].sort((a, b) => a.name.localeCompare(b.name))) visit(c.name, [])
  if (cycle) {
    const steps = cycle.slice(0, -1).map((n, i) => aboveWhy(by.get(n), by.get(cycle[i + 1])))
    return { cycle, why: steps }
  }
  return { rank, Rb: Math.max(0, ...rank.values()) }
}

// CheckedIn L (要看整张表的部分) 加上 SpawnClosed 与冲突
export function checkIn(manifests, { spec, conflicts: sev = 'error' } = {}) {
  const L = manifests.map(norm)
  const errors = [], warnings = []
  const names = new Map()
  for (const c of L) {
    if (names.has(c.name)) errors.push({ kind: 'duplicate', components: [c.name], msg: `component ${c.name} listed twice` })
    names.set(c.name, c)
  }
  for (const c of L) {
    if (c.local === false) errors.push({ kind: 'local', components: [c.name], msg: `${c.name} fails the per-component check (ProvOK or Bounded)` })
    else if (c.local !== true) warnings.push({ kind: 'local', components: [c.name], msg: `${c.name}: per-component check (ProvOK, Bounded) not attested` })
    for (const s of c.spawn) if (!names.has(s)) errors.push({ kind: 'spawn-missing', components: [c.name, s], msg: `${c.name} spawns ${s}, which is not in the table` })
  }
  const r = ranks(L)
  if (r.cycle) errors.push({ kind: 'cycle', components: r.cycle, msg: `${r.cycle.join(' -> ')} (${r.why.join('; ')})` })
  for (const c of L) for (const d of L) if (c.name <= d.name) errors.push(...uncovered(spec, c, d))
  for (const x of conflicts(L, sev)) (sev === 'error' ? errors : warnings).push(x)
  return { ok: errors.length === 0, errors, warnings, rank: r.rank ? Object.fromEntries(r.rank) : null, Rb: r.Rb ?? null }
}

// 已检查过的一张表: { members: [manifest], rank: { 名字: 秩 }, Rb }
export function emptyState() { return { members: [], rank: {}, Rb: 0 } }

// link_checked: 已检查的 S 加上新的 P
export function link(state, newManifests, { spec, conflicts: sev = 'error' } = {}) {
  const S = state.members.map(norm)
  const inS = new Set(S.map((c) => c.name))
  const P = newManifests.map(norm)
  const fresh = P.filter((c) => !inS.has(c.name))
  for (const c of P) if (inS.has(c.name)) {
    const old = S.find((s) => s.name === c.name)
    if (JSON.stringify(old) !== JSON.stringify(c)) {
      return { ok: false, mode: 'refused', errors: [{ kind: 'changed', components: [c.name], msg: `${c.name} is already installed with a different manifest; remove it first` }], warnings: [] }
    }
  }
  // P 自己: CheckedIn P. P 的 spawn 可以指向 S 里的组件 (SpawnClosed 对 S ++ P 说)
  const self = checkIn(fresh, { spec, conflicts: sev })
  const errors = self.errors.filter((e) => !(e.kind === 'spawn-missing' && inS.has(e.components[1])))
  const warnings = [...self.warnings]
  // Compat S P
  const below = []
  for (const c of fresh) for (const d of S) { const why = aboveWhy(c, d); if (why) below.push({ kind: 'below', components: [c.name, d.name], msg: why }) }
  for (const c of S) for (const d of fresh) errors.push(...uncovered(spec, c, d))
  for (const x of conflicts([...S, ...fresh], sev, (c, d) => inS.has(c.name) !== inS.has(d.name))) (sev === 'error' ? errors : warnings).push(x)
  const all = [...S, ...fresh]
  if (errors.some((e) => e.kind === 'cycle')) return { ok: false, mode: 'refused', errors, warnings, below }
  if (below.length === 0) {
    // link_rank: S 的秩不变, P 的新组件放在 S 之上
    const rank = { ...state.rank }
    for (const c of fresh) rank[c.name] = state.Rb + 1 + self.rank[c.name]
    const Rb = fresh.length ? state.Rb + 1 + self.Rb : state.Rb
    const ok = errors.length === 0
    return { ok, mode: 'incremental', errors, warnings, below, state: ok ? { members: all, rank, Rb } : state }
  }
  // cp_below 不过: 对 S ++ P 整体重查秩 (定理只要一个秩)
  const whole = checkIn(all, { spec, conflicts: sev })
  const cyc = whole.errors.filter((e) => e.kind === 'cycle')
  errors.push(...cyc)
  const ok = errors.length === 0
  return { ok, mode: 'rerank', errors, warnings, below, state: ok ? { members: all, rank: whole.rank, Rb: whole.Rb } : state }
}

// ---------------------------------------------------------------- 清单的来源

// EDSL 分析器的 .analysis: "名字: paths=.. maxlen=.. read=(..) read?=(..) put=(..) provide=(..) spawn=(..) OK"
// put 是对贡献键的操作, 记作操作 put (EDSL 取 G 为全关系, Covers 按构造成立). OK 即逐组件检查已过.
export function fromAnalysis(text) {
  const out = []
  for (const line of text.split('\n')) {
    const m = /^([^:\s]+): paths=\S+ maxlen=\S+ (.*)$/.exec(line.trim())
    if (!m) continue
    const field = (f) => { const x = new RegExp(`(?:^| )${f.replace('?', '\\?')}=\\(([^)]*)\\)`).exec(m[2]); return x ? x[1].split(' ').filter(Boolean) : [] }
    const put = field('put')
    out.push({ name: m[1], inject: field('read'), optional: field('read?'), provide: field('provide'), spawn: field('spawn'),
      ops: Object.fromEntries(put.map((k) => [k, ['put']])), local: /\sOK$/.test(m[2]) })
  }
  return out
}

// dsh 宿主自带的插件 (checker/lib/host-graph.json): 服务 -> 提供者插件, 服务 -> 提供者链上 inject 的服务
export function fromHostGraph(graph) {
  const by = new Map()
  for (const [svc, plugin] of Object.entries(graph.entries)) {
    const m = by.get(plugin) ?? { name: `host:${plugin}`, inject: [], provide: [], local: null }
    m.provide.push(svc)
    for (const d of graph.deps[svc] ?? []) if (!Object.prototype.hasOwnProperty.call(graph.entries, d) || graph.entries[d] !== plugin) m.inject.push(d)
    by.set(plugin, m)
  }
  return [...by.values()].map((m) => ({ ...m, inject: uniq(m.inject).filter((k) => !m.provide.includes(k)) }))
}

// checker/scan.mjs 的报告 (reports/scan.json): 插件的 inject 与 provide; ctx.inject 子 fiber 读的服务 (scoped)
// 记成一个它 spawn 的子组件 "插件/inject" 的依赖. 点号后的部分是服务上的属性, 只取服务名.
export function fromScan(scan) {
  const svc = (k) => k.split('.')[0]
  const out = []
  for (const r of scan.rows) {
    const m = { name: r.plugin, inject: uniq(r.inject.map(svc)), provide: r.provide, spawn: [], local: null }
    if (r.scoped.length) {
      m.spawn.push(`${r.plugin}/inject`)
      out.push({ name: `${r.plugin}/inject`, inject: uniq(r.scoped.map(svc)), provide: [], spawn: [], local: null })
    }
    out.push(m)
  }
  return out
}

// EDSL 的 .ast (插件头写明 inject、local、optional、provide 与 export) 加上同名的 .analysis (逐组件检查是否 OK).
// 键卫生之下只有导出名进全局的图: 私有名只给子孙用, 私有依赖由祖先满足 (sym.rkt 的 link-check 另查),
// 秩由 spawn 边给出 (keys/theories/ScopedLexicalRank.v). 导出名有多个导出者时冲突是值, 用 conflicts: 'warn'.
export function fromEdsl(astText, analysisText) {
  const ok = new Map(fromAnalysis(analysisText ?? '').map((m) => [m.name, m.local]))
  const strs = (s) => [...(s ?? '').matchAll(/"([^"]*)"/g)].map((x) => x[1])
  const out = []
  for (const line of astText.split('\n')) {
    const h = /^\(plugin "([^"]*)"/.exec(line)
    if (!h) continue
    const field = (f) => strs(new RegExp(`\\(${f}((?: "[^"]*")*)\\)`).exec(line)?.[1])
    const exp = /\(export((?: \("[^"]*" -?\d+\))*)\)/.exec(line)?.[1]
    out.push({ name: h[1], inject: field('inject'), optional: field('optional'), provide: strs(exp),
      spawn: uniq([...line.matchAll(/\((?:spawn|mount) "([^"]*)"/g)].map((x) => x[1])), local: ok.get(h[1]) ?? null })
  }
  return out
}
