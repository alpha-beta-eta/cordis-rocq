// 链接期检查的测试: node test.mjs
import assert from 'node:assert/strict'
import { checkIn, link, emptyState, aboveWhy, fromAnalysis, fromEdsl, fromScan, fromHostGraph } from './link.mjs'

let n = 0
const t = (name, f) => { f(); n++; console.log(`ok ${n} ${name}`) }
const m = (name, o = {}) => ({ name, local: true, ...o })
const kinds = (r) => r.errors.map((e) => e.kind).sort()

// 秩合法: Above c d 蕴涵 rank c < rank d (OpenWorld.CheckedIn 的 ck_rank), 并且不超过 Rb (ck_rb)
function validRank(state) {
  for (const c of state.members) for (const d of state.members) {
    const cc = { optional: [], spawn: [], provide: [], inject: [], ...c }, dd = { optional: [], spawn: [], provide: [], inject: [], ...d }
    if (aboveWhy(cc, dd) && !(state.rank[c.name] < state.rank[d.name])) return false
  }
  return Object.values(state.rank).every((r) => r <= state.Rb)
}

t('a chain gets increasing ranks', () => {
  const r = checkIn([m('E', { provide: ['x'] }), m('A', { inject: ['x'], provide: ['y'] }), m('D', { inject: ['y'] })])
  assert.ok(r.ok); assert.deepEqual(r.rank, { E: 0, A: 1, D: 2 }); assert.equal(r.Rb, 2)
})

t('a cycle through provides is reported with its witness', () => {
  const r = checkIn([m('A', { inject: ['y'], provide: ['x'] }), m('B', { inject: ['x'], provide: ['y'] })])
  assert.deepEqual(kinds(r), ['cycle'])
  assert.match(r.errors[0].msg, /A -> B -> A|B -> A -> B/)
})

t('a component depending on what it provides is a cycle', () => {
  assert.deepEqual(kinds(checkIn([m('A', { inject: ['x'], provide: ['x'] })])), ['cycle'])
})

t('a cycle through spawn and an optional dependency', () => {
  // P spawns Q, Q provides k, P optionally reads k: Q is above P and P above Q
  assert.deepEqual(kinds(checkIn([m('P', { spawn: ['Q'], optional: ['k'] }), m('Q', { provide: ['k'] })])), ['cycle'])
})

t('spawning a component not in the table', () => {
  assert.deepEqual(kinds(checkIn([m('P', { spawn: ['Q'] })])), ['spawn-missing'])
})

t('per-component check: failed is an error, missing a warning', () => {
  const r = checkIn([{ name: 'A' }, { name: 'B', local: false }])
  assert.deepEqual(kinds(r), ['local']); assert.equal(r.warnings.filter((w) => w.kind === 'local').length, 1)
})

t('provide sets that meet: error by default, warning under key hygiene', () => {
  const L = [m('A', { provide: ['x'] }), m('B', { provide: ['x', 'y'] })]
  assert.deepEqual(kinds(checkIn(L)), ['conflict'])
  const w = checkIn(L, { conflicts: 'warn' }); assert.ok(w.ok); assert.equal(w.warnings.length, 1)
})

t('Covers: a pair outside G at one key, between components with disjoint provides', () => {
  const spec = { covers: { reg: [['add', 'add']] } }
  const L = [m('A', { ops: { reg: ['add'] } }), m('B', { ops: { reg: ['add', 'clear'] } })]
  const r = checkIn(L, { spec })
  assert.ok(r.errors.every((e) => e.kind === 'uncovered'))
  assert.ok(r.errors.some((e) => e.ops.includes('clear') && e.components.includes('A')))
  assert.ok(checkIn(L).ok) // 缺省 G 是全关系
})

t('Covers does not ask about two providers of one key (they are never both installed)', () => {
  const spec = { covers: { reg: [] } }
  const L = [m('A', { provide: ['p'], ops: { reg: ['add'] } }), m('B', { provide: ['p'], ops: { reg: ['clear'] } })]
  assert.deepEqual(kinds(checkIn(L, { spec, conflicts: 'warn' })), [])
})

t('link: a dependent of S is placed above S (incremental)', () => {
  const S = checkIn([m('E', { provide: ['x'] })])
  const r = link({ members: [m('E', { provide: ['x'] })], rank: S.rank, Rb: S.Rb }, [m('A', { inject: ['x'] })])
  assert.equal(r.mode, 'incremental'); assert.ok(r.ok)
  assert.equal(r.state.rank.A, S.Rb + 1); assert.ok(validRank(r.state))
})

t('link: a provider an installed component waits for needs a new rank', () => {
  const st = link(emptyState(), [m('D', { inject: ['k'] })]).state
  const r = link(st, [m('K', { provide: ['k'] })])
  assert.equal(r.mode, 'rerank'); assert.ok(r.ok)
  assert.equal(r.below.length, 1); assert.ok(r.state.rank.K < r.state.rank.D); assert.ok(validRank(r.state))
})

t('link: a cycle closed by the new component is refused, the state is kept', () => {
  const st = link(emptyState(), [m('A', { inject: ['y'], provide: ['x'] })]).state
  const r = link(st, [m('B', { inject: ['x'], provide: ['y'] })])
  assert.ok(!r.ok); assert.deepEqual(kinds(r), ['cycle']); assert.equal(r.state.members.length, 1)
})

t('link: a conflict with an installed component is refused', () => {
  const st = link(emptyState(), [m('A', { provide: ['x'] })]).state
  const r = link(st, [m('B', { provide: ['x'] })])
  assert.ok(!r.ok); assert.deepEqual(kinds(r), ['conflict'])
})

t('link: the same manifest again is a no-op, a different one is refused', () => {
  const st = link(emptyState(), [m('A', { provide: ['x'] })]).state
  assert.ok(link(st, [m('A', { provide: ['x'] })]).ok)
  assert.equal(link(st, [m('A', { provide: ['y'] })]).mode, 'refused')
})

t('link: new components may spawn installed ones', () => {
  const st = link(emptyState(), [m('Q', {})]).state
  const r = link(st, [m('P', { spawn: ['Q'] })])
  assert.ok(r.ok); assert.equal(r.mode, 'rerank') // P spawns Q: P must rank below Q, which is installed
})

// 随机: 增量链接与整体重查一致 (link_checked 的两个方向), 得到的秩合法
t('random tables: linking agrees with checking the whole table', () => {
  let seed = 7
  const rnd = (k) => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed % k }
  const keys = ['a', 'b', 'c', 'd', 'e', 'f']
  for (let round = 0; round < 3000; round++) {
    const size = 2 + rnd(5)
    const L = []
    for (let i = 0; i < size; i++) {
      const pick = (p) => keys.filter(() => rnd(p) === 0)
      L.push(m(`c${i}`, { provide: pick(5), inject: pick(5), optional: pick(9), spawn: [] }))
    }
    for (const c of L) if (rnd(4) === 0) { const j = rnd(size); if (L[j] !== c) c.spawn.push(L[j].name) }
    const cut = rnd(size + 1)
    const S = L.slice(0, cut), P = L.slice(cut)
    const s0 = checkIn(S, { conflicts: 'warn' })
    const sOk = s0.ok && !S.some((c) => c.spawn.some((x) => !S.find((d) => d.name === x)))
    if (!sOk) continue
    const r = link({ members: S, rank: s0.rank, Rb: s0.Rb }, P, { conflicts: 'warn' })
    const whole = checkIn(L, { conflicts: 'warn' })
    assert.equal(r.ok, whole.ok, `round ${round}: link ${r.ok} (${r.mode}) vs whole ${whole.ok}: ${JSON.stringify(L)}`)
    if (r.ok) assert.ok(validRank(r.state), `round ${round}: rank`)
    if (r.ok && r.mode === 'incremental') for (const c of S) assert.equal(r.state.rank[c.name], s0.rank[c.name])
  }
})

t('adapters: .analysis, .ast, scan rows, host graph', () => {
  const a = fromAnalysis('vault: paths=1 maxlen=2 read=() read?=(x) put=(tools) provide=(secret) spawn=(vault-reader) OK\nrank vault = 0\n')
  assert.deepEqual(a, [{ name: 'vault', inject: [], optional: ['x'], provide: ['secret'], spawn: ['vault-reader'], ops: { tools: ['put'] }, local: true }])
  const e = fromEdsl('(plugin "m" (inject "t") (local "ctx") (optional "o") (provide "priv" "pub") (export ("pub" 0)) (read "t" x1 (spawn "kid" (done))))\n',
    'm: paths=1 maxlen=1 read=(t) read?=(o) put=() provide=(priv pub) spawn=(kid) OK')
  assert.deepEqual(e, [{ name: 'm', inject: ['t'], optional: ['o'], provide: ['pub'], spawn: ['kid'], local: true }])
  const s = fromScan({ rows: [{ plugin: 'p', inject: ['a'], scoped: ['b.c', 'b'], provide: ['q'] }] })
  assert.deepEqual(s.map((x) => [x.name, x.inject, x.spawn]), [['p/inject', ['b'], []], ['p', ['a'], ['p/inject']]])
  const h = fromHostGraph({ entries: { a: 'pa', b: 'pa', c: 'pc' }, deps: { a: ['c', 'b'], c: [] } })
  assert.deepEqual(h.map((x) => [x.name, x.provide, x.inject]), [['host:pa', ['a', 'b'], ['c']], ['host:pc', ['c'], []]])
})

console.log(`${n} tests passed`)
