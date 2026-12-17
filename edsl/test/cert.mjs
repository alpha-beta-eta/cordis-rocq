// 契约证书 (cert.mjs) 的反例: 工具要能判出 ✗, 只碰 EDSL 自己的键时判 ✓, 条件里的载荷值判 △, 组合与反应如实标出.
import assert from 'node:assert/strict'
import { certify, parseSexp } from '../cert.mjs'

const P = (name, { inject = [], local = [], optional = [], provide = [], exports = [], body = '(done)' } = {}) =>
  `(plugin "${name}" (host "dsh") (inject${inject.map((k) => ` "${k}"`).join('')}) (local${local.map((k) => ` "${k}"`).join('')})` +
  ` (optional${optional.map((k) => ` "${k}"`).join('')}) (provide${provide.map((k) => ` "${k}"`).join('')})` +
  ` (export${exports.map(([k, p]) => ` ("${k}" ${p})`).join('')}) ${body})`
const A = (name, ok = 'OK') => `${name}: paths=1 maxlen=1 read=() read?=() put=() provide=() spawn=() ${ok}`
const cert = (ps, ana) => Object.fromEntries(certify(ps.join('\n') + '\n', ana.join('\n') + '\n').map((c) => [c.root, c]))

assert.deepEqual(parseSexp('(a "b\\"c" 3 (d))'), [['a', { str: 'b"c' }, 3, ['d']]])

// 只碰 EDSL 自己的键: K、V、D、E 都是 ✓, M 因 S3 靠载荷纪律是 △
{
  const c = cert([P('p', { provide: ['x'], exports: [['x', 0]], body: '(provide "x" (lit 1) (done))' }),
                  P('q', { inject: ['x'], body: '(read "x" x1 (put "x" (lit 2) (done)))' })], [A('p'), A('q')])
  for (const k of ['B', 'E', 'K', 'T', 'D', 'V']) assert.equal(c.q.atoms[k].v, '✓', k)
  assert.equal(c.q.atoms.M.v, '△')
  assert.equal(c.q.point, '合流')
}
// 宿主服务: K、V 是 △; 资源: E 是 △; 条件里的载荷值: D 是 △
{
  const c = cert([P('h', { inject: ['tools'], body: '(resource "x.cjs" () x1 (if (eq (js "x.cjs" (lit 1)) (lit 1)) (put "tools" (lit 1) (done)) (done)))' })], [A('h')])
  for (const k of ['E', 'K', 'D', 'V']) assert.equal(c.h.atoms[k].v, '△', k)
  assert.equal(c.h.point, '合流')
}
// 分析器报错: T 是 ✗, 到不了合流, 仍有活性 + 恢复
{
  const c = cert([P('t', { provide: ['x'], exports: [['x', 0]] })], [A('t', 'ERRORS: a path to done misses provide x')])
  assert.equal(c.t.atoms.T.v, '✗')
  assert.equal(c.t.point, '活性 + 恢复')
}
// 环: B 是 ✗, 只到恢复 (恢复不要求 B)
{
  const c = cert([P('a', { inject: ['y'], provide: ['x'], exports: [['x', 0]] }), P('b', { inject: ['x'], provide: ['y'], exports: [['y', 0]] })], [A('a'), A('b')])
  assert.equal(c.a.atoms.B.v, '✗')
  assert.equal(c.a.point, '恢复')
}
// 子组件归到根下; 反应: 点写明反应除外; 可选 × 反应部分证过, 键卫生 × 反应、外部读取 × 反应证过
{
  const c = cert([P('r', { optional: ['o'], body: '(read? "o" x1 (spawn "r-kid" (on "ev" x2 (done) (done))))' }), P('r-kid')], [A('r'), A('r-kid')])
  assert.deepEqual(Object.keys(c), ['r'])
  assert.deepEqual(c.r.members, ['r', 'r-kid'])
  assert.equal(c.r.point, '合流 (反应除外)')
  assert.deepEqual(c.r.open, [])
  assert.deepEqual(c.r.partial.map(([n]) => n), ['可选依赖 × 反应 (on、each)'])
  const d = cert([P('s', { provide: ['k'], body: '(provide "k" (lit 1) (on "ev" x1 (done) (done)))' })], [A('s')])
  assert.deepEqual(d.s.open, [])
  const e = cert([P('u', { body: '(ext (lit 1) x1 (on "ev" x2 (done) (done)))' })], [A('u')])
  assert.deepEqual(e.u.open, [])
  assert.deepEqual(e.u.partial, [])
}
// 发出事件 (EDSL.md 第 18 节): 链无环时 B 不变; 处理器发出自己的事件, 或经 spawn 的启动程序绕回来, B 是 ✗
{
  const ok = cert([P('d', { body: '(on "a" x1 (emit "b" (lit 1) (done)) (done))' }), P('e', { body: '(on "b" x1 (done) (done))' })], [A('d'), A('e')])
  assert.equal(ok.d.atoms.B.v, '✓')
  assert.deepEqual(ok.d.notes.map(([n]) => n), ['反应 (on、each)', '发出事件'])
  const self = cert([P('s', { body: '(on "a" x1 (emit "a" (lit 1) (done)) (done))' })], [A('s')])
  assert.equal(self.s.atoms.B.v, '✗')
  assert.match(self.s.atoms.B.why, /事件环: a → a \(经 s 的处理器\)/)
  assert.equal(self.s.point, '恢复')
  const via = cert([P('u', { body: '(on "a" x1 (spawn "k" (done)) (done))' }), P('k', { body: '(emit "b" (lit 1) (done))' }),
                    P('w', { body: '(on "b" x1 (emit "a" (lit 1) (done)) (done))' })], [A('u'), A('k'), A('w')])
  assert.equal(via.u.atoms.B.v, '✗')
  assert.equal(via.w.atoms.B.v, '✗')
  assert.match(via.u.atoms.B.why, /a → b → a/)
}
console.log('cert: 7 groups of checks pass')
