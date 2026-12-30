// 用法 (WSL, edsl/ 下): node test/upgrade.mjs
// 升级检查 (upgrade.mjs, edsl/PERSIST.md 第 4 节, edsl/EDSL.md 第 20 节):
// - 小表上逐个判定: 不变 (α 等价)、同形状 (只差失败的说明)、只差私有步 (ProgS)、要重启 (公开键、导出的键、本插件读的键、
//   头部、数据的声明)、新增、删除; 能换的行只重查新 .analysis 里这一行, 新行分析不过降为要重启;
// - 数据的声明变了: 自动迁移 τ 的报告 (带过、取默认值、丢掉旧值、删掉);
// - 真实的升级: git 历史里 10.53 之前的 dsh.ast (7547a17) 到 d9a52f3, dsh-ops 按模式开关拆开; d9a52f3 到现在, genui 的
//   档位搬进持久数据 (EDSL.md 20.6).
import assert from 'node:assert'
import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { judge, render } from '../upgrade.mjs'

const here = path.dirname(fileURLToPath(import.meta.url))
let checks = 0
function check(name, f) { f(); checks++; console.log(`ok - ${name}`) }

const plug = (name, body, { provide = [], exp = [], inject = [], local = [], data = '' } = {}) =>
  `(plugin "${name}" (inject${inject.map((k) => ` "${k}"`).join('')}) (local${local.map((k) => ` "${k}"`).join('')}) (optional) ` +
  `(provide${[...provide, ...exp].map((k) => ` "${k}"`).join('')}) (export${exp.map((k) => ` ("${k}" 0)`).join('')})${data ? ' ' + data : ''} ${body})`
const ana = (name, ok = true) => `${name}: paths=1 maxlen=3 read=() read?=() put=() provide=() spawn=() ${ok ? 'OK' : 'ERRORS: use of k before provide'}`
const verdict = (r, n) => r.verdicts.find((v) => v.name === n)

check('不变: α 等价 (变量换名) 也算', () => {
  const o = plug('a', '(read "tools" x1 (put "tools" (var x1) (done)))', { inject: ['tools'] })
  const n = plug('a', '(read "tools" y (put "tools" (var y) (done)))', { inject: ['tools'] })
  const r = judge(o, n)
  assert.strictEqual(verdict(r, 'a').verdict, '不变')
  assert.strictEqual(r.link, null, '没有要重启的行, 不重查整张表')
})

check('同形状: 只差失败的说明; 只重查新行', () => {
  const o = plug('a', '(if (lit true) (done) (fail "old"))')
  const n = plug('a', '(if (lit true) (done) (fail "new"))')
  const r = judge(o, n, ana('a'))
  assert.strictEqual(verdict(r, 'a').verdict, '同形状')
  assert.deepStrictEqual(verdict(r, 'a').recheck, { ok: true, note: '分析器 OK, maxlen 3' })
})

// p 提供私有键 s (不导出, 没人依赖, 自己不读) 与导出键 e; 新版在 provide s 之后多 put 一次 s
const base = (extra) => plug('p', `(provide "s" (lit 0) ${extra}(provide "e" (lit 1) (done))${extra ? ')' : ''})`, { provide: ['s'], exp: ['e'] })
check('只差私有步: 多 put 一次没人看的私有键 (ProgS)', () => {
  const r = judge(base(''), base('(put "s" (lit 2) '), ana('p'))
  assert.strictEqual(verdict(r, 'p').verdict, '只差私有步')
  assert.match(verdict(r, 'p').why, /新版多一步 put s/)
})

check('私有键有人依赖 (子组件的私有依赖) 或本插件读它: 要重启', () => {
  const kid = plug('k', '(read "s" x1 (done))', { local: ['s'] })
  const r1 = judge(base('') + '\n' + kid, base('(put "s" (lit 2) ') + '\n' + kid, ana('p') + '\n' + ana('k'))
  assert.strictEqual(verdict(r1, 'p').verdict, '要重启')
  const reads = (extra) => plug('p', `(provide "s" (lit 0) ${extra}(read "s" x1 (provide "e" (var x1) (done)))${extra ? ')' : ''})`, { provide: ['s'], exp: ['e'] })
  assert.strictEqual(verdict(judge(reads(''), reads('(put "s" (lit 2) '), ana('p')), 'p').verdict, '要重启')
})

check('导出键上多一步 put: 要重启, 给出第一处不同与波及范围', () => {
  const o = plug('p', '(provide "e" (lit 1) (done))', { exp: ['e'] })
  const n = plug('p', '(provide "e" (lit 1) (put "e" (lit 2) (done)))', { exp: ['e'] })
  const dep = plug('d', '(read "e" x1 (done))', { inject: ['e'] })
  const r = judge(o + '\n' + dep, n + '\n' + dep, ana('p') + '\n' + ana('d'))
  const v = verdict(r, 'p')
  assert.strictEqual(v.verdict, '要重启')
  assert.match(v.why, /provide e|put/)
  assert.deepStrictEqual(v.cone, ['d', 'p'])
  assert.strictEqual(verdict(r, 'd').verdict, '不变')
  assert.ok(r.link && r.link.ok, '新表整张重查')
})

check('新行分析不过: 能换的降为要重启', () => {
  const r = judge(base(''), base('(put "s" (lit 2) '), ana('p', false))
  assert.strictEqual(verdict(r, 'p').verdict, '要重启')
  assert.match(verdict(r, 'p').why, /新行分析不过/)
})

check('数据的声明变了: 要重启, 报告自动迁移', () => {
  const o = plug('c', '(done)', { data: '(data ("count" int 0) ("label" string "c") ("old" bool true))' })
  const n = plug('c', '(done)', { data: '(data ("count" int 0) ("label" (list string) (list "c")) ("extra" int 1))' })
  const r = judge(o, n)
  const v = verdict(r, 'c')
  assert.strictEqual(v.verdict, '要重启')
  assert.match(v.why, /data/)
  assert.deepStrictEqual(v.migration, { carried: ['count'], defaulted: ['extra'], lost: ['label (string → list string)'], dropped: ['old'] })
  assert.match(render(r, 'o', 'n'), /数据迁移: 带过 count, 取默认值 extra, 丢掉旧值 label \(string → list string\), 删掉 old/)
})

check('新增、删除', () => {
  const r = judge(plug('a', '(done)'), plug('b', '(done)'))
  assert.strictEqual(verdict(r, 'a').verdict, '删除')
  assert.strictEqual(verdict(r, 'b').verdict, '新增')
})

check('真实的升级: dsh 7547a17 → d9a52f3 (dsh-ops 按模式开关拆开, PROTOTYPE.md 10.53), d9a52f3 → 现在 (genui 的档位搬进持久数据)', () => {
  const read = (f) => fs.readFileSync(path.join(here, f), 'utf8')
  const r = judge(read('fixtures/upgrade/dsh-7547a17.ast'), read('fixtures/upgrade/dsh-d9a52f3.ast'))
  assert.deepStrictEqual(r.count, { 不变: 101, 要重启: 10, 新增: 7 })
  const changed = r.verdicts.filter((v) => v.verdict !== '不变').map((v) => v.name)
  assert.ok(changed.every((n) => n.startsWith('edsl-ops')), '只动了 dsh-ops')
  assert.strictEqual(verdict(r, 'edsl-ops-minimal').why, '头部变了: local')
  assert.ok(r.link.ok)
  // genui 的档位搬进持久数据 (EDSL.md 20.6): 三行要重启, 外层的数据声明是新的 (全取默认值, 没选过即照旧读配置);
  // wmcp 的门改用 observe (PROTOTYPE.md 10.61): 外层 edsl-wmcp 一行要重启 (反应体变了); 新增的两行是 mount 的示例 (PROTOTYPE.md 10.59);
  // 另新增 onebot 主条目的回卷写法 edsl-onebot-qq-rw (FREER.md 31)。
  // agent-compare、onebot-qq、skills-manager 改用依赖块与调用期引用 (PARTS.md 第 4 节):外层的私有键没有了, 三个都要重启;
  // 手写的 10 个子插件删除, 换成 23 个块生成的 "外层/块名"
  const g = judge(read('fixtures/upgrade/dsh-d9a52f3.ast'), read('../out/racket/dsh.ast'), read('../out/racket/dsh.analysis'))
  assert.deepStrictEqual(g.count, { 不变: 101, 要重启: 7, 删除: 10, 新增: 26 })
  assert.deepStrictEqual(g.verdicts.filter((v) => v.verdict === '要重启').map((v) => v.name).sort(), ['edsl-agent-compare', 'edsl-genui', 'edsl-genui-api', 'edsl-genui-prompt', 'edsl-onebot-qq', 'edsl-skills-manager', 'edsl-wmcp'])
  const added = g.verdicts.filter((v) => v.verdict === '新增').map((v) => v.name)
  assert.deepStrictEqual(added.filter((n) => !n.includes('/')).sort(), ['edsl-dsh-agent-tool', 'edsl-dsh-mount', 'edsl-onebot-qq-rw'])
  const outer = ['edsl-agent-compare', 'edsl-onebot-qq', 'edsl-skills-manager']
  assert.ok(added.filter((n) => n.includes('/')).every((n) => outer.includes(n.split('/')[0])), '其余新增的都是那三个插件的块')
  assert.ok(g.verdicts.filter((v) => v.verdict === '删除').every((v) => outer.some((o) => v.name.startsWith(`${o}-`))), '删除的都是那三个插件手写的子插件')
  assert.strictEqual(verdict(g, 'edsl-genui').why, '头部变了: data')
  assert.deepStrictEqual(verdict(g, 'edsl-genui').migration, { carried: [], defaulted: ['chosen', 'mode', 'show'], lost: [], dropped: [] })
  assert.deepStrictEqual(verdict(g, 'edsl-genui').cone, ['edsl-genui', 'edsl-genui-api', 'edsl-genui-prompt', 'edsl-genui-runtime'])
  assert.ok(g.link.ok)
  // 自己到自己: 全部不变
  const same = judge(read('../out/racket/dsh.ast'), read('../out/racket/dsh.ast'))
  assert.deepStrictEqual(same.count, { 不变: 134 })
})

console.log(`${checks} checks`)
