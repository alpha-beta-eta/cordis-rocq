// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/contrib.mjs edsl/out/racket/examples.js
// 贡献键经适配层在真实的 Cordis 上 (edsl/PROTOTYPE.md 10.19): Binding 的 resolve、chain 与 rt.js 是同一份实现,
// 标记由适配层按贡献者的作用域填. 贡献在贡献者 Active 时才对外可见, 变了通知一次 (docs/extensions/PUBLISH.md).

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, contributions } = require('../runtime/cordis.js')
const { I } = require('../runtime/rt.js')
const P = require(path.resolve(process.argv[2]))

import { STATES, LINE } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)
const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 50; i++) await turn() }
const tags = (xs) => xs.map((x) => x.tag)
const contributor = (name, values) => ({ name, inject: ['tools'], local: [], optional: [], provide: [], exports: {},
  *body() { for (const v of values) yield I.put('tools', v) } })

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }
const root = new Context()
const tools = () => root.get('edsl_tools')

await check('公开名按优先级解析, 链高者在前; 标记是贡献者的作用域 (子 fiber 是 pet/0)', async () => {
  const fs = [P.tools_host, P.shell, P.shell_plus, P.pet].map((p) => root.plugin(toCordis(p)))
  await settle()
  assert.strictEqual(tools().resolve('ls', { public: true }).tag, 'shell-plus')
  assert.deepStrictEqual(tags(tools().chain('ls', { public: true })), ['shell-plus', 'shell'])
  assert.strictEqual(tools().resolve('pet-help', { public: true }).tag, 'pet/0')
  fs[2].dispose()
  await settle()
  assert.strictEqual(tools().resolve('ls', { public: true }).tag, 'shell')
  for (const f of fs) f.dispose()
  await settle()
})

await check('冲突是值; 私有名按标记隔离; 带 tag 的贡献在 Cordis 上同样被拒 (FAILED)', async () => {
  const h = root.plugin(toCordis(P.tools_host))
  const a = root.plugin(toCordis(contributor('a', [{ name: 'dup', public: true }, { name: 'state', v: 'a' }])))
  const b = root.plugin(toCordis(contributor('b', [{ name: 'dup', public: true }, { name: 'state', v: 'b' }])))
  const bad = root.plugin(toCordis(contributor('forger', [{ name: 'dup', public: true, tag: 'a' }])))
  await settle()
  assert.strictEqual(STATES[a.state], 'ACTIVE')
  assert.strictEqual(STATES[b.state], 'ACTIVE')
  assert.strictEqual(STATES[bad.state], 'FAILED')
  const r = tools().resolve('dup', { public: true })
  assert.strictEqual(r.kind, 'conflict')
  assert.deepStrictEqual(tags(r.parties), ['a', 'b'])
  assert.strictEqual(tools().resolve('state', { tag: 'a' }).value.v, 'a')
  assert.strictEqual(tools().resolve('state', { tag: 'b' }).value.v, 'b')
  for (const f of [bad, b, a, h]) f.dispose()
  await settle()
})

// ---- 公布 (docs/extensions/PUBLISH.md): 与 test/publish.js 相同的例子, 在真实的 Cordis 上
const plug = (name, fields, body) => ({ name, inject: [], local: [], optional: [], provide: [], body, ...fields })
const host = () => plug('H', { provide: ['tools'] }, function* () { yield I.provide('tools', {}) })
const entry = (name, more = {}) => ({ name, public: true, ...more })
const read = (name, tag = null) => { const r = tools().resolve(name, { public: true, tag }); return r.kind === 'one' ? r.tag : r.kind }
const names = (tag) => (contributions(root, 'tools', undefined, { tag }) ?? []).map((v) => v.name).sort().join()
const raw = () => tools().C.length // 不过滤的贡献数
// 每次通知时别人看到的
const watch = () => { const seen = []; const off = tools().onChange(() => seen.push(names())); return { seen, off } }

await check('加载中的贡献只有自己看得到, 提交时一起出现, 恰好通知一次; 失败的加载从来看不到, 也不通知', async () => {
  const h = root.plugin(toCordis(host()))
  await settle()
  const a = root.plugin(toCordis(contributor('a', [entry('x')])))
  await settle()
  const { seen, off } = watch()
  const during = []
  const look = (tag) => during.push([names(), names(tag), read('x'), read('x', tag), raw()])
  const b = root.plugin(toCordis(plug('b', { inject: ['tools'] }, function* () {
    yield I.put('tools', entry('y')); look('b')
    yield I.put('tools', entry('z', { when: 'y' })); look('b')
  })))
  await settle()
  assert.deepStrictEqual(during, [['x', 'x,y', 'a', 'a', 2], ['x', 'x,y,z', 'a', 'a', 3]])
  assert.deepStrictEqual(seen, ['x,y,z'])
  assert.strictEqual(read('z'), 'b')
  during.length = 0
  const bad = root.plugin(toCordis(plug('bad', { inject: ['tools'] }, function* () {
    yield I.put('tools', entry('x')); look('bad')
    yield I.fail('no')
  })))
  await settle()
  assert.strictEqual(STATES[bad.state], 'FAILED')
  assert.deepStrictEqual(during, [['x,y,z', 'x,x,y,z', 'a', 'conflict', 4]])
  assert.deepStrictEqual(seen, ['x,y,z'])
  assert.strictEqual(raw(), 3)
  off()
  b.dispose()
  await settle()
  assert.deepStrictEqual(seen, ['x,y,z']) // 撤掉监听以后不再通知
  for (const f of [bad, a, h]) f.dispose()
  await settle()
})

await check('离开 Active 时一起消失, 恰好通知一次, 那时一项也还没撤; 重载再通知两次', async () => {
  const h = root.plugin(toCordis(host()))
  await settle()
  const p = root.plugin(toCordis(plug('P', { inject: ['tools'], provide: ['b'] }, function* () {
    yield I.put('tools', entry('x')); yield I.put('tools', entry('y')); yield I.provide('b', {})
  })))
  const d = root.plugin(toCordis(plug('D', { inject: ['b'] }, function* () {})))
  await settle()
  const seen = []
  tools().onChange(() => seen.push([names(), raw()]))
  assert.strictEqual(names(), 'x,y')
  p.restart()
  await settle()
  assert.strictEqual(STATES[d.state], 'ACTIVE')
  assert.deepStrictEqual(seen, [['', 2], ['x,y', 2]])
  p.dispose()
  await settle()
  assert.deepStrictEqual(seen, [['', 2], ['x,y', 2], ['', 2]])
  assert.strictEqual(raw(), 0)
  // 绑定撤下时监听一并撤掉
  const b = tools()
  assert.ok(b.off)
  for (const f of [d, h]) f.dispose()
  await settle()
  assert.strictEqual(b.off, null)
})

await check('子 fiber 各自公布, 不等父 fiber', async () => {
  const h = root.plugin(toCordis(host()))
  await settle()
  const { seen } = watch()
  const child = contributor('C', [entry('x')])
  const q = root.plugin(toCordis(plug('Q', { inject: ['tools'] }, function* () { yield I.put('tools', entry('y')); yield I.spawn(child) })))
  await settle()
  assert.strictEqual(names(), 'x,y')
  assert.strictEqual(seen.length, 2)
  assert.strictEqual(seen[1], 'x,y')
  q.dispose()
  await settle()
  assert.strictEqual(seen.length, 4)
  assert.strictEqual(seen[3], '')
  h.dispose()
  await settle()
})

// freer 程序只在 fork 线上
if (LINE === 'fork') await check('停在 await 的程序还没走完: 核心的 fiber 已是 ACTIVE, 贡献仍看不到; 键来了走完才公布, 通知一次', async () => {
  const h = root.plugin(toCordis(host()))
  await settle()
  const { seen } = watch()
  const ops = [I.put('tools', entry('x')), I.await('k'), I.put('tools', entry('y'))]
  const node = (j) => (j === ops.length ? { done: true } : { op: ops[j], next: () => node(j + 1) })
  const w = root.plugin(toCordis(plug('W', { inject: ['tools'], optional: ['k'], freer: true, rewind: true }, () => node(0))))
  await settle()
  assert.strictEqual(STATES[w.state], 'ACTIVE')
  assert.deepStrictEqual([raw(), names(), names('W'), seen.length], [1, '', 'x', 0])
  const k = root.plugin(toCordis(plug('K', { provide: ['k'] }, function* () { yield I.provide('k', {}) })))
  await settle()
  assert.strictEqual(names(), 'x,y')
  assert.deepStrictEqual(seen, ['x,y'])
  for (const f of [w, k, h]) f.dispose()
  await settle()
})

// 回卷只在 fork 线上
if (LINE === 'fork') await check('依赖不再回来: 声明 rewind 的 fiber 留着贡献等, 但看不到, 与不声明时相同', async () => {
  const freer = (name, inject, ops, rewind) => {
    const node = (j) => (j === ops.length ? { done: true } : { op: ops[j], next: () => node(j + 1) })
    return plug(name, { inject, freer: true, rewind }, () => node(0))
  }
  const pa = () => plug('A', { provide: ['a'] }, function* () { yield I.provide('a', {}) })
  for (const rewind of [true, false]) {
    const h = root.plugin(toCordis(host()))
    let a = root.plugin(toCordis(pa()))
    await settle()
    const r = root.plugin(toCordis(freer('R', ['tools', 'a'], [I.put('tools', entry('x')), I.put('a', entry('y'))], rewind)))
    await settle()
    const { seen } = watch()
    assert.strictEqual(read('x'), 'R')
    a.dispose()
    await settle()
    assert.strictEqual(raw(), rewind ? 1 : 0)
    assert.strictEqual(read('x'), 'absent')
    assert.deepStrictEqual(seen, [''])
    a = root.plugin(toCordis(pa()))
    await settle()
    assert.strictEqual(read('x'), 'R')
    assert.deepStrictEqual(seen, ['', 'x'])
    for (const f of [r, a, h]) f.dispose()
    await settle()
  }
})

console.log(`${checks} checks passed`)
process.exit(0)
