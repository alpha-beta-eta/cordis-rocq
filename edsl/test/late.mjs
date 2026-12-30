// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/late.mjs edsl/out/racket/late.js
// 调用期读取 (#:late, edsl/PARTS.md 第 3 节) 在真实的 Cordis 上: racket/parts/late.rkt 的 caller, llm、commands、tools 是桩服务.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { FIBER_EVENT, dshRoot, gone, incarnations, stateName } from './gen.mjs'

const require = createRequire(import.meta.url)
const { I, toCordis, resources } = require('../runtime/cordis.js')
const { caller } = require(path.resolve(process.argv[2]))
const { log } = require('../payload/late.cjs')

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }
const settle = async () => { for (let i = 0; i < 60; i++) await new Promise((r) => setImmediate(r)) }
class Llm { #n; constructor(n) { this.#n = n } who() { return this.#n } } // 私有字段: 转发时 this 必须是服务本身
const stub = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })
const config = { name: 'config-host', inject: [], local: [], optional: [], provide: ['config'], exports: { config: 0 },
  * body() { yield I.provide('config', {}) } }

function host() {
  log.length = 0
  const root = dshRoot(), fibers = new Set(), tools = new Map()
  root.on(FIBER_EVENT, (f) => fibers.add(f))
  const inc = incarnations(root)
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && !gone(f)).at(-1)
  root.plugin(toCordis(config))
  return { root, tools, state: (n) => stateName(named(n), n), inc: (n) => inc(named(n)),
    addTools: () => root.plugin(stub('tools', { register(d) { tools.set(d.name, d); return () => tools.delete(d.name) } })),
    addLlm: (n) => root.plugin(stub('llm', new Llm(n))) }
}
const last = (n) => log.filter((r) => r.name === n).at(-1)

for (const early of [true, false]) {
  await check(`llm ${early ? '先' : '后'}到: 加载期间取不到, 装好以后取得到`, async () => {
    const h = host()
    if (early) h.addLlm('a')
    h.addTools()
    await settle()
    h.root.plugin(toCordis(caller))
    await settle()
    if (!early) {
      for (const n of ['caller', 'caller/tool', 'caller/own']) assert.strictEqual(h.state(n), 'ACTIVE', n)
      assert.strictEqual(h.state('caller/late-llm'), 'PENDING')
      assert.strictEqual(h.tools.get('t').execute(), undefined)
      h.addLlm('a')
      await settle()
    }
    assert.deepStrictEqual(log.map((r) => r.name).sort(), ['outer', 'own', 'tool'])
    for (const r of log) { assert.strictEqual(r.atAcquire, undefined, r.name); assert.strictEqual(r.refs.llm.get().who(), 'a', r.name) }
    assert.strictEqual(h.tools.get('t').execute().who(), 'a')
    assert.strictEqual(last('outer').refs.llm.forward().who(), 'a')
    assert.strictEqual(last('outer').refs.commands[0].get(), undefined, 'commands 不在, 不影响别的')
  })
}

await check('llm 换实例、消失: 只有放服务的子 fiber 动, 引用跟着换; 卸载后取不到, 没有泄漏', async () => {
  const h = host()
  h.addTools()
  let llm = h.addLlm('a')
  const c = h.root.plugin(toCordis(caller))
  await settle()
  const still = ['caller', 'caller/tool', 'caller/own'], before = still.map(h.inc)
  const ref = last('outer').refs.llm, fwd = ref.forward()
  llm.dispose()
  await settle()
  assert.strictEqual(ref.get(), undefined)
  assert.throws(() => fwd.who(), /unavailable/)
  assert.strictEqual(h.state('caller/late-llm'), 'PENDING')
  llm = h.addLlm('b')
  await settle()
  assert.strictEqual(fwd.who(), 'b')
  assert.deepStrictEqual(still.map(h.inc), before)
  assert.strictEqual(log.length, 3)
  c.dispose()
  await settle()
  assert.strictEqual(ref.get(), undefined)
  for (const r of log) { assert.strictEqual(r.live, false); assert.strictEqual(r.atRelease, undefined, r.name) }
  assert.strictEqual(resources.leaked.length, 0)
  assert.strictEqual(h.tools.size, 0)
})

await check('块捕获的引用归块: 外层早已 Active, tools 回来时块重新加载, acquire 仍取不到', async () => {
  const h = host()
  let tools = h.addTools()
  h.addLlm('a')
  h.root.plugin(toCordis(caller))
  await settle()
  const outer = h.inc('caller')
  tools.dispose()
  await settle()
  assert.strictEqual(h.state('caller/tool'), 'PENDING')
  h.addTools()
  await settle()
  assert.strictEqual(log.filter((r) => r.name === 'tool').length, 2)
  assert.strictEqual(last('tool').atAcquire, undefined)
  assert.strictEqual(h.tools.get('t').execute().who(), 'a')
  assert.strictEqual(h.inc('caller'), outer)
})

console.log(`${checks} checks passed`)
process.exit(0)
