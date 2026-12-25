// 用法 (WSL, 仓库根目录下): [CORDIS_ENTRY=<某份 Cordis 的 src/index.ts>] EXPECT=<包名@版本> node --no-warnings --import ./edsl/register.mjs edsl/test/versions.mjs
// 严格区分 Cordis 的版本与代际 (edsl/FREER.md 第 28 节): 在加载钩子选的那份 Cordis 上检查
//   - edsl/register.mjs 记下的身份就是 EXPECT, 实物的代际与版本表里写的相同, 而且只有一条探针成立;
//   - 适配层支持的版本: toCordis 能用, 一个插件加载到 ACTIVE; 不支持的: toCordis 抛错, 写明缺什么;
//   - 冒名: 拿这份 Cordis 的 Fiber 自称别的认得的版本, 一律因代际对不上被拒; 自称不认得的版本被拒;
//   - 混用: 适配层认的是这份, 交给它另一个类的 fiber 被拒。

import { createRequire } from 'node:module'
import assert from 'node:assert'

const require = createRequire(import.meta.url)
const versions = require('../runtime/cordis-versions.js')
const A = require('../runtime/cordis.js')
const id = globalThis[Symbol.for('cordis-edsl.cordis')]
const Cordis = await import('@deepseek-ai/cordis')

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }

const key = versions.keyOf(id)
const v = versions.VERSIONS[key]
console.log(`# ${key}: ${id.source}`)

await check(`身份是 ${process.env.EXPECT}`, () => assert.strictEqual(key, process.env.EXPECT))
await check(`版本表认得它, 实物是 ${v?.generation} 一代, 只有一条探针成立`, () => {
  assert.ok(v, `不在版本表里: ${key}`)
  const hits = Object.keys(versions.GENERATIONS).filter((g) => versions.GENERATIONS[g].probe(Cordis.Fiber.prototype))
  assert.deepStrictEqual(hits, [v.generation])
})
await check('按入口 require 到的与 import 到的是同一个模块实例', () => assert.strictEqual(require(id.entry).Fiber, Cordis.Fiber))

const plugin = { name: 'p', inject: [], optional: [], provide: ['k'], *body() { yield A.I.provide('k', { n: 1 }) } }
if (v.adapter) {
  await check('适配层支持: 插件加载到 ACTIVE', async () => {
    const root = new Cordis.Context()
    const f = root.plugin(A.toCordis(plugin))
    for (let i = 0; i < 50; i++) await new Promise((r) => setImmediate(r))
    assert.notStrictEqual(A.contributions(root, 'k'), null)
    assert.strictEqual(A.cordisProfile().key, key)
    void f
  })
} else {
  await check('适配层不支持: toCordis 抛错并写明原因', () => {
    assert.throws(() => A.toCordis(plugin), (e) => e.message.includes(`不支持 ${key}`) && e.message.includes(v.why))
  })
}

// 同一代的别的版本 (如 fork 的 .6 与 .7) 探针分不开: 自称不支持的那个, 按不支持被拒; 自称支持的那个分不出来, 不查
await check('冒名: 自称别的认得的版本, 因代际对不上被拒 (同一代的, 因不支持被拒)', () => {
  for (const other of Object.keys(versions.VERSIONS)) {
    if (other === key) continue
    const at = other.lastIndexOf('@')
    const fake = { name: other.slice(0, at), version: other.slice(at + 1), Fiber: Cordis.Fiber }
    const o = versions.VERSIONS[other]
    if (o.generation !== v.generation) assert.throws(() => A.useCordis(fake), /实物却是/, other)
    else if (!o.adapter) assert.throws(() => A.useCordis(fake), /不支持/, other)
  }
})
await check('自称不认得的版本被拒', () => {
  assert.throws(() => A.useCordis({ name: id.name, version: '9.9.9', Fiber: Cordis.Fiber }), /不认得/)
})
if (v.adapter) {
  await check('混用: 另一个类的 fiber 被拒', () => {
    A.useCordis({ name: id.name, version: id.version, Fiber: Cordis.Fiber })
    class Other {}
    const apply = A.toCordis(plugin).apply
    assert.throws(() => apply({ fiber: new Other() }, {}), /混用了两份 Cordis/)
  })
}
console.log(`${checks} checks passed`)
