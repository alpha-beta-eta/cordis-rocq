// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/keys.mjs edsl/out/racket/examples.js
// 键卫生经适配层在真实的 Cordis 上 (docs/EDSL.md 10.18): 私有名按实例区分, 私有依赖由祖先满足, 父 fiber 等子 fiber.
// 导出名多个提供者 (K4) 经每个导出名的选择器与别名 fiber 实现 (runtime/cordis.js).

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, contributions, conflicts } = require('../runtime/cordis.js')
const { I } = require('../runtime/rt.js')
const P = require(path.resolve(process.argv[2]))

const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 50; i++) await turn() }

let checks = 0
async function check(name, f) { await f(); checks++; console.log(`ok - ${name}`) }
const root = new Context()

await check('私有名按实例区分: 两个 vault 实例各有各的 secret, 各自的 reader 只往自己的 secret 里写', async () => {
  const v1 = root.plugin(toCordis(P.vault, { instance: 'v1' }))
  const v2 = root.plugin(toCordis(P.vault, { instance: 'v2' }))
  await settle()
  assert.strictEqual(STATES[v1.state], 'ACTIVE')
  assert.strictEqual(STATES[v2.state], 'ACTIVE')
  assert.deepStrictEqual(contributions(root, 'secret', 'v1'), [{ reader: 'vault' }])
  assert.deepStrictEqual(contributions(root, 'secret', 'v2'), [{ reader: 'vault' }])
  assert.strictEqual(contributions(root, 'secret'), null) // 没有导出, 导出名空间里没有它
  v1.dispose(); v2.dispose()
  await settle()
})

await check('私有依赖只能由祖先满足: vault-reader 单独装上时停在 PENDING', async () => {
  const v = root.plugin(toCordis(P.vault, { instance: 'v3' }))
  const r = root.plugin(toCordis(P.vault_reader))
  await settle()
  assert.strictEqual(STATES[r.state], 'PENDING')
  r.dispose(); v.dispose()
  await settle()
})

await check('父 fiber 卸载时, 私有服务撤销之前 reader 已经退出 (差异 e: 私有依赖是真依赖)', async () => {
  let reader = null
  const offP = root.on('internal/plugin', (fiber) => { if (fiber.name === 'vault-reader') reader ??= fiber })
  const v = root.plugin(toCordis(P.vault, { instance: 'v4' }))
  await settle()
  offP()
  assert.ok(reader && STATES[reader.state] === 'ACTIVE')
  // 私有服务被撤掉的那一刻, reader 应当已经退出 (Cordis 卸载提供者前等依赖者, 私有依赖在依赖者集合里)
  let readerAtWithdraw = null
  const offS = root.on('internal/service', () => {
    if (readerAtWithdraw === null && contributions(root, 'secret', 'v4') === null) readerAtWithdraw = STATES[reader.state]
  })
  v.dispose()
  await settle()
  offS()
  assert.strictEqual(contributions(root, 'secret', 'v4'), null)
  assert.ok(readerAtWithdraw === 'DISPOSED' || reader.uid === null, `reader was ${readerAtWithdraw} when secret was withdrawn`)
})

const names = (cs) => (cs ?? []).map((c) => c.name)

await check('导出名按优先级选 (K4): tools-mirror (优先级 1) 出现后两个导出者都 ACTIVE, 依赖者改绑到它; 它离开后改回', async () => {
  const h = root.plugin(toCordis(P.tools_host))
  const sh = root.plugin(toCordis(P.shell))
  await settle()
  assert.deepStrictEqual(names(contributions(root, 'tools')), ['ls', 'cat'])
  const mir = root.plugin(toCordis(P.tools_mirror))
  await settle()
  assert.strictEqual(STATES[h.state], 'ACTIVE')
  assert.strictEqual(STATES[mir.state], 'ACTIVE')
  assert.strictEqual(STATES[sh.state], 'ACTIVE')
  assert.deepStrictEqual(names(contributions(root, 'tools', 'tools-mirror')), ['ls', 'cat'])
  assert.deepStrictEqual(names(contributions(root, 'tools', 'tools-host')), [])
  assert.deepStrictEqual(names(contributions(root, 'tools')), ['ls', 'cat']) // 导出名的解析就是 mirror
  mir.dispose()
  await settle()
  assert.deepStrictEqual(names(contributions(root, 'tools', 'tools-host')), ['ls', 'cat'])
  sh.dispose(); h.dispose()
  await settle()
})

await check('导出名并列是值, 不是失败 (K4): 两个同优先级的导出者都 ACTIVE, 依赖者停在 PENDING, conflicts 报告; 一方离开即解析', async () => {
  const other = { name: 'tools-other', inject: [], local: [], optional: [], provide: ['tools'], exports: { tools: 0 },
    *body() { yield I.provide('tools', { kind: 'other' }) } }
  const h = root.plugin(toCordis(P.tools_host))
  const o = root.plugin(toCordis(other))
  const sh = root.plugin(toCordis(P.shell))
  await settle()
  assert.strictEqual(STATES[h.state], 'ACTIVE')
  assert.strictEqual(STATES[o.state], 'ACTIVE')
  assert.strictEqual(STATES[sh.state], 'PENDING')
  assert.deepStrictEqual(conflicts(root), ['tools'])
  o.dispose()
  await settle()
  assert.strictEqual(STATES[sh.state], 'ACTIVE')
  assert.deepStrictEqual(conflicts(root), [])
  sh.dispose(); h.dispose()
  await settle()
})

await check('守卫顺着选择器链: 胜出者卸载时, 它的服务撤掉之前依赖者已经退出', async () => {
  const h = root.plugin(toCordis(P.tools_host))
  const sh = root.plugin(toCordis(P.shell))
  await settle()
  let shellAtWithdraw = null
  const off = root.on('internal/service', () => {
    if (shellAtWithdraw === null && contributions(root, 'tools', 'tools-host') === null) shellAtWithdraw = STATES[sh.state]
  })
  h.dispose()
  await settle()
  off()
  assert.ok(shellAtWithdraw !== null && shellAtWithdraw !== 'ACTIVE', `shell was ${shellAtWithdraw} when tools-host withdrew tools`)
  assert.strictEqual(STATES[sh.state], 'PENDING')
  sh.dispose()
  await settle()
})

await check('子 fiber 与父 fiber 拿到同一个选择: pet 与 pet-helper 跟着更好的导出者一起改绑', async () => {
  const h = root.plugin(toCordis(P.tools_host))
  const pet = root.plugin(toCordis(P.pet))
  await settle()
  assert.ok(names(contributions(root, 'tools', 'tools-host')).includes('pet-help'))
  const mir = root.plugin(toCordis(P.tools_mirror))
  await settle()
  assert.ok(names(contributions(root, 'tools', 'tools-mirror')).includes('pet-help'))
  assert.ok(!names(contributions(root, 'tools', 'tools-host')).includes('pet-help'))
  mir.dispose(); pet.dispose(); h.dispose()
  await settle()
})

console.log(`${checks} checks passed`)
process.exit(0)
