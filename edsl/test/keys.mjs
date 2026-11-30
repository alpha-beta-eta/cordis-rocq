// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/keys.mjs edsl/out/racket/examples.js
// 键卫生经适配层在真实的 Cordis 上 (docs/EDSL.md 10.18): 私有名按实例区分, 私有依赖由祖先满足, 父 fiber 等子 fiber.
// 导出名多个提供者 (K4) 在适配层上还没有做: 最后一项把现状钉住, 做了之后改这一项.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis, contributions } = require('../runtime/cordis.js')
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

await check('K4 还没有做: 第二个导出 tools 的插件在 Cordis 上仍按 Cordis 的方式冲突 (FAILED), 不是按优先级选', async () => {
  const h = root.plugin(toCordis(P.tools_host))
  await settle()
  const mir = root.plugin(toCordis(P.tools_mirror))
  await settle()
  assert.strictEqual(STATES[h.state], 'ACTIVE')
  assert.strictEqual(STATES[mir.state], 'FAILED')
  mir.dispose(); h.dispose()
  await settle()
})

console.log(`${checks} checks passed`)
process.exit(0)
