// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/settle.mjs
// 被放弃的加载收尾 (edsl/FREER.md 35): 异步获取回来以后、提交之前 fiber 被处置, 获取的资源也要在卸载时释放。
// 回来以后隔 k 个微任务再处置, k 从 0 扫到 K, 把"回来"与"提交"之间的每个位置都试一遍。
// fork.7 的适配层 (补偿, 34.8) 在这里漏: 获取交给程序、记进这次加载的 pending, 加载被放弃, 提交的效应不再登记,
// 只有下一次加载开始时才释放, 被处置的 fiber 没有下一次 (errors/theories/Compensation.v 的 orphan_outlives)。

import assert from 'node:assert'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'
import { LINE } from './gen.mjs'

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { I } = require('../runtime/rt.js')
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const K = Number(process.env.K ?? 16)

// 一个依赖者, 程序只有一步: 异步获取资源 1
const acquirer = (mod, freer) => {
  const node = (ops) => (ops.length === 0 ? { done: true } : { op: ops[0], next: () => node(ops.slice(1)) })
  return { name: freer ? 'acquirer-freer' : 'acquirer', inject: [], local: [], optional: [], provide: [], exports: {},
    ...(freer ? { freer: true, body: () => node([I.resource(mod, [1, true])]) } : { body: function* () { yield I.resource(mod, [1, true]) } }) }
}

// 跑一次: 获取回来以后隔 k 个微任务处置。交回 { landed, held }: 获取有没有真的发生, 最后还占着几份
async function once(k, freer) {
  const root = new Context()
  let live = 0, landed = false, fiber = null
  const mod = {
    acquire: (v, async) => new Promise((resolve) => setImmediate(() => {
      live++; landed = true
      resolve({ v })
      let q = Promise.resolve()
      for (let i = 0; i < k; i++) q = q.then(() => {})
      q.then(() => fiber.dispose())
    })),
    release: () => { live-- },
  }
  fiber = root.plugin(toCordis(acquirer(mod, freer)))
  await sleep(50)
  return { landed, held: live }
}

let checks = 0
for (const freer of LINE === 'fork' ? [false, true] : [false]) {
  const leaks = []
  for (let k = 0; k <= K; k++) {
    const { landed, held } = await once(k, freer)
    assert.ok(landed, `k=${k}: 获取没有发生`)
    if (held !== 0) leaks.push({ k, held })
  }
  assert.deepStrictEqual(leaks, [], `获取回来以后、提交之前处置, 有的 k 在卸载后还占着: ${JSON.stringify(leaks)}`)
  checks++
  console.log(`ok - 获取回来以后隔 0..${K} 个微任务处置, 卸载后都释放了${freer ? ' (freer 程序)' : ''}`)
}
console.log(`${checks} checks passed`)
process.exit(0)
