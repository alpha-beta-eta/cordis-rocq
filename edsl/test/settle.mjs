// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/settle.mjs
// 被放弃的加载收尾 (edsl/FREER.md 35): 异步获取回来以后、提交之前 fiber 被处置, 获取的资源也要在卸载时释放。
// 回来以后隔 k 个微任务再处置, k 从 0 扫到 K (默认 60, 不小于 explore.mjs 量出的窗口), 把"回来"与"提交"之间的每个位置都试一遍。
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
const K = Number(process.env.K ?? 60)

// 一个依赖者, 程序是 steps 个异步获取 (资源 1, 2, ...)
const acquirer = (mod, freer, steps) => {
  const node = (ops) => (ops.length === 0 ? { done: true } : { op: ops[0], next: () => node(ops.slice(1)) })
  const ops = () => Array.from({ length: steps }, (_, i) => I.resource(mod, [i + 1, true]))
  return { name: freer ? 'acquirer-freer' : 'acquirer', inject: [], local: [], optional: [], provide: [], exports: {},
    ...(freer ? { freer: true, body: () => node(ops()) } : { body: function* () { for (const o of ops()) yield o } }) }
}

// 跑一次: 第一个获取回来以后隔 k 个微任务处置。交回 { landed, held }: 获取有没有真的发生, 最后还占着几份。
// 两步时, 处置可能落在第二个获取已经发出、还没落地的时候 (适配层原先在这里漏, FREER.md 36)
async function once(k, freer, steps) {
  const root = new Context()
  let live = 0, landed = false, fiber = null
  const mod = {
    acquire: (v, async) => new Promise((resolve) => setImmediate(() => {
      live++; landed = true
      resolve({ v })
      if (v !== 1) return
      let q = Promise.resolve()
      for (let i = 0; i < k; i++) q = q.then(() => {})
      q.then(() => fiber.dispose())
    })),
    release: () => { live-- },
  }
  fiber = root.plugin(toCordis(acquirer(mod, freer, steps)))
  await sleep(50)
  return { landed, held: live }
}

let checks = 0
for (const [freer, steps] of LINE === 'fork' ? [[false, 1], [true, 1], [false, 2], [true, 2]] : [[false, 1], [false, 2]]) {
  const leaks = []
  for (let k = 0; k <= K; k++) {
    const { landed, held } = await once(k, freer, steps)
    assert.ok(landed, `k=${k}: 获取没有发生`)
    if (held !== 0) leaks.push({ k, held })
  }
  assert.deepStrictEqual(leaks, [], `获取回来以后、提交之前处置, 有的 k 在卸载后还占着: ${JSON.stringify(leaks)}`)
  checks++
  console.log(`ok - ${steps} 步获取, 第一个回来以后隔 0..${K} 个微任务处置, 卸载后都释放了${freer ? ' (freer 程序)' : ''}`)
}
console.log(`${checks} checks passed`)
process.exit(0)
