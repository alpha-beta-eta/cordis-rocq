// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/emit.mjs
// 发出事件经适配层放到真实的 Cordis 上 (edsl/EDSL.md 第 18 节):
// - 链: 宿主发出 a, R1 的反应发出 b (Cordis 的 ctx.emit), R2 的反应收到;
// - 只投递给 Active: 反应者 R 进入 UNLOADING 以后收不到, 即使撤销栈还没走到这条登记 (依赖者 E 卸载慢, Cordis 先等它);
// - 离开 Active 即作废在途事件: R 收到事件、处理器子 fiber 还没开始时重启 R, 处理器一条指令也不执行.
//   对照 (useVoidOnLeave(false)): 处理器在 R 等 E 卸载的这段时间里照样执行 (PROPERTIES.md 3.8 节 E6 的 late_processing).

import { createRequire } from 'node:module'
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'
import { STATES } from './gen.mjs'

const require = createRequire(import.meta.url)
const { I, toCordis, useKeys, useVoidOnLeave, svc } = require('../runtime/cordis.js')

const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}
const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const plug = (name, { inject = [], provide = [], body } = {}) => ({ name, inject, local: [], optional: [], provide, body })

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }
const offKeys = useKeys('core')

await check('链: 宿主发出 a, R1 的反应发出 b, R2 的反应收到一次', async () => {
  const got = []
  const R1 = plug('R1', { body: function* () { yield I.on('a', function* (x) { yield I.emit('b', { from: x.n }) }) } })
  const R2 = plug('R2', { body: function* () { yield I.on('b', function* (x) { got.push(x) }) } })
  const root = new Context()
  root.on('internal/error', () => {})
  root.plugin(toCordis(R1)); root.plugin(toCordis(R2))
  await sleep(30)
  root.emit('a', { n: 7 })
  await sleep(60)
  assert.deepStrictEqual(got.map((x) => x.from), [7])
  assert.ok(Object.isFrozen(got[0]))
})

// R 提供 r 并挂 ev 的处理器; E (不是 EDSL 插件) 依赖 r, 卸载要 80ms: R 重启后 Cordis 先等 E 卸载完, 才跑 R 的撤销栈
function scene() {
  const runs = []
  const R = plug('R', { provide: ['r'], body: function* () { yield I.provide('r', {}); yield I.on('ev', function* (x) { runs.push(x) }) } })
  const E = { name: 'E', inject: [svc('r')], apply(ctx) { ctx.effect(() => async () => { await sleep(80) }) } }
  const root = new Context()
  root.on('internal/error', () => {})
  const fr = root.plugin(toCordis(R)); root.plugin(E)
  return { root, fr, runs }
}

await check('只投递给 Active: R 在卸载 (撤销栈还没开始) 时收不到', async () => {
  const { root, fr, runs } = scene()
  await sleep(30)
  fr.restart()
  await sleep(10)
  assert.strictEqual(STATES[fr.fiber?.state ?? fr.state], 'UNLOADING', 'R 在 UNLOADING, 等 E 卸载')
  root.emit('ev', 1)
  await sleep(200)
  assert.deepStrictEqual(runs, [])
})

for (const voiding of [false, true]) {
  await check(`在途事件: R 收到事件后立即重启 (${voiding ? '作废' : '对照: 不作废'})`, async () => {
    const off = useVoidOnLeave(voiding)
    const { root, fr, runs } = scene()
    await sleep(30)
    root.emit('ev', 2)   // 处理器子 fiber 已挂上, 程序还没开始
    fr.restart()
    await sleep(200)
    off()
    out(`  处理器执行了 ${runs.length} 次`)
    assert.strictEqual(runs.length, voiding ? 0 : 1)
  })
}

offKeys()
out(`emit (real Cordis): ${checks} checks pass`)
