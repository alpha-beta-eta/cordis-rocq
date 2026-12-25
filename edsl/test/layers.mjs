// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/layers.mjs edsl/out/racket/layers.js
// 分层 (docs/extensions/LAYERS.md, stage L2) 经适配层在真实的 Cordis 上: 层目标是环境端口 (不进 inject), put 往所有者
// (runtime/layers.js, 与 rt.js 共用) 加一层, 撤销即删这一层. Cordis 卸载 fiber 时并发执行 disposer (差异 e),
// 适配层的撤销栈仍按 LIFO; 层的实际值只取决于存活的层, 与 Cordis 的调度无关.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { Context } from '@deepseek-ai/cordis'

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { I } = require('../runtime/rt.js')
const layers = require('../runtime/layers.js')
const P = require(path.resolve(process.argv[2]))
const { state } = require('../runtime/lab.js')
const original = state.greet
const originalMix = state.mix

import { STATES, FIBER_EVENT, gone, failure } from './gen.mjs' // 按代际的状态名与写法 (edsl/FREER.md 第 29 节)
const turn = () => new Promise((r) => setImmediate(r))
const settle = async () => { for (let i = 0; i < 50; i++) await turn() }
const prog = (name, fields, body) => ({ name, host: 'lab', inject: [], local: [], optional: [], provide: [], exports: {}, ...fields, body })

let checks = 0
async function check(name, f) {
  await f()
  assert.strictEqual(state.knob, 'base', `${name}: knob left at ${state.knob}`)
  assert.strictEqual(state.greet, original, `${name}: greet still wrapped`)
  assert.strictEqual(state.mix, originalMix, `${name}: mix still combined`)
  checks++
  console.log(`ok - ${name}`)
}
const root = new Context()

await check('值层与包装层: 层目标不是服务, 插件不等它就 ACTIVE; 冲突用 base, 优先级高者胜出; 链按全序', async () => {
  const fs = [P.layer_b, P.layer_twice, P.layer_a].map((p) => root.plugin(toCordis(p)))
  await settle()
  for (const f of fs) assert.strictEqual(STATES[f.state], 'ACTIVE')
  assert.strictEqual(state.knob, 'base')
  assert.deepStrictEqual(layers.layerState('lab', 'knob').parties.map((p) => p.tag), ['layer-a', 'layer-b'])
  assert.strictEqual(state.greet('x'), 'A(B(T1(T2(hello x))))')
  const hi = root.plugin(toCordis(P.layer_hi))
  await settle()
  assert.strictEqual(state.knob, 'c')
  assert.strictEqual(state.greet('x'), 'H(A(B(T1(T2(hello x)))))')
  for (const f of [...fs, hi]) f.dispose()
  await settle()
})

await check('layer_vs_store 在 Cordis 上: A 设、B 设、先卸载 A, 剩下 B 的值', async () => {
  const a = root.plugin(toCordis(P.layer_a))
  await settle()
  const hi = root.plugin(toCordis(P.layer_hi))
  await settle()
  a.dispose()
  await settle()
  assert.strictEqual(state.knob, 'c')
  assert.strictEqual(state.greet('x'), 'H(hello x)')
  hi.dispose()
  await settle()
})

await check('合流: 随机安装次序、随机让出事件循环、随机卸载, 终态只取决于存活的插件', async () => {
  const ps = [P.layer_a, P.layer_b, P.layer_a2, P.layer_hi, P.layer_twice, P.layer_c]
  const seen = new Map()
  for (let seed = 1; seed <= 40; seed++) {
    let r = seed
    const rnd = () => { r = (r * 1103515245 + 12345) & 0x7fffffff; return r / 0x80000000 }
    const order = [...ps].sort(() => rnd() - 0.5)
    const fs = new Map()
    for (const p of order) {
      fs.set(p.name, root.plugin(toCordis(p)))
      for (let k = Math.floor(rnd() * 3); k > 0; k--) await turn()
    }
    const gone = order.filter(() => rnd() < 0.4)
    for (const p of gone) { fs.get(p.name).dispose(); for (let k = Math.floor(rnd() * 3); k > 0; k--) await turn() }
    await settle()
    const live = ps.filter((p) => !gone.includes(p)).map((p) => p.name).sort().join(',')
    const out = JSON.stringify([state.knob, state.greet('x')])
    if (seen.has(live)) assert.strictEqual(out, seen.get(live), `live ${live}`)
    else seen.set(live, out)
    for (const f of fs.values()) f.dispose()
    await settle()
  }
})

await check('被拒的 put 让插件 FAILED, 已加的层随撤销栈撤掉; 别人的层不受影响', async () => {
  const c = root.plugin(toCordis(P.layer_c))
  const bad = root.plugin(toCordis(prog('bad', { inject: ['greet', 'knob'] }, function* () {
    yield I.put('greet', { wrap: (n, x) => `Z(${n(x)})` })
    yield I.put('knob', { set: 'z' })
  })))
  await settle()
  assert.strictEqual(STATES[bad.state], 'FAILED')
  assert.strictEqual(STATES[c.state], 'ACTIVE')
  assert.strictEqual(state.knob, 'c')
  assert.strictEqual(state.greet('x'), 'hello x')
  bad.dispose(); c.dispose()
  await settle()
})

await check('漂移: 外人写过目标, 所有者不覆盖, 卸载时也不写回', async () => {
  const a = root.plugin(toCordis(P.layer_a))
  await settle()
  state.knob = 'outsider'
  const c = root.plugin(toCordis(P.layer_hi))
  await settle()
  assert.strictEqual(state.knob, 'outsider')
  assert.ok(layers.layerState('lab', 'knob').drift.length >= 1)
  a.dispose(); c.dispose()
  await settle()
  assert.strictEqual(state.knob, 'outsider')
  state.knob = 'base'
})

await check('组合层 (LAYERS.md 2.3) 在 Cordis 上: 改参数与改结果按全序, 认领的冲突调基函数, 观察不改结果', async () => {
  const a = root.plugin(toCordis(P.mix_a))
  const b = root.plugin(toCordis(P.mix_b))
  const o = root.plugin(toCordis(P.mix_o))
  await settle()
  for (const f of [a, b, o]) assert.strictEqual(STATES[f.state], 'ACTIVE')
  assert.deepStrictEqual(state.mix('x'), ['A', 'base', 'x', 'A'])
  assert.deepStrictEqual(state.mix('B'), ['A', 'B!', 'B', 'A'])
  const b2 = root.plugin(toCordis(P.mix_b2))
  await settle()
  assert.deepStrictEqual(state.mix('B'), ['A', 'base', 'B', 'A'])
  b.dispose()
  await settle()
  assert.deepStrictEqual(state.mix('B'), ['A', 'B2!', 'B', 'A'])
  for (const f of [a, b2, o]) f.dispose()
  await settle()
})

await check('对象目标 (LAYERS.md 2.5) 在 Cordis 上: 一次 put 落到两个成员上, 卸载时一起撤掉', async () => {
  const a = root.plugin(toCordis(P.layer_a))
  const o = root.plugin(toCordis(P.layer_obj))
  await settle()
  assert.strictEqual(state.greet('x'), 'J(A(hello x))')
  assert.deepStrictEqual(state.mix('x'), ['J', 'base', 'x'])
  o.dispose()
  await settle()
  assert.strictEqual(state.greet('x'), 'A(hello x)')
  assert.deepStrictEqual(state.mix('x'), ['base', 'x'])
  a.dispose()
  await settle()
})

console.log(`${checks} checks passed`)
process.exit(0)
