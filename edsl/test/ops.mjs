// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./checker/register.mjs edsl/test/ops.mjs
// dsh-ops 0.5.5 宿主半侧的 EDSL 改写 (edsl/racket/dsh.rkt 生成, edsl/dsh/ops 装) 在真实的 Cordis 上, 宿主服务是桩.
// 真实的 dsh-ops 要宿主的内部模块 (@deepseek-ai/dsh-scope、dsh-app-boot), 桩上跑不起来; 这里的"原插件"是
// fixtures/ops-shape.mjs, 与 dsh-ops 0.5.5 同形 (同样的子插件、inject 回调、监听器、段、provide、typert、预设、
// agent.ctx.plugin), 所以检查的是程序与引擎; 与真实插件的对照在真实宿主上 (checker/real/run-ops.sh).
// 检查: 装上 (十一个子 fiber、7 个段带实例序号、监听器、一个 tools/change、服务 opsSettings、typert、异步的预设);
// 读到的服务都声明了; 模式表的总线; tools/change 把同一个 args 数组交给两个回调; 每个 agent 只由它的预设对应的模式挂
// 子 fiber (外层 each agent 的判断, docs/EDSL.md 10.49), 换预设即换模式, 没有预设登记处时没有预设的 agent 归 standard;
// agent 的子 fiber 随 agent 结束与插件卸载而撤; 一个服务换实例只重载依赖它的子 fiber; 段名被占时只有那个子 fiber
// FAILED, 换实例后恢复; 卸载无残留; 再装.

import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'

const here = path.dirname(fileURLToPath(import.meta.url))
process.env.OPS_ORIG = path.join(here, 'fixtures', 'ops-shape.mjs')
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const { edsl_ops } = require('../out/racket/dsh.js')
const engine = require('../dsh/ops/engine.cjs')
const { probe } = await import('./fixtures/ops-shape.mjs')
const { host, base } = await import('./fixtures/ops-host.mjs')

const CHILDREN = ['preset', 'settings', 'minimal', 'standard', 'standard-discovery', 'standard-replace', 'ptc', 'ops-ptc',
  'cordis', 'cordis-discovery', 'cordis-replace'].map((n) => `edsl-ops-${n}`)
const T4_CHILDREN = CHILDREN.filter((n) => !/preset|settings|replace/.test(n))
const SECTIONS = ['dsh-ops:discovery-tools', 'dsh-ops:discovery-tools:2', 'dsh-ops:discovery-tools:3',
  'dsh-ops:repository-tooling:mode-cordis', 'dsh-ops:repository-tooling:mode-ptc', 'dsh-ops:repository-tooling:mode-ptc:2',
  'dsh-ops:repository-tooling:mode-standard']
// agent/created 比原插件多一个: 外层 each agent 靠它得知新的 agent (每个 agent 的成员另听它会话的 session/event)
const COUNTS = { 'agent/created': 10, 'agent/disposed': 9, 'session/disposed': 7, 'session/event': 16, 'system-prompt/assemble': 7, 'system-prompt/change': 2 }

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
let c = h.root.plugin(toCordis(edsl_ops))
await h.settle()
await new Promise((r) => setTimeout(r, 20)) // 预设在 inject 回调结束之后异步登记
const installed = () => {
  assert.strictEqual(h.state('edsl-ops'), 'ACTIVE')
  for (const n of CHILDREN) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.deepStrictEqual([...h.sections.keys()].map(base).sort(), SECTIONS.map(base).sort())
  for (const [ev, n] of Object.entries(COUNTS)) assert.strictEqual(h.listeners(ev), n, ev)
  assert.strictEqual(h.listeners('tools/change'), 1)
  assert.strictEqual(h.listeners('internal/dispatch'), 0)
  assert.strictEqual(h.root.get('opsSettings')?.kind, 'ops-settings')
  assert.deepStrictEqual([...h.typerts.keys()], ['dsh-ops/host'])
  assert.deepStrictEqual([...h.presets.keys()], ['ops-ptc'])
}

await check('装上: 外层与十一个子 fiber ACTIVE; 7 个段 (族名加实例序号), 监听器, 一个 tools/change, opsSettings, typert, 预设', () => {
  installed()
  assert.deepStrictEqual([...h.sections.keys()].sort(), SECTIONS)
})

await check('读到的服务都声明了 (门在 consumer 的 ctx 上读 agentPresets、sessionProjections); 没有越出的登记', async () => {
  const a = await h.createAgent('a0')
  assert.deepStrictEqual([...probe.gateReads].sort(), ['agentPresets', 'sessionProjections'])
  await a.end()
  assert.deepStrictEqual(engine.undeclared(), [])
  assert.deepStrictEqual(engine.stray(), [])
})

await check('模式表走引擎的总线: 一个 consumer 发 dsh-ops/modes, 九个回调的门都收到; 宿主上没有这个事件的监听器', () => {
  assert.strictEqual(h.listeners('dsh-ops/modes'), 0)
  const before = probe.modes
  probe.consumers['consumer-ptc'].emit('dsh-ops/modes')
  assert.strictEqual(probe.modes - before, 9)
})

await check('tools/change: 外层的监听器把同一个 args 数组交给两个 [tools] 回调, 形状同 internal/dispatch', () => {
  probe.dispatch.length = 0
  h.root.emit('tools/change', { scope: undefined })
  assert.deepStrictEqual(probe.dispatch.map(([who]) => who).sort(), ['consumer-cordis/2', 'consumer-standard/2'])
  assert.strictEqual(probe.dispatch[0][1], probe.dispatch[1][1])
  assert.deepStrictEqual(probe.dispatch[0][1], [{ scope: undefined }])
})

// 五个 agent 各选一个模式时, 每个回调挂哪个 agent (consumer 的第 k 个回调 @ agent)
const BY_PRESET = ['consumer-standard/0@a-s', 'consumer-standard/1@a-s', 'consumer-standard/2@a-s', 'consumer-ops-ptc/0@a-o',
  'consumer-cordis/0@a-c', 'consumer-cordis/1@a-c', 'consumer-cordis/2@a-c', 'consumer-minimal/0@a-m', 'consumer-ptc/0@a-p'].sort()
const attached = () => [...probe.attached].sort()

await check('agent: 只由它的预设对应的模式挂子 fiber (九个回调各挂一个 agent); 没有预设的 agent 谁也不挂; 结束即撤', async () => {
  const five = await h.createFive()
  const none = await h.createAgent('a-x')
  assert.deepStrictEqual(attached(), BY_PRESET)
  await five.end()
  await none.end()
  assert.strictEqual(probe.attached.size, 0)
})

await check('换预设: 会话选了别的预设, 旧模式撤下、新模式挂上; 选了不属于任何模式的预设即谁也不挂', async () => {
  const a = await h.createAgent('a-y', 'minimal')
  assert.deepStrictEqual(attached(), ['consumer-minimal/0@a-y'])
  await h.select(a.agent, 'cordis')
  assert.deepStrictEqual(attached(), ['consumer-cordis/0@a-y', 'consumer-cordis/1@a-y', 'consumer-cordis/2@a-y'])
  await h.select(a.agent, 'someone-elses')
  assert.deepStrictEqual(attached(), [])
  await h.select(a.agent, 'ptc')
  assert.deepStrictEqual(attached(), ['consumer-ptc/0@a-y'])
  await a.end()
  assert.strictEqual(probe.attached.size, 0)
})

await check('sandboxPolicy 换实例: 只有依赖它的七个子 fiber 重载 (段换成新的实例序号), 外层与别的子 fiber 不动', async () => {
  const a = await h.createFive()
  const before = new Map(CHILDREN.map((n) => [n, h.named(n).at(-1)]))
  await h.reprovide('sandboxPolicy', { kind: 'policy-2' })
  for (const n of CHILDREN) {
    const same = h.named(n).at(-1) === before.get(n)
    assert.strictEqual(same, !T4_CHILDREN.includes(n), n)
    assert.strictEqual(h.state(n), 'ACTIVE', n)
  }
  assert.deepStrictEqual([...h.sections.keys()].map(base).sort(), SECTIONS.map(base).sort())
  assert.ok([...h.sections.keys()].some((n) => /:\d+$/.test(n) && Number(n.split(':').at(-1)) > 3))
  assert.deepStrictEqual(attached(), BY_PRESET) // 重载的回调对已有的 agent 重新挂上
  await a.end()
  assert.strictEqual(probe.attached.size, 0)
})

await check('卸载: 段, 监听器, 服务, typert, 预设, agent 上的子 fiber 都没有残留', async () => {
  const a = await h.createFive()
  assert.deepStrictEqual(attached(), BY_PRESET)
  c.dispose()
  await h.settle()
  assert.strictEqual(probe.attached.size, 0)
  assert.strictEqual(h.sections.size, 0)
  for (const ev of [...Object.keys(COUNTS), 'tools/change']) assert.strictEqual(h.listeners(ev), 0, ev)
  assert.strictEqual(h.root.get('opsSettings'), undefined)
  assert.strictEqual(h.typerts.size, 0)
  assert.strictEqual(h.presets.size, 0)
  await a.end()
})

await check('再装: 全部重新登记 (段的实例序号接着数, 同原插件)', async () => {
  c = h.root.plugin(toCordis(edsl_ops))
  await h.settle()
  await new Promise((r) => setTimeout(r, 20))
  installed()
  c.dispose()
  await h.settle()
  assert.strictEqual(h.sections.size + h.typerts.size + h.presets.size, 0)
})

await check('段名被占时装上: 只有 cordis 的子 fiber FAILED, 别的照常; systemPrompt 换实例后恢复', async () => {
  h.taken.add('dsh-ops:repository-tooling:mode-cordis')
  c = h.root.plugin(toCordis(edsl_ops))
  await h.settle()
  assert.strictEqual(h.state('edsl-ops-cordis'), 'FAILED')
  for (const n of CHILDREN.filter((n) => n !== 'edsl-ops-cordis')) assert.strictEqual(h.state(n), 'ACTIVE', n)
  h.taken.clear()
  await h.reprovide('systemPrompt')
  for (const n of CHILDREN) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.deepStrictEqual([...h.sections.keys()].map(base).sort(), SECTIONS.map(base).sort())
  c.dispose()
  await h.settle()
  assert.strictEqual(h.sections.size + h.typerts.size + h.presets.size + probe.attached.size, 0)
})

await check('没有预设登记处 (agentPresets 不在): 没有预设的 agent 归 standard, 有预设的照旧; 登记处回来后没有预设的谁也不挂', async () => {
  c = h.root.plugin(toCordis(edsl_ops))
  await h.settle()
  const bare = await h.createAgent('a-z')
  const cordis = await h.createAgent('a-c', 'cordis')
  assert.deepStrictEqual(attached(), ['consumer-cordis/0@a-c', 'consumer-cordis/1@a-c', 'consumer-cordis/2@a-c'])
  await h.withdraw('agentPresets')
  assert.deepStrictEqual(attached(), ['consumer-cordis/0@a-c', 'consumer-cordis/1@a-c', 'consumer-cordis/2@a-c',
    'consumer-standard/0@a-z', 'consumer-standard/1@a-z', 'consumer-standard/2@a-z'].sort())
  await h.restore('agentPresets')
  await new Promise((r) => setTimeout(r, 20)) // 预设在 inject 回调结束之后异步登记
  assert.deepStrictEqual(attached(), ['consumer-cordis/0@a-c', 'consumer-cordis/1@a-c', 'consumer-cordis/2@a-c'])
  await bare.end()
  await cordis.end()
  c.dispose()
  await h.settle()
  assert.strictEqual(h.sections.size + h.typerts.size + h.presets.size + probe.attached.size, 0)
  assert.deepStrictEqual(engine.undeclared(), [])
  assert.deepStrictEqual(engine.stray(), [])
})

out(`${checks} checks passed`)
process.exit(0)
