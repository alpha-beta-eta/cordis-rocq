// 用法 (WSL, 仓库根目录下): node --no-warnings --import ./edsl/register.mjs edsl/test/ops-win.mjs
// dsh-ops 改写的 Windows 图 (out/racket/dsh.win32.js, edsl/PROTOTYPE.md 10.28) 在真实的 Cordis 上, 宿主服务是桩;
// "原插件"是 fixtures/ops-shape/index.mjs 的 Windows 形状 (OPS_SHAPE=win32). 与真实插件的对照在 Windows 宿主上
// (checker/real/run.ps1). 这里主要检查嵌套部件: 会话 Bash 的回调里再 inject 的三组各是它的一个子部件.
// 检查: 装上 (46 个部件 ACTIVE, 12 个段, 嵌套回调都运行了); 读到的服务都声明了; 一个服务换实例只重载依赖它的
// 嵌套部件; 卸载时嵌套部件先于外层清理; 卸载无残留. 按开关拆开的键 (edsl/PROTOTYPE.md 10.53): global.bash 关掉, 会话 Bash
// 一组撤下, 替换官方工具与 PTC 的工作区准备改认第 0 个回调.

import './dsh-profile.mjs' // 第一个 import: fork 线上的 dsh 宿主剖面 (gen.mjs 的 dshRoot)
import assert from 'node:assert'
import path from 'node:path'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
import { Context } from '@deepseek-ai/cordis'

const here = path.dirname(fileURLToPath(import.meta.url))
process.env.OPS_ORIG = path.join(here, 'fixtures', 'ops-shape', 'index.mjs')
process.env.OPS_SHAPE = 'win32'
const out = console.log
for (const level of ['log', 'info', 'warn', 'error', 'debug']) console[level] = () => {}

const require = createRequire(import.meta.url)
const { toCordis } = require('../runtime/cordis.js')
const graph = require('../out/racket/dsh.win32.js')
const engine = require('../dsh/ops/engine.cjs')
const { probe } = await import('./fixtures/ops-shape/index.mjs')
const { host, base } = await import('./fixtures/ops-host.mjs')

const MODES = ['minimal', 'standard', 'ptc', 'ops-ptc', 'cordis']
// 生成的模块里 edsl-ops 的全部部件 (Windows 图上才有的也在内)
const ALL = Object.values(graph).map((p) => p.name).filter((n) => n.startsWith('edsl-ops-'))
// 默认配置下不挂的: 开关变了序号才移位的那几个 (edsl/PROTOTYPE.md 10.53)
const SHIFTED = /-discovery-0$|-workspace-2-0$|^edsl-ops-(standard|cordis)-replace$/
const PARTS = ALL.filter((n) => !SHIFTED.test(n))
const NESTED = ['sandbox', 'jobs', 'authority']
const SECTIONS = ['dsh-ops:discovery-tools', 'dsh-ops:repository-tooling:mode-cordis', 'dsh-ops:repository-tooling:mode-ptc',
  'dsh-ops:repository-tooling:mode-standard', ...MODES.map((m) => `dsh-ops:tool-bash:${m}`)]
// agent/created 比原插件多一个: 外层 each agent 靠它得知新的 agent
const COUNTS = { 'agent/created': 18, 'agent/disposed': 17, 'session/event': 24, 'tools/execute': 7, 'tools/post-execute': 5 }

let checks = 0
async function check(name, f) { await f(); checks++; out(`ok - ${name}`) }

const h = host()
const c = h.root.plugin(toCordis(graph.edsl_ops))
await h.settle()
await new Promise((r) => setTimeout(r, 20))

await check('装上: 外层与 46 个部件、五个模式包装 ACTIVE (每个会话 Bash 三个嵌套部件); 12 个段; 监听器; 十五个嵌套回调都在运行', () => {
  assert.strictEqual(ALL.length, 57)
  assert.strictEqual(PARTS.length, 51)
  assert.strictEqual(h.state('edsl-ops'), 'ACTIVE')
  for (const n of PARTS) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.deepStrictEqual([...new Set([...h.sections.keys()].map(base))].sort(), SECTIONS.sort())
  assert.strictEqual(h.sections.size, 12)
  for (const [ev, n] of Object.entries(COUNTS)) assert.strictEqual(h.listeners(ev), n, ev)
  assert.strictEqual(h.listeners('internal/dispatch'), 0)
  assert.strictEqual(probe.nested.size, 15)
})

await check('读到的服务都声明了 (会话 Bash 在调用期读 sandboxPolicy、sandbox、subprocess); 没有越出的登记', async () => {
  const a = await h.createFive()
  // 每个 agent 只由它的预设对应的模式挂: standard、cordis 各 4 个回调 (会话 Bash、两个文件工具、替换), 其余 3 个
  const per = {}
  for (const l of probe.attached) { const who = l.split('@')[1]; per[who] = (per[who] ?? 0) + 1 }
  assert.deepStrictEqual(per, { 'a-s': 4, 'a-o': 3, 'a-c': 4, 'a-m': 3, 'a-p': 3 })
  assert.ok([...probe.attached].every((l) => l.startsWith(`consumer-${{ s: 'standard', o: 'ops-ptc', c: 'cordis', m: 'minimal', p: 'ptc' }[l.split('@a-')[1]]}/`)))
  await a.end()
  assert.deepStrictEqual(engine.undeclared(), [])
  assert.deepStrictEqual(engine.stray(), [])
})

await check('jobs 换实例: 只有五个 [jobs] 嵌套部件重载, 它们的外层 (会话 Bash) 与别的部件不动', async () => {
  const before = new Map(PARTS.map((n) => [n, h.named(n).at(-1)]))
  probe.order.length = 0
  await h.reprovide('jobs', { kind: 'jobs-2' })
  // 只有必需依赖的部件在原地重载 (fiber 对象不换), 所以重载看 probe.order; 同一性只用来确认别的部件没动
  for (const n of PARTS) {
    if (!n.endsWith('-bash-jobs')) assert.strictEqual(h.named(n).at(-1), before.get(n), n)
    assert.strictEqual(h.state(n), 'ACTIVE', n)
  }
  assert.deepStrictEqual([...probe.order].sort(),
    MODES.flatMap((m) => [`enter consumer-${m}/jobs`, `leave consumer-${m}/jobs`]).sort())
  assert.strictEqual(probe.nested.size, 15)
})

await check('卸载: 嵌套部件先于外层的会话 Bash 清理; 段、监听器、嵌套回调、agent 上的子 fiber 都没有残留', async () => {
  const a = await h.createFive()
  assert.strictEqual(probe.attached.size, 17)
  probe.order.length = 0
  c.dispose()
  await h.settle()
  for (const m of MODES) {
    const outer = probe.order.indexOf(`leave consumer-${m}/bash`)
    assert.ok(outer >= 0, m)
    for (const t of NESTED) {
      const inner = probe.order.indexOf(`leave consumer-${m}/${t}`)
      assert.ok(inner >= 0 && inner < outer, `${m}/${t}`)
    }
  }
  assert.strictEqual(probe.nested.size, 0)
  assert.strictEqual(probe.attached.size, 0)
  assert.strictEqual(h.sections.size, 0)
  for (const ev of [...Object.keys(COUNTS), 'tools/change']) assert.strictEqual(h.listeners(ev), 0, ev)
  await a.end()
})

// 同 ops.mjs: 模拟 loader 提交 volatile 字段
const commit = (fiber, config) => {
  const F = fiber.ctx.fiber
  F.config = config
  F._effectiveConfig = config
  const self = Object.create(F.ctx)
  self[Context.filter] = (owner) => owner.fiber === F
  F.ctx.emit(self, 'loader/volatile-update', Object.keys(config).map((k) => [k]))
}

await check('开关: global.bash 关掉, 会话 Bash 一组撤下; 替换官方工具改认第 0 个 [tools], PTC 的工作区准备改认第 0 个', async () => {
  const d = h.root.plugin(toCordis(graph.edsl_ops))
  await h.settle()
  commit(d, { global: { bash: false } })
  await h.settle()
  const active = ALL.filter((n) => h.state(n) === 'ACTIVE').sort()
  const expect = [...MODES.map((m) => `edsl-ops-${m}-mode`), 'edsl-ops-preset', 'edsl-ops-settings',
    'edsl-ops-minimal', 'edsl-ops-standard', 'edsl-ops-standard-discovery', 'edsl-ops-standard-replace',
    'edsl-ops-cordis', 'edsl-ops-cordis-discovery', 'edsl-ops-cordis-replace',
    'edsl-ops-ptc', 'edsl-ops-ptc-workspace-2-0', 'edsl-ops-ops-ptc', 'edsl-ops-ops-ptc-workspace-2-0'].sort()
  assert.deepStrictEqual(active, expect)
  assert.strictEqual(probe.nested.size, 0)
  assert.ok(![...h.sections.keys()].some((n) => n.startsWith('dsh-ops:tool-bash:')))
  assert.deepStrictEqual(engine.unclaimed(), [])
  commit(d, {})
  await h.settle()
  for (const n of PARTS) assert.strictEqual(h.state(n), 'ACTIVE', n)
  assert.strictEqual(probe.nested.size, 15)
  assert.deepStrictEqual(engine.unclaimed(), [])
  d.dispose()
  await h.settle()
  assert.strictEqual(h.sections.size + probe.nested.size + probe.attached.size, 0)
})

out(`${checks} checks passed`)
