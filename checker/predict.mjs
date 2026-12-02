// predict.mjs — 启动之前预测哪些插件会停下, 并说明原因 (theories/Predict.v 的 predict, theories/Structured.v 的 blame_chain)。
//
// 输入是一组 dsh 插件与宿主提供的服务。每个插件的依赖取它的插件对象自己声明的 inject (lib/declared.mjs 在子进程里
// import 入口读出来, Cordis 的 inject 全是必需的); 它提供的服务取声明的 provide, 加上源码里的 ctx.provide/ctx.set 与
// Service 子类的 super(ctx, 名字) (scan.mjs 的静态扫描)。于是终态里 Active 的插件是方程
//     P 运行  ⇔  P 声明的每个服务, 要么宿主提供, 要么某个运行的插件提供
// 的最小解 (Predict.v: 有秩时解唯一, 就是这个; 有环时最小解把环上的插件都算作停下, 与 Cordis 的行为一致)。
// 停下的插件给出原因链: 某个依赖没有任何提供者, 或提供者自己也停着 (递归), 或在依赖环上, 或插件根本加载不了。
// 预测不含失败: 插件在 apply 里抛错、宿主拒绝登记, 都只有运行才知道 (Predict.v 以 NoFailed 为前提)。
//
// 用法 (WSL, node 22):
//   node predict.mjs [插件名...] [--without 服务,服务] [--host none] [--check]
//     插件名缺省为全部; 宿主服务缺省为真实宿主的服务图 (lib/host-graph.json), --without 去掉其中几个,
//     --host none 一个也不给。
//     --check 再把这些插件真的装到 Cordis 上 (lib/exec.mjs, 宿主服务是桩), 落定后比较每个插件的状态与预测。
// 结果写到 reports/predict.md 与 reports/predict.json。
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { pluginDirs, scanPlugin, hostServices } from './scan.mjs'

const here = path.dirname(fileURLToPath(import.meta.url))
const OUT = process.env.CHECK_OUT || path.join(here, 'reports')
const argv = process.argv.slice(2)
const flag = (f) => argv.includes(f)
const opt = (f) => { const i = argv.indexOf(f); return i >= 0 ? argv[i + 1] : undefined }
const names = argv.filter((a, i) => !a.startsWith('--') && !['--without', '--host'].includes(argv[i - 1]))

// ---- 输入
const plugins = pluginDirs(names).map((p) => p.name)
const host = new Set(opt('--host') === 'none' ? [] : hostServices)
for (const s of (opt('--without') ?? '').split(',').filter(Boolean)) host.delete(s)

const node = process.execPath
const declared = JSON.parse(execFileSync(node, ['--no-warnings', '--import', './register.mjs', 'lib/declared.mjs', ...plugins],
  { cwd: here, encoding: 'utf8', maxBuffer: 1 << 26, stdio: ['ignore', 'pipe', 'ignore'] }).trim().split('\n').pop())
const table = new Map()
for (const p of pluginDirs(plugins)) {
  const d = declared[p.name] ?? { inject: [], provide: [], error: 'not loaded' }
  const s = scanPlugin(p)
  table.set(p.name, {
    name: p.name, version: p.version, error: d.error ?? null,
    inject: d.inject, declared: [...d.provide].sort(),
    inferred: [...s.provide].filter((k) => !d.provide.includes(k)).sort(),
  })
}

// ---- 最小解 (按轮迭代; 轮数不超过插件数)
// 提供有两种来源: 插件对象声明的 provide 是确定的; 源码扫描推出的可能有误 (bundle 里 vendored 的库代码也会
// super(ctx, 名字))。所以算两次: 只用声明的 (下界: 一定运行的), 加上推出的 (上界: 可能运行的)。
const provs = (p, withInferred) => (withInferred ? [...p.declared, ...p.inferred] : p.declared)
const providers = (k, withInferred = true) => [...table.values()].filter((p) => !p.error && provs(p, withInferred).includes(k))
function fixpoint(withInferred) {
  const act = new Set()
  for (let changed = true; changed;) {
    changed = false
    for (const p of table.values()) {
      if (act.has(p.name) || p.error) continue
      if (p.inject.every((k) => host.has(k) || providers(k, withInferred).some((q) => act.has(q.name)))) { act.add(p.name); changed = true }
    }
  }
  return act
}
const lo = fixpoint(false), active = fixpoint(true) // active: 上界
const status = (n) => (lo.has(n) ? 'runs' : active.has(n) ? 'depends' : 'stops')

// ---- 原因链
function why(name, seen = new Set()) {
  const p = table.get(name)
  if (lo.has(name)) return { plugin: name, status: 'runs' }
  if (active.has(name)) {
    // 只有算上推出的提供才运行: 列出它靠的那些推出的提供者
    const relies = p.inject.filter((k) => !host.has(k) && !providers(k, false).some((q) => lo.has(q.name)))
      .map((k) => ({ key: k, inferred: providers(k, true).filter((q) => active.has(q.name) && q.inferred.includes(k)).map((q) => q.name) }))
    return { plugin: name, status: 'depends', relies }
  }
  if (p.error) return { plugin: name, status: 'unloadable', error: p.error }
  if (seen.has(name)) return { plugin: name, status: 'cycle' }
  const next = new Set(seen).add(name)
  const reasons = []
  for (const k of p.inject) {
    if (host.has(k)) continue
    const qs = providers(k)
    if (qs.some((q) => active.has(q.name))) continue
    reasons.push(qs.length === 0 ? { kind: 'missing', key: k } : { kind: 'providers', key: k, providers: qs.map((q) => why(q.name, next)) })
  }
  return { plugin: name, status: 'stops', reasons }
}
function explain(w, ind = 0, lines = []) {
  const pad = ' '.repeat(ind)
  const head = {
    runs: `${w.plugin} runs`,
    depends: `${w.plugin} runs only if a provider found by the source scan really provides what it needs`,
    unloadable: `${w.plugin} cannot be loaded (${w.error})`,
    cycle: `${w.plugin} (on a dependency cycle)`,
    stops: `${w.plugin} will not run`,
  }[w.status]
  lines.push(pad + head)
  for (const r of w.relies ?? []) lines.push(`${pad}  needs ${r.key}: only ${r.inferred.join(', ')} (inferred from source) provides it`)
  for (const r of w.reasons ?? []) {
    if (r.kind === 'missing') lines.push(`${pad}  needs ${r.key}: neither the host nor any listed plugin provides it`)
    else { lines.push(`${pad}  needs ${r.key}, provided by:`); for (const q of r.providers) explain(q, ind + 4, lines) }
  }
  return lines
}
const report = [...table.values()].map((p) => ({ ...p, predicted: p.error ? 'unloadable' : status(p.name), why: why(p.name) }))

// ---- 对照: 真的装上去
let observed = null
if (flag('--check')) {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'predict-'))
  const scen = path.join(tmp, 'scenario.json'), res = path.join(tmp, 'result.json')
  const loadable = report.filter((p) => !p.error).map((p) => p.name)
  fs.writeFileSync(scen, JSON.stringify({
    host: [...host],
    actions: [...loadable.map((n) => ({ op: 'install', plugin: n, id: n })), { op: 'snap', label: 'end' }],
  }))
  try {
    execFileSync(node, ['--no-warnings', '--import', './register.mjs', 'lib/exec.mjs', scen, res],
      { cwd: here, stdio: 'ignore', timeout: 600000 })
    const r = JSON.parse(fs.readFileSync(res, 'utf8'))
    observed = r.snaps?.end?.fibers ?? null
    const installErr = new Map((r.steps ?? []).filter((s) => s.op === 'install' && s.error).map((s) => [s.id ?? s.plugin, s.error]))
    // 失败的原因: 快照里该安装下的 fiber 带着错误信息
    const fiberViews = r.snaps?.end?.world?.['cordis.fibers'] ?? []
    for (const p of report) {
      p.observed = observed?.[p.name] ?? (p.error ? 'not installed' : installErr.has(p.name) ? 'install error' : 'missing')
      if (installErr.has(p.name)) p.installError = installErr.get(p.name).slice(0, 160)
      if (p.observed === 'FAILED') p.failure = fiberViews.find((f) => f.owner === p.name && f.view.startsWith('FAILED'))?.view.slice(0, 160)
    }
  } catch (e) {
    observed = { error: String(e?.message ?? e).slice(0, 300) }
  } finally { fs.rmSync(tmp, { recursive: true, force: true }) }
}
// 对照的读法: 预测运行 ↔ ACTIVE; 预测停下 ↔ PENDING。FAILED 不在预测之内 (插件自己失败), 单列
const verdict = (p) => {
  if (!p.observed || p.observed === 'not installed') return '—'
  if (p.observed === 'FAILED') return 'failed (outside the prediction)'
  if (p.observed === 'install error') return 'not a plugin Cordis can install'
  if (p.predicted === 'depends') return `undecided (observed ${p.observed})`
  return (p.predicted === 'runs') === (p.observed === 'ACTIVE') ? 'agrees' : 'DISAGREES'
}

// ---- 输出
fs.mkdirSync(OUT, { recursive: true })
fs.writeFileSync(path.join(OUT, 'predict.json'), JSON.stringify({ host: [...host].sort(), plugins: report }, null, 1) + '\n')
const md = ['# 启动前的预测 (checker/predict.mjs)', '',
  `宿主服务: ${opt('--host') === 'none' ? '无' : `真实宿主的服务图${opt('--without') ? `, 去掉 ${opt('--without')}` : ''}`} (${host.size} 个)。` +
  '依赖取插件对象声明的 inject, 提供取声明的 provide 与源码里的 provide/set/super。预测不含插件自己的失败。', '']
md.push(`| 插件 | 预测 |${observed && !observed.error ? ' 实际 (Cordis, 宿主桩) | 对照 |' : ''}`,
        `|---|---|${observed && !observed.error ? '---|---|' : ''}`)
for (const p of report) md.push(`| ${p.name} | ${{ runs: '运行', stops: '停下', depends: '取决于推出的提供', unloadable: '加载不了' }[p.predicted]} |${observed && !observed.error ? ` ${p.observed} | ${verdict(p)} |` : ''}`)
if (observed?.error) md.push('', `对照没有跑成: ${observed.error}`)
const stopped = report.filter((p) => p.predicted !== 'runs')
if (stopped.length) {
  md.push('', '## 停下的原因', '')
  for (const p of stopped) md.push('```', ...explain(p.why), '```', '')
}
if (observed && !observed.error) {
  const cmp = report.filter((p) => verdict(p) !== '—')
  const ok = cmp.filter((p) => verdict(p) === 'agrees').length
  const failed = cmp.filter((p) => p.observed === 'FAILED' || p.observed === 'install error' || p.predicted === 'depends').length
  md.push('', `对照: ${cmp.length - failed} 个可比的插件中 ${ok} 个与预测一致; ${failed} 个在宿主桩上失败、装不上或预测未定, 不在比较之内:`, '')
  for (const p of cmp.filter((x) => x.observed === 'FAILED')) md.push(`- ${p.name}: ${p.failure ?? 'FAILED'}`)
  for (const p of cmp.filter((x) => x.observed === 'install error')) md.push(`- ${p.name}: 装不上 (${p.installError})`)
  for (const p of cmp.filter((x) => x.predicted === 'depends')) md.push(`- ${p.name}: 预测未定, 实际 ${p.observed}`)
}
fs.writeFileSync(path.join(OUT, 'predict.md'), md.join('\n') + '\n')

// 控制台: 停下的插件与原因
console.log(`${lo.size}/${table.size} plugins predicted to run on ${host.size} host services` + (active.size > lo.size ? ` (${active.size - lo.size} more if inferred providers are right)` : ''))
for (const p of stopped) console.log(explain(p.why).join('\n'))
if (observed && !observed.error) {
  const cmp = report.filter((p) => verdict(p) !== '—')
  console.log(`check: ${cmp.filter((p) => verdict(p) === 'agrees').length} agree, ` +
    `${cmp.filter((p) => verdict(p) === 'DISAGREES').length} disagree, ${cmp.filter((p) => p.observed === 'FAILED').length} failed, ` +
    `${cmp.filter((p) => p.predicted === 'depends').length} undecided`)
  for (const p of cmp.filter((x) => verdict(x) === 'DISAGREES')) console.log(`  DISAGREES: ${p.name} predicted ${p.predicted}, observed ${p.observed}`)
  for (const p of cmp.filter((x) => x.observed === 'FAILED')) console.log(`  failed: ${p.name}: ${p.failure ?? ''}`)
  for (const p of cmp.filter((x) => x.observed === 'install error')) console.log(`  install error: ${p.name}: ${p.installError}`)
} else if (observed?.error) console.log(`check did not run: ${observed.error}`)
