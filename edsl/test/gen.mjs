// 测试共用: 所用 Cordis 的代际 (edsl/FREER.md 第 28、29 节) 与按代际的写法。测试只经这里看 Cordis fiber 的状态与内部:
//   STATES[f.state]  状态名 (dsh 一代 state 是数, rc.16 一代是名字本身)
//   FIBER_EVENT      新 fiber 的事件 (dsh 一代 internal/plugin, rc.16 一代 internal/fiber)
//   gone(f)          已处置 (dsh 一代 uid 为 null, rc.16 一代 isDisposed)
//   failure(f)       失败的原因 (dsh 一代 _error, rc.16 一代 _failure.reason)
//   commits(root)    loader 的条目: plug 替代 root.plugin 装条目, seen 记下插件自己写的配置 (dsh 一代是宿主上下文的 internal/commit
//                    事件, loader 据此写回磁盘; rc.16 一代没有这个事件, 走装插件时给的 fiber 选项 commit), commit(entry, patch) 像
//                    loader 那样提交 (volatile 字段就地, 发 loader/volatile-update; rc.16 一代经 runtime/dsh-fork.js 的 plugEntry)
import { createRequire } from 'node:module'

const { cordisProfile } = createRequire(import.meta.url)('../runtime/cordis.js')
export const PROFILE = cordisProfile()
export const GEN = PROFILE.generation
// 后端的线 (edsl/FREER.md 第 33、34 节): fork 线跑 freer 程序, 通用线拒绝它们
// 五代: dsh-4.2、dsh-4.3、upstream-rc16、fork-rc16, 以及兼容包 dsh-on-fork (fork 的核心补上 4.2 的面, edsl/FREER.md 37)。兼容包走 fork 线;
// 它的 state 是 4.2 的数, 失败的原因、是否已处置照 fork 读, 条目配置的提交照 4.2 (internal/commit), 根上不另补 dsh 剖面
const COMPAT = GEN === 'dsh-on-fork'
export const LINE = GEN === 'fork-rc16' || COMPAT ? 'fork' : 'generic'
// 通用线上: toCordis 拒绝 freer 程序 (只看错误信息, 不跑), 测试据此结束
export function rejectsFreer(toCordis, plugin) {
  let err = null
  try { toCordis(plugin) } catch (e) { err = e }
  if (!err || !/run only on the fork line/.test(err.message)) throw new Error(`${plugin.name}: the generic line (${GEN}) should reject a freer program, got ${err ? err.message : 'no error'}`)
}
const DSH = GEN === 'dsh-4.2' || GEN === 'dsh-4.3' // dsh 带的 Cordis, 两代的内部形状相同 (edsl/FREER.md 38)
const DSH_STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
export const STATES = new Proxy({}, { get: (_, s) => (DSH || COMPAT ? DSH_STATES[s] : s) })
export const FIBER_EVENT = DSH ? 'internal/plugin' : 'internal/fiber'
export const gone = (f) => (DSH ? f.uid === null : f.isDisposed)
export const failure = (f) => (DSH ? f._error : f._failure?.reason)
export function commits(root) {
  const seen = []
  if (DSH || COMPAT) {
    root.on('internal/commit', (fiber, config) => { seen.push(config) })
    return { seen, plug: (p, config) => root.plugin(p, config), commit: dshCommit }
  }
  const { plugEntry } = createRequire(import.meta.url)('../runtime/dsh-fork.js')
  const entries = new WeakMap()
  const plug = (p, config) => {
    const e = plugEntry(root, p, config, { onCommit(config) { seen.push(config) } })
    entries.set(e.fiber, e)
    return e.fiber
  }
  return { seen, plug, commit: (entry, patch) => entries.get(entry).commit(patch) }
}
// dsh 一代的 loader 改条目配置 (vendor/loader/src/config/entry.ts 的 _commitVolatile): 只有 volatile 字段变了时新值写进执行拿着的
// 引用 (updateVolatile), 只给条目自己的 fiber 发 loader/volatile-update; 别的也变了就是普通更新 (fiber.update, 重启)
function dshCommit(entry, patch) {
  const require = createRequire(import.meta.url)
  const { deepEqual, updateVolatile, volatileEntries } = require('@deepseek-ai/cosmokit')
  const { unvolatile } = require('../runtime/dsh-fork.js')
  const F = entry.ctx.fiber
  const next = { ...F.config, ...patch }
  const candidate = F.resolveConfig(next)
  if (!deepEqual(unvolatile(F.effectiveConfig), unvolatile(candidate), true)) return F.update(next)
  F.config = next
  const paths = []
  for (const { path, ref } of volatileEntries(F.effectiveConfig)) {
    const source = path.reduce((x, k) => x?.[k], candidate)
    if (!deepEqual(ref.get(), source.get(), true)) { updateVolatile(ref, source); paths.push(path) }
  }
  if (!paths.length) return
  const self = Object.create(F.ctx)
  self[Ctx.filter] = (owner) => owner.fiber === F
  F.ctx.emit(self, 'loader/volatile-update', paths)
}
// 事件的监听器 (两代的 Hook 同形 { ctx, callback, removed? }): dsh 一代在 root.events, rc.16 一代在 root[Context.events]
const { Context: Ctx } = await import('@deepseek-ai/cordis')
// rc.16 一代把 4.2 的几个 internal/* 事件转给登记它们的地方 (fork 的 events.ts 的 forwarded): 数那里的
const FORWARDED = { 'internal/fiber': ['components', 'fiber'], 'internal/replace': ['components', 'replace'], 'internal/status': ['components', 'status'], 'internal/get': ['services', 'get'], 'internal/set': ['services', 'set'], 'internal/service': ['services', 'service'] }
const emitterOf = (root, ev) => {
  if (DSH) return [root.events, ev]
  const fw = FORWARDED[ev]
  return fw ? [root[Ctx[fw[0]]]?._events, fw[1]] : [root[Ctx.events], ev]
}
export const hooks = (root, ev) => { const [em, name] = emitterOf(root, ev); return (em?._hooks?.[name] ?? []).filter((h) => !h.removed) }
export const listeners = (root, ev) => hooks(root, ev).length
// dsh 宿主的根上下文: dsh 一代就是 Cordis 的根; fork 线上是 fork 的根加上 dsh 宿主剖面 (runtime/dsh-fork.js) 补给第三方插件的东西
export function dshRoot() {
  const root = new Ctx()
  if (GEN === 'fork-rc16') createRequire(import.meta.url)('../runtime/dsh-fork.js').dshCompat(root)
  return root
}
// 断言 fiber 的状态; 不对时带上失败的原因 (在别的代际上排查用)
export function stateIs(f, s, what = 'fiber') {
  const now = STATES[f.state]
  if (now !== s) {
    const r = failure(f)
    throw new Error(`${what}: ${now}, expected ${s}${r ? `; failure: ${String(r?.stack ?? r).slice(0, 1200)}` : ''}`)
  }
}
// fiber 的化身: 同一个 fiber 每进一次 LOADING 换一个标识, 换了新的 fiber 对象也换。判断"重载过没有"用它, 不用 fiber 对象本身:
// dsh 一代的适配层重载子 fiber 时换新对象, rc.16 一代 (fork) 的核心在原 fiber 上重启, 对象不变
export function incarnations(root) {
  const ids = new WeakMap(), loads = new WeakMap()
  let next = 0
  root.on('internal/status', (f) => { if (STATES[f.state] === 'LOADING') loads.set(f, (loads.get(f) ?? 0) + 1) })
  return (f) => {
    if (!f) return f
    if (!ids.has(f)) ids.set(f, ++next)
    return `${ids.get(f)}.${loads.get(f) ?? 0}`
  }
}
// 状态名; WHY=1 时读到 FAILED 顺带把失败原因写到 stderr (排查别的代际上的失败)
export function stateName(f, what = '') {
  const s = STATES[f?.state]
  if (s === 'FAILED' && process.env.WHY) process.stderr.write(`[WHY ${what}] ${String(failure(f)?.stack ?? failure(f)).slice(0, 1500)}\n`)
  return s
}
// LOADS=1 时记下每个 fiber 进 LOADING 的次数, 交回 dump() 打到 stderr (排查多余的重载)
export function loadLog(root) {
  const n = new Map()
  root.on('internal/status', (f) => { if (STATES[f.state] === 'LOADING') { const k = f.runtime?.name ?? f.name; n.set(k, (n.get(k) ?? 0) + 1) } })
  if (process.env.LOADS === '2') root.on('internal/status', (f, old) => process.stderr.write(`[ST] ${f.runtime?.name ?? f.name} ${STATES[old]}->${STATES[f.state]}\n`))
  return () => { if (process.env.LOADS) process.stderr.write(`[LOADS] ${JSON.stringify(Object.fromEntries([...n].filter(([, c]) => c > 1)))}\n`) }
}
