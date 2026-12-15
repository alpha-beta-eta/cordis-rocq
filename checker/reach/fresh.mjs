// Fresh (PROPERTIES.md P2, theories/GlitchFresh.v) 在真实 Cordis 上: 一个 fiber 开始加载 (组件体开始执行)
// 与激活 (状态转为 ACTIVE) 时, 它的整个上游是不是当前的.
//
// 演算的 Fresh: 视图里每个键在记下的 pid 下仍然可见, 提供者是 Active、目标等于视图, 沿上游闭包递归.
// 对到 Cordis: 视图是 fiber.committed (开始加载时记下的 impl); "在记下的 pid 下可见"是 fiber._store[name]
// (当前按 isReady 严格解析的 impl) 与它相同; 提供者 Active 是状态为 ACTIVE (UPDATING 虽然 isReady,
// 演算里没有对应, 单独报); 目标等于视图是提供者自己的 _store 与 committed 逐键相同.
import { Context } from 'cordis'

const NAMES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING', 'UPDATING']
// 上游有缓存的 _state; dsh 自带的旧版只有 state getter (没有 UPDATING, 前六个编号相同)
const stateName = (f) => { const s = f._state ?? f.state; return NAMES[s] ?? String(s) }
const label = (f) => f.runtime?.name || f.runtime?.callback?.name || `#${f.uid}`

// 返回 f 的视图不 fresh 的原因 (空数组即 fresh)
export function staleness(f, seen = new Set()) {
  const out = []
  if (seen.has(f)) return out
  seen.add(f)
  for (const name of Object.keys(f.inject ?? {})) {
    const impl = f.committed?.[name]
    if (!impl) { out.push(`${label(f)}: no committed ${name}`); continue }
    if (f._store[name] !== impl) out.push(`${label(f)}: ${name} no longer resolves to the recorded provider`)
    const p = impl.ctx.fiber
    if (!p.runtime) continue // 根 fiber
    const st = stateName(p)
    if (st !== 'ACTIVE') out.push(`${label(f)}: provider ${label(p)} of ${name} is ${st}`)
    for (const n of Object.keys(p.inject ?? {})) {
      if (p._store[n] !== p.committed?.[n]) out.push(`${label(f)}: provider ${label(p)} of ${name} has a stale target for ${n}`)
    }
    out.push(...staleness(p, seen))
  }
  return out
}

// 给根 context 装上记录器: 组件体开始时 (wrap 包住的组件) 与转为 ACTIVE 时检查.
export function monitor(root) {
  const t0 = Date.now()
  const log = []
  const violations = []
  const begins = new Map()
  const note = (s) => log.push(`${String(Date.now() - t0).padStart(4)}ms ${s}`)
  const check = (f, when) => {
    const why = staleness(f)
    if (why.length) violations.push({ when, fiber: label(f), why })
    note(`${when} ${label(f)}${why.length ? '  !! ' + why.join('; ') : ''}`)
  }
  root.on('internal/status', (f) => { if (stateName(f) === 'ACTIVE' && f.runtime) check(f, 'active') })
  // 包一个组件: 体开始执行时检查, 计数
  const wrap = (name, inject, body = () => {}) => {
    // 箭头函数: 带 prototype 的 function 会被 Cordis 当成类 new 出来, 返回的 promise 就不等了
    const apply = (ctx, config) => {
      begins.set(name, (begins.get(name) ?? 0) + 1)
      check(ctx.fiber, 'begin ')
      ctx.effect(() => () => note(`end    ${name}`))
      return body(ctx, config)
    }
    Object.defineProperty(apply, 'name', { value: name })
    return inject ? { name, inject, apply } : { name, apply }
  }
  return { note, wrap, log, violations, begins }
}

export const sleep = (ms) => new Promise((r) => setTimeout(r, ms))

export async function run(title, scenario) {
  const root = new Context()
  root.on('internal/error', () => {})
  const m = monitor(root)
  await scenario(root, m)
  console.log(`== ${title}`)
  console.log(m.log.join('\n'))
  console.log(`begins: ${[...m.begins].map(([k, v]) => `${k}×${v}`).join(' ')}; Fresh violations: ${m.violations.length}\n`)
  return m
}
