// dsh-ops 0.5.5 的形状替身 (edsl/test/ops.mjs 用;OPS_ORIG 指向它)。改写的引擎还从它旁边导入原插件的四个内部模块
// (settings/merged.js、presets/config.js、presets/builtin.js、settings/companion.js, edsl/PROTOTYPE.md 10.53), 这里各是一个
// 重导出; consumer 按 effective 配置决定挂哪些回调, 规则同原插件 consumer/mount.js (见 planFor)。真实的 dsh-ops 要宿主的内部模块
// (@deepseek-ai/dsh-scope、dsh-app-boot 等),在桩上跑不起来,它在真实宿主上对照 (checker/real/run-ops.sh)。
// 这里照它的生命周期结构写一个同形的插件,改写的程序与引擎按它记下的清单检查,所以形状必须相同:
//   - async apply:root 上一个 effect、inject(['agentPresets']) (预设在回调结束之后异步登记)、依次 await host.plugin
//     六个子插件;子插件同步加入模式表 (发 dsh-ops/modes,键是 ctx.root) 再 inject 回调;
//   - 回调 async (先等一拍,同原插件 await loadScopes):登记监听器、提示段 (族名加按 ctx.root 计的实例序号)、
//     provide、typert;[tools] 回调还听元层 internal/dispatch (prepend, global);
//   - 门同原插件的 modeGate:在调用期读 consumer 的 ctx.get('agentPresets')、ctx.get('sessionProjections'),按 presetOf
//     (composedPreset、会话投影、会话头;没有预设登记处时没有预设的 agent 归 standard) 判断 agent 的模式是不是这个 consumer 的;
//   - 回调对门放行的 agent 调 agent.ctx.plugin 建子 fiber (原插件在里面登记工具),清理时 dispose;agent/created、
//     第一个 session/event (换预设) 与 dsh-ops/modes 时重新协调:撤下门不再放行的,挂上 agents 列出的、门放行的。
// 环境变量 OPS_SHAPE=win32 时是 Windows 上的形状 (edsl/test/ops-win.mjs 用,edsl/PROTOTYPE.md 10.28):每个 consumer 前面多出
// 工作区准备 [sandboxPolicy tools] (ptc 两个)、会话 Bash [tools] 与 Bash 提示 [tools systemPrompt],末尾都有替换官方工具的
// [tools];会话 Bash 的回调同步运行,里面再 inject [sandbox]、[jobs]、[sandboxPolicy subprocess] (嵌套的 fiber)。
// probe 记下发生了什么,测试读它 (与改写的引擎 import 的是同一个模块实例)。
export const name = 'dsh-ops'
export const probe = {
  modes: 0, // 门收到的 dsh-ops/modes 次数
  dispatch: [], // 各 [tools] 回调收到的 (标签, args 数组)
  attached: new Set(), // 活着的 agent 子 fiber: "consumer-x/k@agent id"
  presetReleased: 0,
  gateReads: new Set(),
  consumers: {}, // 各 consumer 的 ctx (测试经它发 dsh-ops/modes)
  nested: new Set(), // 活着的嵌套回调 ("consumer-x/sandbox" 等)
  order: [], // 嵌套回调与会话 Bash 回调的进入、清理次序
  applied: {}, // 各模式的 consumer 运行了几次 (applyResolvedMode)
}
const WIN = process.env.OPS_SHAPE === 'win32'
const T4 = ['tools', 'systemPrompt', 'sandboxPolicy', 'subprocess']
const NATIVE = ['agent/created', 'agent/disposed', 'session/disposed', 'session/event', 'session/event', 'system-prompt/assemble']
const PTC = [...NATIVE, 'system-prompt/change']
const REPL = ['agent/created', 'agent/disposed', 'session/event']
// 一个回调: [依赖, 监听器, 提示段, 选项];选项 ptc 读 ptcRuntime,dispatch 听元层,bash 是会话 Bash (嵌套 inject)
const REPLACE = [['tools'], REPL, null, { dispatch: true }]
const WORKSPACE = [['sandboxPolicy', 'tools'], ['tools/execute'], null]
// 一个模式按 effective 配置挂的回调, 次序同原插件 consumer/mount.js: 会话 Bash 一组 (只在 Windows 上, 模式开着且 bash 开着)、
// 常驻文件工具 (standard、cordis, 模式与 residentTools 开着)、工具发现 (不是 PTC 的模式, discovery 开着且 dynamic 不是 false)、
// PTC (ptc、ops-ptc, 模式开着; Windows 上先准备工作区)、替换官方工具 (模式开着, 且有目标: 官方文件工具或 Windows shell)
function planFor(mode, config, { enabled, discovery, dynamic }) {
  const files = mode === 'standard' || mode === 'cordis'
  const ptc = mode === 'ptc' || mode === 'ops-ptc'
  const shell = WIN && enabled && config.bash
  const plan = []
  if (shell) plan.push(WORKSPACE, [['tools'], REPL, null, { bash: true }], [['tools', 'systemPrompt'], ['tools/post-execute'], `dsh-ops:tool-bash:${mode}`])
  if (files && enabled && config.residentTools) plan.push([T4, NATIVE, `dsh-ops:repository-tooling:mode-${mode}`])
  if (!ptc && discovery !== undefined && dynamic !== false && discovery.enabled) plan.push([T4, NATIVE, 'dsh-ops:discovery-tools'])
  if (ptc && enabled) { if (WIN) plan.push(WORKSPACE); plan.push([T4, PTC, 'dsh-ops:repository-tooling:mode-ptc', { ptc: true }]) }
  if (enabled && ((config.hideOfficialTools && files) || (config.hidePwsh && config.bash && WIN))) plan.push(REPLACE)
  return plan
}
const roots = new WeakMap() // 同原插件:按 ctx.root 分的共享状态 (模式表、段的实例序号)
const stateOf = (ctx) => {
  const key = ctx.root ?? ctx
  if (!roots.has(key)) roots.set(key, { modes: new Set(), ordinals: new Map() })
  return roots.get(key)
}
const tick = () => new Promise((r) => setTimeout(r, 1))
// 同原插件 consumer/identity.js 的 presetOf 与 presets/detect.js 的 modeOf (预设 id 与模式 id 相同)
const MODE_IDS = ['minimal', 'standard', 'ptc', 'ops-ptc', 'cordis']
const str = (x) => (typeof x === 'string' && x !== '' ? x : undefined)
function presetOf(ctx, agent) {
  try { const id = str(ctx.get('agentPresets')?.composedPreset?.(agent.ctx)); if (id) return id } catch {}
  try { const id = str(ctx.get('sessionProjections')?.stateOf?.(agent.session, 'agentPreset')); if (id) return id } catch {}
  return str(agent.session?.header?.agentPreset)
}
function modeOf(ctx, agent) {
  const preset = presetOf(ctx, agent)
  if (preset === undefined) return ctx.get('agentPresets') ? undefined : 'standard'
  return MODE_IDS.includes(preset) ? preset : undefined
}

// 同原插件 presets/builtin.js 的 applyResolvedMode: 模式开着才加入模式表, 再按 plan 挂回调
export function applyResolvedMode(ctx, config, mode, options = {}) {
      const id = `consumer-${mode}`
      const enabled = options.enabled !== false
      const state = stateOf(ctx)
      probe.consumers[id] = ctx
      probe.applied[mode] = (probe.applied[mode] ?? 0) + 1
      if (enabled) {
        state.modes.add(id)
        ctx.emit('dsh-ops/modes')
        ctx.effect(() => () => { state.modes.delete(id); ctx.emit('dsh-ops/modes') })
      }
      const gate = (agent) => {
        // 同原插件的 modeGate:在 consumer 的 ctx 上调用期读
        if (ctx.get('agentPresets')) probe.gateReads.add('agentPresets')
        if (ctx.get('sessionProjections')) probe.gateReads.add('sessionProjections')
        return Boolean(agent) && modeOf(ctx, agent) === mode
      }
      planFor(mode, config, options).forEach(([deps, events, section, opts = {}], k) => {
        // 会话 Bash 的回调同步运行 (同原插件的 mountSessionBash),别的先等一拍 (同原插件 await loadScopes)
        const sync = (f) => (inner) => f(inner)
        const later = (f) => async (inner) => { await tick(); return f(inner) }
        ctx.inject(deps, (opts.bash ? sync : later)((inner) => {
          const entries = new Map()
          let stopped = false
          const attach = (agent) => {
            if (stopped || entries.has(agent) || !gate(agent)) return
            const label = `${id}/${k}@${agent.id}`
            const fiber = agent.ctx.plugin({ name: `ops-attach-${id}-${k}`, apply(scoped) {
              probe.attached.add(label)
              scoped.effect(() => () => probe.attached.delete(label))
            } })
            entries.set(agent, fiber)
          }
          const detach = (agent) => { entries.get(agent)?.dispose(); entries.delete(agent) }
          const attaches = events.includes('agent/created')
          // 同原插件的 reconcile: 撤下门不再放行的, 挂上现有的、门放行的
          const reconcile = () => {
            if (stopped || !attaches) return
            for (const agent of [...entries.keys()]) if (!gate(agent)) detach(agent)
            for (const agent of inner.get('agents')?.list?.() ?? []) attach(agent)
          }
          let sessionSeen = false
          for (const e of events) {
            if (e === 'agent/created') inner.on(e, ({ agent }) => attach(agent))
            else if (e === 'agent/disposed') inner.on(e, ({ agent }) => detach(agent))
            else if (e === 'system-prompt/assemble') inner.on(e, async (_a, _c, next) => next())
            else if (e === 'session/event' && !sessionSeen) { sessionSeen = true; inner.on(e, () => reconcile()) }
            else inner.on(e, () => {})
          }
          if (opts.ptc) inner.get('ptcRuntime')
          if (opts.bash) {
            // 调用期读的服务 (原插件在协调时读),再在回调里 inject 三组 (嵌套的 fiber)
            inner.get('sandboxPolicy'); inner.get('sandbox'); inner.get('subprocess')
            probe.order.push(`enter ${id}/bash`)
            inner.effect(() => () => probe.order.push(`leave ${id}/bash`))
            for (const [tag, ds] of [['sandbox', ['sandbox']], ['jobs', ['jobs']], ['authority', ['sandboxPolicy', 'subprocess']]]) {
              inner.inject(ds, (nested) => {
                const key = `${id}/${tag}`
                probe.nested.add(key); probe.order.push(`enter ${key}`)
                nested.effect(() => () => { probe.nested.delete(key); probe.order.push(`leave ${key}`) })
              })
            }
          }
          if (events.includes('agent/created')) for (const agent of inner.get('agents')?.list?.() ?? []) attach(agent)
          if (section) {
            const n = (state.ordinals.get(section) ?? 0) + 1
            state.ordinals.set(section, n)
            const sectionName = n === 1 ? section : `${section}:${n}`
            inner.effect(() => inner.systemPrompt.section({ name: sectionName, order: 3250, interpolate: false, text: () => '' }))
          }
          if (opts.dispatch) {
            inner.on('internal/dispatch', (_type, name, args) => {
              if (name === 'tools/change') probe.dispatch.push([`${id}/${k}`, args])
            }, { prepend: true, global: true })
          }
          inner.effect(() => ctx.on('dsh-ops/modes', () => { probe.modes++; reconcile() }))
          inner.effect(() => () => {
            stopped = true
            for (const agent of [...entries.keys()]) detach(agent)
          })
        }))
      })
}

// 同原插件 settings/merged.js、presets/config.js、settings/companion.js (只有开关; 别的键不认)
const MODES = ['minimal', 'standard', 'ptc', 'ops-ptc', 'cordis']
const flag = (o, k, d) => (typeof o?.[k] === 'boolean' ? o[k] : d)
export function resolveModeConfig(raw, mode) {
  return { bash: flag(raw, 'bash', true), hidePwsh: flag(raw, 'hidePwsh', true), hideOfficialTools: flag(raw, 'hideOfficialTools', true),
    dynamicTools: flag(raw, 'dynamicTools', true), residentTools: mode !== 'minimal' && flag(raw, 'residentTools', true) }
}
export function resolveMergedConfig(raw = {}) {
  const g = raw.global ?? {}
  const out = {
    global: Object.fromEntries(['bash', 'hidePwsh', 'hideOfficialTools', 'dynamicTools'].map((k) => [k, flag(g, k, true)])),
    discovery: { enabled: flag(raw.discovery, 'enabled', true), config: {} },
    other: { raw: raw.other ?? {} },
  }
  for (const m of MODES) {
    const { enabled: _e, ...rest } = raw[m] ?? {}
    out[m] = { enabled: flag(raw[m], 'enabled', true), raw: rest, config: resolveModeConfig(rest, m) }
  }
  return out
}
export function effectiveMode(state, global, linked = false) {
  const raw = state.raw ?? {}
  return { ...raw, residentTools: state.config.residentTools, bash: flag(raw, 'bash', true) && global.bash,
    hidePwsh: flag(raw, 'hidePwsh', state.config.hidePwsh) && global.hidePwsh && !linked,
    hideOfficialTools: flag(raw, 'hideOfficialTools', true) && global.hideOfficialTools,
    dynamicTools: flag(raw, 'dynamicTools', true) && global.dynamicTools }
}
export const dynamicForMode = (state, global) => global.dynamicTools && flag(state.raw ?? {}, 'dynamicTools', true)
export const companionVersion = () => undefined

export async function apply(root) {
  root.effect(() => () => {})
  root.inject(['agentPresets'], (ctx) => {
    const registry = ctx.get('agentPresets')
    const slot = { disposed: false }
    ctx.effect(() => () => { slot.disposed = true; slot.release?.() })
    void (async () => {
      await tick()
      if (slot.disposed) return
      const release = await registry.register({ id: 'ops-ptc', plugins: [{ name: 'x' }] })
      slot.release = async () => { probe.presetReleased++; await release() }
    })()
  })
  await root.plugin({ name: 'dsh-ops/runtime-settings', apply(ctx) {
    ctx.inject(['typert', 'subprocess'], (inner) => {
      const service = { kind: 'ops-settings', disposed: false }
      inner.provide('opsSettings', service)
      inner.typert.register({ package: 'dsh-ops', face: 'host', schemas: [], invocations: [] })
      inner.effect(() => () => { service.disposed = true })
    })
  } })
  // 同原插件: 每个模式一个 consumer-<模式>, 按整份配置算 effective (改写的引擎不跑它们, 由程序的包装按模式获取)
  const config = resolveMergedConfig({})
  for (const mode of MODES) {
    const state = config[mode]
    const effective = resolveModeConfig(effectiveMode(state, config.global), mode)
    await root.plugin({ name: `dsh-ops/consumer-${mode}`, apply(ctx) {
      applyResolvedMode(ctx, effective, mode, { enabled: state.enabled, discovery: config.discovery, dynamic: dynamicForMode(state, config.global) })
    } })
  }
}
