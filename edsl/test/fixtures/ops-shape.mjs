// dsh-ops 0.5.5 的形状替身 (edsl/test/ops.mjs 用;OPS_ORIG 指向它)。真实的 dsh-ops 要宿主的内部模块
// (@deepseek-ai/dsh-scope、dsh-app-boot 等),在桩上跑不起来,它在真实宿主上对照 (checker/real/run-ops.sh)。
// 这里照它的生命周期结构写一个同形的插件,改写的程序与引擎按它记下的清单检查,所以形状必须相同:
//   - async apply:root 上一个 effect、inject(['agentPresets']) (预设在回调结束之后异步登记)、依次 await host.plugin
//     六个子插件;子插件同步加入模式表 (发 dsh-ops/modes,键是 ctx.root) 再 inject 回调;
//   - 回调 async (先等一拍,同原插件 await loadScopes):登记监听器、提示段 (族名加按 ctx.root 计的实例序号)、
//     provide、typert;[tools] 回调还听元层 internal/dispatch (prepend, global);
//   - agent/created 时对 agent 调 agent.ctx.plugin 建子 fiber (原插件在里面登记工具),清理时 dispose;
//   - 门在调用期读 consumer 的 ctx.get('agentPresets')、ctx.get('sessionProjections'),回调里读 ctx.get('agents')。
// probe 记下发生了什么,测试读它 (与改写的引擎 import 的是同一个模块实例)。
export const name = 'dsh-ops'
export const probe = {
  modes: 0, // 门收到的 dsh-ops/modes 次数
  dispatch: [], // 各 [tools] 回调收到的 (标签, args 数组)
  attached: new Set(), // 活着的 agent 子 fiber
  presetReleased: 0,
  gateReads: new Set(),
  consumers: {}, // 各 consumer 的 ctx (测试经它发 dsh-ops/modes)
}
const T4 = ['tools', 'systemPrompt', 'sandboxPolicy', 'subprocess']
const NATIVE = ['agent/created', 'agent/disposed', 'session/disposed', 'session/event', 'session/event', 'system-prompt/assemble']
const PTC = [...NATIVE, 'system-prompt/change']
const REPL = ['agent/created', 'agent/disposed', 'session/event']
const PLAN = {
  'consumer-minimal': [[T4, NATIVE, 'dsh-ops:discovery-tools']],
  'consumer-standard': [[T4, NATIVE, 'dsh-ops:repository-tooling:mode-standard'], [T4, NATIVE, 'dsh-ops:discovery-tools'], [['tools'], REPL, null]],
  'consumer-ptc': [[T4, PTC, 'dsh-ops:repository-tooling:mode-ptc', 'ptc']],
  'consumer-ops-ptc': [[T4, PTC, 'dsh-ops:repository-tooling:mode-ptc', 'ptc']],
  'consumer-cordis': [[T4, NATIVE, 'dsh-ops:repository-tooling:mode-cordis'], [T4, NATIVE, 'dsh-ops:discovery-tools'], [['tools'], REPL, null]],
}
const roots = new WeakMap() // 同原插件:按 ctx.root 分的共享状态 (模式表、段的实例序号)
const stateOf = (ctx) => {
  const key = ctx.root ?? ctx
  if (!roots.has(key)) roots.set(key, { modes: new Set(), ordinals: new Map() })
  return roots.get(key)
}
const tick = () => new Promise((r) => setTimeout(r, 1))

function consumer(id) {
  return {
    name: `dsh-ops/${id}`,
    apply(ctx) {
      const state = stateOf(ctx)
      probe.consumers[id] = ctx
      state.modes.add(id)
      ctx.emit('dsh-ops/modes')
      ctx.effect(() => () => { state.modes.delete(id); ctx.emit('dsh-ops/modes') })
      const gate = (agent) => {
        // 同原插件的 modeGate:在 consumer 的 ctx 上调用期读
        if (ctx.get('agentPresets')) probe.gateReads.add('agentPresets')
        if (ctx.get('sessionProjections')) probe.gateReads.add('sessionProjections')
        return Boolean(agent)
      }
      PLAN[id].forEach(([deps, events, section, ptc], k) => {
        ctx.inject(deps, async (inner) => {
          await tick()
          const entries = new Map()
          let stopped = false
          const attach = (agent) => {
            if (stopped || entries.has(agent) || !gate(agent)) return
            const fiber = agent.ctx.plugin({ name: `ops-attach-${id}-${k}`, apply(scoped) {
              probe.attached.add(scoped)
              scoped.effect(() => () => probe.attached.delete(scoped))
            } })
            entries.set(agent, fiber)
          }
          const detach = (agent) => { entries.get(agent)?.dispose(); entries.delete(agent) }
          for (const e of events) {
            if (e === 'agent/created') inner.on(e, ({ agent }) => attach(agent))
            else if (e === 'agent/disposed') inner.on(e, ({ agent }) => detach(agent))
            else if (e === 'system-prompt/assemble') inner.on(e, async (_a, _c, next) => next())
            else inner.on(e, () => {})
          }
          if (ptc) inner.get('ptcRuntime')
          for (const agent of inner.get('agents')?.list?.() ?? []) attach(agent)
          if (section) {
            const n = (state.ordinals.get(section) ?? 0) + 1
            state.ordinals.set(section, n)
            const sectionName = n === 1 ? section : `${section}:${n}`
            inner.effect(() => inner.systemPrompt.section({ name: sectionName, order: 3250, interpolate: false, text: () => '' }))
          }
          if (deps.length === 1) {
            inner.on('internal/dispatch', (_type, name, args) => {
              if (name === 'tools/change') probe.dispatch.push([`${id}/${k}`, args])
            }, { prepend: true, global: true })
          }
          inner.effect(() => ctx.on('dsh-ops/modes', () => { probe.modes++ }))
          inner.effect(() => () => {
            stopped = true
            for (const agent of [...entries.keys()]) detach(agent)
          })
        })
      })
    },
  }
}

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
  for (const id of Object.keys(PLAN)) await root.plugin(consumer(id))
}
