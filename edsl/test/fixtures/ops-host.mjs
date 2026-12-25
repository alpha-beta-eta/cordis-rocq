// dsh-ops 改写的本地测试 (ops.mjs、ops-win.mjs) 共用的桩宿主: 真实的 Cordis, 宿主服务是桩.
import { Context } from '@deepseek-ai/cordis'
import { STATES, FIBER_EVENT, dshRoot, gone, listeners as listenerCount, stateName } from '../gen.mjs'

const turn = () => new Promise((r) => setImmediate(r))
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })

export const base = (n) => n.replace(/:\d+$/, '')

export function host() {
  const root = dshRoot()
  const fibers = new Set()
  root.on(FIBER_EVENT, (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 400; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia && STATES[f.state] !== 'LOADING')) return
      await new Promise((r) => setTimeout(r, 20))
    }
    throw new Error('Cordis did not settle')
  }
  // systemPrompt.section: 段名唯一, 重名抛错 (同 dsh 的 systemPrompt). taken 里的族名当作已被占 (实例序号只增不减,
  // 测试猜不到下一个序号, 所以整族占住)
  const sections = new Map()
  const taken = new Set()
  const systemPrompt = {
    getSectionOrder: () => 500,
    section(def) {
      if (sections.has(def.name) || taken.has(base(def.name))) throw new Error(`prompt section "${def.name}" is already registered`)
      sections.set(def.name, def)
      return () => { if (sections.get(def.name) === def) sections.delete(def.name) }
    },
  }
  // typert.register: package+face 唯一, owned (这里交回 disposer)
  const typerts = new Map()
  const typert = {
    register(c) {
      const k = `${c.package}/${c.face}`
      if (typerts.has(k)) throw new Error(`typert: ${k} is already registered`)
      typerts.set(k, c)
      return () => { if (typerts.get(k) === c) typerts.delete(k) }
    },
  }
  // agentPresets.register: 异步, 交回 release 的 promise
  const presets = new Map()
  const agentPresets = {
    async register(def) {
      if (presets.has(def.id)) throw new Error(`Duplicate agent preset: ${def.id}`)
      presets.set(def.id, def)
      return async () => { if (presets.get(def.id) === def) presets.delete(def.id) }
    },
  }
  // agents: 活着的 agent; 每个 agent 的上下文是根上一个插件的 ctx (原插件对它调 agent.ctx.plugin)
  const live = new Map()
  const agents = { list: () => [...live.values()] }
  // preset: 会话头的 agentPreset (桩的 agentPresets 没有 composedPreset、会话投影答 undefined, 所以预设看它)
  const createAgent = async (id, preset) => {
    let agent
    const session = { header: preset === undefined ? {} : { agentPreset: preset } }
    const owner = root.plugin({ name: `agent-${id}`, apply: (ctx) => { agent = { id, ctx, session }; live.set(id, agent) } })
    await settle()
    root.emit('agent/created', { agent })
    await settle()
    return { agent, end: async () => { live.delete(id); root.emit('agent/disposed', { agent }); await owner.dispose(); await settle() } }
  }
  // 会话选了别的预设 (同 dsh: 改会话状态, 再发 session/event)
  const select = async (agent, preset) => {
    agent.session.header.agentPreset = preset
    root.emit('session/event', agent.session, { type: 'agent-preset/selected' })
    await settle()
  }
  // 五个 agent, 各选一个模式的预设 (同真实宿主上的 ops-life 场景)
  const PRESETS = { s: 'standard', o: 'ops-ptc', c: 'cordis', m: 'minimal', p: 'ptc' }
  const createFive = async () => {
    const made = {}
    for (const [k, preset] of Object.entries(PRESETS)) made[k] = await createAgent(`a-${k}`, preset)
    return { ...made, end: async () => { for (const a of Object.values(made)) await a.end() } }
  }
  const tools = { ctx: { root }, register: () => () => {}, get: () => undefined }
  const values = {
    tools, systemPrompt, typert, agentPresets, agents,
    subprocess: { spawn: () => { throw new Error('no subprocess in the test') } },
    sandboxPolicy: { kind: 'policy-1' },
    sessionProjections: { stateOf: () => undefined },
    ptcRuntime: {},
    sandbox: { confine: true }, // Windows 上的会话 Bash 读它 (ops-win.mjs)
    jobs: { kind: 'jobs-1' },
  }
  const svc = {}
  for (const [k, v] of Object.entries(values)) svc[k] = root.plugin(provider(k, v))
  const listeners = (ev) => listenerCount(root, ev)
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && !gone(f))
  // 有可选依赖的插件是外壳加内层 (适配层的 makeShell), 看最内层的那个
  const state = (n) => stateName(named(n).at(-1), n)
  const reprovide = async (k, v = values[k]) => {
    svc[k].dispose()
    await settle()
    svc[k] = root.plugin(provider(k, v))
    await settle()
  }
  // 撤下一个宿主服务 (之后 restore 再提供)
  const withdraw = async (k) => { svc[k].dispose(); await settle() }
  const restore = async (k) => { svc[k] = root.plugin(provider(k, values[k])); await settle() }
  return { root, settle, sections, taken, typerts, presets, live, createAgent, createFive, select, values, listeners, named, state, reprovide, withdraw, restore }
}
