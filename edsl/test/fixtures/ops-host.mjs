// dsh-ops 改写的本地测试 (ops.mjs、ops-win.mjs) 共用的桩宿主: 真实的 Cordis, 宿主服务是桩.
import { Context } from '@deepseek-ai/cordis'

const turn = () => new Promise((r) => setImmediate(r))
const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
const provider = (name, value) => ({ name: `stub-${name}`, apply: (ctx) => { ctx.provide(name, value) } })

export const base = (n) => n.replace(/:\d+$/, '')

export function host() {
  const root = new Context()
  const fibers = new Set()
  root.on('internal/plugin', (f) => fibers.add(f))
  const settle = async () => {
    for (let round = 0; round < 400; round++) {
      for (let i = 0; i < 5; i++) await turn()
      if ([...fibers].every((f) => !f.inertia && f.state !== 1)) return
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
  const createAgent = async (id) => {
    let agent
    const owner = root.plugin({ name: `agent-${id}`, apply: (ctx) => { agent = { id, ctx }; live.set(id, agent) } })
    await settle()
    root.emit('agent/created', { agent })
    await settle()
    return { agent, end: async () => { live.delete(id); root.emit('agent/disposed', { agent }); await owner.dispose(); await settle() } }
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
  const listeners = (ev) => (root.events._hooks?.[ev] ?? []).length
  const named = (n) => [...fibers].filter((f) => (f.runtime?.name ?? f.name) === n && f.uid !== null)
  // 有可选依赖的插件是外壳加内层 (适配层的 makeShell), 看最内层的那个
  const state = (n) => STATES[named(n).at(-1)?.state]
  const reprovide = async (k, v = values[k]) => {
    svc[k].dispose()
    await settle()
    svc[k] = root.plugin(provider(k, v))
    await settle()
  }
  return { root, settle, sections, taken, typerts, presets, live, createAgent, values, listeners, named, state, reprovide }
}
