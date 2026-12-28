// 由 run.mjs 装进 cordis-check 的 src/exec.mjs 的一份副本 (不改它的文件; 副本在 root 与 host 建好之后多一行)。
// 记下: 每次经宿主桩的调用 (登记、查表) 发生时, 调用者的 fiber 在什么状态、又过一轮事件循环是否还在加载, 以及全部状态变化。
import fs from 'node:fs'

const STATES = ['PENDING', 'LOADING', 'ACTIVE', 'FAILED', 'DISPOSED', 'UNLOADING']
const calls = [], status = []
const fibers = new Map() // uid -> { name, owner, asyncApply }
const now = () => Math.round(performance.now() * 100) / 100

globalThis[Symbol.for('publish.probe')] = (root, world, host) => {
  const AsyncFunction = (async () => {}).constructor
  const know = (f) => {
    if (f.uid == null || fibers.has(f.uid)) return
    const cb = f.runtime?.callback
    fibers.set(f.uid, { name: f.name, owner: world.owner(f.ctx), parent: f.parent?.fiber?.uid ?? null, asyncApply: cb instanceof AsyncFunction })
  }
  root.on('internal/plugin', (f) => know(f))
  const uids = new WeakMap()
  root.on('internal/status', (f, old) => {
    know(f)
    if (f.uid != null) uids.set(f, f.uid)
    status.push({ uid: f.uid ?? uids.get(f) ?? null, name: f.name, from: STATES[old], to: STATES[f.state], t: now(), at: calls.length })
  })
  const note = (kind, site, ctx, detail) => {
    const f = ctx?.fiber
    if (f) know(f)
    const e = { kind, site, detail: typeof detail === 'string' ? detail : undefined, owner: ctx ? world.markedOwner(ctx) : '?', uid: f?.uid ?? null,
      fiber: f?.name, state: f ? STATES[f.state] : null, t: now(), where: world.locate?.().where }
    calls.push(e)
    // 过一轮事件循环 (微任务都走完) 还在加载: 加载里有真正的等待
    if (f && e.state === 'LOADING') setImmediate(() => { e.later = STATES[f.state] }).unref()
    // 登记之后到离开加载之间的微任务数: 同步的 apply 是一个固定的小数, 更大说明登记之后还有 await (桩的回答是立刻的,
    // 真的宿主上可能要等很久)
    if (f && e.state === 'LOADING') (async () => { let n = 0; while (STATES[f.state] === 'LOADING' && n < 500) { await null; n++ } e.micro = n })()
  }
  const hit = world.hit
  world.hit = function (site, ctx, detail, life) { note('call', site, ctx, detail); return hit.call(this, site, ctx, detail, life) }
  // 没有桩的服务: 调用者不知道, 按读服务时的 ctx 记
  const readers = new Map()
  root.on('internal/get', (ctx, name, error, next) => { readers.set(name, ctx); return next() })
  const push = world.unmodeled.push
  world.unmodeled.push = function (m) { note('generic', m, readers.get(String(m).split('.')[0])); return push.call(this, m) }
  // 查表: 桩的 get、getAll 答空, 不经 hit
  const T = host.classes.tools.prototype, W = host.classes.webServer.prototype
  for (const m of ['get', 'getAll']) { const o = T[m]; T[m] = function (...a) { note('lookup', `tools.${m}`, this.ctx, a[0]); return o.apply(this, a) } }
  { const o = W.getOrigin; W.getOrigin = function () { note('lookup', 'webServer.getOrigin', this.ctx); return o.call(this) } }
  { const d = Object.getOwnPropertyDescriptor(W, 'port'); Object.defineProperty(W, 'port', { ...d, get() { note('lookup', 'webServer.port', this.ctx); return d.get.call(this) } }) }
  process.on('exit', () => fs.writeFileSync(process.env.CORDIS_CHECK_PUBLISH_OUT, JSON.stringify({ calls, status, fibers: [...fibers].map(([uid, f]) => ({ uid, ...f })) })))
}
