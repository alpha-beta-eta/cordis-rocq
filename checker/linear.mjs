// linear.mjs — 服务操作的逻辑原子性测试 (DESIGN D6; docs/research/verification.md T3)。
//
// D6 要求每个服务操作相对抽象状态逻辑原子: 有唯一的线性化点, 在那一点按规格作用, 点外看不出任何中间状态;
// 它给出的逆同样如此。在 Node 里归结为三条可检查的条件:
//   1. 对状态的修改集中在一个同步片段 (典型错误: 先读、await、再按旧值写回, 丢失更新);
//   2. 操作执行期间不调用会重入同一服务、看到中间状态的回调 (典型错误: 批量修改做到一半就通知监听器);
//   3. 逆满足同样两条。
// 这里用历史检验三条的可观察后果: 几个并发客户端对服务发随机的写 (set、unset、update、deleteMany) 与读, 记下每个
// 操作的调用与返回时刻; 提交时同步调用的监听器 (domain/changed 一类) 与 update 的回调函数里再读这个服务、有时再写,
// 这些重入的操作也记进同一段历史; 存储介质随机延迟, 也随机写失败 (失败的操作必须没有效果)。然后用 Wing–Gong
// 回溯判定整段历史能否排成一个合法的顺序执行。规格就是一张 Map (theories/Services/Registry.v 的 run 的读法)。
// 逆在这里就是同一组操作 (写的逆是写回旧值或删除), 所以第 3 条随第 1、2 条一起测。
//
//   node linear.mjs [轮数]                       对照组 (fixtures/linear/stores.mjs): SnapshotStore 违反条件 1,
//                                                EagerBatchStore 违反条件 2, QueuedStore 应当通过
//   node --import ./register.mjs linear.mjs --storage [轮数]
//                                                dsh 的 storage-domain 表 (KvTable), 介质是带延迟与写失败的内存实现
//   CHECK_REAL_DEPS=1 node --import ./register.mjs linear.mjs --credentials [轮数]
//                                                dsh 的 credentials-local (要真的 yaml 与 chokidar, 见 README)
//   node --import ./register.mjs linear.mjs --webserver [轮数]
//                                                dsh 的 webServer 的具名路由 (register 与它的 disposer); 读经 readResource,
//                                                资源里随机延迟. 没有提交时的监听器, 条件 2 是空的
//   node --import ./register.mjs linear.mjs --tools [轮数]
//                                                dsh 的 tools 服务 (register 的逆即 unregister); 写是 add: 名字已登记即失败.
//                                                tools/change 的监听器里重入读工具表、有时再登记, 测通知时机 (条件 2)
// 结果写到 reports/linear*.md; 找到违例时给出最短的那段历史。
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { SnapshotStore, QueuedStore, EagerBatchStore } from './fixtures/linear/stores.mjs'

const here = path.dirname(fileURLToPath(import.meta.url))
const args = process.argv.slice(2)
const ROUNDS = Number(args.find((a) => /^\d+$/.test(a)) ?? 300)
const KEYS = ['a', 'b', 'c']
const pause = (rnd) => new Promise((r) => (rnd() < 0.5 ? setImmediate(r) : setTimeout(r, Math.floor(rnd() * 3))))

function mulberry(seed) { return () => { seed |= 0; seed = (seed + 0x6D2B79F5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296 } }

// ---- 历史
// 目标 (target): { name, ops: 支持的写, async make(rnd, hooks) -> store }
//   store: set(k, v), unset(k), get(k) (可异步), peek(k) (同步读, 给重入的读用), update?(k, tag), deleteMany?(ks), dispose?()
//   hooks.changed(): 服务提交后同步调用的监听器;  hooks.inUpdate(): update 的回调函数里
async function history(target, rnd, clients, perClient) {
  let clock = 0, nestedLeft = 3
  const h = []
  const pending = []
  const pick = () => KEYS[Math.floor(rnd() * KEYS.length)]
  const begin = (c, op) => { const e = { c, ...op, inv: clock++ }; h.push(e); return e }
  const done = (e, out, err) => { if (err !== undefined) e.err = String(err?.code ?? err?.message ?? err); else e.out = out; e.ret = clock++ }
  const call = async (c, op, f) => { const e = begin(c, op); try { done(e, await f()) } catch (err) { done(e, undefined, err ?? 'error') } }
  const callSync = (c, op, f) => { const e = begin(c, op); try { done(e, f()) } catch (err) { done(e, undefined, err ?? 'error') } }
  let store
  // 重入: 同步地读刚改的键, 再读另一个键 (两次读之间若看到批量操作的一半, 就排不进任何顺序执行);
  // 偶尔再发一个写 (不等它)
  const reenter = (who, changed) => {
    if (!store) return
    if (rnd() < 0.8) {
      const k1 = changed ?? pick(), k2 = KEYS.filter((x) => x !== k1)[Math.floor(rnd() * (KEYS.length - 1))]
      callSync(who, { f: 'get', k: k1 }, () => store.peek(k1))
      callSync(who, { f: 'get', k: k2 }, () => store.peek(k2))
    }
    if (nestedLeft > 0 && rnd() < 0.25) {
      nestedLeft--
      const k = pick(), v = `${who}${clock}`
      const f = target.ops.includes('add') ? 'add' : 'set'
      pending.push(call(who, { f, k, v }, () => store[f](k, v)))
    }
  }
  store = await target.make(rnd, { changed: (k) => reenter('L', k), inUpdate: (k) => reenter('U', k) })
  await Promise.all(Array.from({ length: clients }, async (_, c) => {
    for (let i = 0; i < perClient; i++) {
      const r = rnd(), k = pick()
      if (r < 0.35) { const v = `${c}.${i}`, f = target.ops.includes('add') ? 'add' : 'set'; await call(c, { f, k, v }, () => store[f](k, v)) }
      else if (r < 0.47) await call(c, { f: 'unset', k }, () => store.unset(k))
      else if (r < 0.62 && target.ops.includes('update')) await call(c, { f: 'update', k, v: `+${c}${i}` }, () => store.update(k, `+${c}${i}`))
      else if (r < 0.72 && target.ops.includes('deleteMany')) {
        const k1 = pick(), ks = [k1, KEYS.filter((x) => x !== k1)[Math.floor(rnd() * (KEYS.length - 1))]]
        await call(c, { f: 'deleteMany', ks }, () => store.deleteMany(ks))
      } else await call(c, { f: 'get', k }, () => store.get(k))
    }
  }))
  while (pending.length) await pending.shift()
  if (store.dispose) await store.dispose()
  return h
}

// ---- 规格与 Wing–Gong
// 失败的写 (err) 必须没有效果; update 在键不在时必须失败; unset 若返回布尔值, 要等于键原来在不在
function step(state, e) {
  // add: 键已在即失败 (失败没有效果), 键不在即加上
  if (e.f === 'add') {
    const has = Object.hasOwn(state, e.k)
    if (e.err !== undefined) return has ? state : null
    return has ? null : { ...state, [e.k]: e.v }
  }
  if (e.err !== undefined) return e.f === 'get' ? null : state
  switch (e.f) {
    case 'set': return { ...state, [e.k]: e.v }
    case 'unset': {
      if (typeof e.out === 'boolean' && e.out !== Object.hasOwn(state, e.k)) return null
      const s = { ...state }; delete s[e.k]; return s
    }
    case 'get': return state[e.k] === e.out ? state : null
    case 'update': {
      if (!Object.hasOwn(state, e.k)) return null
      const v = state[e.k] + e.v
      return e.out === v ? { ...state, [e.k]: v } : null
    }
    case 'deleteMany': {
      const present = [...new Set(e.ks)].filter((k) => Object.hasOwn(state, k))
      if (e.out !== present.length) return null
      const s = { ...state }; for (const k of present) delete s[k]; return s
    }
  }
  return null
}

function linearizable(h) {
  const n = h.length
  const memo = new Set()
  const go = (done, state) => {
    if (done.every(Boolean)) return true
    const key = done.map((d) => (d ? 1 : 0)).join('') + JSON.stringify(state)
    if (memo.has(key)) return false
    memo.add(key)
    const minRet = Math.min(...h.filter((_, i) => !done[i]).map((e) => e.ret))
    for (let i = 0; i < n; i++) {
      if (done[i] || h[i].inv > minRet) continue
      const next = step(state, h[i])
      if (next === null) continue
      done[i] = true
      if (go(done, next)) return true
      done[i] = false
    }
    return false
  }
  return go(new Array(n).fill(false), {})
}

async function trial(target) {
  let bad = null, ran = 0, ops = 0, hits = 0, nested = 0, failed = 0
  for (let r = 0; r < ROUNDS; r++) {
    const rnd = mulberry(1000 + r)
    const h = await history(target, rnd, 2 + (r % 2), 2 + (r % 3))
    ran++; ops += h.length
    hits += h.filter((e) => e.f === 'get' && e.out !== undefined).length
    nested += h.filter((e) => typeof e.c === 'string').length
    failed += h.filter((e) => e.err !== undefined).length
    if (!linearizable(h) && (bad === null || h.length < bad.length)) bad = h
  }
  return { name: target.name, ran, bad, ops, hits, nested, failed, add: target.ops.includes('add') }
}

const show = (h) => h.slice().sort((x, y) => x.inv - y.inv).map((e) => {
  const who = typeof e.c === 'string' ? ({ L: 'listener', U: 'update fn' })[e.c] : `c${e.c}`
  const a = e.f === 'deleteMany' ? `[${e.ks}]` : `${e.k}${e.v !== undefined ? `, ${e.v}` : ''}`
  const out = e.err !== undefined ? ` !! ${e.err}` : e.out !== undefined ? ` -> ${JSON.stringify(e.out)}` : ''
  return `  ${who.padEnd(9)} [${e.inv},${e.ret}] ${e.f}(${a})${out}`
}).join('\n')

// ---- 目标
const fixture = (name, Store) => ({
  name, ops: ['update', 'deleteMany'],
  async make(rnd, hooks) {
    const s = new Store(rnd)
    s.listen((k) => hooks.changed(k))
    const update = s.update.bind(s)
    s.update = (k, tag) => update(k, tag)
    s.peek = (k) => s.map.get(k)
    return s
  },
})

// dsh 的 storage-domain: DomainFacility 打开一个只有一张表的域; 介质是内存实现, 每次写随机延迟, 10% 失败
async function storageTarget() {
  let mod
  try { mod = await import('@deepseek-ai/dsh-storage-domain') } catch (e) { return { skip: `cannot load storage-domain: ${e.message}` } }
  const { DomainFacility, defineDomain, domainTable } = mod
  const spec = defineDomain({ name: 'linear_check', version: 1, tables: { t: domainTable({ parse: (x) => x }) } })
  return {
    name: 'storage-domain KvTable (dsh)', ops: ['update', 'deleteMany'],
    async make(rnd, hooks) {
      const write = async () => { await pause(rnd); if (rnd() < 0.1) throw new Error('medium write failed') }
      const unit = {
        loadAll: async () => ({ tables: {}, global: null }),
        putRecord: write, deleteRecord: write, deleteRecords: write, setGlobal: write,
        close: async () => {},
      }
      const ctx = {
        storage: { backend: { get: () => ({ kv: { open: async () => unit } }) } },
        logger: { error() {}, warn() {}, info() {}, debug() {} },
        emit: (name, change) => { if (name === 'domain/changed') hooks.changed(change?.key) },
      }
      const domain = await new DomainFacility(ctx, { backend: 'mem', routes: {} }).open(spec)
      const t = domain.table('t')
      return {
        set: (k, v) => t.put(k, v),
        unset: (k) => t.delete(k),
        get: async (k) => t.get(k),
        peek: (k) => t.get(k),
        update: (k, tag) => t.update(k, (cur) => { hooks.inUpdate(k); return cur + tag }),
        deleteMany: (ks) => t.deleteMany(ks),
        dispose: () => domain.close(),
      }
    },
  }
}

// dsh 的 credentials-local: 只有 set/unset 与读; 监听器挂在 credentials/reference-updated 上
async function credentialsTarget() {
  let Provider, Context
  try {
    ;({ LocalCredentialProvider: Provider } = await import('@deepseek-ai/dsh-credentials-local'))
    ;({ Context } = await import('@deepseek-ai/cordis'))
  } catch (e) { return { skip: `cannot load credentials-local: ${e.message}` } }
  return {
    name: 'credentials-local (dsh)', ops: [],
    async make(rnd, hooks) {
      const home = fs.mkdtempSync(path.join(os.tmpdir(), 'linear-cred-'))
      const root = new Context()
      const fork = root.plugin(Provider, { path: path.join(home, 'credentials.yaml'), dshHome: home, watch: false })
      await fork
      const svc = root.get('credentials') ?? root.credentials
      // 提交之后同步分发的通知 (Credentials.fanOut); 监听器里的同步读走提供者的内存表 (resolve 本身返回 promise)
      root.on('credentials/reference-updated', (ref) => hooks.changed(ref))
      return {
        set: (k, v) => svc.set(k, v), unset: (k) => svc.unset(k),
        get: async (k) => (await svc.resolve(k))?.value,
        peek: (k) => svc.values.get(k),
        dispose: async () => { await fork.dispose?.(); fs.rmSync(home, { recursive: true, force: true }) },
      }
    },
  }
}

// dsh 的 tools 服务: 真实的 ToolsService 装在 Cordis 上, 根是 NativeToolRegistry, systemPrompt 是桩. add = register (名字已登记
// 即抛错), unset = 调 register 交回的 disposer (客户端按名字记着; 没有即返回 false), get = getAll() 里这个名字的 description.
// 监听器挂在 tools/change 上: register 与 disposer 都同步通知, 监听器里同步读工具表 (条件 2), 有时再登记一个 (重入的写)
async function toolsTarget() {
  let mod, Context
  try {
    mod = await import('@deepseek-ai/dsh-tools')
    ;({ Context } = await import('@deepseek-ai/cordis'))
  } catch (e) { return { skip: `cannot load tools: ${e.message}` } }
  // NativeToolRegistry 只按类型导出, 取源文件 (dsh 自己的根注册表插件也是这样建根的)
  let NativeToolRegistry
  try { ({ NativeToolRegistry } = await import('@deepseek-ai/dsh-tools/native-registry')) } catch (e) { return { skip: `cannot load the native registry: ${e.message}` } }
  const { ToolsService } = mod
  const tick = () => new Promise((r) => setImmediate(r))
  return {
    name: 'tools (dsh)', ops: ['add'],
    async make(rnd, hooks) {
      const root = new Context()
      root.plugin({ name: 'system-prompt-stub', apply: (ctx) => {
        ctx.provide('systemPrompt', { tools() {}, section() { return () => {} }, getSectionOrder: () => 0 })
      } })
      root.plugin(ToolsService)
      for (let i = 0; i < 20 && !root.get('tools'); i++) await tick()
      const svc = root.get('tools')
      if (!svc) throw new Error('tools service did not start')
      svc.setRoot(new NativeToolRegistry())
      const held = new Map()
      const def = (k, v) => ({ name: k, description: v, parameters: { type: 'object', properties: {} },
        output: { schema: { type: 'string' }, render: () => [] }, execute: async () => '' })
      const read = (k) => svc.getAll().find((t) => t.name === k)?.description
      let closing = false // 收尾时撤掉剩下的登记不算历史里的操作, 它引起的通知也不记
      root.on('tools/change', () => { if (!closing) hooks.changed() })
      return {
        add: (k, v) => { const d = svc.register(def(k, v)); held.set(k, d) },
        unset: (k) => { const d = held.get(k); if (!d) return false; held.delete(k); d(); return true },
        get: async (k) => read(k), peek: read,
        dispose: async () => { closing = true; for (const d of held.values()) d(); held.clear() },
      }
    },
  }
}

// dsh 的 webServer: 真实的 WebServer 装在 Cordis 上 (127.0.0.1, 端口由系统选). add = 注册路径 /k 的 exact 资源路由 (同一路径
// 已注册即抛错), unset = 调 register 交回的 disposer, get = readResource 读 /k: 200 时是资源交回的正文 (登记时的值), 404 是不在.
// 资源的回答随机延迟 (await 跨过别的客户端的注册与撤销), 选路由在 await 之前, 所以读的线性化点是选路由的那一刻.
async function webServerTarget() {
  let WebServer, Context
  try {
    ;({ WebServer } = await import('@deepseek-ai/dsh-host-webserver'))
    ;({ Context } = await import('@deepseek-ai/cordis'))
  } catch (e) { return { skip: `cannot load webserver: ${e.message}` } }
  const tick = () => new Promise((r) => setImmediate(r))
  return {
    name: 'webServer named routes (dsh)', ops: ['add'],
    async make(rnd) {
      const root = new Context()
      const fork = root.plugin(WebServer, { host: '127.0.0.1', port: 0 })
      for (let i = 0; i < 200 && !root.get('webServer'); i++) await tick()
      const svc = root.get('webServer')
      if (!svc) throw new Error('webServer did not start')
      const held = new Map()
      const peer = { signal: new AbortController().signal }
      const read = async (k) => {
        const res = await svc.readResource(new Request(`http://127.0.0.1/${k}`), peer)
        if (res.status === 404) return undefined
        if (res.status !== 200) throw new Error(`status ${res.status}`)
        return await res.text()
      }
      return {
        add: (k, v) => {
          const d = svc.register({ kind: 'exact', path: `/${k}`, auth: 'anonymous',
            resource: async () => { await pause(rnd); return new Response(v) } })
          held.set(k, d)
        },
        unset: (k) => { const d = held.get(k); if (!d) return false; held.delete(k); d(); return true },
        get: read,
        peek: () => { throw new Error('no reentrant reads: webServer has no commit listener') },
        dispose: async () => { for (const d of held.values()) d(); held.clear(); await fork.dispose?.() },
      }
    },
  }
}

const targets = args.includes('--storage') ? [await storageTarget()]
  : args.includes('--webserver') ? [await webServerTarget()]
  : args.includes('--tools') ? [await toolsTarget()]
  : args.includes('--credentials') ? [await credentialsTarget()]
  : [fixture('SnapshotStore (read, await, write back)', SnapshotStore),
     fixture('EagerBatchStore (notifies in the middle of a batch)', EagerBatchStore),
     fixture('QueuedStore (one chain, commit then notify)', QueuedStore)]
const results = []
for (const t of targets) results.push(t.skip ? t : await trial(t))

const md = ['# 逻辑原子性测试 (checker/linear.mjs)', '',
  `每个对象 ${ROUNDS} 段随机历史: 2–3 个并发客户端, 每个 2–4 个操作, 三个键; 提交时的监听器与 update 的回调里重入读写。`,
  '"重入" 是监听器或回调发起的操作个数, "失败" 是返回错误的写 (介质写失败或键不在), "读到值" 是读到写入值的 get 个数。', '']
for (const r of results) {
  if (r.skip) { md.push(`- ${r.skip}`); console.log(r.skip); continue }
  const stats = `${r.ops} operations, ${r.nested} reentrant, ${r.failed} failed, ${r.hits} gets saw a value`
  const line = (r.bad ? `${r.name}: NOT atomic (shortest violating history: ${r.bad.length} operations)` : `${r.name}: atomic in all ${r.ran} histories`) + ` (${stats})`
  console.log(line)
  md.push(`## ${r.name}`, '', (r.bad ? `不是逻辑原子的。最短的违例历史 (${r.bad.length} 个操作, [调用, 返回] 为逻辑时刻):` : `${r.ran} 段历史全部可线性化。`) +
    ` 共 ${r.ops} 个操作, 重入 ${r.nested} 个, 失败 ${r.failed} 个, ${r.hits} 个 get 读到了值。` +
    (r.add ? ' 写是 add (名字已登记即失败), 这里的失败都是名字已登记。' : ''), '')
  if (r.bad) { md.push('```', show(r.bad), '```', ''); console.log(show(r.bad)) }
}
const file = args.includes('--storage') ? 'linear-storage.md' : args.includes('--tools') ? 'linear-tools.md' : args.includes('--webserver') ? 'linear-webserver.md' : args.includes('--credentials') ? 'linear-credentials.md' : 'linear.md'
fs.mkdirSync(path.join(here, 'reports'), { recursive: true })
fs.writeFileSync(path.join(here, 'reports', file), md.join('\n') + '\n')
