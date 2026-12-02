// linear.mjs — 服务操作的线性一致性测试 (research/verification.md T3, DESIGN D6 的逻辑原子性).
//
// 几个并发客户端对一个带 await 的 key-value 服务发随机的 set/unset/get, 记下每个操作的调用与返回时刻,
// 再用 Wing–Gong 的回溯 (带记忆) 判定这段历史能否排成一个合法的顺序执行: 顺序规格就是 Map 的 set/delete/get,
// 与 theories/Services/Registry.v 的 run 一致 (登记即写, 撤销即删, 查找即读)。
//
//   node linear.mjs [轮数]            对照组: fixtures/linear/stores.mjs 的 SnapshotStore (应被抓到) 与 QueuedStore (应通过)
//   node --import ./register.mjs linear.mjs --credentials [轮数]
//                                      dsh 真实的 credentials-local (需要 deepseek-harness 装好 yaml 与 chokidar)
// 结果写到 reports/linear.md; 找到违例时给出最短的那段历史。
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { SnapshotStore, QueuedStore } from './fixtures/linear/stores.mjs'

const here = path.dirname(fileURLToPath(import.meta.url))
const args = process.argv.slice(2)
const real = args.includes('--credentials')
const ROUNDS = Number(args.find((a) => /^\d+$/.test(a)) ?? 300)

// 可复现的随机数
function mulberry(seed) { return () => { seed |= 0; seed = (seed + 0x6D2B79F5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296 } }

// 一段历史: clients 个客户端, 每个顺序地发 perClient 个操作, 客户端之间并发
async function history(store, rnd, clients, perClient, keys) {
  let clock = 0
  const h = []
  await Promise.all(Array.from({ length: clients }, async (_, c) => {
    for (let i = 0; i < perClient; i++) {
      const k = keys[Math.floor(rnd() * keys.length)]
      const r = rnd()
      const op = r < 0.45 ? { f: 'set', k, v: `${c}.${i}` } : r < 0.6 ? { f: 'unset', k } : { f: 'get', k }
      const e = { c, ...op, inv: clock++ }
      h.push(e)
      const out = await store[op.f](...(op.f === 'set' ? [k, op.v] : [k]))
      e.ret = clock++
      if (op.f === 'get') e.out = out
    }
  }))
  return h
}

// Wing–Gong: 能否按"返回早于调用则先后有序"排成合法的顺序执行
function linearizable(h) {
  const n = h.length
  const memo = new Set()
  const step = (state, e) => {
    if (e.f === 'set') return [true, { ...state, [e.k]: e.v }]
    if (e.f === 'unset') { const s = { ...state }; delete s[e.k]; return [true, s] }
    return [state[e.k] === e.out, state]
  }
  const go = (done, state) => {
    if (done.every(Boolean)) return true
    const key = done.map((d) => (d ? 1 : 0)).join('') + JSON.stringify(state)
    if (memo.has(key)) return false
    memo.add(key)
    // 可以排在下一个的: 没做过, 且没有别的未做操作在它调用之前就已返回
    const minRet = Math.min(...h.filter((_, i) => !done[i]).map((e) => e.ret))
    for (let i = 0; i < n; i++) {
      if (done[i] || h[i].inv > minRet) continue
      const [ok, next] = step(state, h[i])
      if (!ok) continue
      done[i] = true
      if (go(done, next)) return true
      done[i] = false
    }
    return false
  }
  return go(new Array(n).fill(false), {})
}

async function trial(name, make) {
  let bad = null, ran = 0, hits = 0, ops = 0
  for (let r = 0; r < ROUNDS; r++) {
    const rnd = mulberry(1000 + r)
    const clients = 2 + (r % 2), perClient = 2 + (r % 3)
    const store = await make(rnd)
    const h = await history(store, rnd, clients, perClient, ['a', 'b'])
    ran++
    ops += h.length
    hits += h.filter((e) => e.f === 'get' && e.out !== undefined).length
    if (store.dispose) await store.dispose()
    if (!linearizable(h) && (bad === null || h.length < bad.length)) bad = h
  }
  return { name, ran, bad, hits, ops }
}

const show = (h) => h.slice().sort((x, y) => x.inv - y.inv)
  .map((e) => `  c${e.c} [${e.inv},${e.ret}] ${e.f}(${e.k}${e.f === 'set' ? `, ${e.v}` : ''})${e.f === 'get' ? ` -> ${e.out ?? '∅'}` : ''}`).join('\n')

async function credentials() {
  let Provider, Context
  try {
    ;({ LocalCredentialProvider: Provider } = await import('@deepseek-ai/dsh-credentials-local'))
    ;({ Context } = await import('@deepseek-ai/cordis'))
  } catch (e) { return { skip: `cannot load credentials-local: ${e.message}` } }
  return trial('credentials-local (dsh)', async () => {
    const home = fs.mkdtempSync(path.join(os.tmpdir(), 'linear-cred-'))
    const root = new Context()
    const fork = root.plugin(Provider, { path: path.join(home, 'credentials.yaml'), dshHome: home, watch: false })
    await fork
    const svc = root.get('credentials') ?? root.credentials
    return {
      set: (k, v) => svc.set(k, v), unset: (k) => svc.unset(k),
      get: async (k) => (await svc.resolve(k))?.value,
      dispose: async () => { await fork.dispose?.(); fs.rmSync(home, { recursive: true, force: true }) },
    }
  })
}

const results = real ? [await credentials()]
  : [await trial('SnapshotStore (read, await, write back)', async (rnd) => new SnapshotStore(rnd)),
     await trial('QueuedStore (one operation chain)', async (rnd) => new QueuedStore(rnd))]
const md = ['# 线性一致性测试 (checker/linear.mjs)', '', `每个对象 ${ROUNDS} 段随机历史, 2–3 个并发客户端, 每个 2–4 个操作, 两个键。读到值的 get 个数一并列出, 说明历史确实观察到了写。`, '']
for (const r of results) {
  if (r.skip) { md.push(`- ${r.skip}`); console.log(r.skip); continue }
  const line = (r.bad ? `${r.name}: NOT linearizable (shortest violating history: ${r.bad.length} operations)` : `${r.name}: linearizable in all ${r.ran} histories`) + ` (${r.ops} operations, ${r.hits} gets saw a value)`
  console.log(line); md.push(`## ${r.name}`, '', (r.bad ? `不可线性化。最短的违例历史 (${r.bad.length} 个操作, [调用, 返回] 为逻辑时刻):` : `${r.ran} 段历史全部可线性化。`) + ` 共 ${r.ops} 个操作, ${r.hits} 个 get 读到了值。`, '')
  if (r.bad) md.push('```', show(r.bad), '```', '')
  if (r.bad) console.log(show(r.bad))
}
fs.mkdirSync(path.join(here, 'reports'), { recursive: true })
fs.writeFileSync(path.join(here, 'reports', real ? 'linear-credentials.md' : 'linear.md'), md.join('\n') + '\n')
