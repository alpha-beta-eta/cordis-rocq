// 用法 (WSL, 仓库根目录下): FORK=/mnt/d/cordis-fork node edsl/test/resume-point.mjs [例数, 默认 300] [种子, 默认 1]
// fork 的 @cordisjs/freer 从哪里续上 (theories/Ext/RewindSaved.v, docs/extensions/UNDO-ZIPPER.md 第 7 节):
// 设前 n 条指令都不碰变了的键, 回卷以后从第 n 条 (从 0 数) 自己的节点续上, 都不碰就停在结尾。留下的指令不再执行, 也不再取它们的后继。
// 程序是随机的一串 put 与读, 每个节点记下"被执行"与"取了后继"。三种变化: 重启一个提供者;
// 撤掉一个提供者, 平静以后再撤掉另一个 (留下的指令也变了就撤得更深), 然后装回; 换掉没有指令碰过的键。
// 每行一个 JSON 只在不一致时输出, 最后一行是 summary。
import { pathToFileURL } from 'node:url'
import { readFileSync } from 'node:fs'

const FORK = process.env.FORK ?? '/mnt/d/cordis-fork'
const load = (p) => import(pathToFileURL(`${FORK}/packages/${p}/lib/index.js`).href)
const { Context, FiberState } = await load('core')
const { freer, I, inspect } = await load('freer')
const N = Number(process.argv[2] ?? 300), SEED = Number(process.argv[3] ?? 1)
const KEYS = ['a', 'b', 'c', 'd']

let seed = SEED >>> 0
const rnd = (n) => { // mulberry32
  seed = (seed + 0x6D2B79F5) >>> 0
  let t = Math.imul(seed ^ (seed >>> 15), seed | 1)
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61)
  return ((t ^ (t >>> 14)) >>> 0) % n
}
const settle = async () => { for (let i = 0; i < 60; i++) await new Promise((r) => setImmediate(r)) }
const service = (key) => ({ name: `p-${key}`, apply(ctx) { ctx.provide(key, { items: [] }) } })
const put = (key, v) => I.effect((ctx) => {
  const { items } = ctx[key]
  items.push(v)
  return { value: v, dispose: () => { items.splice(items.indexOf(v), 1) } }
}, `put ${key}`, [key])

// 从第 n 条续上时该看到的记录
const expected = (ops, n) => ops.slice(n).flatMap((_, i) => [`run ${n + i}`, `next ${n + i}`])
const first = (ops, ks) => { const n = ops.findIndex((o) => ks.includes(o.key)); return n < 0 ? ops.length : n }

const stat = { cases: 0, rewinds: 0, deeper: 0, pastRead: 0, whole: 0, atEnd: 0, bad: 0 }
for (let i = 0; i < N; i++) {
  const used = KEYS.slice(0, 3) // d 声明了但没有指令碰它
  const ops = Array.from({ length: 1 + rnd(7) }, () => ({ kind: rnd(2) ? 'put' : 'read', key: used[rnd(3)] }))
  const log = []
  const node = (j) => (j === ops.length ? { done: true } : {
    get op() { log.push(`run ${j}`); return ops[j].kind === 'put' ? put(ops[j].key, j) : I.read(ops[j].key) },
    next: () => { log.push(`next ${j}`); return node(j + 1) },
  })
  const root = new Context()
  const ps = Object.fromEntries(KEYS.map((k) => [k, root.plugin(service(k))]))
  const d = root.plugin(freer({ name: 'd', inject: KEYS, body: () => node(0) }))
  await settle()
  const check = (what, n) => {
    const want = [...new Set(expected(ops, n))]
    // node.op 可以被读几次, 只看次序与有没有
    const got = log.filter((x, j) => x !== log[j - 1])
    const s = inspect(d)
    const kept = ops.slice(0, n)
    stat.rewinds++
    if (n === 0) stat.whole++
    if (n === ops.length) stat.atEnd++
    if (kept.at(-1)?.kind === 'read') stat.pastRead++
    if (d.state !== FiberState.ACTIVE || s.reran || s.started !== 1 || JSON.stringify(got) !== JSON.stringify(want)) {
      stat.bad++
      console.log(JSON.stringify({ case: i, what, ops: ops.map((o) => `${o.kind} ${o.key}`), n, want, got, state: d.state, inspect: s }))
    }
    log.length = 0
  }
  check('load', 0)
  stat.rewinds--; stat.whole-- // 第一次加载不算回卷
  const k1 = KEYS[rnd(4)]
  ps[k1].restart()
  await settle()
  check(`restart ${k1}`, first(ops, [k1]))
  // 撤掉 k2 的提供者, 平静以后再撤掉 k3 的, 然后都装回
  const k2 = used[rnd(3)], k3 = used.filter((k) => k !== k2)[rnd(2)]
  ps[k2].dispose(); await settle()
  if (log.length) { stat.bad++; console.log(JSON.stringify({ case: i, what: 'ran while waiting', log })); log.length = 0 }
  ps[k3].dispose(); await settle()
  root.plugin(service(k2)); root.plugin(service(k3)); await settle()
  if (first(ops, [k3]) < first(ops, [k2])) stat.deeper++
  check(`dispose ${k2}, ${k3}`, first(ops, [k2, k3]))
  stat.cases++
}
const version = (p) => JSON.parse(readFileSync(`${FORK}/packages/${p}/package.json`, 'utf8')).version
console.log(JSON.stringify({ summary: { core: version('core'), freer: version('freer'), seed: SEED, ...stat } }))
process.exit(stat.bad ? 1 : 0)
