// 贡献键推导的对拍 (JS 一侧): 随机的贡献多重集, 问 edsl/runtime/rt.js 的 resolveContrib 与 chainContrib, 把多重集与
// 回答写出来, 交给 replay.ml 在 ExtractContrib.v 抽取的 resolve、parties、chain 上核对.
// 用法: node run.mjs [用例数, 默认 20000] [种子, 默认 1]
//
// 实例与 ExtractContrib.v 对齐: 标记 t0..t3 (一位数, 字符串序即数的序), 名字 (public?, n0..n2), 值 { id: 0..4, ... },
// 优先级是值的函数 (每个用例一张表 prios). rt.js 按值的规范序列化决胜, 序列化以 "id" 开头, 所以决胜即按 id.
// 读者标记 q 取 0..4 (4 是没有贡献的标记).
//
// CONTRIB_GUARDS=1:每个值另带一个守卫 (ContribGuard.v, 值的函数, 同 prio), 一个用例一张表; 守卫按前缀写:
//   T | h<pub><n> | !g | &gg | |gg   (rt.js 里是 true、{ has, public }、{ not }、{ all }、{ any })
// 解析多一种回答 unstratified (坏节点), 链在生效的贡献上排.
//
// 输出: case <i> <p0,...,p4> [<g0,...,g4>] | e <t> <pub> <n> <v> | r <q> <pub> <n> absent|one <t> <v>|conflict <t:v,...> | c <pub> <n> <t:v,...>|- | end

import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { resolveContrib, chainContrib } = require('../../edsl/runtime/rt.js')

const N = Number(process.argv[2] ?? 20000)
let seed = Number(process.argv[3] ?? 1)
const rnd = () => {
  seed |= 0; seed = (seed + 0x6d2b79f5) | 0
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed)
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296
}
const pick = (n) => Math.floor(rnd() * n)
const tv = (x) => `${x.tag.slice(1)}:${x.value.id}`
const out = []
const GUARDS = process.env.CONTRIB_GUARDS === '1'
// 随机守卫: 深度至多 2, 一半是 T
function guard(d) {
  const r = rnd()
  if (d === 0 || r < 0.35) return r < 0.2 ? ['T', true] : (() => { const p = pick(2), n = pick(3); return [`h${p}${n}`, { has: `n${n}`, public: p === 1 }] })()
  if (r < 0.6) { const [s, j] = guard(d - 1); return [`!${s}`, { not: j }] }
  const [a, ja] = guard(d - 1), [b, jb] = guard(d - 1)
  return r < 0.8 ? [`&${a}${b}`, { all: [ja, jb] }] : [`|${a}${b}`, { any: [ja, jb] }]
}

for (let i = 0; i < N; i++) {
  const prios = Array.from({ length: 5 }, () => pick(3))
  const guards = Array.from({ length: 5 }, () => (GUARDS && rnd() < 0.5 ? guard(2) : ['T', true]))
  const n = pick(8)
  const es = Array.from({ length: n }, () => ({ t: pick(4), pub: pick(2), nid: pick(3), v: pick(5) }))
  const cs = es.map((e) => ({ tag: `t${e.t}`, value: { id: e.v, name: `n${e.nid}`, public: e.pub === 1, prio: prios[e.v],
    ...(guards[e.v][1] === true ? {} : { when: guards[e.v][1] }) } }))
  out.push(`case ${i} ${prios.join(',')}${GUARDS ? ' ' + guards.map((g) => g[0]).join(',') : ''}`)
  for (const e of es) out.push(`e ${e.t} ${e.pub} ${e.nid} ${e.v}`)
  for (let pub = 0; pub < 2; pub++) {
    for (let nid = 0; nid < 3; nid++) {
      for (let q = 0; q < 5; q++) {
        const r = resolveContrib(cs, `t${q}`, `n${nid}`, pub === 1)
        const ans = r.kind === 'absent' ? 'absent' : r.kind === 'one' ? `one ${r.tag.slice(1)} ${r.value.id}`
          : r.kind === 'unstratified' ? 'unstratified' : `conflict ${r.parties.map(tv).join(',')}`
        out.push(`r ${q} ${pub} ${nid} ${ans}`)
      }
      const ch = chainContrib(cs, `n${nid}`, pub === 1)
      out.push(`c ${pub} ${nid} ${ch.map(tv).join(',') || '-'}`)
    }
  }
  out.push('end')
  if (out.length > 100000) { process.stdout.write(out.join('\n') + '\n'); out.length = 0 }
}
process.stdout.write(out.join('\n') + '\n')
