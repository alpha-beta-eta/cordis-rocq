// 用法 (node 22): node test/reach.mjs out/racket/examples.ast out/racket/dsh.ast ...
// 波及范围的静态诊断 (reach.mjs, edsl/EDSL.md 第 19 节) 在 rt.js 上对照. 每张表照 .ast 搭一个骨架: 组件的依赖、可选依赖、私有依赖、
// 提供与导出 (连同优先级)、spawn 都照原样, 程序只是依次 provide 声明的键、spawn 子组件 (不跑载荷, 不挂反应). 没有 EDSL 插件提供的
// 名字 (宿主的服务与端口) 从依赖里去掉: 宿主在整段执行里不变, 它们不引起重载 (端口也不经继承解析, 当成键反而让子组件因父组件没声明
// 而停在 Inactive). 落定以后对每个 Active 的 fiber 单独做一次 restart (O-Restart), 再耐心地落定:
// - L1: 走了步的 fiber 的组件都在静态波及集里;
// - L4: 每个 fiber 至多开始加载一次;
// - L3: 步数不超过粗界;
// 另报静态波及集与实际走步的组件数, 看上近似有多松.
import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import { createRequire } from 'node:module'
import { parseSexp } from '../cert.mjs'
import { table, diagnose } from '../reach.mjs'

const require = createRequire(import.meta.url)
const { I, Manager } = require('../runtime/rt.js')

function skeleton(astText, t) {
  const forms = parseSexp(astText)
  const prio = new Map(forms.map((f) => [f[1].str, f.slice(2).find((x) => Array.isArray(x) && x[0] === 'export').slice(1).map((x) => [x[0].str, x[1]])]))
  const plugins = new Map()
  const provided = new Set(t.comps.flatMap((c) => [...c.provide, ...c.exports]))
  const edsl = (ks) => ks.filter((k) => provided.has(k))
  for (const c of t.comps) {
    const s = t.by.get(c.name)
    plugins.set(c.name, {
      name: c.name, inject: edsl(c.inject), local: c.local, optional: edsl(c.optional), provide: c.provide,
      exports: Object.fromEntries(prio.get(c.name)),
      get spawns() { return s.spawns.filter((n) => plugins.has(n)).map((n) => plugins.get(n)) }, // 守卫要的静态上界
      body: function* () {
        for (const k of c.provide) yield I.provide(k, { kind: c.name })
        for (const n of s.spawns) if (plugins.has(n)) yield I.spawn(plugins.get(n))
      },
    })
  }
  return { plugins }
}
const uniq = (xs) => [...new Set(xs)].sort()

function boot(sk, roots, opts = {}) {
  const m = new Manager(opts)
  for (const r of roots) m.install(sk.plugins.get(r))
  m.settle()
  return m
}

let total = 0
for (const file of process.argv.slice(2)) {
  const ast = fs.readFileSync(file, 'utf8')
  const anaFile = file.replace(/\.ast$/, '.analysis')
  const ana = fs.existsSync(anaFile) ? fs.readFileSync(anaFile, 'utf8') : ''
  const t = table(ast, ana)
  const ds = new Map(diagnose(ast, ana).map((d) => [d.name, d]))
  const sk = skeleton(ast, t)
  const m0 = boot(sk, t.roots)
  const inactive = [...m0.fibers.values()].filter((f) => f.phase !== 'active').map((f) => f.plugin.name)
  assert.deepEqual(inactive, [], `${file}: 骨架落定后还有不在 Active 的 fiber`)
  const targets = [...m0.fibers.values()].map((f) => [f.id, f.plugin.name])
  assert.ok(targets.length > 0, `${file}: 骨架上没有 Active 的 fiber`)
  let predicted = 0, observed = 0, maxSteps = 0, loose = 0, twice = 0, fallbacks = 0
  for (const [id, name] of targets) {
    const m = boot(sk, t.roots)
    assert.equal(m.fibers.get(id)?.plugin.name, name, '同一张表落定两次, 编号相同')
    const d = ds.get(name)
    const cone = new Set(d.cone)
    const begins = new Map(), stepped = new Set()
    let steps = 0
    const was = new Map([...m.fibers.values()].map((f) => [f.id, f.plugin.name])) // 移除以后查不到
    assert.ok(m.restart(id))
    m.settle({ onStep: (fid, msg) => {
      steps++
      const f = m.fibers.get(fid)
      const n = f ? f.plugin.name : was.get(fid) ?? null
      if (n !== null) stepped.add(n)
      if (msg === 'begin') begins.set(fid, (begins.get(fid) ?? 0) + 1)
    } })
    for (const n of stepped) assert.ok(cone.has(n), `${file}: 重启 ${name} 后 ${n} 走了步, 不在静态波及集 ${[...cone]} 里 (L1)`)
    for (const [fid, k] of begins) assert.ok(k <= 1, `${file}: 重启 ${name} 后 fiber #${fid} 开始了 ${k} 次 (L4)`)
    assert.ok(BigInt(steps) <= d.bound, `${file}: 重启 ${name} 走了 ${steps} 步, 超过界 ${d.bound} (L3)`)
    fallbacks += m.fallbacks
    predicted += cone.size; observed += stepped.size; maxSteps = Math.max(maxSteps, steps)
    // 对照: 不等导出者时, 键卫生下的低优先级候选让依赖者先按它加载、导出者上来以后再重来 (KeysPatient.v)
    const mc = boot(sk, t.roots, { providersFirst: false })
    const bc = new Map()
    mc.restart(id)
    mc.settle({ onStep: (fid, msg) => { if (msg === 'begin') bc.set(fid, (bc.get(fid) ?? 0) + 1) } })
    if ([...bc.values()].some((k) => k > 1)) twice++
    if (stepped.size < cone.size) loose++
    if (process.env.REACH_DEBUG) console.log(`  ${name}: cone ${cone.size} stepped ${stepped.size} steps ${steps} missing ${[...cone].filter((n) => !stepped.has(n)).join(',')}`)
    total++
  }
  console.log(`ok - ${path.basename(file)}: ${targets.length} 次重启, 静态波及集共 ${predicted} 个组件, 实际走步 ${observed} 个 (${loose} 次严格小于), 最多 ${maxSteps} 步; L1、L4、L3 都成立` +
    (fallbacks ? `; ${fallbacks} 次走了退路 (守卫挡住所有开始)` : '') +
    (twice ? `; 对照 (不等导出者): ${twice} 次重启里有 fiber 开始两次` : ''))
}
console.log(`reach: ${total} restarts checked`)
