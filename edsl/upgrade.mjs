// 升级检查 (edsl/PERSIST.md 第 4 节, edsl/EDSL.md 第 20 节): 读同一张表新旧两个版本的 .ast, 逐个插件 (按名字配对) 判定
// 这次升级是什么.
//
// - 不变: 头部与体在 α 等价下相同.
// - 同形状: 头部相同, 体逐步同形 (同一个键上的同一种操作, 值相同, if 的条件相同, spawn 同名, 处理器同事件、同作用域、
//   体同形), 只差失败的说明文字. 依据是 CompR、subst_midrun, R、O 取相等: 可以中途换, 外界看不出区别.
// - 只差私有步: 头部相同, 体在 ProgS 下相关: 一侧可以多做没人看的私有键 (本插件提供、不导出、表里没有组件依赖它、本插件
//   不读它) 上的 put (在同一路径上已经提供过之后), 以及这种键上读了不用的 read. 依据是 CompS、subst_skip、SubstConclude:
//   换上以后共享键上外界看不出区别, 合流的结论搬得过来. 不是中途换: 从初态起的执行对应.
// - 要重启: 其余. 处置旧版本、插入新版本 (R2); 波及范围按新旧两张表各算一次取并 (reach.mjs 的 Cone).
// - 新增、删除: 只在一侧.
//
// 数据的声明是头部的一部分, 变了即要重启 (数据是组件名的一部分); 同时给出自动迁移 τ 的结果: 同名同类型的字段带过去, 新字段
// 取默认值, 类型变了的丢掉旧值, 删掉的字段丢掉 (rt.js 的 dataMigrate 照此做).
//
// 只重查新行 (SubstSummary): 能换的升级 (同形状、只差私有步) 只看新 .analysis 里这一行 (OK 与 maxlen), 不重跑整张表的
// 链接期检查; 有要重启或新增的行时, 新表整张重查 (checker/link/ 的 checkIn).
// 不在检查之内: 载荷文件的内容 (.ast 里只有路径与参数)、宿主服务的规格、原插件 (TS) 到改写.
//
// 用法 (node 22): node upgrade.mjs old.ast new.ast [--json]   (new.ast 旁边的 .analysis 有就用)
import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseSexp, header } from './cert.mjs'
import { table } from './reach.mjs'
import { checkIn, fromEdsl } from '../checker/link/link.mjs'

const isStr = (x) => x && typeof x === 'object' && !Array.isArray(x) && 'str' in x
const show = (x) => (isStr(x) ? JSON.stringify(x.str) : Array.isArray(x) ? `(${x.map(show).join(' ')})` : String(x))
const clip = (t, n = 100) => (t.length > n ? t.slice(0, n) + ' …' : t)
const uniq = (xs) => [...new Set(xs)].sort()

// 绑定变量的位置: 这一项是变量, 它的作用域是同一个节点里其后的各项
const BINDER = { read: 2, 'read?': 2, await: 2, ext: 2, observe: 2, entry: 1, data: 1, resource: 3, on: 2, each: 1, loop: 3 }
// 程序节点 -> 续延的位置 (跳过私有步时用)
const CONT = { put: 3, read: 3 }

// 两个 s 表达式在 α 等价下相同; env: 左边的变量 -> 右边的变量. lax.fail 为真时失败的说明文字不比 (记进 lax.diff)
function same(a, b, env, lax) {
  if (isStr(a) || isStr(b)) return isStr(a) && isStr(b) && a.str === b.str
  if (!Array.isArray(a) || !Array.isArray(b)) return a === b
  if (a[0] === 'var' && b[0] === 'var' && a.length === 2 && b.length === 2) return (env.get(a[1]) ?? a[1]) === b[1]
  if (a[0] === 'fail' && b[0] === 'fail' && lax) {
    if (!same(a[1], b[1], env, null)) lax.diff = true
    return true
  }
  if (a.length !== b.length) return false
  if (typeof a[0] !== 'string' || a[0] !== b[0]) return a.every((x, i) => same(x, b[i], env, lax)) // 不以原子开头的表 (参数表)
  const bi = BINDER[a[0]]
  let e = env
  for (let i = 1; i < a.length; i++) {
    if (i === bi) {
      if (typeof a[i] !== 'string' || typeof b[i] !== 'string') return false
      e = new Map(e); e.set(a[i], b[i])
      continue
    }
    if (!same(a[i], b[i], e, lax)) return false
  }
  return true
}

// 变量 x 是否在 t 里出现
const occurs = (x, t) => (Array.isArray(t) ? (t[0] === 'var' && t[1] === x) || t.some((u) => occurs(x, u)) : false)

// ProgS 下的对应: 两边的体按步配对, 一侧可以多做 skip 认可的私有步. prov: 这条路径上已经提供过的键
function related(a, b, env, ctx, prov) {
  const skippable = (p, pv) => {
    if (!Array.isArray(p) || !(p[0] in CONT) || !isStr(p[1]) || !ctx.quiet.has(p[1].str)) return false
    if (p[0] === 'put') return pv.has(p[1].str)
    return !occurs(p[2], p[3]) // read 读了不用
  }
  const step = (x, y, e, pv) => {
    if (!Array.isArray(x) || !Array.isArray(y)) return same(x, y, e, ctx.lax)
    if (x[0] === y[0] && x.length === y.length) {
      const h = x[0]
      if (h === 'provide' || h === 'put' || h === 'emit') {
        if (!same(x[1], y[1], e, null) || !same(x[2], y[2], e, null)) return false
        const pv2 = h === 'provide' ? new Set([...pv, x[1].str]) : pv
        return step(x[3], y[3], e, pv2)
      }
      if (h === 'read' || h === 'read?' || h === 'await' || h === 'ext' || h === 'observe' || h === 'resource' || h === 'entry' || h === 'data' || h === 'loop') {
        const bi = BINDER[h]
        for (let i = 1; i < bi; i++) if (!same(x[i], y[i], e, null)) return false
        const e2 = new Map(e); e2.set(x[bi], y[bi])
        return step(x[bi + 1], y[bi + 1], e2, pv)
      }
      if (h === 'spawn' || h === 'mount') return same(x[1], y[1], e, null) && step(x[2], y[2], e, pv)
      if (h === 'update-data') return same(x[1], y[1], e, null) && step(x[2], y[2], e, pv)
      if (h === 'if') return same(x[1], y[1], e, null) && step(x[2], y[2], e, pv) && step(x[3], y[3], e, pv)
      if (h === 'seq' || h === 'try') return step(x[1], y[1], e, pv) && step(x[2], y[2], e, pv)
      if (h === 'par') return x.length === y.length && x.slice(1).every((b, i) => step(b, y[i + 1], e, pv))
      if (h === 'on' || h === 'each') {
        // 反应在 Active 之后运行, 自己的键都已提供
        const bi = BINDER[h]
        for (let i = 1; i < bi; i++) if (!same(x[i], y[i], e, null)) return false
        const e2 = new Map(e); e2.set(x[bi], y[bi])
        for (let i = bi + 1; i < x.length - 2; i++) if (!same(x[i], y[i], e2, null)) return false // 作用域
        return step(x[x.length - 2], y[y.length - 2], e2, ctx.allOwn) && step(x[x.length - 1], y[y.length - 1], e, pv)
      }
      if (same(x, y, e, ctx.lax)) return true
    }
    if (skippable(x, pv) && step(x[CONT[x[0]]], y, e, pv)) { ctx.skips.push(`旧版多一步 ${x[0]} ${x[1].str}`); return true }
    if (skippable(y, pv) && step(x, y[CONT[y[0]]], e, pv)) { ctx.skips.push(`新版多一步 ${y[0]} ${y[1].str}`); return true }
    return false
  }
  return step(a, b, env, prov)
}

// 第一处不同: 两边同步往下走, 给出那一步的头 (要重启时的理由)
function firstDiff(a, b, env = new Map()) {
  if (!Array.isArray(a) || !Array.isArray(b) || typeof a[0] !== 'string') return `${clip(show(a))} 变成 ${clip(show(b))}`
  if (a[0] !== b[0]) return `${a[0]} 变成 ${b[0]}`
  const what = isStr(a[1]) ? `${a[0]} ${a[1].str}` : a[0]
  if (a.length !== b.length) return `${what} 的形状变了`
  const bi = BINDER[a[0]]
  let e = env
  for (let i = 1; i < a.length; i++) {
    if (i === bi) { e = new Map(e); e.set(a[i], b[i]); continue }
    if (same(a[i], b[i], e, null)) continue
    const sub = a[i], isProg = Array.isArray(sub) && /^(done|fail|read\??|ext|observe|entry|data|update-data|put|provide|emit|spawn|mount|resource|if|seq|try|loop|par|await|on|each)$/.test(sub[0])
    return isProg ? firstDiff(sub, b[i], e) : `${what}: ${clip(show(sub))} 变成 ${clip(show(b[i]))}`
  }
  return `${what} 变了`
}

// 头部的比较: 变了的项
function headerDiff(o, n) {
  const out = []
  const eq = (x, y) => JSON.stringify(x) === JSON.stringify(y)
  for (const k of ['host', 'inject', 'local', 'optional', 'provide']) if (!eq(o[k], n[k])) out.push(k)
  if (!eq(o.exportPrios, n.exportPrios)) out.push('export')
  if (!eq(o.data, n.data)) out.push('data')
  return out
}

// 自动迁移 τ (PERSIST.md 4.3)
function migration(od, nd) {
  const of = Array.isArray(od) ? od : [], nf = Array.isArray(nd) ? nd : []
  const r = { carried: [], defaulted: [], lost: [], dropped: [] }
  for (const [n, ty] of nf) {
    const o = of.find((f) => f[0] === n)
    if (!o) r.defaulted.push(n)
    else if (o[1] === ty) r.carried.push(n)
    else r.lost.push(`${n} (${o[1]} → ${ty})`)
  }
  for (const [n] of of) if (!nf.some((f) => f[0] === n)) r.dropped.push(n)
  return r
}

function rows(astText) {
  return parseSexp(astText).map((form) => {
    const h = header(form)
    const ex = form.slice(2, -1).find((x) => Array.isArray(x) && x[0] === 'export')
    return { ...h, exportPrios: ex.slice(1).map((x) => [x[0].str, x[1]]) }
  })
}
function analysisOf(text) {
  const m = new Map()
  for (const line of (text ?? '').split('\n')) {
    const x = /^([^:\s]+): paths=(\d+) maxlen=(\d+) .* (OK|ERRORS: .*)$/.exec(line.trim())
    if (x) m.set(x[1], { maxlen: +x[3], ok: x[4] === 'OK', errors: x[4] === 'OK' ? null : x[4] })
  }
  return m
}

export function judge(oldAst, newAst, newAnalysis = '', oldAnalysis = '') {
  const O = rows(oldAst), N = rows(newAst)
  const om = new Map(O.map((r) => [r.name, r])), nm = new Map(N.map((r) => [r.name, r]))
  const ana = analysisOf(newAnalysis)
  // 有组件看得到的名字: 两张表里任何一行的依赖、可选依赖、私有依赖
  const watched = new Set([...O, ...N].flatMap((r) => [...r.inject, ...r.optional, ...r.local]))
  const reads = (body) => {
    const s = new Set()
    const walk = (p) => { if (!Array.isArray(p)) return; if ((p[0] === 'read' || p[0] === 'read?' || p[0] === 'await') && isStr(p[1]) && occurs(p[2], p[3])) s.add(p[1].str); p.forEach(walk) }
    walk(body)
    return s
  }
  const verdicts = []
  for (const name of uniq([...om.keys(), ...nm.keys()])) {
    const o = om.get(name), n = nm.get(name)
    if (!o) { verdicts.push({ name, verdict: '新增' }); continue }
    if (!n) { verdicts.push({ name, verdict: '删除' }); continue }
    const hd = headerDiff(o, n)
    if (hd.length) {
      const v = { name, verdict: '要重启', why: `头部变了: ${hd.join('、')}` }
      if (hd.includes('data')) v.migration = o.data === 'inherit' || n.data === 'inherit' ? null : migration(o.data, n.data)
      verdicts.push(v)
      continue
    }
    if (same(o.body, n.body, new Map(), null)) { verdicts.push({ name, verdict: '不变' }); continue }
    const lax = { diff: false }
    if (same(o.body, n.body, new Map(), lax)) { verdicts.push({ name, verdict: '同形状', why: '只差失败的说明文字' }); continue }
    const ro = reads(o.body), rn = reads(n.body)
    const quiet = new Set(n.provide.filter((k) => !n.exportPrios.some(([x]) => x === k) && !watched.has(k) && !ro.has(k) && !rn.has(k)))
    const ctx = { quiet, lax: { diff: false }, skips: [], allOwn: new Set(n.provide) }
    if (quiet.size && related(o.body, n.body, new Map(), ctx, new Set())) {
      verdicts.push({ name, verdict: '只差私有步', why: uniq(ctx.skips).join('; ') })
      continue
    }
    verdicts.push({ name, verdict: '要重启', why: firstDiff(o.body, n.body) })
  }
  // 只重查新行: 能换的行看新 .analysis 里这一行
  for (const v of verdicts) {
    if (v.verdict !== '同形状' && v.verdict !== '只差私有步') continue
    const a = ana.get(v.name)
    v.recheck = !a ? { ok: null, note: '没有新行的分析结果' } : a.ok ? { ok: true, note: `分析器 OK, maxlen ${a.maxlen}` } : { ok: false, note: a.errors }
    if (a && !a.ok) { v.verdict = '要重启'; v.why += '; 新行分析不过' }
  }
  // 要重启、新增、删除: 波及范围 (新旧两张表的 Cone 取并; 删除的按旧表), 新表整张重查
  const restart = verdicts.filter((v) => v.verdict === '要重启' || v.verdict === '新增' || v.verdict === '删除')
  let link = null
  if (restart.length) {
    const to = table(oldAst, oldAnalysis), tn = table(newAst, newAnalysis)
    for (const v of restart) {
      const c = [...(om.has(v.name) ? to.cone(v.name) : []), ...(nm.has(v.name) && v.verdict !== '删除' ? tn.cone(v.name) : [])]
      v.cone = uniq(c)
    }
    if (restart.some((v) => v.verdict !== '删除')) {
      const r = checkIn(fromEdsl(newAst, newAnalysis), { conflicts: 'warn' })
      link = { ok: r.ok, errors: r.errors.map((e) => e.kind + ': ' + (e.components ?? []).join(', ')) }
    }
  }
  const count = {}
  for (const v of verdicts) count[v.verdict] = (count[v.verdict] ?? 0) + 1
  return { verdicts, count, link }
}

export function render(r, oldFile, newFile) {
  const out = [`# 升级: ${oldFile} → ${newFile}`, '',
    Object.entries(r.count).map(([k, n]) => `${k} ${n}`).join(', '), '']
  if (r.link) out.push(`新表整张重查 (checkIn): ${r.link.ok ? '通过' : '不过: ' + r.link.errors.join('; ')}`, '')
  for (const v of r.verdicts) {
    if (v.verdict === '不变') continue
    let s = `- ${v.name}: ${v.verdict}`
    if (v.why) s += ` (${v.why})`
    if (v.recheck) s += `; 新行: ${v.recheck.note}`
    if (v.cone) s += `; 波及 ${v.cone.length} 个组件${v.cone.length > 1 ? ` (${v.cone.filter((n) => n !== v.name).join(', ')})` : ''}`
    if (v.migration) {
      const m = v.migration
      const part = (label, xs) => (xs.length ? `${label} ${xs.join('、')}` : null)
      s += `; 数据迁移: ${[part('带过', m.carried), part('取默认值', m.defaulted), part('丢掉旧值', m.lost), part('删掉', m.dropped)].filter(Boolean).join(', ') || '无字段'}`
    }
    out.push(s)
  }
  return out.join('\n') + '\n'
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2)
  const json = args.includes('--json')
  const [of, nf] = args.filter((a) => a !== '--json')
  const read = (f) => (fs.existsSync(f) ? fs.readFileSync(f, 'utf8') : '')
  const r = judge(read(of), read(nf), read(nf.replace(/\.ast$/, '.analysis')), read(of.replace(/\.ast$/, '.analysis')))
  process.stdout.write(json ? JSON.stringify(r, null, 2) + '\n' : render(r, path.basename(of), path.basename(nf)))
}
