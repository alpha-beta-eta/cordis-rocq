// 契约证书 (edsl/EDSL.md 第 14 节第 1 项, 结果见 15 节): 对 EDSL 生成的一张组件表, 按插件 (根组件连同它 spawn 出的
// 子孙) 写出它满足前提的格里的哪些原子、每条靠什么成立, 以及因而到达的保证点.
//
// 原子与保证点沿用 docs/audit/PLUGIN-AUDIT.md 1.1、1.2 节 (M B E K T D V; 生命周期、活性、恢复、合流), 这样改写后的插件
// 能与原插件的审计结果逐行对照. 点与 theories/Unified.v 的 unified_clauses 的对应: 生命周期 = 不要前提的条款,
// 活性 = Ranked 与 Obligations 下的条款, 恢复 = RecTier, 合流 = ConfTier.
//
// 判定: ✓ 按构造或经检查成立; △ 成立要靠可信基之外的一条约定 (载荷纪律、宿主服务的规格), 照审计的写法允许并标注;
// ✗ 检查不过. 一个点算到达, 要求它的原子没有 ✗.
//
// 证书是自动算出的, 不是机械化验证的. 前提到条款由 Rocq 证明; 插件满足前提这一段靠 EDSL 分析器 (sym.rkt 的保守近似)
// 与"初始 AST 与 Prog 一一对应" (EDSL.md 13.1); 生成的 JS 与运行时只有对拍. 证书写明这条链, 不消除它.
//
// 输入是 .ast (两版前端逐字相同) 与旁边的 .analysis; 秩、Covers 与 SpawnClosed 用 checker/link/ 的 checkIn 在整张表上查.
// 用法 (node 22): node cert.mjs out/racket/dsh.ast [--json]
import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { checkIn, fromEdsl } from '../checker/link/link.mjs'

// ---------------------------------------------------------------- s 表达式
export function parseSexp(text) {
  let i = 0
  const ws = () => { while (i < text.length && /\s/.test(text[i])) i++ }
  const read = () => {
    ws()
    const ch = text[i]
    if (ch === '(') {
      i++
      const xs = []
      for (;;) { ws(); if (text[i] === ')') { i++; return xs } if (i >= text.length) throw new Error('unbalanced'); xs.push(read()) }
    }
    if (ch === '"') {
      i++
      let s = ''
      while (text[i] !== '"') { if (text[i] === '\\') i++; s += text[i++] }
      i++
      return { str: s }
    }
    let a = ''
    while (i < text.length && !/[\s()]/.test(text[i])) a += text[i++]
    return /^-?\d+$/.test(a) ? Number(a) : a
  }
  const out = []
  for (;;) { ws(); if (i >= text.length) return out; out.push(read()) }
}
const isStr = (x) => x && typeof x === 'object' && !Array.isArray(x) && 'str' in x
const strs = (xs) => xs.filter(isStr).map((x) => x.str)
const uniq = (xs) => [...new Set(xs)].sort()

const sxValue = (v) => (isStr(v) ? v.str : Array.isArray(v) && v[0] === 'list' ? v.slice(1).map(sxValue) : v === 'true' ? true : v === 'false' ? false : v)
function dataDecl(d) {
  if (!d) return null
  if (d[1] === 'inherit') return 'inherit'
  return d.slice(1).map(([n, t, v]) => [n.str, Array.isArray(t) ? t.join(' ') : t, sxValue(v)])
}
// 插件头: (plugin 名 (host ..) (inject ..) (local ..) (optional ..) (provide ..) (export (名 优先级) ..) 体)
export function header(form) {
  const [, name, ...rest] = form
  // 头部是体之前的那些项 (体本身可以以 (data x ...) 开头)
  const field = (f) => rest.slice(0, -1).find((x) => Array.isArray(x) && x[0] === f)
  return {
    name: name.str,
    host: field('host') ? strs(field('host').slice(1))[0] ?? null : null,
    inject: strs(field('inject').slice(1)),
    local: strs(field('local').slice(1)),
    optional: strs(field('optional').slice(1)),
    provide: strs(field('provide').slice(1)),
    exports: field('export').slice(1).map((x) => x[0].str),
    // 持久数据的声明 (edsl/PERSIST.md): 'inherit、[[名字, 类型, 默认值], ...] 或 null; 类型是 int、string、bool、list string、list int
    data: dataDecl(field('data')),
    body: rest[rest.length - 1],
  }
}

// 体里的事件: 特性、资源、条件里的载荷值、对键的操作
function scan(body) {
  const f = { optional: 0, ext: 0, resource: 0, on: 0, each: 0, entry: 0, guard: 0, jsCond: 0, emit: 0, data: 0, write: 0,
    try: 0, loop: 0, par: 0, await: 0, put: new Set(), read: new Set() }
  const hasJs = (e) => Array.isArray(e) && (e[0] === 'js' || e.some(hasJs))
  const walkVal = (e) => {
    if (!Array.isArray(e)) return
    if (e[0] === 'record' && e.slice(1).some((kv) => Array.isArray(kv) && isStr(kv[0]) && kv[0].str === 'when')) f.guard++
    e.forEach(walkVal)
  }
  const walk = (p) => {
    if (!Array.isArray(p)) return
    switch (p[0]) {
      case 'done': case 'fail': return
      case 'read': f.read.add(p[1].str); return walk(p[3])
      case 'read?': f.optional++; f.read.add(p[1].str); return walk(p[3])
      case 'await': f.optional++; f.await++; f.read.add(p[1].str); return walk(p[3])
      case 'ext': case 'observe': f.ext++; walkVal(p[1]); return walk(p[3])
      case 'entry': f.entry++; return walk(p[2])
      case 'data': f.data++; return walk(p[2])
      case 'update-data': f.write++; walkVal(p[1]); return walk(p[2])
      case 'put': f.put.add(p[1].str); walkVal(p[2]); return walk(p[3])
      case 'provide': walkVal(p[2]); return walk(p[3])
      case 'spawn': case 'mount': return walk(p[2])
      case 'emit': f.emit++; walkVal(p[2]); return walk(p[3])
      // (resource 载荷路径 (参数 ..) 变量 续延)
      case 'resource': f.resource++; walkVal(p[2]); return walk(p[4])
      // (loop 列表 上界 变量 体): 有界循环 (edsl/FREER.md 24)
      case 'loop': f.loop++; walkVal(p[1]); return walk(p[4])
      case 'if': if (hasJs(p[1])) f.jsCond++; walk(p[2]); return walk(p[3])
      case 'seq': walk(p[1]); return walk(p[2])
      case 'try': f.try++; walk(p[1]); return walk(p[2])
      // (par 分支 ...): fiber 内的并发 (edsl/FREER.md 25)
      case 'par': f.par++; p.slice(1).forEach((b) => walk(b)); return
      case 'on': f.on++; walk(p[p.length - 2]); return walk(p[p.length - 1])
      case 'each': f.each++; walk(p[p.length - 2]); return walk(p[p.length - 1])
      default: throw new Error(`unknown form ${p[0]}`)
    }
  }
  walk(body)
  return f
}

// 事件图 (edsl/EDSL.md 第 18 节): 体里不在处理器内的 emit 与 spawn, 以及每个处理器 (事件, 体)
function events(body) {
  const out = { emits: new Set(), spawns: new Set(), handlers: [] }
  const walk = (p, top) => {
    if (!Array.isArray(p)) return
    switch (p[0]) {
      case 'done': case 'fail': return
      case 'read': case 'read?': case 'await': case 'ext': case 'observe': return walk(p[3], top)
      case 'entry': case 'data': case 'update-data': return walk(p[2], top)
      case 'put': case 'provide': return walk(p[3], top)
      case 'spawn': case 'mount': top.spawns.add(p[1].str); return walk(p[2], top)
      case 'emit': top.emits.add(p[1].str); return walk(p[3], top)
      case 'resource': case 'loop': return walk(p[4], top)
      case 'if': walk(p[2], top); return walk(p[3], top)
      case 'seq': case 'try': walk(p[1], top); return walk(p[2], top)
      case 'par': p.slice(1).forEach((b) => walk(b, top)); return
      case 'on': {
        const h = { event: p[1].str, emits: new Set(), spawns: new Set() }
        out.handlers.push(h)
        walk(p[p.length - 2], h)
        return walk(p[p.length - 1], top)
      }
      // each 的成员随实例出现, 不随事件; 成员体里的处理器照样算
      case 'each': walk(p[p.length - 2], { emits: new Set(), spawns: new Set() }); return walk(p[p.length - 1], top)
      default: throw new Error(`unknown form ${p[0]}`)
    }
  }
  walk(body, out)
  return out
}

// 事件环: 边 e -> e' 当某个 e 的处理器 (连同它 spawn 出的组件的启动程序) 发出 e'. 返回 [环上的事件, 涉及的组件]
function eventCycles(comps) {
  const ev = new Map(comps.map((c) => [c.name, events(c.body)]))
  const startEmits = (n, seen = new Set()) => {
    if (seen.has(n) || !ev.has(n)) return new Set()
    seen.add(n)
    const e = ev.get(n), out = new Set(e.emits)
    for (const m of e.spawns) for (const x of startEmits(m, seen)) out.add(x)
    return out
  }
  const edges = new Map() // 事件 -> [[事件', 组件]]
  for (const [n, e] of ev) for (const h of e.handlers) {
    const outs = new Set(h.emits)
    for (const m of h.spawns) for (const x of startEmits(m)) outs.add(x)
    for (const x of outs) { if (!edges.has(h.event)) edges.set(h.event, []); edges.get(h.event).push([x, n]) }
  }
  // evs[i] -> evs[i+1] 由 comps[i] 的处理器给出
  const cycles = [], state = new Map()
  const visit = (a, evs, cs) => {
    if (state.get(a) === 'done') return
    if (state.get(a) === 'open') {
      const i = evs.indexOf(a)
      cycles.push({ events: [...evs.slice(i), a], comps: uniq(cs.slice(i)) })
      return
    }
    state.set(a, 'open')
    for (const [b, n] of edges.get(a) ?? []) visit(b, [...evs, a], [...cs, n])
    state.set(a, 'done')
  }
  for (const a of [...edges.keys()].sort()) visit(a, [], [])
  return cycles
}

// .analysis 的一行: 名字 -> { maxlen, ok }
function analysisLines(text) {
  const m = new Map()
  for (const line of text.split('\n')) {
    const x = /^([^:\s]+): paths=(\d+) maxlen=(\d+) .* (OK|ERRORS: .*)$/.exec(line.trim())
    if (x) m.set(x[1], { paths: +x[2], maxlen: +x[3], ok: x[4] === 'OK', errors: x[4] === 'OK' ? null : x[4] })
  }
  return m
}

// 特性与它的形式化 (EDSL.md 13.3、13.5、EXTENSIONS.md 4.3): 用了它, 证书在点后面加一条说明
const FEATURES = {
  optional: ['可选依赖', 'Ext/Optional.v, ExtSummary.v: 四层都已证; 合流比较规范化的终态, 没有静态组装的对应'],
  private: ['键卫生', 'keys/: 安全、恢复、合流 (ScopedConf), 与可选依赖、spawn 的组合已证 (KeysTripleConf)'],
  ext: ['外部读取 (含 observe)', 'errors/Async.v: 按世界展开就是核心程序, 定理对同一个世界成立; 外部拒绝是失败, 合流要终态无失败. observe 的变化是换世界, 之后的重载是 Reconfigure.v'],
  resource: ['资源', 'errors/Resource.v、ResourceExactness.v: 每步都是核心步 (rrun_core), 释放失败记为泄漏; 原语的逆是真的逆是义务 (EDSL.md 13.2)'],
  react: ['反应 (on、each)', 'Ext/Intersect.v、Ext/Each.v: 安全、终止、不死锁、恢复已证; 合流不含反应, 同核心'],
  emit: ['发出事件', 'EDSL.md 第 18 节: 运行时替环境给出一串 O-React (Events.v 的 emit_labels), 只投递给 Active, 离开 Active 即作废在途事件; 事件图无环查在 B; 引起的反应属于接收者, 发出者卸载不撤销它们'],
  data: ['持久数据', 'edsl/PERSIST.md、PROPERTIES.md 4.4.1: 数据是组件名的一部分, 读不对应 Prog 的构造子 (按数据选出的程序); 写是根的 UUpd 输入, 先校验 (R2), 改回原值不动 (update_revert), 不重启的写写不出来 (R3)'],
  guard: ['带谓词的贡献', 'Services/ContribGuard.v: 推导函数已证; 经过否定的环读作 unstratified (值)'],
  // 控制 (edsl/FREER.md 第 22、24、25、26 节): 都只在 rt.js 上; Cordis 上 (cordis.js) try 不接、par 依次走
  try: ['局部 catch (try)', 'Ext/Catch.v: 安全与恢复已证; rt.js 与它逐步对拍; 合流与终止没有证明, 外部失败不接'],
  loop: ['有界循环 (loop)', '上界是常量, 展开后是有限的核心程序, 不需要新规则; 分析按上界展开路径'],
  par: ['fiber 内的并发 (par)', 'Ext/Par.v: 换成另一个交错 (ps_pick) 保持安全与恢复; 运行时走出的交错就是那个组件, 由 test/par.js 对拍支撑'],
  await: ['加载中途等待 (await)', 'Ext/RewindOpt.v: 可选键上的就地续上 (ro_grow) 保持安全与恢复; 停在键缺席处是不走这一步; rt.js 的停止点满足前提由 test/await.js 支撑'],
}

// 程序一侧的扩展两两组合: 已证的组合 (EDSL.md 13.3; keys/theories/KeysOptional*.v、KeysAsync.v、KeysIntersect.v;
// 可选依赖 × 外部读取是 errors/theories/OptionalAsync.v, EDSL.md 15.4; 外部读取 × 反应是
// errors/theories/AsyncIntersect.v, EDSL.md 第 17 节).
// 资源每步都是核心步, 带谓词的贡献是服务一侧的, 两者与谁都能组合, 不算在内.
const PROGRAM_EXT = ['optional', 'private', 'ext', 'react']
const PROVED_PAIRS = [['private', 'optional'], ['private', 'ext'], ['private', 'react'], ['optional', 'ext'], ['ext', 'react']]
// 部分证过的组合: 证了哪几层 (EDSL.md 第 17 节).
const PARTIAL_PAIRS = [
  [['optional', 'react'], 'Ext/OptIntersect.v: 安全与包含已证, 两边各自的保守性已证; 活性与恢复没有为组合重证'],
]
function combos(used) {
  const xs = PROGRAM_EXT.filter((k) => used[k])
  const same = (a, b, x, y) => (a === x && b === y) || (a === y && b === x)
  const open = [], partial = []
  for (let i = 0; i < xs.length; i++) for (let j = i + 1; j < xs.length; j++) {
    if (PROVED_PAIRS.some(([a, b]) => same(a, b, xs[i], xs[j]))) continue
    const p = PARTIAL_PAIRS.find(([[a, b]]) => same(a, b, xs[i], xs[j]))
    const name = `${FEATURES[xs[i]][0]} × ${FEATURES[xs[j]][0]}`
    if (p) partial.push([name, p[1]]); else open.push(name)
  }
  return { open, partial }
}

// ---------------------------------------------------------------- 证书
export function certify(astText, analysisText) {
  const comps = parseSexp(astText).map(header)
  const by = new Map(comps.map((c) => [c.name, c]))
  const ana = analysisLines(analysisText)
  const feats = new Map(comps.map((c) => [c.name, scan(c.body)]))
  const spawns = new Map(comps.map((c) => [c.name, uniq([...astText.split('\n').find((l) => l.startsWith(`(plugin "${c.name}"`)).matchAll(/\(spawn "([^"]*)"/g)].map((x) => x[1]))]))
  // 整张表: 秩 (链接期, 键卫生之下只有导出名进全局的图), Covers (EDSL 取 G 为全关系), SpawnClosed
  const table = checkIn(fromEdsl(astText, analysisText), { conflicts: 'warn' })
  const inCycle = new Set(table.errors.filter((e) => e.kind === 'cycle').flatMap((e) => e.components))
  const missing = table.errors.filter((e) => e.kind === 'spawn-missing')
  const evCycles = eventCycles(comps)
  // 表里某个插件提供的键是 EDSL 的键 (贡献服务, 规格按构造); 其余是宿主的服务, 规格是假设
  const edslKeys = new Set(comps.flatMap((c) => c.provide))
  const spawned = new Set([...spawns.values()].flat())
  const roots = comps.filter((c) => !spawned.has(c.name))
  const closure = (n, seen = new Set()) => { if (seen.has(n)) return seen; seen.add(n); for (const m of spawns.get(n) ?? []) closure(m, seen); return seen }

  return roots.map((root) => {
    const members = [...closure(root.name)].filter((n) => by.has(n))
    const sum = (k) => members.reduce((a, n) => a + feats.get(n)[k], 0)
    const notOk = members.filter((n) => !ana.get(n)?.ok)
    const maxlen = Math.max(0, ...members.map((n) => ana.get(n)?.maxlen ?? 0))
    const ranks = table.rank ? members.map((n) => table.rank[n]) : []
    const hostKeys = uniq(members.flatMap((n) => [...feats.get(n).put, ...feats.get(n).read, ...by.get(n).inject, ...by.get(n).optional]).filter((k) => !edslKeys.has(k)))
    const cyc = members.filter((n) => inCycle.has(n))
    const miss = missing.filter((e) => members.includes(e.components[0]))
    const evc = evCycles.filter((c) => c.comps.some((n) => members.includes(n)))
    const priv = members.some((n) => by.get(n).local.length || by.get(n).provide.some((k) => !by.get(n).exports.includes(k)))
    const used = {
      optional: sum('optional') > 0, private: priv, ext: sum('ext') > 0, resource: sum('resource') > 0,
      react: sum('on') + sum('each') > 0, guard: sum('guard') > 0, emit: sum('emit') > 0,
      data: sum('data') + sum('write') > 0 || members.some((n) => by.get(n).data),
      try: sum('try') > 0, loop: sum('loop') > 0, par: sum('par') > 0, await: sum('await') > 0,
    }
    const atom = (v, why) => ({ v, why })
    const atoms = {
      M: atom('△', 'S1、S2 按构造 (只碰声明的键, provide 的键静态声明); S3 靠载荷纪律 (lint.js、模块闸门)'),
      B: cyc.length || miss.length || evc.length
        ? atom('✗', cyc.length ? `秩: ${cyc.join('、')} 在环上`
          : miss.length ? `spawn 了表里没有的 ${miss.map((e) => e.components[1]).join('、')}`
          : `事件环: ${evc.map((c) => `${c.events.join(' → ')} (经 ${c.comps.join('、')} 的处理器)`).join('; ')}; 发出由生命周期步引出, 环上的反应没有尽头`)
        : atom('✓', `Bounded 按构造 (没有递归, 最长启动路径 ${maxlen} 步); 秩经链接期检查 (${Math.min(...ranks)}–${Math.max(...ranks)})`),
      E: atom(used.resource ? '△' : '✓', 'R1、R2 按构造 (效应与逆一起入栈, on 编译成子 fiber)' +
        (used.resource ? `; ${sum('resource')} 处资源, 原语的逆是真的逆与载荷里的工厂是义务 (R4)` : '')),
      K: hostKeys.length
        ? atom('△', `EDSL 取 G 为全关系 (贡献键); 宿主服务 ${hostKeys.join('、')} 按贡献服务工作是假设, 撞名时宿主可能报错而不是给值`)
        : atom('✓', 'EDSL 取 G 为全关系, 只碰 EDSL 自己的贡献键'),
      T: notOk.length ? atom('✗', `分析器报错: ${notOk.map((n) => `${n} (${ana.get(n)?.errors ?? '没有分析结果'})`).join('; ')}`)
        : atom('✓', `分析器: ${members.length} 个组件每条到 done 的路径恰好提供每个声明的键一次, 自己的键在 provide 之后才用`),
      D: atom(sum('jsCond') ? '△' : '✓', 'C2 分支只按操作结果 (read、read?、ext、entry); C4、C5 写不出来 (没有 dispose 子 fiber、读分发结果的形式)' +
        (sum('jsCond') ? `; ${sum('jsCond')} 处条件含载荷值, 确定性靠载荷工厂没有外部效应` : '')),
      V: hostKeys.length ? atom('△', '宿主服务的逆与状态无关 (ConfHyps) 是假设') : atom('✓', '贡献服务已证 (Contrib.v)'),
    }
    const no = (...xs) => xs.every((x) => atoms[x].v !== '✗')
    const live = no('M', 'B'), rec = no('M', 'E', 'K'), conf = no('M', 'B', 'E', 'K', 'T', 'D', 'V')
    const point = !no('M') ? '不在模型内' : conf ? (used.react ? '合流 (反应除外)' : '合流') : live && rec ? '活性 + 恢复' : live ? '活性' : rec ? '恢复' : '生命周期'
    const notes = Object.entries(used).filter(([, u]) => u).map(([k]) => FEATURES[k])
    // 没有证过的组合: 各项扩展的定理逐项成立, 合在一起只是论证 (外部读取按世界展开后是对应扩展的程序)
    const { open, partial } = combos(used)
    return { root: root.name, members: members.sort(), atoms, point, notes, open, partial }
  })
}

export function render(certs, file) {
  const out = [`# 契约证书: ${file}`, '', '判定: ✓ 按构造或经检查; △ 另靠一条约定 (载荷纪律或宿主服务的规格); ✗ 检查不过.',
    '证书是自动算出的, 不是机械化验证的: 插件满足前提这一段靠分析器与前端 (edsl/EDSL.md 13.1).', '']
  for (const c of certs) {
    out.push(`## ${c.root}: ${c.point}`, '', `组件 (${c.members.length}): ${c.members.join(', ')}`, '')
    for (const [k, a] of Object.entries(c.atoms)) out.push(`- ${k} ${a.v} ${a.why}`)
    if (c.notes.length) { out.push('', '用到的扩展:'); for (const [n, why] of c.notes) out.push(`- ${n}: ${why}`) }
    if (c.partial.length) { out.push('', '部分证过的组合:'); for (const [n, why] of c.partial) out.push(`- ${n}: ${why}`) }
    if (c.open.length) out.push('', `没有证过的组合: ${c.open.join('; ')}. 各项扩展的定理逐项成立, 合起来只是论证.`)
    out.push('')
  }
  return out.join('\n')
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2)
  const json = args.includes('--json')
  for (const f of args.filter((a) => a !== '--json')) {
    const a = f.replace(/\.ast$/, '.analysis')
    const certs = certify(fs.readFileSync(f, 'utf8'), fs.existsSync(a) ? fs.readFileSync(a, 'utf8') : '')
    process.stdout.write(json ? JSON.stringify(certs, null, 2) + '\n' : render(certs, path.basename(f)) + '\n')
  }
}
