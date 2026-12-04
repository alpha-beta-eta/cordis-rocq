// 键卫生 × 外部读取的对拍 (KEYS_LIB=ext): rt.js 的键卫生模式带一个世界, 对 kstep 在按世界展开之后的键组件表上
// (keys/theories/KeysAsync.v: 展开与提升可交换, 两种次序给出同一张核心表, ka_step). 与 gen.mjs 同样的形状, 多 WORLDS 与用例的 world.
//
// 组件体是指令的树, 与 ../rt/gen-ext.mjs 相同: ['ext', e, 回答 0 时的程序, 其他回答时的程序] 总是最后一条.
// 名字 0 是导出名, 1 是私有名. Scoped.v 没有与 errors/ 合起来 (失败一直留到 O-Reset, rt.js 按视图清除),
// 所以这里没有失败的组件, 世界也不拒绝 (拒绝即失败; 外部拒绝的种类已由 RT_LIB=ext 在核心上对拍).
export const LIB = [
  /* 0 H  */ { deps: [], privs: [], exports: { 0: 0 }, body: [['provide', 0]], inst: 0 },
  /* 1 M  */ { deps: [], privs: [], exports: { 0: 1 }, body: [['provide', 0]], inst: 1 },                 // 比 H 高
  /* 2 C  */ { deps: [['g', 0]], privs: [], exports: {}, body: [['op', 0, 1, 1]], inst: 2 },
  /* 3 XC */ { deps: [['g', 0]], privs: [], exports: {}, body: [['ext', 0, [['op', 0, 2, 2]], [['op', 0, 3, 3]]]], inst: 3 }, // 按回答登记不同的东西
  /* 4 XP */ { deps: [], privs: [], exports: { 0: 2 }, body: [['ext', 1, [['provide', 0]], []]], inst: 4 }, // 最高的导出者, 出不出现由世界决定
  /* 5 XV */ { deps: [], privs: [1], exports: {}, body: [['ext', 2, [['provide', 1], ['spawn', 6]], [['spawn', 6]]]], inst: 5 }, // 私有名由世界决定
  /* 6 R  */ { deps: [['l', 1]], privs: [], exports: {}, body: [['op', 1, 5, 5]], inst: 6 },                // 只由 XV 装: 祖先提供才解析
  /* 7 XS */ { deps: [['g', 0]], privs: [], exports: {}, body: [['op', 0, 7, 7], ['ext', 3, [['spawn', 8]], []]], inst: 7 }, // 按回答 spawn
  /* 8 K  */ { deps: [['g', 0]], privs: [], exports: {}, body: [['op', 0, 8, 8]], inst: 8 },                // 只由 XS 装: 继承选择
  /* 9 XM */ { deps: [['g', 0]], privs: [], exports: {}, body: [['op', 0, 4, 4], ['ext', 2, [['op', 0, 5, 5]], [['op', 0, 6, 6]]]], inst: 9 }, // 读取在中途
]
export const NAMES = ['H', 'M', 'C', 'XC', 'XP', 'XV', 'R', 'XS', 'K', 'XM']
export const KEYS = [0, 1]
// 三种世界: 全答 0, 全答 1, 混合 ((c + e) mod 2)
export const WORLDS = [() => 0, () => 1, (c, e) => (c + e) % 2]
const CHILDREN = { 5: [6], 7: [8] }
const INSERTABLE = LIB.map((_, c) => c).filter(c => c !== 6 && c !== 8)
// 组件体最长的一条路径上的指令数 (加载中途动作的位置 j 取 0..它)
const depth = (body) => body.reduce((n, ins) => n + 1 + (ins[0] === 'ext' ? Math.max(depth(ins[2]), depth(ins[3])) : 0), 0)

function* scripts(len, prefix = [], inserts = []) {
  if (prefix.length === len) { yield { script: prefix, inserts }; return }
  for (const c of INSERTABLE) yield* scripts(len, [...prefix, { op: 'insert', c }], [...inserts, c])
  for (let i = 0; i < inserts.length; i++)
    for (const op of ['dispose', 'restart']) yield* scripts(len, [...prefix, { op, i }], inserts)
}

function* armedFor(inserts) {
  const loaders = new Set(inserts)
  for (const c of [...loaders]) for (const k of CHILDREN[c] ?? []) loaders.add(k)
  for (const c of loaders) {
    for (let j = 0; j <= depth(LIB[c].body); j++) {
      for (const c2 of INSERTABLE) yield { op: 'insert', c: c2, at: [c, j] }
      for (let i = 0; i < inserts.length; i++) for (const op of ['dispose', 'restart']) yield { op, i, at: [c, j] }
    }
  }
}

export function* cases(maxLen = 3, maxArmedLen = Math.min(maxLen - 1, 3)) {
  let n = 0
  for (let len = 1; len <= maxLen; len++) {
    for (const { script, inserts } of scripts(len)) {
      if (!script.some(a => a.op === 'insert')) continue
      const all = [script]
      if (len <= maxArmedLen) for (const a of armedFor(inserts)) all.push([...script, a])
      for (const s of all) { for (let w = 0; w < WORLDS.length; w++) yield { id: `s${n}w${w}`, script: s, world: w }; n++ }
    }
  }
}

export function describe(script) {
  return script.map(a => {
    const what = a.op === 'insert' ? `insert ${NAMES[a.c]}` : `${a.op} #${a.i}`
    return a.at ? `${what} @${NAMES[a.at[0]]}:${a.at[1]}` : what
  }).join(', ')
}
