// rt.js 对拍的第三个组件库 (RT_LIB=ext): 带外部读取 (errors/theories/Async.v 的 EExt) 的组件, 每个脚本配四种世界.
// 与 ../cordis/gen.mjs 同样的形状 (LIB、cases、describe), 多一个 WORLDS 与用例里的 world.
//
// 组件体是指令的树: ['op', k, x, v] | ['provide', k] | ['spawn', c] | ['fail'] | ['ext', e, 回答 0 时的程序, 其他回答时的程序].
// 读取总是组件体的最后一条, 它之后的指令写在两个分支里. 请求与回答都是自然数; 世界 world(c, e) 给回答或拒绝 (null).
export const LIB = [
  /* 0 P  */ { deps: [], provs: [0], body: [['provide', 0]] },
  /* 1 C  */ { deps: [0], provs: [], body: [['op', 0, 1, 1]] },
  /* 2 XC */ { deps: [0], provs: [], body: [['ext', 0, [['op', 0, 2, 2]], [['op', 0, 3, 3]]]] },          // 按回答登记不同的东西
  /* 3 XP */ { deps: [], provs: [0], body: [['ext', 1, [['provide', 0]], [['fail']]]] },                 // 提供者由世界决定; 与 P 争 k0
  /* 4 XM */ { deps: [0], provs: [], body: [['op', 0, 4, 4], ['ext', 2, [['op', 0, 5, 5]], [['op', 0, 6, 6]]]] }, // 读取在中途
  /* 5 XS */ { deps: [0], provs: [], body: [['ext', 3, [['spawn', 6]], [['op', 0, 8, 8]]]] },            // 按回答 spawn
  /* 6 Ch */ { deps: [0], provs: [], body: [['op', 0, 7, 7]] },                                          // 只由 XS 装
  /* 7 XX */ { deps: [0], provs: [], body: [['ext', 0, [['ext', 2, [['op', 0, 9, 9]], []]], []]] },       // 两次读取
]
export const NAMES = ['P', 'C', 'XC', 'XP', 'XM', 'XS', 'Ch', 'XX']
// 四种世界: 全答 0, 全答 1, 全拒, 混合 ((c + e) mod 3: 0 答 0, 1 答 1, 2 拒)
export const WORLDS = [
  () => 0,
  () => 1,
  () => null,
  (c, e) => [0, 1, null][(c + e) % 3],
]
const INSERTABLE = LIB.map((_, c) => c).filter(c => c !== 6)
const CONFLICT_LEN = 2
const overlaps = (c1, c2) => LIB[c1].provs.some(k => LIB[c2].provs.includes(k))
const clashes = (c, live) => live.some(c2 => overlaps(c, c2))
// 组件体最长的一条路径上的指令数 (加载中途动作的位置 j 取 0..它)
const depth = (body) => body.reduce((n, ins) => n + 1 + (ins[0] === 'ext' ? Math.max(depth(ins[2]), depth(ins[3])) : 0), 0)

function* scripts(len, prefix = [], inserts = [], live = []) {
  if (prefix.length === len) { yield { script: prefix, inserts, live }; return }
  for (const c of INSERTABLE) {
    if (len > CONFLICT_LEN && clashes(c, live.filter(x => x !== null))) continue
    yield* scripts(len, [...prefix, { op: 'insert', c }], [...inserts, c], [...live, c])
  }
  for (let i = 0; i < inserts.length; i++) {
    for (const op of ['dispose', 'restart', 'reset']) {
      yield* scripts(len, [...prefix, { op, i }], inserts, op === 'dispose' ? live.map((x, j) => j === i ? null : x) : live)
    }
  }
}

function* armedFor(inserts, live, len) {
  const loaders = new Set(inserts)
  if (loaders.has(5)) loaders.add(6)
  for (const c of loaders) {
    for (let j = 0; j <= depth(LIB[c].body); j++) {
      for (const c2 of INSERTABLE) {
        if (len + 1 > CONFLICT_LEN && clashes(c2, live.filter(x => x !== null))) continue
        yield { op: 'insert', c: c2, at: [c, j] }
      }
      for (let i = 0; i < inserts.length; i++) for (const op of ['dispose', 'restart']) yield { op, i, at: [c, j] }
    }
  }
}

export function* cases(maxLen = 3, maxArmedLen = Math.min(maxLen - 1, 3)) {
  let n = 0
  for (let len = 1; len <= maxLen; len++) {
    for (const { script, inserts, live } of scripts(len)) {
      if (!script.some(a => a.op === 'insert')) continue
      const all = [script]
      if (len <= maxArmedLen) for (const a of armedFor(inserts, live, len)) all.push([...script, a])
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
