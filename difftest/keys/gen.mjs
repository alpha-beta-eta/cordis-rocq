// 键卫生对拍 (rt.js 的 keys: "scoped" 对 keys/theories/Scoped.v 的 kstep) 的用例: 固定的组件库, 加上有界枚举的编排脚本.
// 与 ../cordis/gen.mjs 同样的形状 (cases、describe), 供 run.mjs 与 ../rt/summarize.mjs (RT_LIB=keys) 用.
//
// 组件: deps 是 [['g', 名字]] (导出依赖) 或 [['l', 名字]] (私有依赖); privs 私有地提供的名字; exports 导出名 -> 优先级;
// inst 实例 id (根的作用域). 名字 0 是导出名 (tools 一类), 1 是私有名 (secret 一类).
// Scoped.v 没有与 errors/ 合起来, 所以没有失败的组件; 也没有可选依赖与反应.
export const LIB = [
  /* 0  H  */ { deps: [], privs: [], exports: { 0: 0 }, body: [['provide', 0]], inst: 0 },
  /* 1  M  */ { deps: [], privs: [], exports: { 0: 1 }, body: [['provide', 0]], inst: 1 },          // 优先级更高
  /* 2  T  */ { deps: [], privs: [], exports: { 0: 0 }, body: [['provide', 0]], inst: 2 },          // 与 H 并列
  /* 3  C  */ { deps: [['g', 0]], privs: [], exports: {}, body: [['op', 0, 1, 1]], inst: 3 },
  /* 4  C2 */ { deps: [['g', 0]], privs: [], exports: {}, body: [['op', 0, 2, 2], ['op', 0, 3, 3]], inst: 4 }, // 中途改绑
  /* 5  V  */ { deps: [], privs: [1], exports: {}, body: [['provide', 1], ['spawn', 6]], inst: 5 },
  /* 6  R  */ { deps: [['l', 1]], privs: [], exports: {}, body: [['op', 1, 5, 5]], inst: 6 },        // 单独装上时解析不了
  /* 7  V2 */ { deps: [], privs: [1], exports: {}, body: [['provide', 1], ['spawn', 6]], inst: 7 }, // V 的第二个实例
  /* 8  PS */ { deps: [['g', 0]], privs: [], exports: {}, body: [['op', 0, 7, 7], ['spawn', 9]], inst: 8 },
  /* 9  K  */ { deps: [['g', 0]], privs: [], exports: {}, body: [['op', 0, 8, 8]], inst: 9 },        // 只由 PS 装: 继承选择
  /* 10 S  */ { deps: [], privs: [1], exports: {}, body: [['provide', 1], ['spawn', 11]], inst: 10 },
  /* 11 S2 */ { deps: [['l', 1]], privs: [1], exports: {}, body: [['op', 1, 9, 9], ['provide', 1], ['spawn', 6]], inst: 11 }, // 只由 S 装: 遮蔽
  /* 12 D  */ { deps: [], privs: [], exports: { 0: 0 }, body: [['provide', 0]], inst: 0 },          // 与 H 同一个实例 id
]
export const NAMES = ['H', 'M', 'T', 'C', 'C2', 'V', 'R', 'V2', 'PS', 'K', 'S', 'S2', 'D']
export const KEYS = [0, 1]
const CHILDREN = { 5: [6], 7: [6], 8: [9], 10: [11, 6] }
const INSERTABLE = LIB.map((_, c) => c).filter(c => c !== 9 && c !== 11)

function* scripts(len, prefix = [], inserts = []) {
  if (prefix.length === len) { yield { script: prefix, inserts }; return }
  for (const c of INSERTABLE) yield* scripts(len, [...prefix, { op: 'insert', c }], [...inserts, c])
  for (let i = 0; i < inserts.length; i++)
    for (const op of ['dispose', 'restart']) yield* scripts(len, [...prefix, { op, i }], inserts)
}

// 加载中途的动作: 在某个会加载的组件的第 j 条指令之前执行
function* armedFor(inserts) {
  const loaders = new Set(inserts)
  for (const c of [...loaders]) for (const k of CHILDREN[c] ?? []) { loaders.add(k); for (const g of CHILDREN[k] ?? []) loaders.add(g) }
  for (const c of loaders) {
    for (let j = 0; j <= LIB[c].body.length; j++) {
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
      yield { id: `s${n++}`, script }
      if (len > maxArmedLen) continue
      for (const a of armedFor(inserts)) yield { id: `s${n++}`, script: [...script, a] }
    }
  }
}

export function describe(script) {
  return script.map(a => {
    const what = a.op === 'insert' ? `insert ${NAMES[a.c]}` : `${a.op} #${a.i}`
    return a.at ? `${what} @${NAMES[a.at[0]]}:${a.at[1]}` : what
  }).join(', ')
}
