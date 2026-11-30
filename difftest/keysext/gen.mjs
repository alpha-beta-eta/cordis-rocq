// 键卫生组合的对拍 (rt.js 的 keys: "scoped" 对 keys/theories/KeysOptional.v 与 KeysIntersect.v) 的用例: 两个固定的
// 组件库, 加上有界枚举的编排脚本. 形状与 ../keys/gen.mjs 相同 (cases、describe); KEYSEXT_LIB=optional | intersect 选库.
//
// 名字是自然数. 组件: deps 是 [['g', 名字]] (导出依赖) 或 [['l', 名字]] (私有依赖); privs 私有地提供的名字;
// exports 导出名 -> 优先级; inst 实例 id.
//
// optional 库: opt 是可选的导出名 (至多一个), body 是名字不在场时的程序, bodyP 是在场时的程序.
// intersect 库: handlers 是处理器族的偏移, 第 i 个处理器在载荷 e 处是组件 off + e. 名字 10 + e 是 agent e 的条目
// (rt.js 里写成 `a#e`), 反应子 fiber 直接 put 在它上面. 脚本多一种动作 emit e: 发事件, 载荷 { agent: e }.

const OPTIONAL = {
  LIB: [
    /* 0  X  */ { deps: [], opt: [], privs: [], exports: { 2: 0 }, body: [['provide', 2]], inst: 0 },
    /* 1  Y  */ { deps: [], opt: [], privs: [], exports: { 2: 1 }, body: [['provide', 2]], inst: 1 },   // 优先级更高
    /* 2  Z  */ { deps: [], opt: [], privs: [], exports: { 2: 0 }, body: [['provide', 2]], inst: 2 },   // 与 X 并列
    /* 3  O  */ { deps: [], opt: [2], privs: [], exports: {}, body: [], bodyP: [['op', 2, 1, 1]], inst: 3 },
    /* 4  O2 */ { deps: [], opt: [2], privs: [], exports: {}, body: [], bodyP: [['op', 2, 2, 2], ['op', 2, 3, 3]], inst: 4 },
    /* 5  P  */ { deps: [], opt: [2], privs: [], exports: {}, body: [['spawn', 6]], bodyP: [['spawn', 6]], inst: 5 },
    /* 6  Q  */ { deps: [], opt: [2], privs: [], exports: {}, body: [], bodyP: [['op', 2, 4, 4]], inst: 6 },  // 只由 P 或 Pn 装
    /* 7  Pn */ { deps: [], opt: [], privs: [], exports: {}, body: [['spawn', 6]], inst: 7 },                 // 父不声明可选名
    /* 8  H  */ { deps: [], opt: [], privs: [], exports: { 0: 0 }, body: [['provide', 0]], inst: 8 },
    /* 9  R  */ { deps: [['g', 0]], opt: [2], privs: [], exports: {}, body: [['op', 0, 5, 5]], bodyP: [['op', 0, 5, 5], ['op', 2, 6, 6]], inst: 9 },
  ],
  NAMES: ['X', 'Y', 'Z', 'O', 'O2', 'P', 'Q', 'Pn', 'H', 'R'],
  KEYS: [0, 2],
  CHILDREN: { 5: [6], 7: [6] },
  ONLY_CHILD: [6],
  EMIT: false,
}

const INTERSECT = {
  LIB: [
    /* 0  A0  */ { deps: [], privs: [], exports: { 10: 0 }, body: [['provide', 10]], inst: 0 },
    /* 1  A1  */ { deps: [], privs: [], exports: { 11: 0 }, body: [['provide', 11]], inst: 1 },
    /* 2  A0b */ { deps: [], privs: [], exports: { 10: 0 }, body: [['provide', 10]], inst: 2 },   // 与 A0 并列
    /* 3  W   */ { deps: [], privs: [], exports: {}, body: [], handlers: [5], inst: 3 },
    /* 4  W2  */ { deps: [['g', 0]], privs: [], exports: {}, body: [['op', 0, 1, 1]], handlers: [7], inst: 4 },
    /* 5  E0  */ { deps: [['g', 10]], privs: [], exports: {}, body: [['op', 10, 2, 2]], inst: 5 },               // W 在 e=0
    /* 6  E1  */ { deps: [['g', 11]], privs: [], exports: {}, body: [['op', 11, 3, 3]], inst: 6 },               // W 在 e=1
    /* 7  F0  */ { deps: [['g', 0], ['g', 10]], privs: [], exports: {}, body: [['op', 10, 4, 4], ['op', 0, 5, 5]], inst: 7 }, // W2 在 e=0
    /* 8  F1  */ { deps: [['g', 0], ['g', 11]], privs: [], exports: {}, body: [['op', 11, 6, 6], ['op', 0, 7, 7]], inst: 8 }, // W2 在 e=1
    /* 9  G   */ { deps: [], privs: [], exports: { 0: 0 }, body: [['provide', 0]], inst: 9 },
  ],
  NAMES: ['A0', 'A1', 'A0b', 'W', 'W2', 'E0', 'E1', 'F0', 'F1', 'G'],
  KEYS: [0, 10, 11],
  CHILDREN: {},
  ONLY_CHILD: [5, 6, 7, 8],
  EMIT: true,
}

const MODE = process.env.KEYSEXT_LIB ?? 'optional'
const SPEC = MODE === 'intersect' ? INTERSECT : OPTIONAL
export const { LIB, NAMES, KEYS, CHILDREN, EMIT } = SPEC
export { MODE }
const INSERTABLE = LIB.map((_, c) => c).filter(c => !SPEC.ONLY_CHILD.includes(c))

function* scripts(len, prefix = [], inserts = []) {
  if (prefix.length === len) { yield { script: prefix, inserts }; return }
  for (const c of INSERTABLE) yield* scripts(len, [...prefix, { op: 'insert', c }], [...inserts, c])
  for (let i = 0; i < inserts.length; i++)
    for (const op of ['dispose', 'restart']) yield* scripts(len, [...prefix, { op, i }], inserts)
  if (EMIT && inserts.length) for (const e of [0, 1]) yield* scripts(len, [...prefix, { op: 'emit', e }], inserts)
}

// 加载中途的动作: 在某个会加载的组件的第 j 条指令之前执行
function* armedFor(inserts) {
  const loaders = new Set(inserts)
  for (const c of [...loaders]) for (const k of CHILDREN[c] ?? []) loaders.add(k)
  for (const c of loaders) {
    const len = Math.max(LIB[c].body.length, (LIB[c].bodyP ?? []).length)
    for (let j = 0; j <= len; j++) {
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
    const what = a.op === 'insert' ? `insert ${NAMES[a.c]}` : a.op === 'emit' ? `emit ${a.e}` : `${a.op} #${a.i}`
    return a.at ? `${what} @${NAMES[a.at[0]]}:${a.at[1]}` : what
  }).join(', ')
}
