// Cordis 一侧带载荷的反应的用例: ../rt/gen-intersect.mjs 的组件库与脚本, 去掉插入冲突.
// 用法: node gen-intersect.mjs [最大脚本长度, 默认 3] > cases.json   (run.sh 在 DIFFTEST_LIB=intersect 时用它)
//
// 插入冲突 (差异 c: Cordis 接受与在场 fiber 提供同一个键的组件, 演算的 O-Insert 拒绝) 是已知的宿主层分歧,
// 核心组件库 (gen.mjs) 已经给出它的见证; replay 在第一个分歧处停下, 它会遮住之后的一切. 所以这里不留这样的脚本:
// 插入 (含中途插入) 一个组件时, 若此前插入、还没被 dispose 的某个组件提供同一个键, 这个用例就不要.
// rt.js 一侧拒绝这样的插入 (rt/run.mjs 记 refuse), 所以 rt 对拍保留它们.

import { LIB, cases as all, describe, NAMES, SCOPE } from '../rt/gen-intersect.mjs'

export { LIB, describe, NAMES, SCOPE }

const overlaps = (c1, c2) => LIB[c1].provs.some((k) => LIB[c2].provs.includes(k))

// 按脚本的书写次序模拟插入与 dispose. 中途动作写在最后, 但发生在某次加载的中途, 那时之前的顶层动作都已执行,
// 而且它不可能早于挂它的那个组件的插入; 为了不漏判, 中途插入按"所有顶层动作之后"与"所有顶层插入在场"两种都查.
function clashes(script) {
  const live = []
  const top = script.filter((a) => !a.at)
  for (const a of top) {
    if (a.op === 'insert') {
      if (live.some((c) => c !== null && overlaps(a.c, c))) return true
      live.push(a.c)
    } else if (a.op === 'dispose' && live[a.i] !== undefined) live[a.i] = null
  }
  const everInserted = top.filter((a) => a.op === 'insert').map((a) => a.c)
  return script.some((a) => a.at && a.op === 'insert' && everInserted.some((c) => overlaps(a.c, c)))
}

export function* cases(maxLen = 3) {
  for (const tc of all(maxLen)) if (!clashes(tc.script)) yield tc
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const maxLen = Number(process.argv[2] ?? 3)
  process.stdout.write(JSON.stringify({ lib: LIB, cases: [...cases(maxLen)] }))
}
