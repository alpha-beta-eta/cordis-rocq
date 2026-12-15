// ReachSpawn.v 的 twice_rank: 没有失败, 两个输入 (插入 D, 重启 X), D 开始两次?
// X 提供 x 并 spawn P; P 提供 k; D 依赖 k; R 依赖 x (R 的卸载要花时间).
import { Context } from 'cordis'

const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const log = []
const t0 = Date.now()
const note = (s) => log.push(`${String(Date.now() - t0).padStart(4)}ms ${s}`)

function P(ctx) { note('P begin'); ctx.provide('k', {}); ctx.effect(() => () => note('P end')) }
function X(ctx) { note('X begin'); ctx.provide('x', {}); ctx.plugin(P); ctx.effect(() => () => note('X end')) }
const R = { inject: ['x'], apply(ctx) { note('R begin'); ctx.effect(() => async () => { await sleep(50); note('R end') }) } }
let dBegins = 0
const D = { inject: ['k'], apply(ctx) { dBegins++; note(`D begin #${dBegins}`); ctx.effect(() => () => note('D end')) } }

const root = new Context()
root.on('internal/error', () => {})
const fx = root.plugin(X)
root.plugin(R)
await sleep(20)
note('--- inputs: restart X, insert D')
fx.restart()
root.plugin(D)
await sleep(300)
console.log(log.join('\n'))
console.log(`D began ${dBegins} time(s)`)
process.exit(0)
