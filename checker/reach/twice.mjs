// ReachSpawn.v 的 twice: 单个输入 (插入 A) 之后, D 开始两次?
// A spawn G、P 然后失败; G 提供 j; Y 依赖 j 并 spawn P; P 提供 k; D 依赖 k.
import { Context } from 'cordis'

const sleep = (ms) => new Promise((r) => setTimeout(r, ms))
const log = []
const t0 = Date.now()
const note = (s) => log.push(`${String(Date.now() - t0).padStart(4)}ms ${s}`)

const DELAY_A = Number(process.env.DELAY_A ?? 50)   // A 加载多久后失败
const DELAY_Y = Number(process.env.DELAY_Y ?? 100)  // Y 加载多久后 spawn P

function G(ctx) { note('G begin'); ctx.provide('j', {}); ctx.effect(() => () => note('G end')) }
function P(ctx) { note('P begin'); ctx.provide('k', {}); ctx.effect(() => () => note('P end')) }
async function A(ctx) {
  note('A begin')
  ctx.plugin(G)
  ctx.plugin(P)
  await sleep(DELAY_A)
  note('A fail')
  throw new Error('A fails')
}
let dBegins = 0
const D = { inject: ['k'], apply(ctx) { dBegins++; note(`D begin #${dBegins}`); ctx.effect(() => () => note('D end')) } }
const Y = {
  inject: ['j'],
  async apply(ctx) {
    note('Y begin')
    ctx.effect(() => () => note('Y end'))
    await sleep(DELAY_Y)
    note('Y spawns P')
    ctx.plugin(P)
  },
}

const root = new Context()
root.on('internal/error', () => {})
root.plugin(Y)
root.plugin(D)
await sleep(10)
note('--- input: insert A')
root.plugin(A)
await sleep(DELAY_A + DELAY_Y + 200)
console.log(log.join('\n'))
console.log(`D began ${dBegins} time(s)`)
process.exit(0)
