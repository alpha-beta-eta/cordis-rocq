// DESIGN.md 差异 j、k 的见证 (2.1 节).
// j: 父 fiber 先登记效应 early, 再装一个清理要 50 ms 的子 fiber, 再登记效应 late. dispose 父 fiber 时,
//    late、early 先撤销 (逆序启动, 不等子 fiber, 即差异 e), 子 fiber 清理完之后父 fiber 的 dispose 才兑现.
// k: ctx.effect 返回的 disposer 单独调用只撤销这一项; 父 fiber 卸载时撤销其余的, 不重跑它.
// 用法 (WSL, 仓库根目录):
//   node --no-warnings --import ./checker/register.mjs difftest/cordis/parent-child.mjs
//   CORDIS_ENTRY=<上游>/packages/core/src/index.ts node --no-warnings --import ./checker/register.mjs difftest/cordis/parent-child.mjs
import assert from 'node:assert'
import { Context } from '@deepseek-ai/cordis'

const tick = (ms) => new Promise((r) => setTimeout(r, ms))
// dsh 的 Context 没有 use (经代理读它会抛错); 上游 #478 起 plugin 弃用, 改用 use
const use = (ctx, p) => process.env.CORDIS_ENTRY ? ctx.use(p) : ctx.plugin(p)
const dispose = (f) => f.dispose ? f.dispose() : f()

const log = []
const child = { name: 'child', apply(ctx) { ctx.effect(() => () => tick(50).then(() => log.push('child cleanup done'))) } }
const parent = {
  name: 'parent',
  apply(ctx) {
    ctx.effect(() => () => { log.push('early undone') })
    use(ctx, child)
    ctx.effect(() => () => { log.push('late undone') })
  },
}
const pf = use(new Context(), parent)
await tick(20)
await dispose(pf)
log.push('parent dispose resolved')
console.log('j:', log.join(' | '))
assert.deepStrictEqual(log, ['late undone', 'early undone', 'child cleanup done', 'parent dispose resolved'])

const k = []
let a
const pk = use(new Context(), {
  name: 'k',
  apply(ctx) {
    a = ctx.effect(() => () => { k.push('A undone') }, 'A')
    ctx.effect(() => () => { k.push('B undone') }, 'B')
  },
})
await tick(20)
await a()
k.push('after A alone')
await dispose(pk)
console.log('k:', k.join(' | '))
assert.deepStrictEqual(k, ['A undone', 'after A alone', 'B undone'])
console.log('ok')
