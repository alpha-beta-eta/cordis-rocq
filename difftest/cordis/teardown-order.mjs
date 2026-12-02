// DESIGN.md 差异 e 的见证: 卸载时 disposer 并发启动, 子 fiber 的异步清理读不到父 fiber 提供的服务.
// 子 fiber 不 inject 这个服务, 只经 locate 沿父链读到它 (所以不在 dependents 里, 守卫不等它).
// 三种写法, 父 fiber 都先 provide 'svc' 再装子 fiber, 子 fiber 的清理先 await 一段时间再读 ctx.svc:
//   direct    父 fiber 直接 ctx.plugin(child)
//   separate  provide 和 plugin 各在一个效应迭代器里
//   same      provide 和 plugin 在同一个效应迭代器里 (效应内部按 LIFO 串行)
// 用法 (WSL, 仓库根目录):
//   node --no-warnings --import ./checker/register.mjs difftest/cordis/teardown-order.mjs
//   CORDIS_ENTRY=/mnt/d/cordis/packages/core/src/index.ts node --no-warnings --import ./checker/register.mjs difftest/cordis/teardown-order.mjs
import { Context } from 'cordis'

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms))

function child(record, live) {
  return (ctx) => {
    try { live(ctx.svc?.v) } catch (error) { live(`throws ${error?.message ?? error}`) }
    ctx.effect(() => async () => {
      await sleep(10)
      let seen
      try { seen = ctx.svc?.v } catch (error) { seen = `throws ${error?.message ?? error}` }
      record(seen)
    }, 'child cleanup')
  }
}

const shapes = {
  direct: (record, live) => (ctx) => {
    ctx.provide('svc', { v: 1 })
    ctx.plugin(child(record, live))
  },
  separate: (record, live) => (ctx) => {
    ctx.effect(function* () { yield ctx.provide('svc', { v: 1 }) })
    ctx.effect(function* () { yield ctx.plugin(child(record, live)).dispose })
  },
  same: (record, live) => (ctx) => {
    ctx.effect(function* () {
      yield ctx.provide('svc', { v: 1 })
      yield ctx.plugin(child(record, live)).dispose
    })
  },
}

const results = {}, running = {}
for (const [name, shape] of Object.entries(shapes)) {
  const root = new Context()
  let seen = 'cleanup did not run', live = 'child did not load'
  const fiber = root.plugin(shape((v) => { seen = v }, (v) => { live = v }))
  await sleep(20)
  await fiber.dispose()
  await sleep(30)
  results[name] = seen
  running[name] = live
}
const entry = process.env.CORDIS_ENTRY ?? 'dsh vendored'
console.log(JSON.stringify({ entry, running, results }))
// 期望: 运行时三种写法都读到 1; 清理时只有 same 读到 1
const ok = Object.values(running).every((v) => v === 1) &&
  results.same === 1 && results.direct !== 1 && results.separate !== 1
console.log(ok ? 'difference e reproduces' : 'difference e does NOT reproduce as described')
