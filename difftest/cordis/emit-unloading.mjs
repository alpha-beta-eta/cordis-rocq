// SUGGESTIONS.md 2.3 的见证 (演算 Examples/EmitUnload.v 的 cordis_delivers_unloading):
// 提供者卸载时先等依赖者退出, 才撤销自己的监听器; 这段时间里它已离开 ACTIVE, 却照样收到事件.
// 场景: index 插件提供 'index' 并监听全局事件 'tick'; 依赖者 search 的清理等一个闸门.
// 卸掉 index 后、闸门打开前发一次 'tick', 看 index 的处理器是否运行.
// 用 ctx.on / ctx.emit (上游 #478 起弃用但仍转发到全局事件), 两个 Cordis 都能跑.
// 期望 (演算): 离开 ACTIVE 的组件收不到事件. 上游 8dece7f 与 dsh 的 Cordis 投递给它.
// 用法同 teardown-order.mjs (WSL, 仓库根目录, 可选 CORDIS_ENTRY).
import * as cordis from 'cordis'

const { Context } = cordis
const stateName = (fiber) => {
  const s = fiber.state
  return typeof s === 'number' && cordis.FiberState ? cordis.FiberState[s] : String(s)
}
const tick = (ms = 20) => new Promise((resolve) => setTimeout(resolve, ms))

const root = new Context()
const events = []
const index = root.plugin({
  name: 'index',
  apply(ctx) {
    ctx.provide('index', { size: () => 1 })
    ctx.on('tick', () => {
      events.push(`index handled tick while ${stateName(ctx.fiber)}`)
    })
  },
})
await tick()

let gateOpen
const gate = new Promise((resolve) => { gateOpen = resolve })
root.plugin({
  name: 'search',
  inject: ['index'],
  apply(ctx) {
    ctx.effect(() => async () => { await gate })
  },
})
await tick()

const disposal = index.dispose()
await tick()
events.push(`index: ${stateName(index)}`)
root.emit('tick')
gateOpen()
await disposal

const entry = process.env.CORDIS_ENTRY ?? 'dsh vendored'
console.log(JSON.stringify({ entry, events }, null, 2))
const delivered = events.some((e) => e.startsWith('index handled tick'))
console.log(delivered
  ? 'the unloading provider still received the event (reproduces)'
  : 'ok: the unloading provider received no event')
