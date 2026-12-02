// cordis#305 的见证: 手动调用 ctx.effect 返回的 disposer 之后, 清理还在途, 依赖的提供者先被卸载.
// 照 #305 的复现写, 只把文件描述符换成一个 closed 标记: 提供者卸载时把服务"关掉",
// 依赖者的清理等一个闸门之后再用服务. 期望: 提供者等依赖者的清理做完才关.
// 用法同 teardown-order.mjs (WSL, 仓库根目录, 可选 CORDIS_ENTRY).
import { Context } from 'cordis'

const root = new Context()
const events = []
let gateOpen
const gate = new Promise((resolve) => { gateOpen = resolve })
let stopWorker

const provider = root.plugin({
  name: 'report-file',
  apply(ctx) {
    let closed = false
    ctx.provide('reportFile', {
      append() { if (closed) throw new Error('service closed'); events.push('report saved') },
    })
    ctx.effect(() => () => { closed = true; events.push('file closed') })
  },
})
await new Promise((resolve) => setTimeout(resolve, 20))
root.plugin({
  name: 'reporting-worker',
  inject: ['reportFile'],
  apply(ctx) {
    const file = ctx.reportFile
    stopWorker = ctx.effect(() => async () => {
      events.push('worker cleanup started')
      await gate
      try { file.append() } catch (error) { events.push(`append failed: ${error.message}`) }
    })
  },
})
await new Promise((resolve) => setTimeout(resolve, 20))
const cleanup = stopWorker()
const unloading = provider.dispose()
await new Promise((resolve) => setImmediate(resolve))
gateOpen()
await cleanup
await unloading
const entry = process.env.CORDIS_ENTRY ?? 'dsh vendored'
console.log(JSON.stringify({ entry, events }))
const ok = events.indexOf('report saved') >= 0 && events.indexOf('report saved') < events.indexOf('file closed')
console.log(ok ? '#305 does not reproduce: provider waited for the cleanup' : '#305 reproduces: provider closed first')
