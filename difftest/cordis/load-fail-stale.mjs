// 加载途中依赖被撤走、这次加载又抛了错: 依赖回来以后插件能否再加载.
// 依赖者 reporting-worker 的第一次加载等一个闸门后抛错; 闸门打开前卸掉它的提供者 report-file
// (撤服务要等依赖者的这次加载结束), 之后重新装上提供者.
// 期望: 依赖已经换掉, 这次加载作废, 它的错误只报告、不算失败; 提供者回来后依赖者重新加载, 落在 ACTIVE.
// 上游 1d10b98 与 2d9c081 如此 (epoch 含依赖的 uid, 依赖一变旧加载就作废). 从 91f6069 (#467) 起
// epoch 是计数器, 依赖变化不再推进它 (fiber.ts 的 _stage 不调 _bump), 错误记成失败, 依赖者停在
// FAILED, 依赖回来也不再加载 (_advanceInactive 走 _failure 分支), 只有手动 restart() 能解开.
// 8dece7f 相同. 对照: KEEP=1 时提供者不走, 加载照样抛错, 两版都记成 FAILED.
// 注意: 加载中已经拿到的服务一直可用到加载结束, 所以"依赖撤走导致加载出错"本身碰不到这条路径;
// 碰到的是加载因别的原因 (超时、外部资源) 出错, 而依赖恰在此时离开.
// 用法同 teardown-order.mjs (WSL, 仓库根目录):
//   CORDIS_ENTRY=<上游>/packages/core/src/index.ts node --no-warnings --import ./checker/register.mjs difftest/cordis/load-fail-stale.mjs
import * as cordis from 'cordis'

const { Context } = cordis
const stateName = (fiber) => {
  const s = fiber.state
  return typeof s === 'number' && cordis.FiberState ? cordis.FiberState[s] : String(s)
}
const tick = (ms = 20) => new Promise((resolve) => setTimeout(resolve, ms))

const root = new Context()
const events = []
let gateOpen
const gate = new Promise((resolve) => { gateOpen = resolve })

const reportFile = {
  name: 'report-file',
  apply(ctx) {
    ctx.provide('reportFile', { append(line) { events.push(`append ${line}`) } })
  },
}

let loads = 0
const worker = root.plugin({
  name: 'reporting-worker',
  inject: ['reportFile'],
  async apply(ctx) {
    const n = ++loads
    if (n === 1) {
      await gate
      throw new Error('load 1 failed (e.g. a timeout)')
    }
    ctx.reportFile.append(`from load ${n}`)
  },
})

let provider = root.plugin(reportFile)
await tick()
events.push(`worker: ${stateName(worker)}`)

const unloading = process.env.KEEP ? undefined : provider.dispose()
await tick()
gateOpen()
await unloading
await tick()
events.push(`after load 1 threw${process.env.KEEP ? '' : ' and the provider left'}: ${stateName(worker)}`)

if (!process.env.KEEP) provider = root.plugin(reportFile)
await tick(50)
events.push(`at the end: ${stateName(worker)}, loads = ${loads}`)

const entry = process.env.CORDIS_ENTRY ?? 'dsh vendored'
console.log(JSON.stringify({ entry, keep: !!process.env.KEEP, events }, null, 2))
const final = stateName(worker)
console.log(final === 'ACTIVE'
  ? 'ok: the superseded load did not fail the worker; it reloaded when the provider returned'
  : `worker stays ${final}${process.env.KEEP ? ' (control: expected)' : ' after its dependency returned (reproduces)'}`)
