// cordis#358 的见证 (SUGGESTIONS.md 2.1, 演算 errors/theories/Queue.v 的 q358_obs):
// 提供者有依赖者时, dispose 旧实例后不等它卸载完就装上新实例. 旧绑定要等依赖者退出才从 store 删掉,
// 新实例的 provide 撞名.
// 期望 (演算): 新实例排队, 旧实例移除后接上, 提供者与依赖者都 ACTIVE, 依赖者读到新值.
// 上游 8dece7f 与 dsh 的 Cordis: 新实例永久 FAILED, 依赖者停在 PENDING.
// 用法同 teardown-order.mjs (WSL, 仓库根目录, 可选 CORDIS_ENTRY).
import * as cordis from 'cordis'

const { Context } = cordis
const stateName = (fiber) => {
  const s = fiber.state
  return typeof s === 'number' && cordis.FiberState ? cordis.FiberState[s] : String(s)
}
const tick = (ms = 20) => new Promise((resolve) => setTimeout(resolve, ms))

const root = new Context()
let id = 0
const Provider = {
  name: 'provider',
  apply(ctx) { ctx.provide('svc', { id: ++id }) },
}
const seen = []
const Consumer = {
  name: 'consumer',
  inject: ['svc'],
  apply(ctx) {
    seen.push(ctx.svc.id)
    // 依赖者的清理是异步的, 旧提供者因此要等一会儿才撤服务
    ctx.effect(() => async () => { await tick(10) })
  },
}

const p1 = root.plugin(Provider)
const c = root.plugin(Consumer)
await tick()
p1.dispose()
const p2 = root.plugin(Provider)
await tick(100)

const result = { provider: stateName(p2), consumer: stateName(c), seen }
console.log(JSON.stringify({ entry: process.env.CORDIS_ENTRY ?? 'dsh vendored', ...result }))
const ok = result.provider === 'ACTIVE' && result.consumer === 'ACTIVE' && seen.at(-1) === id
console.log(ok
  ? 'ok: the new provider waited for the old one and took over'
  : 'the new provider failed on the retiring binding (reproduces #358)')
