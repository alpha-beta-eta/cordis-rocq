// Fresh 的几个场景, 用 fresh.mjs 的检查器. 运行方式见 README.md.
import { run, sleep } from './fresh.mjs'

// 1. ReachTwice.v: E 提供 k0; A 依赖 k0、提供 k1; D 依赖 k1. 两个输入: 插入 D, 重启 E.
//    演算里坏调度让 D 对着已失去目标的 A 开始. Cordis 在 E 离开 ACTIVE 时同步通知 A.
for (const order of ['insert D, restart E', 'restart E, insert D']) {
  await run(`ReachTwice (${order})`, async (root, { wrap, note }) => {
    const E = wrap('E', null, (ctx) => { ctx.provide('k0', {}) })
    const A = wrap('A', ['k0'], (ctx) => { ctx.provide('k1', {}) })
    const D = wrap('D', ['k1'])
    const fe = root.plugin(E)
    root.plugin(A)
    await sleep(20)
    note(`--- inputs: ${order}`)
    if (order.startsWith('insert')) { root.plugin(D); fe.restart() } else { fe.restart(); root.plugin(D) }
    await sleep(100)
  })
}

// 2. 同上, A 的加载要花时间: E 重启后 A 重新加载期间插入 D.
await run('ReachTwice, A loads slowly', async (root, { wrap, note }) => {
  const E = wrap('E', null, (ctx) => { ctx.provide('k0', {}) })
  const A = wrap('A', ['k0'], async (ctx) => { await sleep(30); ctx.provide('k1', {}) })
  const D = wrap('D', ['k1'])
  const fe = root.plugin(E)
  root.plugin(A)
  await sleep(60)
  note('--- inputs: restart E; 10ms later insert D')
  fe.restart()
  await sleep(10)
  root.plugin(D)
  await sleep(150)
})

// 3. ReachSpawn.v 的 twice (单输入, 持有子 fiber 的加载失败).
await run('twice (spawn, A fails)', async (root, { wrap, note }) => {
  const G = wrap('G', null, (ctx) => { ctx.provide('j', {}) })
  const P = wrap('P', null, (ctx) => { ctx.provide('k', {}) })
  const A = wrap('A', null, async (ctx) => { ctx.plugin(G); ctx.plugin(P); await sleep(50); note('A fails'); throw new Error('A fails') })
  const Y = wrap('Y', ['j'], async (ctx) => { await sleep(100); ctx.plugin(P) })
  const D = wrap('D', ['k'])
  root.plugin(Y)
  root.plugin(D)
  await sleep(10)
  note('--- input: insert A')
  root.plugin(A)
  await sleep(350)
})

// 4. ReachSpawn.v 的 twice_rank (两个输入, 没有失败).
await run('twice_rank (spawn)', async (root, { wrap, note }) => {
  const P = wrap('P', null, (ctx) => { ctx.provide('k', {}) })
  const X = wrap('X', null, (ctx) => { ctx.provide('x', {}); ctx.plugin(P) })
  const R = wrap('R', ['x'], (ctx) => { ctx.effect(() => async () => { await sleep(50) }) })
  const D = wrap('D', ['k'])
  const fx = root.plugin(X)
  root.plugin(R)
  await sleep(20)
  note('--- inputs: restart X, insert D')
  fx.restart()
  root.plugin(D)
  await sleep(200)
})

// 5. 提供者在 UPDATING 中: _setEpoch 见到进行中的阶段就返回, A 仍 isReady、仍可解析,
//    目标却已过时. 输入: 更新 A 的配置 (A 的 update 处理器要 100ms), 重启 E, 插入 D.
await run('provider UPDATING when its upstream restarts', async (root, { wrap, note }) => {
  const E = wrap('E', null, (ctx) => { ctx.provide('k0', {}) })
  const A = wrap('A', ['k0'], (ctx) => {
    ctx.provide('k1', {})
    ctx.fiber.on('update', async () => { note('A update handler starts'); await sleep(100); note('A update handler ends') })
  })
  const D = wrap('D', ['k1'])
  const fe = root.plugin(E)
  const fa = root.plugin(A, {})
  await sleep(20)
  note('--- inputs: update A, restart E, insert D')
  fa.update({ v: 1 }).catch(() => {})
  await sleep(10)
  fe.restart()
  await sleep(10)
  root.plugin(D)
  await sleep(300)
})

// 6. 同 5, 但 D 早已 Active: A 的上游变了, D 不被通知, 一直留着 (不是开始或激活, 只记一笔).
await run('dependent already ACTIVE while provider is UPDATING', async (root, { wrap, note }) => {
  const E = wrap('E', null, (ctx) => { ctx.provide('k0', {}) })
  const A = wrap('A', ['k0'], (ctx) => {
    ctx.provide('k1', {})
    ctx.fiber.on('update', async () => { await sleep(100) })
  })
  const D = wrap('D', ['k1'])
  const fe = root.plugin(E)
  const fa = root.plugin(A, {})
  const fd = root.plugin(D)
  await sleep(20)
  note('--- inputs: update A, restart E')
  fa.update({ v: 1 }).catch(() => {})
  await sleep(10)
  fe.restart()
  await sleep(10)
  const { staleness } = await import('./fresh.mjs')
  note(`D state ${fd._state}, staleness: ${staleness(fd).join('; ') || 'none'}`)
  await sleep(300)
})
process.exit(0)
