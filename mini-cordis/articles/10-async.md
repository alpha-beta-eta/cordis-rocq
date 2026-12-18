# mini-cordis（十）：异步加载

到目前为止，插件在 `apply` 里一口气做完所有事。真实插件经常要等待：连服务器、读文件、请求网络。这一篇处理加载过程中等待的情况。

## 异步插件

`apply` 可以返回 Promise：

```ts
const slow = {
  inject: ['tools'],
  async apply(ctx: Context) {
    await delay(10)
    const registry = ctx.get('tools') as ToolRegistry
    ctx.effect(() => registry.register(runTestsTool))
  },
}
```

`app.plugin(slow)` 返回时，插件还没有安装完成：

```ts
const slowCtx = app.plugin(slow)
slowCtx.state // 'loading'
await app.settle()
slowCtx.state // 'active'
```

`#finishAsync()` 等 `apply` 返回的 Promise 完成，再把 fiber 标成 `active`。如果 Promise 被拒绝，它和同步失败一样调用 `#teardown()` 回滚，然后停在 `failed`。

## 加载途中情况变了

异步带来了一个新问题：在等待期间，插件依赖的 provider 可能被卸载。

例如 `slow` 正在等待 15 毫秒，第 5 毫秒时 provider A 被卸载。A 的 `provide` disposer 通知 `slow`，`slow` 还在 `loading`。`deactivate()` 做三件事：

- 把 fiber 的 activation 编号加一，并把 `stale` 标成 `true`；
- 撤走这个 fiber 自己提供的 service（如果有）；
- 等当前正在进行的 `#finishAsync()` 结束，再做清理。

等 `delay(15)` 返回时，`slow` 的代码继续执行，第一件事是调用 `ctx.get('tools')` 或 `ctx.effect()`。`ctx.effect()` 在 `#assertCanEffect()` 里发现 `stale`，抛出内部的 `CANCELLED`。异步 `apply` 被这个异常中断，`#finishAsync()` 发现 activation 编号已经变了，不再把 fiber 标成 `active`，也不记录为失败，而是让它停在 `waiting`。

如果插件在 `await` 之后没有调用 `ctx.effect()`，`#finishAsync()` 在 Promise 完成后同样会检查编号，发现过期就放弃这次结果。这样旧的一次加载不会把注册写进已经不存在的 provider。

之后新的 provider B 就绪，runtime 再次通知 `slow`，它从 `waiting` 重新开始一次 `apply`，这次向 B 注册。

## 测试

`test/10-async.test.ts` 检查：

- 异步插件加载完成后进入 `active`，卸载时能撤销注册；
- 加载途中 provider 卸载，旧加载不会完成注册；新 provider 就绪后重新加载，只注册一次；
- 异步插件抛错时回滚并进入 `failed`。

运行：

```sh
nix shell nixpkgs#nodejs_22 -c node --test test/10-async.test.ts
```

## 边界

- **等待本身不能中断。** `delay(15)` 的定时器还在走，runtime 只能等 Promise 结束后丢弃过期结果，不能真的取消一个正在等待的 Promise。
- **await 之前的修改不在恢复记录里。** 如果插件在 `await` 前直接修改了全局状态而没有经过 `ctx.effect()`，取消时撤销不了。
- **mini-cordis 的 `ctx.effect()` 目前只支持同步函数和 generator。** 真实 Cordis 的 effect 还支持返回 Promise 和异步迭代器，mini 把异步操作放在 `apply` 的 `await` 中完成。

## 和真实 Cordis 对照

`vendor/cordis/src/fiber.ts` 的 `Effect` 类型包括函数、Promise、同步/异步迭代器；清理过程中的异步 disposer 也由 runtime 等待。draft 第 44 行、198 行附近讨论了重试、取消和异步加载时上下文变化的问题。mini-cordis 的 activation 编号和 `stale` 标记是这个问题的一个最小实现，没有处理配置快照和 epoch 的完整细节。

## 练习

1. 在 `slow.apply` 的 `await` 前后各打印一次日志，观察取消时两次打印都发生，但注册没有发生。
2. 让 `slow` 在 `await` 之后返回一个 disposer，而不是通过 `ctx.effect` 注册，检查过期时 dispose 是否会被调用（提示：看 `#adoptResult`）。
3. 把 `delay(15)` 改成在 provider 卸载后立刻重新安装 provider B，确认旧加载不会被误认为新加载。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/10-async.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install, type Context } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

const delay = (ms: number) => new Promise<void>((resolve) => setTimeout(resolve, ms))

test('异步插件加载完成后进入 active', async () => {
  const tools = new ToolRegistry()
  const log: string[] = []
  const slow = {
    inject: ['tools'],
    async apply(ctx: Context) {
      await delay(10)
      log.push('after await')
      ctx.effect(() => {
        const dispose = (ctx.get('tools') as ToolRegistry).register(runTestsTool)
        log.push('registered')
        return () => {
          log.push('unregistered')
          dispose()
        }
      })
    },
  }

  const app = install((ctx) => ctx.provide('tools', tools))
  const slowCtx = app.plugin(slow)
  assert.equal(slowCtx.state, 'loading')
  await app.settle()
  assert.equal(slowCtx.state, 'active')
  assert.deepEqual(tools.names(), ['run_tests'])
  assert.deepEqual(log, ['after await', 'registered'])
  await app.dispose()
  assert.deepEqual(log, ['after await', 'registered', 'unregistered'])
})

test('加载途中 provider 退出，旧加载不会完成注册，新 provider 就绪后重来', async () => {
  const registryA = new ToolRegistry()
  const registryB = new ToolRegistry()
  const log: string[] = []

  const slow = {
    inject: ['tools'],
    async apply(ctx: Context) {
      log.push('start load')
      await delay(15)
      const registry = ctx.get('tools') as ToolRegistry
      ctx.effect(() => {
        const dispose = registry.register(runTestsTool)
        log.push('registered')
        return () => {
          log.push('unregistered')
          dispose()
        }
      })
    },
  }

  const app = install()
  const a = app.plugin((ctx) => ctx.provide('tools', registryA))
  const slowCtx = app.plugin(slow)
  assert.equal(slowCtx.state, 'loading')

  await delay(5)
  await a.dispose()
  await app.settle()
  assert.equal(slowCtx.state, 'waiting')
  assert.deepEqual(registryA.names(), [])
  assert.deepEqual(registryB.names(), [])
  assert.equal(log.includes('registered'), false)

  app.plugin((ctx) => ctx.provide('tools', registryB))
  await app.settle()
  assert.equal(slowCtx.state, 'active')
  assert.deepEqual(registryA.names(), [])
  assert.deepEqual(registryB.names(), ['run_tests'])
  assert.equal(log.filter((entry) => entry === 'registered').length, 1)
  await app.dispose()
})

test('异步插件失败会回滚并停在 failed', async () => {
  const tools = new ToolRegistry()
  const failing = async (ctx: Context) => {
    await delay(5)
    ctx.effect(() => tools.register(runTestsTool))
    throw new Error('async boom')
  }

  const app = install()
  const failingCtx = app.plugin(failing)
  await app.settle()
  assert.equal(failingCtx.state, 'failed')
  assert.deepEqual(tools.names(), [])
  assert.equal(app.runtime.errors.some((error) => error instanceof Error && error.message === 'async boom'), true)
  await app.dispose()
})
```
