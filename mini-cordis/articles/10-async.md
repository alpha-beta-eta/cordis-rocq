# mini-cordis（十）：异步加载

到目前为止，插件在 `apply` 里一口气做完所有事。真实插件经常要等待：连服务器、读文件、请求网络。本章处理加载过程中需要等待的情况。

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

## 加载途中的依赖变化

异步带来了一个新问题：在等待期间，插件依赖的 provider 可能被卸载。

例如 `slow` 正在等待 15 毫秒，第 5 毫秒时 provider A 被卸载。A 的 `provide` disposer 通知 `slow`，`slow` 还在 `loading`。`deactivate()` 把 fiber 的 activation 编号加一，把 `stale` 标成 `true`，撤走这个 fiber 自己提供的 service（如果有），然后等当前正在进行的 `#finishAsync()` 结束，再做清理。

等 `delay(15)` 返回时，`slow` 的代码继续执行，第一件事是调用 `ctx.get('tools')` 或 `ctx.effect()`。`ctx.effect()` 在 `#assertCanEffect()` 里发现 `stale`，抛出内部的 `CANCELLED`。异步 `apply` 被这个异常中断，`#finishAsync()` 发现 activation 编号已经变了，不再把 fiber 标成 `active`，也不记录为失败，而是让它停在 `waiting`。

如果插件在 `await` 之后没有调用 `ctx.effect()`，`#finishAsync()` 在 Promise 完成后同样会检查编号，发现过期就放弃这次结果。这样旧的一次加载不会把注册写进已经不存在的 provider。调度和异步完成的实现在 `schedule()`、`#finishAsync()` 与 `#adoptResult()` 中：

``` {.ts #fiber/async}
  #adoptResult(value: unknown): void {
    if (typeof value === 'function' || isIterator(value)) {
      this.effect(() => value as EffectResult, 'plugin result')
    }
  }

  schedule(): void | Promise<void> {
    if (this.state === 'disposed') return
    if (!this.#depsReady()) {
      this.state = 'waiting'
      return
    }

    this.#activation += 1
    const token = this.#activation
    this.#stale = false
    this.state = 'loading'
    this.committed = new Map(
      this.deps.map((key) => [key, this.runtime.services.get(key)!]),
    )

    let value: PluginResult
    try {
      value = this.apply!(this.ctx)
    } catch (error) {
      return this.#failSync(error)
    }

    if (isThenable(value)) {
      const run = this.#finishAsync(value, token)
      this.#run = run
      return this.runtime.track(run)
    }

    try {
      this.#adoptResult(value)
    } catch (error) {
      return this.#failSync(error)
    }
    this.state = 'active'
  }

  async #finishAsync(promise: PromiseLike<unknown>, token: number): Promise<void> {
    try {
      const value = await promise
      if (token !== this.#activation || this.state === 'disposed') {
        if (this.state !== 'disposed') this.state = 'waiting'
        return
      }
      this.#adoptResult(value)
      if (token !== this.#activation || this.state === 'disposed') {
        if (this.state !== 'disposed') this.state = 'waiting'
        return
      }
      this.state = 'active'
    } catch (error) {
      if (token !== this.#activation || this.state === 'disposed') {
        if (this.state !== 'disposed') this.state = 'waiting'
        return
      }
      try {
        const cleanup = this.#teardown()
        if (isThenable(cleanup)) await cleanup
      } catch (cleanupError) {
        this.runtime.errors.push(cleanupError)
      }
      this.state = 'failed'
      this.recordError(error)
    }
  }
```

之后新的 provider B 就绪，runtime 再次通知 `slow`，它从 `waiting` 重新开始一次 `apply`，这次向 B 注册。

等待中的 Promise 会运行到结束：`delay(15)` 的定时器照常走完，runtime 在 Promise 结束后丢弃过期结果。插件在 `await` 前对全局状态的修改只有在经过 `ctx.effect()` 时才进入恢复记录。同步 `apply` 抛错会从 `plugin()` 直接抛出并移除 child；异步 `apply` 拒绝时无法同步抛出，fiber 停在 `failed`，错误记录在 `runtime.errors`。

## 测试

`test/10-async.test.ts` 检查正常异步加载、加载途中 provider 变化，以及异步插件失败后的回滚。运行：

```sh
nix shell nixpkgs#nodejs_22 nixpkgs#entangled -c sh -c 'entangled tangle && node --test test/10-async.test.ts'
```

``` {.ts file=test/10-async.test.ts}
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

## 练习

1. 在 `slow.apply` 的 `await` 前后各打印一次日志，观察取消时两次打印都发生，但注册没有发生。
2. 让 `slow` 在 `await` 之后直接返回一个 disposer，检查过期时 `#adoptResult` 如何处理它。
