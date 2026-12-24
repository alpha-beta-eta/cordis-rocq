# mini-cordis（三）：初始化失败与回滚

前两章讨论的是插件装好后再卸载；本章处理另一种情况：插件还没装完就出错了。

## 初始化中途的错误

看这个插件：

```ts
const tools = new ToolRegistry()

install((ctx) => {
  ctx.effect(() => tools.register(runTestsTool))
  throw new Error('missing config')
})
```

第一行 effect 已经执行，`run_tests` 进了工具表；第二行抛出错误。如果把错误直接抛给调用方，工具表里就会留下一个属于“没装成功”的插件的 tool。以后修好配置再装一次，会撞上重名。

所以 `install` 在抛出错误前，需要把这次加载已经登记过的 effect 全部撤掉。runtime 在 `Fiber.#failSync()` 中完成这次回滚：

``` {.ts #fiber/fail-sync}
  #failSync(error: unknown): void | Promise<void> {
    this.#stale = true
    const finish = () => {
      this.state = 'failed'
      this.recordError(error)
      this.#detach()
    }
    const fail = () => {
      finish()
      throw error
    }

    let cleanup: void | Promise<void> | null = null
    try {
      cleanup = this.#teardown()
    } catch (cleanupError) {
      this.runtime.errors.push(cleanupError)
      fail()
    }
    if (isThenable(cleanup)) {
      return cleanup.then(
        () => finish(),
        (cleanupError) => {
          this.runtime.errors.push(cleanupError)
          finish()
        },
      )
    }
    fail()
  }

  recordError(error: unknown): void {
    this.error = error
    if (this.runtime.errors.includes(error)) return
    this.runtime.errors.push(error)
  }
```

`#teardown()` 就是上一篇清理 fiber 的函数：按逆序执行已经登记的 effect。清理同步完成时，fiber 标成 `failed`，原始错误直接抛给调用方；清理含异步 disposer 时，`#failSync()` 返回 Promise，等清理结束后再把 fiber 标成 `failed`、移除 child 并记录错误，后一种情况的原始错误不直接抛给调用方，只记入 `runtime.errors`。无论哪条路径，失败 fiber 都会从父子列表和 `runtime.fibers` 中移除。调用方在同步路径仍能看到 `missing config`，环境里不会再留下半截状态。同一错误对象只会记入 `runtime.errors` 一次；清理中的 disposer 也抛错时，该错误同样记入，但不会覆盖最初导致失败的错误。

## effect 内部的半截状态

考虑一次初始化要连做几步，第二步失败：

```ts
ctx.effect(() => {
  const runner = new TestRunner()
  const stop = runner.start()
  const unsubscribe = runner.onTestFinished(handleResult)
  return () => {
    unsubscribe()
    stop()
  }
})
```

问题在于 disposer 要到函数返回时才拿到。第二步抛错时，第一行创建的 runner 没有交给 runtime，`#failSync()` 也就无从撤销它。

generator effect 把每一步的 disposer 分开交出来：

```ts
ctx.effect(function* () {
  const runner = new TestRunner()
  yield runner.start()
  yield runner.onTestFinished(handleResult)
})
```

runtime 逐个调用 `iterator.next()`。每得到一个 `yield` 的函数就存起来，然后继续执行 generator 的下一段。如果 `runner.onTestFinished` 抛错，`#fillRecord()` 捕获错误，执行已经收集的 disposer，再把错误抛出去。第二行失败时，第一行 `yield` 的关闭函数已经被收集，因此 runner 仍会被关闭。同步 disposer 会在抛错前执行完；如果已收集的 disposer 返回 Promise，清理结果交给 `runtime.track()` 跟踪，不阻塞原始错误的抛出。完整运行时中的 `Fiber.effect()` 与 `#fillRecord()` 如下：

``` {.ts #fiber/effect}
  #assertCanEffect(): void {
    if (this.state === 'disposed') throw new Error('context is already disposed')
    if (this.state !== 'loading' && this.state !== 'active') {
      throw new Error('cannot create effect on inactive context')
    }
    if (this.#stale) throw CANCELLED
  }

  #runRecord(record: EffectRecord): void | Promise<void> {
    if (record.done) return
    record.done = true
    return record.dispose()
  }

  #fillRecord(record: EffectRecord, value: EffectResult): void {
    if (value == null) {
      record.dispose = () => {}
      return
    }
    if (typeof value === 'function') {
      record.dispose = value as Disposer
      return
    }
    if (isIterator(value)) {
      const disposers: Disposer[] = []
      try {
        while (true) {
          const step = value.next()
          if (step.done) break
          disposers.push(step.value)
        }
      } catch (error) {
        try {
          const cleanup = chainTasks(
            disposers
              .slice()
              .reverse()
              .map((disposer) => () => disposer()),
          )
          if (isThenable(cleanup)) this.runtime.track(cleanup)
        } catch (cleanupError) {
          this.runtime.errors.push(cleanupError)
        }
        throw error
      }
      record.dispose = () =>
        chainTasks(
          disposers
            .slice()
            .reverse()
            .map((disposer) => () => disposer()),
        )
      return
    }
  }

  effect(execute: () => EffectResult, label = 'anonymous'): Disposer {
    this.#assertCanEffect()
    const record: EffectRecord = { dispose: () => {}, done: false, label }
    this.#effects.push(record)

    try {
      const value = execute()
      this.#fillRecord(record, value)
    } catch (error) {
      const index = this.#effects.indexOf(record)
      if (index >= 0) this.#effects.splice(index, 1)
      record.done = true
      throw error
    }

    return () => this.runtime.track(this.#runRecord(record))
  }
```

`#assertCanEffect()` 检查 context 状态和过期标记；`#runRecord()` 用 `done` 保证同一个 disposer 最多执行一次。`#fillRecord()` 保存函数 disposer，也负责 generator 的逐步 yield。

第一个 `yield` 之前的错误由作者在步骤内部处理；runtime 的恢复记录从第一个 `yield` 开始。

## 测试

`test/03-failure.test.ts` 覆盖插件抛错、generator 中途抛错、两个 effect 部分失败以及 generator 正常完成后的清理顺序。

运行：

```sh
nix shell nixpkgs#nodejs_22 nixpkgs#entangled -c sh -c 'entangled tangle && node --test test/03-failure.test.ts'
```

``` {.ts file=test/03-failure.test.ts}
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('插件初始化抛错时，已经登记的 tool 被撤销', () => {
  const tools = new ToolRegistry()

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(() => tools.register(runTestsTool))
        throw new Error('missing config')
      }),
    /missing config/,
  )
  assert.deepEqual(tools.names(), [])
})

test('generator effect 在中途抛错时撤销已经 yield 的步骤', () => {
  const events: string[] = []

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(function* () {
          events.push('open')
          yield () => events.push('close')
          events.push('fail')
          throw new Error('boom')
        })
      }),
    /boom/,
  )
  assert.deepEqual(events, ['open', 'fail', 'close'])
})

test('后续 effect 失败时，先前 effect 与失败 effect 的已完成步骤都被撤销', () => {
  const events: string[] = []

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(function* () {
          events.push('open')
          yield () => events.push('close')
        })
        ctx.effect(function* () {
          events.push('subscribe')
          yield () => events.push('unsubscribe')
          throw new Error('late failure')
        })
      }),
    /late failure/,
  )
  assert.deepEqual(events, ['open', 'subscribe', 'unsubscribe', 'close'])
})

test('generator effect 初始化成功时，按 yield 的逆序撤销', async () => {
  const events: string[] = []
  const ctx = install((ctx) => {
    ctx.effect(function* () {
      events.push('open')
      yield () => events.push('close')
      events.push('subscribe')
      yield () => events.push('unsubscribe')
    })
  })

  await ctx.dispose()
  assert.deepEqual(events, ['open', 'subscribe', 'unsubscribe', 'close'])
})
```

## 练习

1. 写一个 generator effect，在 `yield` 之前就抛错，观察 runner 是否被关闭。解释为什么。
2. 让一个 disposer 返回 Promise，确认 `#teardown()` 会等它完成后才把 fiber 标成 `failed`。
