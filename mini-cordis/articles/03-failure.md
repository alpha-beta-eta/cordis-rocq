# mini-cordis（三）：初始化失败与回滚

前两篇处理的是卸载：插件已经装好，后来把它撤掉。这一篇处理另一种情况：插件还没装完就出错了。

## 装到一半出错

看这个插件：

```ts
const tools = new ToolRegistry()

install((ctx) => {
  ctx.effect(() => tools.register(runTestsTool))
  throw new Error('missing config')
})
```

第一行 effect 已经执行，`run_tests` 进了工具表；第二行抛出错误。如果把错误直接抛给调用方，工具表里就会留下一个属于“没装成功”的插件的 tool。以后修好配置再装一次，会撞上重名。

所以 `install` 在抛出错误前，需要把这次加载已经登记过的 effect 全部撤掉。runtime 里发生这件事的地方在 `Fiber.#failSync()`：

```ts
#failSync(error: unknown, _token: number): void | Promise<void> {
  this.#stale = true
  const cleanup = this.#teardown()
  const finish = () => {
    this.state = 'failed'
    this.recordError(error)
    throw error
  }
  if (isThenable(cleanup)) return cleanup.then(finish, finish)
  return finish()
}
```

`#teardown()` 就是上一篇清理 fiber 的函数：按逆序执行已经登记的 effect。清理完以后 fiber 标成 `failed`，错误照原样抛出。调用方仍然能看到 `missing config`，只是环境里不再有半截状态。

## 一个 effect 内部的半截状态

考虑一次初始化要连做几步，第二步失败：

```ts
ctx.effect(() => {
  const runner = startTestRunner()
  const subscription = runner.onTestFinished(handleResult) // 这里抛错
  return () => {
    subscription.dispose()
    runner.close()
  }
})
```

问题在于 disposer 要到函数返回时才拿到。第二步抛错时，第一行创建的 runner 没有交给 runtime，`#failSync()` 也就无从撤销它。

generator effect 把每一步的 disposer 分开交出来：

```ts
ctx.effect(function* () {
  const runner = startTestRunner()
  yield () => runner.close()

  const subscription = runner.onTestFinished(handleResult)
  yield () => subscription.dispose()
})
```

runtime 逐个调用 `iterator.next()`。每得到一个 `yield` 的函数就存起来，然后继续执行 generator 的下一段。如果 `runner.onTestFinished` 抛错，`#fillRecord()` 捕获错误，执行已经收集的 disposer，再把错误抛出去。第二行失败时，第一行 `yield` 的 `close` 已经被收集，因此 runner 仍会被关闭。

如果错误发生在第一个 `yield` 之前，例如 `startTestRunner()` 自己抛错，当前 effect 还没有交出任何 disposer。这种阶段的部分修改需要作者在步骤内部处理；runtime 拿不到可撤销的东西。

## 测试

`test/03-failure.test.ts` 检查四种情况：

- 插件登记 tool 后抛错：错误抛出，工具表为空；
- 一个 generator effect 中途抛错：已 yield 的步骤被撤销；
- 第一个 effect 成功、第二个 effect 中途失败：两个 effect 的已完成步骤都被撤销；
- generator effect 成功时，按 yield 的逆序撤销。

运行：

```sh
nix shell nixpkgs#nodejs_22 -c node --test test/03-failure.test.ts
```

## 和真实 Cordis 对照

`vendor/cordis/src/fiber.ts` 的 effect 类型接受函数、generator、Promise 和异步迭代器。`ctx.effect(function* () { ... yield ... })` 的写法在 dsh 插件里很常见，例如 `tools.register()` 在 `packages/core/tools/src/index.ts` 里就是用 generator effect 注册 tool。

和 draft 里提到的一致：generator 的每个 `yield` 都是一个恢复检查点。mini-cordis 目前只实现同步函数和同步 generator；异步 effect 和异步迭代器留给异步加载那一篇的边界说明。

## 练习

1. 写一个 generator effect，在 `yield` 之前就抛错，观察 runner 是否被关闭。解释为什么。
2. 写一个插件做三步初始化，每步成功时打印日志、yield 清理函数，在第三步抛错。检查日志里的清理顺序。
3. 让一个 disposer 返回 Promise，确认 `#teardown()` 会等它完成后才把 fiber 标成 `failed`。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/03-failure.test.ts -->
```ts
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
