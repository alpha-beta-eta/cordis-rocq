# mini-cordis（二）：撤销的顺序

第一篇的 `dispose()` 按登记顺序执行 disposer。这一篇换一个例子，看看正序撤销会出什么问题，然后把它改成逆序。

## 先启动 runner，再订阅事件

`scenarios/test-runner.ts` 里的 `TestRunner` 可以启动，也可以注册测试结束时的回调：

```ts
const runner = new TestRunner()
runner.start() // 返回关闭 runner 的 disposer
runner.onTestFinished(handleResult) // 返回取消订阅的 disposer
```

插件按这个顺序登记两件事：

```ts
install((ctx) => {
  ctx.effect(() => runner.start())
  ctx.effect(() => runner.onTestFinished(handleResult))
})
```

按第一篇的顺序，`dispose()` 会先调用第一个 disposer，把 runner 关掉，再取消订阅。如果订阅的回调在 runner 关闭后仍可能被触发，或者取消订阅本身需要访问还活着的 runner，这个顺序就错了。

后面的 effect 往往建立在前面 effect 创建的资源之上。先撤销前面的 effect，会把后面清理需要的东西提前拆掉。

## 把清理顺序倒过来

同一个插件内部的 effect 有明确的登记顺序，所以撤销顺序可以反过来。打开 `src/runtime.ts`，现在清理 fiber 的地方在 `#teardown()`：

```ts
#teardown(): void | Promise<void> {
  const children = this.children.splice(0).reverse()
  const effects = this.#effects.splice(0).reverse()
  const tasks: Array<() => void | Promise<void>> = []
  for (const child of children) tasks.push(() => child.dispose())
  for (const record of effects) tasks.push(() => this.#runRecord(record))
  return chainTasks(tasks)
}
```

`splice(0)` 取出所有记录，`.reverse()` 把它们倒过来。`chainTasks` 按数组顺序执行：同步 disposer 当场执行，遇到返回 Promise 的就等它完成再执行下一个。这样 `subscribe` 先被撤销，`start` 后关闭。

`deactivate()` 和 `dispose()` 都通过 `#teardown()` 清理，因此依赖变化时的停用和最终卸载使用同一套顺序。

## 测试看到什么

`test/02-order.test.ts` 里有两个测试：

- 两个普通 effect 依次登记，卸载时的日志是 `undo-second`、`undo-first`；
- 插件先 `start()` 再 `onTestFinished()`，卸载日志是 `start`、`subscribe`、`unsubscribe`、`close`，并且 runner 已经停止。

运行：

```sh
nix shell nixpkgs#nodejs_22 -c node --test test/02-order.test.ts
```

## generator effect 的顺序

`ctx.effect()` 还可以接收一个 generator。generator 每 `yield` 一个 disposer，runtime 会把它收到这次 effect 自己的列表里：

```ts
ctx.effect(function* () {
  const runner = startTestRunner()
  yield () => runner.close()
  const subscription = runner.onTestFinished(handleResult)
  yield () => subscription.dispose()
})
```

这次 effect 内部的 disposer 也按 yield 的逆序执行：先 `subscription.dispose()`，再 `runner.close()`。这和第 3 章的失败回滚有关，那里会详细讲。

## 和真实 Cordis 对照

baseline 同前：dsh `0.2.3-alpha.4`（commit `da0d9842537f4ce472691d53ad9467eaa5a0b0a8`），内嵌 `@deepseek-ai/cordis` `4.2.0-alpha.3`。

`vendor/cordis/src/fiber.ts` 中 `effect()` 的注释写明：收集到的 disposer 在 effect 被释放时按逆序执行。真实实现还会在清理过程中等待异步 disposer，并处理并发调用的情况；mini-cordis 的 `chainTasks` 只保留了顺序等待这一部分。

## 练习

1. 给 `TestRunner` 增加一个“关闭后不能再取消订阅”的限制，确认按正序撤销时第二个 disposer 会抛错，而逆序不会。
2. 把 `ctx.effect` 的 generator 写成先 `yield` 后抛错，观察哪些 disposer 被调用。
3. 修改 `#teardown()`，让 children 在 effects 之后清理，构造一个子 fiber 依赖父资源时的反例。

---

## 附：本章示例与测试源码

下面是本章用到的示例模块与测试源码，tangle 后分别写入 `scenarios/` 和 `test/`。

<!-- tangle: scenarios/test-runner.ts -->
```ts
import type { Disposer } from '../src/runtime.ts'

export interface TestResult {
  name: string
  passed: boolean
}

export class TestRunner {
  #running = false
  #listeners = new Set<(result: TestResult) => void>()
  log: string[] = []

  start(): Disposer {
    if (this.#running) throw new Error('runner is already running')
    this.#running = true
    this.log.push('start')
    return () => {
      this.#running = false
      this.log.push('close')
    }
  }

  onTestFinished(listener: (result: TestResult) => void): Disposer {
    if (!this.#running) throw new Error('runner is not running')
    this.#listeners.add(listener)
    this.log.push('subscribe')
    return () => {
      this.#listeners.delete(listener)
      this.log.push('unsubscribe')
    }
  }

  finish(result: TestResult): void {
    for (const listener of this.#listeners) listener(result)
  }

  get running(): boolean {
    return this.#running
  }
}
```

<!-- tangle: test/02-order.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install } from '../src/runtime.ts'
import { TestRunner } from '../scenarios/test-runner.ts'

test('同一插件的 disposer 按登记顺序的逆序执行', async () => {
  const order: string[] = []
  const ctx = install((ctx) => {
    ctx.effect(() => {
      order.push('first')
      return () => order.push('undo-first')
    })
    ctx.effect(() => {
      order.push('second')
      return () => order.push('undo-second')
    })
  })

  await ctx.dispose()
  assert.deepEqual(order, ['first', 'second', 'undo-second', 'undo-first'])
})

test('先撤销监听，再关闭 runner', async () => {
  const runner = new TestRunner()
  const ctx = install((ctx) => {
    ctx.effect(() => runner.start())
    ctx.effect(() => runner.onTestFinished(() => {}))
  })

  await ctx.dispose()
  assert.deepEqual(runner.log, ['start', 'subscribe', 'unsubscribe', 'close'])
  assert.equal(runner.running, false)
  runner.finish({ name: 'unused', passed: true })
})
```
