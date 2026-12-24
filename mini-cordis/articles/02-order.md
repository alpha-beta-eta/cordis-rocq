# mini-cordis（二）：撤销的顺序

清理动作如果按登记顺序执行，会出问题。本章用 runner 的例子说明原因，再把撤销顺序改成逆序。

## 完整运行时的骨架

第 1 章的 `src/mini.ts` 让 `Context` 直接持有 effect。完整运行时拆成三个对象：`Runtime` 保存 `services`、`fibers` 和 `errors`，负责 `notify()` 与 `settle()`；`Fiber` 保存生命周期、子 fiber、依赖、`committed` 和 `#effects`；`Context` 把 `effect()`、`plugin()`、`provide()`、`get()`、`dispose()` 等调用转发给所在的 `Fiber`。

下面各章按机制展开这些对象。第 2–3 章给出 `Fiber.#teardown()` 与 `#failSync()`；第 6 章给出 `Runtime` 与 `provide()`；第 7 章展开 `onServiceChange()` 对 `committed` 的读取；第 8 章给出 `#withdrawServices()`、`deactivate()`、`dispose()` 与清理期间的 `get()`；第 10 章给出 `schedule()`，它在激活时写入 `committed`；第 11 章补齐 `Fiber` 字段、构造函数、`#committedMatches()`、`spawn()`、`Context` 的其余转发和 `install()`。第 9 章验证安装顺序无关性。后面代码里尚未定义的字段和方法，按这张分工理解即可。

## runner 的启动与事件订阅

`scenarios/test-runner.ts` 里的 `TestRunner` 可以启动，也可以注册测试结束时的回调。`start()` 和 `onTestFinished()` 都返回 disposer：

``` {.ts file=scenarios/test-runner.ts}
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
    this.#running = true
    this.log.push('start')
    return () => {
      this.#running = false
      this.log.push('close')
    }
  }

  onTestFinished(listener: (result: TestResult) => void): Disposer {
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

插件按这个顺序登记两件事：

```ts
install((ctx) => {
  ctx.effect(() => runner.start())
  ctx.effect(() => runner.onTestFinished(handleResult))
})
```

如果按登记顺序，`dispose()` 会先调用第一个 disposer，把 runner 关掉，再取消订阅。如果订阅的回调在 runner 关闭后仍可能被触发，或者取消订阅本身需要访问还活着的 runner，这个顺序就错了。

后面的 effect 往往建立在前面 effect 创建的资源之上。先撤销前面的 effect，会把后面清理需要的东西提前拆掉。

## 清理顺序的倒置

同一个插件内部的 effect 有明确的登记顺序，所以撤销顺序可以反过来。第 1 章的 `src/mini.ts` 在 `dispose()` 里按登记顺序执行记录；把遍历倒过来并逐条等待，就得到逆序清理。完整运行时把清理放进 `Fiber.#teardown()`：

``` {.ts #fiber/teardown}
  #teardown(): void | Promise<void> {
    const children = this.children.splice(0).reverse()
    const effects = this.#effects.splice(0).reverse()
    const tasks: Array<() => void | Promise<void>> = []
    for (const child of children) tasks.push(() => child.dispose())
    for (const record of effects) tasks.push(() => this.#runRecord(record))
    return chainTasks(tasks)
  }
```

清理会用到公共类型、两个类型判断和一个顺序执行器：

``` {.ts #runtime/header}
export type Disposer = () => void | Promise<void>

export type EffectResult =
  | void
  | Disposer
  | Iterator<Disposer, unknown, unknown>

export type PluginResult = EffectResult | Promise<unknown>

export interface PluginObject {
  name?: string
  inject?: readonly string[]
  apply: (ctx: Context) => PluginResult
}

export type PluginFunction = ((ctx: Context) => PluginResult) & {
  name?: string
  inject?: readonly string[]
}

export type Plugin = PluginFunction | PluginObject

export type FiberState = 'waiting' | 'loading' | 'active' | 'failed' | 'disposed'

const CANCELLED = Symbol('cancelled')
```

`EffectResult` 是 `ctx.effect()` 的同步回调可以返回的形态：空值、disposer 或同步 generator。`PluginResult` 在此基础上允许插件 `apply()` 返回 Promise，交给异步加载处理；`Plugin` 描述插件的 `apply` 与依赖声明。`FiberState` 列出生命周期状态：`waiting` 等待依赖，`loading` 正在执行 `apply`，`active` 已激活，`failed` 初始化失败，`disposed` 已卸载；`CANCELLED` 在异步加载过期时作为取消信号。

``` {.ts #runtime/helpers}
function isThenable(value: unknown): value is PromiseLike<unknown> {
  return value != null && typeof (value as { then?: unknown }).then === 'function'
}

function isIterator(value: unknown): value is Iterator<Disposer, unknown, unknown> {
  return value != null && typeof (value as { next?: unknown }).next === 'function'
}

function chainTasks(tasks: Array<() => void | Promise<void>>): void | Promise<void> {
  let index = 0
  let failed = false
  let firstError: unknown

  const record = (error: unknown) => {
    if (!failed) {
      failed = true
      firstError = error
    }
  }

  const run = (): void | Promise<void> => {
    while (index < tasks.length) {
      let result: void | Promise<void>
      try {
        result = tasks[index++]()
      } catch (error) {
        record(error)
        continue
      }
      if (isThenable(result)) {
        return Promise.resolve(result).then(run, (error) => {
          record(error)
          return run()
        })
      }
    }
    if (failed) throw firstError
  }

  return run()
}

interface EffectRecord {
  dispose: Disposer
  done: boolean
  label: string
}
```

`splice(0)` 取出所有记录，`.reverse()` 把它们倒过来。`chainTasks` 按数组顺序执行：同步 disposer 当场执行，遇到返回 Promise 的就等它完成再执行下一个。某个 disposer 抛错时，它先记下第一个错误，继续执行剩下的 disposer，最后再把错误抛出去。这样 `subscribe` 先被撤销，`start` 后关闭；一次清理失败也不会跳过其他清理。`#runRecord()` 与 effect 的记录方式在第 3 章给出。

`deactivate()` 和 `dispose()` 都通过 `#teardown()` 清理，因此依赖变化时的停用和最终卸载使用同一套顺序。

## 测试观察到的清理顺序

`test/02-order.test.ts` 用日志记录了两次卸载：普通 effect 逆序撤销；先启动再订阅的 runner 卸载时先 `unsubscribe` 再 `close`，并且 runner 已经停止。

运行：

```sh
nix shell nixpkgs#nodejs_22 nixpkgs#entangled -c sh -c 'entangled tangle && node --test test/02-order.test.ts'
```

## generator effect 的顺序

`ctx.effect()` 还可以接收一个 generator。generator 函数调用后不会一次执行完：每次 `next()` 执行到下一个 `yield` 暂停，并把 yield 的值交出来；再次 `next()` 从暂停处继续。generator 每 `yield` 一个 disposer，runtime 会把它收到这次 effect 自己的列表里：

```ts
ctx.effect(function* () {
  const runner = new TestRunner()
  yield runner.start()
  yield runner.onTestFinished(handleResult)
})
```

这次 effect 内部的 disposer 也按 yield 的逆序执行：先取消订阅，再关闭 runner。这和第 3 章的失败回滚有关，那里会详细讲。

## 测试

``` {.ts file=test/02-order.test.ts}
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

## 练习

1. 给 `TestRunner` 增加一个“关闭后取消订阅会抛错”的限制，确认正序撤销时第二个 disposer 抛错，逆序撤销正常完成。
2. 修改 `#teardown()`，让 children 在 effects 之后清理，构造一个子 fiber 依赖父资源时的反例。
