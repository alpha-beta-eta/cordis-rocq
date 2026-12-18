# mini-cordis（一）：效应与撤销

这个系列写一个最小的插件运行时。每篇的代码都在 `mini-cordis/` 目录里，可以边读边运行。到系列结束时，这个运行时能在程序运行期间替换插件，并在 `articles/appendix-mapping.md` 中列出它与真实 Cordis / dsh 实现位置的对应关系。如果还不熟悉 harness、Cordis 的动机和 dsh 的取舍，先读 [第 0 章](00-harness.md)。

<!-- tangle-assemble: src/runtime.ts <<runtime/header>> <<runtime/helpers>> <<runtime/service-record>> <<runtime/runtime-class>> <<fiber/core>> <<fiber/effect>> <<fiber/provide>> <<fiber/get>> <<fiber/teardown>> <<fiber/withdraw>> <<fiber/spawn>> <<fiber/async>> <<fiber/fail-sync>> <<fiber/service-change>> <<fiber/deactivate-dispose>> <<context/base>> <<context/rest>> <<runtime/install>> -->

这一篇的任务很简单：写一个能加载插件、也能卸载插件的运行时。卸载之后，插件对共享状态做的修改也要消失。

## 示例

`mini-cordis/scenarios/tools.ts` 里有一张工具表：

<!-- tangle: scenarios/tools.ts -->
```ts
import type { Disposer } from '../src/runtime.ts'

export interface Tool {
  name: string
  description: string
  run?: () => string | Promise<string>
}

export class ToolRegistry {
  #tools = new Map<string, Tool>()

  register(tool: Tool): Disposer {
    if (this.#tools.has(tool.name)) {
      throw new Error(`tool "${tool.name}" is already registered`)
    }
    this.#tools.set(tool.name, tool)
    return () => {
      this.#tools.delete(tool.name)
    }
  }

  names(): string[] {
    return [...this.#tools.keys()].sort()
  }

  get(name: string): Tool | undefined {
    return this.#tools.get(name)
  }
}

export const runTestsTool: Tool = {
  name: 'run_tests',
  description: '运行测试并返回输出',
  run: () => 'all tests passed',
}
```

`register` 把 tool 放进 `Map`，然后返回一个 **disposer**：一个无参数的函数，调用它就会把刚放进去的那一项删掉。删除这一项需要调用 `register` 返回的这个函数。

现在写一个插件，向表里登记 `run_tests`：

```ts
const tools = new ToolRegistry()

const ctx = install((ctx) => {
  ctx.effect(() => tools.register(runTestsTool))
})

console.log(tools.names()) // [ 'run_tests' ]
await ctx.dispose()
console.log(tools.names()) // []
```

`install` 创建一个 `Context`，把插件函数传给它，然后返回这个 `Context`。插件通过 `ctx.effect` 做修改：传入的函数立即执行，返回值是撤销这次修改的 disposer。`ctx.dispose()` 则把插件登记过的 disposer 全部执行掉。

这里把“修改”和“撤销修改”绑在了一起。插件只要写出修改的撤销办法，清理就由 runtime 负责：每个修改都经过 `ctx.effect()`，卸载时 runtime 调用对应的 disposer。

## 缺少 `ctx.effect` 的写法

如果插件直接改工具表：

```ts
const tools = new Map<string, Tool>()
tools.set('run_tests', runTestsTool)

// 卸载插件时，工具表里还留着 run_tests
```

卸载只需要调用 `tools.delete('run_tests')`，看起来也不复杂。麻烦在于插件通常不止改一处状态。它可能登记两个 tool、订阅一个事件、打开一个文件，每一次修改都要配上一句删除它的话。只要漏掉一处，卸载后就会留下残留。而且删除的时机由调用方决定，插件作者容易一边写修改、一边写清理，两边慢慢就对不上了。

`ctx.effect` 的写法把这件事变成一个固定形式：修改在 `effect` 里做，撤销办法作为返回值交出来。runtime 只做一件事——把这些返回值记下来，卸载时逐个调用。

## 运行时骨架

`src/runtime.ts` 由各章的片段组成。这里先给出公共类型、effect 的核心实现和 `install`；清理、服务、依赖和异步的片段在后面的对应章节出现，最后由开头的清单组装成完整文件。

<!-- tangle-chunk: runtime/header -->
```ts
export type Disposer = () => void | Promise<void>

export type EffectResult =
  | void
  | Disposer
  | Iterator<Disposer, unknown, unknown>
  | Promise<unknown>

export interface PluginObject {
  name?: string
  inject?: readonly string[]
  apply: (ctx: Context) => EffectResult
}

export type PluginFunction = ((ctx: Context) => EffectResult) & {
  name?: string
  inject?: readonly string[]
}

export type Plugin = PluginFunction | PluginObject

export type FiberState = 'waiting' | 'loading' | 'active' | 'failed' | 'disposed'

const CANCELLED = Symbol('cancelled')
```

`Disposer` 是清理函数；`EffectResult` 是 effect 可以返回的形态；`Plugin` 描述插件的 `apply` 与依赖声明；`FiberState` 列出生命周期状态。`CANCELLED` 在异步加载过期时作为取消信号。

<!-- tangle-chunk: fiber/effect -->
```ts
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

  #fillRecord(record: EffectRecord, value: EffectResult | unknown): void {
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
        const cleanup = chainTasks(
          disposers
            .slice()
            .reverse()
            .map((disposer) => () => disposer()),
        )
        if (isThenable(cleanup)) this.runtime.track(cleanup)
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

`Fiber.effect()` 先用 `#assertCanEffect()` 检查 context 状态和过期标记，然后创建 `EffectRecord`、执行 `execute()`，把返回值交给 `#fillRecord()`。后者保存函数 disposer，也负责 generator 的逐步 yield（第 3 章展开）。`#runRecord()` 用 `done` 保证同一个 disposer 最多执行一次。

<!-- tangle-chunk: context/base -->
```ts
export class Context {
  readonly id: number
  readonly runtime: Runtime
  readonly fiber: Fiber

  constructor(runtime?: Runtime, fiber?: Fiber) {
    this.runtime = runtime ?? new Runtime()
    this.fiber = fiber ?? new Fiber(this.runtime, null, null, [], 'root')
    this.id = this.fiber.id
  }

  get state(): FiberState {
    return this.fiber.state
  }

  get disposed(): boolean {
    return this.fiber.state === 'disposed'
  }

  effect(execute: () => EffectResult, label?: string): Disposer {
    return this.fiber.effect(execute, label)
  }
```

`Context` 是 fiber 的转发层：`effect()` 调用所在 fiber 的 `effect()`，其他方法在各章逐步补上。一个插件在加载时收到 context，因而所有修改都记在这个 fiber 的 effect 列表里。

<!-- tangle-chunk: runtime/install -->
```ts
export function install(...plugins: Plugin[]): Context {
  const root = new Context()
  for (const plugin of plugins) root.plugin(plugin)
  return root
}
```

`install()` 创建根 context，把每个插件挂上去。到这里，插件可以登记 effect 并交出 disposer；清理顺序和失败回滚分别由第 2、3 章补全。

## 测试

`test/01-effect.test.ts` 检查 disposer 在卸载时执行、手动执行后不重复、以及已卸载 context 的行为。运行：

```sh
nix shell nixpkgs#nodejs_22 -c node --test test/01-effect.test.ts
```

<!-- tangle: test/01-effect.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { Context, install } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('卸载插件后，它登记的 tool 随之消失', async () => {
  const tools = new ToolRegistry()
  const ctx = install((ctx) => {
    ctx.effect(() => tools.register(runTestsTool))
  })

  assert.deepEqual(tools.names(), ['run_tests'])

  await ctx.dispose()
  assert.deepEqual(tools.names(), [])
})

test('显式调用返回的 disposer，不会再被卸载重复执行', async () => {
  const tools = new ToolRegistry()
  let calls = 0

  const ctx = install((ctx) => {
    const unregister = ctx.effect(() => tools.register(runTestsTool))
    unregister()
    calls += 1
  })

  assert.deepEqual(tools.names(), [])
  await ctx.dispose()
  assert.deepEqual(tools.names(), [])
  assert.equal(calls, 1)
})

test('卸载可以重复调用', async () => {
  const tools = new ToolRegistry()
  const ctx = install((ctx) => {
    ctx.effect(() => tools.register(runTestsTool))
  })

  await ctx.dispose()
  await ctx.dispose()
  assert.deepEqual(tools.names(), [])
})

test('已经卸载的 context 不能再登记 effect', async () => {
  const ctx = new Context()
  await ctx.dispose()

  assert.throws(() => ctx.effect(() => {}), /already disposed/)
})
```

## 练习

1. 在 `scenarios/tools.ts` 里再加一个 `list_files` tool，写一个插件用两次 `ctx.effect()` 分别登记这两个 tool。检查 `dispose()` 之后两个都从表里消失。
2. 修改 `Context.effect()`：手动调用返回的 disposer 时，把对应记录从 `#effects` 中删掉。对比 `done` 标记的做法，说明哪种更适合异步 disposer。
