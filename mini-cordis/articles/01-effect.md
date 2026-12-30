# mini-cordis（一）：effect 与撤销

本系列实现一个精简的 [Cordis](https://github.com/cordiverse/cordis) 核心 mini-cordis。它以 [Cordis 论文](https://arxiv.org/pdf/2608.25512v1) 而不是某个具体实现为准（与实现的对应见[附录](appendix-mapping.md)），同时力求清晰可读。理解 Cordis 最好的办法是跟着文中的代码写一遍，强烈建议这么做。

运行时一章一章长大。每个改动运行时的章节写完，都得到一个能独立运行的文件，比上一章更接近完整的 mini-cordis：

| 章 | 文件 | 本章新增 |
|---|---|---|
| 1 | `src/01-effect.ts` | effect 与卸载 |
| 2 | `src/02-order.ts` | fiber 树、逆序清理、子插件、generator effect |
| 3 | `src/03-failure.ts` | 初始化失败时回滚 |
| 6 | `src/06-service.ts` | service、依赖等待 |
| 7 | `src/07-provider-swap.ts` | provider 替换、使用方停用与重载 |
| 8 | `src/08-exit-order.ts` | 退出顺序 |
| 10 | `src/10-async.ts` | 异步加载与取消 |
| 11 | `src/11-child-fiber.ts` | `ctx.inject`；到这里实现完整 |

第 4、5、9、12、13 章不改运行时，测试导入最近一章的文件；其余各章的测试导入本章写完时的文件。

第 1 章的文件直接写成一整块。从第 2 章起，代码拆成带名字的片段，后面的章节只改写或追加变化的片段，每章末尾把片段组装成本章的文件。

生成源码、运行测试的方法见 [README](../README.md)。还不熟悉 harness 和 Cordis 的动机，可以先读[第 0 章](00-harness.md)。

本章的任务很简单：实现一个能加载插件、也能卸载插件的运行时。卸载之后，插件对共享状态做的修改也要消失。

## 示例

`mini-cordis/scenarios/tools.ts` 里有一张工具表：

``` {.ts file=scenarios/tools.ts}
import type { Disposer } from '../src/01-effect.ts'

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

`register` 把 tool 放进 `Map`，然后返回一个 **disposer**：一个无参数的函数，调用它就会把刚放进去的那一项删掉。

现在写一个插件，向表里登记 `run_tests`（下面的片段省略 import；`install` 和 `Context` 在下文的 `src/01-effect.ts` 中实现，完整用例见本章测试）：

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

## 可运行的起步版本

下面是 `src/01-effect.ts` 的全部内容：`Context` 保存这个插件登记过的 effect，`install` 创建 context 并执行插件：

``` {.ts file=src/01-effect.ts}
export type Disposer = () => void | Promise<void>

interface EffectRecord {
  dispose: Disposer
  done: boolean
}

export class Context {
  #effects: EffectRecord[] = []
  #disposed = false

  get disposed(): boolean {
    return this.#disposed
  }

  effect(execute: () => Disposer | void): Disposer {
    if (this.#disposed) throw new Error('context is already disposed')

    const disposer = execute()
    const record: EffectRecord = {
      dispose: disposer ?? (() => {}),
      done: false,
    }
    this.#effects.push(record)
    return () => this.#run(record)
  }

  #run(record: EffectRecord): void | Promise<void> {
    if (record.done) return
    record.done = true
    return record.dispose()
  }

  async dispose(): Promise<void> {
    if (this.#disposed) return
    this.#disposed = true
    let failed = false
    let firstError: unknown
    for (const record of this.#effects.splice(0)) {
      try {
        await this.#run(record)
      } catch (error) {
        if (!failed) {
          failed = true
          firstError = error
        }
      }
    }
    if (failed) throw firstError
  }
}

export type Plugin = (ctx: Context) => Disposer | void

export function install(plugin: Plugin): Context {
  const ctx = new Context()
  const result = plugin(ctx)
  if (typeof result === 'function') ctx.effect(() => result)
  return ctx
}
```

`#effects` 保存登记过的每一条 effect，每条记录里有 disposer 和一个 `done` 标记；`#disposed` 记录 context 是否已经卸载。已经卸载的 context 不能再接受修改，所以 `effect()` 一开始就检查 `#disposed`。接着它执行 `execute()`，拿到 disposer，存成一条记录；如果 `execute()` 没有返回函数，就存一个什么都不做的函数。

`effect()` 返回另一个函数。它和 `dispose()` 都通过 `#run()` 执行记录的 disposer。`#run()` 先检查 `done`，第一次调用时把它设成 `true`，然后才调用真正的 disposer。这样同一个 disposer 最多执行一次，不管外面手动调了几次、卸载又调了几次。

`dispose()` 先设置 `#disposed`，再用 `splice(0)` 取走全部记录并逐条执行；因为先设置了 `#disposed`，清理过程中再调用 `effect()` 会被拒绝，正在遍历的记录列表也就不会在中途变长。它返回一个 Promise，所以 disposer 可以是异步函数。某条 disposer 抛错时，`dispose()` 记下第一个错误，继续执行剩余记录，最后再把该错误抛出。`install()` 创建 context、执行插件；插件直接返回 disposer 时，也把它当作一条 effect 登记。

这个起步版本已经能加载插件、登记修改并卸载。它有两个缺陷：按登记顺序撤销，初始化失败时也不回滚。第 2、3 章修正这两点。

## 测试

`test/01-effect.test.ts` 检查 disposer 在卸载时执行、手动执行后不重复、以及已卸载 context 的行为。运行：

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/01-effect.test.ts'
```

``` {.ts file=test/01-effect.test.ts}
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { Context, install } from '../src/01-effect.ts'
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
    const unregister = ctx.effect(() => {
      const unregisterTool = tools.register(runTestsTool)
      return () => {
        calls += 1
        unregisterTool()
      }
    })
    unregister()
  })

  assert.deepEqual(tools.names(), [])
  await ctx.dispose()
  assert.deepEqual(tools.names(), [])
  assert.equal(calls, 1)
})

test('卸载可以重复调用', async () => {
  const tools = new ToolRegistry()
  let calls = 0
  const ctx = install((ctx) => {
    ctx.effect(() => {
      const unregisterTool = tools.register(runTestsTool)
      return () => {
        calls += 1
        unregisterTool()
      }
    })
  })

  await ctx.dispose()
  await ctx.dispose()
  assert.deepEqual(tools.names(), [])
  assert.equal(calls, 1)
})

test('已经卸载的 context 不能再登记 effect', async () => {
  const ctx = new Context()
  await ctx.dispose()

  assert.throws(() => ctx.effect(() => {}), /already disposed/)
})

test('disposer 抛错后仍会执行剩余记录', async () => {
  const log: string[] = []
  const ctx = install((ctx) => {
    ctx.effect(() => () => { log.push('first') })
    ctx.effect(() => () => {
      log.push('second')
      throw new Error('mini cleanup failed')
    })
    ctx.effect(() => () => { log.push('third') })
  })

  await assert.rejects(async () => ctx.dispose(), /mini cleanup failed/)
  assert.deepEqual(log, ['first', 'second', 'third'])
})
```

## 练习

本章和之后各章的练习都可以直接改生成的文件，再只运行 `node --test test/NN-*.test.ts`；不要先运行 `tools/tangle.ts`，它会用文章里的代码覆盖你的改动。想保留改动，就改文章里对应的代码块。

1. 在 `scenarios/tools.ts` 里再加一个 `list_files` tool，写一个插件用两次 `ctx.effect()` 分别登记这两个 tool。检查 `dispose()` 之后两个都从表里消失。
2. 修改 `Context.effect()`：手动调用返回的 disposer 时，把对应记录从 `#effects` 中删掉。说明两种情况下会发生什么：同一个手动 disposer 被调用两次；`dispose()` 正在 `await` 某个异步 disposer 时手动调用另一个。再和 `done` 标记的做法对比。
