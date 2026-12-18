# mini-cordis（一）：效应与撤销

这个系列写一个最小的插件运行时。每篇的代码都在 `mini-cordis/` 目录里，可以边读边运行。到系列结束时，这个运行时应该能在程序运行期间替换插件，并且能和 dsh 里内嵌的 Cordis 逐项对照。

这一篇的任务很简单：写一个能加载插件、也能卸载插件的运行时。卸载之后，插件对共享状态做的修改也要消失。

## 先看示例

`mini-cordis/scenarios/tools.ts` 里有一张工具表：

```ts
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
}
```

`register` 把 tool 放进 `Map`，然后返回一个 **disposer**：一个无参数的函数，调用它就会把刚放进去的那一项删掉。除了 `register` 返回的这个函数，外面没有别的地方知道该怎么删除它。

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

这里把“修改”和“撤销修改”绑在了一起。插件不再需要单独写一份清理代码，也不必知道清理会在什么时候被调用：只要每个修改都经过 `ctx.effect()`，撤销就由 runtime 负责。

## 没有 `ctx.effect` 会怎样

如果插件直接改工具表：

```ts
const tools = new Map<string, Tool>()
tools.set('run_tests', runTestsTool)

// 卸载插件时，工具表里还留着 run_tests
```

卸载只需要调用 `tools.delete('run_tests')`，看起来也不复杂。麻烦在于插件通常不止改一处状态。它可能登记两个 tool、订阅一个事件、打开一个文件，每一次修改都要配上一句删除它的话。只要漏掉一处，卸载后就会留下残留。而且删除的时机由调用方决定，插件作者容易一边写修改、一边写清理，两边慢慢就对不上了。

`ctx.effect` 的写法把这件事变成一个固定形式：修改在 `effect` 里做，撤销办法作为返回值交出来。runtime 只做一件事——把这些返回值记下来，卸载时逐个调用。

## `Context` 的实现

打开 `mini-cordis/src/runtime.ts`。下面贴出的是这一章的版本；随着系列推进，这个文件会继续增长，后面的章节会在它上面添加功能。

```ts
export type Disposer = () => void | Promise<void>

interface EffectRecord {
  dispose: Disposer
  done: boolean
}

export class Context {
  #effects: EffectRecord[] = []
  #disposed = false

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
    for (const record of this.#effects.splice(0)) {
      await this.#run(record)
    }
  }
}
```

`#effects` 保存这个 context 登记过的每一条 effect，每条记录里有 disposer 和一个 `done` 标记。`#disposed` 记录 context 是否已经卸载。

`effect()` 先检查 `#disposed`。已经卸载的 context 不应该再接受修改，否则清理结束之后又会有迟到的代码往环境里放东西。然后它调用 `execute()`，拿到 disposer，存成一条记录。如果 `execute()` 没有返回函数，就存一个什么都不做的函数，这样后面的代码不必再判断。

`effect()` 返回另一个函数。它和 `dispose()` 都通过 `#run()` 执行记录的 disposer。`#run()` 先检查 `done`，第一次调用时把它设成 `true`，然后才调用真正的 disposer。这样同一个 disposer 最多执行一次，不管外面手动调了几次、卸载又调了几次。

`dispose()` 先设 `#disposed = true`，再把 `#effects` 清空并逐条执行。清空可以避免清理过程中发生的登记被卷进来；由于前面已经设了 `#disposed`，新的 `effect()` 调用本来也会失败。`dispose()` 返回 `Promise`，所以 disposer 可以是异步函数；当前的循环会等每一个执行完再执行下一个。

这一章先按登记顺序执行 disposer。如果后登记的修改依赖先登记的修改，这个顺序可能会出问题；下一篇会把它改成逆序。

## 运行测试

`mini-cordis/test/01-effect.test.ts` 用 Node 自带的测试运行器检查了四个行为：

- 插件加载后 `run_tests` 在表里，`ctx.dispose()` 之后不在；
- 插件手动调用 `ctx.effect()` 返回的 disposer 后，卸载不会再次执行它；
- `ctx.dispose()` 可以调用多次；
- 已经卸载的 context 调用 `effect()` 会抛出错误。

在 `mini-cordis/` 目录下运行：

```sh
nix shell nixpkgs#nodejs_22 -c node --test test/01-effect.test.ts
```

四条测试都应该通过。

## 目前还没处理的情况

- **多个 effect 的顺序。** 见上面 `dispose()` 的说明。如果 effect A 创建了 effect B 依赖的东西，按登记顺序先撤 A 再撤 B，B 的清理就可能访问到已经不存在的对象。
- **初始化中途失败。** 如果 `execute()` 已经改了一部分状态，然后在返回 disposer 之前抛错，当前实现没有记录可撤销的东西，已经做的修改会留在那里。
- **disposer 是否撤对了对象。** runtime 只能保证调用你交出的函数。如果闭包捕获的是另一个对象，或者代码绕过了 `ctx.effect()` 直接改共享状态，runtime 都发现不了。
- **generator 和异步 effect。** 现在 `execute()` 只能同步返回一个 disposer。真实 Cordis 还接受 generator 和异步形式，等后面需要时再加。

## 和真实 Cordis、dsh 对照

这一节的 baseline 与 `../draft.md` 相同：dsh `0.2.3-alpha.4`（commit `da0d9842537f4ce472691d53ad9467eaa5a0b0a8`），内嵌 `@deepseek-ai/cordis` `4.2.0-alpha.3`。

- 真实 Cordis 的 `Context.effect()` 在 [`vendor/cordis/src/fiber.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/fiber.ts) 里。它的 `execute` 可以返回函数、generator、Promise 或异步迭代器；收集到的 disposer 在显式调用返回的 disposer 或 fiber 卸载时执行，每个 disposer 只生效一次。
- 真实 Cordis 撤销时按登记顺序的**逆序**执行 disposer。mini-cordis 这一篇按登记顺序执行，下一篇会改过来。
- dsh 的 `tools.register()` 在 [`packages/core/tools/src/index.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/packages/core/tools/src/index.ts) 里通过 `ctx.effect(function* () { ... })` 完成注册，并把 disposer 返回给调用方。

## 练习

1. 在 `scenarios/tools.ts` 里再加一个 `list_files` tool，写一个插件用两次 `ctx.effect()` 分别登记这两个 tool。检查 `dispose()` 之后两个都从表里消失。
2. 把 `tools.register` 的注销函数包一层计数器。写一个插件先手动调用一次 `ctx.effect()` 返回的 disposer，再调用 `ctx.dispose()`，确认注销函数只执行了一次。
3. 修改 `Context.effect()`：手动调用返回的 disposer 时，把对应记录从 `#effects` 中删掉。对比 `done` 标记的做法，说明哪种更适合异步 disposer。

---

## 附：本章示例与测试源码

下面是本章用到的示例模块与测试源码，tangle 后分别写入 `scenarios/` 和 `test/`。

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
