# mini-cordis（四）：看起来一样

前几篇一直在说“撤干净”。撤干净有一个程度问题：卸载之后，系统要和安装前完全一样吗？

看一眼 `Context` 的编号：

```ts
const app = install()
const first = app.plugin(plugin)
await app.settle()
await first.dispose()
const second = app.plugin(plugin)
```

`first.id` 和 `second.id` 一定不同；`Context` 的 id 来自只增不减的计数器。内存地址、临时对象、计数器都不会回到原值。要求卸载后所有内部状态逐字节恢复，既做不到，也不是我们真正需要的。

需要的是：使用者通过环境提供的接口，分辨不出系统是否装过这个插件。

## 比较可观察结果

我们给环境定义一个观察方式。在这个系列里，主要是工具表的 `names()` 和工具能否被调用：

```ts
const before = { tools: tools.names(), state: first.state }
await first.dispose()
const after = { tools: tools.names(), state: second.state }
```

`first.id` 和 `second.id` 不同，但 `before` 和 `after` 相同：插件重新安装后，工具表里还是同样的 tool，插件状态也还是 `active`。

`test/04-observe.test.ts` 第一个测试就是这件事。

第二个测试比较两个不同的系统：

- 系统甲先装 provider A 和 consumer，卸掉 A，再装 provider B；
- 系统乙一开始就只装 provider B 和 consumer。

两个系统的注册表对象、创建过程、经历的事件都不同，但它们稳定后对外表现相同：旧注册表为空，新注册表里只有 `run_tests`，consumer 处于 `active`。这就是后面会反复用到的比较方法。

## 稳定状态

比较之前要等到系统不再变化。我们的 runtime 用 `await app.settle()` 等待所有异步加载和清理结束。为了让比较有定义，系统必须到达一个稳定状态：没有 fiber 正在加载，也没有正在执行的清理。

`draft.md` 把这个状态叫 **quiet**。只有在 quiet 状态比较两个系统，结果才有意义。替换过程中工具表可以短暂地空一下，已经发出的输出也不会因为后来的恢复而改变。

## 和形式模型的关系

如果只看所有 service 的对外操作及其结果，把两个在 quiet 状态下表现相同的系统看作等价，这个关系就是 **observational equivalence**。mini-cordis 的测试只检查了少量操作（`names()`、`get()`、状态），但它和形式模型里比较接口行为的思路一致。

继续往下走，我们会让查询、安装、卸载和 provider 替换都发生，再检查得到的最终状态是否只由当前配置决定。这是 **confluence** 的直观内容，第 9 章和第 13 章会再回到它。形式化的定义和前提见 `../draft.md` 的附录。

## 练习

1. 给 `ToolRegistry` 增加一个内部计数器，每次注册递增。重新安装插件后打印计数器，确认它和可观察结果不同。
2. 在第二个测试里让系统乙使用不同的安装顺序，确认最终观察结果仍然相同。
3. 在 `settle()` 之前观察 consumer 的状态，说明为什么不能在未达到 quiet 时比较两个系统。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/04-observe.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('重新安装后内部编号不同，可观察到的工具表一致', async () => {
  const tools = new ToolRegistry()
  const plugin = {
    apply(ctx: import('../src/runtime.ts').Context) {
      ctx.effect(() => tools.register(runTestsTool))
    },
  }

  const app = install()
  const first = app.plugin(plugin)
  await app.settle()
  const before = { tools: tools.names(), state: first.state }

  await first.dispose()
  const empty = tools.names()

  const second = app.plugin(plugin)
  await app.settle()
  const after = { tools: tools.names(), state: second.state }

  assert.notEqual(first.id, second.id)
  assert.deepEqual(empty, [])
  assert.deepEqual(after, before)
  await app.dispose()
})

test('替换过 provider 的系统与一开始就只有新 provider 的系统对外一致', async () => {
  const consumer = {
    inject: ['tools'],
    apply(ctx: import('../src/runtime.ts').Context) {
      const tools = ctx.get('tools') as ToolRegistry
      ctx.effect(() => tools.register(runTestsTool))
    },
  }

  const replaced = await (async () => {
    const oldRegistry = new ToolRegistry()
    const newRegistry = new ToolRegistry()
    const app = install()
    const oldProvider = app.plugin((ctx) => ctx.provide('tools', oldRegistry))
    const consumerCtx = app.plugin(consumer)
    await app.settle()
    await oldProvider.dispose()
    app.plugin((ctx) => ctx.provide('tools', newRegistry))
    await app.settle()
    const result = {
      oldRegistry: oldRegistry.names(),
      newRegistry: newRegistry.names(),
      consumerState: consumerCtx.state,
    }
    await app.dispose()
    return result
  })()

  const fresh = await (async () => {
    const oldRegistry = new ToolRegistry()
    const newRegistry = new ToolRegistry()
    const app = install(
      (ctx) => ctx.provide('tools', newRegistry),
      consumer,
    )
    await app.settle()
    const result = {
      oldRegistry: oldRegistry.names(),
      newRegistry: newRegistry.names(),
      consumerState: 'active',
    }
    await app.dispose()
    return result
  })()

  assert.deepEqual(replaced, fresh)
  assert.deepEqual(replaced, {
    oldRegistry: [],
    newRegistry: ['run_tests'],
    consumerState: 'active',
  })
})
```
