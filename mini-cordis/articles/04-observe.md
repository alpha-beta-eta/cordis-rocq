# mini-cordis（四）：可观察等价

前面几章讨论的是卸载后的清理是否彻底。清理彻底有一个程度问题：卸载之后，系统要和安装前完全一样吗？

查看 `Context` 的编号：

```ts
const app = install()
const first = app.plugin(plugin)
await app.settle()
await first.dispose()
const second = app.plugin(plugin)
await app.settle()
```

`first.id` 和 `second.id` 一定不同；`Context` 的 id 来自只增不减的计数器。内存地址、临时对象、计数器都会留下痕迹。可观察的一致性只需要接口行为相同：使用者通过环境提供的接口分辨不出系统是否装过这个插件。

## 可观察结果的比较

这里给环境定义一个观察方式。在这个系列里，主要是工具表的 `names()` 和工具能否被调用：

```ts
const before = { tools: tools.names(), state: first.state }
await first.dispose()
const after = { tools: tools.names(), state: second.state }
```

`first.id` 和 `second.id` 不同，但 `before` 和 `after` 相同：插件重新安装后，工具表里还是同样的 tool，插件状态也还是 `active`。

`test/04-observe.test.ts` 比较同一插件重装前后的可观察状态：内部编号不同，工具表和插件状态相同。provider 替换后的可观察比较需要第 6–7 章的 service 与替换机制，放在 `test/07-provider-swap.test.ts`。

## 稳定状态

比较之前要等到系统不再变化。runtime 用 `await app.settle()` 等待已通过 `Runtime.track()` 跟踪的异步加载和清理；`track()` 与 `settle()` 的实现见第 6 章，这里把它当作等待稳定状态的入口。直接调用 `dispose()` 的异步清理不经过 `track()`，要由调用方自己 `await`。为了让比较有定义，系统必须到达一个稳定状态：没有 fiber 正在加载，也没有正在执行的清理。

这种稳定状态称为 **quiet**。只有在 quiet 状态比较两个系统，结果才有意义。等待期间工具表可以短暂为空，已经发出的输出也不会因为后来的恢复而改变。

## 与形式模型的关系

如果只看所有 service 的对外操作及其结果，把两个在 quiet 状态下表现相同的系统看作等价，这个关系就是 **observational equivalence**。mini-cordis 的测试只检查了少量操作（`names()`、`get()`、状态），但它和形式模型里比较接口行为的思路一致。

后续章节会让查询、安装、卸载和 provider 替换都发生，再检查得到的最终状态是否只由当前配置决定。这是 **confluence** 的直观内容，第 9 章和第 13 章会再回到它。形式模型给出了这个等价关系和 confluence 的完整定义与前提。

## 测试

``` {.ts file=test/04-observe.test.ts}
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
```

## 练习

1. 给 `ToolRegistry` 增加一个内部计数器，每次注册递增。重新安装插件后打印计数器，确认它和可观察结果不同。
2. 在 `settle()` 之前观察 consumer 的状态，说明未达到 quiet 时比较两个系统会得到什么结果。
