# mini-cordis（九）：结果不依赖安装顺序

用户通常只写一份插件清单，至于插件按什么次序加载、异步操作谁先完成，都不应该改变最后的结果。这一篇用一个自动测试来看看 mini-cordis 有没有做到这一点。

## 三个互相依赖的插件

`test/09-convergence.test.ts` 准备三个插件：

1. 第一个创建工具表，登记 `run_tests`，然后提供 `tools`；
2. 第二个声明 `inject: ['tools']`，读出工具表，再提供 `api`；
3. 第三个声明 `inject: ['api']`，从 `api` 里取出工具表，再登记 `list_files`。

它们的依赖关系形成一条线：

```text
tools provider -> api provider -> list_files 的登记者
```

把这三个插件以 6 种排列依次安装。有的排列里 consumer 一开始就遇到依赖缺失，停在 `waiting`；有的排列里 provider 先就绪，consumer 直接激活。每次安装后都等 `await app.settle()`，然后记录结果：

```ts
observations.push({
  order,
  tools: tools.names(),
  states: app.fiber.children.map((fiber) => fiber.state),
})
```

6 次运行的工具表都是 `['list_files', 'run_tests']`，fiber 状态都是 `active`。去掉排列序号后，6 份观察结果完全相同。

## quiet 状态

比较发生在 `settle()` 之后。此时：

- 没有正在进行的加载；
- 没有正在进行的清理；
- 每个 fiber 都停在稳定的 `active`、`waiting` 或 `failed` 等状态。

`draft.md` 把前面的状态称为 **quiet**。在 quiet 状态比较时，插件经历的具体路径不影响结果。用形式模型的话说，从相同初始状态和相同编排输入出发，不同生命周期交错到达 quiet 后的最终状态满足 observational equivalence；这是 **confluence** 的结论。完整的定理前提见 `../draft.md` 的附录，包括完整声明依赖、无环、共享状态只经 context 修改、disposer 正确等。

mini-cordis 的测试不是证明。它只是用具体例子演示了这个结论在有限场景下成立，也提醒我们：前面章节的每一条约定都是它成立的条件。

## 这两个机制在这里配合

- `committed` 视图让 consumer 知道当前该用哪个 provider；
- `waiting` 让依赖未到的插件先等待，provider 就绪时 runtime 自动重新安排。

这两个机制合在一起，把“按什么顺序装”从用户的问题里拿掉了。用户声明哪些插件在场，申请书里需要哪些 service，runtime 自己追上一个稳定状态。

## 挑战

1. 把三个插件改成四个，加入一个提供重复 service 的插件，观察它失败时其它插件是否仍到达相同最终状态。
2. 让其中一个插件在 `apply` 里抛出错误，比较不同安装顺序下的结果。注意失败是否发生在依赖重新满足之后。
3. 用任意顺序重复运行 20 次，并给异步操作加入随机延迟，扩展第 10 章的测试。

## 和真实 Cordis 对照

真实 Cordis 的 fiber 在依赖变化时通过 `notify()` 和刷新逻辑重新求值，机制与 mini-cordis 的 `onServiceChange()` 同类，但状态、配置和隔离作用域更细。draft 第 277 行以后讨论了 observational equivalence 与 confluence 的模型关系；第 298 行的 baseline 说明也提醒，真实 dsh 还支持 `setRoot()` 等 mini-cordis 没有模拟的路径。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/09-convergence.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install, type Plugin } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

function permutations<T>(items: T[]): T[][] {
  if (items.length <= 1) return [items.slice()]
  const result: T[][] = []
  for (let index = 0; index < items.length; index++) {
    const rest = items.slice(0, index).concat(items.slice(index + 1))
    for (const suffix of permutations(rest)) result.push([items[index], ...suffix])
  }
  return result
}

test('同一组插件以任意顺序安装，稳定后的可观察状态相同', async () => {
  const observations: unknown[] = []

  for (const order of permutations([0, 1, 2])) {
    const tools = new ToolRegistry()
    const api = { tools }
    const providers: Plugin[] = [
      (ctx) => {
        ctx.effect(() => tools.register(runTestsTool))
        ctx.provide('tools', tools)
      },
      {
        inject: ['tools'],
        apply(ctx) {
          const registry = ctx.get('tools') as ToolRegistry
          ctx.provide('api', { tools: registry })
        },
      },
      {
        inject: ['api'],
        apply(ctx) {
          const service = ctx.get('api') as typeof api
          ctx.effect(() => service.tools.register({ name: 'list_files', description: '列出文件' }))
        },
      },
    ]

    const app = install()
    for (const index of order) app.plugin(providers[index])
    await app.settle()

    observations.push({
      order,
      tools: tools.names(),
      states: app.fiber.children.map((fiber) => fiber.state),
    })
    await app.dispose()
  }

  const normalized = observations.map((entry) => {
    const { order: _order, ...rest } = entry as { order: number[]; tools: string[]; states: string[] }
    return rest
  })
  for (const entry of normalized) {
    assert.deepEqual(entry, normalized[0])
  }
  assert.deepEqual(normalized[0], {
    tools: ['list_files', 'run_tests'],
    states: ['active', 'active', 'active'],
  })
})
```
