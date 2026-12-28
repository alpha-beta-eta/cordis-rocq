# mini-cordis（九）：安装顺序无关性

用户通常只写一份插件清单，至于插件按什么次序加载，都不应该改变最后的结果。本章用 `src/services.ts` 检查同步插件以不同顺序安装时是否做到了这一点；异步操作谁先完成的情况，留到第 10 章有了异步加载之后再测。

## 三个互相依赖的插件

`test/09-convergence.test.ts` 准备三个插件。第一个创建工具表，登记 `run_tests`，然后提供 `tools`；第二个声明 `inject: ['tools']`，读出工具表，再提供 `api`；第三个声明 `inject: ['api']`，从 `api` 里取出工具表，再登记 `list_files`。

它们的依赖关系形成一条线：

```text
tools provider -> api provider -> list_files 的登记者
```

把这三个插件以 6 种排列依次安装。有的排列里 consumer 一开始就遇到依赖缺失，停在 `waiting`；有的排列里 provider 先就绪，consumer 直接激活。每次安装后都等 `await app.settle()`，然后记录结果：

```ts
observations.push({
  order,
  tools: tools.names(),
  states: Object.fromEntries(
    app.fiber.children.map((fiber) => [fiber.name, fiber.state]),
  ),
})
```

6 次运行的工具表都是 `['list_files', 'run_tests']`，每个命名插件的状态都是 `active`。去掉排列序号后，6 份观察结果完全相同。

## quiet 状态

比较发生在 `settle()` 之后。此时没有正在进行的加载或清理，每个 fiber 都停在稳定的 `active`、`waiting` 或 `failed` 等状态。如第 4 章所定义，这种稳定状态是 **quiet**。

这个测试只是一个例子：3 个同步插件、6 种顺序，得到相同的结果。它说明不了所有插件组合都如此。形式模型给出的是一般结论：从相同初始状态和相同编排输入出发，不同生命周期交错到达 quiet 后的最终状态满足 observational equivalence，这就是 **confluence**。定理有前提：依赖声明完整、依赖无环、共享状态只经 context 修改、disposer 正确等。前提不满足时结论可能不成立，循环依赖的反例见第 12 章。

## 两个机制的配合

`committed` 视图记录 consumer 激活时实际拿到的 provider，`waiting` 让依赖未满足的插件先等待，provider 就绪时 runtime 自动重新安排。两者共同消除了安装顺序问题：用户只需声明安装哪些插件，各插件声明所需的 service，runtime 会推进到稳定状态。

## 第三阶段的组装

第 6–9 章完成了第三阶段。根块和第 5 章末尾的那个几乎一样，只多了 service 相关的片段；`types/plugin`、`fiber/constructor`、`fiber/schedule`、`fiber/exit` 展开的是第 6、8 章改写后的版本，`runtime/members`、`fiber/fields`、`context/members` 带上了第 6 章追加的部分：

``` {.ts file=src/services.ts}
<<types/effect>>

<<types/plugin>>

<<runtime/helpers>>

<<runtime/service-record>>

export class Runtime {
<<runtime/members>>
}

export class Fiber {
<<fiber/fields>>

<<fiber/constructor>>

<<fiber/assert-effect>>

<<fiber/effect>>

<<fiber/teardown>>

<<fiber/spawn>>

<<fiber/adopt>>

<<fiber/fill-record>>

<<fiber/fail-sync>>

<<fiber/schedule>>

<<fiber/provide>>

<<fiber/get>>

<<fiber/service-change>>

<<fiber/withdraw>>

<<fiber/exit>>

<<fiber/shutdown>>

<<fiber/closing>>
}

export class Context {
<<context/members>>
}

<<runtime/install>>
```

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/09-convergence.test.ts'
```

``` {.ts file=test/09-convergence.test.ts}
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install, type Plugin } from '../src/services.ts'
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
      {
        name: 'tools',
        apply(ctx) {
          ctx.effect(() => tools.register(runTestsTool))
          ctx.provide('tools', tools)
        },
      },
      {
        name: 'api',
        inject: ['tools'],
        apply(ctx) {
          const registry = ctx.get('tools') as ToolRegistry
          ctx.provide('api', { tools: registry })
        },
      },
      {
        name: 'list',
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
      states: Object.fromEntries(
        app.fiber.children.map((fiber) => [fiber.name, fiber.state]),
      ),
    })
    await app.dispose()
  }

  const normalized = observations.map((entry) => {
    const { order: _order, ...rest } = entry as {
      order: number[]
      tools: string[]
      states: Record<string, string>
    }
    return rest
  })
  for (const entry of normalized) {
    assert.deepEqual(entry, normalized[0])
  }
  assert.deepEqual(normalized[0], {
    tools: ['list_files', 'run_tests'],
    states: { tools: 'active', api: 'active', list: 'active' },
  })
})
```

## 练习

1. 让其中一个插件在 `apply` 里抛出错误，比较不同安装顺序下的结果，记录失败发生在依赖重新满足之前还是之后。
2. 在安装完成之后卸载并重装 `tools` 插件，检查重装后的观察结果是否仍与上面相同。
