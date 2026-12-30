# mini-cordis（九）：安装顺序无关性

用户通常只写一份插件清单；插件按什么次序加载，不应该影响最后的结果。本章用第 8 章的 `src/08-exit-order.ts` 检查同步插件以不同顺序安装时是否做到了这一点；异步操作谁先完成的情况，留到第 10 章有了异步加载之后再测。

## 三个互相依赖的插件

`test/09-convergence.test.ts` 准备三个插件。第一个（`tools`）向测试准备好的工具表登记 `run_tests`，再把工具表作为 `tools` 提供出去；第二个声明 `inject: ['tools']`，读出工具表，再提供 `api`；第三个声明 `inject: ['api']`，从 `api` 里取出工具表，再登记 `list_files`。

它们的依赖关系形成一条线：

```text
tools -> api -> list
```

把这三个插件以 6 种排列依次安装。有的排列里 consumer 一开始就遇到依赖缺失，停在 `waiting`；有的排列里 provider 先就绪，consumer 直接激活。每一轮把三个插件都装上之后，等 `await app.settle()`，再记录结果：

```ts
observations.push({
  order,
  tools: tools.names(),
  states: Object.fromEntries(app.fiber.children.map((fiber) => [fiber.name, fiber.state])),
});
```

6 次运行的工具表都是 `['list_files', 'run_tests']`，每个命名插件的状态都是 `active`。去掉排列序号后，6 份观察结果完全相同。

## quiet 状态

比较发生在 `settle()` 之后。此时没有正在进行的加载或清理，每个 fiber 都停在稳定的 `active`、`waiting` 或 `failed` 等状态。如第 4 章所定义，这种稳定状态是 **quiet**。

这个测试只是一个例子：3 个同步插件、6 种顺序，得到相同的结果。它说明不了所有插件组合都如此。形式模型给出的是一般结论：从相同初始状态和相同的插件清单、操作序列出发，不同生命周期交错到达 quiet 后的最终状态满足 observational equivalence，这就是 **confluence**。定理有前提：依赖声明完整、依赖无环、共享状态只经 context 修改、disposer 正确等。前提不满足时结论可能不成立：第 5 章写回旧值的 disposer 让最终提示符取决于卸载顺序；循环依赖则会让插件互相等待、永远停在 `waiting`（第 12 章）。

## 哪些机制在起作用

本章的测试只装不卸，用到的只是第 6 章的机制：依赖不齐的插件停在 `waiting`，provider 就绪时 `notify()` 把它重新调度。第 7、8 章的 `committed` 比较和退出顺序要在有卸载、替换的场景里才起作用：它们保证换过 provider 的系统和一开始就装好的系统结果一致（第 7 章第三个测试、本章练习 2）。用户只需声明装哪些插件、每个插件需要哪些 service，runtime 负责推进到 quiet。

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/09-convergence.test.ts'
```

``` {.ts file=test/09-convergence.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Plugin } from '../src/08-exit-order.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

function permutations<T>(items: T[]): T[][] {
  if (items.length <= 1) return [items.slice()];
  const result: T[][] = [];
  for (let index = 0; index < items.length; index++) {
    const rest = items.slice(0, index).concat(items.slice(index + 1));
    for (const suffix of permutations(rest)) result.push([items[index], ...suffix]);
  }
  return result;
}

test('同一组插件以任意顺序安装，稳定后的可观察状态相同', async () => {
  const observations: unknown[] = [];

  for (const order of permutations([0, 1, 2])) {
    const tools = new ToolRegistry();
    const api = { tools };
    const providers: Plugin[] = [
      {
        name: 'tools',
        apply(ctx) {
          ctx.effect(() => tools.register(runTestsTool));
          ctx.provide('tools', tools);
        },
      },
      {
        name: 'api',
        inject: ['tools'],
        apply(ctx) {
          const registry = ctx.get('tools') as ToolRegistry;
          ctx.provide('api', { tools: registry });
        },
      },
      {
        name: 'list',
        inject: ['api'],
        apply(ctx) {
          const service = ctx.get('api') as typeof api;
          ctx.effect(() => service.tools.register({ name: 'list_files', description: '列出文件' }));
        },
      },
    ];

    const app = install();
    for (const index of order) app.plugin(providers[index]);
    await app.settle();

    observations.push({
      order,
      tools: tools.names(),
      states: Object.fromEntries(app.fiber.children.map((fiber) => [fiber.name, fiber.state])),
    });
    await app.dispose();
  }

  const normalized = observations.map((entry) => {
    const { order: _order, ...rest } = entry as {
      order: number[];
      tools: string[];
      states: Record<string, string>;
    };
    return rest;
  });
  for (const entry of normalized) {
    assert.deepEqual(entry, normalized[0]);
  }
  assert.deepEqual(normalized[0], {
    tools: ['list_files', 'run_tests'],
    states: { tools: 'active', api: 'active', list: 'active' },
  });
});
```

## 练习

1. 让 `api` 插件在 `apply` 里抛错。比较 6 种顺序：哪些顺序下错误从 `app.plugin()` 直接抛出，哪些顺序下只记进 `app.runtime.errors`？去掉这个差别后，稳定后的观察结果是否仍然相同？（需要给 `app.plugin()` 包一层 `try`。）
2. 在安装完成之后卸载并重装 `tools` 插件，检查重装后的观察结果是否仍与上面相同。
