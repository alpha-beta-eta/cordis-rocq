# mini-cordis（一）：effect 与撤销

plugin 被安装时会对 runtime 做各种修改，如注册 tool，订阅某些事件，连接数据库等，当卸载 plugin 时，这些修改应当正确地被撤销，runtime 应当回到没安装该 plugin 时的状态。Cordis 用带撤销的 effect 来优雅地完成这件事。

## 手动清理的负担

如果 runtime 不管这件事修改与撤销（大部分 runtime 都如此），那么这只能由 plugin 作者在卸载时自己完成。假设 runtime 里有一张工具表：

```ts
const tools = new Map<string, string>();
tools.set('run_tests', 'all tests passed');

// uninstall the plugin
tools.delete('run_tests');
```

这里只有一处修改，只要记得当写下 `set` 时一定需要在后续写一个对应的 `delete` 来清理。但现实世界要复杂不少，plugin 的修改通常不止一处，它可能注册若干 tools、订阅几个事件、打开一个数据库连接、启动一些定时器。每一种修改都需要作者记住对应的撤销动作，并在卸载时把它们全部执行一遍。只要漏掉任何一处，卸载后就会留下残留，引发一些非预期的行为，或至少苦了内存；更糟的是，这种遗漏在测试里很难暴露出来。

另外还有执行时机的问题，runtime 不知道 plugin 改过什么，所以只能约定一个卸载入口，让 plugin 自己在里面完成全部清理。这个入口要在 plugin 真正卸载时调用，如果 plugin 安装到一半就报错，前面已经做的修改也要撤销；如果卸载被调用两次，同一份清理不应该执行两次。这些规则每一个都容易在手动维护中失误。

对了解编程语言中资源管理概念的读者，这种情况应当很熟悉，编程语言设计者们想出了很多方式来解决这类问题，`using`/`with` 语句、Go 的 `defer` 等，都旨在减轻程序员心智负担，自动地释放资源。Cordis 要解决的问题与之不完全相同，因此它另辟蹊径，用 `effect` 把资源管理的思路推广到 plugin 做的修改。与词法作用域不同，Cordis 的清理时机不由代码块边界决定，plugin 可能在 runtime 被停用、重新激活，修改之间还可能有依赖关系。

## 将修改与撤销合而为一

`ctx.effect` 是 Cordis 为解决此种问题设计的 API，Cordis 要求 plugin 编写者将修改在 `effect` 里做，而撤销过程作为返回值被传递出来。runtime 需要做的就只是将这些返回值记录，卸载时逐个调用。

```ts
const tools = new Map<string, string>();

const ctx = install((ctx) => {
  ctx.effect(() => {
    tools.set('run_tests', 'all tests passed');
    return () => {
      tools.delete('run_tests');
    };
  });
});

console.log(tools.has('run_tests')); // true
await ctx.dispose();
console.log(tools.has('run_tests')); // false
```

`install(plugin)` 会为 plugin 创建一个 `Context`，执行 `plugin` 后返回该上下文。plugin 内部通过 `ctx.effect` 注册 effect，回调立即执行，其返回值就是对应的 *disposer*。这种写法把修改与撤销放在同一个闭包里，避免了遗漏。调用 `await ctx.dispose()` 时，runtime 会按特定顺序执行 disposer。这样，plugin 只需声明如何撤销，具体何时触发清理则由 runtime 决定。

## 工具表

只是用 `Map<string, string>` 来存 tools 不太实用，因此接下来的测试与示例会使用一张封装的工具表，它定义在 `mini-cordis/scenarios/tools.ts` 里，用来保存 plugin 注册的 tool。

工具表里的项是若干 `Tool`，名字是它在表里的标识，`description` 和 `run` 分别是给模型看的描述和实际执行时的函数：

``` {.ts #tool/interface}
export interface Tool {
  name: string;
  description: string;
  run?: () => string | Promise<string>;
}
```

`ToolRegistry` 维护工具表，`register` 检查重名，把 tool 放进内部的 `Map`，并返回一个 disposer，调用这个 disposer 会删掉刚放进去的那一项。

``` {.ts #tool/registry}
export class ToolRegistry {
  #tools = new Map<string, Tool>();

  register(tool: Tool): Disposer {
    if (this.#tools.has(tool.name)) {
      throw new Error(`tool "${tool.name}" is already registered`);
    }
    this.#tools.set(tool.name, tool);
    return () => {
      this.#tools.delete(tool.name);
    };
  }

  names(): string[] {
    return [...this.#tools.keys()].sort();
  }

  get(name: string): Tool | undefined {
    return this.#tools.get(name);
  }
}
```

现在有一个 tool `run_tests`，它总是返回 `'all tests passed'`：

``` {.ts #tool/run-tests}
export const runTestsTool: Tool = {
  name: 'run_tests',
  description: 'run tests and return the output',
  run: () => 'all tests passed',
};
```

完整的 `scenarios/tools.ts` 见附录：完整源码。

``` {.ts file=scenarios/tools.ts}
import type { Disposer } from '../src/01-effect.ts';

<<tool/interface>>

<<tool/registry>>

<<tool/run-tests>>
```

现在 plugin 可以这样写：

```ts
const tools = new ToolRegistry();

const ctx = install((ctx) => {
  ctx.effect(() => tools.register(runTestsTool));
});

console.log(tools.names()); // [ 'run_tests' ]
await ctx.dispose();
console.log(tools.names()); // []
```

## 可运行的起步版本

`Context` 要做的事不多：记住每一条注册过的 effect，在卸载时执行它们的 disposer，并保证每条 disposer 最多执行一次。先从类型开始，这些类型前面已经用过，只是还没有定义。`Disposer` 表示撤销操作，只是一个无参数函数（*Thunk*），可以同步返回也可以返回 Promise；`EffectRecord` 把 disposer 和一个 `done` flag 放在一起：

``` {.ts #context/record}
export type Disposer = () => void | Promise<void>;

interface EffectRecord {
  dispose: Disposer;
  done: boolean;
}
```

`Context` 用一个数组保存注册过的记录，再用 `#disposed` 记录它是否已经卸载：

``` {.ts #context/state}
// export class Context {
  #effects: EffectRecord[] = [];
  #disposed = false;

  get disposed(): boolean {
    return this.#disposed;
  }
// }
```

`effect()` 是 plugin 做修改的入口。它先检查 `#disposed`：`Context` 一旦开始卸载，`dispose()` 就把 `#disposed` 设为 `true`，并取走当时已有的全部记录；这时如果再允许注册新的 effect，新注册的 disposer 就没有机会被执行，卸载后仍会留下残留。所以已卸载（或正在卸载）的 context 调用 `effect()` 会直接报错。检查通过后，`effect()` 立即执行回调，把返回的 disposer 存成一条记录；回调没有返回函数时，就存一个什么都不做的函数。返回的函数 disposer 让 runtime 有能力安全地撤销这一次修改：

``` {.ts #context/effect}
// export class Context {
  effect(execute: () => Disposer | void): Disposer {
    if (this.#disposed) throw new Error('context is already disposed');

    const disposer = execute();
    const record: EffectRecord = {
      dispose: disposer ?? (() => {}),
      done: false,
    };
    this.#effects.push(record);
    return () => this.#run(record);
  }
// }
```

`dispose()` 会通过 `#run()` 来执行，`#run()` 先检查 `done`，第一次调用时把 `done` 设为 `true`，然后才调用真正的 disposer，所以同一个 disposer 最多执行一次：

``` {.ts #context/run}
// export class Context {
  #run(record: EffectRecord): void | Promise<void> {
    if (record.done) return;
    record.done = true;
    return record.dispose();
  }
// }
```

`dispose()` 先设置 `#disposed`，再用 `splice(0)` 取走全部记录并逐条执行。因为先设置了 `#disposed`，清理过程中再调用 `effect()` 会被拒绝，正在遍历的记录列表也不会在中途改变。它返回 Promise，所以 disposer 可以是异步函数；有 disposer 报错时，不立刻抛出，而是继续执行剩余记录，最后抛出第一个遇到的错误：

``` {.ts #context/dispose}
// export class Context {
  async dispose(): Promise<void> {
    if (this.#disposed) return;
    this.#disposed = true;
    let failed = false;
    let firstError: unknown;
    for (const record of this.#effects.splice(0)) {
      try {
        await this.#run(record);
      } catch (error) {
        if (!failed) {
          failed = true;
          firstError = error;
        }
      }
    }
    if (failed) throw firstError;
  }
// }
```

最后是 plugin 类型和 `install()`。它创建 context、执行 plugin；为了方便，plugin 直接返回 disposer 时，也把这样的 plugin 当作一个 effect record：

``` {.ts #plugin/install}
export type Plugin = (ctx: Context) => Disposer | void;

export function install(plugin: Plugin): Context {
  const ctx = new Context();
  const result = plugin(ctx);
  if (typeof result === 'function') ctx.effect(() => result);
  return ctx;
}
```

完整的 `src/01-effect.ts` 见附录：完整源码。

``` {.ts file=src/01-effect.ts}
<<context/record>>

export class Context {
<<context/state>>

<<context/effect>>

<<context/run>>

<<context/dispose>>
}

<<plugin/install>>
```

至此，这个起步版本已经能加载 plugin、注册修改并卸载。不过，它有两个缺陷：只能按注册顺序撤销，初始化失败时不会回滚。接下来的第 2、3 章会修正这两点。

## 测试

创建 `test/01-effect.test.ts`，运行：

```sh
node --test test/01-effect.test.ts
```

首先是一些 imports：

``` {.ts #test/imports}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { Context, install } from '../src/01-effect.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';
```

最简单的场景是 plugin 注册 tool 再卸载，它应当从表里消失：

``` {.ts #test/unload}
test('uninstalling the plugin removes the tool it registered', async () => {
  const tools = new ToolRegistry();
  const ctx = install((ctx) => {
    ctx.effect(() => tools.register(runTestsTool));
  });

  assert.deepEqual(tools.names(), ['run_tests']);

  await ctx.dispose();
  assert.deepEqual(tools.names(), []);
});
```

手动调用 `effect()` 返回的 disposer 立即撤销修改，再尝试卸载，也应当只执行一次：

``` {.ts #test/manual}
test('a disposer called explicitly is not run again on disposal', async () => {
  const tools = new ToolRegistry();
  let calls = 0;

  const ctx = install((ctx) => {
    const unregister = ctx.effect(() => {
      const unregisterTool = tools.register(runTestsTool);
      return () => {
        calls += 1;
        unregisterTool();
      };
    });
    unregister();
  });

  assert.deepEqual(tools.names(), []);
  await ctx.dispose();
  assert.deepEqual(tools.names(), []);
  assert.equal(calls, 1);
});
```

`dispose()` 可以调用多次，清理仍然只发生一次（*Once*）：

``` {.ts #test/dispose-twice}
test('dispose can be called repeatedly', async () => {
  const tools = new ToolRegistry();
  let calls = 0;
  const ctx = install((ctx) => {
    ctx.effect(() => {
      const unregisterTool = tools.register(runTestsTool);
      return () => {
        calls += 1;
        unregisterTool();
      };
    });
  });

  await ctx.dispose();
  await ctx.dispose();
  assert.deepEqual(tools.names(), []);
  assert.equal(calls, 1);
});
```

已经卸载的 context 不能再注册 effect：

``` {.ts #test/disposed}
test('a disposed context cannot register effects', async () => {
  const ctx = new Context();
  await ctx.dispose();

  assert.throws(() => ctx.effect(() => {}), /already disposed/);
});
```

一条 disposer 报错不会立刻停止，而是继续执行后续的 record，所有 disposer 执行完后，`dispose()` 再抛出第一个错误：

``` {.ts #test/error}
test('remaining records still run after a disposer throws', async () => {
  const log: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(() => () => {
      log.push('first');
    });
    ctx.effect(() => () => {
      log.push('second');
      throw new Error('mini cleanup failed');
    });
    ctx.effect(() => () => {
      log.push('third');
    });
  });

  await assert.rejects(async () => ctx.dispose(), /mini cleanup failed/);
  assert.deepEqual(log, ['first', 'second', 'third']);
});
```

这些测试的完整文件见附录：测试。


## 练习

练习可以直接修改本章的代码，再运行对应的测试验证结果。

1. 在 `scenarios/tools.ts` 里再加一个 `list_files` tool，写一个 plugin 用两次 `ctx.effect()` 分别注册这两个 tool。检查 `dispose()` 之后两个都从表里消失。
2. 修改 `Context.effect()`：手动调用返回的 disposer 时，把对应记录从 `#effects` 中删掉。说明两种情况下会发生什么：同一个手动 disposer 被调用两次；`dispose()` 正在 `await` 某个异步 disposer 时手动调用另一个。再和 `done` 标记的做法对比。
