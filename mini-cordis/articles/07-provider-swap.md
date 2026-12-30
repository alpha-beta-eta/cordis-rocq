# mini-cordis（七）：provider 替换

第 6 章的 `onServiceChange()` 只唤醒处在 `waiting` 的 fiber。provider 卸掉之后，已经激活的 consumer 没有任何反应：它仍是 `active`，登记在旧工具表里的 `run_tests` 也留在那里。本章让 consumer 跟随 provider 的变化：旧 provider 卸掉时停用并等待，新 provider 装上后重新激活。

## A 到 B 的替换

准备两个工具表 `registryA` 和 `registryB`，以及一个 consumer：

```ts
const consumer = {
  inject: ['tools'],
  apply(ctx: Context) {
    const registry = ctx.get('tools') as ToolRegistry;
    ctx.effect(() => registry.register(runTestsTool));
  },
};
```

先装 provider A，再装 consumer：

```ts
const app = install();
const a = app.plugin((ctx) => ctx.provide('tools', registryA));
const consumerCtx = app.plugin(consumer);
await app.settle();
registryA.names(); // [ 'run_tests' ]
```

现在调用 `await a.dispose()`。provider A 的 `provide` effect 被撤销，`tools` 从环境里消失，runtime 通知所有依赖 `tools` 的 fiber。consumer 的清理逻辑执行，`run_tests` 从 `registryA` 中注销；fiber 进入 `waiting` 状态，但没有被销毁，也没有向 `registryB` 注册任何东西。

接着安装 provider B：

```ts
app.plugin((ctx) => ctx.provide('tools', registryB));
await app.settle();
consumerCtx.state; // 'active'
registryB.names(); // [ 'run_tests' ]
```

consumer 的 `apply` 又被执行了一次，这次 `ctx.get('tools')` 返回 registry B，于是它向 B 注册 `run_tests`。

## 视图

Fiber 在开始激活时把依赖对应的 service 记进 `committed`。每次 `provide` 都会新建一个 `ServiceRecord`，这个对象本身就代表 provider 的这一次提供；环境里的记录和 `committed` 里的不是同一个对象时，这个 fiber 需要重新评估：

``` {.ts #fiber/service-change .redefine}
  #committedMatches(): boolean {
    return this.deps.every((key) => this.committed.get(key) === this.runtime.services.get(key));
  }

  onServiceChange(): void | Promise<void> {
    if (this.state === 'disposed') return;
    if (this.state === 'active' || this.state === 'loading') {
      if (this.#depsReady() && this.#committedMatches()) return;
      return andThen(this.deactivate(), () => this.#afterDeactivate());
    }
    if (this.state === 'waiting') return this.#afterDeactivate();
  }

  #afterDeactivate(): void | Promise<void> {
    if (this.state !== 'waiting') return;
    if (this.#depsReady()) return this.schedule();
    this.state = 'waiting';
    this.committed.clear();
  }
```

`#committedMatches()` 逐个比较 `committed` 里的记录和环境当前的记录。比较的是 `ServiceRecord` 对象本身，所以即使新 provider 提供的值恰好和旧值相同，也算一次更换。

已激活的 fiber 发现不一致时，先 `deactivate()` 清理掉这次激活的 effect，再由 `#afterDeactivate()` 决定下一步：依赖齐了就重新 `schedule()`，不齐就停在 `waiting` 并清空 `committed`。对 consumer 来说，provider 从 A 变成 B，就是一次“停用、等待、重新激活”。

`deactivate()` 和第 2 章的 `dispose()` 相似：逆序清理这次激活登记的 effect，只是终点是 `waiting`，fiber 留在树上。清理结束后清空 `committed`；清理期间如果有人调用了 `dispose()`，状态已经是 `disposed`，就不再改回 `waiting`。已经有退出在进行时，直接返回那次退出：

``` {.ts #fiber/exit .append}
  deactivate(): void | Promise<void> {
    if (this.state === 'disposed' || this.state === 'waiting') return;
    if (this.#closing) return this.#closing;
    return this.#trackClosing(
      andFinally(
        () => this.#teardown(),
        () => {
          this.committed.clear();
          if (this.state !== 'disposed') this.state = 'waiting';
        },
      ),
    );
  }
```

第 8 章会让 `deactivate()` 和 `dispose()` 共用同一条退出路径，并先撤走 fiber 自己提供的 service。

`#afterDeactivate()` 只在 fiber 处于 `waiting` 时动手。停用可能是异步的，清理期间 fiber 还会收到别的通知，几条通知链最后都会走到这里；第一条把 fiber 重新调度出 `waiting` 之后，其余的就什么也不做，`apply` 不会被并发执行两次。最后一个测试检查这种情况。

真实 Cordis 用 **committed view** 和 **target view** 这两个词区分“激活时提交的依赖实例”和“当前配置下应该使用的实例”。mini-cordis 的 `committed` 对应这个概念：每次重新激活时新建一份依赖映射；target view 不单独保存，而是直接比较当前环境和 `committed`。

## 启用与激活

Cordis 用 enabled 表示 consumer 仍被配置启用，用 active 表示依赖满足、已经激活。mini-cordis 把这两种信息压进 `Context.state`：只要不是 `disposed` 就算启用，`waiting` 表示启用但在等依赖，`active` 表示已激活。

`test/07-provider-swap.test.ts` 覆盖了替换过程和替换前后与全新安装的可观察比较。留意第一个测试的日志：`A:down` 出现在 consumer 清理之前。provider A 卸载时按逆序撤销自己的 effect，`A:down` 登记得比 `provide` 晚，所以先执行，这时 consumer 还没收到通知。第 8 章会把这个顺序倒过来。

第四个测试让 consumer 在重新激活时抛错：`#failSync()` 记下错误后抛出，`notify()` 捕获后再调用 `recordError()`，同一个错误对象只记一次，fiber 进入 `failed` 并从树上摘下。

## 完整的 `src/07-provider-swap.ts`

把改写后的 `onServiceChange()` 和新增的 `deactivate()` 合进运行时，得到 `src/07-provider-swap.ts`：

``` {.ts file=src/07-provider-swap.ts}
<<module>>
```

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/07-provider-swap.test.ts'
```

``` {.ts file=test/07-provider-swap.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/07-provider-swap.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('provider 从 A 换成 B 时 consumer 先停用，再向 B 重新注册', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const labelOf = (registry: ToolRegistry) => (registry === registryA ? 'A' : 'B');
  const log: string[] = [];

  const provider = (label: 'A' | 'B', registry: ToolRegistry) => (ctx: Context) => {
    log.push(`${label}:up`);
    ctx.provide('tools', registry);
    ctx.effect(() => () => {
      log.push(`${label}:down`);
    });
  };

  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry;
      const label = labelOf(registry);
      log.push(`consumer:${label}:up`);
      ctx.effect(() => {
        const dispose = registry.register(runTestsTool);
        return () => {
          log.push(`unregister:${label}`);
          dispose();
        };
      });
      ctx.effect(() => () => {
        log.push(`consumer:${label}:down`);
      });
    },
  };

  const app = install();
  const a = app.plugin(provider('A', registryA));
  const consumerCtx = app.plugin(consumer);
  await app.settle();

  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(registryA.names(), ['run_tests']);
  assert.deepEqual(registryB.names(), []);

  await a.dispose();
  await app.settle();
  assert.equal(consumerCtx.state, 'waiting');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), []);

  app.plugin(provider('B', registryB));
  await app.settle();
  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), ['run_tests']);

  assert.deepEqual(log, [
    'A:up',
    'consumer:A:up',
    'A:down',
    'consumer:A:down',
    'unregister:A',
    'B:up',
    'consumer:B:up',
  ]);
  await app.dispose();
});

test('provider 替换期间 consumer 保持 enabled，只是在等待依赖', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
    },
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const consumerCtx = app.plugin(consumer);
  await app.settle();
  await a.dispose();
  await app.settle();

  assert.equal(consumerCtx.state, 'waiting');
  assert.equal(consumerCtx.disposed, false);
  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();
  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(registryB.names(), ['run_tests']);
  await app.dispose();
});

test('替换过 provider 的系统与一开始就只有新 provider 的系统对外一致', async () => {
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
    },
  };

  const oldRegistry = new ToolRegistry();
  const replacedRegistry = new ToolRegistry();
  const replacedApp = install();
  const oldProvider = replacedApp.plugin((ctx) => ctx.provide('tools', oldRegistry));
  const replacedConsumer = replacedApp.plugin(consumer);
  await replacedApp.settle();
  await oldProvider.dispose();
  replacedApp.plugin((ctx) => ctx.provide('tools', replacedRegistry));
  await replacedApp.settle();
  const replaced = {
    oldRegistry: oldRegistry.names(),
    newRegistry: replacedRegistry.names(),
    consumerState: replacedConsumer.state,
  };
  await replacedApp.dispose();

  const freshRegistry = new ToolRegistry();
  const freshApp = install();
  freshApp.plugin((ctx) => ctx.provide('tools', freshRegistry));
  const freshConsumer = freshApp.plugin(consumer);
  await freshApp.settle();
  const fresh = {
    newRegistry: freshRegistry.names(),
    consumerState: freshConsumer.state,
  };
  await freshApp.dispose();

  assert.deepEqual(replaced, {
    oldRegistry: [],
    newRegistry: ['run_tests'],
    consumerState: 'active',
  });
  assert.deepEqual(fresh, {
    newRegistry: replaced.newRegistry,
    consumerState: replaced.consumerState,
  });
});

test('consumer 在 provider 替换后重新激活失败时只记录一次错误并移除 child', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  let applies = 0;
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      applies += 1;
      if (applies > 1) throw new Error('reload failed');
      ctx.effect(() => {});
    },
  };

  const app = install();
  const providerA = app.plugin((ctx) => ctx.provide('tools', registryA));
  const consumerCtx = app.plugin(consumer);
  await app.settle();
  assert.equal(consumerCtx.state, 'active');

  await providerA.dispose();
  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();

  assert.equal(consumerCtx.state, 'failed');
  assert.equal(app.fiber.children.includes(consumerCtx.fiber), false);
  assert.equal(app.runtime.fibers.has(consumerCtx.fiber), false);
  assert.equal(
    app.runtime.errors.filter(
      (error) => error instanceof Error && error.message === 'reload failed',
    ).length,
    1,
  );
  await app.dispose();
});

test('consumer 异步清理期间装上新 provider，只重新激活一次', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  let applies = 0;
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      applies += 1;
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => {
        const dispose = registry.register(runTestsTool);
        return async () => {
          await new Promise((resolve) => setTimeout(resolve, 2));
          dispose();
        };
      });
    },
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const consumerCtx = app.plugin(consumer);
  await app.settle();

  const disposing = a.dispose();
  app.plugin((ctx) => ctx.provide('tools', registryB));
  await disposing;
  await app.settle();

  assert.equal(applies, 2);
  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), ['run_tests']);
  assert.deepEqual(app.runtime.errors, []);
  await app.dispose();
});
```

## 练习

1. 在 consumer 的清理函数里打印 `ctx.get('tools')`，确认清理期间它仍然能拿到旧的 registry A。
2. 写一个 provider，把 `ctx.provide('tools', registry)` 返回的 disposer 保存下来，调用它之后立刻用同一个 `registry` 对象再 `provide` 一次。确认 consumer 仍然会停用并重新执行 `apply`，并说明这和 `#committedMatches()` 比较 `ServiceRecord` 而不是值有什么关系。
