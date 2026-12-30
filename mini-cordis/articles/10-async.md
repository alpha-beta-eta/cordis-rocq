# mini-cordis（十）：异步加载

到目前为止，插件在 `apply` 里同步完成所有工作。真实插件经常要等待：连接服务器、读取文件或发起网络请求。本章允许 `apply` 返回 Promise。

## 异步插件

`apply` 可以是异步函数：

```ts
const slow = {
  inject: ['tools'],
  async apply(ctx: Context) {
    await delay(10);
    const registry = ctx.get('tools') as ToolRegistry;
    ctx.effect(() => registry.register(runTestsTool));
  },
};
```

`app.plugin(slow)` 返回时，插件还没有装完：

```ts
const slowCtx = app.plugin(slow);
slowCtx.state; // 'loading'
await app.settle();
slowCtx.state; // 'active'
```

类型上，`PluginResult` 多了 Promise；另外新增一个内部的取消信号 `CANCELLED`，后面会用到：

``` {.ts #types/plugin .redefine}
export type PluginResult = EffectResult | Promise<unknown>;

export interface PluginObject {
  name?: string;
  inject?: readonly string[];
  apply: (ctx: Context) => PluginResult;
}

export type PluginFunction = ((ctx: Context) => PluginResult) & {
  inject?: readonly string[];
};

export type Plugin = PluginFunction | PluginObject;

export type FiberState = 'waiting' | 'loading' | 'active' | 'failed' | 'disposed';

const CANCELLED = Symbol('cancelled');
```

## 加载途中的依赖变化

异步带来了一个新问题：插件在 `await` 期间，它依赖的 provider 可能被卸载。

还是上面的 `slow`。它在 `delay(10)` 里等待，第 5 毫秒时 provider A 被卸载，A 撤走 `tools` 并通知 `slow`，而 `slow` 还在 `loading`。第 5 毫秒之后，`apply` 的剩余部分不应该再把 tool 注册到 A 上：A 已经走了，这次加载的结果作废了。

但 runtime 没法中途停下一个 `async` 函数，`delay(10)` 照样会走完，之后的代码照样会执行。runtime 能做的是：

1. 认出“这次加载已经过期”；
2. 拒绝过期加载后续的 `ctx.effect()`；
3. 等过期的加载真正结束后，再清理它已经登记的 effect。

为此 `Fiber` 增加三个字段：

``` {.ts #fiber/fields .append}
  #activation = 0;
  #stale = false;
  #run: Promise<void> | null = null;
```

`#activation` 是激活编号，每次开始加载或开始停用都加一；一次加载记下开始时的编号，结束时编号变了就说明过期。`#stale` 表示当前这次激活已经作废。`#run` 保存正在进行的异步加载。

### 第 1 步：认出过期的加载

`schedule()` 在第 6 章的版本上增加激活编号，并把异步结果交给 `#finishAsync()`：

``` {.ts #fiber/schedule .redefine}
  schedule(): void | Promise<void> {
    if (this.state === 'disposed') return;
    if (!this.#depsReady()) {
      this.state = 'waiting';
      return;
    }
    const token = ++this.#activation;
    this.#stale = false;
    this.state = 'loading';
    this.committed = new Map(this.deps.map((key) => [key, this.runtime.services.get(key)!]));

    let value: PluginResult;
    try {
      value = this.apply!(this.ctx);
      if (!isThenable(value)) this.#adoptResult(value);
    } catch (error) {
      this.#stale = true;
      return this.#failSync(error);
    }
    if (isThenable(value)) {
      this.#run = this.#finishAsync(value, token);
      return this.runtime.track(this.#run);
    }
    this.state = 'active';
  }

  #depsReady(): boolean {
    return this.deps.every((key) => this.runtime.services.has(key));
  }

  async #finishAsync(promise: PromiseLike<unknown>, token: number): Promise<void> {
    const current = () => token === this.#activation && this.state !== 'disposed';
    try {
      const value = await promise;
      if (!current()) return;
      this.#adoptResult(value);
      if (current()) this.state = 'active';
    } catch (error) {
      if (!current()) return;
      this.#stale = true;
      try {
        await this.#trackClosing(this.#teardown());
      } catch (cleanupError) {
        this.runtime.errors.push(cleanupError);
      }
      if (this.state !== 'disposed') this.state = 'failed';
      this.recordError(error);
      this.#detach();
    }
  }
```

`#finishAsync()` 等 `apply` 的 Promise 结束，然后检查编号：

- 编号没变、Promise 成功：登记 `apply` 返回的 disposer（如果有），标成 `active`；
- 编号没变、Promise 失败：和第 3 章一样逆序回滚，停在 `failed`；回滚期间被卸载的，保持 `disposed`。这次回滚也像第 3 章那样登记在 `#closing` 上：回滚期间如果依赖变化，`deactivate()` 直接返回这次回滚，不会再清理一遍，更不会让已经失败的插件重新加载（第七个测试）；
- 编号变了：这次加载已经过期。不论 Promise 是成功、失败，还是被 `CANCELLED` 打断，都直接返回，不改状态，收尾交给发起停用的一方。

`apply` 失败时（同步抛错或 Promise 拒绝）先把 `#stale` 置为 `true`：回滚可能是异步的，这期间这次加载已经作废，残留代码再调用 `ctx.effect()` 会被拒绝。

### 第 2 步：拒绝过期的 effect

`#assertCanEffect()` 多了一行：

``` {.ts #fiber/assert-effect .redefine}
  #assertCanEffect(): void {
    if (this.state === 'disposed') throw new Error('context is already disposed');
    if (this.state !== 'loading' && this.state !== 'active') {
      throw new Error('cannot create effect on inactive context');
    }
    if (this.#stale) throw CANCELLED;
  }
```

`slow` 在 `delay(10)` 之后调用 `ctx.effect()`，这里抛出 `CANCELLED`，打断 `apply` 的剩余部分，注册不会落到 A 上。`ctx.get('tools')` 不会抛错，它仍然返回 `committed` 里的 A；插件如果拿着 A 直接修改、不经过 `ctx.effect()`，runtime 管不到，这和第 5、12 章说的边界相同。

第 2 章的 `spawn()` 也经过 `effect()`，所以过期加载里的 `ctx.plugin()` 同样会被拒绝。

### 第 3 步：等过期的加载结束再清理

第 8 章的 `#shutdown()` 改成下面这样。`#release()`、`deactivate()` 和 `dispose()` 不变：

``` {.ts #fiber/shutdown .redefine}
  #shutdown(next: 'waiting' | 'disposed'): void | Promise<void> {
    const pending = this.state === 'loading' ? this.#run : null;
    if (next === 'disposed') this.state = 'disposed';
    this.#activation += 1;
    this.#stale = true;
    const release = () => {
      this.#run = null;
      return this.#release(next);
    };
    return andThen(this.#withdrawServices(), () => (pending ? pending.then(release) : release()));
  }
```

与第 8 章相比多了三件事：编号加一、标记 `#stale`，使正在进行的加载过期；如果正处在异步加载中，等 `#run` 结束后再清理。等待是必要的：如果不等，`#release()` 会立即把 fiber 放回 `waiting`；依赖一旦重新就绪，`schedule()` 就开始新一次加载，并把 `#stale` 重置为 `false`。这时旧的 `apply` 还没结束，它之后调用的 `ctx.effect()` 会通过检查、登记到新一次激活里，等于同一个插件同时跑着两份 `apply`。等旧加载结束再清理，`#effects` 里就是这次加载留下的全部记录，新的加载也只会在旧加载退场之后开始。

回到 `slow` 的例子：A 卸载时，`slow` 的 `deactivate()` 让这次加载过期，然后等它结束；第 10 毫秒 `delay` 返回，`ctx.effect()` 抛出 `CANCELLED`，`#finishAsync()` 发现编号已变，直接返回；`#release()` 清理并把 `slow` 放回 `waiting`。之后 provider B 就绪，runtime 再次通知 `slow`，它重新开始一次 `apply`，这次注册到 B 上。

### 同步失败也会走到这里

第 3 章的取舍表在本章仍然成立：同步 `apply` 抛错时，回滚全部同步则 `plugin()` 抛出原始错误；回滚含异步 disposer 则 `plugin()` 正常返回，fiber 在清理期间保持 `loading`，之后变为 `failed`，错误只记入 `runtime.errors`。下面第三个测试检查后一种情况。这种回滚发生在 `apply` 同步返回之前，`#run` 为空；它像第 3 章那样登记在 `#closing` 上。回滚期间调用 `dispose()`，走的是第 8 章“已有退出在进行”的分支：等回滚结束再 `#release('disposed')`，不经过 `#shutdown()`。

## 回到安装顺序

第 9 章只测了同步插件。有了异步加载，“谁先完成”也成了变量。最后一个测试把第 9 章的三个插件都改成异步的，每个插件先随机等待 0–4 毫秒再工作；6 种安装顺序各跑 4 轮，其中一半的轮次在随机时刻（多半仍在加载途中）卸载 `tools` 插件，再把同一个插件重新装上。所有运行在 `settle()` 之后都应该得到同样的观察结果。

随机数用固定种子生成，失败时可以重现。和第 9 章一样，这仍然只是一个例子，不是证明。

## 本章的组装

本章的改动都在已有片段内部：改写 `types/plugin`、`fiber/assert-effect`、`fiber/schedule`（连同 `#finishAsync()`）和 `fiber/shutdown`，给 `fiber/fields` 追加字段。骨架不变：

``` {.ts file=src/10-async.ts}
<<module>>
```

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/10-async.test.ts'
```

``` {.ts file=test/10-async.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context, type Plugin } from '../src/10-async.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

const delay = (ms: number) => new Promise<void>((resolve) => setTimeout(resolve, ms));

test('异步插件加载完成后进入 active', async () => {
  const tools = new ToolRegistry();
  const log: string[] = [];
  const slow = {
    inject: ['tools'],
    async apply(ctx: Context) {
      await delay(10);
      log.push('after await');
      ctx.effect(() => {
        const dispose = (ctx.get('tools') as ToolRegistry).register(runTestsTool);
        log.push('registered');
        return () => {
          log.push('unregistered');
          dispose();
        };
      });
    },
  };

  const app = install((ctx) => ctx.provide('tools', tools));
  const slowCtx = app.plugin(slow);
  assert.equal(slowCtx.state, 'loading');
  await app.settle();
  assert.equal(slowCtx.state, 'active');
  assert.deepEqual(tools.names(), ['run_tests']);
  assert.deepEqual(log, ['after await', 'registered']);
  await app.dispose();
  assert.deepEqual(log, ['after await', 'registered', 'unregistered']);
});

test('加载途中 provider 退出，旧加载不会完成注册，新 provider 就绪后重来', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const log: string[] = [];
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });

  const slow = {
    inject: ['tools'],
    async apply(ctx: Context) {
      log.push('start load');
      await gate;
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => {
        const dispose = registry.register(runTestsTool);
        log.push('registered');
        return () => {
          log.push('unregistered');
          dispose();
        };
      });
    },
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const slowCtx = app.plugin(slow);
  assert.equal(slowCtx.state, 'loading');

  const disposing = a.dispose();
  assert.equal(slowCtx.state, 'loading');
  releaseGate();
  await disposing;
  await app.settle();
  assert.equal(slowCtx.state, 'waiting');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), []);
  assert.equal(log.includes('registered'), false);

  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();
  assert.equal(slowCtx.state, 'active');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), ['run_tests']);
  assert.equal(log.filter((entry) => entry === 'registered').length, 1);
  assert.deepEqual(app.runtime.errors, []);
  await app.dispose();
});

test('同步 apply 抛错且回滚含异步 disposer 时，plugin() 不抛错，清理后停在 failed', async () => {
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });
  const app = install();
  const failingCtx = app.plugin((ctx) => {
    ctx.effect(() => async () => {
      await gate;
    });
    throw new Error('sync cleanup boom');
  });
  assert.equal(failingCtx.state, 'loading');

  releaseGate();
  await app.settle();
  assert.equal(failingCtx.state, 'failed');
  assert.equal(app.fiber.children.length, 0);
  assert.equal(app.runtime.fibers.size, 0);
  assert.equal(
    app.runtime.errors.filter(
      (error) => error instanceof Error && error.message === 'sync cleanup boom',
    ).length,
    1,
  );
  await app.dispose();
});

test('异步插件失败会回滚并停在 failed', async () => {
  const tools = new ToolRegistry();
  const failing = async (ctx: Context) => {
    await delay(5);
    ctx.effect(() => tools.register(runTestsTool));
    throw new Error('async boom');
  };

  const app = install();
  const failingCtx = app.plugin(failing);
  await app.settle();
  assert.equal(failingCtx.state, 'failed');
  assert.deepEqual(tools.names(), []);
  assert.equal(
    app.runtime.errors.some((error) => error instanceof Error && error.message === 'async boom'),
    true,
  );
  await app.dispose();
});

test('加载途中先卸载 A、紧接着装上 B，过期加载结束后只重新加载一次', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });
  let applies = 0;

  const slow = {
    inject: ['tools'],
    async apply(ctx: Context) {
      applies += 1;
      if (applies === 1) await gate;
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
    },
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const slowCtx = app.plugin(slow);
  const disposing = a.dispose();
  app.plugin((ctx) => ctx.provide('tools', registryB));
  releaseGate();
  await disposing;
  await app.settle();

  assert.equal(applies, 2);
  assert.equal(slowCtx.state, 'active');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), ['run_tests']);
  assert.deepEqual(app.runtime.errors, []);
  await app.dispose();
});

test('异步回滚期间被卸载的 fiber 保持 disposed，错误照样记录', async () => {
  for (const kind of ['sync apply', 'async apply'] as const) {
    let releaseGate!: () => void;
    const gate = new Promise<void>((resolve) => {
      releaseGate = resolve;
    });
    const app = install();
    const failingCtx = app.plugin((ctx) => {
      const register = () =>
        ctx.effect(() => async () => {
          await gate;
        });
      if (kind === 'sync apply') {
        register();
        throw new Error(kind);
      }
      return delay(1).then(() => {
        register();
        throw new Error(kind);
      });
    });
    await delay(5);

    const disposing = failingCtx.dispose();
    releaseGate();
    await disposing;
    await app.settle();

    assert.equal(failingCtx.state, 'disposed', kind);
    assert.equal(app.fiber.children.length, 0, kind);
    assert.equal(
      app.runtime.errors.some((error) => error instanceof Error && error.message === kind),
      true,
      kind,
    );
    await app.dispose();
  }
});

test('异步回滚期间依赖发生变化，失败的插件不会重新加载', async () => {
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });
  const app = install();
  const provider = (ctx: Context) => {
    ctx.provide('tools', new ToolRegistry());
  };
  const oldProvider = app.plugin(provider);
  let runs = 0;
  const failing = app.plugin({
    inject: ['tools'],
    async apply(ctx: Context) {
      runs++;
      ctx.effect(() => async () => {
        await gate;
      });
      await delay(1);
      throw new Error('async failure');
    },
  });
  await delay(5);
  assert.equal(failing.state, 'loading');

  const swapping = oldProvider.dispose();
  app.plugin(provider);
  releaseGate();
  await swapping;
  await app.settle();

  assert.equal(failing.state, 'failed');
  assert.equal(runs, 1);
  await app.dispose();
});

function permutations<T>(items: T[]): T[][] {
  if (items.length <= 1) return [items.slice()];
  const result: T[][] = [];
  for (let index = 0; index < items.length; index++) {
    const rest = items.slice(0, index).concat(items.slice(index + 1));
    for (const suffix of permutations(rest)) result.push([items[index], ...suffix]);
  }
  return result;
}

test('异步插件以任意顺序安装、以随机先后完成，稳定后的可观察状态相同', async () => {
  let seed = 20261228;
  const random = () => {
    seed = (seed * 1103515245 + 12345) % 2147483648;
    return seed / 2147483648;
  };
  const jitter = () => delay(Math.floor(random() * 5));
  const observations: unknown[] = [];

  for (let round = 0; round < 4; round++) {
    for (const order of permutations([0, 1, 2])) {
      const tools = new ToolRegistry();
      const plugins: Plugin[] = [
        {
          name: 'tools',
          async apply(ctx) {
            await jitter();
            ctx.effect(() => tools.register(runTestsTool));
            ctx.provide('tools', tools);
          },
        },
        {
          name: 'api',
          inject: ['tools'],
          async apply(ctx) {
            await jitter();
            ctx.provide('api', { tools: ctx.get('tools') });
          },
        },
        {
          name: 'list',
          inject: ['api'],
          async apply(ctx) {
            await jitter();
            const api = ctx.get('api') as { tools: ToolRegistry };
            ctx.effect(() => api.tools.register({ name: 'list_files', description: '列出文件' }));
          },
        },
      ];

      const app = install();
      const contexts = order.map((index) => app.plugin(plugins[index]));
      if (round % 2 === 1) {
        await jitter();
        await contexts[order.indexOf(0)].dispose();
        app.plugin(plugins[0]);
      }
      await app.settle();

      observations.push({
        tools: tools.names(),
        states: Object.fromEntries(app.fiber.children.map((fiber) => [fiber.name, fiber.state])),
        errors: app.runtime.errors.length,
      });
      await app.dispose();
    }
  }

  for (const entry of observations) {
    assert.deepEqual(entry, {
      tools: ['list_files', 'run_tests'],
      states: { tools: 'active', api: 'active', list: 'active' },
      errors: 0,
    });
  }
});
```

## 练习

1. 在 `slow.apply` 的 `await` 前后各打印一次日志，观察取消时两次打印都发生，但注册没有发生。
2. 让 `slow` 在 `await` 之后直接返回一个 disposer，而不调用 `ctx.effect()`。过期时 `#finishAsync()` 不会登记它，这个 disposer 会被执行吗？如果它对应的资源在 `apply` 里已经打开，会留下什么？
3. 删掉 `#shutdown()` 里对 `pending` 的等待，重新运行第二个测试和最后一个测试，解释失败的原因。
