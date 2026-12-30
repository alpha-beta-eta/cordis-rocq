# mini-cordis（六）：service 与依赖

前面的插件都是独立的。一个插件把 tool 注册到 `ToolRegistry`，这个 registry 是测试代码创建好再传给插件的。本章让插件把 registry 或者其他能力提供给别的插件使用。

## 提供与使用

`ctx.provide(name, value)` 把一个有名字的值放进共享环境，返回撤销它的 disposer。插件用 `inject: ['name']` 声明依赖，等依赖可用时才执行。

一个提供 `tools` 的插件：

```ts
const tools = new ToolRegistry();

const provider = (ctx: Context) => {
  ctx.provide('tools', tools);
};
```

一个使用它的插件：

```ts
const consumer = {
  inject: ['tools'],
  apply(ctx: Context) {
    const registry = ctx.get('tools') as ToolRegistry;
    ctx.effect(() => registry.register(runTestsTool));
  },
};
```

`tools` 是 service 的 key，`ctx.provide('tools', tools)` 把这个值绑定到 key 上。consumer 的 `inject: ['tools']` 不包含值本身，只声明“需要这个 key”；provider 提供该 key 对应的值。

## 依赖等待

安装 consumer 时，如果还没有 provider：

```ts
const app = install();
const consumerCtx = app.plugin(consumer);
consumerCtx.state; // 'waiting'
```

consumer 的 `apply` 没有执行，工具表是空的。等 `app.plugin(provider)` 把 `tools` 放进环境后，runtime 通知依赖 `tools` 的 fiber，consumer 随即进入 `loading` 并执行一次 `apply`：

```ts
app.plugin(provider);
await app.settle();
consumerCtx.state; // 'active'
tools.names(); // [ 'run_tests' ]
```

反过来先装 provider 再装 consumer，consumer 安装时依赖已经齐了，直接激活。

## 类型与 service 表

插件类型多了可选的 `inject`，生命周期多了 `waiting`。下面的定义改写第 2 章的插件类型：

``` {.ts #types/plugin .redefine}
export type PluginResult = EffectResult;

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
```

`Runtime` 在第 2 章的基础上增加一张 service 表。每个 service 记录 key、值和提供它的 fiber：

``` {.ts #types/service}
interface ServiceRecord {
  key: string;
  value: unknown;
  owner: Fiber;
}
```

``` {.ts #runtime/members .append}
  readonly services = new Map<string, ServiceRecord>();

  notify(key: string): void | Promise<void> {
    let task: Promise<void> | undefined;
    for (const fiber of [...this.fibers]) {
      if (fiber.state === 'disposed' || !fiber.deps.includes(key)) continue;
      let result: void | Promise<void>;
      try {
        result = fiber.onServiceChange();
      } catch (error) {
        fiber.recordError(error);
        continue;
      }
      if (isThenable(result)) {
        const safe = Promise.resolve(result).catch((error) => {
          fiber.recordError(error);
        });
        task = task ? task.then(() => safe) : safe;
      }
    }
    return task;
  }

  removeService(record: ServiceRecord): void | Promise<void> {
    if (this.services.get(record.key) !== record) return;
    this.services.delete(record.key);
    return this.notify(record.key);
  }
```

`notify(key)` 找出所有声明依赖 `key` 的 fiber，调用它们的 `onServiceChange()`（本章末尾给出最简单的版本，第 7 章补全）。某个 fiber 的反应出错只记在它自己身上，不影响通知其他 fiber；返回的 Promise 在所有异步反应结束后完成。第 2 章的 `runtime.fibers` 在这里第一次派上用场。

`Fiber` 增加两个字段。`deps` 是插件声明的依赖；`committed` 记录本次激活时实际拿到的 service：第 7 章用它判断 provider 是否换过，第 8 章用它让清理函数读到原来的实例：

``` {.ts #fiber/fields .append}
  readonly deps: string[];
  committed = new Map<string, ServiceRecord>();
```

构造函数比第 2 章多读一个 `inject`，子 fiber 一开始处于 `waiting`，由 `schedule()` 决定能否加载：

``` {.ts #fiber/constructor .redefine}
  constructor(runtime: Runtime, parent: Fiber | null, plugin: Plugin | null) {
    this.runtime = runtime;
    this.parent = parent;
    this.apply = plugin && (typeof plugin === 'function' ? plugin : plugin.apply);
    this.name = plugin ? plugin.name || 'anonymous' : 'root';
    this.deps = [...(plugin?.inject ?? [])];
    this.id = runtime.nextContextId();
    this.ctx = new Context(runtime, this);
    this.state = parent ? 'waiting' : 'active';
    if (parent) runtime.fibers.add(this);
  }
```

`schedule()` 在依赖不齐时停在 `waiting`；依赖齐了，先把当前的 service 记进 `committed`，再执行插件：

``` {.ts #fiber/schedule .redefine}
  schedule(): void | Promise<void> {
    if (this.state === 'disposed') return;
    if (!this.#depsReady()) {
      this.state = 'waiting';
      return;
    }
    this.state = 'loading';
    this.committed = new Map(this.deps.map((key) => [key, this.runtime.services.get(key)!]));
    try {
      this.#adoptResult(this.apply!(this.ctx));
    } catch (error) {
      return this.#failSync(error);
    }
    this.state = 'active';
  }

  #depsReady(): boolean {
    return this.deps.every((key) => this.runtime.services.has(key));
  }
```

每次 `ctx.provide()` 都作为一个 effect 执行：登记 service，通知依赖它的 fiber；disposer 撤走 service 并再通知一次。撤走时的这次通知在本章还不会引起任何变化，第 7 章才让已激活的 fiber 对它作出反应：

``` {.ts #fiber/provide}
  provide(key: string, value: unknown): Disposer {
    return this.effect(() => {
      if (this.runtime.services.has(key)) {
        throw new Error(`service "${key}" is already provided`);
      }
      const record: ServiceRecord = { key, value, owner: this };
      this.runtime.services.set(key, record);
      this.runtime.track(this.runtime.notify(key));
      return () => this.runtime.removeService(record);
    }, `provide(${key})`);
  }
```

如果 key 已经被占用，`provide` 在 effect 里抛错；当前插件还在加载阶段，第 3 章的回滚会撤掉它已经做的事。

`ctx.get(key)` 优先读 `committed` 里登记的那份实例；没有声明依赖的 key 读取当前环境。第 8 章会用到第一种情况，第 12 章会看第二种情况的问题：

``` {.ts #fiber/get}
  get(key: string): unknown {
    const committed = this.committed.get(key);
    if (committed) return committed.value;
    return this.runtime.services.get(key)?.value;
  }
```

`Context` 增加两个转发：

``` {.ts #context/members .append}
  provide(key: string, value: unknown): Disposer {
    return this.fiber.provide(key, value);
  }

  get(key: string): unknown {
    return this.fiber.get(key);
  }
```

最后是 `notify()` 调用的 `onServiceChange()`。本章只处理一种情况：在 `waiting` 的 fiber 发现依赖齐了，就重新 `schedule()`。已经激活的 fiber 对 provider 的变化还没有反应，第 7 章再补上：

``` {.ts #fiber/service-change}
  onServiceChange(): void | Promise<void> {
    if (this.state === 'waiting' && this.#depsReady()) return this.schedule();
  }
```

## 完整的 `src/06-service.ts`

把 `ServiceRecord` 和新的 `Fiber` 方法合进运行时，得到 `src/06-service.ts`：

``` {.ts #types .append}
<<types/service>>
```

``` {.ts #fiber/members .append}
<<fiber/provide>>

<<fiber/get>>

<<fiber/service-change>>
```

``` {.ts file=src/06-service.ts}
<<module>>
```

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/06-service.test.ts'
```

``` {.ts file=test/06-service.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/06-service.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('依赖缺失时插件等待，provider 就绪后自动加载', async () => {
  const tools = new ToolRegistry();
  const log: string[] = [];

  const provider = (ctx: Context) => {
    log.push('provider up');
    ctx.provide('tools', tools);
    ctx.effect(() => () => {
      log.push('provider down');
    });
  };
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      log.push('consumer up');
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
      ctx.effect(() => () => {
        log.push('consumer down');
      });
    },
  };

  const app = install();
  const consumerCtx = app.plugin(consumer);
  assert.equal(consumerCtx.state, 'waiting');
  assert.deepEqual(tools.names(), []);

  app.plugin(provider);
  await app.settle();
  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(tools.names(), ['run_tests']);
  assert.deepEqual(log, ['provider up', 'consumer up']);
  await app.dispose();
});

test('provider 先加载时 consumer 直接激活', async () => {
  const tools = new ToolRegistry();
  const app = install((ctx) => ctx.provide('tools', tools), {
    inject: ['tools'],
    apply(ctx) {
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
    },
  });
  await app.settle();
  assert.deepEqual(tools.names(), ['run_tests']);
  await app.dispose();
});

test('同名 service 不能同时由两个 provider 提供', async () => {
  const first = new ToolRegistry();
  const second = new ToolRegistry();
  const app = install((ctx) => ctx.provide('tools', first));

  assert.throws(() => app.plugin((ctx) => ctx.provide('tools', second)), /already provided/);
  assert.equal(app.fiber.children.length, 1);
  assert.equal(app.runtime.fibers.size, 1);
  await app.dispose();
});
```

## 练习

1. 先装 consumer，再装一个在 `provide('tools', …)` 之后抛错的 provider。观察 consumer 经历了哪些状态、回滚结束后停在哪里、工具表里还剩什么；说明为什么本章的 `onServiceChange()` 不会让它回到 `waiting`。学完第 7 章后再用 `src/07-provider-swap.ts` 跑一遍对比。
2. 给 consumer 增加第二个依赖（例如 `config`），只提供一个 service 时观察 `waiting`，补齐两个后再观察激活。
