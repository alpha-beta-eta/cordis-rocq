# mini-cordis（六）：service 与依赖

前几个章节中，讨论的 plugin 都是独立的，一个 plugin 把 tool 注册到 `ToolRegistry`，这个 registry 是测试代码创建好再传给 plugin 的。而代码组织与复用的需求，要求 plugin 能够把自己的能力提供给别的 plugin 使用，从而就需要在 plugin 之间建立依赖。

Cordis 把这种由 plugin 提供、其他 plugin 可以依赖的能力叫作 *service*。这里的 service 不是操作系统服务，也不是后台进程，只是共享环境里一个有名字的值，plugin 提供一个名字和对应的值，其他 plugin 通过名字声明依赖。一个 plugin 提供 service，另一个 plugin 声明自己需要它，并在它就绪时才启动。这么描述确实和 systemd 挺像的，应当可以触类旁通。

## 提供与使用

`ctx.provide(name, value)` 把一个有名字的值放进共享环境，返回撤销它的 disposer。plugin 用 `inject: ['name']` 声明依赖，当依赖可用时才该 plugin 执行。

一个提供 `tools` 的 plugin：

```ts
const tools = new ToolRegistry();

const provider = (ctx: Context) => {
  ctx.provide('tools', tools);
};
```

一个使用它的 plugin：

```ts
const consumer = {
  inject: ['tools'],
  apply(ctx: Context) {
    const registry = ctx.get('tools') as ToolRegistry;
    ctx.effect(() => registry.register(runTestsTool));
  },
};
```

`tools` 是 service 的 key，`ctx.provide('tools', tools)` 把这个值绑定到 key 上。consumer 的 `inject: ['tools']` 只是声明“需要这个 key 所对应的 service”；provider 会根据 key 提供对应的值。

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

反过来先装 provider 再装 consumer，consumer 安装时依赖已经到位，无需等待便可直接激活。

## 类型与 service 表

为了支持这个能力，需要扩展 plugin 类型，需要可选的 `inject`，还需要一种新的生命周期状态 `waiting`。下面的定义改写第 2 章的 plugin 类型：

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
// export class Runtime {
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
// }
```

`notify(key)` 找出所有声明依赖 `key` 的 fiber，调用它们的 `onServiceChange()`（本章末尾会给出一个最简单的版本）。某个 fiber 的 `onServiceChange()` 如果同步报错或返回的 Promise 失败，那么这个 fiber 出错了，其他 fiber 的通知不会因此被打断；`notify()` 返回的 Promise 在所有异步反应结束后完成。第 2 章的 `runtime.fibers` 在这里第一次派上用场。

`Fiber` 增加两个字段。`deps` 是 plugin 声明的依赖；`committed` 记录本次激活时实际拿到的 service。

``` {.ts #fiber/fields .append}
// export class Fiber {
  readonly deps: string[];
  committed = new Map<string, ServiceRecord>();
// }
```

构造函数比第 2 章多读一个 `inject`，子 fiber 一开始处于 `waiting`，会由 `schedule()` 决定能否加载：

``` {.ts #fiber/constructor .redefine}
// export class Fiber {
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
// }
```

`schedule()` 在依赖不齐时停在 `waiting`；依赖齐全时，会先把当前的 service 记进 `committed`，再执行 plugin：

``` {.ts #fiber/schedule .redefine}
// export class Fiber {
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
// }
```

每一次 `ctx.provide()` 都作为一个 effect 执行，注册 service，通知依赖它的 fiber；disposer 撤销 service 并再通知一次。撤销时的这个通知暂时不会引起任何变化。

``` {.ts #fiber/provide}
// export class Fiber {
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
// }
```

如果 key 已经被占用，`provide` 在 effect 里报错，那么当前 plugin 还在加载阶段，接着 mini-cordis 回滚机制会撤销它已经做的事。

另外，`ctx.get(key)` 优先读 `committed` 里注册的实例，没有声明依赖的 key 会读取当前环境。

``` {.ts #fiber/get}
// export class Fiber {
  get(key: string): unknown {
    const committed = this.committed.get(key);
    if (committed) return committed.value;
    return this.runtime.services.get(key)?.value;
  }
// }
```

`Context` 增加两个转发：

``` {.ts #context/members .append}
// export class Context {
  provide(key: string, value: unknown): Disposer {
    return this.fiber.provide(key, value);
  }

  get(key: string): unknown {
    return this.fiber.get(key);
  }
// }
```

最后是 `notify()` 调用的 `onServiceChange()`，这里先只处理一种情况，在 `waiting` 的 fiber 发现依赖齐了，就重新 `schedule()`。

``` {.ts #fiber/service-change}
// export class Fiber {
  onServiceChange(): void | Promise<void> {
    if (this.state === 'waiting' && this.#depsReady()) return this.schedule();
  }
// }
```

## 完整的 `src/06-service.ts`

把 `ServiceRecord` 和新的 `Fiber` 方法合进 runtime，得到 `src/06-service.ts`；完整代码见附录“完整源码”。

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
node --test test/06-service.test.ts
```


## 练习

1. 先装 consumer，再装一个在 `provide('tools', …)` 之后报错的 provider。观察 consumer 经历了哪些状态、回滚结束后停在哪里、工具表里还剩什么；说明为什么这个版本的 `onServiceChange()` 不会让它回到 `waiting`。学完第 7 章后再用 `src/07-provider-swap.ts` 跑一遍对比。
2. 给 consumer 增加第二个依赖（例如 `config`），只提供一个 service 时观察 `waiting`，补齐两个后再观察激活。
