# mini-cordis（二）：撤销的顺序

上一章的成果是一套以注册与撤销 plugin 的 Context，但遗留了两个问题需要解决，本章来解决第一个：正确地撤销。撤销过程如果按注册顺序执行，有可能会出现出预料外的问题。下面给出例子来说明这个问题。

## 连接的建立与订阅

一个连接建立后，plugin 可以通过向连接发送消息来订阅主题；同时，退订也需要通过连接发送消息，所以退订必须在连接关闭前完成。`Connection` 的 `connect()` 返回关闭连接的 disposer，`subscribe(topic)` 返回退订的 disposer：

``` {.ts file=scenarios/connection.ts}
import type { Disposer } from '../src/02-order.ts';

export class Connection {
  #connected = false;
  log: string[] = [];

  connect(): Disposer {
    if (this.#connected) throw new Error('connection is already open');
    this.#connected = true;
    this.log.push('connect');
    return () => {
      this.#connected = false;
      this.log.push('close');
    };
  }

  subscribe(topic: string): Disposer {
    if (topic === '') throw new Error('topic is required');
    this.#send(`subscribe ${topic}`);
    return () => this.#send(`unsubscribe ${topic}`);
  }

  #send(message: string): void {
    if (!this.#connected) throw new Error('connection is closed');
    this.log.push(message);
  }

  get connected(): boolean {
    return this.#connected;
  }
}
```

plugin 按顺序注册：

```ts
install((ctx) => {
  ctx.effect(() => connection.connect());
  ctx.effect(() => connection.subscribe('tests'));
});
```

按注册顺序清理时，`dispose()` 先关闭连接，再执行退订；而退订要往已经关闭的连接上发送消息，因此 `#send()` 会报错，所以错误顺序会直接让 `dispose()` 失败。显然先退订再关闭连接才是正确的。

直觉地理解，后面的 effect 往往建立在前面 effect 创建的资源之上。先撤销前面的 effect，有可能会把后面清理需要的资源提前释放。

## 清理顺序的倒置

同一个 plugin 内部的 effect 有明确的注册顺序，所以把撤销顺序反过来即可：

``` {.ts #fiber/teardown}
// export class Fiber {
  #teardown(): void | Promise<void> {
    const effects = this.#effects.splice(0).reverse();
    return chainTasks(effects.map((record) => () => this.#runRecord(record)));
  }
// }
```

`splice(0)` 取出所有记录，`.reverse()` 反转顺序，`chainTasks` 按数组顺序执行：同步 disposer 当场执行，异步 disposer 等待完成再继续执行；某个 disposer 报错时，记录该错误，执行完剩下的再抛出第一个错误。这和第 1 章 `dispose()` 的错误处理相同。

``` {.ts #runtime/helpers}
function isThenable(value: unknown): value is PromiseLike<unknown> {
  return value != null && typeof (value as { then?: unknown }).then === 'function';
}

function isIterator(value: unknown): value is Iterator<Disposer, unknown, unknown> {
  return value != null && typeof (value as { next?: unknown }).next === 'function';
}

function chainTasks(tasks: Array<() => void | Promise<void>>): void | Promise<void> {
  let index = 0;
  let failed = false;
  let firstError: unknown;

  const record = (error: unknown) => {
    if (!failed) {
      failed = true;
      firstError = error;
    }
  };

  const run = (): void | Promise<void> => {
    while (index < tasks.length) {
      let result: void | Promise<void>;
      try {
        result = tasks[index++]();
      } catch (error) {
        record(error);
        continue;
      }
      if (isThenable(result)) {
        return Promise.resolve(result).then(run, (error) => {
          record(error);
          return run();
        });
      }
    }
    if (failed) throw firstError;
  };

  return run();
}

function andThen(
  value: void | Promise<void>,
  next: () => void | Promise<void>,
): void | Promise<void> {
  return isThenable(value) ? Promise.resolve(value).then(next) : next();
}

function andFinally(run: () => void | Promise<void>, after: () => void): void | Promise<void> {
  let result: void | Promise<void>;
  try {
    result = run();
  } catch (error) {
    after();
    throw error;
  }
  if (isThenable(result)) {
    return Promise.resolve(result).then(after, (error) => {
      after();
      throw error;
    });
  }
  after();
}

interface EffectRecord {
  dispose: Disposer;
  done: boolean;
  label: string;
}
```

这里有很多代码，但大部分都是不言自明的，与前述的行为并无二致。

值得说明的是，`EffectRecord` 比第 1 章多了一个 `label`，只是为每条记录起个名字，方便调试时查看（子 plugin 记作 `'plugin'`，plugin 直接返回的 disposer 记作 `'plugin result'`）；runtime 本身并不关心。

为了 API 方便使用，runtime 遵守了一个约定：同步的过程同步完成，只有真的遇到 Promise 时才返回 Promise。`andThen(value, next)` 在 `value` 完成后执行 `next`；`andFinally(run, after)` 无论 `run` 成功还是失败都执行 `after`。两者都在同步时保持同步。

## 从一个 context 到一棵 fiber 树

第 1 章的 `Context` 独立维护 effect，一次只能装一个 plugin。真实的应用会装很多 plugin，plugin 里还可能再装子 plugin。runtime 的职责因此自然地拆成三个对象：

- `Runtime`：整个应用共享的状态，包括存活的 fiber、错误列表、编号计数器，以及等待异步任务的 `track()`/`settle()`；
- `Fiber`：一个 plugin 实例的生命周期，保存状态、effect 列表和子 fiber；
- `Context`：plugin 拿到的 `ctx`，把调用转发给所在的 fiber。

公共类型如下。此处重新定义了 `Plugin`，可以是函数，也可以是带 `apply` 方法的对象：

``` {.ts #types/effect}
export type Disposer = () => void | Promise<void>;

export type EffectResult = void | Disposer | Iterator<Disposer, unknown, unknown>;
```

``` {.ts #types/plugin}
export type PluginResult = EffectResult;

export interface PluginObject {
  name?: string;
  apply: (ctx: Context) => PluginResult;
}

export type PluginFunction = (ctx: Context) => PluginResult;

export type Plugin = PluginFunction | PluginObject;

export type FiberState = 'loading' | 'active' | 'failed' | 'disposed';
```

`EffectResult` 是 `ctx.effect()` 回调返回的类型：空值、disposer，或者一个 generator（后面会介绍）。`FiberState` 是 plugin 的生命周期：`loading` 正在执行 `apply`，`active` 已装好，`failed` 初始化失败，`disposed` 已卸载。

本系列所需的 `Runtime` 基本在此处就完成了，后续只有很小的增强：

``` {.ts #runtime/members}
// export class Runtime {
  readonly fibers = new Set<Fiber>();
  readonly errors: unknown[] = [];
  #pending = new Set<Promise<unknown>>();
  #nextContextId = 1;

  nextContextId(): number {
    return this.#nextContextId++;
  }

  track<T extends void | Promise<void>>(task: T): T {
    if (!isThenable(task)) return task;
    const safe = Promise.resolve(task).then(
      () => {},
      (error) => {
        this.errors.push(error);
      },
    );
    this.#pending.add(safe);
    void safe.finally(() => this.#pending.delete(safe));
    return task;
  }

  async settle(): Promise<void> {
    while (this.#pending.size) {
      await Promise.allSettled([...this.#pending]);
    }
  }
// }
```

`track(task)` 注册一个后台进行的异步任务，失败时把错误写入 `errors`；`settle()` 等待所有注册过的任务都结束。

`Fiber` 的字段：

``` {.ts #fiber/fields}
// export class Fiber {
  readonly id: number;
  readonly ctx: Context;
  readonly runtime: Runtime;
  readonly parent: Fiber | null;
  readonly children: Fiber[] = [];
  readonly apply: ((ctx: Context) => PluginResult) | null;
  readonly name: string;
  state: FiberState;
  error: unknown;
  #effects: EffectRecord[] = [];
  #closing: Promise<void> | null = null;
// }
```

``` {.ts #fiber/constructor}
// export class Fiber {
  constructor(runtime: Runtime, parent: Fiber | null, plugin: Plugin | null) {
    this.runtime = runtime;
    this.parent = parent;
    this.apply = plugin && (typeof plugin === 'function' ? plugin : plugin.apply);
    this.name = plugin ? plugin.name || 'anonymous' : 'root';
    this.id = runtime.nextContextId();
    this.ctx = new Context(runtime, this);
    this.state = parent ? 'loading' : 'active';
    if (parent) runtime.fibers.add(this);
  }
// }
```

没有 `parent` 的是根 fiber，它不运行 plugin，只作为其他 plugin 的容器，创建时即是 `active`。

`effect()` 和第 1 章有两处不同。第一，它先往列表里放一条占位记录，再执行回调，这样记录的位置对应 effect **开始的时刻**，在回调内部再注册的 effect 排在它后面，因此内部注册的 effect 卸载时先被撤销。回调的返回值由 `#fillRecord()` 写入记录；回调报错时删除占位记录。第二，返回的 disposer 交给 `track()`，这样哪怕异步清理失败也不会抛弃错误。第 1 章的 `#run()` 在这里作为 Fiber 的方法，名为 `#runRecord()`：

``` {.ts #fiber/effect}
// export class Fiber {
  #runRecord(record: EffectRecord): void | Promise<void> {
    if (record.done) return;
    record.done = true;
    return record.dispose();
  }

  effect(execute: () => EffectResult, label = 'anonymous'): Disposer {
    this.#assertCanEffect();
    const record: EffectRecord = { dispose: () => {}, done: false, label };
    this.#effects.push(record);
    try {
      this.#fillRecord(record, execute());
    } catch (error) {
      this.#effects.splice(this.#effects.indexOf(record), 1);
      record.done = true;
      throw error;
    }
    return () => this.runtime.track(this.#runRecord(record));
  }
// }
```

``` {.ts #fiber/assert-effect}
// export class Fiber {
  #assertCanEffect(): void {
    if (this.state === 'disposed') throw new Error('context is already disposed');
    if (this.state !== 'loading' && this.state !== 'active') {
      throw new Error('cannot create effect on inactive context');
    }
  }
// }
```

### 子 plugin 也是一条 effect

在当前 fiber 下还可以创建一个子 fiber。装一个子 plugin 依然可以被看作一次可撤销的修改，所以它也可以用 `effect()` 注册，disposer 就是卸载该子 fiber：

``` {.ts #fiber/spawn}
// export class Fiber {
  spawn(plugin: Plugin): Context {
    let child!: Fiber;
    this.effect(() => {
      child = new Fiber(this.runtime, this, plugin);
      this.children.push(child);
      this.runtime.track(child.schedule());
      return () => child.dispose();
    }, 'plugin');
    return child.ctx;
  }

  #detach(): void {
    this.runtime.fibers.delete(this);
    if (!this.parent) return;
    const index = this.parent.children.indexOf(this);
    if (index >= 0) this.parent.children.splice(index, 1);
  }
// }
```

`Fiber.spawn(plugin)` 就是这样做的：它用 `this.effect()` 注册子 fiber。子 plugin 和一般的 effect 在同一张表里，按同一个逆序撤销：

```text
+==============================================+   +-----------------------------+
|| parent                                     ||   | child                       |
+==============================================+   +-----------------------------+
|| register                                   ||   |                             |
||   1. open connection                       ||   |                             |
||   2. spawn child  -------------------------||-->| register                    |
||   3. subscribe events                      ||   |   a. open file              |
||                                            ||   |   b. add listener           |
|| dispose (last registered first)            ||   |                             |
||   3. unsubscribe events                    ||   |                             |
||   2. dispose child ------------------------||-->| dispose (newest first)      |
||   1. close connection                      ||   |   b. remove listener        |
||                                            ||   |   a. close file             |
+==============================================+   +-----------------------------+
```

子 plugin 有自己的 effect 列表，但它整个由父列表里的 spawn child 触发卸载；所以父 plugin 更早建立的资源可以被它使用，父 plugin 后建立的资源也可以依赖它。

`children` 只是父 fiber 查看子 fiber 的列表；fiber 卸载或失败时，`#detach()` 把它从父列表和 `runtime.fibers` 里移除。子 plugin 如果被单独卸载，父列表里的记录还在，所以父 fiber 卸载时会再调用一次 `child.dispose()`，而已经 `disposed` 的 fiber 会直接返回，因此不会重复清理。

`schedule()` 负责执行 plugin：把状态设为 `loading`，调用 `apply()`，成功后进入 `active`，报错时交给 `#failSync()`：

``` {.ts #fiber/schedule}
// export class Fiber {
  schedule(): void | Promise<void> {
    this.state = 'loading';
    try {
      this.#adoptResult(this.apply!(this.ctx));
    } catch (error) {
      return this.#failSync(error);
    }
    this.state = 'active';
  }
// }
```

plugin 可以像第 1 章那样直接返回 disposer，也可以返回 generator；两种返回值都由 `#adoptResult()` 注册成一条 effect：

``` {.ts #fiber/adopt}
// export class Fiber {
  #adoptResult(value: unknown): void {
    if (typeof value === 'function' || isIterator(value)) {
      this.effect(() => value as EffectResult, 'plugin result');
    }
  }
// }
```

此时 `#failSync()` 还很简单：把 fiber 标成 `failed`，把错误记进 `runtime.errors`（同一个错误对象只记一次），把 fiber 从树上移除，再把错误报给调用方。已经注册的 effect 原样留着。如果读者足够敏锐，应当会发现这里有一点问题，第 3 章会看到。

``` {.ts #fiber/fail-sync}
// export class Fiber {
  recordError(error: unknown): void {
    this.error = error;
    if (!this.runtime.errors.includes(error)) this.runtime.errors.push(error);
  }

  #failSync(error: unknown): void | Promise<void> {
    this.state = 'failed';
    this.recordError(error);
    this.#detach();
    throw error;
  }
// }
```

卸载先把状态设成 `disposed`，使清理期间新注册的 effect 被拒绝，然后 `teardown`，无论成功与否都把 fiber 从树上移除：

``` {.ts #fiber/exit}
// export class Fiber {
  dispose(): void | Promise<void> {
    if (this.state === 'disposed') return this.#closing ?? undefined;
    this.state = 'disposed';
    return this.#trackClosing(
      andFinally(
        () => this.#teardown(),
        () => this.#detach(),
      ),
    );
  }
// }
```

第一次 `dispose()` 把异步清理记在 `#closing` 上；清理还在进行时再次调用 `dispose()`，会进入开头 `state === 'disposed'` 的分支，返回同一个 Promise，让后来的调用也能等到清理结束。清理完成后 `#closing` 被清空，之后再调用就直接返回。

清理含异步 disposer 时，退出要过一段时间才结束。runtime 对调用方最重要的保证是 **`await ctx.dispose()` 返回时，这个 plugin 的清理已经全部完成**。为此 fiber 用 `#closing` 记住正在进行的异步退出：

``` {.ts #fiber/closing}
// export class Fiber {
  #trackClosing(task: void | Promise<void>): void | Promise<void> {
    if (!isThenable(task)) return task;
    const closing: Promise<void> = Promise.resolve(task).finally(() => {
      if (this.#closing === closing) this.#closing = null;
    });
    this.#closing = closing;
    return closing;
  }
// }
```

`Context` 只做转发。`install(...plugins)` 创建根 context，再把 plugin 依次装载：

``` {.ts #context/members}
// export class Context {
  readonly id: number;
  readonly runtime: Runtime;
  readonly fiber: Fiber;

  constructor(runtime?: Runtime, fiber?: Fiber) {
    this.runtime = runtime ?? new Runtime();
    this.fiber = fiber ?? new Fiber(this.runtime, null, null);
    this.id = this.fiber.id;
  }

  get state(): FiberState {
    return this.fiber.state;
  }

  get disposed(): boolean {
    return this.fiber.state === 'disposed';
  }

  effect(execute: () => EffectResult, label?: string): Disposer {
    return this.fiber.effect(execute, label);
  }

  plugin(plugin: Plugin): Context {
    return this.fiber.spawn(plugin);
  }

  dispose(): void | Promise<void> {
    return this.fiber.dispose();
  }

  settle(): Promise<void> {
    return this.runtime.settle();
  }
// }
```

``` {.ts #runtime/install}
export function install(...plugins: Plugin[]): Context {
  const root = new Context();
  for (const plugin of plugins) root.plugin(plugin);
  return root;
}
```

```text
+===============================================================+
|| Runtime                                                     ||
||  fibers: all live fibers; errors; pending; next id          ||
+===============================================================+
          | owns *
          v
+==============================+  1:1  +------------------------+
|| Fiber                      ||<=====>| Context                |
||  runtime, parent, ctx      ||       |  id, fiber             |
||  state, effects[], children||       |  effect/plugin/dispose |
+==============================+       +------------------------+
     | owns *
     v
+------------------------------+
| Effect                       |
|  dispose, done, label        |
+------------------------------+
```

## generator effect 的顺序

前文提到，`ctx.effect()` 还可以接收一个 generator 函数。generator 函数调用后不会一次执行完，而是每次 `next()` 执行到下一个 `yield` 暂停，并返回 yield 的值；再次 `next()` 从暂停处继续。generator 每 `yield` 一个 disposer，runtime 就把这个 disposer 写入这次 effect 自己的列表：

```ts
ctx.effect(function* () {
  const connection = new Connection();
  yield connection.connect();
  yield connection.subscribe('tests');
});
```

这次 effect 内部的 disposer 同样按 yield 的逆序执行。`effect()` 里调用的 `#fillRecord()` 负责把返回值填进记录，返回函数就直接当作 disposer；返回 iterator 就一直执行到结束，收集每个 yield 出来的 disposer，整条记录的 disposer 依旧按逆序执行它们：

``` {.ts #fiber/fill-record}
// export class Fiber {
  #fillRecord(record: EffectRecord, value: EffectResult): void {
    if (value == null) return;
    if (typeof value === 'function') {
      record.dispose = value;
      return;
    }
    if (!isIterator(value)) return;
    const disposers: Disposer[] = [];
    for (let step = value.next(); !step.done; step = value.next()) disposers.push(step.value);
    record.dispose = () =>
      chainTasks(
        disposers
          .slice()
          .reverse()
          .map((disposer) => () => disposer()),
      );
  }
// }
```

generator 真正的用处在初始化失败时才显现，第 3 章会改写 `#fillRecord()`，让 generator 中途报错时也撤销已经 yield 的步骤。

## 完整的 `src/02-order.ts`

将上述几节的定义合在一起，得到了 `src/02-order.ts`：类型、辅助函数，`Runtime`、`Fiber`、`Context` 三个类，另有末尾的 `install()`。完整代码见附录：完整源码。

``` {.ts #types}
<<types/effect>>

<<types/plugin>>
```

``` {.ts #fiber/members}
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

<<fiber/exit>>

<<fiber/closing>>
```

``` {.ts #module}
<<types>>

<<runtime/helpers>>

export class Runtime {
<<runtime/members>>
}

export class Fiber {
<<fiber/members>>
}

export class Context {
<<context/members>>
}

<<runtime/install>>
```

``` {.ts file=src/02-order.ts}
<<module>>
```


## 测试

测试覆盖四种情况：

1. 同一个 plugin 的两个 effect：安装时先注册的在前面，卸载时反过来，后注册的 `second` 先清理，再清理 `first`。
2. 连接与订阅：卸载时先发退订消息、再关闭连接；测试还验证了反过来先关闭连接再退订会报错。
3. 子 plugin：父 plugin 依次注册连接、子 plugin、订阅，卸载时按订阅 → 子 plugin → 连接清理，子 plugin 的 effect 和父 plugin 排在同一个逆序里。
4. generator effect：generator 每次 `yield` 出来的 disposer 也按逆序执行，先退订再关闭。

```sh
node --test test/02-order.test.ts
```


## 练习

1. 让 `Connection.subscribe()` 的 disposer 在连接关闭后静默成功（不发送 `unsubscribe`），再说明为什么这个例子就不再能真正检验清理顺序。
2. 把 `spawn()` 改成不经过 `effect()`，只放进 `children`，并让 `#teardown()` 先清理全部 children、再清理 effects。构造一个“父 plugin 在子 plugin 之后注册的 effect，清理时需要子 plugin 的资源”的反例。
