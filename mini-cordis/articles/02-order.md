# mini-cordis（二）：撤销的顺序

清理动作如果按登记顺序执行，会出问题。本章用 runner 的例子说明原因，把撤销顺序改成逆序，并把运行时拆成 `Runtime`、`Fiber`、`Context` 三个对象。

运行时代码仍以命名片段的形式给出：代码块开头的 `{.ts #fiber/teardown}` 表示这段代码名叫 `fiber/teardown`。片段按讲解顺序出现，最后再拼成 `src/02-order.ts`。

## runner 的启动与事件订阅

`scenarios/test-runner.ts` 里的 `TestRunner` 可以启动，也可以注册测试结束时的回调。`start()` 和 `onTestFinished()` 都返回 disposer：

``` {.ts file=scenarios/test-runner.ts}
import type { Disposer } from '../src/02-order.ts';

export interface TestResult {
  name: string;
  passed: boolean;
}

export class TestRunner {
  #running = false;
  #listeners = new Set<(result: TestResult) => void>();
  log: string[] = [];

  start(): Disposer {
    this.#running = true;
    this.log.push('start');
    return () => {
      this.#running = false;
      this.log.push('close');
    };
  }

  onTestFinished(listener: (result: TestResult) => void): Disposer {
    this.#listeners.add(listener);
    this.log.push('subscribe');
    return () => {
      this.#listeners.delete(listener);
      this.log.push('unsubscribe');
    };
  }

  finish(result: TestResult): void {
    for (const listener of this.#listeners) listener(result);
  }

  get running(): boolean {
    return this.#running;
  }
}
```

插件按这个顺序登记两件事：

```ts
install((ctx) => {
  ctx.effect(() => runner.start());
  ctx.effect(() => runner.onTestFinished(handleResult));
});
```

按登记顺序清理时，`dispose()` 先关掉 runner，再取消订阅。如果订阅的回调在 runner 关闭后仍可能被触发，或者取消订阅本身需要访问还活着的 runner，这个顺序就错了。

后面的 effect 往往建立在前面 effect 创建的资源之上。先撤销前面的 effect，会把后面清理需要的东西提前拆掉。

## 清理顺序的倒置

同一个插件内部的 effect 有明确的登记顺序，所以把撤销顺序反过来即可：

``` {.ts #fiber/teardown}
  #teardown(): void | Promise<void> {
    const effects = this.#effects.splice(0).reverse();
    return chainTasks(effects.map((record) => () => this.#runRecord(record)));
  }
```

`splice(0)` 取走所有记录，`.reverse()` 把它们倒过来，`chainTasks` 按数组顺序执行：同步 disposer 当场执行，遇到返回 Promise 的就等它完成再执行下一个；某个 disposer 抛错时，记下第一个错误，执行完剩下的再抛出。这和第 1 章 `dispose()` 的错误处理相同，只是抽成了一个函数，并且不必在全部同步时也返回 Promise。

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

`EffectRecord` 比第 1 章多了一个 `label`，只是给每条记录起个名字，方便调试时查看（子插件记作 `'plugin'`，插件直接返回的 disposer 记作 `'plugin result'`）；运行时本身不读它。

整个运行时都遵守一个约定：同步的步骤同步完成，只有真的遇到 Promise 时才返回 Promise。`andThen(value, next)` 在 `value` 完成后执行 `next`；`andFinally(run, after)` 无论 `run` 成功还是失败都执行 `after`。两者都在同步时保持同步。本章的 `dispose()` 用 `andFinally` 保证 fiber 一定被摘下；`andThen` 要到第 7 章的停用才用到。

## 从一个 context 到一棵 fiber 树

第 1 章的 `Context` 自己保存 effect，一次只能装一个插件。真实的应用会装很多插件，插件里还可能再装插件。本章把职责拆成三个对象：

- `Runtime`：整个应用共享的东西，包括存活的 fiber、错误列表、编号计数器，以及等待异步任务的 `track()`/`settle()`；
- `Fiber`：一个插件实例的生命周期，保存状态、effect 列表和子 fiber；
- `Context`：插件拿到的 `ctx`，把调用转发给所在的 fiber。

公共类型如下。插件可以是函数，也可以是带 `apply` 方法的对象：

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

`EffectResult` 是 `ctx.effect()` 回调可以返回的形态：空值、disposer，或者一个 generator（本章末尾介绍）。`FiberState` 是插件的生命周期：`loading` 正在执行 `apply`，`active` 已装好，`failed` 初始化失败，`disposed` 已卸载。

`Runtime` 的这几行在后面的章节不再改动，第 6 章只在后面追加成员：

``` {.ts #runtime/members}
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
```

`track(task)` 登记一个后台进行的异步任务，失败时把错误记进 `errors`；`settle()` 等到所有登记过的任务都结束。到第 5 章为止，只有异步 disposer 会产生后台任务，第 4 章会说明为什么比较两个系统前要先 `settle()`。

`Fiber` 的字段：

``` {.ts #fiber/fields}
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
```

``` {.ts #fiber/constructor}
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
```

没有 `parent` 的是根 fiber，它不运行插件，只作为其他插件的容器，一创建就是 `active`。

`effect()` 和第 1 章有两处不同。第一，它先往列表里放一条占位记录，再执行回调：这样记录的位置对应 effect **开始**的时刻，回调内部再登记的 effect 排在它后面，卸载时先被撤销。回调的返回值由 `#fillRecord()`（本章末尾介绍）填进记录；回调抛错时把占位记录删掉。第二，返回的手动 disposer 交给 `track()`，异步清理失败也不会丢掉错误。第 1 章的 `#run()` 在这里改名为 `#runRecord()`：

``` {.ts #fiber/effect}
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
```

``` {.ts #fiber/assert-effect}
  #assertCanEffect(): void {
    if (this.state === 'disposed') throw new Error('context is already disposed');
    if (this.state !== 'loading' && this.state !== 'active') {
      throw new Error('cannot create effect on inactive context');
    }
  }
```

### 子插件也是一条 effect

`ctx.plugin(child)` 在当前 fiber 下创建一个子 fiber。装一个子插件本身就是一次可撤销的修改，所以它用 `effect()` 登记，disposer 是卸载这个子 fiber：

``` {.ts #fiber/spawn}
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
```

这样子插件和普通 effect 排在同一张列表里，按同一个逆序撤销。插件先打开连接、再装子插件、再订阅事件，卸载时就先取消订阅、再卸载子插件、最后关闭连接。子插件可以放心使用父插件在它之前建立的资源，父插件在它之后建立的资源也可以依赖子插件。

`children` 只是一份方便查看的列表；`#detach()` 在 fiber 卸载或失败时把它从列表和 `runtime.fibers` 里移除。子插件被单独卸载后，父 fiber 里那条记录仍在，父 fiber 卸载时再调用一次 `child.dispose()`，它会因为已经是 `disposed` 而直接返回。

`schedule()` 执行插件。插件可以像第 1 章那样直接返回 disposer，也可以本身就是 generator 函数；`#adoptResult()` 把这两种返回值登记成一条 effect。`apply` 抛错时交给 `#failSync()`：

``` {.ts #fiber/schedule}
  schedule(): void | Promise<void> {
    this.state = 'loading';
    try {
      this.#adoptResult(this.apply!(this.ctx));
    } catch (error) {
      return this.#failSync(error);
    }
    this.state = 'active';
  }
```

``` {.ts #fiber/adopt}
  #adoptResult(value: unknown): void {
    if (typeof value === 'function' || isIterator(value)) {
      this.effect(() => value as EffectResult, 'plugin result');
    }
  }
```

本章的 `#failSync()` 还很简单：把 fiber 标成 `failed`，把错误记进 `runtime.errors`（同一个错误对象只记一次），把 fiber 从树上摘下，再把错误抛给调用方。已经登记的 effect 原样留着，第 3 章会看到这留下了什么问题，再改写它：

``` {.ts #fiber/fail-sync}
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
```

卸载先把状态设成 `disposed`，使清理期间新登记的 effect 被拒绝，然后逆序清理，无论成功与否都把 fiber 从树上摘下：

``` {.ts #fiber/exit}
  dispose(): void | Promise<void> {
    if (this.state === 'disposed') return this.#closing ?? undefined;
    const closing = this.#closing;
    this.state = 'disposed';
    const release = () =>
      andFinally(
        () => this.#teardown(),
        () => this.#detach(),
      );
    return this.#trackClosing(closing ? closing.then(release, release) : release());
  }
```

清理含异步 disposer 时，退出要过一段时间才结束。运行时对调用方最重要的承诺是：**`await ctx.dispose()` 返回时，这个插件的清理已经全部完成**。为此 fiber 用 `#closing` 记住正在进行的异步退出：

``` {.ts #fiber/closing}
  #trackClosing(task: void | Promise<void>): void | Promise<void> {
    if (!isThenable(task)) return task;
    const closing: Promise<void> = Promise.resolve(task).finally(() => {
      if (this.#closing === closing) this.#closing = null;
    });
    this.#closing = closing;
    return closing;
  }
```

- 卸载进行中再次 `dispose()`：返回进行中的那次卸载，而不是立即返回；
- 有别的退出正在进行时 `dispose()`：状态立即变成 `disposed`，等那次退出结束后再清理剩下的 effect、把 fiber 摘下。本章还没有“别的退出”，这个分支暂时用不到；第 3 章的异步失败回滚和第 7 章依赖变化引起的停用会用上它。

`Context` 只做转发。`install(...plugins)` 创建根 context，再把插件依次挂上去：

``` {.ts #context/members}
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
```

``` {.ts #runtime/install}
export function install(...plugins: Plugin[]): Context {
  const root = new Context();
  for (const plugin of plugins) root.plugin(plugin);
  return root;
}
```

## generator effect 的顺序

`ctx.effect()` 还可以接收一个 generator 函数。generator 函数调用后不会一次执行完：每次 `next()` 执行到下一个 `yield` 暂停，并把 yield 的值交出来；再次 `next()` 从暂停处继续。generator 每 `yield` 一个 disposer，runtime 就把它收进这次 effect 自己的列表：

```ts
ctx.effect(function* () {
  const runner = new TestRunner();
  yield runner.start();
  yield runner.onTestFinished(handleResult);
});
```

这次 effect 内部的 disposer 同样按 yield 的逆序执行：先取消订阅，再关闭 runner。`effect()` 里调用的 `#fillRecord()` 负责把返回值填进记录：返回函数就直接当作 disposer；返回 iterator 就一直执行到结束，收集每个 yield 出来的 disposer，整条记录的 disposer 按逆序执行它们：

``` {.ts #fiber/fill-record}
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
```

generator 真正的用处在初始化失败时才显现：第 3 章会改写 `#fillRecord()`，让 generator 中途抛错时也撤销已经 yield 的步骤。

## 本章的组装

把本章的片段拼成 `src/02-order.ts`。代码块里单独一行的 `<<名字>>` 表示“在这里展开同名片段”。文件的骨架是 `module`：类型、辅助函数、`Runtime`、`Fiber`、`Context` 三个类，最后是 `install()`。`Fiber` 的成员单独收在 `fiber/members` 里，后面的章节给 `Fiber` 加新方法时，只需往这个片段追加：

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

带 `file=` 的代码块是**根块**，tangle 时把它展开后写成文件。之后每个改动运行时的章节（第 3、6、7、8、10、11 章）末尾都用同样一行根块写出本章的文件；第 4、5、9、12、13 章不改运行时，测试直接导入最近一章的文件。根块只看得到**它之前**的片段定义：后面章节改写（`.redefine`）或追加（`.append`）片段，只影响后面章节的文件，`src/02-order.ts` 始终是本章写完时的样子。

``` {.ts file=src/02-order.ts}
<<module>>
```

## 测试

第一个测试检查普通 effect 逆序撤销；第二个检查 runner 卸载时先 `unsubscribe` 再 `close`；第三个检查子插件和父插件的 effect 交错撤销；第四个检查 generator effect 按 yield 的逆序撤销。

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/02-order.test.ts'
```

``` {.ts file=test/02-order.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install } from '../src/02-order.ts';
import { TestRunner } from '../scenarios/test-runner.ts';

test('同一插件的 disposer 按登记顺序的逆序执行', async () => {
  const order: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(() => {
      order.push('first');
      return () => {
        order.push('undo-first');
      };
    });
    ctx.effect(() => {
      order.push('second');
      return () => {
        order.push('undo-second');
      };
    });
  });

  await ctx.dispose();
  assert.deepEqual(order, ['first', 'second', 'undo-second', 'undo-first']);
});

test('先撤销监听，再关闭 runner', async () => {
  const runner = new TestRunner();
  const ctx = install((ctx) => {
    ctx.effect(() => runner.start());
    ctx.effect(() => runner.onTestFinished(() => {}));
  });

  await ctx.dispose();
  assert.deepEqual(runner.log, ['start', 'subscribe', 'unsubscribe', 'close']);
  assert.equal(runner.running, false);
});

test('子插件和父插件的 effect 按同一个逆序撤销', async () => {
  const log: string[] = [];
  const app = install();
  const parent = app.plugin((ctx) => {
    ctx.effect(() => () => {
      log.push('parent: connection');
    });
    ctx.plugin((child) => {
      child.effect(() => () => {
        log.push('child: register');
      });
    });
    ctx.effect(() => () => {
      log.push('parent: subscription');
    });
  });
  assert.equal(parent.fiber.children.length, 1);

  await parent.dispose();
  assert.deepEqual(log, ['parent: subscription', 'child: register', 'parent: connection']);
  assert.equal(parent.fiber.children.length, 0);
  await app.dispose();
});

test('generator effect 初始化成功时，按 yield 的逆序撤销', async () => {
  const events: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(function* () {
      events.push('open');
      yield () => {
        events.push('close');
      };
      events.push('subscribe');
      yield () => {
        events.push('unsubscribe');
      };
    });
  });

  await ctx.dispose();
  assert.deepEqual(events, ['open', 'subscribe', 'unsubscribe', 'close']);
});
```

## 练习

1. 给 `TestRunner` 增加一个“关闭后取消订阅会抛错”的限制，确认正序撤销时第二个 disposer 抛错，逆序撤销正常完成。
2. 把 `spawn()` 改成不经过 `effect()`，只放进 `children`，并让 `#teardown()` 先清理全部 children、再清理 effects。构造一个“父插件在子插件之后登记的 effect，清理时需要子插件的资源”的反例。
