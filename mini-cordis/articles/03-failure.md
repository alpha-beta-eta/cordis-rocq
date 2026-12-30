# mini-cordis（三）：初始化失败与回滚

前两章讨论的是插件装好后再卸载；本章处理另一种情况：插件还没装完就出错了。

## 初始化中途的错误

看这个插件：

```ts
const tools = new ToolRegistry();

install((ctx) => {
  ctx.effect(() => tools.register(runTestsTool));
  throw new Error('missing config');
});
```

第一行 effect 已经执行，`run_tests` 进了工具表；第二行抛出错误。如果把错误直接抛给调用方，工具表里就会留下一个属于“没装成功”的插件的 tool。以后修好配置再装一次，会撞上重名。

所以在把错误抛给调用方之前，要先撤掉这次加载已经登记过的 effect。第 2 章的 `schedule()` 在 `apply` 抛错时调用 `#failSync()`，它标记 `failed`、记录错误、把 fiber 摘下，然后抛错，却没有撤销已经登记的 effect，也就是上面这种情况。下面改写它：

``` {.ts #fiber/fail-sync .redefine}
  recordError(error: unknown): void {
    this.error = error;
    if (!this.runtime.errors.includes(error)) this.runtime.errors.push(error);
  }

  #failSync(error: unknown): void | Promise<void> {
    const finish = () => {
      if (this.state !== 'disposed') this.state = 'failed';
      this.recordError(error);
      this.#detach();
    };
    let cleanup: void | Promise<void> = undefined;
    try {
      cleanup = this.#teardown();
    } catch (cleanupError) {
      this.runtime.errors.push(cleanupError);
    }
    if (isThenable(cleanup)) {
      return this.#trackClosing(
        Promise.resolve(cleanup).then(finish, (cleanupError) => {
          this.runtime.errors.push(cleanupError);
          finish();
        }),
      );
    }
    finish();
    throw error;
  }
```

回滚用的就是卸载时的 `#teardown()`，按逆序撤销已经登记的 effect。之后 fiber 标成 `failed`，错误记进 `runtime.errors`（同一个错误对象只记一次），fiber 从树上摘下，最后把原始错误抛给调用方。`install()` 的调用方看到 `missing config`，环境里也不会留下半截状态。清理中某个 disposer 也抛错时，这个错误另外记入 `runtime.errors`，不会盖掉最初的错误。

### 一个取舍：异步回滚时不抛错

如果回滚中有异步 disposer，清理要过一段时间才结束。这时 `#failSync()` 不抛错，而是返回一个 Promise，等清理完成后再标记 `failed` 并记录错误。

这意味着同样是 `apply` 同步抛错，调用方看到的结果取决于插件登记过的 disposer 是不是异步的：

| 回滚 | `plugin()` / `install()` | fiber 状态 | 错误在哪里 |
|---|---|---|---|
| 全部同步 | 抛出原始错误 | 立即 `failed` | 抛出，同时记入 `runtime.errors` |
| 此前已登记的 effect 含异步 disposer | 正常返回 | 清理期间仍是 `loading`，之后 `failed` | 只记入 `runtime.errors` |

例外是正在执行、中途抛错的那个 generator effect：它已 yield 的步骤由 `#fillRecord()` 交给 `track()` 在后台撤销，原始错误照常同步抛出（见下文）。要等这部分清理结束，用 `await app.settle()`。

异步回滚本身也是一次退出：fiber 正在撤销自己做过的修改，只是终点是 `failed`。所以它和卸载一样登记在 `#closing` 上（第 2 章）。回滚期间有人调用 `ctx.dispose()`，`dispose()` 会等回滚结束才返回；`await` 之后，插件登记过的修改都已撤销，可以放心地修好配置再装一次。fiber 此时保持 `disposed`，不再改成 `failed`，错误照样记入 `runtime.errors`：`disposed` 是终态，之后不会再变。

mini-cordis 这样做是为了让同步路径保持同步：调用方不必为了少数异步清理把每次 `plugin()` 都当成异步调用。代价是调用方不能只靠 `try/catch` 判断插件是否装好，稳妥的写法是 `await app.settle()` 之后检查 `ctx.state` 和 `runtime.errors`。表中第二行（`plugin()` 正常返回、清理后停在 `failed`）由第 10 章的测试检查；本章最后一个测试检查异步回滚期间被卸载的情况。

## effect 内部的半截状态

考虑一次初始化要连做几步，第二步失败：

```ts
ctx.effect(() => {
  const runner = new TestRunner();
  const stop = runner.start();
  const unsubscribe = runner.onTestFinished(handleResult);
  return () => {
    unsubscribe();
    stop();
  };
});
```

问题在于 disposer 要到函数返回时才拿到。第二步抛错时，第一步启动的 runner 还没有交给 runtime，`#failSync()` 也就无从关闭它。

generator effect 把每一步的 disposer 分开交出来：

```ts
ctx.effect(function* () {
  const runner = new TestRunner();
  yield runner.start();
  yield runner.onTestFinished(handleResult);
});
```

runtime 逐个调用 `iterator.next()`，每拿到一个 yield 出来的 disposer 就存起来，再继续执行下一段。如果 `runner.onTestFinished` 抛错，`#fillRecord()` 先逆序执行已经收集的 disposer，再把错误抛出去。runner 的关闭函数已经收集到了，所以 runner 仍会被关闭。下面在第 2 章的 `#fillRecord()` 上加上这层保护：

``` {.ts #fiber/fill-record .redefine}
  #fillRecord(record: EffectRecord, value: EffectResult): void {
    if (value == null) return;
    if (typeof value === 'function') {
      record.dispose = value;
      return;
    }
    if (!isIterator(value)) return;
    const disposers: Disposer[] = [];
    const undo = () =>
      chainTasks(
        disposers
          .slice()
          .reverse()
          .map((disposer) => () => disposer()),
      );
    try {
      while (true) {
        const step = value.next();
        if (step.done) break;
        if (typeof step.value !== 'function') {
          throw new TypeError('generator effect must yield disposers');
        }
        disposers.push(step.value);
      }
    } catch (error) {
      try {
        this.runtime.track(undo());
      } catch (cleanupError) {
        this.runtime.errors.push(cleanupError);
      }
      throw error;
    }
    record.dispose = undo;
  }
```

几个细节：

- generator 正常结束时，整个 effect 的 disposer 就是 `undo`，按 yield 的逆序撤销；
- yield 出来的不是函数时立即报错，并且同样回滚，不会等到卸载时才发现；
- 回滚中的异步 disposer 交给 `track()` 在后台完成，不挡住原始错误的抛出；
- 错误从 `#fillRecord()` 抛出后，第 2 章的 `effect()` 删掉这条记录，错误继续传到 `schedule()`，`#failSync()` 再撤销前面的 effect。

第一个 `yield` 之前发生的错误没有可执行的 disposer：撤销只能从第一个 `yield` 交出的那一步开始。

## 完整的 `src/03-failure.ts`

把改写后的 `#failSync()` 和 `#fillRecord()` 合进运行时，得到 `src/03-failure.ts`：

``` {.ts file=src/03-failure.ts}
<<module>>
```

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/03-failure.test.ts'
```

``` {.ts file=test/03-failure.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install } from '../src/03-failure.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('插件初始化抛错时，已经登记的 tool 被撤销', () => {
  const tools = new ToolRegistry();

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(() => tools.register(runTestsTool));
        throw new Error('missing config');
      }),
    /missing config/,
  );
  assert.deepEqual(tools.names(), []);
});

test('generator effect 在中途抛错时撤销已经 yield 的步骤', () => {
  const events: string[] = [];

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(function* () {
          events.push('open');
          yield () => {
            events.push('close');
          };
          events.push('fail');
          throw new Error('boom');
        });
      }),
    /boom/,
  );
  assert.deepEqual(events, ['open', 'fail', 'close']);
});

test('后续 effect 失败时，先前 effect 与失败 effect 的已完成步骤都被撤销', () => {
  const events: string[] = [];

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(function* () {
          events.push('open');
          yield () => {
            events.push('close');
          };
        });
        ctx.effect(function* () {
          events.push('subscribe');
          yield () => {
            events.push('unsubscribe');
          };
          throw new Error('late failure');
        });
      }),
    /late failure/,
  );
  assert.deepEqual(events, ['open', 'subscribe', 'unsubscribe', 'close']);
});

test('异步回滚期间卸载：await dispose() 返回时回滚已完成，可以立即重装', async () => {
  const tools = new ToolRegistry();
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });
  const app = install();
  const bad = app.plugin((ctx) => {
    ctx.effect(() => tools.register(runTestsTool));
    ctx.effect(() => async () => {
      await gate;
    });
    throw new Error('init failed');
  });
  assert.deepEqual(tools.names(), ['run_tests']);

  const disposing = bad.dispose();
  assert.equal(bad.state, 'disposed');
  setTimeout(releaseGate, 5);
  await disposing;

  assert.deepEqual(tools.names(), []);
  assert.equal(
    app.runtime.errors.some((error) => error instanceof Error && error.message === 'init failed'),
    true,
  );
  app.plugin((ctx) => {
    ctx.effect(() => tools.register(runTestsTool));
  });
  assert.deepEqual(tools.names(), ['run_tests']);
  await app.dispose();
});

test('generator yield 了非函数时立即回滚', () => {
  const events: string[] = [];

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(function* () {
          yield () => {
            events.push('close');
          };
          yield 'oops' as unknown as () => void;
        });
      }),
    /must yield disposers/,
  );
  assert.deepEqual(events, ['close']);
});
```

## 练习

1. 写一个 generator effect：先 `const stop = runner.start()`，接着抛错，最后才 `yield stop`。观察 runner 是否被关闭，并说明怎样改写才能让它被关闭。
2. 用 `const app = install()` 和 `const bad = app.plugin(...)` 装一个先登记返回 Promise 的 disposer、再抛错的插件。观察 `app.plugin()` 是否抛出，以及 `await app.settle()` 前后 `bad.state` 分别是什么。
