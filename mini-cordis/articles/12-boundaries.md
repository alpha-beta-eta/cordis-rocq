# mini-cordis（十二）：边界与保障

前面各章逐步增加保证。本章同时查看这些保证的边界和例外：有些约定被故意违反，有些机制也会超出模型的保护范围。

## `ctx.get` 的读取语义

下面的插件不声明 `inject`，只在加载时读一次 `tools`，读到了就登记注册：

```ts
const consumer = app.plugin({
  apply(ctx) {
    const registry = ctx.get('tools') as ToolRegistry | undefined;
    if (registry) ctx.effect(() => registry.register(runTestsTool));
  },
});
```

如果加载时 registry A 存在，这次注册通过 `ctx.effect()` 登记，之后 provider A 卸载、provider B 安装，插件没有声明依赖，保持 `active`，A 里的注册留着，B 里没有 `run_tests`。这是缺少 `inject` 造成的边界。

另一个独立的问题是绕过 `ctx.effect()` 直接修改对象：这种修改没有恢复记录，卸载后会留下，第 5 章已经讨论过。`test/12-boundaries.test.ts` 的第一个测试展示缺少 `inject` 的结果。

## disposer 关闭了错误对象

runtime 能做的只有调用插件提交的函数。这个插件：

```ts
ctx.effect(() => {
  log.push('open:actual');
  return () => wrong.close();
});
```

清理时 `wrong` 被关闭，`actual` 仍然开着。对象是否正确由插件作者负责。

## 循环依赖

两个插件互相声明依赖：

```ts
const app = install(
  {
    inject: ['b'],
    apply(ctx) {
      ctx.provide('a', 1);
    },
  },
  {
    inject: ['a'],
    apply(ctx) {
      ctx.provide('b', 1);
    },
  },
);
```

第一个插件等 `b`，第二个插件等 `a`，谁都不会先动，两个 fiber 都停在 `waiting`。`test/12-boundaries.test.ts` 检查了这个状态。拆分插件、让依赖无环，由作者决定。

## emission

effect 里打开的资源通过关闭操作撤销；已经发出的消息留在外部：

```ts
ctx.effect(() => {
  sent.push('hello');
  return () => {};
});
```

卸载插件后 `sent` 里仍然有 `'hello'`。这类操作叫 **emission**：HTTP 响应、写进数据库的记录、发给另一个进程的消息。要应对它们的后果，只能靠延迟发送（确认不会撤销后再发出）或业务层面的补偿；runtime 无法收回已经发出的内容。

## 清理中的异常

disposer 抛错时，同一次清理中剩下的 disposer 仍然要执行。如第 2 章所述，`chainTasks()` 会记录第一个错误，等所有任务跑完后再抛给调用方；`dispose()` 和 `deactivate()` 在抛出之前仍会完成自己状态和父子关系的清理。测试分别覆盖同步抛错和异步拒绝。

## 小结

归纳起来：依赖用 `inject` 声明完整、依赖无环、所有修改都经 `ctx.effect()` 登记、disposer 撤销的正是自己打开的东西、不可撤回的输出另行处理。这些正是第 9 章提到的 confluence 前提；满足它们时，dynamic composition 才能按预期工作。

## 测试

本章不改运行时，测试直接导入第 11 章的 `src/11-child-fiber.ts`。

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/12-boundaries.test.ts'
```

``` {.ts file=test/12-boundaries.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/11-child-fiber.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('ctx.get 读到的只是当前快照，不会让插件随 provider 变化重载', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const consumerCtx = app.plugin({
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry | undefined;
      if (registry) ctx.effect(() => registry.register(runTestsTool));
    },
  });
  await app.settle();
  assert.deepEqual(registryA.names(), ['run_tests']);

  await a.dispose();
  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();

  assert.deepEqual(registryA.names(), ['run_tests']);
  assert.deepEqual(registryB.names(), []);
  assert.equal(consumerCtx.state, 'active');
  await app.dispose();
});

test('runtime 只调用 disposer，不能判断它是否关闭了正确的对象', async () => {
  const log: string[] = [];
  const actual = {
    closed: false,
    close: () => {
      actual.closed = true;
      log.push('close:actual');
    },
  };
  const wrong = {
    closed: false,
    close: () => {
      wrong.closed = true;
      log.push('close:wrong');
    },
  };

  const ctx = install((ctx) => {
    ctx.effect(() => {
      log.push('open:actual');
      return () => wrong.close();
    });
  });
  await ctx.dispose();

  assert.deepEqual(log, ['open:actual', 'close:wrong']);
  assert.equal(actual.closed, false);
  assert.equal(wrong.closed, true);
});

test('互相等待的循环依赖停在等待状态', async () => {
  const app = install(
    {
      inject: ['b'],
      apply(ctx) {
        ctx.provide('a', 1);
      },
    },
    {
      inject: ['a'],
      apply(ctx) {
        ctx.provide('b', 1);
      },
    },
  );
  await app.settle();

  assert.deepEqual(
    app.fiber.children.map((fiber) => fiber.state),
    ['waiting', 'waiting'],
  );
  await app.dispose();
});

test('已经发出的消息是 emission，卸载不能撤回它', async () => {
  const sent: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(() => {
      sent.push('hello');
      return () => {};
    });
  });

  await ctx.dispose();
  assert.deepEqual(sent, ['hello']);
});

test('同步 disposer 抛错后，同一次清理中的其他 disposer 仍然执行', async () => {
  const log: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(() => () => {
      log.push('first');
    });
    ctx.effect(() => () => {
      log.push('second');
      throw new Error('cleanup failed');
    });
    ctx.effect(() => () => {
      log.push('third');
    });
  });

  await assert.rejects(async () => ctx.dispose(), /cleanup failed/);
  assert.deepEqual(log, ['third', 'second', 'first']);
  assert.equal(ctx.disposed, true);
});

test('异步 disposer 拒绝后，同一次清理中的其他 disposer 仍然执行', async () => {
  const log: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(() => () => {
      log.push('first');
    });
    ctx.effect(() => async () => {
      log.push('second');
      throw new Error('async cleanup failed');
    });
    ctx.effect(() => () => {
      log.push('third');
    });
  });

  await assert.rejects(async () => ctx.dispose(), /async cleanup failed/);
  assert.deepEqual(log, ['third', 'second', 'first']);
  assert.equal(ctx.disposed, true);
});
```

## 练习

1. 写两个插件在 disposer 里读取 `ctx.get('tools')`，一个声明 `inject: ['tools']`，一个不声明。卸载 provider A 再装上 B，比较两者各自读到 A、B 还是 `undefined`，并用第 8 章的 `committed` 视图解释差异。
2. 把正文中的循环依赖改成三个插件，观察安装顺序是否影响它们最终都停在 `waiting`。
