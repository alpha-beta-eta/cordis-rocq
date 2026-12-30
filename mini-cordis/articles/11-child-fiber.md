# mini-cordis（十一）：子 fiber 与生命周期粒度

一个插件可能既维护长期状态，又需要注册依赖别的服务的 tool。这两类事情的生命周期不同，本章把它们分到不同层。

## 连接与 tool 注册

假设一个插件有一个聊天连接，同时向 `tools` 注册 `run_tests`。如果整个插件声明 `inject: ['tools']`：

```ts
const outer = {
  inject: ['tools'],
  apply(ctx: Context) {
    ctx.effect(() => connectChat());
    const registry = ctx.get('tools') as ToolRegistry;
    ctx.effect(() => registry.register(runTestsTool));
  },
};
```

`tools` provider 从 A 换成 B 时，整个插件会停用再重新执行 `apply`，连接也被关掉再重连，尽管连接和 `tools` 毫无关系。

## `ctx.inject`

把依赖 `tools` 的那部分放进一个子插件：

```ts
const outer = (ctx: Context) => {
  ctx.effect(() => connectChat());
  ctx.inject(['tools'], (toolCtx) => {
    const registry = toolCtx.get('tools') as ToolRegistry;
    toolCtx.effect(() => registry.register(runTestsTool));
  });
};
```

`ctx.inject(deps, callback)` 只是 `ctx.plugin({ inject: deps, apply: callback })` 的简写：

``` {.ts #context/members .append}
  inject(deps: readonly string[], callback: (ctx: Context) => PluginResult): Context {
    return this.plugin({ inject: deps, apply: callback });
  }
```

外层插件不声明依赖，负责连接；子 fiber 声明 `tools`，负责注册。`tools` 变化时，第 6 章的 `notify()` 只找到声明了 `tools` 的子 fiber，外层 fiber 不在其中，连接保持不动。子 fiber 停用后停在 `waiting`，新 provider 就绪后重新执行 callback。

## 生命周期的归属

子 fiber 不需要新的机制，前面几章已经全部覆盖：

- 第 2 章：子插件是父 fiber 的一条 effect，父插件卸载时按登记的逆序撤销。上面的例子里，先撤销子 fiber 的注册，再断开连接；
- 第 6–8 章：子 fiber 和顶层插件一样有自己的 `deps` 和 `committed`，各自等待、停用、重新激活；
- 第 10 章：子 fiber 的 callback 也可以是异步的，过期时同样被取消。

区别只在于父节点：顶层插件挂在根 fiber 下，子 fiber 挂在创建它的 fiber 下，随父 fiber 一起卸载。父 fiber 因为自己的依赖变化而停用时，子 fiber 也随之卸载，重新激活时由 `apply` 再创建一个新的。

## 拆分的依据

把哪些逻辑放在同一个 fiber，取决于它们是否总是一起启动、一起停止。一起启停的 effect 留在同一层；需要随某个 service 独立重载的部分放到子 fiber。拆得太粗，无关的资源会跟着重建；拆得太细，fiber 之间要靠 service 传递本可以直接共享的状态。

## 完整的 `src/11-child-fiber.ts`

加上 `ctx.inject()` 后，`src/11-child-fiber.ts` 就是 mini-cordis 的完整实现，第 12、13 章的测试都用它：

``` {.ts file=src/11-child-fiber.ts}
<<module>>
```

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/11-child-fiber.test.ts'
```

``` {.ts file=test/11-child-fiber.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/11-child-fiber.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('子 fiber 随 tools 替换，外层连接保持不动', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const log: string[] = [];
  let connections = 0;

  const outer = (ctx: Context) => {
    log.push('connect');
    ctx.effect(() => {
      connections += 1;
      return () => {
        connections -= 1;
        log.push('disconnect');
      };
    });
    ctx.inject(['tools'], (toolCtx) => {
      const registry = toolCtx.get('tools') as ToolRegistry;
      log.push('register:tool');
      toolCtx.effect(() => {
        const dispose = registry.register(runTestsTool);
        return () => {
          log.push('unregister:tool');
          dispose();
        };
      });
    });
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const outerCtx = app.plugin(outer);
  await app.settle();

  assert.equal(connections, 1);
  assert.deepEqual(registryA.names(), ['run_tests']);
  assert.deepEqual(log, ['connect', 'register:tool']);

  await a.dispose();
  await app.settle();
  assert.equal(connections, 1);
  assert.deepEqual(registryA.names(), []);
  assert.equal(log.includes('disconnect'), false);

  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();
  assert.equal(connections, 1);
  assert.deepEqual(registryB.names(), ['run_tests']);
  assert.equal(log.filter((entry) => entry === 'connect').length, 1);

  await outerCtx.dispose();
  await app.settle();
  assert.equal(connections, 0);
  assert.deepEqual(registryB.names(), []);
  assert.deepEqual(log, [
    'connect',
    'register:tool',
    'unregister:tool',
    'register:tool',
    'unregister:tool',
    'disconnect',
  ]);
  await app.dispose();
});

test('父插件退出时，子 fiber 与父插件的 effect 按登记的逆序清理', async () => {
  const log: string[] = [];
  const app = install();
  const parent = app.plugin((ctx) => {
    ctx.effect(() => () => {
      log.push('parent effect');
    });
    ctx.inject(['service'], (child) => {
      child.effect(() => () => {
        log.push('child effect');
      });
    });
    ctx.effect(() => () => {
      log.push('parent effect 2');
    });
  });
  app.plugin((ctx) => ctx.provide('service', true));
  await app.settle();
  assert.equal(parent.fiber.children[0].state, 'active');

  await parent.dispose();
  assert.deepEqual(log, ['parent effect 2', 'child effect', 'parent effect']);
  assert.equal(parent.fiber.children.length, 0);
  await app.dispose();
});

test('父 fiber 因依赖变化重新激活时，子 fiber 随之重建', async () => {
  const log: string[] = [];
  const app = install();
  const config = app.plugin((ctx) => ctx.provide('config', 'v1'));
  app.plugin((ctx) => ctx.provide('tools', true));
  app.plugin({
    inject: ['config'],
    apply(ctx) {
      const version = ctx.get('config');
      log.push(`parent:${version}`);
      ctx.inject(['tools'], (child) => {
        log.push(`child:${version}`);
        child.effect(() => () => {
          log.push(`child:${version}:down`);
        });
      });
    },
  });
  await app.settle();

  await config.dispose();
  app.plugin((ctx) => ctx.provide('config', 'v2'));
  await app.settle();

  assert.deepEqual(log, ['parent:v1', 'child:v1', 'child:v1:down', 'parent:v2', 'child:v2']);
  await app.dispose();
});
```

## 练习

1. 在外层插件里再增加一个 `ctx.inject(['missing'], ...)`，确认父插件退出时等待中的子 fiber 也被销毁。
2. 比较两种写法在外层连接上的日志差异：整个插件声明 `inject: ['tools']` vs 使用子 fiber。
3. 给 `ctx.inject` 的 callback 返回一个清理函数，确认依赖失效时它会被调用。
