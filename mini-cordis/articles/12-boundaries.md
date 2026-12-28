# mini-cordis（十二）：边界与保障

前面各章逐步增加保证。本章同时查看这些保证的边界和例外：有些约定被故意违反，有些机制也会超出模型的保护范围。

## `ctx.get` 的读取语义

不声明 `inject`，在加载时读一次并登记注册：

```ts
const consumer = app.plugin({
  apply(ctx) {
    const registry = ctx.get('tools') as ToolRegistry | undefined
    if (registry) ctx.effect(() => registry.register(runTestsTool))
  },
})
```

如果加载时 registry A 存在，这次注册通过 `ctx.effect()` 登记，之后 provider A 卸载、provider B 安装，插件没有声明依赖，保持 `active`，A 里的注册留着，B 里没有 `run_tests`。这是缺少 `inject` 造成的边界。

另一个独立问题是绕过 `ctx.effect()` 直接修改对象：`ctx.get` 只是读取当前值，这种修改没有恢复记录，卸载后也会留下。第 5 章已经讨论过。`inject` 声明依赖并让 runtime 在依赖变化时重新安排；`test/12-boundaries.test.ts` 第一个测试展示缺少 `inject` 的结果。

## disposer 关闭了错误对象

runtime 能做的只有调用插件提交的函数。这个插件：

```ts
ctx.effect(() => {
  log.push('open:actual')
  return () => wrong.close()
})
```

清理时 `wrong` 被关闭，`actual` 仍然开着。对象正确性由插件作者负责；绕过 `ctx.effect()` 修改共享对象同样如此：改动留在环境里，恢复记录里没有它。

## 循环依赖

两个插件互相声明依赖：

```ts
const app = install(
  { inject: ['b'], apply(ctx) { ctx.provide('a', 1) } },
  { inject: ['a'], apply(ctx) { ctx.provide('b', 1) } },
)
```

A 等 B 先提供 `b`，B 等 A 先提供 `a`，两个 fiber 停在 `waiting`。`test/12-boundaries.test.ts` 检查了这个状态。拆分插件、让依赖无环，由作者决定。

## emission

effect 里打开的资源通过关闭操作撤销；已经发出的消息留在外部：

```ts
ctx.effect(() => {
  sent.push('hello')
  return () => {}
})
```

卸载插件后 `sent` 里仍然有 `'hello'`。这类操作叫 **emission**：HTTP 响应、写进数据库的记录、发给另一个进程的消息。延迟输出或业务补偿处理后续影响，已经发出的内容留在外部记录中。

## 清理中的异常

disposer 抛错时，同一次清理中剩下的 disposer 仍然要执行。如第 2 章所述，`chainTasks()` 会记录第一个错误，等所有任务跑完后再抛给调用方；`dispose()` 和 `deactivate()` 在抛出之前仍会完成自己状态和父子关系的清理。测试分别覆盖同步抛错和异步拒绝。

满足这些条件时，dynamic composition 才能按预期工作；约定之外的副作用由作者处理。

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/12-boundaries.test.ts'
```

``` {.ts file=test/12-boundaries.test.ts}
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install, type Context } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('ctx.get 读到的只是当前快照，不会让插件随 provider 变化重载', async () => {
  const registryA = new ToolRegistry()
  const registryB = new ToolRegistry()

  const app = install()
  const a = app.plugin((ctx) => ctx.provide('tools', registryA))
  const consumerCtx = app.plugin({
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry | undefined
      if (registry) ctx.effect(() => registry.register(runTestsTool))
    },
  })
  await app.settle()
  assert.deepEqual(registryA.names(), ['run_tests'])

  await a.dispose()
  app.plugin((ctx) => ctx.provide('tools', registryB))
  await app.settle()

  assert.deepEqual(registryA.names(), ['run_tests'])
  assert.deepEqual(registryB.names(), [])
  assert.equal(consumerCtx.state, 'active')
  await app.dispose()
})

test('runtime 只调用 disposer，不能判断它是否关闭了正确的对象', async () => {
  const log: string[] = []
  const actual = {
    closed: false,
    close: () => {
      actual.closed = true
      log.push('close:actual')
    },
  }
  const wrong = {
    closed: false,
    close: () => {
      wrong.closed = true
      log.push('close:wrong')
    },
  }

  const ctx = install((ctx) => {
    ctx.effect(() => {
      log.push('open:actual')
      return () => wrong.close()
    })
  })
  await ctx.dispose()

  assert.deepEqual(log, ['open:actual', 'close:wrong'])
  assert.equal(actual.closed, false)
  assert.equal(wrong.closed, true)
})

test('互相等待的循环依赖停在等待状态', async () => {
  const app = install(
    {
      inject: ['b'],
      apply(ctx) {
        ctx.provide('a', 1)
      },
    },
    {
      inject: ['a'],
      apply(ctx) {
        ctx.provide('b', 1)
      },
    },
  )
  await app.settle()

  assert.deepEqual(
    app.fiber.children.map((fiber) => fiber.state),
    ['waiting', 'waiting'],
  )
  await app.dispose()
})

test('已经发出的消息是 emission，卸载不能撤回它', async () => {
  const sent: string[] = []
  const ctx = install((ctx) => {
    ctx.effect(() => {
      sent.push('hello')
      return () => {}
    })
  })

  await ctx.dispose()
  assert.deepEqual(sent, ['hello'])
})

test('同步 disposer 抛错后，同一次清理中的其他 disposer 仍然执行', async () => {
  const log: string[] = []
  const ctx = install((ctx) => {
    ctx.effect(() => () => { log.push('first') })
    ctx.effect(() => () => {
      log.push('second')
      throw new Error('cleanup failed')
    })
    ctx.effect(() => () => { log.push('third') })
  })

  await assert.rejects(async () => ctx.dispose(), /cleanup failed/)
  assert.deepEqual(log, ['third', 'second', 'first'])
  assert.equal(ctx.disposed, true)
})

test('异步 disposer 拒绝后，同一次清理中的其他 disposer 仍然执行', async () => {
  const log: string[] = []
  const ctx = install((ctx) => {
    ctx.effect(() => () => { log.push('first') })
    ctx.effect(() => async () => {
      log.push('second')
      throw new Error('async cleanup failed')
    })
    ctx.effect(() => () => { log.push('third') })
  })

  await assert.rejects(async () => ctx.dispose(), /async cleanup failed/)
  assert.deepEqual(log, ['third', 'second', 'first'])
  assert.equal(ctx.disposed, true)
})
```

## 练习

1. 写一个插件在清理时读取 `ctx.get('tools')`，验证它拿到的是 `committed` 里的旧实例还是卸载后的新实例。
2. 把正文中的循环依赖改成三个插件，观察安装顺序是否影响它们最终都停在 `waiting`。
