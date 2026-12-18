# mini-cordis（十二）：disposer 之外

前面每一章都在增加保证。到最后这一篇，故意违反这些约定，看看 runtime 还能保证什么、不能保证什么。

## 用 `ctx.get` 读快照

不声明 `inject`，直接在插件加载时读一次：

```ts
const consumer = app.plugin((ctx: Context) => {
  const registry = ctx.get('tools') as ToolRegistry | undefined
  registry?.register(runTestsTool)
})
```

如果加载时 registry A 存在，这次调用把 `run_tests` 注册到 A。之后 provider A 卸载、provider B 安装，`ctx.get` 不会让这个插件重新加载，所以 A 里的旧注册留着，B 里没有 `run_tests`。

`inject` 是声明依赖并让 runtime 在依赖变化时重新安排；`ctx.get` 只是在调用那一刻读当前值。`test/12-boundaries.test.ts` 第一个测试展示这个结果。

## disposer 撤错了对象

runtime 能做的只有调用你交出的函数。这个插件：

```ts
ctx.effect(() => {
  log.push('open:actual')
  return () => wrong.close()
})
```

清理时 `wrong` 被关闭，`actual` 仍然开着。runtime 无法检查闭包里的对象是不是这次 effect 创建的那个。更直接地绕过 `ctx.effect()` 修改共享对象，同样不会进入恢复记录。

## 循环依赖

两个插件互相声明依赖：

```ts
const app = install(
  { inject: ['b'], apply(ctx) { ctx.provide('a', 1) } },
  { inject: ['a'], apply(ctx) { ctx.provide('b', 1) } },
)
```

A 等 B 先提供 `b`，B 等 A 先提供 `a`，两个 fiber 永远停在 `waiting`。`test/12-boundaries.test.ts` 检查了这个状态。形式模型可以基于声明检测依赖环并报告问题；mini-cordis 没有做环检测，真实 Cordis 也没有在这里自动打破等待。如何拆分插件让依赖无环，需要作者决定。

## emission 不能撤回

effect 里打开的资源可以通过关闭操作撤销；已经发出去的消息不行：

```ts
ctx.effect(() => {
  sent.push('hello')
  return () => {}
})
```

卸载插件后 `sent` 里仍然有 `'hello'`。这类操作叫 **emission**：HTTP 响应、写进数据库的记录、发给另一个进程的消息。延迟输出或业务补偿可以在一定程度上挽回影响，但无法让已经发出的内容从未发生。

## 还没实现的边界

除了上面四条，mini-cordis 还有几个明确的简化：

- `ctx.effect()` 不接受返回 Promise 或异步迭代器的 effect；
- 没有隔离作用域和配置更新；
- 提供冲突只在执行 `ctx.provide()` 时发现，不能像某些设计建议那样在安装前检查；
- `committed` 视图只按 service key 记录 provider id，不检查接口版本或结构兼容性。

draft 第 290 行以后把这些限制列成了 dynamic composition 的适用边界。运行时提供的是“在你遵守约定时，撤销和重新加载按预期工作”的保证；约定之外的副作用要靠作者自己处理。

## 练习

1. 给 `ctx.get` 增加一个版本，在读取时若 key 未声明就打印警告，观察哪些插件会触发。
2. 写一个插件在清理时读取 `ctx.get('tools')`，验证它拿到的是 `committed` 里的旧实例还是卸载后的新实例。
3. 把练习中的循环依赖改成三个插件，观察安装顺序是否影响它们最终都停在 `waiting`。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/12-boundaries.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install, type Context } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('ctx.get 读到的只是当前快照，不会让插件随 provider 变化重载', async () => {
  const registryA = new ToolRegistry()
  const registryB = new ToolRegistry()

  const app = install()
  const a = app.plugin((ctx) => ctx.provide('tools', registryA))
  const consumer = app.plugin((ctx: Context) => {
    const registry = ctx.get('tools') as ToolRegistry | undefined
    registry?.register(runTestsTool)
  })
  await app.settle()
  assert.deepEqual(registryA.names(), ['run_tests'])

  await a.dispose()
  app.plugin((ctx) => ctx.provide('tools', registryB))
  await app.settle()

  assert.deepEqual(registryA.names(), ['run_tests'])
  assert.deepEqual(registryB.names(), [])
  assert.equal(consumer.state, 'active')
  await app.dispose()
})

test('runtime 只调用 disposer，不能判断它是否关闭了正确的对象', async () => {
  const log: string[] = []
  const actual = { close: () => log.push('close:actual') }
  const wrong = { close: () => log.push('close:wrong') }

  const ctx = install((ctx) => {
    ctx.effect(() => {
      log.push('open:actual')
      return () => wrong.close()
    })
  })
  await ctx.dispose()

  assert.deepEqual(log, ['open:actual', 'close:wrong'])
  assert.equal(actual.close !== undefined, true)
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
```
