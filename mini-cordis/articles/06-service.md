# mini-cordis（六）：服务和依赖

前面的插件都是独立的。一个插件把 tool 注册到 `ToolRegistry`，这个 registry 是测试代码创建好再传给插件的。这一篇让插件把 registry 或者其他能力提供给别的插件使用。

## 提供和使用

`Context` 现在有两个新方法：

- `ctx.provide(name, value)`：把一个有名字的值放进共享环境，返回撤销它的 disposer；
- `inject: ['name']` 或 `ctx.inject(['name'], callback)`：声明依赖，等依赖可用时才执行插件。

一个提供 `tools` 的插件：

```ts
const tools = new ToolRegistry()

const provider = (ctx: Context) => {
  ctx.provide('tools', tools)
}
```

一个使用它的插件：

```ts
const consumer = {
  inject: ['tools'],
  apply(ctx: Context) {
    const registry = ctx.get('tools') as ToolRegistry
    ctx.effect(() => registry.register(runTestsTool))
  },
}
```

`tools` 是 service 的 key，`ctx.provide('tools', tools)` 把这个值绑定到 key 上。consumer 的 `inject: ['tools']` 不包含值本身，它只声明“我需要这个 key”。两者通过 key 相遇。

## 等待依赖

安装 consumer 时，如果还没有 provider：

```ts
const app = install(consumer)
const consumerCtx = app.fiber.children[0].ctx
consumerCtx.state // 'waiting'
```

consumer 的 `apply` 没有执行，工具表是空的。等 `app.plugin(provider)` 把 `tools` 放进环境后，runtime 会通知依赖 `tools` 的 fiber，consumer 自动进入加载，完成一次 `apply`：

```ts
app.plugin(provider)
await app.settle()
consumerCtx.state // 'active'
tools.names() // [ 'run_tests' ]
```

反过来先装 provider 再装 consumer，consumer 也会直接激活。安装顺序不影响结果。

## runtime 里怎么表示

Fiber 除了自己的 effect 列表，还保存 `deps` 和一份 `committed` 视图：

```ts
readonly deps: string[]
committed = new Map<string, ServiceRecord>()
```

`Runtime` 维护 `services: Map<string, ServiceRecord>`。每次 `ctx.provide()` 都作为一个 effect 执行：

```ts
provide(key: string, value: unknown): Disposer {
  return this.effect(() => {
    if (this.runtime.services.has(key)) {
      throw new Error(`service "${key}" is already provided`)
    }
    const record: ServiceRecord = {
      key,
      value,
      owner: this,
      id: this.runtime.nextServiceId(),
    }
    this.runtime.services.set(key, record)
    const notified = this.runtime.notify(key)
    if (isThenable(notified)) this.runtime.track(notified)

    return () => {
      if (this.runtime.services.get(key) !== record) return
      this.runtime.services.delete(key)
      return this.runtime.notify(key)
    }
  }, `provide(${key})`)
}
```

如果 key 已经被占用，`provide` 在 effect 里抛错；当前插件还在加载阶段，第 3 章的回滚会撤掉它已经做的事。`test/06-service.test.ts` 第三个测试检查同名 service 冲突。

`ctx.get(key)` 在插件激活后读到的，是 `committed` 里登记的那份实例；没有声明的 key 读取当前环境。这里先使用第一种情况，第 12 章会看第二种情况的问题。

## 和真实 Cordis 对照

baseline 同上。真实 Cordis 的 `ctx.provide()` 在 `vendor/cordis/src/reflect.ts` 里同样把自己登记成一个 effect，并在同名 service 已存在时抛错。Cordis 的 service 通常由继承 `Service` 的类提供，通过 `ctx.tools` 这样的属性访问；mini-cordis 使用 `ctx.get('tools')` 按字符串 key 读取。

`ctx.inject(deps, callback)` 在 `vendor/cordis/src/registry.ts` 里是 `ctx.plugin({ inject, apply: callback })` 的简写。mini-cordis 的 `inject` 是字符串数组；真实 Cordis 支持带配置的对象形式，以及隔离作用域。

## 练习

1. 让 provider 在提供 `tools` 之前先登记一个自己的 effect，观察 provider 失败回滚时 consumer 的状态。
2. 给 `ctx.inject` 的 callback 返回值加上清理函数，确认依赖失效时它会被调用。
3. 写一个没有任何插件的程序，用 `ctx.get('tools')` 读取不存在的 service，确认返回 `undefined`。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/06-service.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('依赖缺失时插件等待，provider 就绪后自动加载', async () => {
  const tools = new ToolRegistry()
  const log: string[] = []

  const provider = (ctx: import('../src/runtime.ts').Context) => {
    log.push('provider up')
    ctx.provide('tools', tools)
    ctx.effect(() => () => log.push('provider down'))
  }
  const consumer = {
    inject: ['tools'],
    apply(ctx: import('../src/runtime.ts').Context) {
      log.push('consumer up')
      const registry = ctx.get('tools') as ToolRegistry
      ctx.effect(() => registry.register(runTestsTool))
      ctx.effect(() => () => log.push('consumer down'))
    },
  }

  const app = install(consumer)
  const consumerCtx = app.fiber.children[0].ctx
  assert.equal(consumerCtx.state, 'waiting')
  assert.deepEqual(tools.names(), [])

  app.plugin(provider)
  await app.settle()
  assert.equal(consumerCtx.state, 'active')
  assert.deepEqual(tools.names(), ['run_tests'])
  assert.deepEqual(log, ['provider up', 'consumer up'])
  await app.dispose()
})

test('provider 先加载时 consumer 直接激活', async () => {
  const tools = new ToolRegistry()
  const app = install(
    (ctx) => ctx.provide('tools', tools),
    {
      inject: ['tools'],
      apply(ctx) {
        const registry = ctx.get('tools') as ToolRegistry
        ctx.effect(() => registry.register(runTestsTool))
      },
    },
  )
  await app.settle()
  assert.deepEqual(tools.names(), ['run_tests'])
  await app.dispose()
})

test('同名 service 不能同时由两个 provider 提供', async () => {
  const first = new ToolRegistry()
  const second = new ToolRegistry()
  const app = install((ctx) => ctx.provide('tools', first))

  assert.throws(
    () => app.plugin((ctx) => ctx.provide('tools', second)),
    /already provided/,
  )
  assert.equal(app.fiber.children.length, 1)
  await app.dispose()
})
```
