# mini-cordis（六）：服务和依赖

前面的插件都是独立的。一个插件把 tool 注册到 `ToolRegistry`，这个 registry 是测试代码创建好再传给插件的。本章让插件把 registry 或者其他能力提供给别的插件使用。

## 提供与使用

`ctx.provide(name, value)` 把一个有名字的值放进共享环境，返回撤销它的 disposer。插件用 `inject: ['name']` 声明依赖，等依赖可用时才执行。`ctx.inject(['name'], callback)` 是创建子 fiber 的简写，第 11 章展开；本章只用 `inject` 字段。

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

`tools` 是 service 的 key，`ctx.provide('tools', tools)` 把这个值绑定到 key 上。consumer 的 `inject: ['tools']` 不包含值本身，只声明“需要这个 key”；provider 提供该 key 对应的值。

## 依赖等待

安装 consumer 时，如果还没有 provider：

```ts
const app = install(consumer)
const consumerCtx = app.fiber.children[0].ctx
consumerCtx.state // 'waiting'
```

consumer 的 `apply` 没有执行，工具表是空的。等 `app.plugin(provider)` 把 `tools` 放进环境后，runtime 会通知依赖 `tools` 的 fiber，consumer 随即进入 `loading` 状态并执行一次 `apply`：

```ts
app.plugin(provider)
await app.settle()
consumerCtx.state // 'active'
tools.names() // [ 'run_tests' ]
```

反过来先装 provider 再装 consumer，consumer 也会直接激活。安装顺序不影响结果。

## runtime 表示

Fiber 除了自己的 effect 列表，还保存 `deps` 和一份 `committed` 视图。`committed` 保存 fiber 本次激活时实际拿到的依赖实例，用来判断 provider 更换后是否需要重新加载，也供清理期间读取；第 7 章会展开它的更新方式。`Runtime` 维护 `services: Map<string, ServiceRecord>`，记录、通知和清理服务都由它处理：

``` {.ts #runtime/service-record}
interface ServiceRecord {
  key: string
  value: unknown
  owner: Fiber
  id: number
}
```

``` {.ts #runtime/runtime-class}
export class Runtime {
  readonly services = new Map<string, ServiceRecord>()
  readonly fibers = new Set<Fiber>()
  readonly errors: unknown[] = []

  #pending = new Set<Promise<unknown>>()
  #nextServiceId = 1
  #nextContextId = 1

  nextServiceId(): number {
    return this.#nextServiceId++
  }

  nextContextId(): number {
    return this.#nextContextId++
  }

  track<T extends void | Promise<void>>(task: T): T {
    if (!isThenable(task)) return task
    const safe = Promise.resolve(task).then(
      () => {},
      (error) => {
        this.errors.push(error)
      },
    )
    this.#pending.add(safe)
    void safe.finally(() => this.#pending.delete(safe))
    return task
  }

  async settle(): Promise<void> {
    while (this.#pending.size) {
      const batch = [...this.#pending]
      await Promise.allSettled(batch)
    }
  }

  notify(key: string): void | Promise<void> {
    let task: void | Promise<void>
    for (const fiber of [...this.fibers]) {
      if (fiber.state === 'disposed' || !fiber.deps.includes(key)) continue
      let result: void | Promise<void>
      try {
        result = fiber.onServiceChange()
      } catch (error) {
        fiber.recordError(error)
        continue
      }
      if (isThenable(result)) {
        const safe = Promise.resolve(result).catch((error) => {
          fiber.recordError(error)
        })
        task = task ? task.then(() => safe) : safe
      }
    }
    return task
  }

  removeService(record: ServiceRecord): void | Promise<void> {
    if (this.services.get(record.key) !== record) return
    this.services.delete(record.key)
    return this.notify(record.key)
  }
}
```

每次 `ctx.provide()` 都作为一个 effect 执行：

``` {.ts #fiber/provide}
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

      return () => this.runtime.removeService(record)
    }, `provide(${key})`)
  }
```

如果 key 已经被占用，`provide` 在 effect 里抛错；当前插件还在加载阶段，第 3 章的回滚会撤掉它已经做的事。

`ctx.get(key)` 在插件激活后读到的，是 `committed` 里登记的那份实例；没有声明的 key 读取当前环境。这里先使用第一种情况，第 12 章会看第二种情况的问题。

## 测试

``` {.ts file=test/06-service.test.ts}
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
  assert.equal(app.runtime.fibers.size, 1)
  await app.dispose()
})
```

## 练习

1. 让 provider 在提供 `tools` 之前先登记一个自己的 effect，观察 provider 失败回滚时 consumer 的状态。
2. 给 consumer 增加第二个依赖（例如 `config`），只在提供一个 service 时观察 `waiting`，补齐两个后再观察激活。
