# mini-cordis（七）：提供者换了

第六篇里 `tools` 只有一个 provider。这一篇把旧的 provider 卸掉，再装一个新的，看看依赖它的插件会经历什么。

## A 换成 B

准备两个工具表 `registryA` 和 `registryB`，以及一个 consumer：

```ts
const consumer = {
  inject: ['tools'],
  apply(ctx: Context) {
    const registry = ctx.get('tools') as ToolRegistry
    ctx.effect(() => registry.register(runTestsTool))
  },
}
```

先装 provider A，再装 consumer：

```ts
const app = install()
const a = app.plugin((ctx) => ctx.provide('tools', registryA))
const consumerCtx = app.plugin(consumer)
await app.settle()
registryA.names() // [ 'run_tests' ]
```

现在调用 `await a.dispose()`。provider A 的 `provide` effect 被撤销，`tools` 从环境里消失。runtime 通知所有依赖 `tools` 的 fiber。consumer 发现自己原来的依赖不可用了：

- 它的清理逻辑执行，`run_tests` 从 `registryA` 中注销；
- fiber 进入 `waiting` 状态，但没有被销毁；
- 它没有向 `registryB` 注册任何东西。

接着安装 provider B：

```ts
app.plugin((ctx) => ctx.provide('tools', registryB))
await app.settle()
consumerCtx.state // 'active'
registryB.names() // [ 'run_tests' ]
```

consumer 的 `apply` 又被执行了一次，这次 `ctx.get('tools')` 返回 registry B，于是它向 B 注册 `run_tests`。

## 视图

Fiber 在开始激活时把依赖对应的 service 记进 `committed`：

```ts
this.committed = new Map(
  this.deps.map((key) => [key, this.runtime.services.get(key)!]),
)
```

provider 的身份记录在 `ServiceRecord.id` 上。运行时环境和 `committed` 不一致时，这个 fiber 需要重新评估：

```ts
onServiceChange(): void | Promise<void> {
  if (this.state === 'disposed') return

  if (this.state === 'active' || this.state === 'loading') {
    if (this.#depsReady() && this.#committedMatches()) return
    const result = this.deactivate()
    if (isThenable(result)) return result.then(() => this.#afterDeactivate())
    return this.#afterDeactivate()
  }

  if (this.state === 'waiting') {
    return this.#afterDeactivate()
  }
}
```

`#afterDeactivate()` 做两件事：依赖齐了就重新 `schedule()`，不齐就把状态留在 `waiting` 并清空 `committed`。对 consumer 来说，provider 从 A 变成 B，就是一次“停用、等待、重新激活”。

真实 Cordis 用 **committed view** 和 **target view** 这两个词区分“激活时提交的依赖实例”和“当前配置下应该使用的实例”。`draft.md` 第 205 行附近描述了 A、B 替换的完整过程，mini-cordis 的 `committed` 是那个概念的简化版：每次重新激活都新建一个对象。

## 启用和激活不是一回事

`waiting` 的 consumer 并不是失败了。它仍然被配置启用了，只是依赖暂时不满足。`draft.md` 把这种状态称为 enabled 但尚未 active。`Context.state` 把这两个概念压在一个字段里，测试里用 `waiting` 表示“插件还在，等依赖”。

`test/07-provider-swap.test.ts` 的两个测试覆盖了这个过程，并检查替换期间 consumer 没有被销毁。

## 和真实 Cordis 对照

`vendor/cordis/src/reflect.ts` 的 `notify()` 在 service 变化时遍历依赖它的 fiber，调用 fiber 的刷新逻辑。真实 Cordis 会同时追踪 enabled、active、loading、unloading 等状态，还处理配置更新和隔离作用域。mini-cordis 只保留本篇用到的部分：`waiting`、`loading`、`active`、`failed`、`disposed`，以及 `committed` 视图。

## 练习

1. 在 consumer 的清理函数里打印 `ctx.get('tools')`，确认清理期间它仍然能拿到旧的 registry A。
2. 连续安装 provider A、B（不卸载 A），观察第二次 `provide` 报错后的状态。
3. 给 provider 增加一个在 `provide` 之后登记的 effect，观察 A 退出时 consumer 清理和 provider 清理的先后顺序。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/07-provider-swap.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

function labelOf(registry: ToolRegistry): string {
  return registry === registryA ? 'A' : 'B'
}

let registryA = new ToolRegistry()
let registryB = new ToolRegistry()

test('provider 从 A 换成 B 时 consumer 先停用，再向 B 重新注册', async () => {
  registryA = new ToolRegistry()
  registryB = new ToolRegistry()
  const log: string[] = []

  const provider = (label: 'A' | 'B', registry: ToolRegistry) => (ctx: import('../src/runtime.ts').Context) => {
    log.push(`${label}:up`)
    ctx.provide('tools', registry)
    ctx.effect(() => () => log.push(`${label}:down`))
  }

  const consumer = {
    inject: ['tools'],
    apply(ctx: import('../src/runtime.ts').Context) {
      const registry = ctx.get('tools') as ToolRegistry
      const label = labelOf(registry)
      log.push(`consumer:${label}:up`)
      ctx.effect(() => {
        const dispose = registry.register(runTestsTool)
        return () => {
          log.push(`unregister:${label}`)
          dispose()
        }
      })
      ctx.effect(() => () => log.push(`consumer:${label}:down`))
    },
  }

  const app = install()
  const a = app.plugin(provider('A', registryA))
  const consumerCtx = app.plugin(consumer)
  await app.settle()

  assert.equal(consumerCtx.state, 'active')
  assert.deepEqual(registryA.names(), ['run_tests'])
  assert.deepEqual(registryB.names(), [])

  await a.dispose()
  await app.settle()
  assert.equal(consumerCtx.state, 'waiting')
  assert.deepEqual(registryA.names(), [])
  assert.deepEqual(registryB.names(), [])

  app.plugin(provider('B', registryB))
  await app.settle()
  assert.equal(consumerCtx.state, 'active')
  assert.deepEqual(registryA.names(), [])
  assert.deepEqual(registryB.names(), ['run_tests'])

  assert.deepEqual(log, [
    'A:up',
    'consumer:A:up',
    'consumer:A:down',
    'unregister:A',
    'A:down',
    'B:up',
    'consumer:B:up',
  ])
  await app.dispose()
})

test('provider 替换期间 consumer 保持 enabled，只是在等待依赖', async () => {
  registryA = new ToolRegistry()
  registryB = new ToolRegistry()
  const consumer = {
    inject: ['tools'],
    apply(ctx: import('../src/runtime.ts').Context) {
      const registry = ctx.get('tools') as ToolRegistry
      ctx.effect(() => registry.register(runTestsTool))
    },
  }

  const app = install()
  const a = app.plugin((ctx) => ctx.provide('tools', registryA))
  const consumerCtx = app.plugin(consumer)
  await app.settle()
  await a.dispose()
  await app.settle()

  assert.equal(consumerCtx.state, 'waiting')
  assert.equal(consumerCtx.disposed, false)
  app.plugin((ctx) => ctx.provide('tools', registryB))
  await app.settle()
  assert.equal(consumerCtx.state, 'active')
  assert.deepEqual(registryB.names(), ['run_tests'])
  await app.dispose()
})
```
