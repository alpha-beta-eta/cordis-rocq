# mini-cordis（十一）：子 fiber

一个插件可能既维护长期状态，又需要注册依赖别的服务的 tool。这两类事情的生命周期不同，本章把它们分到不同层。

## 连接与 tool 注册

假设一个插件有一个聊天连接，同时向 `tools` 注册 `run_tests`：

```ts
const outer = (ctx: Context) => {
  ctx.effect(() => connectChat())
  ctx.inject(['tools'], (toolCtx) => {
    const registry = toolCtx.get('tools') as ToolRegistry
    toolCtx.effect(() => registry.register(runTestsTool))
  })
}
```

如果写成一个大插件 `inject: ['tools']`，那么 `tools` provider 从 A 换成 B 时，整个插件的 `apply` 会重新执行。第 7 章的重载会把连接也关掉再重连，即使连接和 tool 注册没有关系。

`ctx.inject(['tools'], callback)` 创建了一个**子 fiber**。外层 fiber 负责连接，子 fiber 负责依赖 `tools` 的那部分。`tools` 变化时，runtime 只通知依赖 `tools` 的子 fiber；外层 fiber 不在依赖列表里，连接保持不动。

## 生命周期的归属

Fiber 的 `children` 数组保存子 fiber。第 2 章的 `#teardown()` 先清理 children，再清理自己的 effects。这样外层插件退出时，先撤销所有子 fiber 的注册，再断开连接。

`test/11-child-fiber.test.ts` 记录了这个过程：provider 替换只让子 fiber 撤销旧注册并向新 registry 重新注册，连接只建立一次；外层插件退出时，子 fiber 先撤销注册，再断开连接。

`Fiber` 的字段、依赖判断和创建子 fiber 的部分如下：

``` {.ts #fiber/core}
export class Fiber {
  readonly id: number
  readonly ctx: Context
  readonly runtime: Runtime
  readonly parent: Fiber | null
  readonly children: Fiber[] = []
  readonly deps: string[]
  readonly apply: ((ctx: Context) => PluginResult) | null
  readonly name: string

  state: FiberState
  error: unknown
  committed = new Map<string, ServiceRecord>()

  #effects: EffectRecord[] = []
  #activation = 0
  #stale = false
  #run: Promise<void> | null = null

  constructor(
    runtime: Runtime,
    parent: Fiber | null,
    apply: ((ctx: Context) => PluginResult) | null,
    deps: string[],
    name: string,
  ) {
    this.runtime = runtime
    this.parent = parent
    this.apply = apply
    this.deps = deps
    this.name = name
    this.id = runtime.nextContextId()
    this.ctx = new Context(runtime, this)
    if (parent === null) {
      this.state = 'active'
    } else {
      this.state = 'waiting'
      runtime.fibers.add(this)
    }
  }

  get effects(): readonly EffectRecord[] {
    return this.#effects
  }

  #depsReady(): boolean {
    return this.deps.every((key) => this.runtime.services.has(key))
  }

  #committedMatches(): boolean {
    return this.deps.every((key) => this.committed.get(key) === this.runtime.services.get(key))
  }

  #detach(): void {
    this.runtime.fibers.delete(this)
    if (this.parent) {
      const index = this.parent.children.indexOf(this)
      if (index >= 0) this.parent.children.splice(index, 1)
    }
  }
```

`#detach()` 把 fiber 从 `runtime.fibers` 和父 fiber 的 `children` 中移除；卸载、失败回滚和重新激活失败都用它收尾。

子 fiber 通过 `spawn()` 创建并挂到父 fiber 下：

``` {.ts #fiber/spawn}
  spawn(plugin: Plugin): Context {
    if (this.state === 'disposed') throw new Error('context is already disposed')
    if (this.#stale) throw CANCELLED

    const apply = typeof plugin === 'function' ? plugin : plugin.apply
    const deps = [...(plugin.inject ?? [])]
    const name = plugin.name || apply.name || 'anonymous'

    const child = new Fiber(this.runtime, this, apply, deps, name)
    this.children.push(child)
    try {
      const result = child.schedule()
      if (isThenable(result)) this.runtime.track(result)
    } catch (error) {
      const index = this.children.indexOf(child)
      if (index >= 0) this.children.splice(index, 1)
      this.runtime.fibers.delete(child)
      throw error
    }
    return child.ctx
  }
```

`Context` 的构造函数创建或接收 fiber，其余方法转发给所在 fiber 或 runtime：

``` {.ts #context/base}
export class Context {
  readonly id: number
  readonly runtime: Runtime
  readonly fiber: Fiber

  constructor(runtime?: Runtime, fiber?: Fiber) {
    this.runtime = runtime ?? new Runtime()
    this.fiber = fiber ?? new Fiber(this.runtime, null, null, [], 'root')
    this.id = this.fiber.id
  }

  get state(): FiberState {
    return this.fiber.state
  }

  get disposed(): boolean {
    return this.fiber.state === 'disposed'
  }

  effect(execute: () => EffectResult, label?: string): Disposer {
    return this.fiber.effect(execute, label)
  }
```

``` {.ts #context/rest}
  provide(key: string, value: unknown): Disposer {
    return this.fiber.provide(key, value)
  }

  get(key: string): unknown {
    return this.fiber.get(key)
  }

  plugin(plugin: Plugin): Context {
    return this.fiber.spawn(plugin)
  }

  inject(deps: readonly string[], callback: (ctx: Context) => PluginResult): Context {
    return this.plugin({ inject: deps, apply: callback })
  }

  dispose(): void | Promise<void> {
    return this.fiber.dispose()
  }

  settle(): Promise<void> {
    return this.runtime.settle()
  }
}
```

`install` 创建根 context，再把传入的插件挂上去：

``` {.ts #runtime/install}
export function install(...plugins: Plugin[]): Context {
  const root = new Context()
  for (const plugin of plugins) root.plugin(plugin)
  return root
}
```

## 拆分的依据

把哪些逻辑放在同一个 fiber，取决于这些逻辑的启停是否总是一起发生。一起启动、一起停止的 effect 留在同一层；需要随其他 service 独立重载的部分放到子 fiber。

这就是 fiber 粒度问题：子 fiber 和顶层插件都是带依赖的 fiber，区别在于父节点是创建它的 fiber。

## 测试

``` {.ts file=test/11-child-fiber.test.ts}
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install, type Context } from '../src/runtime.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('子 fiber 随 tools 替换，外层连接保持不动', async () => {
  const registryA = new ToolRegistry()
  const registryB = new ToolRegistry()
  const log: string[] = []
  let connections = 0

  const outer = (ctx: Context) => {
    log.push('connect')
    ctx.effect(() => {
      connections += 1
      return () => {
        connections -= 1
        log.push('disconnect')
      }
    })
    ctx.inject(['tools'], (toolCtx) => {
      const registry = toolCtx.get('tools') as ToolRegistry
      log.push('register:tool')
      toolCtx.effect(() => {
        const dispose = registry.register(runTestsTool)
        return () => {
          log.push('unregister:tool')
          dispose()
        }
      })
    })
  }

  const app = install()
  const a = app.plugin((ctx) => ctx.provide('tools', registryA))
  const outerCtx = app.plugin(outer)
  await app.settle()

  assert.equal(connections, 1)
  assert.deepEqual(registryA.names(), ['run_tests'])
  assert.deepEqual(log, ['connect', 'register:tool'])

  await a.dispose()
  await app.settle()
  assert.equal(connections, 1)
  assert.deepEqual(registryA.names(), [])
  assert.equal(log.includes('disconnect'), false)

  app.plugin((ctx) => ctx.provide('tools', registryB))
  await app.settle()
  assert.equal(connections, 1)
  assert.deepEqual(registryB.names(), ['run_tests'])
  assert.equal(log.filter((entry) => entry === 'connect').length, 1)

  await outerCtx.dispose()
  await app.settle()
  assert.equal(connections, 0)
  assert.deepEqual(registryB.names(), [])
  assert.deepEqual(log, [
    'connect',
    'register:tool',
    'unregister:tool',
    'register:tool',
    'unregister:tool',
    'disconnect',
  ])
  await app.dispose()
})

test('父插件退出时先清理子 fiber，再清理父插件的资源', async () => {
  const log: string[] = []
  const app = install()
  const parent = app.plugin((ctx) => {
    ctx.effect(() => () => log.push('parent effect'))
    ctx.inject(['service'], (child) => {
      child.effect(() => () => log.push('child effect'))
    })
    ctx.effect(() => () => log.push('parent effect 2'))
  })
  app.plugin((ctx) => ctx.provide('service', true))
  await app.settle()
  assert.equal(parent.fiber.children[0].state, 'active')

  await parent.dispose()
  assert.deepEqual(log, ['child effect', 'parent effect 2', 'parent effect'])
  assert.equal(parent.fiber.children.length, 0)
  await app.dispose()
})
```

## 练习

1. 在外层插件里再增加一个 `ctx.inject(['missing'], ...)`，确认父插件退出时等待中的子 fiber 也被销毁。
2. 比较两种写法在外层连接上的日志差异：整个插件声明 `inject: ['tools']` vs 使用子 fiber。
3. 给 `ctx.inject` 的 callback 返回值加上清理函数，确认依赖失效时它会被调用。
