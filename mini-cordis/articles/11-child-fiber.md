# mini-cordis（十一）：子 fiber

一个插件可能既维护长期状态，又需要注册依赖别的服务的 tool。这两类事情的生命周期不同，这一篇把它们分到不同层。

## 连接和 tool 注册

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

## 谁的生命周期归谁

Fiber 的 `children` 数组保存子 fiber。清理一个 fiber 时，`#teardown()` 先清理 children，再清理自己的 effects：

```ts
const children = this.children.splice(0).reverse()
const effects = this.#effects.splice(0).reverse()
const tasks: Array<() => void | Promise<void>> = []
for (const child of children) tasks.push(() => child.dispose())
for (const record of effects) tasks.push(() => this.#runRecord(record))
return chainTasks(tasks)
```

这样外层插件退出时，先撤销所有子 fiber 的注册，再断开连接。

`test/11-child-fiber.test.ts` 验证：

- 初始安装：连接建立一次，子 fiber 向 registry A 注册 `run_tests`；
- 卸载 provider A：只有子 fiber 撤销注册，连接计数仍为 1；
- 安装 provider B：子 fiber 重新注册到 B，连接没有重建；
- 退出外层插件：子 fiber 先撤销 B 中的注册，再断开连接。

## 拆分的依据

把哪些逻辑放在同一个 fiber，取决于这些逻辑的启停是否总是一起发生：

- 一起启动、一起停止的 effect 留在同一层；
- 需要随其他 service 独立重载的部分放到子 fiber。

这正是 draft 第 255 行附近讨论的 fiber 粒度问题。子 fiber 不必是另一种机制，它和顶层插件一样是一个带依赖的 fiber，只是父节点是创建它的 fiber。

## 和真实 Cordis 对照

`vendor/cordis/src/registry.ts` 里 `ctx.inject()` 就是 `ctx.plugin({ inject, apply: callback })` 的简写，因此子 fiber 和普通插件使用同一套创建流程。真实 Cordis 中 fiber 可以随依赖变化经历多轮加载和停用；draft 把这种与线程、协程无关的生命周期结构称为 **fiber**。

mini-cordis 把 children 统一放在 effects 之前清理，这比真实 Cordis 中“子插件作为父 fiber 的一个 effect 按登记顺序撤销”更简单；两类资源有交叉依赖时需要更细的安排。

## 练习

1. 在外层插件里再增加一个 `ctx.inject(['missing'], ...)`，确认父插件退出时等待中的子 fiber 也被销毁。
2. 让子 fiber 的 callback 返回一个 disposer，代替 `toolCtx.effect()`，确认它也被收集。
3. 比较两种写法在外层连接上的日志差异：整个插件声明 `inject: ['tools']` vs 使用子 fiber。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/11-child-fiber.test.ts -->
```ts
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
  assert.equal(log.filter((entry) => entry === 'register:tool').length, 2)
  assert.equal(log.filter((entry) => entry === 'unregister:tool').length, 2)
  await app.dispose()
})

test('父插件退出时先清理子 fiber，再清理父插件的资源', async () => {
  const log: string[] = []
  const app = install()
  const parent = app.plugin((ctx) => {
    ctx.effect(() => () => log.push('parent effect'))
    ctx.inject(['missing'], () => {})
    ctx.effect(() => () => log.push('parent effect 2'))
  })
  await app.settle()
  assert.equal(parent.fiber.children[0].state, 'waiting')

  await parent.dispose()
  assert.deepEqual(log, ['parent effect 2', 'parent effect'])
  assert.equal(parent.fiber.children.length, 0)
})
```
