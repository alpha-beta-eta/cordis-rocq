# mini-cordis（十三）：dsh 场景

本章把 mini-cordis 放回最初的问题：dsh 怎样在运行中替换 `tools` provider，而不中断会话和任务。

## 一个小型 harness

`test/13-dsh.test.ts` 的第一个测试里有三个东西：`session` 插件维持会话并持有长期状态；`provider` 插件创建 `ToolRegistry`，用 `ctx.provide('tools', registry)` 提供它；`testRunnerPlugin` 声明 `inject: ['tools']`，向当前 registry 注册 `run_tests`。

运行时先启动 session，再启动 provider A，然后启动 testRunner，由它向 registry A 注册 `run_tests`。通过 registry A 调用 `run_tests` 返回 `all tests passed` 后，卸载 provider A，旧的 `run_tests` 被注销；接着启动 provider B，testRunner 重新激活并向 registry B 注册 `run_tests`。会话保持 `active`，消息内容没有变化，通过 registry B 再次调用 `run_tests` 得到同样结果。

日志里可以看到 `session:start` 只出现一次，`session:end` 只在最后整体退出时出现；`test-runner:register` 出现两次，`test-runner:unregister` 在 provider A 退出和最后整体退出时各出现一次。

session 不依赖 `tools`，替换时不受影响是理所当然的。更难的情况是替换发生时，某次 tool 调用正在执行。

## 执行中的替换

第 0 章的场景里，测试 tool 正在运行时就要换成新实现。mini-cordis 不会中断一个正在执行的函数：JavaScript 没有办法从外部停下一个 Promise，旧调用拿着旧 tool 的引用，会一直运行到结束。runtime 要保证的是另外三件事：

1. 替换开始后，新的调用不再拿到旧 tool；
2. 旧调用依赖的资源（这里是 provider A 的 registry 和它背后的执行环境）在旧调用结束前不被关闭；
3. 新的调用改由 provider B 提供。

第 1 条来自注销：testRunner 停用时先从 registry A 删掉 `run_tests`。第 2 条需要插件配合：testRunner 记下正在执行的调用，disposer 先注销、再返回一个等这些调用结束的 Promise。第 8 章的退出顺序保证 provider A 等 testRunner 的异步清理完成之后，才执行自己的 disposer。第 3 条就是第 7 章的重新激活。

```ts
const inflight = new Set<Promise<string>>()
ctx.effect(function* () {
  const dispose = registry.register({
    ...runTestsTool,
    run: () => {
      const call = runOnce()
      inflight.add(call)
      return call.finally(() => inflight.delete(call))
    },
  })
  yield async () => {
    dispose()                              // 1. 不再接受新调用
    await Promise.allSettled(inflight)     // 2. 等旧调用跑完
  }
})
```

`test/13-dsh.test.ts` 的第二个测试检查日志顺序：旧调用开始、注销、旧调用结束、provider A 停止，之后新调用由 B 完成。是否要等旧调用、要等多久、超时后是否放弃，属于插件自己的策略；runtime 只提供让 provider 等待的退出顺序。真实 dsh 如何处理正在执行的 tool 调用，不在本系列的对照范围内。

## dsh 中的对应位置

dsh 的 `tools` 由插件作为 service 提供；provider 更换时，依赖 `tools` 的插件停用并重新加载，长期运行的 session 和 agent loop 继续。`test/13-dsh.test.ts` 的 `testRunnerPlugin` 展示了这一模式。

dsh 的 `packages/core/tools/src/index.ts` 里，`register()` 用 `ctx.effect(function* () { ... })` 注册 tool 并返回 disposer。实现位置的完整对应与基准见[附录：与真实 Cordis / dsh 的对应](appendix-mapping.md)。dsh 当前版本是 Developer Preview，`SAFETY.zh.md` 说明尚未经过安全审计。

## 系列的机制总结

| 机制 | 保证 |
|---|---|
| `ctx.effect` 返回 disposer | 插件能撤销自己登记过的修改 |
| 逆序清理、generator 逐步 yield | 依赖顺序正确，初始化失败能回滚 |
| `provide` / `inject` 与等待 | 插件只声明依赖，由 runtime 安排加载 |
| `committed` 视图与重新激活 | provider 更换后 consumer 自动跟上 |
| 先撤 service 再清理 | consumer 在 provider 关闭前完成清理 |
| 子 fiber | 长期状态与短生命周期注册分开 |
| 异步 activation | 加载过程中的环境变化不污染结果 |
| 异步 disposer + 退出顺序 | provider 等 consumer 的在途工作收尾后再关闭 |

形式模型把这些性质总结成 revertible effect、reactive coeffect 和 confluence 定理。继续深入可以对照 `vendor/cordis/src/fiber.ts`、`reflect.ts` 和 dsh 的 `packages/core/tools/src/index.ts`，看真实实现里的配置、隔离、异步和错误处理。

## 第四阶段的组装

第 10–13 章完成了最后一个阶段。根块和第 9 章末尾的那个逐行相同，变化全在片段内部：`types/plugin`、`fiber/assert-effect`、`fiber/schedule`（连同 `#finishAsync()`）、`fiber/shutdown` 展开的是第 10 章改写后的版本，`fiber/fields` 带上第 10 章追加的字段，`context/members` 带上第 11 章追加的 `inject()`：

``` {.ts file=src/runtime.ts}
<<types/effect>>

<<types/plugin>>

<<runtime/helpers>>

<<runtime/service-record>>

export class Runtime {
<<runtime/members>>
}

export class Fiber {
<<fiber/fields>>

<<fiber/constructor>>

<<fiber/assert-effect>>

<<fiber/effect>>

<<fiber/teardown>>

<<fiber/spawn>>

<<fiber/adopt>>

<<fiber/fill-record>>

<<fiber/fail-sync>>

<<fiber/schedule>>

<<fiber/provide>>

<<fiber/get>>

<<fiber/service-change>>

<<fiber/withdraw>>

<<fiber/exit>>

<<fiber/shutdown>>

<<fiber/closing>>
}

export class Context {
<<context/members>>
}

<<runtime/install>>
```

## 测试

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/13-dsh.test.ts'
```

``` {.ts file=test/13-dsh.test.ts}
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install, type Context } from '../src/runtime.ts'
import type { Tool } from '../scenarios/tools.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('在运行中替换 tools provider，会话保留，tool 改由新 registry 提供', async () => {
  const log: string[] = []
  const registryA = new ToolRegistry()
  const registryB = new ToolRegistry()
  const sessionMessages: string[] = []

  const session = (ctx: Context) => {
    log.push('session:start')
    ctx.effect(() => {
      sessionMessages.push('user: fix failing test')
      return () => {
        sessionMessages.length = 0
        log.push('session:end')
      }
    })
  }

  const provider = (label: 'A' | 'B', registry: ToolRegistry) => (ctx: Context) => {
    log.push(`provider:${label}:start`)
    ctx.provide('tools', registry)
    ctx.effect(() => () => { log.push(`provider:${label}:stop`) })
  }

  const testRunnerPlugin = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry
      const tool: Tool = {
        ...runTestsTool,
        run: () => {
          log.push('run_tests')
          return 'all tests passed'
        },
      }
      log.push('test-runner:register')
      ctx.effect(function* () {
        const dispose = registry.register(tool)
        yield () => {
          log.push('test-runner:unregister')
          dispose()
        }
      })
    },
  }

  const app = install()
  const sessionCtx = app.plugin(session)
  const providerA = app.plugin(provider('A', registryA))
  app.plugin(testRunnerPlugin)
  await app.settle()

  assert.deepEqual(registryA.names(), ['run_tests'])
  assert.equal(await registryA.get('run_tests')?.run?.(), 'all tests passed')

  await providerA.dispose()
  await app.settle()
  assert.equal(sessionCtx.state, 'active')
  assert.deepEqual(sessionMessages, ['user: fix failing test'])
  app.plugin(provider('B', registryB))
  await app.settle()

  assert.equal(sessionCtx.state, 'active')
  assert.deepEqual(sessionMessages, ['user: fix failing test'])
  assert.deepEqual(registryA.names(), [])
  assert.deepEqual(registryB.names(), ['run_tests'])
  assert.equal(await registryB.get('run_tests')?.run?.(), 'all tests passed')
  assert.deepEqual(log, [
    'session:start',
    'provider:A:start',
    'test-runner:register',
    'run_tests',
    'test-runner:unregister',
    'provider:A:stop',
    'provider:B:start',
    'test-runner:register',
    'run_tests',
  ])

  await app.dispose()
  assert.equal(log.filter((entry) => entry === 'test-runner:unregister').length, 2)
  assert.equal(log.includes('session:end'), true)
  assert.deepEqual(sessionMessages, [])
})

test('tool 调用执行中替换 provider：旧调用跑完，provider 随后关闭，新调用走新 registry', async () => {
  const log: string[] = []
  const registryA = new ToolRegistry()
  const registryB = new ToolRegistry()
  const gates: Array<() => void> = []

  const provider = (label: 'A' | 'B', registry: ToolRegistry) => (ctx: Context) => {
    ctx.provide('tools', registry)
    ctx.effect(() => () => { log.push(`provider:${label}:stop`) })
  }

  const testRunnerPlugin = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry
      const label = registry === registryA ? 'A' : 'B'
      const inflight = new Set<Promise<string>>()
      ctx.effect(function* () {
        const dispose = registry.register({
          ...runTestsTool,
          run: () => {
            log.push(`run:${label}:start`)
            const call = new Promise<void>((resolve) => gates.push(resolve)).then(() => {
              log.push(`run:${label}:done`)
              return 'all tests passed'
            })
            inflight.add(call)
            return call.finally(() => inflight.delete(call))
          },
        })
        yield async () => {
          dispose()
          log.push(`unregister:${label}`)
          await Promise.allSettled(inflight)
        }
      })
    },
  }

  const app = install()
  const providerA = app.plugin(provider('A', registryA))
  app.plugin(testRunnerPlugin)
  await app.settle()

  const oldCall = registryA.get('run_tests')!.run!()
  const swapping = providerA.dispose()
  assert.deepEqual(registryA.names(), [])
  assert.equal(log.includes('provider:A:stop'), false)

  gates.shift()!()
  assert.equal(await oldCall, 'all tests passed')
  await swapping

  app.plugin(provider('B', registryB))
  await app.settle()
  const newCall = registryB.get('run_tests')!.run!()
  gates.shift()!()
  assert.equal(await newCall, 'all tests passed')

  assert.deepEqual(log, [
    'run:A:start',
    'unregister:A',
    'run:A:done',
    'provider:A:stop',
    'run:B:start',
    'run:B:done',
  ])
  await app.dispose()
})
```

## 练习

1. 给 `ToolRegistry` 加一个执行前的 guard 列表，用 `ctx.effect` 登记和撤销 guard，模拟 dsh 的 `tools.guard()`。
2. 给 session 增加一份订阅日志（例如 `onMessage`），在 effect 中登记和撤销；设计一次 provider 替换，确认订阅仍然存活。
