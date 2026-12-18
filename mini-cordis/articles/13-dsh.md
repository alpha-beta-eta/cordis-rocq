# mini-cordis（十三）：回到 dsh

这一篇把 mini-cordis 放回最初的问题：dsh 怎样在运行中替换 `tools` provider，而不中断会话和任务。

## 一个小型 harness

`test/13-dsh.test.ts` 里有三个东西：

- `session` 插件：维持会话，持有长期状态；
- `provider` 插件：创建 `ToolRegistry`，用 `ctx.provide('tools', registry)` 提供它；
- `testRunnerPlugin`：声明 `inject: ['tools']`，向当前 registry 注册 `run_tests`。

运行过程：

1. 启动 session；
2. 启动 provider A；
3. 启动 testRunner，它向 registry A 注册 `run_tests`；
4. 通过 registry A 调用 `run_tests`，返回 `all tests passed`；
5. 卸载 provider A，旧的 `run_tests` 被注销；
6. 启动 provider B；
7. testRunner 重新激活，向 registry B 注册 `run_tests`；
8. 会话仍然处于 `active`，消息内容没有变化；
9. 通过 registry B 再次调用 `run_tests`。

日志里可以看到 `session:start` 只出现一次，`session:end` 只在最后整体退出时出现；`test-runner:register` 和 `test-runner:unregister` 各出现两次。

## 对照 dsh

dsh 的 `packages/core/tools/src/index.ts` 里，工具注册由 `register()` 完成，它内部使用 `ctx.effect(function* () { ... })`，并把 disposer 返回给调用方。这和 mini-cordis 里 `ctx.effect(() => registry.register(tool))` 的形状相同：注册操作交出撤销办法，effect 在 fiber 卸载时清理它。

dsh 的 `tools` 是一个 service，provider 由插件提供。更换 provider 时，依赖 `tools` 的插件会被停用和重新加载；长期运行的 session 和 agent loop 不依赖 `tools` 的变化，因此可以继续。`draft.md` 第 62 行以后介绍了 dsh 的 pre-execute、guard、post-execute 等 tool 执行阶段，以及 session 的事件日志；这些是 mini-cordis 没有实现的 harness 外围部分。

`draft.md` 第 298 行给出了本文的 baseline：dsh `0.2.3-alpha.4`（commit `da0d9842537f4ce472691d53ad9467eaa5a0b0a8`）与内嵌 `@deepseek-ai/cordis` `4.2.0-alpha.3`。实际 dsh 还支持通过 `setRoot()` 更换底层 root registry，这条路径保留已有的注册，和通过卸载 provider 替换 `tools` 的路径不同。

dsh 当前版本是 Developer Preview，`SAFETY.md` 说明尚未经过安全审计；这里只讨论架构和生命周期设计，不代表可以直接用于生产环境。

## 这个系列留下了什么

mini-cordis 最终实现的核心机制可以列成一张表：

| 机制 | 对应的保证 |
|---|---|
| `ctx.effect` 返回 disposer | 修改能被撤销 |
| 逆序清理、generator 逐步 yield | 依赖顺序正确，失败能回滚 |
| `provide` / `inject` 与等待 | 插件只声明依赖，由 runtime 安排加载 |
| `committed` 视图与重新激活 | provider 更换后 consumer 自动跟上 |
| 先撤服务再清理 | 使用者在 provider 关闭前完成清理 |
| 子 fiber | 长期状态与短生命周期注册分开 |
| 异步 activation 编号 | 加载过程中的环境变化不会污染结果 |

形式模型把这些性质总结成 revertible effect、reactive coeffect 和 confluence 定理，见 `../draft.md` 的附录。读者若想继续深入，可以对照 `vendor/cordis/src/fiber.ts`、`reflect.ts` 和 dsh 的 `packages/core/tools/src/index.ts`，看真实实现怎样处理这里被简化的配置、隔离、异步和错误情况。

## 练习

1. 给 `ToolRegistry` 加一个执行前的 guard 列表，用 `ctx.effect` 登记和撤销 guard，模拟 dsh 的 `tools.guard()`。
2. 把 session 改成也会在卸载时撤销自己的订阅；设计一次 provider 替换，确认订阅仍然存活。
3. 阅读 `draft.md` 的适用边界，挑一条（例如循环依赖）在 mini-cordis 里写一个测试固定当前行为，并注明如果加入检测应该在哪里报错。

---

## 附：本章测试源码

下面是本章生成到 `test/` 的完整测试源码。

<!-- tangle: test/13-dsh.test.ts -->
```ts
import assert from 'node:assert/strict'
import { test } from 'node:test'

import { install, type Context } from '../src/runtime.ts'
import type { Tool } from '../scenarios/tools.ts'
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts'

test('在运行中替换 tools provider，会话保留，tool 改由新 registry 提供', async () => {
  const log: string[] = []
  const registryA = new ToolRegistry()
  const registryB = new ToolRegistry()
  const sessionMessages = ['user: fix failing test']

  const session = (ctx: Context) => {
    log.push('session:start')
    ctx.effect(() => () => log.push('session:end'))
  }

  const provider = (label: 'A' | 'B', registry: ToolRegistry) => (ctx: Context) => {
    log.push(`provider:${label}:start`)
    ctx.provide('tools', registry)
    ctx.effect(() => () => log.push(`provider:${label}:stop`))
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
      ctx.effect(() => {
        const dispose = registry.register(tool)
        return () => {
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
  assert.equal(log.includes('session:end'), true)
})
```
