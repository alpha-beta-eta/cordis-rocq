# 附录：与真实 Cordis / dsh 的对应

本附录把真实 Cordis 与 dsh 中的实现位置，对应到本系列已经讲过的机制，以及各章写出的文件（完整版本是第 11 章写出的 `src/11-child-fiber.ts`）。它是读完正文后的索引，不是前置知识地图。基准为 dsh `0.2.3-alpha.4`（commit `da0d9842537f4ce472691d53ad9467eaa5a0b0a8`），内嵌 `@deepseek-ai/cordis` `4.2.0-alpha.3`。

## 实现对应

| 真实实现 | 讲解章节 | mini-cordis 中的对应 |
|---|---|---|
| [`vendor/cordis/src/fiber.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/fiber.ts) 的 `effect()`：执行 `execute`，收集返回的 disposer，释放时按逆序调用，单项 disposer 只生效一次 | 第 1–3 章 | `Fiber.effect()`、`#fillRecord()`、`#runRecord()`、`#teardown()` |
| `fiber.ts` 中子插件作为父 fiber 的一个 effect，随父 fiber 按注册的逆序清理 | 第 2、11 章 | `Fiber.spawn()` 经 `effect()` 注册子 fiber |
| `fiber.ts` 的 `Effect` 类型：支持同步函数、generator、Promise 和异步迭代器；清理时等待异步 disposer | 第 1–3、10 章 | `Fiber.effect()` 处理同步函数和 generator；异步操作写在 `apply` 的 `await` 中，清理时由 `chainTasks()` 等待异步 disposer |
| `fiber.ts` 的 `Fiber`：追踪依赖、加载、激活、卸载和失败回滚，并在依赖变化时重新运行 | 第 2、3、6–11 章 | `Fiber.schedule()`（第 2、6、10 章三个版本）、`deactivate()`、`dispose()`、`#shutdown()`、`#release()`、`#failSync()`、`#finishAsync()` |
| [`vendor/cordis/src/reflect.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/reflect.ts) 的 `provide()`：把服务注册为一个 effect；同名服务已存在时报错；disposer 删除 binding 后等待 direct dependents 完成清理 | 第 6–8 章 | `Fiber.provide()`、`Runtime.removeService()`、`Fiber.#withdrawServices()`、`Fiber.#shutdown()` |
| `reflect.ts` 的 `notify()` 与 fiber 刷新：服务变化时重新求值依赖它的 fiber | 第 6–9 章 | `Runtime.notify()`、`Fiber.onServiceChange()`、`#committedMatches()`、`#afterDeactivate()` |
| [`vendor/cordis/src/registry.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/registry.ts) 的 `ctx.inject(deps, callback)`：`ctx.plugin({ inject, apply: callback })` 的简写，创建子 fiber | 第 11 章 | `Context.inject()`、`Context.plugin()`、`Fiber.spawn()` |
| Cordis 的 `Service` 类与 `ctx.tools` 属性访问；`inject` 支持数组和带配置的对象 | 第 6 章（只讲字符串 key） | `ServiceRecord`、`Fiber.provide()`、`Context.get(key)`；`inject` 使用字符串数组 |
| [dsh `packages/core/tools/src/index.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/packages/core/tools/src/index.ts) 的 `register()`：通过 `ctx.effect(function* () { ... })` 注册 tool，并把 disposer 返回给调用方 | 第 2–3、13 章 | `scenarios/tools.ts` 的 `ToolRegistry.register()` 与 `test/13-dsh.test.ts` 的 `testRunnerPlugin` |
| observational equivalence、quiet 状态与 confluence 结论（形式模型） | 第 4、9、10、12–13 章 | `settle()`、可观察状态断言、`test/04-observe.test.ts`、`test/09-convergence.test.ts`、`test/10-async.test.ts` 的随机延迟测试、`test/12-boundaries.test.ts` |
| 共享状态的独立撤销约定（形式模型前提） | 第 5 章 | `Setting` 的身份注册、`ToolRegistry` 重名回滚 |
| 无环依赖前提（形式模型前提） | 第 9、12 章 | 循环依赖停在 `waiting`、quiet 状态下的顺序无关性比较 |
| emission 边界 | 第 12 章 | 已发出消息不可撤销、disposer 关闭错误对象 |

核心方法索引如下。`Fiber.effect()`、`Context`、`install()` 的起步版见第 1 章；拆出 `Runtime`、`Fiber` 后，`Fiber.effect()`/`#runRecord()`、`#assertCanEffect()`、`#teardown()`、`spawn()`、`#trackClosing()`、`Runtime.track()`/`settle()`、辅助函数 `chainTasks()`/`andThen()`/`andFinally()` 以及 `Context` 与 `install()` 见第 2 章；`#fillRecord()`、`#failSync()` 见第 3 章（第 2 章是不回滚的简化版）；`Runtime.notify()`/`removeService()`、`Fiber.provide()`、`get()`、带依赖的 `schedule()` 与 `#depsReady()` 见第 6 章；`onServiceChange()`（第 6 章是只处理 `waiting` 的简化版）、`#committedMatches()`、`#afterDeactivate()`、最初的 `deactivate()` 见第 7 章；`#withdrawServices()`、共用退出路径的 `deactivate()`、`dispose()`、`#release()`、`#shutdown()` 见第 8 章；异步版本的 `#assertCanEffect()`、`schedule()`、`#finishAsync()`、`#shutdown()` 见第 10 章；`Context.inject()` 见第 11 章。

## 具体差异

- **服务访问**。Cordis 通过 `Service` 类和 `ctx.tools` 属性暴露服务，支持对象形式的配置与隔离作用域；mini-cordis 用字符串 key、`ctx.provide()` 和 `ctx.get(key)`。
- **服务退出**。Cordis 的提供者 disposer 在删除 binding 后等待 direct dependents 清理；mini-cordis 的 `#withdrawServices()` 在停用或卸载开始时先撤走该 fiber 的全部 service，`committed` 视图在 `#release()` 结束前继续提供原实例。
- **异步 effect**。Cordis 的 effect 支持 Promise 与异步迭代器；mini-cordis 的 `ctx.effect()` 处理同步函数与 generator，异步操作写成 `apply` 的 `await`。
- **异步生命周期**。Cordis 完整追踪 enabled、active、loading、unloading 等状态以及配置和 epoch；mini-cordis 用 `#activation` 激活编号、`#stale` 标记和 `waiting/loading/active/failed/disposed` 表示对应过程。
- **同步失败的报告方式**（mini-cordis 自己的取舍，不对应 Cordis 的某处实现）。mini-cordis 在回滚含异步 disposer 时不向 `plugin()` 的调用方报错，只记入 `runtime.errors`（第 3 章的取舍）。
- **形式结论**。mini-cordis 的测试检查具体可观察结果；形式模型给出完整前提和证明。
