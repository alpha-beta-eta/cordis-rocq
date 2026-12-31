# mini-cordis（十三）：dsh 场景

走到这一步，现在终于可以将 mini-cordis 放回最初的问题，dsh 怎样在运行中替换 `tools` provider，而不中断会话和任务。

## 一个小型 harness

`test/13-dsh.test.ts` 的第一个测试里有三个东西，`session` plugin 维持会话并持有长期状态；`provider` plugin 创建 `ToolRegistry`，用 `ctx.provide('tools', registry)` 提供它；`testRunnerPlugin` 声明 `inject: ['tools']`，向当前 registry 注册 `run_tests`。

```text
+--------------------+
| session plugin     |   stays active through provider swaps
+--------------------+

+--------------------+   provides   +----------------------+
| provider A / B     | -----------> | service: 'tools'     |
|                    |              | ToolRegistry A / B   |
+--------------------+              +----------------------+
                                              ^
                                              | inject: ['tools']
                                   +----------------------+
                                   | testRunnerPlugin     |
                                   | registers run_tests  |
                                   +----------------------+
```

测试先启动 session，再启动 provider A，然后启动 testRunner，由它向 registry A 注册 `run_tests`。通过 registry A 调用 `run_tests` 返回 `all tests passed` 后，卸载 provider A，旧的 `run_tests` 被注销；接着启动 provider B，testRunner 重新激活并向 registry B 注册 `run_tests`。会话保持 `active`，消息内容没有变化，通过 registry B 再次调用 `run_tests` 得到同样结果。

日志里可以看到 `session:start` 只出现一次，`session:end` 只在最后整体退出时出现；`test-runner:register` 出现两次，`test-runner:unregister` 在 provider A 退出和最后整体退出时各出现一次。

session 不依赖 `tools`，替换时不受影响是理所当然的。更难的情况是替换发生时，某次 tool 调用正在执行。

## 执行中的替换

把第 0 章的场景再往前推一步，如果替换时，测试 tool 恰好有一次调用正在运行呢？mini-cordis 不会中断一个正在执行的函数，JavaScript 没有办法从外部停下一个 Promise，旧调用拿着旧 tool 的引用，会一直运行到结束。runtime 要保证的是另外三件事：

1. 替换开始后，新的调用不再拿到旧 tool；
2. 旧调用依赖的资源（这里是 provider A 的 registry 和它背后的执行环境）在旧调用结束前不被关闭；
3. 新的调用改由 provider B 提供。

第 1 条来自注销，testRunner 停用时先从 registry A 删掉 `run_tests`。第 2 条需要 plugin 配合，testRunner 记下正在执行的调用，disposer 先注销、再返回一个等这些调用结束的 Promise。第 8 章的退出顺序保证 provider A 等 testRunner 的异步清理完成之后，才执行自己的 disposer。第 3 条就是第 7 章的重新激活。

```text
old call A starts
  |
  +-> unload provider A
        testRunner unregisters run_tests from A
        testRunner waits for inflight call
        provider A waits for testRunner cleanup
  |
  +-> old call A finishes
        testRunner cleanup finishes
        provider A stops
  |
  +-> install provider B
        testRunner activates, registers run_tests in B
  |
  +-> new call B starts, finishes
```

```ts
const inflight = new Set<Promise<string>>();
ctx.effect(function* () {
  const dispose = registry.register({
    ...runTestsTool,
    run: () => {
      const call = runOnce();
      inflight.add(call);
      return call.finally(() => inflight.delete(call));
    },
  });
  yield async () => {
    dispose(); // 1. reject new calls
    await Promise.allSettled(inflight); // 2. wait for old calls to finish
  };
});
```

`test/13-dsh.test.ts` 的第二个测试检查日志顺序，旧调用开始、注销、旧调用结束、provider A 停止，之后新调用由 B 完成。是否要等旧调用、要等多久、超时后是否放弃，属于 plugin 自己的策略；runtime 只提供让 provider 等待的退出顺序。真实 dsh 如何处理正在执行的 tool 调用，不在本系列的对照范围内。

## dsh 中的对应位置

dsh 的 `tools` 由 plugin 作为 service 提供；provider 更换时，依赖 `tools` 的 plugin 停用并重新加载，长期运行的 session 和 agent loop 继续。`test/13-dsh.test.ts` 的 `testRunnerPlugin` 展示了这一模式。

dsh 的 `packages/core/tools/src/index.ts` 里，`register()` 用 `ctx.effect(function* () { ... })` 注册 tool 并返回 disposer。实现位置的完整对应与基准见[附录：与真实 Cordis / dsh 的对应](appendix-mapping.md)。dsh 当前版本是 Developer Preview，`SAFETY.zh.md` 说明尚未经过安全审计。

## 系列的机制总结

| 机制                           | 保证                                        |
|--------------------------------|---------------------------------------------|
| `ctx.effect` 返回 disposer     | plugin 能撤销自己注册过的修改               |
| 逆序清理、generator 逐步 yield | 后建立的先撤销，初始化失败能回滚            |
| `provide` / `inject` 与等待    | plugin 只声明依赖，由 runtime 安排加载      |
| `committed` 视图与重新激活     | provider 更换后 consumer 自动跟上           |
| 先撤 service 再清理            | consumer 在 provider 关闭前完成清理         |
| 子 fiber                       | 长期状态与短生命周期注册分开                |
| 异步加载与过期取消             | 加载过程中的环境变化不污染结果              |
| 异步 disposer + 退出顺序       | provider 等 consumer 的在途工作收尾后再关闭 |

形式模型把这些性质总结成 revertible effect、reactive coeffect 和 confluence 定理。继续深入可以对照 `vendor/cordis/src/fiber.ts`、`reflect.ts` 和 dsh 的 `packages/core/tools/src/index.ts`，看真实实现里的配置、隔离、异步和错误处理。

这些机制应当都在第 11 章写出的 `src/11-child-fiber.ts` 里。

## 测试

测试导入第 11 章的 `src/11-child-fiber.ts`。

```sh
node --test test/13-dsh.test.ts
```


## 练习

1. 给 `ToolRegistry` 加一个执行前的 guard 列表，用 `ctx.effect` 注册和撤销 guard，模拟 dsh 的 `tools.guard()`。
2. 给 session 增加一个订阅日志（例如 `onMessage`），在 effect 中注册和撤销；设计一次 provider 替换，确认订阅仍然存活。
