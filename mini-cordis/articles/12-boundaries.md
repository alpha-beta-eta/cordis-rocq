# mini-cordis（十二）：边界与保障

前面各章逐步增加保证。这些保证都有边界和例外，有些约定可以被故意违反，有些机制本身也超出模型的保护范围。

## `ctx.get` 的读取语义

下面的 plugin 不声明 `inject`，只在加载时读一次 `tools`，读到了就注册：

```ts
const consumer = app.plugin({
  apply(ctx) {
    const registry = ctx.get('tools') as ToolRegistry | undefined;
    if (registry) ctx.effect(() => registry.register(runTestsTool));
  },
});
```

如果加载时 registry A 存在，这次注册通过 `ctx.effect()` 注册，之后 provider A 卸载、provider B 安装，plugin 没有声明依赖，保持 `active`，A 里的注册留着，B 里没有 `run_tests`。这是缺少 `inject` 造成的边界。

```text
load (tools -> A):
  consumer: active  [deps: none]
  ctx.get('tools') -> A; registers run_tests in A
  A: [run_tests]    B: []

unload A:
  tools -> none
  consumer not notified (no inject), still active
  A: [run_tests]    B: []

install B (tools -> B):
  consumer not notified, still active
  A: [run_tests]    B: []        <-- stale registration stays in A
```

另一个独立的问题是绕过 `ctx.effect()` 直接修改对象，这种修改没有恢复记录，卸载后会留下，第 5 章已经讨论过。`test/12-boundaries.test.ts` 的第一个测试展示缺少 `inject` 的结果。

## disposer 关闭了错误对象

Runtime 能做的只有调用 plugin 提交的函数。这个 plugin：

```ts
ctx.effect(() => {
  log.push('open:actual');
  return () => wrong.close();
});
```

清理时 `wrong` 被关闭，`actual` 仍然开着。对象是否正确由 plugin 作者负责。

## 循环依赖

两个 plugin 互相声明依赖：

```ts
const app = install(
  {
    inject: ['b'],
    apply(ctx) {
      ctx.provide('a', 1);
    },
  },
  {
    inject: ['a'],
    apply(ctx) {
      ctx.provide('b', 1);
    },
  },
);
```

第一个 plugin 等 `b`，第二个 plugin 等 `a`，谁都不会先动，两个 fiber 都停在 `waiting`。`test/12-boundaries.test.ts` 检查了这个状态。如何拆分 plugin，如何让依赖无环，只能由作者来决策。

## emission

effect 里打开的资源通过关闭操作撤销；已经发出的消息留在外部：

```ts
ctx.effect(() => {
  sent.push('hello');
  return () => {};
});
```

卸载 plugin 后 `sent` 里仍然有 `'hello'`。这类操作叫 *emission*，HTTP 响应、写进数据库的记录、发给另一个进程的消息。要应对它们的后果，只能靠延迟发送（确认不会撤销后再发出）或业务层面的补偿；runtime 无法收回已经发出的内容。

## 清理中的异常

disposer 报错时，同一次清理中剩下的 disposer 仍然要执行。如第 2 章所述，`chainTasks()` 会记录第一个错误，等所有任务跑完后再抛给调用方；`dispose()` 和 `deactivate()` 在抛出之前仍会完成自己状态和父子关系的清理。测试分别覆盖同步报错和异步拒绝。

## 小结

归纳起来，依赖用 `inject` 声明完整、依赖无环、所有修改都经 `ctx.effect()` 注册、disposer 撤销的正是自己打开的东西、不可撤回的输出另行处理。这些正是第 9 章提到的 confluence 前提；满足它们时，dynamic composition 才能按预期工作。

## 测试

测试直接导入第 11 章的 `src/11-child-fiber.ts`。

```sh
node --test test/12-boundaries.test.ts
```


## 练习

1. 写两个 plugin 在 disposer 里读取 `ctx.get('tools')`，一个声明 `inject: ['tools']`，一个不声明。卸载 provider A 再装上 B，比较两者各自读到 A、B 还是 `undefined`，并用第 8 章的 `committed` 视图解释差异。
2. 把正文中的循环依赖改成三个 plugin，观察安装顺序是否影响它们最终都停在 `waiting`。
