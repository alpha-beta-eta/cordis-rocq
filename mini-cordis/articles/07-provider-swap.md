# mini-cordis（七）：provider 替换

第 6 章的 `onServiceChange()` 只唤醒处在 `waiting` 的 fiber，这种情况下，当 provider 卸掉之后，已经激活的 consumer 不会有有任何反应，仍是 `active`，注册在旧工具表里的 `run_tests` 也留在那里。要让 consumer 跟随 provider 的变化，旧 provider 卸掉时得停用它、让它切换到 `waiting` 状态，待新 provider 装上后再重新激活。

## A 到 B 的替换

准备两个工具表 `registryA` 和 `registryB`，它们都提供 service `tools`，以及一个 inject `tools` 的 consumer：

```ts
const consumer = {
  inject: ['tools'],
  apply(ctx: Context) {
    const registry = ctx.get('tools') as ToolRegistry;
    ctx.effect(() => registry.register(runTestsTool));
  },
};
```

先装 provider A，再装 consumer：

```ts
const app = install();
const a = app.plugin((ctx) => ctx.provide('tools', registryA));
const consumerCtx = app.plugin(consumer);
await app.settle();
registryA.names(); // [ 'run_tests' ]
```

现在调用 `await a.dispose()`。provider A 的 `provide` effect 被撤销，`tools` 从环境里消失，runtime 通知所有依赖 `tools` 的 fiber。consumer 的清理逻辑执行，`run_tests` 从 `registryA` 中注销；fiber 进入 `waiting` 状态，但没有被销毁，也没有向 `registryB` 注册任何东西。

接着安装 provider B：

```ts
app.plugin((ctx) => ctx.provide('tools', registryB));
await app.settle();
consumerCtx.state; // 'active'
registryB.names(); // [ 'run_tests' ]
```

consumer 的 `apply` 又被执行了一次，这次 `ctx.get('tools')` 返回 registry B，于是它向 B 注册 `run_tests`。

整个替换过程中 consumer 的状态和两张工具表的变化如下：

```text
   +--------+   dispose A    +---------+   install B    +--------+
   | active | -------------> | waiting | -------------> | active |
   +--------+                +---------+                +--------+
        |                         |                         |
        | cleanup                 | nothing                 | apply again
        v                         v                         v
   A: [run_tests] -> []      A: []  B: []           A: []  B: [run_tests]

   tools -> registryA        tools -> none            tools -> registryB
```

## 视图

Fiber 在开始激活时把依赖对应的 service 记进 `committed`。每次 `provide` 都会新建一个 `ServiceRecord`，这个对象自身代表 provider 的这一次提供；环境里的记录和 `committed` 里的不是同一个对象时，这个 fiber 需要重新评估：

``` {.ts #fiber/service-change .redefine}
// export class Fiber {
  #committedMatches(): boolean {
    return this.deps.every((key) => this.committed.get(key) === this.runtime.services.get(key));
  }

  onServiceChange(): void | Promise<void> {
    if (this.state === 'disposed') return;
    if (this.state === 'active' || this.state === 'loading') {
      if (this.#depsReady() && this.#committedMatches()) return;
      return andThen(this.deactivate(), () => this.#afterDeactivate());
    }
    if (this.state === 'waiting') return this.#afterDeactivate();
  }

  #afterDeactivate(): void | Promise<void> {
    if (this.state !== 'waiting') return;
    if (this.#depsReady()) return this.schedule();
    this.state = 'waiting';
    this.committed.clear();
  }
// }
```

`#committedMatches()` 逐个比较 `committed` 里的记录和环境当前的记录。其比较的是 `ServiceRecord` 对象，所以即使新 provider 提供的值恰好和旧值相同，也算作是一次更换。

已激活的 fiber 发现不一致时，先 `deactivate()` 清理掉这次激活的 effect，再由 `#afterDeactivate()` 决定下一步，依赖满足了就重新 `schedule()`，不满足就停在 `waiting` 并清空 `committed`。对 consumer 来说，provider 从 A 变成 B，就是观察到一次“停用、等待、重新激活”。

`deactivate()` 和第 2 章的 `dispose()` 相似，逆序清理这次激活注册的 effect，只是终点是 `waiting`，且将 fiber 留在树上。清理结束后清空 `committed`，清理期间如果有人调用了 `dispose()`，状态已经是 `disposed`，就不再改回 `waiting`。已经有 deactive 在进行时，直接返回那次 deactive：

``` {.ts #fiber/exit .append}
// export class Fiber {
  deactivate(): void | Promise<void> {
    if (this.state === 'disposed' || this.state === 'waiting') return;
    if (this.#closing) return this.#closing;
    return this.#trackClosing(
      andFinally(
        () => this.#teardown(),
        () => {
          this.committed.clear();
          if (this.state !== 'disposed') this.state = 'waiting';
        },
      ),
    );
  }
// }
```

`#afterDeactivate()` 实际上只在 fiber 处于 `waiting` 时动手。停用可能是异步的，清理期间 fiber 还会收到别的通知，好几条通知最后都会走到这里，第一条把 fiber 重新调度出 `waiting` 之后，其余的就什么也不能做，`apply` 也不会被并发执行两次。

真实 Cordis 用 *committed view* 和 *target view* 这两个词区分“激活时提交的依赖实例”和“当前配置下应该使用的实例”。mini-cordis 的 `committed` 对应这个概念，每次重新激活时新建一个依赖映射；但是 mini-cordis 不单独保存 target view，而是直接比较当前环境和 `committed`。

## 启用与激活

Cordis 用 enabled 表示 consumer 仍被配置启用，用 active 表示依赖满足、已经激活。mini-cordis 把这两种信息简化到 `Context.state`，只要不是 `disposed` 就算启用，`waiting` 表示启用但在等依赖，`active` 表示已激活。

`test/07-provider-swap.test.ts` 覆盖了替换过程和替换前后与全新安装的可观察比较。留意第一个测试的日志，`A:down` 出现在 consumer 清理之前。provider A 卸载时按逆序撤销自己的 effect，`A:down` 注册得比 `provide` 晚，所以先执行，这时 consumer 还没收到通知。第 8 章会把这个顺序倒过来。

## 完整的 `src/07-provider-swap.ts`

把改写后的 `onServiceChange()` 和新增的 `deactivate()` 合进 runtime，得到 `src/07-provider-swap.ts`；完整代码见附录“完整源码”。

``` {.ts file=src/07-provider-swap.ts}
<<module>>
```

## 测试

```sh
node --test test/07-provider-swap.test.ts
```


## 练习

1. 在 consumer 的清理函数里打印 `ctx.get('tools')`，确认清理期间它仍然能拿到旧的 registry A。
2. 写一个 provider，把 `ctx.provide('tools', registry)` 返回的 disposer 保存下来，调用它之后立刻用同一个 `registry` 对象再 `provide` 一次。确认 consumer 仍然会停用并重新执行 `apply`，并说明这和 `#committedMatches()` 比较 `ServiceRecord` 而不是值有什么关系。
