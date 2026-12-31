# mini-cordis（十一）：子 fiber 与生命周期粒度

有时候，一个 plugin 既要长期保存自己的状态，又要注册依赖其他 service 的 tool。两件事的生命周期不一样，强行统一会带来很多麻烦，更合适的方式是拆成两层，外层 fiber 负责长期状态，子 fiber 负责随 service 一起重载的部分。

## 连接与 tool 注册

假设一个 plugin 有一个聊天连接，同时向 `tools` 注册 `run_tests`。如果整个 plugin 声明 `inject: ['tools']`：

```ts
const outer = {
  inject: ['tools'],
  apply(ctx: Context) {
    ctx.effect(() => connectChat());
    const registry = ctx.get('tools') as ToolRegistry;
    ctx.effect(() => registry.register(runTestsTool));
  },
};
```

`tools` provider 从 A 换成 B 时，整个 plugin 会停用再重新执行 `apply`，连接也被关掉再重连，尽管连接和 `tools` 毫无关系。

## `ctx.inject`

把依赖 `tools` 的那部分放进一个子 plugin：

```ts
const outer = (ctx: Context) => {
  ctx.effect(() => connectChat());
  ctx.inject(['tools'], (toolCtx) => {
    const registry = toolCtx.get('tools') as ToolRegistry;
    toolCtx.effect(() => registry.register(runTestsTool));
  });
};
```

`ctx.inject(deps, callback)` 只是 `ctx.plugin({ inject: deps, apply: callback })` 的简写：

``` {.ts #context/members .append}
// export class Context {
  inject(deps: readonly string[], callback: (ctx: Context) => PluginResult): Context {
    return this.plugin({ inject: deps, apply: callback });
  }
// }
```

外层 plugin 不声明依赖，只负责连接；子 fiber 声明 `tools`，负责注册工具。`tools` 变化时，runtime 只通知依赖 `tools` 的子 fiber，外层 fiber 不依赖 `tools`，所以连接保持不动。子 fiber 停用后停在 `waiting`，新 provider 就绪后重新执行 callback。

## 生命周期的归属

子 fiber 不需要新的机制，前面几章已经全部覆盖。

- 第 2 章里，子 plugin 是父 fiber 的一条 effect，父 plugin 卸载时按注册的逆序撤销。上面的例子里，先撤销子 fiber 的注册，再断开连接；
- 第 6–8 章里，子 fiber 和顶层 plugin 一样有自己的 `deps` 和 `committed`，各自等待、停用、重新激活；
- 第 10 章里，子 fiber 的 callback 也可以是异步的，过期时同样被取消。

区别只在于父节点，顶层 plugin 挂在根 fiber 下，子 fiber 挂在创建它的 fiber 下，随父 fiber 一起卸载。父 fiber 因为自己的依赖变化而停用时，子 fiber 也随之卸载，重新激活时由 `apply` 再创建一个新的。

## 拆分的依据

把哪些逻辑放在同一个 fiber，取决于它们是否总是一起启动、一起停止。一起启停的 effect 留在同一层；需要随某个 service 独立重载的部分放到子 fiber。拆得太粗，无关的资源会跟着重建；拆得太细，fiber 之间要靠 service 传递本可以直接共享的状态。这是 plugin 开发者需要仔细斟酌考虑的决策。

## 完整的 `src/11-child-fiber.ts`

加上 `ctx.inject()` 后，`src/11-child-fiber.ts` 就是 mini-cordis 的完整实现，第 12、13 章的测试都用它；完整代码见附录“完整源码”。

``` {.ts file=src/11-child-fiber.ts}
<<module>>
```

## 测试

```sh
node --test test/11-child-fiber.test.ts
```


## 练习

1. 在外层 plugin 里再增加一个 `ctx.inject(['missing'], ...)`，确认父 plugin 退出时等待中的子 fiber 也被销毁。
2. 比较两种写法在外层连接上的日志差异，整个 plugin 声明 `inject: ['tools']` vs 使用子 fiber。
3. 给 `ctx.inject` 的 callback 返回一个清理函数，确认依赖失效时它会被调用。
