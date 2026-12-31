# 9. 安装顺序无关性

用户通常只写一个 plugin 清单，plugin 按什么次序加载，不应当影响最后的结果。用第 8 章的 `src/08-exit-order.ts`，可以检查同步 plugin 以不同顺序安装时是否做到了这一点；异步操作谁先完成的情况，到此时现在还没有，只得等有了异步加载之后再测。

## 三个互相依赖的 plugin

`test/09-convergence.test.ts` 准备三个 plugin。第一个（`tools`）向测试准备好的工具表注册 `run_tests`，再把工具表作为 `tools` 提供出去；第二个声明 `inject: ['tools']`，读出工具表，再提供 `api`；第三个声明 `inject: ['api']`，从 `api` 里取出工具表，再注册 `list_files`。

它们通过 service 连成一条链：

```text
+--------------+   provides   +---------------------+
| tools plugin | -----------> | tools registry      |
+--------------+              | service: 'tools'    |
                              +---------------------+
                                         ^
                                         | inject: ['tools']
+--------------+   provides   +---------------------+
| api plugin   | -----------> | service: 'api'      |
+--------------+              | { tools }           |
                              +---------------------+
                                         ^
                                         | inject: ['api']
+--------------+   registers  +---------------------+
| list plugin  | -----------> | list_files in tools |
+--------------+              +---------------------+
```

把这三个 plugin 以 6 种排列依次安装。有的排列里 consumer 一开始就遇到依赖缺失，停在 `waiting`；有的排列里 provider 先就绪，consumer 直接激活。每一轮把三个 plugin 都装上之后，等 `await app.settle()`，再记录结果：

```ts
observations.push({
  order,
  tools: tools.names(),
  states: Object.fromEntries(app.fiber.children.map((fiber) => [fiber.name, fiber.state])),
});
```

可以推理，6 次运行得到的工具表都是 `['list_files', 'run_tests']`，每个命名 plugin 的状态都是 `active`。不关心排列序号，6 组观察结果完全相同。

## quiet 状态

比较发生在 `settle()` 之后。此时没有正在进行的加载或清理，每个 fiber 都停在稳定的 `active`、`waiting` 或 `failed` 等状态。如第 4 章所定义，这种稳定状态是 quiet。

这个测试只是一个例子，在例子的设置中得到相同的结果，还不能仅凭此就说明所有 plugin 组合都如此。Cordis 在论文中的形式模型给出的是一般结论，从相同初始状态和相同的 plugin 清单、操作序列出发，不同生命周期交错到达 quiet 后的最终状态满足 observational equivalence，这就是 confluence。但这个定理是有前提的，如依赖声明完整、依赖无环、共享状态只经 context 修改、disposer 正确等，前提不满足时结论很可能不成立。实际上，在真实的 dsh 使用场景中，不成立的是非常多的，可以参见 [vHarness](https://todo.link)。

## 起作用的机制

这些测试只装不卸，用到的只是第 6 章的机制，依赖不满足的 plugin 停在 `waiting`，provider 就绪时 `notify()` 把它重新调度。第 7、8 章的 `committed` 比较和退出顺序要在有卸载、替换的场景里才起作用，它们保证换过 provider 的系统和一开始就装好的系统结果一致（第 7 章第三个测试、练习 2）。用户只需声明装哪些 plugin、每个 plugin 需要哪些 service，runtime 担保达到 quiet。

## 测试

```sh
node --test test/09-convergence.test.ts
```


## 练习

1. 让 `api` plugin 在 `apply` 里报错。比较 6 种顺序，哪些顺序下错误从 `app.plugin()` 直接抛出，哪些顺序下只记进 `app.runtime.errors`？去掉这个差别后，稳定后的观察结果是否仍然相同？（需要给 `app.plugin()` 包一层 `try`。）
2. 在安装完成之后卸载并重装 `tools` plugin，检查重装后的观察结果是否仍与上面相同。
