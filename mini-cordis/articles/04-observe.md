# mini-cordis（四）：可观察等价

前面几章讨论了如何使得卸载后的清理彻底。但“彻底”到什么程度才算够？卸载之后，系统要和安装前完全一样吗？

查看 `Context` 的编号：

```ts
const app = install();
const first = app.plugin(plugin);
await app.settle();
console.log(first.id); // 2
await first.dispose();
const second = app.plugin(plugin);
await app.settle();
console.log(second.id); // 3
```

`first.id` 和 `second.id` 一定不同；`Context` 的 id 来自只增不减的计数器。内存地址、临时对象、计数器都会留下痕迹。这种程度的清理，除了时间机器之外应当没有解决方案了，也因此可以说，这种等价的说法十分不符合实际，不适合实践上的研究与开发。

Cordis 因此提出了一种适合实践的等价性，名为 *可观察等价*。对于可观察的一致性来说，只需要接口行为相同，使用者通过环境提供的接口无法识别出系统是否装过某个被卸载了的 plugin。

## 可观察结果的比较

接下来给环境定义一个观察方式。在这个系列里，主要是工具表的 `names()` 和 plugin 的状态。分别在第一次安装后、重新安装后各观察一次：

```ts
const before = { tools: tools.names(), state: first.state };  // after first install
// ... uninstall first, then install second ...
const after  = { tools: tools.names(), state: second.state }; // after reinstall
```

`first.id` 和 `second.id` 不同，但 `before` 和 `after` 相同，工具表中还是同样的 tool，plugin 状态也还是 `active`。

## 稳定状态

Cordis 是一个相当动态的系统，因此比较之前必须得要等到系统不再变化，否则可能恰好看到清理做了一半的中间状态。为了让比较有定义，系统必须处在一个稳定状态：没有 fiber 正在加载，也没有正在执行的清理。这种状态称为 *quiet*，只有在 quiet 状态比较两个系统，结果才有意义。

要等到 quiet，可以用 `await app.settle()`：它等待 `Runtime.track()` 跟踪的所有后台任务结束。到第 5 章为止，这样的任务只有异步清理；第 6 章起，依赖变化引起的重新加载、第 10 章起的异步加载也会通过同一个入口注册。

## 与形式模型的关系

如果只看系统对外接口（从第 6 章起就是各个 service）上的操作及其结果，把两个在 quiet 状态下表现相同的系统看作等价，这个关系就是 *observational equivalence*。mini-cordis 的测试只检查了少量操作（`names()`、`get()`、状态），但它和形式模型里比较接口行为的思路一致。

后续章节会让查询、安装、卸载和 provider 替换交错发生，再检查最终状态是否只由当前装了哪些 plugin 决定。这是 *confluence* 的直观内容，第 9、10 章会再回到它。Cordis 提出的形式模型给出了这个等价关系和 confluence 的完整定义与前提。

## 测试

```sh
node --test test/04-observe.test.ts
```


## 练习

1. 给 `ToolRegistry` 增加一个不对外公开的计数器，每次注册递增。确认重新安装后计数器变了，`names()` 却相同；再说明如果给计数器加一个公开的读取方法，结论会怎样变化。
2. 让 effect 的 disposer 先 `await` 一个定时器再注销 tool，把 `ctx.effect()` 返回的手动 disposer 保存到 plugin 外面。调用它后立即观察工具表，再 `await app.settle()` 后观察一次，说明未达到 quiet 时的比较为什么没有意义。
