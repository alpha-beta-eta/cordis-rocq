# 拼装 Cordis（五）：去掉纪律

从 M0 到 M11，管理器一直守着几条纪律：

- 共享状态只能经带逆的操作改动，每做一件事都同时交出逆；
- 要用的服务必须声明；
- 一个插件的逆严格按后进先出撤销。

前面各层的保证，撤得干净、依赖变化时自动追上、结果不依赖次序，都建立在这几条纪律上。真实的 Cordis 不强制它们。最后一层 M12 不加任何新功能，而是**把纪律放开**，换成真实 Cordis 允许的写法，然后看哪些保证会失效。每一处失效，都配一个反例。

| 放开的纪律 | M12 里的写法 | Cordis 里的写法 | 失效的保证 |
|---|---|---|---|
| 要用的服务必须声明 | `ctx-get` | `ctx.get` | 依赖变化时追上；结果不依赖次序 |
| 每做一件事同时交出逆 | `ctx-mutate!`、`ctx-on-dispose` | 直接改对象、另外登记 disposer | 撤得干净 |
| 后进先出撤销 | `#:undo-order 'any` | 并发执行 disposer | 撤得干净 |

## 一、不声明就读

`ctx-get` 读任何服务，不必声明依赖。读到的东西不进"加载时记下的依赖"，于是：

- 提供者换了，读的人**不会重新加载**，手里拿着过期的值；
- 提供者撤服务时，**守卫看不见它**，不会等它。

peeker 偷看 tools 里有几个条目，记在自己提供的 stats 里：

```racket
(define peeker
  (plugin "peeker" '() '(stats)
          (λ (ctx)
            (define tools (ctx-get ctx 'tools))
            (ctx-provide ctx 'stats (hash "tools" (if tools (hash-count tools) 0))))))
```

之后移除 git，tools 少了一项，peeker 却不会重新加载，stats 里的数字过期了：

```
== 移除 git (就是前面 replace! 过的那个实例): tools 少了一项, 但 peeker 不重载, stats 过期了
  ...
  -- 服务: ... stats[编号96, 由#95提供]=((tools . 6)) tools[编号48, 由#11提供]=(cat cat2 ll ls tac)
```

更糟的是按读到的结果做选择。sneaky-assistant 偷看 llm 在不在，据此选用哪种总结：

```racket
(if (ctx-get ctx 'llm)
    (ctx-use ctx 'skills (register "summarize" "用 llm 总结"))
    (ctx-use ctx 'skills (register "summarize" "截取前几行")))
```

测试里用 30 种随机调度跑它，出现了两种结果；换成 M7 用可选依赖声明的 assistant，30 种调度只有一种结果。这是第十二篇的前提"插件只通过声明过的依赖了解世界"被打破时的样子。

## 二、做了事不交出逆

`ctx-mutate!` 直接改服务的状态，不交出逆，相当于 Cordis 里直接改别人的对象（俗称猴补丁）。`ctx-on-dispose` 另外登记一个 disposer，相当于 `ctx.effect` 的清理函数（Cordis 早已去掉 `dispose` 事件，dsh 自带的也没有；有些插件里还能见到的 `ctx.on('dispose', ...)` 是旧写法）。

**根本没有逆。** patcher 往 tools 里塞了一项，移除以后，那一项留在了 tools 里：

```
== 移除 patcher: 它塞的那一项留在 tools 里
  [97] 实例 97 (插件 patcher) 开始卸载, 原因: 被要求移除
  [97] 卸载完毕 -> inactive
  ...
  -- 服务: ... tools[编号48, 由#11提供]=(cat cat2 ll ls patched tac)
```

**逆登记晚了。** late 先改动，做了别的事，最后才登记 disposer：

```racket
(λ (ctx config)
  (ctx-mutate! ctx 'tools (λ (s) (hash-set s "tmp" "临时")))
  (when (eq? config 'crash) (error "中途出错"))
  (ctx-on-dispose ctx 'tools (λ (s) (hash-remove s "tmp"))))
```

正常时它是干净的。中途出错时，disposer 还没来得及登记，改动就留下了：

```
== 装 late 并让它中途出错: 改动在登记 disposer 之前, 留在 tools 里
  [98] 直接改动 tools (编号 48), 没有登记逆
  [98] 失败 (apply 抛出异常: 中途出错), 开始卸载
  [98] 卸载完毕 -> inactive (此次卸载由加载失败引起: apply 抛出异常: 中途出错)
  -- 服务: ... tools[编号48, 由#11提供]=(cat cat2 ll ls patched tac tmp)
```

对照的 prompt 插件做同样的改动，但**改完立刻**登记 disposer，中途出错也撤得干净。这是第三篇的"做一件，登记一件"。

**disposer 自己出错。** 照 Cordis 的做法，M12 吞掉 disposer 抛出的异常，卸载照常走完，别的逆照常施加，只有这个 disposer 要撤的改动留下。

## 三、不按顺序撤

`make-manager #:undo-order 'any` 让一个实例的 disposer 以任意次序执行，模拟 Cordis 并发执行 disposer。

renamer 先登记 `x`，再把 `x` 改名为 `y`。第二件事建立在第一件之上。按后进先出撤，先把 `y` 改回 `x`，再删掉 `x`，总是干净的。任意次序时，如果先撤了登记，`x` 已经不在（它现在叫 `y`），删除落空；再撤改名，`y` 又变回了 `x`，`x` 就留下了。测试里 20 个种子中，两种结局都出现了。

互不依赖的效应以任意次序撤销都干净，测试里也验证了这一点。这正是 Cordis 并发撤销正确的条件：一个插件的各个效应之间没有依赖，有依赖的放进同一个效应里（第二篇）。

## 保证与允许之间的落差

M0 到 M11 讲的是：守住纪律，Cordis 能保证什么。M12 讲的是：真实的 Cordis 允许什么，以及这两者之间的落差。

这个落差不是理论上的。本仓库审计过 dsh（一个基于 Cordis 的宿主）上下载量最高的 26 个插件，按四层保证逐一检查（[../docs/audit/PLUGIN-AUDIT.md](../docs/audit/PLUGIN-AUDIT.md)）。其中 14 个越出了模型，比如直接改别人的对象、自己编排别的插件；没有一个满足"结果不依赖次序"的全部前提。自动检查工具（[checker/](../checker/)）在真实插件上找到的问题，也正是 M12 这几类：不声明就读、改动不登记、登记得太晚。

## 插件作者守则

把十二篇和五层拼装合起来，落到写插件的人身上，大概是这样一份清单：

1. **要用的服务写进 `inject`。** 不用 `ctx.get` 偷看；需要"有就用"的，按可选依赖的思路，在服务出现或消失时重新加载。（第六、七、十二篇；M7、M12）
2. **每做一件事，立刻登记它的逆。** 优先用会自动登记的 API（`ctx.on`、`ctx.provide`、`ctx.plugin`）；只返回撤销函数的 API，拿到后马上交给 `ctx.effect`。不要攒到 `apply` 末尾再统一登记。（第一、三篇；M1、M12）
3. **不改别人的对象。** 共享的东西通过服务的 API 登记，而不是直接写进去。（第五篇；M12）
4. **互相依赖的几件事，放进同一个效应。** 用生成器写 `ctx.effect`，一件件 `yield` 出逆。（第二篇；M12）
5. **事件里做的事，也要经过 `ctx.effect` 或 `ctx.plugin`。** 需要单独回收的东西在事件里动态创建；加载时装上的子插件不单独卸掉。（第十一篇；M4、M5）
6. **名字不撞，依赖不成环。** 提供的服务名和登记的条目名都要避开别的插件。（第五、七篇；M2）
7. **加载时不依赖次序。** 不读有序分发的结果来做决定；多个插件处理同一个事件、而顺序要紧时，用 `prepend` 说清楚。（第十二篇；M11）
8. **逆写得不会失败。** 关一个已经关了的连接，就当作已经关了。（第三篇）

## 结尾

第二部分从一个只会往表里登记东西的 M0 出发，每一层解决用户在上一层碰到的一个问题：卸不掉、插件之间不能合作、依赖变了跟不上、想打包子插件、事件里做的事没人撤、加载是异步的、想要可选依赖、想按 agent 挂效应、插件写法不像 Cordis、改配置要重装、子插件要用父插件的服务。到 M11，手里就是一个和 Cordis 做同样事情的管理器；M12 再把纪律拿掉，回到真实的 Cordis。

这一路上用到的，正是第一部分拆出来的那十二个概念。

M12 的完整代码：[M12.rkt](../manager/M12.rkt)；`raco test M12.rkt` 运行全部反例。
