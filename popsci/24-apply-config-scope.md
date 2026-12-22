# 拼装 Cordis（四）：可选依赖、ctx、配置与作用域

到 [上一篇](23-children-async.md) 的 M6 为止，管理器的核心已经齐了：效应与逆、服务与依赖、守卫、子插件、异步加载。这一篇的五层不再动核心，而是往外补：两种 Cordis 没有的扩展，以及把管理器从"一串操作"变回 Cordis 用户熟悉的样子。

| 层 | 新功能 | 用户在上一层碰到的问题 | 用到第一部分的概念 |
|---|---|---|---|
| M7 可选依赖（扩展） | 有就用，没有不等；出现或消失时重载 | 为了在缺少某个服务的宿主上不卡住，插件改用 `ctx.get` 偷看 | 7 依赖、12 结果不依赖次序 |
| M8 交集生命期（扩展） | 效应挂在"插件 × agent"上，任一方结束就撤销 | 按 agent 的效应要靠手工簿记 | 8 守卫、11 事件里的效应 |
| M9 ctx 与 apply | 插件写成"拿到 ctx 的一段代码" | 一串操作不是用户写插件的样子 | 10 异步加载 |
| M10 配置 | 插件带配置；`update!` 换配置后重新加载；`replace!` 原地换插件 | 改一个参数只能卸了重装 | 3 失败与回滚、9 声明 |
| M11 作用域与事件 | 沿父链查找服务；隔离；带顺序的事件分发 | 子插件要用父插件的服务；两个插件抢同一个事件 | 8 守卫、5 互不干扰、12 结果不依赖次序 |

M7 和 M8 是本仓库提出的扩展，Cordis 现在没有。读者可以把它们当作"这个框架还能往哪里长"的两个例子。

## M7：可选依赖（扩展）

有些插件想"有某个服务就用，没有也照常工作"。比如 assistant：有 llm 服务时，用 llm 做总结；没有时，退化成截取前几行。到 M6 为止，依赖只有"没有就等"一种，assistant 没法表达这个意思。

在 Cordis 里，插件作者通常的做法是用 `ctx.get` 偷看服务在不在。第十二篇说过，这会让结果取决于偷看的时机：llm 恰好先加载完，assistant 就用 llm；恰好晚了一点，就用退化版，而且之后 llm 来了也不会换。

M7 让插件声明可选依赖：

```racket
(define assistant
  (plugin "assistant" '() '(skills)
          ...
          #:optional '(llm)))
```

开始加载时，在场的可选依赖和必需依赖一起进入"加载时记下的依赖"。关键在下一条规则：**在场的可选依赖一变，不论是出现还是消失，插件都重新加载**。

```
== 装 llm: assistant 的在场集变了, 重载, 换成用 llm 的变体
  [54] 实例 54 (插件 assistant) 开始卸载, 原因: 依赖变化, 原视图 (), 现在应为 ((llm . 58)); 在场的可选依赖从 () 变为 (llm)
  ...
  [54] 实例 54 (插件 assistant) 开始加载, 依赖 (服务 . 编号): ((llm . 58)), 在场的可选依赖: (llm)
```

出现时也要重载，是为了让结果不依赖次序：不管 llm 比 assistant 早还是晚，最后 assistant 用的都是 llm。

这条规则有代价。它要求插件守两条义务：不能可选依赖自己提供的服务；沿必需和可选依赖的边都不能成环。违反时不是永远等待，而是**活锁**：几个插件互相触发重载，永远停不下来。M7 的测试里有两个这样的反例。

## M8：交集生命期（扩展）

插件 guard 给某个 agent 挂一项限制，比如限制它能用的工具。这项限制属于两方：guard 卸掉了，限制该撤；agent 结束了，限制也该撤。任一方先结束都算。

M8 没有为此引入新的卸载规则，而是把已有的机制拼起来：

- 每个 agent 提供一个以自己编号命名的服务，代表它的上下文；
- 限制是 guard 的一次反应（M5），也就是 guard 的子实例，它**依赖** agent 的上下文，并在里面登记一项；
- guard 结束：子实例先退出（M4）；
- agent 结束：子实例的依赖不可用了，它卸载；而 agent 被守卫挡着（M3），在限制撤掉之前一项也不撤。

```
== agent3 结束: 它被守卫挡着, 限制先撤销, agent3 才拆除; agent4 的限制不受影响
== guard 结束: agent4 上的限制随它撤销, agent4 照常运行
```

代价是一条编排者义务：agent 的编号不能复用。agent 结束后，限制的实例停在等待状态；如果之后来了一个同编号的新 agent，旧限制会在新 agent 的上下文里重新加载。测试里有这个反例。

## M9：ctx 与 apply

到 M8 为止，插件都写成一串操作。M9 把它换回 Cordis 的写法：一个拿到 `ctx` 的函数。

```racket
(define toolkit
  (plugin "toolkit" '(tools) '()
          (λ (ctx)
            (ctx-plugin ctx grep-tool)
            (ctx-use ctx 'tools (register "help" "工具箱帮助"))
            (ctx-plugin ctx sed-tool))))

(define assistant
  (plugin "assistant" '() '(skills)
          (λ (ctx)
            (ctx-provide ctx 'skills (hash))
            (cond [(ctx-has? ctx 'llm)
                   (ctx-use ctx 'llm (register "assistant" "使用中"))
                   (ctx-use ctx 'skills (register "summarize" "用 llm 总结"))]
                  [else
                   (ctx-use ctx 'skills (register "summarize" "截取前几行"))]))
          #:optional '(llm)))
```

`ctx-use`、`ctx-provide`、`ctx-plugin`、`ctx-on` 对应 Cordis 的 `ctx.<服务>.<方法>`、`ctx.provide`、`ctx.plugin`、`ctx.on`。`apply` 正常返回就是加载完毕，抛出异常就是加载失败，已做的照样撤掉。

有意思的是管理器的其余部分**几乎没变**。M9 用 Racket 的定界续延，把 `apply` 变回前几层的那串操作：每次调用 `ctx-use`，`apply` 就暂停，把"要执行的操作"和"从这里继续"一起交给管理器。

```racket
(define (ctx-use c key operation)
  (check-in-apply 'ctx-use c)
  (shift-at apply-tag k (Op key operation k)))
```

`k` 就是"从这里继续"。管理器拿到的仍然是 M6 那种一步一步的程序。

这也说明了 `ctx` 调用的地位：**每次 ctx 调用都是一个 await 点**。别的插件和编排操作只能插在两次调用之间，正如真实 Cordis 里，别的事情只能插在两个 `await` 之间（第十篇）。

M9 的纪律仍比 Cordis 严：共享状态只能经 `ctx-use` 改动，每个操作都交出逆。Cordis 允许插件直接改对象、另外登记 disposer。这一点要到 M12 才放开。

## M10：配置

插件带一份配置，`apply` 写成 `(λ (ctx config) ...)`，对应 Cordis 的 `apply(ctx, config)`：

```racket
(define alias
  (plugin "alias" '(tools) '()
          (λ (ctx config)
            (ctx-use ctx 'tools (register (car config) (cdr config))))
          #:schema (λ (config) (and (pair? config) (string? (car config))))))
```

`#:schema` 检查配置，不合法的配置在 `install!`、`update!`、`replace!` 时就被拒绝。

M10 新增两个编排操作，都**不需要新的卸载机制**：

- `update!` 换配置（Cordis 的 `fiber.update`）：在线或加载中的实例卸载，再按新配置加载。换配置就是"卸载后重新加载"，M3 已经会了。
- `replace!` 原地换插件（Cordis 的 `registry.replace`，现在是 `ctx[Context.components].replace`；dsh 自带的 Cordis 没有这个方法）：实例编号不变，依赖它的实例照常跟着重载。

演示里有一幕值得注意：

```
== update! alias 为 ls -> ls --color: 与 shell 撞名, 加载失败
== update! alias 回 ll -> ls -l: 失败清除, 按新配置重试
```

加载失败的实例不会自动重试（第三篇），但换了配置就会。这正是修好一个坏配置的方法。

M10 有一处没有建模：Cordis 允许插件监听 `internal/update`（上游现在的写法是 `ctx.fiber.on('update', ...)`，旧名已弃用；dsh 自带的 Cordis 仍是 `internal/update`），拦下重启，自己就地吸收新配置。那样一来，旧配置下做的事留在原处，不经撤销，不在本系列讨论的保证之内。

## M11：作用域与事件

M11 补上三件 Cordis 的 ctx 作用域带来的事。

**沿父链查找服务。** 子插件不声明依赖，也能用祖先提供的服务（Cordis 的 `locate`）。workspace 提供 `files`，再装上 editor；editor 没有声明依赖，沿父链找到了 `files`。

先提供、再装子插件时，这是安全的：父插件按后进先出卸载，editor 在 `files` 撤回之前就退出了。反过来，先装 editor、再提供 `files`，`files` 就会先于 editor 撤回，editor 的撤销落空。这正是第八篇提到的那个口子：没有声明的使用者，守卫看不见它，只能靠撤销的顺序来保护。

**隔离。** `isolate` 把一个插件（连同它的子插件和处理器）里的某个服务名改掉（Cordis 的 `isolate`）。改名后的服务是另一个服务，两个作用域各有一份，互不冲突。演示里在作用域 sandbox 里另装了一套 core 和 toolkit，和外面的 `tools` 互不干扰。这不需要新机制，只是改名，等于给第五篇的"一个名字只有一个主人"开了一个口子：在不同作用域里，同一个名字可以各有主人。

**事件分发。** `emit` 依次调用处理器，返回结果的列表；`bail` 返回第一个不是 `#f` 的结果；`ctx-on` 可以带 `#:prepend` 排到前面。

```racket
(define auto-approve
  (plugin "auto-approve" '(events) '()
          (λ (ctx) (ctx-on ctx "approval" approve))))
(define ask-user
  (plugin "ask-user" '(events) '()
          (λ (ctx) (ctx-on ctx "approval" ask #:prepend #t))))
```

```
  emit approval: (ask approve), bail approval: ask
```

分发的结果看得到处理器的**顺序**，而登记的顺序会随调度变化。两个都不带 `prepend` 的处理器抢同一个事件时，谁先处理，取决于谁先加载完。这是第十二篇"共享的值要有与次序无关的推导规则"的一个反例，Cordis 的事件系统本身就有这个性质。上面的例子用 `prepend` 明确了 ask-user 在前，结果才与次序无关。

## 留给下一层的问题

到这里，管理器一直守着一条纪律：共享状态只能经带逆的操作改动，每做一件事都同时交出逆。真实的 Cordis 不强制这一条。最后一篇把这条纪律放开，看哪些保证会失效。

## 对应的 Cordis

| manager | Cordis |
|---|---|
| `#:optional` 可选依赖 | 没有；插件用 `ctx.get` 偷看 |
| 交集生命期 | 没有；靠手工簿记 |
| `apply`、`ctx-use`、`ctx-provide`、`ctx-plugin`、`ctx-on` | `apply(ctx)`、`ctx.<服务>`、`ctx.provide`、`ctx.plugin`、`ctx.on` |
| 每次 ctx 调用是一个 await 点 | 异步 `apply` 里的 `await` |
| config、`#:schema` | `apply(ctx, config)`、插件的 `Config` schema（上游 Cordis 的校验可以是异步的，dsh 自带的不支持异步校验；不合法的初始配置让插件停在 FAILED，不合法的 `fiber.update` 被拒绝、原配置不变） |
| `update!`、`replace!` | `fiber.update`、`registry.replace`（现为 `ctx[Context.components].replace`；dsh 自带的没有） |
| 沿父链查找 | `locate` |
| `isolate` | `isolate` |
| `emit`、`bail`、`#:prepend` | `ctx.emit`、`ctx.bail`、`ctx.on(..., { prepend: true })`（`Context` 上的这些事件方法已弃用，见第一篇） |

五层的完整代码：[M7.rkt](../manager/M7.rkt)、[M8.rkt](../manager/M8.rkt)、[M9.rkt](../manager/M9.rkt)、[M10.rkt](../manager/M10.rkt)、[M11.rkt](../manager/M11.rkt)。
