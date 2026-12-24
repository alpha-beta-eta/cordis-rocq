# 拼装 Cordis（一）：注册与卸载

第一部分把 Cordis 拆成了十二个概念。第二部分反过来做：从一个最简单的插件管理器开始，一层一层往上加功能，每加一层，都是因为用户在上一层碰到了一个问题。到最后一层，手里就是一个和 Cordis 做同样事情的管理器。

这些管理器都在本仓库的 [manager/](../manager/) 目录里，从 M0 到 M12 共十三层，用 Racket 写成。每层都是一个完整、能运行的文件，不依赖前一层，相邻两层的差别放在 [manager/diffs/](../manager/diffs/) 里。从头到尾用同一套例子插件：shell、git、bad、ping，后面再加上 core、toolkit、watcher 等，读者可以看到同一幕在新的一层里有什么不同。

这一篇讲最底下两层：

| 层 | 新功能 | 用户在上一层碰到的问题 | 用到第一部分的概念 |
|---|---|---|---|
| M0 注册 | `install!`：插件往共享的表里登记东西 | —— | —— |
| M1 卸载 | `dispose!`；加载失败时自动回滚 | 装上去就卸不掉；加载到一半失败，留下半截状态 | 1 效应与逆、2 撤销的顺序、3 失败与回滚、5 互不干扰 |

## 插件写成一串操作

第一部分的代码里，插件是一个普通函数，想做什么就直接调用 `perform!`。manager 的写法稍有不同：插件的 body 是一串**操作**，每个操作指明它作用在哪一份共享状态上，管理器拿着这串操作一个个执行。

```racket
(define shell
  (plugin "shell"
          (prog ('tools (register "ls" "列出文件"))
                ('tools (register "cat" "打印文件"))
                (Done))))
```

`'tools` 是工具注册表，`register` 是往里登记一个工具。`prog` 只是把这几行串起来的写法，`(Done)` 表示加载完毕。

把插件写成数据，而不是一段任意的代码，好处是管理器能看见插件做的每一步：在哪里执行、什么时候停下、失败了停在哪一步。这是为后面几层准备的，到异步加载时（M6），"一步一步走"就是直接拿这串操作来走。到 M9，插件会改回 Cordis 那样的 `apply(ctx)` 写法，而管理器内部仍然把它变回这样一串操作。

## M0：注册

最底层的管理器只做一件事：`install!` 一个插件，就把它的操作从头执行到尾。每个操作是一个函数，拿到共享状态的当前值，返回新的值：

```racket
;注册表: 状态是 名字 -> 值 的hash; 名字已被占用时拒绝
(define ((register name value) state)
  (and (not (hash-has-key? state name))
       (op-result
        (hash-set state name value)
        'ok)))
```

返回 `#f` 表示操作被拒绝，比如名字已经有人登记了。

这一层能用：装上 shell 和 git，注册表里就有了 `ls`、`cat`、`git`。但用户很快会碰到两个问题。第一，装上去的插件卸不掉。第二，看这个叫 bad 的插件，它先登记 `grep`，再登记已经被 shell 占用的 `ls`：

```
== 装 bad: 登记 ls 被拒绝, 加载失败; 但它先登记的 grep 留在了注册表里
  [4] 实例 4 (插件 bad) 开始加载
  [4] 在 tools 上执行操作, 结果 ok
  [4] 失败 (tools 上的操作被拒绝), 停下; 已经做了的操作留在共享状态里
  -- 共享状态: tools=(cat git grep ls) events=((tick . ping) (tick . ping))
```

bad 加载失败了，它登记的 `grep` 却留在了表里。这就是第三篇说的半截状态。

## M1：卸载

解决这两个问题，靠的是第一篇的想法：每个操作除了新状态，还交出撤销它的办法。

```racket
;operation : 令牌 状态 -> op-result 或 #f
;undo : 状态 -> 状态, 撤销这次操作; 它作用在撤销时的状态上
(struct op-result (state undo value))

(define ((register name value) tok state)
  (and (not (hash-has-key? state name))
       (op-result
        (hash-set state name value)
        (λ (state) (hash-remove state name))
        'ok)))
```

注意逆的类型：它拿到的是**撤销那一刻**的状态，返回撤销后的状态。它不是"恢复到登记之前的那张表"，而是"在现在这张表上删掉 `name`"，所以别的插件在这期间登记的东西会保留下来（第一篇）。

管理器每执行一个操作，就把它的逆压进实例的撤销栈。卸载时从栈顶开始弹（第二篇）；加载失败时，用的是同一个栈（第三篇）。同样的 bad，在 M1 里是这样的：

```
== 装 bad: 登记 ls 被拒绝, 加载失败; 它先登记的 grep 被自动撤掉
  [5] 实例 5 (插件 bad) 开始加载
  [5] 在 tools 上执行操作 (令牌 6), 结果 ok
  [5] 失败 (tools 上的操作被拒绝), 开始卸载
  [5] 撤销 tools 上的一次操作 (令牌 6)
  [5] 卸载完毕 -> inactive (此次卸载由加载失败引起: tools 上的操作被拒绝)
  -- 共享状态: tools=(cat git ls) events=()
```

移除 shell 时，它登记的 `cat`、`ls` 按后进先出撤掉，之后装上的 git 留着：

```
== 移除 shell: 按 LIFO 撤掉 cat, ls; 之后装的 git 留着
  [0] 实例 0 (插件 shell) 开始卸载, 原因: 被要求移除
  [0] 撤销 tools 上的一次操作 (令牌 2)
  [0] 撤销 tools 上的一次操作 (令牌 1)
  [0] 实例 0 卸载完毕, 从管理器中移除
  -- 共享状态: tools=(git) events=()
```

## 令牌：各撤各的

M1 还给每个操作发了一个**令牌**，一个新鲜的编号。它解决的是第一篇提到的问题：同一个处理器登记两次，各自的逆要删掉"我登记的那一条"，而不是"一条长得像我的"。

```racket
;事件处理器表: 状态是 令牌 -> (事件名 . 处理器) 的hash
(define ((on event handler) tok state)
  (op-result
   (hash-set state tok (cons event handler))
   (λ (state) (hash-remove state tok))
   tok))
```

ping 装两次，再移除第一个：

```
== 移除第一个 ping: 令牌让撤销只删它自己那一项
  [8] 实例 8 (插件 ping) 开始卸载, 原因: 被要求移除
  [8] 撤销 events 上的一次操作 (令牌 9)
  [8] 实例 8 卸载完毕, 从管理器中移除
  -- 共享状态: tools=(git) events=((11 tick . ping))
```

留下的是第二个 ping 登记的那一条（令牌 11）。这正是 Cordis 的 `ctx.on` 每次新建一条监听记录的原因（第五篇的"做法一"）。

## 这一层的前提

M1 的测试里留了第五篇那个反例：两个插件用 `set-slot` 先后写同一个槽，逆恢复写之前的值。卸掉 a，b 写的值没了；再卸掉 b，a 的值回来了。每个操作都有逆，也都按后进先出撤，还是不对，因为两个实例的逆互相干扰。

M1 的管理器没有办法检查这一点。它依赖每个服务自己的设计：一个实例的逆不碰别的实例留下的东西。这是 M1 开头注释里写明的前提，往后每一层都继续依赖它。

## 留给下一层的问题

到这里，共享状态（工具表、事件表）是创建管理器时就给定的，插件只能往里登记东西。插件不能把服务提供给别的插件，也不能声明自己要用什么。下一篇的 M2 和 M3 解决这个问题，并处理随之而来的依赖变化。

## 对应的 Cordis

| manager | Cordis |
|---|---|
| 插件 = 名字 + 一串操作 | `ctx.plugin(plugin)`（已弃用，现为 `ctx.use`），插件是 `apply(ctx)` |
| 操作交出的逆 | `ctx.effect` 返回的 disposer、`ctx.on` 返回的取消函数 |
| 撤销栈，后进先出 | 插件的效应列表，按登记的逆序启动 disposer |
| `dispose!` | `fiber.dispose()` |
| 加载失败时回滚 | `apply` 抛错时撤掉已登记的效应，进入 FAILED |
| 令牌 | `ctx.on` 每次新建的监听记录 |

两层的完整代码：[M0.rkt](../manager/M0.rkt)、[M1.rkt](../manager/M1.rkt)；`racket M1.rkt` 运行演示，`raco test M1.rkt` 运行全部检查。
