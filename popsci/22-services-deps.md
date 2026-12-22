# 拼装 Cordis（二）：服务与依赖变化

[上一篇](21-register-dispose.md)的 M1 已经能装能卸，加载失败也会回滚。但共享状态是创建管理器时就给定的，插件只能往里登记东西，不能把服务提供给别的插件。这一篇的两层补上插件之间的合作：

| 层 | 新功能 | 用户在上一层碰到的问题 | 用到第一部分的概念 |
|---|---|---|---|
| M2 服务与依赖 | 插件提供服务、声明依赖；安装次序随意 | 插件之间只能共用全局状态；装的次序一错就坏 | 6 服务、7 依赖与等待、5 互不干扰 |
| M3 依赖变化 | `restart!`；卸掉提供者时使用者跟着下线，提供者回来后重新上线 | 卸掉 core 之后，shell 还拿着一个已经不存在的服务 | 8 先停使用者，再撤提供者、9 声明而不是编排、4 看起来一样 |

## M2：服务与依赖

M2 的插件多了两样声明：要用哪些服务（deps），提供哪些服务（provides）。

```racket
(struct plugin (name deps provides body))

(define core
  (plugin "core" '() '(tools)
          (prog (serve 'tools (hash))
                (Done))))

(define shell
  (plugin "shell" '(tools) '()
          (prog ('tools (register "ls" "列出文件"))
                ('tools (register "cat" "打印文件"))
                (Done))))
```

core 的程序里多了一种指令 `serve`：建立 `tools` 这个服务，初始状态是一张空表。和登记一样，它也会压进一个逆，卸载时撤回服务（第六篇："服务有主人"）。管理器不再预置任何共享状态，共享状态都是某个插件提供的服务的状态。

### 等待

装上的插件先停在 inactive，什么都不做。管理器里的 `settle!` 反复寻找"依赖都由已加载的插件提供了"的插件，把它加载起来，直到找不到为止：

```racket
;服务可用: 有人提供, 且提供者是 active
(define (available? m key)
  (match (provision-ref m key)
    [(provision owner _)
     (eq? (instance-phase (instance-ref m owner)) 'active)]
    [#f #f]))

;可以开始加载: inactive, 没有失败过, 依赖都可用
(define (ready? m i)
  (and (eq? (instance-phase i) 'inactive)
       (not (instance-failure i))
       (andmap (λ (key) (available? m key)) (instance-deps i))))
```

这就是第七篇的规则：缺依赖就等，依赖到齐就加载。于是安装次序随意，先装 shell 和 git，再装 core：

```
== 先装 shell 和 git: 还没有 tools, 停在 inactive 等待
  [0] 装上实例 0 (插件 shell), 依赖 (tools)
  [1] 装上实例 1 (插件 git), 依赖 (tools)
  -- 实例: shell#0=inactive(等待) git#1=inactive(等待)

== 装 core: 它提供 tools, 等待的 shell 和 git 随即加载
  [2] 实例 2 (插件 core) 开始加载
  [2] 提供 tools
  [2] 加载完毕 -> active
  [0] 实例 0 (插件 shell) 开始加载
  ...
  -- 实例: shell#0=active git#1=active core#2=active
  -- 服务: tools[由#2提供]=(cat git ls)
```

M2 不检查依赖成环，成环的插件永远等待，和 Cordis 一样（第七篇）。

### 同名的服务

两个插件声明提供同一个服务时，M2 在 `install!` 时就拒绝后来的那个，它连加载都不会开始：

```
== 再装一个 core: 两个插件提供同一个服务, 被拒绝
  !! install!: core 与 core 提供了相同的服务
```

这是第五篇"做法二"的一种实现：一个名字只有一个主人。M2 能在装进来时就拒绝，是因为插件事先声明了自己提供什么。Cordis 现在不这样做，它要等第二个插件运行到 `ctx.provide` 才发现撞名；第五篇的建议正是 M2 的做法。

### 这一层的限制

M2 还处理不了一件事：正被使用的提供者不能移除。

```
== 想移除 core: 被拒绝, shell 和 git 正在用 tools
  !! dispose!: 实例 2 提供的服务正被实例 (0 1) 使用
```

用户要重启或卸掉 core，就得先手动卸掉所有用它的插件，再按次序装回来。这正是第九篇说的"编排"，用户必须知道整张依赖关系图。M3 要把这件事交给管理器。

## M3：依赖变化

M3 引入三样东西。

**每次提供都有一个新编号。** core 每次提供 `tools`，都拿到一个从没用过的编号（第四篇："有些东西不能复原"）。

**插件加载时记下它看到的依赖。** 实例开始加载时，记下每个依赖用的是哪个编号。之后 `settle!` 每一轮都会算一遍"现在应该看到的依赖"：

```racket
(define (wanted-view m i)
  (and (not (instance-disposed? i))
       (let loop ([keys (instance-deps i)]
                  [view (hash)])
         (if (null? keys)
             view
             (let ([available-id (available-provision m (car keys))])
               (and available-id
                    (loop (cdr keys)
                          (hash-set view (car keys) available-id))))))))
```

结果是 `#f` 表示某个依赖不可用，或者实例被要求移除了。已加载的实例一旦发现记下的和现在应该看到的不一样（依赖没了、换了编号，或者自己被要求移除），就开始卸载；卸载完回到等待，依赖回来以后，`settle!` 再把它加载起来。

**卸载的守卫。** 一个正在卸载的实例，只要它提供的服务还被别人用着，就**什么都不撤**，等使用者先卸载完：

```racket
;卸载的守卫: 实例尚未撤回的某个服务仍被别的实例使用.
;成立时它什么都不撤, 使用者因此在它的全部效应都还在时卸载
(define (held? m id i)
  (for/or ([entry (instance-undo-stack i)])
    (match entry
      [(undo-provide _ used-id) (in-use? m id used-id)]
      [_ #f])))
```

这是第八篇的规则，"先停使用者，再撤提供者"。M3 的守卫和 Cordis 一样，要等全部使用者退出，才开始撤提供者的任何一项，而不只是在撤服务的那一项上等。

### 重启 core

三样东西合起来，M2 里要手动编排的五步，现在是一句 `restart!`：

```
== 重启 core: shell 和 git 先卸载 (core 被守卫挡着), core 以新编号重新提供, 它们再加载
  [2] 实例 2 (插件 core) 开始卸载, 原因: 被要求重启
  [0] 实例 0 (插件 shell) 开始卸载, 原因: 依赖变化, 原视图 ((tools . 3)), 现在有依赖不可用
  [0] 撤销 tools (编号 3) 上的一次操作 (令牌 5)
  [0] 撤销 tools (编号 3) 上的一次操作 (令牌 4)
  [0] 卸载完毕 -> inactive
  [1] 实例 1 (插件 git) 开始卸载, 原因: 依赖变化, 原视图 ((tools . 3)), 现在有依赖不可用
  [1] 撤销 tools (编号 3) 上的一次操作 (令牌 6)
  [1] 卸载完毕 -> inactive
  [2] 撤销提供 tools (编号 3)
  [2] 卸载完毕 -> inactive
  [2] 实例 2 (插件 core) 开始加载, 依赖 (服务 . 编号): ()
  [2] 提供 tools (编号 7)
  [2] 加载完毕 -> active
  [0] 实例 0 (插件 shell) 开始加载, 依赖 (服务 . 编号): ((tools . 7))
  ...
  [1] 实例 1 (插件 git) 开始加载, 依赖 (服务 . 编号): ((tools . 7))
  ...
  -- 服务: tools[编号7, 由#2提供]=(cat git ls)
```

（输出里的"视图"就是"加载时记下的依赖"。）core 先开始卸载，但被守卫挡住；shell 和 git 发现依赖不可用，先卸载；core 这才撤回编号 3 的服务，重新加载，以编号 7 提供；shell 和 git 看到依赖到齐，又加载起来。用户只说了"重启 core"。

### 编排者不需要新机制

M3 的演示里还有"编排者换版本"一幕：移除 git，装上 git2。插件市场、自动更新、热重载，做的都只是这样的 `install!`、`dispose!`、`restart!` 调用，管理器不需要为它们增加任何机制（第九篇）。

M3 还加了 `reset!`：加载失败的实例不会自动重试（第三篇），`reset!` 让它再试一次。

## 留给下一层的问题

一个插件想把几个小插件打包装上，让它们的生命期跟着自己。插件上线之后响应事件做的事，也还没有人负责撤。下一篇的 M4、M5，以及把加载改成一步一步走的 M6，处理这些问题。

## 对应的 Cordis

| manager | Cordis |
|---|---|
| `provides`、`serve` | `ctx.provide` |
| `deps`；依赖不可用时停在 inactive | `inject`；PENDING |
| 每次提供的新编号 | 每次 `ctx.provide` 新建的提供记录（早先是 `impl.uid`，dsh 自带的 Cordis 仍是） |
| 加载时记下的依赖（视图） | fiber 记下的这次加载拿到的各份提供记录（早先是由依赖的 `uid` 拼成的 epoch，dsh 自带的 Cordis 仍是） |
| 守卫 | 提供者卸载时等 `dependents` 全部退出 |
| `restart!` | `fiber.restart()` |
| 装进来时拒绝同名的提供 | Cordis 在 `ctx.provide` 时抛错（第五篇的建议） |

两层的完整代码：[M2.rkt](../manager/M2.rkt)、[M3.rkt](../manager/M3.rkt)。
