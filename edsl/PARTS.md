# 依赖块与调用期读取（设计草案）

2026-12-30。状态：`part` 已在 Racket 前端实现（第 11 节第 1 步，实现见 2.6 节）；`#:late`、`cell`、OCaml 前端与第 8 节的证明都还没有做。
标"猜想"的没有证明。

本文给 EDSL 加两样东西：

- **依赖块 `part`**：在插件里就地写一段有自己依赖的程序，直接用外面的变量。
- **调用期读取 `#:late`**：声明一个键只在处理器被调用时才取，它变了不重载。

`part` 是纯语法糖，**展开成现有的语言**，演算与运行时都不动。`#:late` 也展开，但要一个新原语（3.3 节的 `cell`）和一条新语义（3.2 节）。
四样东西怎么审见第 10 节。

## 1. 问题

fiber 同时是依赖、失败与生命期的单位：读到的键变了，整个 fiber 重来。改写真实插件时，只好按依赖把插件拆成许多小插件。
拆开本身没有错，麻烦在拆开以后怎样传东西。

**父传子。** 外层获取的资源要交给子插件，得先私有地 `provide`，子插件再写 `#:local`、`read`、`field`。
`edsl-agent-compare` 是六个插件，五个子插件都以 `(r <- read compare)` 开头，只为取同一个句柄。

**子传父。** 外层的闭包在调用期要用 `llm`，又不能因为 `llm` 换了就重载。现在的办法是另起一个 `live` 子插件读它，
用资源模块 `part.cjs` 写进外层资源的可变对象，释放时清掉。agent-compare、skills-manager、onebot-qq 三个改写都这样做
（[LiveCell.v](../errors/theories/LiveCell.v) 刻画的就是它）。这段代码每个插件手写一遍，而且逆是载荷义务
（[PRINCIPLES.md](PRINCIPLES.md) P3 的第 3 级）。

（prime-memory 也有名叫 `live` 的子插件，但它做的是配置热更新，不是这个模式。）

`#:rewind` 能避开拆分，但它只在 fork 线上跑，只对根插件起作用（[REFERENCE.md](REFERENCE.md) 9.4.1）。本文的两样在两条线上都能跑。

## 2. 依赖块 `part`

### 2.1 写法

```racket
(part 名字
  #:inject (k …) #:optional (k …)
  语句 …)
```

- 头部选项与 `define-plugin` 同义，只是这一段自己的依赖。
- 体里可以直接用外面绑定的变量（捕获）。
- 名字必写，在插件内唯一（嵌套的也算）。它用在诊断里，块的全名是 `插件/名字`，嵌套的也直接接在插件名后。
  名字也可以写成片段 `(片段 …)`，同 `spawn`，给模板用。
- 块不另写 `#:freer`：插件头部声明了，块里就能用 `try`、`par`、`#:wait`。
- 头部的 `#:late` 等第 3 节做了再加。

含义：外层走到这里，起一个子 fiber 运行这段程序。它的依赖齐了才加载，依赖变了只重载这一块。它失败不连累外层，随外层卸载。
这就是 `spawn` 的含义，没有新的。

### 2.2 展开

`(part p #:inject (k) s …)` 捕获了变量 `x …` 时，展开成：

```racket
;; 外层, 头部加 #:provide (外层/p%env)
(provide 外层/p%env (record [x x] …))
(spawn 外层/p)

;; 另生成一个插件
(define-plugin 外层/p
  #:local (外层/p%env) #:inject (k)
  (env <- read 外层/p%env)
  s …)               ; 其中的 x 换成 (field env x)
```

没有捕获时不生成这个键。键名带上外层的名字，两个插件各有一个同名的块也不会撞（rt.js 不分作用域时按名字查重）。下文简写成 `p%env`。展开以后照常过全部检查，所以块不需要自己的一套分析规则。

**为什么走私有键，而不在生成的 JS 里直接用闭包。** `on` 的处理器就是 JS 闭包，块也能这样生成，代码更短。但经过私有键，
"捕获的句柄在块装着时一直有效"直接就是 `HandleScope.child_keeps_handle`，私有依赖的秩直接就是
[ScopedLexicalRank.v](../keys/theories/ScopedLexicalRank.v)，运行时与对拍也都不用动。先要这个，生成的代码长一点可以接受。

### 2.3 能捕获什么

| 外面的变量 | 能否捕获 | 理由 |
|---|---|---|
| `resource` 得到的句柄 | 能 | `seal` 原样保留句柄 |
| EDSL 键的冻结部分、`data`、`config`、外部读取的回答 | 能 | 都是数据 |
| 调用期引用（第 3 节） | 能 | 运行时把它当句柄处理 |
| **宿主端口读到的服务** | **不能**，块里自己读 | 见下 |

这里按端口认，不看值是什么，所以读到的其实是数据的端口（如 `pluginConfig`）也不能捕获。

服务对象经 `provide` 时，`seal` 会按自有属性复制它，类实例的原型方法就丢了。更要紧的是，块里自己读才会建立块自己的依赖，这正是
P2"读即依赖"的要求。报错指到使用处，并提示在块里声明 `#:inject (connection)` 再读。

捕获到的可选值可以在块里用 `present?` 判断，但不能据此往那个键 `put`：要 `put`，块得自己声明它（I5）。

### 2.4 与 I1 的冲突

I1 要求每条走到末尾的路径恰好提供每个声明的键一次。块写在分支里时，只有一支会提供 `p%env`：

```racket
(when (field cfg web)
  (part web #:inject (webServer) … e …))
```

展开时在没走到这个块的路径上补 `(provide p%env (record))`。那条路径上没有人读它，所以补什么都一样。

### 2.5 第一版的限制

| 限制 | 出处 |
|---|---|
| 不写在 `on`、`each` 的体里 | I2：捕获要 `provide`，反应里不能提供 |
| 不写在 `loop`、`par`、`try` 里 | 实现范围。`loop` 还违反 I1 |
| 头部不能有 `#:provide`、`#:export`、`#:data`、`#:config`、`#:rewind` | 实现范围：需要这些的写成独立的插件 |
| 依赖只能是宿主端口，或外层也声明了的导出名 | 链接期的 kSub，见第 5 节 |

块可以嵌套：里层用到最外层的变量时，中间的块也捕获它，逐层传下去。

### 2.6 实现

在 `racket/parts.rkt`。展开以整个插件为单位（外层头部加键、另生成一个插件、别的分支上补 `provide`），所以不在宏里做，而在模块末尾分三步：

1. **物化。** 在一个新的解释下运行程序体，得到一阶的项，变量是编号；
2. **展开。** 在项上求块的自由变量，代入，补 `provide`；
3. **解释回去。** 新的程序体对着项调用签名的方法，三个解释（AST、JS、分析）都不用改，也不认识 `part`。

先前担心的"变量表示能否带上绑定在哪一层"因此不成问题：捕获就是项上的自由变量，不必让每个解释去记。没有块的插件不经第 2、3 步，输出不变。
端口服务的捕获、位置限制、块名唯一在展开期检查，报错指到使用处；kSub 与重名在生成时检查。

检查（都在 `check.sh` 里）：

| 检查 | 文件 |
|---|---|
| 块（捕获、不捕获、写在分支里、嵌套、带反应）与手写的展开，`.ast`、`.analysis`、`.js` 逐字相同 | `racket/parts/with.rkt`、`hand.rkt` |
| 现有全部程序物化再解释回去，三个解释与 source map 的输出不变 | `racket/parts/roundtrip.rkt` |
| agent-compare 的块版本与手写子插件的那一版相同，见第 11 节 | `racket/parts/compare.rkt`、`same.rkt`，`test/compare.mjs` |
| 八个反例 | `racket/bad/part-*.rkt` |

## 3. 调用期读取 `#:late`

### 3.1 写法

```racket
(define-plugin p
  #:host dsh
  #:late (llm)
  (l <- read llm)
  (e <- resource "engine.cjs" (record [llm l])))
```

读仍然只有 `read` 一个形式。与 `#:optional` 一样，键属于哪一种在头部说一次，读的地方不重复。`l` 是一个**调用期引用**：

- 程序只能把它交给载荷（`js` 或 `resource` 的参数）。`field`、`present?`、`eq?`、`if` 都不收，所以它进不了控制流。
- `llm` 出现、消失、换实例，插件都不重载。缺 `llm` 时插件照样加载。

载荷拿到的是：

| 用法 | 含义 |
|---|---|
| `ref.get()` | 此刻的服务，不在时得到 `undefined`。对应原插件的 `ctx.get("llm")` |
| `ref.service` | 转发对象：每次访问属性时取此刻的服务，不在时抛 `unavailable: llm`。给构造时就存下服务的引擎用（onebot 的桥） |

它填上 P2 那张表里缺的一格：

| 写法 | 来源 | 缺席或变化时 |
|---|---|---|
| `(x <- read k)`，`k` 在 `#:late` 里 | 键 | 不重载；调用时取到什么算什么 |

一个键在同一个头部里只能是一种依赖，但外层写 `#:late (commands)`、某个块写 `#:inject (commands)` 不冲突：它们是两个 fiber。

### 3.2 加载期间一律取不到

引用在读它的 fiber 变成 Active 之前是关着的：`get()` 得到 `undefined`，`service` 抛错，不管服务此刻在不在。

不这样规定，资源的 `acquire` 里就能用到它，插件加载成不成功便取决于服务来得早还是晚，合流随之失效。加载时就要用的服务应当写
`#:inject` 或 `#:optional`。现有改写的行为已经如此：`live` 子插件在外层资源获取之后才 spawn。

### 3.3 展开

`(l <- read llm)` 展开成一个单元格加一个块，每个键一个：

```racket
(l <- resource cell)                    ; 新原语: 空的单元格
…
(part late-llm #:inject (llm)
  (v <- read llm)
  (resource cell-set l v))              ; 获取: 写入; 释放: 清空
```

也就是现有的 `live` 模式，只是单元格从每个插件手写的载荷变成一个原语，逆的来源由 P3 的第 3 级升到第 1 级。每个键单独一块，所以
`llm` 走了不影响 `commands`。

块放在程序末尾。单元格的"打开"由外层变成 Active 触发（3.2 节），这一点不在展开里，由运行时做。

代价是每个键多一个 fiber。适配层以后可以直接订阅服务的变化，不真的起 fiber，以展开为规格来对拍。第一版不做。

### 3.4 保证什么，不保证什么

**保证**（来自 `LiveCell.v`）：单元格里有服务时，那个提供仍然绑着，提供者还装着而且撤不走（`write_fresh`）；换提供者必须先清空单元格
（`write_view_step`、`write_view_run`）。所以 `get()` 不会交出已经撤掉的服务。

**不保证**：取到以后的事。处理器 `const s = ref.get()` 之后 `await` 了别的，`s` 可能已经被撤掉。EDSL 键上的函数此时抛 `revoked`，
宿主服务没有这层包装。`ref.service` 每次访问都重新取，好一些，但一次已经发出的调用仍可能跑到一半时提供者卸载。

这与现有的 `live` 模式、与原插件的 `ctx.get` 一样，没有变差。要更强的保证需要租约，见第 6 节。

### 3.5 附带的好处：不成环

调用期依赖不进外层的依赖。A 调用期用 B、B 调用期用 A 时，边只从 A、B 指向各自的 `late` 块，图仍然无环，两边都能加载。写成 `#:inject`
就成了环，链接期即拒绝。A、B 导出的是 EDSL 键，所以要等第 5 节的限制放开才用得上。

## 4. 用两个插件检验

下面是纸上的改写，没有运行过。

### 4.1 dsh-onebot-qq

```racket
(define-plugin edsl-onebot-qq
  #:host dsh
  #:inject (pluginConfig agents sessions agentPresets sessionPersistence workspaceRegistry events)
  #:optional (loader)
  #:late (commands agentDefaultModel llm userQuestions sessionTitle)
  (cfg <- read pluginConfig)
  (a <- read agents)
  (s <- read sessions)
  (p <- read agentPresets)
  (sp <- read sessionPersistence)
  (w <- read workspaceRegistry)
  (ld <- read loader)
  (c <- read commands)
  (m <- read agentDefaultModel)
  (l <- read llm)
  (q <- read userQuestions)
  (t <- read sessionTitle)
  (e <- resource "dsh/onebot/root.cjs"
       (record [events (list "session/event" "session/flush")])
       (record [config cfg] [agents a] [sessions s] [agentPresets p] [sessionPersistence sp] [workspaceRegistry w]
               [loader ld])
       (record [commands c] [agentDefaultModel m] [llm l] [userQuestions q] [sessionTitle t]))
  (put events (record [event "session/event"] [handler (js "dsh/onebot/payload.cjs" "listener" e "session/event")]))
  (put events (record [event "session/flush"] [handler (js "dsh/onebot/payload.cjs" "listener" e "session/flush")])))
```

载荷里 `part` 与 `forward` 删去，`root` 的 `lookup` 改成：`commands`、`agentDefaultModel`、`llm` 交 `ref.service`，另外两个交 `ref.get()`。

**行为有一处变化。** 现在 `live` 必需三个服务，缺一个就五个都取不到；改写以后各管各的，`llm` 不在时 `commands` 照常可用。这更接近
"缺什么少什么"，但与现有改写不同，`test/onebot.mjs` 里"llm 消失"一项要按新的行为写。

### 4.2 dsh-agent-compare

```racket
(define-plugin edsl-agent-compare
  #:host dsh
  #:inject (agents events)
  #:optional (subagents)
  #:late (sandbox commands sessionController profileContext workingDirectory llm)
  (a <- read agents)
  (s <- read subagents)
  (sa <- read sandbox)
  (co <- read commands)
  (se <- read sessionController)
  (pr <- read profileContext)
  (wo <- read workingDirectory)
  (ll <- read llm)
  (e <- resource "dsh/compare/root.cjs"
       (record [tools (list "agent_compare_start" "agent_compare_status")]
               [events (list "system-prompt/assemble" "agent/pre-step")]
               [injects (list "commands" "webServer+connection")])
       (record [agents a] [subagents s])
       (record [sandbox sa] [commands co] [sessionController se] [profileContext pr] [workingDirectory wo] [llm ll]))
  (put events (record [event "system-prompt/assemble"] [handler (js "dsh/compare/payload.cjs" "listener" e "system-prompt/assemble")]))
  (put events (record [event "agent/pre-step"] [handler (js "dsh/compare/payload.cjs" "listener" e "agent/pre-step")]))

  (part start #:inject (tools)
    (put tools (record [name "agent_compare_start"] … [execute (js "dsh/compare/payload.cjs" "tool" e "agent_compare_start" "execute")])))

  (part status #:inject (tools)
    (put tools (record [name "agent_compare_status"] … [execute (js "dsh/compare/payload.cjs" "tool" e "agent_compare_status" "execute")])))

  (part ab #:inject (commands)
    (h <- resource "dsh/compare/sub.cjs" e "commands" (record [commands (list "ab")] [routes (list)]) (record))
    (put commands (record [name "ab"] … [handler (js "dsh/compare/payload.cjs" "command" h "ab")])))

  (part api #:inject (webServer connection)
    (c <- read connection)
    (h <- resource "dsh/compare/sub.cjs" e "webServer+connection"
         (record [commands (list)] [routes (list "/agent-compare/api")]) (record [connection c]))
    (put webServer (record [kind "prefix"] [path "/agent-compare/api"]
                           [handler (js "dsh/compare/payload.cjs" "route" h "/agent-compare/api")]))))
```

`…` 是与现有改写相同的字段。

### 4.3 结果

| | onebot-qq 现在 | 改写后 | agent-compare 现在 | 改写后 |
|---|---|---|---|---|
| 作者写的插件 | 2 | 1 | 6 | 1（内有 4 个块） |
| 作者写的私有键 | 1 | 0 | 1 | 0 |
| 手写的 `live` 子插件 | 1 | 0 | 1 | 0 |
| 载荷模块 `part.cjs` | 有 | 删去 | 有 | 删去 |
| 按 3.3 节展开后的 fiber | 2 | 6 | 6 | 11 |

作者一侧的私有键与 `live` 子插件都没有了，说明粒度划对了。代价在最后一行：fiber 变多，诊断要能折叠（第 7 节）。

**没有消去的。** `sub.cjs` 与 `root.cjs` 都还在。它们的存在是因为业务逻辑原样取自发布包，要在假 ctx 上重放原插件的 `apply` 与
`inject` 回调，与依赖粒度无关。新写的插件不需要它们。

## 5. 导出名：kSub 挡住的一半

链接期要求子插件依赖的导出名，父插件也声明（端口除外）。外层一声明就有了这个依赖，它变了外层跟着重载，块便失去意义，`#:late` 同样如此。
所以第一版里，这两样只对**宿主端口**真正有用。上面两个插件用到的全是端口。

这条限制有来由。子 fiber 不自己挑提供者，spawn 时继承父 fiber 的选择，以后不再改，于是它的组件始终是父 fiber spawn 的那一个，
正是核心不变式 `Episode.Corr` 的 `co_spawn` 要的（[keys/DESIGN.md](../keys/DESIGN.md)）。让 `#:rewind` 对子 fiber 生效，卡住的也是 `co_spawn`
（[ROUTES.md](../docs/ROUTES.md) 第 5 条）。

三种出路：

1. 只支持端口。第一版取这个。
2. 让块自己选择。带作用域的反应已经由反应子 fiber 自己选实例（[PROTOTYPE.md](PROTOTYPE.md) 10.36），但反应不在合流定理内，不能直接照搬。
   要把 `co_spawn` 放宽成"组件除选择外相同"。
3. 外层替块选择而自己不依赖。选择变了，仍要有人重新选，等于把第 2 种的难处挪到外层。

第 2 种值得做：放宽 `co_spawn` 可能同时解开块、`#:late` 与子 fiber 回卷三处。它要动核心不变式，应当等第一版证明有用以后再开始。

## 6. 租约（不在第一版里）

想要的是"调用进行中，提供者不走"：

```js
await ref.use(async (llm, signal) => { … });
```

做法是让 `cell-set` 的释放等在途的 `use` 都结束，提供者随之被守卫 `held` 挡住。难处有两个。

**死锁。** 处理器在 `use` 里做一件要等本服务卸载的事，就等到自己头上，例如一个工具在调用中停用 `llm` 的提供者并等它停下。两个插件互相
调用期依赖（3.5 节不成环的那种）时，各持对方的租约，同时卸载也会互等。这些等待发生在载荷里，分析器看不见。

**释放要能异步。** rt.js 里释放是同步的一步，演算里也是一个原子步。fork 核心的 `fiber.hold` 允许异步释放，但适配层在两条线上都不等它；演算没有这一步。

初步的取舍是先触发 `signal`，再等，过了时限就不等、按泄漏记下。时限只影响卸载多快完成，不影响终态。先不做：第一版已不弱于现状，
要有真实插件出错的例子再加。

## 7. 诊断

- `Manager.why`、`explain` 与分析报告把块列在所属插件之下：`edsl-agent-compare / api：等 webServer`。
- `late-*` 块平时不列，只在问到这个引用时说明："llm 不在，调用期引用 `l` 现在取不到"。
- 块 PENDING 不算插件有问题，但要看得见：外层是 ACTIVE，用户容易以为全部功能都在。

标记沿用现有规则：第 j 次 spawn 的作用域是 `父作用域/j`，所以在前面插入一个块会改变后面各块的标记，进而可能改变层并列时的先后
（按标记的字典序决胜）。改成按块名取作用域更稳，等于改现有规则，单独决定。

## 8. 要证的

| | 命题 | 状态 |
|---|---|---|
| P-1 | 捕获的句柄在块装着时有效 | 已有：`HandleScope.child_keeps_handle` |
| P-2 | 展开结果满足 I1 | 不必另证：分析器检查展开后的程序，`ProvLinear.i1_sound` 适用 |
| P-3 | 只有块依赖的键变了，外层与别的块不动 | 预计是 L1（[LOCALITY.md](../docs/properties/LOCALITY.md)，`Reach.v`）的推论，要写出来 |
| P-4 | 单元格里的服务总是绑着的 | 已有：`LiveCell.write_fresh` 等三条 |
| P-5 | 静止时，键有提供者则单元格里就是它，没有则为空 | 要证。预计由 `quiet_settled` 加 P-4 得到 |
| P-6 | 加载结果与调用期引用无关 | 要证。程序拿引用无法分支，`acquire` 期间引用是关着的（3.2 节） |
| P-7 | 块与局部回卷的对应 | 猜想，见下 |

**P-7。** 把 `(x <- read k #:wait) s …` 译成 `(part q #:inject (k) (x <- read k) s …)`。猜想：在只含读、`put` 与 `resource` 的程序上，两者静止时持有
同样的贡献与资源（不计标记）。差别已知有四处：

1. 块里不能替外层 `provide`；
2. `s …` 失败时，失败的是块，不是插件；
3. 缺 `k` 时外层是 ACTIVE；
4. 贡献的标记不同，私有名的可见范围随之不同。

证了它，`#:rewind` 与 `#:wait` 在这个片段上就有了只用核心演算的解释，而且通用线也能跑。即便如此也不急着删它们：
第 1 条说明有些程序只有回卷写得出。

## 9. 与 Cordis 的关系

- **块就是嵌套的 `ctx.inject(deps, callback)`。** Cordis 早就有它，原插件也在用。EDSL 现在反而写得更绕，这是语言自己的缺口。块比它多的是：
  捕获什么是查过的，体是可以分析的程序。
- **`#:late` 就是处理器里的 `ctx.get(name)`。** 多的是：依赖写在头部看得见，加载期间一律取不到，服务撤掉前先清空。
- 所以第一版**不需要向 Cordis 要任何新接口**。租约若要做，才需要异步释放与"离开前先通知"。

## 10. 按 P9 的门槛核对

`part` 与 `#:late` 合起来是四样东西，性质不同，要分开审：

| | 性质 | 怎么审 |
|---|---|---|
| `part` | 纯语法糖：就是私有键、`provide` 加 `spawn` | P9 的语法糖例外 |
| `cell` | 新原语 | 照原语审：逆是不是贡献式的。它只清空自己写入的内容，应当符合，动手时核对 |
| `#:late` 的头部写法 | 建在前两样上的语法糖 | P9 的语法糖例外 |
| "Active 之前取不到"（3.2 节） | 新语义，展开解释不了 | 不算例外。理由是合流：不这样规定，加载结果取决于服务来得早晚。要证 P-6 |

语法糖例外有两个条件：

- **完全由展开定义。** `part` 满足：三个解释与链接期检查看到的都是展开以后的程序，与手写的逐字相同。
- **多个插件需要。** `part`：现有改写普遍拆成子插件。`#:late`：三个插件手写了同一个模式。

P9 的另外两条照旧适用：`part` 归在贡献（同 `spawn`），`#:late` 归在读；`part` 的位置限制哪些出自不变量、哪些是实现范围，标在 2.5 节。

## 11. 计划

| 步 | 内容 | 过关条件 |
|---|---|---|
| 1（已做） | Racket 前端加 `part`，改写 agent-compare | 除名字外，展开结果与现有的子插件相同；`test/compare.mjs` 只改名字即通过 |
| 2 | 原语 `cell`，前端加 `#:late`，改写 onebot-qq 与 agent-compare | 两个插件的 `part.cjs` 删去；`test/onebot.mjs`、`compare.mjs` 按 4.1 节的变化调整后，在通用线与 fork 线上都通过 |
| 3 | P-3、P-5、P-6；skills-manager 也改写 | 不加公理；三个 `live` 模式都消去 |
| 4 | OCaml 前端跟上，REFERENCE、TUTORIAL 更新 | 两版输出逐字相同 |
| 5 | P-7 与第 5 节的 `co_spawn` | 各自先写设计，再决定做不做 |

第 1 步的结果：五个子插件都写成了块（`live` 也是，它的载荷 `part.cjs` 照旧手写，等第 2 步）。块与手写的子插件除插件名、环境键名、字段名外
逐项相同；外层只差传句柄的 `provide`，从开头的一个变成每块一个。`test/compare.mjs` 的 7 项只换名字即通过。

## 12. 待定

1. **名字。** `part` 与现有载荷模块 `part.cjs` 重名，改写后那些模块会消失。备选 `with`、`region`。倾向 `part`。
2. **`#:late` 是否允许声明"至少要有"。** 有的插件缺 `llm` 就完全没用，照样 ACTIVE 会误导用户。倾向不加：要有就写 `#:inject`，诊断里说明缺什么。
3. **标记是否改按块名。** 见第 7 节。
4. **租约。** 见第 6 节，等例子。
5. **数据端口能否捕获。** `pluginConfig` 这样的端口读到的是数据，捕获它没有 2.3 节说的问题，但端口表里没有标出哪些是数据。等有插件需要再加。
