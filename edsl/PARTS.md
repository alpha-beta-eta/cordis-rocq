# 依赖块与调用期读取

2026-12-30。状态：`part`、`#:late` 与原语 `cell` 已在两个前端与两个运行时实现，三个真实插件已换成新写法（第 11 节第 1 至 4 步，实现见 2.6、2.7、3.6 节）；第 8 节的 P-3、P-5、P-6 已证。第 5 步的两份设计已写，决定暂不做（第 5 节与第 8 节的 P-7）。
标"猜想"的没有证明。

本文给 EDSL 加两样东西：

- **依赖块 `part`**：在插件里就地写一段有自己依赖的程序，直接用外面的变量。
- **调用期读取 `#:late`**：声明一个键只在处理器被调用时才取，它变了不重载。

`part` 是纯语法糖，**展开成现有的语言**，演算与运行时都不动。`#:late` 也展开，但要一对新原语（3.3 节的 `cell`、`cell-set`）和一条新语义（3.2 节）。
四样东西怎么审见第 10 节。

## 1. 问题

fiber 同时是依赖、失败与生命期的单位：读到的键变了，整个 fiber 重来。改写真实插件时，只好按依赖把插件拆成许多小插件。
拆开本身没有错，麻烦在拆开以后怎样传东西。

**父传子。** 外层获取的资源要交给子插件，得先私有地 `provide`，子插件再写 `#:local`、`read`、`field`。
`edsl-agent-compare` 原先是六个插件，五个子插件都以 `(r <- read compare)` 开头，只为取同一个句柄。

**子传父。** 外层的闭包在调用期要用 `llm`，又不能因为 `llm` 换了就重载。原先的办法是另起一个 `live` 子插件读它，
用资源模块 `part.cjs` 写进外层资源的可变对象，释放时清掉。agent-compare、skills-manager、onebot-qq 三个改写原先都这样做
（[LiveCell.v](../errors/theories/LiveCell.v) 刻画的就是它）。这段代码每个插件手写一遍，而且逆是载荷义务
（[PRINCIPLES.md](PRINCIPLES.md) P3 的第 3 级）。

（prime-memory 也有名叫 `live` 的子插件，但它做的是配置热更新，不是这个模式。）

`#:rewind` 能避开拆分，但它只在 fork 线上跑，只对根插件起作用（[REFERENCE.md](REFERENCE.md) 9.4.1）。本文的两样在两条线上都能跑。

## 2. 依赖块 `part`

### 2.1 写法

```racket
(part 名字
  #:inject (k …) #:optional (k …) #:late (k …)
  语句 …)
```

- 头部选项与 `define-plugin` 同义，只是这一段自己的依赖。
- 体里可以直接用外面绑定的变量（捕获）。
- 名字必写，在插件内唯一（嵌套的也算）。它用在诊断里，块的全名是 `插件/名字`，嵌套的也直接接在插件名后。
  名字也可以写成片段 `(片段 …)`，同 `spawn`，给模板用。
- 块不另写 `#:freer`：插件头部声明了，块里就能用 `try`、`par`、`#:wait`。
- `#:late` 见第 3 节：块可以有自己的调用期引用。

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
| 调用期引用（第 3 节） | 能 | 它自己就是句柄。块里用的是归这一块的视图，见 3.2 节 |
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
| 八个反例 | `racket/bad/part-*.rkt` |

### 2.7 OCaml 前端

在 `ocaml/blocks.ml`，同一个展开。`Blocks.Make (S0)` 由一个解释 `S0` 造出多了三样的签名，插件写在它上面，所以 `sym.ml` 的三个解释仍不认识块：

```ocaml
module S = Blocks.Make (S0)  open S
let p =
  plugin ~name:"p" … (resource "engine.cjs" [] (fun e ->
    part ~name:"tool" ~env:[ ("e", e) ] ~ports:[ Port.decl Dsh.tools ]
      (put_port Dsh.tools (… js "p.cjs" [ e ] …) done_)
    (read_late ~name:"l" Dsh.llm (fun l -> …))))
let plugins = complete [ p ]
```

- `part` 收块的名字、依赖、块的程序与余下的程序。`read_late` 是 `#:late` 加 `read`，不必另外声明键。`complete` 把块生成的插件排到所属插件前面。
- OCaml 的变量没有名字可取，而环境里的字段以使用处的变量命名，所以 `~env` 给捕获的变量起名，`read_late` 用 `~name`。不写时叫 `x`、`x_2`，
  只影响生成的字段名；写了没用到的会报错。
- 2.5、3.1 节的限制有一部分由类型保证：块写在反应里、块里 `provide`、块里用没声明的键、`read_late` 交不能读的端口（`ocaml/bad/part_*.ml`、
  `late_port.ml`）。其余在展开时以 `Invalid_argument` 拒绝（`negative.ml` 的 `Blocks_bad`，十一条）。

检查：`ocaml/part_plugins.ml` 与 `racket/parts/with.rkt`、`late.rkt` 是同样的插件，两个前端的 `.ast`、`.analysis`、`.js` 逐字相同；其余各组经
`blocks.ml` 物化再解释回去，输出不变；`dsh_plugins.ml` 整个写在它上面，与 `dsh.rkt` 逐字相同。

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

- 程序只能把它交给载荷：写在 `js` 或 `resource` 的参数里，也可以写在参数里的 `record`、`list` 中。`field`、`present?`、`eq?`、`if` 都不收，
  也不能 `provide`、`put`、`emit`，所以它进不了控制流。
- `llm` 出现、消失、换实例，插件都不重载。缺 `llm` 时插件照样加载。

载荷拿到的是：

| 用法 | 含义 |
|---|---|
| `ref.get()` | 此刻的服务，不在时得到 `undefined`。对应原插件的 `ctx.get("llm")` |
| `ref.forward()` | 转发对象：每次访问属性时取此刻的服务，不在时抛 `unavailable: …`；方法以服务为 `this`。给构造时就存下服务的引擎用（onebot 的桥） |

引用是冻结的对象，内容只有这两个常量函数。所以即使绕过前端的检查去读它的字段，也得不到服务在不在的信息；前端在展开期拦，是为了报错清楚。

它填上 P2 那张表里缺的一格：

| 写法 | 来源 | 缺席或变化时 |
|---|---|---|
| `(x <- read k)`，`k` 在 `#:late` 里 | 键 | 不重载；调用时取到什么算什么 |

一个键在同一个头部里只能是一种依赖，但外层写 `#:late (commands)`、某个块写 `#:inject (commands)` 不冲突：它们是两个 fiber。

第一版的限制（都是实现范围，除非注明）：

| 限制 | 出处 |
|---|---|
| 键只能是能 `read` 的宿主端口，层目标不行 | 导出名的问题见第 5 节 |
| 只在启动程序里读，不在 `on`、`each` 的体里读；处理器直接用外面得到的引用 | I2：展开里有 `provide` |
| 不在 `try`、`loop`、`par` 里读 | 同 `part` |
| 同一个头部里一个键只读一次，各处用同一个引用 | 块名由键名得来 |
| 不能写 `#:wait` | 等它出现就是加载期依赖，应写 `#:optional` |

### 3.2 加载期间一律取不到

引用只在读它的 fiber 是 Active 时开着。其余时候 `get()` 得到 `undefined`，`forward()` 的属性访问抛错，不管服务此刻在不在。
卸载一开始它就关上，局部回卷续跑期间也关着。

不这样规定，资源的 `acquire` 里就能用到服务，插件加载成不成功便取决于服务来得早还是晚，合流随之失效。加载时就要用的服务应当写
`#:inject` 或 `#:optional`。

**块捕获引用时，另取一个归块的视图。** 只规定到这里还不够：块重载时外层早已 Active，块里资源的 `acquire` 若直接用外层的引用，就取得到服务，
块的加载结果又取决于服务来得早晚了。所以展开时在块的开头插入 `(l <- resource cell (field env l))`，得到同一个单元格的视图，
外层与这一块都是 Active 才取得到。只拿来做 `cell-set` 目标的不插。

有两处仍取得到：

- **经别的句柄间接用到外层的引用。** 例如外层的资源把引用存在自己的对象里，块再把那个对象的句柄交给自己的资源，后者的 `acquire` 里调用它的方法。
  程序里看不出来，所以"`acquire` 期间不经别的句柄用外层的引用"是载荷义务，P-6 以它为前提。
- **反应的体里。** 那里的 `acquire` 用的是外层的引用，外层是 Active 的，取得到。反应本来就不在合流定理之内。

### 3.3 展开

`(l <- read llm)` 展开成一个单元格，紧接着一个块，每个键一个：

```racket
(l <- resource cell)                    ; 新原语: 空的单元格
(part late-llm #:inject (llm)
  (v <- read llm)
  (resource cell-set l v))              ; 获取: 写入; 释放: 清空
```

也就是原来的 `live` 模式，只是单元格从每个插件手写的载荷变成原语，逆的来源由 P3 的第 3 级升到第 1 级。每个键单独一块，所以
`llm` 走了不影响 `commands`。块 `q` 里的 `#:late (llm)` 生成的块叫 `q-late-llm`。

块就放在读的地方。放在哪里不影响含义：单元格何时打开只看外层是不是 Active（3.2 节），这一点不在展开里，由运行时判断。

代价是每个键多一个 fiber。适配层以后可以直接订阅服务的变化，不真的起 fiber，以展开为规格来对拍。第一版不做。

### 3.4 保证什么，不保证什么

**保证**（来自 `LiveCell.v`）：单元格里有服务时，那个提供仍然绑着，提供者还装着而且撤不走（`write_fresh`）；换提供者必须先清空单元格
（`write_view_step`、`write_view_run`）。所以 `get()` 不会交出已经撤掉的服务。

**不保证**：取到以后的事。处理器 `const s = ref.get()` 之后 `await` 了别的，`s` 可能已经被撤掉。EDSL 键上的函数此时抛 `revoked`，
宿主服务没有这层包装。`ref.forward()` 每次访问都重新取，好一些，但一次已经发出的调用仍可能跑到一半时提供者卸载。

这与现有的 `live` 模式、与原插件的 `ctx.get` 一样，没有变差。要更强的保证需要租约，见第 6 节。

### 3.5 附带的好处：不成环

调用期依赖不进外层的依赖。A 调用期用 B、B 调用期用 A 时，边只从 A、B 指向各自的 `late` 块，图仍然无环，两边都能加载。写成 `#:inject`
就成了环，链接期即拒绝。A、B 导出的是 EDSL 键，所以要等第 5 节的限制放开才用得上。

### 3.6 实现

- 前端在 `racket/lang.rkt`：头部的 `#:late`、`read` 的展开、位置检查。视图在 `racket/parts.rkt` 展开块时插入。
- 原语在 `runtime/rt.js`，两个运行时共用。`cell` 要知道取得它的 fiber 是不是 Active：rt.js 看阶段，`runtime/cordis.js` 看加载是否走完、
  是否在回卷续跑。

检查（都在 `check.sh` 里）：

| 检查 | 文件 |
|---|---|
| `#:late`（顶层、块捕获引用、块自己的）与手写的展开，`.ast`、`.analysis`、`.js` 逐字相同 | `racket/parts/late.rkt`、`late-hand.rkt` |
| rt.js：加载期间取不到（200 个随机次序）、不重载、视图、`cell-set` 不覆盖 | `test/late.js` |
| 真实的 Cordis 上同样的行为，各条线都跑 | `test/late.mjs` |
| 三个真实插件的改写，见第 4 节 | `racket/dsh.rkt`、`ocaml/dsh_plugins.ml`，`test/compare.mjs`、`onebot.mjs`、`skills.mjs` |
| 七个反例 | `racket/bad/late-*.rkt` |

## 4. 用三个插件检验

三个改写在 `racket/dsh.rkt`（OCaml 版 `ocaml/dsh_plugins.ml`），取代了手写 `live` 子插件的旧版。本节说的"原来"、"旧版"都指后者，它在 git 历史里（`a1166cc` 及以前）。
与原插件对照的测试是 `test/onebot.mjs`、`compare.mjs`、`skills.mjs`。结果见第 11 节。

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

这一版不用载荷里的 `part` 与 `forward`，`root` 的 `lookup` 改成：`commands`、`agentDefaultModel`、`llm` 交 `ref.forward()`，另外两个交 `ref.get()`。

**行为有一处变化。** 旧版的 `live` 必需三个服务，缺一个就五个都取不到；改写以后各管各的，`llm` 不在时 `commands` 照常可用。这更接近
"缺什么少什么"，但与旧版不同。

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

`…` 处的字段与旧版相同。

### 4.3 dsh-skills-manager

```racket
(define-plugin edsl-skills-manager
  #:host dsh
  #:inject (events)
  #:optional (agents)
  #:late (sessions workspaceRegistry agentPresets sandboxPolicy sessionProjections)
  (a <- read agents)
  (ev <- read events)
  (ss <- read sessions)
  …
  (e <- resource "dsh/skills/root.cjs" (record [tools …] [events …] [routes …] [providers 1]) (record [agents a])
       (record [sessions ss] [workspaceRegistry wr] [agentPresets ap] [sandboxPolicy sb] [sessionProjections sp])
       ev)
  (put events …) …
  (part tool #:inject (tools events) (put tools …) (put events …))
  (part provider #:inject (skills) (put skills …))
  (part routes #:inject (connection) (skills-routes e (list "GET" "HEAD") ("/state")) …))
```

`live` 原来读六样东西，其中 `events` 的发射器不必进 `#:late`：外层自己也往 `events` 登记监听器，本来就依赖它，所以直接 `read`，当普通参数交给 `root`。
差别是外层卸载以后发射器调用即抛错，不像从前那样什么也不发；原插件每处 `ctx.emit` 都包在 `try` 里，也不在加载时发事件，所以看不出来。

行为变化与 onebot-qq 相同：`live` 必需 `sessions`，它不在就五个都取不到；改写以后各管各的，`sandboxPolicy` 照常可用。48 条路由用一个模板写，展开结果
与逐条写的相同。

### 4.4 结果

| | onebot-qq 旧版 | 现在 | agent-compare 旧版 | 现在 | skills-manager 旧版 | 现在 |
|---|---|---|---|---|---|---|
| 作者写的插件 | 2 | 1 | 6 | 1（内有 4 个块） | 5 | 1（内有 3 个块） |
| 作者写的私有键 | 1 | 0 | 1 | 0 | 1 | 0 |
| 手写的 `live` 子插件 | 1 | 0 | 1 | 0 | 1 | 0 |
| 载荷模块 `part.cjs` | 用 | 不用 | 用 | 不用 | 用 | 不用 |
| 按 3.3 节展开后的 fiber | 2 | 6 | 6 | 11 | 5 | 9 |

作者一侧的私有键与 `live` 子插件都没有了，说明粒度划对了。代价在最后一行：fiber 变多，诊断要能折叠（第 7 节）。

**没有消去的。** `sub.cjs` 与 `root.cjs` 都还在。它们的存在是因为业务逻辑原样取自发布包，要在假 ctx 上重放原插件的 `apply` 与
`inject` 回调，与依赖粒度无关。新写的插件不需要它们。

这三个插件的 `part.cjs` 已删。别的改写（deep-view、wmcp、context、dsh-ops 等）也有同名的载荷模块，那些不是 `live` 模式，照旧。

## 5. 导出名：kSub 挡住的一半（设计，2026-12-30）

链接期要求子插件依赖的导出名，父插件也声明（端口除外）。外层一声明就有了这个依赖，它变了外层跟着重载，块便失去意义，`#:late` 同样如此。
所以第一版里，这两样只对**宿主端口**真正有用。

限制的来由：子 fiber 不自己挑提供者，spawn 时继承父 fiber 的选择，父 fiber 没有声明的名字就没有选择可继承
（[keys/DESIGN.md](../keys/DESIGN.md) 2.5 节）。

### 5.1 更正：不必动核心

本节的初稿说放宽它"要动核心不变式"，错了。核心有两处精确地检查子 fiber 的组件就是父 fiber spawn 的那一个：`Progress.SpawnProv` 与
`Episode.Corr` 的 `co_spawn`。两处都已经有绕开的办法，都不改核心：

- `co_spawn`：[ProjEpisode.v](../theories/ProjEpisode.v) 把轨迹不变式读在"基组件" `bse c` 上，只要求 spawn 的目标是它自己的基（`Hbse`），
  取基不改变秩（`Hbse_rank`）；
- `SpawnProv`：在表 `TG [γ]` 上用核心引理，它只在反应列表里多出现有子 fiber 的组件（`HandlerTables.v`）。

子 fiber 在 begin 时重选可选依赖的在场集，正是这样证的：`Ext/OptSpawn.v`，以及键卫生下的 `KeysOptionalSpawnB.v`。

### 5.2 规则

> 子 fiber 依赖的导出名，父插件声明了（必需或可选）就继承父 fiber 的选择，没有声明就像根 fiber 那样自己选。

不加新写法，也不要第三种依赖。过时的判定不变：选择与现在选出的不同，就转去卸载，重新选。

| | 现在 | 改后 |
|---|---|---|
| 父插件都声明了 | 继承 | 继承，一步不差 |
| 父插件没有声明 | 链接期拒绝；`rt.js` 停在 `undeclared` | 子 fiber 自己选，变了只重载它 |
| 块、`#:late` 用导出名 | 外层也要声明，于是一起重载 | 外层不声明，只重载块 |
| 兄弟之间用导出名 | 不行（见下） | 可以，只要 spawn 它们的插件自己不依赖这个名字 |

最后一行是顺带得到的。`keys/DESIGN.md` 2.5 节说同一棵树里不能导出给自己用，理由是 p 依赖 y 又 spawn 一个优先级更高的 y 的导出者时会反复重载，
那里标着"没有机械检查"。现在在 `rt.js` 上跑出来了：5000 步里 p 开始了 334 次，停不下来。原因在 p 自己依赖 y；p 不声明、只由它的块依赖 y，
就没有这个环，秩也排得出来。

端口本来就是这样：端口不归 kSub 管，子 fiber 自己解析。适配层遇到没声明的导出名也替子 fiber 解析（[FREER.md](FREER.md) 34.7），
所以预计适配层不用改，要改的只有 `rt.js` 的两个方法（`resolveGlobal`、`staleInherited`）、诊断与链接期检查。

### 5.3 试过的与没证的

[test/design/own.js](test/design/own.js) 用子类改 `rt.js` 的这两个方法，随机生成组件树、输入与调度。父插件都声明了时，日志与现在逐条相同（4000 例）；
不都声明时，同一串输入在四种调度下停在同一个状态，也与从头装末尾那些根相同（4000 例，其中约 1300 个 Active 的子 fiber 是自己选的）。
故意写错的规则（选过以后不看是否过时）查得出来。没有覆盖私有依赖、反应与失败。

要证的是 `kospawn_confluenceB` 去掉 `oSub` 的版本：

1. `XC` 加一个字段，记下哪些名字是继承的。`bse` 只抹掉自己选的那部分，这样才有 `Hbse`；
2. 重选保持不变式：同 `oib_rf`；
3. 进展：kSub 用在 `child_fresh`（父 fiber 的选择当前，子 fiber 的也当前）。继承的名字照旧，自己选的名字与根的情形相同；
4. 终态比较：`final_agreeG` 的 `FillChildAt` 里，自己选的名字由更低秩的对应得到，同 `fill_root`；
5. 与现在的规则一致：kSub 成立时两者走同样的步。

规模照 `KeysOptionalSpawnB.v`（约 1200 行）估计。终止性套 `Reselect.v`，它本来就把"重选"与"查继承的是否当前"写在一起。

**决定：暂不做。** 规则定下来，等需要时照这个做。理由是没有需求：`racket/dsh.rkt` 的 134 个插件里有 109 个是被 spawn 的，没有一个依赖导出名，
它们依赖的都是端口与私有名。什么时候做：出现一个块或 `#:late`，要用另一个插件导出的服务，而外层不该跟着重载。

### 5.4 子 fiber 的回卷

[ROUTES.md](../docs/ROUTES.md) 第 5 条把"回卷的 fiber 必须是根"也归到这两条不变式。同样的更正适用：取 `bse (drop c ks) = c`，两个前提都不难：
要求程序不直接 spawn 去掉了键的组件，以及去掉键不改秩（`RewindTerm.v` 已有 `Hrank_drop`）；它担心的"投影后是否仍是合法的核心状态"也不会出现，
因为只有轨迹不变式读投影，状态本身不变。

但还差一样，那里没有写：`rewind_confluence` 要求整张表都不 spawn（`NoSpawn`）。所以 2026-12-27 放开的"spawn 过的根也回卷"有安全、恢复与终止，
没有合流；子 fiber 的回卷要合流，得先把这个定理搬到 `ProjEpisode.final_agreeG` 上，根和子 fiber 一起得到。

实验（同一个 `own.js`，`rewind` 方式）：让被 spawn 的插件也回卷，4000 例，约 1.3 万次子 fiber 回卷，停下来的状态都与调度无关，也与重装相同。
故意让子 fiber 从头续跑，查得出来。

**决定：维持不放开。** 没有需求（声明 `#:rewind` 的真实插件只有 `edsl-onebot-qq-rw`，是根），`#:late` 又已经拿走了最常见的那种用处。
若要补，先补"含 spawn 的回卷合流"，它对现在已经放开的情形就有用。

**顺带查出的问题（已修）。** 根回卷后重新 spawn，子 fiber 的作用域往后数：原来是 `W/0`，换一次提供者后成了 `W/1`。
规定是"按本次加载计数"，撤掉的不算。作用域是贡献的标记，层并列时按它的字典序决胜，所以结果会取决于历史。

- `rt.js`：回卷续上与 catch 撤到选择点时没有退回计数。整个重载没有这个问题。
- 适配层（fork 线）：每次重新加载都沿用旧的计数，所以不声明 `#:rewind` 的插件整个重载以后也往后数。通用线没有这个问题。
- 层目标的 `seq` 也按加载计数，`rt.js` 里有同样的错；适配层是每次加载从 0 数，但 catch 撤掉的仍算在内。

现在 `rt.js` 按撤销栈里留下的项重数（`_recount`），适配层撤一项就减一。测试在 `test/rewind.js`、`test/catch.js`、`test/freer.mjs`；`own.js` 也改成连作用域一起比，结果仍全同。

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
| P-3 | 只有块依赖的键变了，外层与别的块不动 | 已证，是 L1（[LOCALITY.md](../docs/properties/LOCALITY.md)，`Reach.v`）的推论：`BlockLocal.block_local`、`outer_local`，见下 |
| P-4 | 单元格里的服务总是绑着的 | 已有：`LiveCell.write_fresh` 等三条 |
| P-5 | 静止时，键有提供者则单元格里就是它，没有则为空 | 已证：`LateQuiet.cell_quiet`、`late_cell_quiet`，见下 |
| P-6 | 加载结果与调用期引用无关 | 已证：`LateRef.late_irrelevant`、`late_confluence`，见下 |
| P-7 | 块与局部回卷的对应 | 原来的猜想不成立，加两个前提后随机检验没有反例；不证，见下 |

**P-3。** 证明在 [BlockLocal.v](../errors/theories/BlockLocal.v)，不用公理。起点是可达的、没有能走的步的状态，输入是块所依赖的键的提供者被卸载、
强制重启、重置，或者新插入一个。此后不管按什么次序走、走到哪里，外层与别的块的记录（生命周期、撤销表、视图）和起点相同，也没有步可走；
动的只有提供者、依赖它的块，以及这两者 spawn 出来的。前提是：

- 在场的 fiber 里，依赖提供者那一侧的键的只有这些块（和提供者自己那一侧的）。外层自己也声明了这个键，就不满足；别的插件依赖它，要把那个插件也算进会动的一侧；
- 这些块和它们 spawn 出来的不提供任何键。块的头部不能写 `#:provide`（2.5 节），所以块本身满足；块里 spawn 了会提供键的插件，或者嵌套了块
  （中间那层要提供里层的环境键），改用一般的 `sealed_frozen`：取一个组件集，它对 spawn 封闭，它提供的键只有集内的组件声明，那么集外不动；
- 外层不是提供者 spawn 出来的。外层不会是自己的块 spawn 出来的，这由依赖与 spawn 的图无环得到（`outer_local`）。

前两条都少不了：外层自己声明那个键时，重启提供者会把外层和两个块都拆掉重来；一个块提供了兄弟块依赖的键时，兄弟块跟着动（同一文件的 `Example`）。
不动的是外层的记录，不是它提供的环境的内容：`late-k` 块往单元格里写，那正是 `#:late` 要的。`late_sealed_frozen` 把一般的那条放到 P-6 的运行时上。
没有覆盖的：执行中途的反应（L1 含反应的版本在 `ReachReact.v`，没有接过来）；可选依赖。

**P-5。** 证明在 [LateQuiet.v](../errors/theories/LateQuiet.v)，不用公理。对 3.3 节那样的展开：没有能走的步、外层是 Active 时，它的 `late-k` 块一定还在；
对每个提供 p，单元格里是 p 当且仅当 `k` 此刻可见的提供就是 p。有提供者时不过期，没有时为空，两种情形是同一句话。前提是：

- 依赖与 spawn 的图无环；
- 只有根会被编排者卸载（核心的执行本来就这样规定）；
- 这一块没有失败。块里只有对已声明的键做的、不会失败的操作时，这一条自动成立（`safe_step`）。`cell-set` 只在占着时拒绝，单元格只有这一块写，
  重新加载之前又已清空，所以不会遇上；"遇不上"是对运行时的论证，不在证明里，由 `test/late.js` 查。

不要求服务的操作可交换，也不管别的 fiber 有没有失败。`late_cell_quiet` 把它放到 P-6 的运行时上，所以两条对同一个插件同时成立：
加载期间一律取不到，停下来以后取到的就是此刻的服务。`cell` 里放的是哪一个提供，模型里读作这一块的视图把 `k` 解析到的那个，同 `LiveCell.v`。
没有覆盖的同 P-6。

**P-6。** 证明在 [LateRef.v](../errors/theories/LateRef.v)，不用公理。`acquire` 写成可以多次询问引用、最后定下一个操作的载荷；每次询问按当时的状态回答，
两次询问之间别的 fiber 照常走。引用怎样回答是任意函数，所以结论不取决于服务怎样进单元格。前提有两条：

1. 正在加载的 fiber，它自己的引用一律答"没有"。这就是 3.2 节的规定，单元格与视图都满足（`look_gated`）；
2. `acquire` 只问归本 fiber 的引用。直接交给它的由前端保证（块捕获的换成视图），经别的句柄间接用到的靠载荷义务。

结论是：

- 每一步都是核心的一步，等于把引用全换成"没有"以后的那个程序在走（`rrun_core`）；
- 引用的回答换成别的，同样的步骤走到同一个状态，加载失败也算在内（`late_irrelevant`）；
- 输入相同、都停下来且没有失败的两次运行，结果在改名下一致，不管次序与引用的回答（`late_confluence`，其余前提同核心的合流定理）。

两个前提都少不了：去掉任何一条，各有两次输入相同、都没有失败的运行登记了不同的工具（同一文件的 `Examples`）。

没有覆盖的：反应（3.2 节）；可选依赖、键卫生与 `#:late` 合用，这里只在核心演算上证。

**P-7。** 把 `(x <- read k #:wait) s …` 译成 `(part q #:inject (k) (x <- read k) s …)`。初稿的猜想是：在只含读、`put` 与 `resource` 的
程序上，两者静止时持有同样的贡献与资源（不计标记）。**这句话不成立**，要加两个前提：

> 末尾必需键都在场，也没有失败时，两者静止时**占着**同样的贡献与资源。

[test/design/p7.js](test/design/p7.js) 在 `rt.js` 上随机检验（三组各 3000 例，每例同一串输入跑两种写法）：前提成立时没有一例不同，
去掉任一个前提都有不同。两种写法的差别，原来列了四处，现在是六处：

1. 块里不能替外层 `provide`；
2. `s …` 失败时，失败的是块，不是插件；
3. 缺 `k` 时外层是 ACTIVE；
4. 贡献的标记不同，私有名的可见范围随之不同；
5. **必需键走了以后留下什么。** 等着的程序（`#:wait` 停着的，或声明了 `#:rewind` 的）留着不碰这个键的前缀，块全部撤掉。而且留不留取决于历史：
   从来没有过 b 时什么也没装，有过又走了则留着前缀。块的状态只取决于现在有什么，所以**没有哪种译法能对上这一处**；
6. **缺 `k` 时前缀别人看不看得见。** 占着的相同，但停着的 fiber 还在 Loading，它的贡献在 `rt.js` 的 `published` 里不算；块版本的外层是 ACTIVE，算。

第 5 条也说明 `Ext/Rewind.v` 的合流为什么要 `AllRun`（末尾没有等着的）：不要它，结论就不对。

**证起来要什么。** 等待一侧是 `Ext/RewindOpt.v`，它只有安全与恢复，没有合流；要先补，还要刻画停着时留下的恰好是前缀。块一侧是两个插件换一个，
`Subst.v` 是逐行替换、一步对一步，套不上，要另立一个"一个程序切成两个 fiber"的模拟，用操作的交换性把两段的贡献合起来。都是新的证明，没有现成的可套。

**决定：不证，也不提供这个译法。**

- 用处有限：第 5、6 条说明它解释不了 `#:rewind` 与 `#:wait`，只在必需键齐全、没有失败时与它们一致，而差别正好出在依赖缺席的时候。
- 初稿说的"通用线也能跑"已经走过一次。按依赖键把程序切成一层层子 fiber，就是 [FREER.md](FREER.md) 第 30 节的分层，2026-12-25 撤下了，
  理由是悄悄降级（34.1 节）。
- 作者自己可以选：要前缀先用起来、`k` 来了再补上后半段，写块；要"等齐了才算装好"，写 `#:wait`。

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
| `cell`、`cell-set` | 新原语 | 照原语审：逆是贡献式的。`cell` 释放时只关掉自己造的单元格；`cell-set` 释放时只清掉自己放进去的那一个，已经占着时再放即拒绝，不覆盖。`test/late.js` 查了 |
| `#:late` 的头部写法 | 建在前两样上的语法糖 | P9 的语法糖例外 |
| "Active 之前取不到"（3.2 节） | 新语义，展开解释不了 | 不算例外。理由是合流：不这样规定，加载结果取决于服务来得早晚，`LateRef.v` 有反例；这样规定以后无关，已证（P-6） |

语法糖例外有两个条件：

- **完全由展开定义。** `part` 满足：三个解释与链接期检查看到的都是展开以后的程序，与手写的逐字相同。
- **多个插件需要。** `part`：现有改写普遍拆成子插件。`#:late`：三个插件手写了同一个模式。

P9 的另外两条照旧适用：`part` 归在贡献（同 `spawn`），`#:late` 归在读；`part` 的位置限制哪些出自不变量、哪些是实现范围，标在 2.5 节。

## 11. 计划

| 步 | 内容 | 过关条件 |
|---|---|---|
| 1（已做） | Racket 前端加 `part`，改写 agent-compare | 除名字外，展开结果与现有的子插件相同；`test/compare.mjs` 只改名字即通过 |
| 2（已做） | 原语 `cell`，前端加 `#:late`，改写 onebot-qq 与 agent-compare | 两个改写不用 `part.cjs`；`test/onebot.mjs`、`compare.mjs` 在通用线与 fork 线上都通过 |
| 3（已做） | 证 P-3、P-5、P-6；skills-manager 也改写 | 不加公理；三个 `live` 模式都消去 |
| 4（已做） | OCaml 前端跟上，`dsh.rkt` 换成新写法并删去 `part.cjs`，TUTORIAL 更新 | 两版输出逐字相同 |
| 5（设计已写） | P-7 与第 5 节的 `co_spawn` | 各自先写设计，再决定做不做 |

第 1 步的结果：五个子插件都写成了块（`live` 也是，它的载荷 `part.cjs` 照旧手写，等第 2 步）。块与手写的子插件除插件名、环境键名、字段名外
逐项相同；外层只差传句柄的 `provide`，从开头的一个变成每块一个。`test/compare.mjs` 的 7 项只换名字即通过。

第 2 步的结果：两个插件都只剩一个 `define-plugin`。`compare.mjs` 的 7 项与 `onebot.mjs` 的 8 项，
在 dsh 的 4.2.1、4.3.0 与 fork 的 4.0.0-rc.16+fork.13 三份核心上都通过；`late.mjs` 另在上游 rc.16 与兼容包上也通过。
与原设计不同的有三处：捕获的引用另取视图（3.2 节），这是原设计的漏洞；`ref.service` 改成方法 `ref.forward()`，好让引用的内容全是常量；
`late-*` 块放在读的地方，不放在程序末尾。

第 3 步的结果：三条都证了（第 8 节）；skills-manager 也只剩一个 `define-plugin`，`skills.mjs` 的 8 项在上面三份核心上都通过。
手写的 `live` 子插件到第 4 步才从 `racket/dsh.rkt` 里换掉。

第 4 步的结果：OCaml 前端有了 `part` 与 `read_late`（2.7 节），两版的 `dsh`、`with`、`late` 逐字相同。三个旧版连同它们的 `part.cjs` 换掉以前，
新版、旧版与原插件在真实宿主上走了同一个场景：dsh 0.3.0-rc.4（Cordis 4.2.1）与 0.4.0-rc.1（Cordis 4.3.0）各九次。新版与旧版每一步的工具、命令、路由、provider、
监听器与 HTTP 回应都相同，只有 fiber 清单不同。与原插件的差别仍是旧版已有的那些（如工具名被占时只坏那一块），
另有 4.1 节说的一处：agentDefaultModel 停用时只有它自己的块等待。dsh 0.2.2-rc.5 带的 Cordis 4.1.0 不在适配层的支持范围内，没有比。

onebot-qq 的回卷写法 `edsl-onebot-qq-rw`（[FREER.md](FREER.md) 第 31 节）也用过 `part.cjs`，改成自己写 `(resource cell)` 与 `cell-set`。

第 5 步的结果：两份设计都写了，都决定暂不做。

- **导出名**（第 5 节）：规则是"父插件声明了就继承，没声明就自己选"。不必动核心，实验没有反例；没有真实插件需要，所以先不做。
- **P-7**（第 8 节）：原来的猜想不成立，改对以后也解释不了 `#:rewind`，不证。
- 顺带查出并修了一处 `rt.js` 与适配层的问题（5.4 节末）：回卷后子 fiber 的作用域往后数。

两个实验在 `test/design/`，不进 `check.sh`：它们检验的是还没有做的设计。

## 12. 待定

1. **名字。** `part` 与几个改写的载荷模块 `part.cjs` 重名（三个 `live` 模式的已经没有了）。备选 `with`、`region`。倾向 `part`。
2. **`#:late` 是否允许声明"至少要有"。** 有的插件缺 `llm` 就完全没用，照样 ACTIVE 会误导用户。倾向不加：要有就写 `#:inject`，诊断里说明缺什么。
3. **标记是否改按块名。** 见第 7 节。
4. **租约。** 见第 6 节，等例子。
5. **数据端口能否捕获。** `pluginConfig` 这样的端口读到的是数据，捕获它没有 2.3 节说的问题，但端口表里没有标出哪些是数据。等有插件需要再加。
