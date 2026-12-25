# 插件 EDSL:按构造满足组件义务(设计草案)

目标:提供一个写插件的嵌入式语言,由它生成 Cordis 插件的 JS 代码,使组件义务(`Summary.v` 的
有界、有秩、相遇受控、完整提供,以及 PLUGIN-AUDIT 的 S1–S3、L1、R1–R2，即上一轮的 (a)–(e))随构造成立,或在编译期、链接期检查。
(2026-12-21 起 `Summary.v` 的活性只要有上界的秩,合流只要秩,都不再要有界与完整提供;语言照旧保证这两条,见 15.1。)

本文只做设计,不含证明与实现。服务一侧沿用 OPLIB.md 的贡献模型,本文讨论插件一侧。

文中的 Cordis 指 dsh 的 Cordis(DeepSeek Harness `9e7a095` 里 vendored 的那份,Core 是上游 `v4.0.0-rc.12` 加 dsh 的补丁),
适配层与测试都跑在它上面;上游 Cordis(`8dece7f`)不同的地方随文注明。

## 1. 动机

PLUGIN-AUDIT 的结论是:差距主要在"Cordis 允许什么"与"Cordis 保证什么"之间,改进方向是把隐含的纪律
写成义务并强制执行,让"按 Cordis 的方式写"与"满足模型"成为同一件事。lint 与 EDSL 是强制执行的两种方式:

| | lint | EDSL |
|---|---|---|
| 作用对象 | 现有的 TS 插件 | 新写或改写的插件 |
| 能做到的 | 找 bug | 义务按构造成立 |
| 代价 | 只能近似,漏报误报都有 | 要重写,表达力受限 |

两者互补。本文只讨论 EDSL。

真正起作用的不是"生成 JS",而是**程序在激活之前是一份数据**,可以被分析、被不同地解释。

## 2. 分层与可信基

```
插件源码 (EDSL)
   │  多个解释
   ├─→ JS 生成器 ──→ 生成的插件 ──→ 垫片 (rt) ──→ Cordis
   ├─→ 演算执行器 (proto 的随机调度器)
   ├─→ 静态分析 (键集、ops_k、有界、完整提供)
   └─→ 初始 AST (与 Rocq 的 Prog 对应)
```

生成的代码不直接调用 Cordis 原语,而是调用一个薄的运行时垫片 `rt`。原因是 Cordis 的语义与演算不同:

| Cordis | 演算 | 垫片的做法 |
|---|---|---|
| `Promise.all` 并发执行 disposer | LIFO 串行撤销 | 串行、逆序执行撤销栈 |
| 按回调身份注销(dsh `841f76d` 及以前;现在两个 Cordis 都按 hook 身份注销,与令牌相同) | 按令牌撤回 | `put` 返回按令牌撤回的 disposer |
| 启动函数中可以任意 `await` | 每个服务操作是原子步 | 操作内部不 `await`,只在操作之间 |
| `ctx.get` 可读任意服务 | 只能访问 d ∪ p | 只暴露声明过的键 |

可信基 = 垫片 + JS 生成器。两者都要尽量小。

## 3. 语言的形式

### 3.1 tagless final

插件写在一个抽象签名上,每种用途是一个解释。需要的解释至少有:

1. **JS 生成**:输出调用 `rt` 的代码;
2. **演算执行**:在 proto 的调度器里运行,用于差分测试;
3. **静态分析**:键集、每个键上的操作集 `ops_k`(判断相遇要用)、有界、完整提供;
4. **初始 AST**:生成与 Rocq `Prog` 一一对应的结构;
5. 文档、美化打印。

给某个服务加专用操作只需扩展签名。

### 3.2 关键约束:结果只能在对象语言中检查

不论 initial 还是 final 编码,只要续延是宿主闭包、能在宿主层面对操作结果做 `if`,分析解释器就看不到这个分支,
无法枚举到达 `Done` 的路径。所以:

- 操作结果的类型是 `repr`,宿主只能把它传给对象语言的组合子;
- 分支是签名中的方法(`if/r`、`case/r`):分析时走两边,生成 JS 时输出 `if`,执行时求值;
- 续延用 HOAS 写:`(bind (read cfg) (λ (c) ...))` 中的 `c` 在分析器中是符号,在生成器中是 JS 表达式,
  在执行器中是实际值。

这把"程序看不到状态,只能根据结果分支"变成语言层面的约束。贡献模型下分支的来源只有 F 与静态数据
(`Put` 没有结果,`Read` 读的是常量 F),所以路径枚举很便宜。

### 3.3 与 Rocq 的对应

tagless final 的程序是 `Prog` 的 Church 编码。在 Rocq 中可以把签名写成 record,`Prog` 是它的初始代数;
Racket 一侧的"初始 AST"解释就是这个初始代数。于是 Racket 中写 final、Rocq 中证 initial,
中间需要的桥只有这一个解释。

## 4. 宿主语言

### 4.1 Racket 的做法

tagless final 在 Haskell/OCaml 中由类型检查保证对象语言良类型。Racket 没有,Typed Racket 缺高阶类型,
抽象不了 `repr`。改用 Racket 自己的机制:

1. **语义**:字典传递,一个解释是实现签名方法的结构体,程序是 `(λ (S) ...)`(或用 parameter 隐式传递)。
2. **纪律**:`#lang cordis` 只导出组合子,插件模块拿不到 Racket 的 `if`、`set!`、`require`,
   宿主层面的检查写不出来。语言限制代替类型。
3. **声明与静态检查**:`define-plugin` 宏在展开期检查 `#:inject`/`#:provide` 与程序中用到的键一致,
   报错指向源码位置。

```racket
#lang cordis
(define-plugin pet
  #:inject (tools config)
  #:provide (pet-api)
  (provide pet-api (js "./api-init.js"))
  (bind (read config)
        (λ (cfg)
          (if/r (field cfg 'enabled)
                (put tools (tool "pet" #:exec (js "./exec.js")))
                (done)))))
```

### 4.2 与 Haskell/OCaml 的比较

| | Racket | Haskell/OCaml |
|---|---|---|
| 程序检查不了结果 | 语言限制,工程上的封闭,漏导出一个绑定就破 | Haskell 中是参数性,`forall repr. Sym repr => repr a` 的 free theorem;OCaml 中不是:多态相等、`compare`、`Hashtbl.hash`、`Obj.magic` 对抽象类型都能用,只在"不用这几个函数"时成立,要靠遮蔽或 lint,见 10.2 |
| 键集 k ∈ d ∪ p | 展开期检查 | 放进类型:OCaml 多态变体 ``[< `Tools \| `Config ]``;Haskell 的 indexed monad 还能跟踪已提供的键 |
| 完整提供 | 展开期枚举路径 | 可做成类型检查(代价高) |
| 有秩、相遇受控 | 链接期 | 链接期(全局性质,进不了类型) |
| 报错 | 完全可定制 | 类型层编码的报错难读 |
| 表层语法 | 自由 | 受限 |
| 生成 JS | quasiquote 构造 JS AST | 需要另写 |
| 现有代码 | `programs/cordis*.rkt` 的调度器可直接复用 | 无 |
| 验证运行时 | 无 | Rocq 抽取到 OCaml,再经 Melange 或 js_of_ocaml 到 JS |

最后一行是 OCaml 最强的理由:演算的解释器(LIFO 撤销、按令牌撤回、`target` 追赶)可以在 Rocq 中写和证,
再抽取成 JS 运行时,可信基中最微妙的部分从手写变成抽取。这条路原则上可行,但抽取代码中的 `Obj.magic`、
性能、与 Cordis 的 Promise 接口对接都要实测。

**决定(暂定)**:两步走。先用 Racket 定签名与表层语言(便宜,复用 proto);签名稳定后,把运行时放到
Rocq → OCaml → JS 上。插件 EDSL 是否迁到 OCaml,看抽取路线是否走通再定。签名本身与宿主语言无关,
迁移成本主要在表层语法与展开期检查。

## 5. 义务如何保证

| 义务 / 审计项 | 保证方式 | 时机 |
|---|---|---|
| (a)(b) 访问的键在 d ∪ p 中,p 静态 | `inject`/`provide` 元数据由程序生成;`ctx` 只暴露声明的键 | 构造 |
| 有界 | 启动程序中没有一般递归;宿主层的循环在生成时展开 | 构造 |
| 相遇受控 | 只有 `Read`/`Put`,G 取全关系 | 构造 |
| 完整提供 | 枚举到达 `Done` 的路径 | 编译期 |
| (d) 效应都登记在 fiber 上 | 只生成经 `rt` 登记的调用;资源用 `resource`(第 6 节) | 构造 |
| (e) 反应用子 fiber 承载 | `on` 处理器编译成子 fiber(`O-React`) | 构造 |
| 有秩 | 对整张组件表检查依赖与 spawn 无环;混入手写 JS 插件时只覆盖 EDSL 部分 | 链接期 |

### 5.1 载荷

业务逻辑(工具的 `execute`、路由处理器)是不透明的 JS 载荷 `(js "...")`:生成器原样嵌入,执行器换成
Racket 桩,分析器当作未知。载荷若捕获 `ctx`、碰 `globalThis` 或模块级状态,保证就漏了。JS 无法强制隔离,
所以保证的形式是**载荷满足纪律时成立**:

- 载荷收到受限的能力对象,不收到 `ctx`;
- 启动代码中读到的值(如 F 中的配置)以函数参数传给载荷,不经闭包或全局变量;
- lint 检查载荷文件不引用 `ctx`、`globalThis`,没有模块级可变状态。(已有,`edsl/lint.js`,见 10.15。)

外部持久世界(文件、凭据、配置文件)不在定理范围内(审计结论 3)。

### 5.2 与外部世界的边界

演算的性质(合流、恢复精确、级联卸载)说的是受管状态 S:绑定、贡献多重集、fiber。外部世界不在 S 中,
所以和外部交互之后,性质变成**相对于载荷义务**的:外部一侧满足义务时性质成立,与总结定理把服务规格当作
假设是同一种结构。插件与外部只有四条通道:

| 通道 | 方向 | 演算还保证什么 | 前提 |
|---|---|---|---|
| 事件 `on`/`emit` | 外 → 内 | 全部:反应是子 fiber,效应入栈,随父撤销 | 无;终态依赖事件序列,合流指给定输入时与调度无关 |
| 资源 `resource` | 内 → 外,加载时 | 恢复精确延伸到外部世界 | `release` 确实是 `acquire` 的逆(载荷义务) |
| 载荷闭包 `js` | 内 → 外,调用时 | 卸载后闭包作废,调不到 | 闭包运行时做什么不归演算管;它发起的异步工作卸载后是否停止,也不管 |
| 读外部状态 | 外 → 内 | 外部读取 `(x <- ext 请求)`(10.20):世界是确定的输入,按世界展开后就是核心程序,核心定理原样适用 | 一次运行里同一个请求同一个回答(运行时按组件与请求记住回答);重新读世界由编排者替换组件。也可以照旧由边界插件把外部来源提供为一个键,外部变化即重新 provide |

原型最初有两个漏洞,现已补上(`rt.js`):

1. **载荷在加载时运行。** `(js p e …)` 原先编译成 `payload(p)(e …)`,工厂在加载时被调用,它的效应不入撤销栈,
   结果还能经 `eq` 进入 `if`,外部世界因此能影响控制流。现在编译成 `I.lazy(p, [e …])`:加载时只求值参数
   (都是 S 中的数据),连 `require` 都不做;宿主第一次调用闭包时才构造。加载期间载荷效应为零,
   对这个值做条件判断只能得到常量(函数恒为真,`===` 恒为假)。所以不需要在类型上把载荷值与普通值分开。
2. **卸载后闭包还能用。** 撤回 put 只是把贡献从 C 中删去,宿主若缓存了 `exec` 照样能调用。现在 put 与
   provide 的值里的函数都包上可撤销的包装(`seal`),撤销对应的操作时作废,之后调用即抛 `revoked`。
   重新加载产生新的闭包,旧的不会复活。经别的插件转手贡献的函数会再包一层,任一层作废即作废。

`resource` 也可以是运行时的原语(10.11 计时器、10.12 子进程、10.13 调用期作用域、10.14 服务器与连接、10.16 文件监视器、10.17 Worker),这时逆由运行时给出,不在这条义务之内。
`resource` 的载荷模块在加载时 `require`,模块顶层代码会运行;这属于 `acquire` 的一部分,由同一条义务覆盖。
可信基于是成为:垫片 + 生成器 + 载荷,载荷的义务是**工厂与模块顶层无外部效应、`release` 逆 `acquire`**。
`release` 失败时的语义已在 `errors/Resource.v` 中定下:受管状态照常撤销,外部资源记为泄漏,只作诊断,
不标在 fiber 上;无论哪些释放失败,核心定理在 S 上照样成立,且没有静默的泄漏(`rinv_reachable`、`all_unloaded`)。
垫片按此实现(2026-11-29):`release` 抛错时记入 `leaked`,fiber 照常卸载;`Manager.resources()` 给出仍持有、
已释放、已泄漏三类。
剩下演算说不了的只有闭包本身做得对不对,那本不是生命周期演算的事。调用期的效应若需要管理(如 `exec` 启动子进程),
下一步是给闭包一个随插件卸载而关闭的作用域,在其中获取的资源一并释放。

**资源句柄(2026-11-29)。** 这个作用域现在有了一半:`resource` 的结果交回程序的是一个不透明句柄(`rt.js` 的
`handle`),不是资源本身。句柄是冻结的空对象,只由程序决定(哪次 `resource` 得到哪个),所以交回程序不会让
外部世界进入控制流。程序只能把它作为参数交给载荷(`I.lazy` 的参数、别的 `resource` 的参数),载荷在构造时
取到资源本身;资源释放后句柄作废,再构造即抛错。用到句柄的 put 必然在 `resource` 之后入栈,于是先撤销:
闭包作废总在资源释放之前。多个闭包因此可以共享一份随插件卸载而释放的状态(计时器、缓存、连接),
这正是 dsh 插件业务逻辑的常见形状(10.7)。另一半是闭包在调用期新获取的资源,现在由调用期作用域承担
(原语 `calls`,10.13):载荷经作用域获取,作用域随插件卸载关闭,在途调用获取的东西一并释放。

## 6. 表达力

对照 PLUGIN-AUDIT 上一轮的 6 个插件 (本轮扩充到 26 个，结论见该文档)。

### 6.1 已经能表达的

- 登记类扩展:工具、路由、slot、监听器、`tools.restrict`、覆盖写配置,都是带优先级的 `Put`(OPLIB 第 5 节);
- 提供者的配置给依赖者读:F 与 `Read`;
- 按功能拆分的子 fiber:dsh-context 的 `watch*Channel` 即带依赖的 `Spawn`;
- 运行期反应:子 fiber;
- 业务逻辑:载荷。

### 6.2 缺口(按优先级)

1. **资源原语 `resource`。** 计时器、子进程、裸 disposer 的路由是审计中最常见的 bug(d)。在载荷中成对给出
   acquire/release,登记在 fiber 上,按 LIFO 释放。它作用于外部世界,恢复精确性不覆盖,但保证卸载后不泄漏。
   没有它,EDSL 消不掉最该消掉的那类 bug。
2. **可选依赖。** 6 个插件都有(dsh-context 约 30 处)。没有它,作者只能硬依赖(在缺服务的宿主上停在 PENDING),
   或在载荷里偷偷 `ctx.get`。演算中的扩展:视图 ω 允许可选键取 ⊥,提供者出现或消失时 `target` 改变,
   fiber 重新加载。仍由 `target` 驱动,静态组装在有秩时仍唯一;合流的证明要重做。
   **已形式化**(EXTENSIONS.md 第 1 节,E1a–E1e):出现与消失两个方向一律重载,秩沿可选依赖边也要递增;
   安全、不死锁、终止、恢复、合流(含 spawn 与编排交错)都已证,子组件与处理器也可以有可选依赖(E1f,`ProjEpisode.v`)。
   原型中的 `read?` 已按这个语义实现。
3. **带谓词的贡献。** "有 `ls` 才起别名"、按 `desktopProfiles` 选分支这类逻辑,OPLIB 推给 view,但 view 由
   服务作者写,插件需要新的条件时服务未必支持。改为贡献携带纯谓词,如 `(put shell (when-present 'ls alias))`,
   由 view 在最终的多重集上求值。否定("没有 X 时才生效")会产生非单调不动点,需要分层,或只允许正条件。
   贡献键(CONTRIB.md)已经把"表是存活贡献的函数"做成了服务模型,谓词若进语言,应当作为贡献键的
   推导函数的一部分,而不是另开机制。**已做**(10.33):守卫是值的一部分,否定在存活多重集上分层。
4. **异步初始化。** 如 dsh-pet 下载 Electron、读文件后再登记。演算中操作是原子步,没有"启动中途 await
   外部 IO"。候选:做成结果不透明的外部读取操作(重放结果可能不同,合流对它不成立,要明说);或要求移到
   Active 期间的反应中。
   **已定**(`errors/Async.v`,errors/DESIGN.md 5.2):采用前者,形式是**确定的外部读取** `EExt e κ`。
   外部世界是输入 `world : 组件 → 请求 → option 回答`,一次运行中同一请求同一回答;按世界展开后就是核心程序,
   核心定理原样适用,合流说的是同一个世界下的执行。需要外部数据的服务操作写成"`EExt` 之后跟一个操作,
   外部数据作为参数"(DESIGN.md D6 的 prepare/commit)。重新读取外部世界由编排者替换组件完成。
   外部拒绝与程序失败可以区分(`AsyncKind.v`)。语言里是 `(x <- ext 请求)`,见 10.20。
5. **运行期可变设置。** F 冻结。用户在运行期改设置只能作为反应 `Put`,"最近一次生效"需要时间顺序。
   反应不在合流定理内,这里可以放宽。

### 6.3 刻意不支持

- ~~**交集生命周期**~~ 已支持(10.9):带作用域的反应 `(on ev (x) #:scope agent e …)` 即演算的 `I-React n i e`
  加上对 agent 条目键的依赖(EXTENSIONS.md 第 3 节,`Ext/Intersect.v`);`tools.restrict` 是 agent 作用域的端口。
  ~~把子插件挂进别人的上下文(dsh-ops 的 `agent.ctx.plugin`)还没有端口~~:有了 `(mount p)`(10.59);dsh-ops 的改写(10.27)
  不改用它(理由见 10.59),仍把这一层留在载荷里,由回调的资源兜住。
- **编排者**(dshmarket):需要另一套语言与义务。义务已经定下(O1–O5,`Ext/Orchestrator.v`),编排者是输入源
  而不是父 fiber,仍不放进插件 EDSL。
- **元层**(猴补丁、`internal/get`、`internal/dispatch`):排除。

### 6.4 覆盖面粗估

| 插件 | 现在 | 补上 6.2 的 1–4 之后 |
|---|---|---|
| dsh-windows-mcp | 差资源与可选依赖 | 基本能写,`restrict` 走 view;已改写(10.10),`restrict` 走带作用域的反应里的资源 |
| dsh-whale-widget | 差资源 | 能写 |
| dsh-pet | 差可选依赖、子进程、异步下载 | 能写;宿主半侧已改写(10.21) |
| dsh-context | 可选依赖过多 | 大部分能写,猴补丁除外;宿主半侧已改写(10.26),工具归因不运行 |
| dsh-ops | 交集生命周期、运行期设置 | 一部分;宿主半侧已改写(10.27、10.28),agent 上的子 fiber 是载荷,覆盖默认配置在 Linux 与 Windows 上的结构 |
| dsh-token-diet | 可选依赖、按服务在场选载体 | 能写;宿主半侧已改写(10.38),要 put 到可选键(10.37) |
| deep-view | 调用期读的服务、撞名吞错 | 能写;宿主半侧已改写(10.39),工具与路由各一个子 fiber |
| dsh-agent-compare | 异步启动、调用期读的服务、`ctx.inject` 回调 | 能写;宿主半侧已改写(10.40),比较器在外层,工具、命令、路由各一个子 fiber |
| dsh-plugin-wallpaper-engine | 九行一族、给子包行提供服务、启动自检 | 主行能写;已改写(10.41),服务经 `hostServices`,五族路由各一个子 fiber;八个子包行照旧 |
| dsh-skills-manager | 调用期 `ctx.emit`、每个 agent 上的 provider、48 条路由 | 能写;宿主半侧已改写(10.42),要 `events` 的发射器与 `skills` 的 put |
| dsh-onebot-qq | 十个硬依赖、条目配置、对外连接 (正向 WS 或反向监听) | 主条目能写;已改写(10.43),配置经 `pluginConfig` 读,调用期的服务进 live,连接与桥在外层;设置页那一行照旧 |
| dsh-qqbot | 猴补丁 userQuestions.ask 且不还原 (S3)、按 apply 那一刻服务在不在登记 (C2)、对外连接 | 宿主半侧已改写(10.47),问答改为 `user-questions/request` 的应答者,可选服务各进一个子 fiber,bot 归外层资源 |
| dsh-image-gen | 嵌套 inject 挂错 ctx (R1)、不归 fiber 的 OAuth 回调服务器 (R2)、全是 volatile 的配置 | 宿主半侧已改写(10.46),回调重放时根 ctx 的 inject 落在子 fiber 上,登录服务器归外层资源,配置经 liveConfig 调用期读 |
| dsh-genui | 档位是插件状态 (C3)、volatile 配置 | 宿主半侧已改写(10.45),档位改由外部读取从条目配置读,volatile 更新只重载读了它的子 fiber;12-17 档位改为外层的持久数据(20.6) |
| dsh-prime-memory | 两处 `internal/service` 监听补挂设置与路由 (S3/C2)、未 inject 的 settings/agents (S1)、引擎随任何 inject 的服务重启重起 (P3) | 宿主半侧已改写(10.48),引擎在根上起一次,设置、路由、命令、投影、监听器、工具组各一个子 fiber,工具组随 volatile 的 live 节开关 |
| dshmarket | 编排者 | 不在范围内 |

## 7. 表达力之外的可用性

- **载荷传参**:见 5.1。必须有明确的通道,否则作者会绕过去。
- **调试**:生成的 JS 带 source map,指回 EDSL 源码。
- **报错**:违反义务时用插件作者的话说,例如"两个插件可能同时登记同名工具",而不是"meet 关系不在 G 内"。
- **采用**:第三方作者写 TS。Racket 版是研究产物;给人用时,同样的约束可以做成 TS 库(类型限制 `ctx` 上的键,
  程序先构造成数据,解释器检查后再激活)。

## 8. 验证

Rocq 证的是演算,生成的 JS 在真实 Cordis 上的行为与演算之间还没有桥。在走通第 4.2 节的抽取路线之前,
用差分测试:同一份 EDSL 程序,一边在 proto 调度器中随机调度,一边生成 JS 在真 Cordis 上运行,比较 view 的值。

演算与真实 Cordis 之间的差分测试已经有了(`difftest/`):从 `Calculus.v` 抽取 `step`,把 Cordis 上记下的
事件序列逐步重放,插件可以写成 async 生成器,即 EDSL 的写法。它测的是 Cordis ⊆ 演算,插件由规格生成,
不经 EDSL(下面的 edsl 写法除外)。

EDSL 程序经适配层(`edsl/runtime/cordis.js`,10.5)在真实 Cordis 上运行的对拍也已经做了(`DIFFTEST_STYLE=edsl`):
除了宿主层的差异 c,与演算全部一致,差异 e 消失。

`rt.js` 与抽取的 `step` 的对拍也已经做了(`difftest/rt/`,2026-11-29,docs/research/README.md 课题 6):同一组用例
在 `rt.js` 上运行,每走一步就在演算上走对应的标签并比较状态,粒度比落定细。服务实例是贡献多重集
(`Services/Listeners.v`)。结果与发现的 bug 见 difftest/README.md "rt.js 对拍"。

## 9. 要做的事

状态截至 2026-12-05。

| # | 事项 | 状态 |
|---|---|---|
| 1 | 定签名:贡献模型的 `Read`/`Put`、`Provide`、`Spawn`、`on`、`if/r`/`case/r`、`resource`、`js` 载荷 | 原型完成(第 10 节);要跟上演算的部分见第 12 节 |
| 2 | Racket 实现:`#lang cordis`、`define-plugin`、四个解释(JS 生成、演算执行、静态分析、初始 AST) | 三个解释完成,另有 OCaml 版;演算执行的解释不再做:它原本服务于差分测试,已被 rt.js 与抽取的 `step` 的逐步对拍(第 8 节)取代 |
| 3 | 写垫片 `rt`(手写版) | 完成;已补上 restart、失败按视图记录、释放失败的记录,与 keys/、贡献键的不一致见第 12 节 |
| 4 | 演算扩展可选依赖,重做合流证明(Rocq) | 完成(EXTENSIONS.md E1a–E1e) |
| 5 | 第一批改写:dsh-windows-mcp、dsh-whale-widget。它们主要是路由加工具,而它们的 bug 正是 (d) 类泄漏,最能检验 `resource` 与语言的实际可用性 | 完成:dsh-whale-widget(10.7)、dsh-windows-mcp(10.10),都由前端生成,在真实宿主上与原插件对照跑过 |
| 6 | 差分测试 | 演算对 Cordis 已有(`difftest/`);`rt.js` 对抽取的 `step` 已做(`difftest/rt/`);EDSL 程序经适配层在 Cordis 上已做(`DIFFTEST_STYLE=edsl`,第 8 节),含带载荷的反应(10.29);键卫生与各扩展的组合、贡献键、分层各有对拍(difftest/README.md) |
| 7 | 评估 Rocq → OCaml → JS 的运行时抽取 | 暂缓(随路线 8 冻结);`difftest/Extract.v` 已能把 `step` 抽到 OCaml,js_of_ocaml 已装好 |

## 10. 原型(2026-11-19)

代码在 `edsl/`,`sh edsl/check.sh` 在 WSL 中跑全部检查。Racket 与 OCaml 各实现了第 9 节第 1–3 步中的签名、
三个解释(初始 AST、JS 生成、静态分析)和链接期检查,垫片 `rt` 是手写的。示例是 7 个插件,覆盖
贡献、冻结的 F、可选依赖、资源、反应、spawn、有条件生效的贡献(由 view 判断)和同名冲突。

### 10.1 结果

- **两版输出逐字相同**:同一组插件的 AST、JS 和分析报告逐字节相同。签名确实与宿主语言无关;
  迁移的成本只在表层语法和检查方式上。
- **生成的 JS 满足生命周期性质**:在 `rt` 上测试通过以下几项:200 个随机调度(随机安装顺序、
  安装之间随机走若干步)到达同一终态;卸载 pet 等于没装过 pet;可选依赖出现和消失时重新加载;
  反应的效应随父 fiber 撤销;撤走提供者时依赖者级联卸载;全部卸载后资源计数归零;
  加载期间(包括 200 次随机装卸)载荷工厂一次也没被调用;卸载后宿主缓存的闭包调用即抛错(见 5.2)。
- **JS 中程序的形状**:插件体是生成器,每个 `yield` 是一个原子操作,放弃加载就是 `gen.return()`。
  生成器就是 JS 中的 free monad,与 `Prog` 一一对应。`seq` 编译成带标签的块,`done` 编译成 `break`。

### 10.2 两个宿主的比较(实测)

| | Racket | OCaml |
|---|---|---|
| 未声明的键 | 展开期报错,中文信息,指向源码位置 | 类型错误:"does not allow tag(s) `Agents" |
| 反应中 provide | 展开期报错 | 类型错误:反应的 `'p` 是 `no_provide` |
| 宿主层面检查结果 | 写不出来,但报错是 syntax-parse 的通用信息 | 模式匹配写不出来;**多态相等 `=` 能通过类型检查**,只在生成时因比较函数值而抛异常 |
| 完整提供、有秩、provide 之前不用自己的键 | 分析器 | 分析器(与 Racket 相同的报告) |
| 声明列表 ⊆ 键集 | 展开期 | 类型(列表中的键必须在标注里) |
| 键集 ⊆ 声明列表 | 展开期 | 只能靠分析器 |
| 作者的负担 | 无标注 | 每个插件要写键集标注;插件名与键名会互相遮蔽 |

两点是实现时才发现的:

1. **Racket 的解释必须在渲染的整个动态范围内生效。** 续延在渲染时才被调用,如果只在构造 repr 时
   `parameterize` 解释,就会在调用续延时丢掉它。用 parameter 实现字典传递很脆弱;OCaml 的 functor
   在静态上确定了解释,没有这个问题。
2. **OCaml 的参数性有漏洞。** 多态相等、`compare`、`Hashtbl.hash`、`Obj.magic` 对抽象类型都能用,
   所以"程序检查不了结果"不是 free theorem 给出的保证,而是"不用这几个函数"时才成立。目前 repr 恰好是函数,
   误用会在生成时抛异常,但换一种表示(比如字符串)就会悄悄通过。补救办法:在插件模块中遮蔽这几个函数,
   或者用 lint 检查。第 4.2 节表中"参数性"一行已按这一点修正。

另外,OCaml 键的定义需要协变的 `type +'k t`,否则在值限制下 `Key.v "tools"` 不能多态。
dune 在 `/mnt/d` 上建不了 socket,构建目录要放在 Linux 文件系统中。

### 10.3 垫片

写测试时在 `rt` 里发现了一个 bug:`emit` 一边遍历累加器一边往表头插入,于是无限循环。
这说明手写的垫片本身就需要验证,支持第 4.2 节中把运行时改为从 Rocq 抽取的方向。

### 10.4 没有做的

- 垫片不在真实的 Cordis 上运行,`rt` 是一个独立的演算实现。(2026-11-29 已有 Cordis 适配层,见 10.5。)
- 没有和演算做差分测试,测试直接检查 `rt` 上的性质。(2026-11-29 已补上:对照物是 `difftest/` 抽取的 `step`,
  而不是 proto 的解释器,见第 8 节。)
- 带谓词的贡献没有进语言,示例中的条件生效靠的是 view 解释贡献中的数据(`when` 字段)。(已进推导函数,10.33。)
- 异步初始化、载荷 lint、source map 没有做。载荷义务(5.2)目前没有任何检查(2026-11-30 有了载荷 lint,见 10.15)。异步初始化的语义已定(6.2 第 4 条)。source map 见 10.30。
- 载荷闭包调用期的作用域(卸载时停止它发起的异步工作、释放它获取的资源)没有做。(2026-11-30 已有,见 10.13。)
- Rocq → OCaml → JS 的运行时抽取没有尝试(js_of_ocaml 已装好)。

以上截至 2026-11-22 原型提交时;此后的改动见 10.5 起各节,演算一侧的进展对它的要求见第 12 节。

### 10.5 Cordis 适配层(2026-11-29)

`runtime/cordis.js` 把生成的插件变成真实 Cordis 的插件:`toCordis(plugin)` 返回 `{ name, inject, apply }`,
只用 `apply` 收到的 `ctx`,不引用 Cordis 本身。第 2 节表中的四处差别这样处理:

| Cordis | 适配层 |
|---|---|
| `Promise.all` 并发执行 fiber 上的 disposer(差异 e) | `apply` 交出的第一项是唯一的 fiber 级 disposer,它按逆序逐项 `await` 适配层自己的撤销栈。`ctx.provide`、`ctx.plugin`、`ctx.on` 的 disposer 一登记就从 fiber 上摘下,放进撤销栈。这是唯一碰 Cordis 内部(`fiber._disposables`)的地方 |
| 启动函数中可以任意 `await` | `apply` 返回 async 生成器,一条指令一次迭代;Cordis 在两次迭代之间检查 epoch,变了就放弃加载 |
| 按回调身份注销(dsh `841f76d` 及以前;现在两个 Cordis 都按 hook 身份) | 贡献是条目对象,撤销时按身份删掉这一项,值经 `seal` 包装、撤销即作废 |
| `ctx.get` 可读任意服务 | 读写只按声明的 inject/optional/provide 解析;服务名是 `edsl_<键>` |

守卫不用另做:Cordis 卸载提供者之前本来就先等全部依赖者卸载(dsh `fiber.ts:734-740` 的 `_unload`)。

**可选依赖。** Cordis 没有可选依赖。有可选依赖的插件变成外壳 fiber:只 inject 必需依赖,监视可选依赖的
提供者是否 Active,按在场集 S spawn 内层 fiber(inject 必需依赖 ∪ S),S 变了就卸载内层、按新的 S 重新
spawn。语义就是 Ext/Optional.v 的"在场集变化时一律重载",区别在于重载的是内层,外壳的状态只反映必需依赖。

**测试**(`test/cordis.mjs`,`check.sh` 的最后一步)。在 dsh 的 Cordis 上跑 `test/run.js` 的各项:
静态组装、50 个随机安装顺序(安装之间随机让出事件循环)终态相同、卸载 pet 等于没装过、可选依赖出现和消失时
重载、反应随父 fiber 撤销、撤走提供者时级联卸载、卸载后闭包作废、释放失败记为泄漏、程序失败时已登记的
效应撤销;外加一项 Cordis 本身不保证的:父 fiber 等子 fiber 移除之后,才撤销 spawn 之前的效应。12 项全部通过。
最后这一项做过变异检查:把子 fiber 的 disposer 留在 Cordis 的 fiber 上(即用 Cordis 自己的并发卸载),
子 fiber 释放资源时父 fiber 更早的贡献已经被撤掉,测试失败,即差异 e 在生成的插件上复现。

写的时候遇到的两处:

1. **`apply` 必须是箭头函数。** 普通 `function` 会被 Cordis 当成类,用 `new` 调用,返回的生成器被当作实例,
   插件体一次也不运行,fiber 却照样 ACTIVE。difftest 的注释里记过同一件事。
2. **外壳的换代任务要由外壳的 disposer 收尾。** 换内层是一串异步动作;最初内层的 disposer 留在外壳 fiber 上,
   外壳卸载时排队的任务还可能再 spawn 一个内层,它的 disposer 登记在外壳已经清空的列表之后,永远不会执行,
   每次装卸泄漏一个资源。现在外壳的 disposer 先停队列,再卸载当前内层,内层的 disposer 只由它负责。

**还没有做的。**

- ~~只在 Node 里直接加载 Cordis 源码运行,没有进 dsh 宿主;服务只有 EDSL 自己的贡献绑定。~~ 已有 dsh 服务端口,
  并在真实宿主上跑过,见 10.6。
- ~~适配层没有进对拍。~~ 已接进 `difftest/`(`DIFFTEST_STYLE=edsl`,同日):组件库写成 EDSL 程序,经适配层
  在 Cordis 上运行,事件序列在以贡献多重集为服务的演算实例上重放。长度不超过 4 的 269 799 个用例中,
  除了宿主层的差异 c(插入时不检查提供冲突,1 452 个,与其他写法相同),全部与演算一致;差异 e 在 fn、gen
  写法下有 5 000 多个,这里为 0。变异检查见 difftest/README.md "EDSL 写法"。对拍用的插件是手写的 EDSL 程序
  对象,不是 Racket/OCaml 前端生成的 JS,但两者形状相同,都经 `toCordis`。
- ~~失败按视图记录(`ViewFail.v`)在适配层上沿用 Cordis 的行为。~~ 已跟上(同日)。Cordis 里失败的 fiber
  只能经 `update()` 恢复,依赖换了实例也不重跑(`Fiber._setEpoch` 见 `_error` 即返回)。Cordis 的 epoch 是
  "修订号 + 每个依赖实例的 uid",去掉修订号正是演算的视图,所以适配层接住每个 fiber 的 `_setEpoch`:
  记下失败那次加载的视图,新视图与它不同就清除 `_error`(VClear),再交给原来的 `_setEpoch`。新视图非空
  就重新加载;为空(依赖消失)就停在 PENDING,并补发一次状态事件。不看修订号,是因为 `restart()` 只加
  修订号,而 ORestart 对失败的 fiber 不起作用;已 dispose 的 fiber 走 Cordis 自己的卸载路径,不清除。
  VClear 只作用于 Inactive 的失败 fiber:失败的加载还在卸载时视图就变了,要等卸载完再用 `_refresh()` 按当前
  的提供者重算视图。第一版没有这一条,在卸载中途就清除,长度 4 的对拍查出 32 个分歧(Cordis 报 PENDING,
  演算还在 Unloading),长度 3 的用例覆盖不到。
  这是适配层碰 Cordis 内部的第二处(`_setEpoch`、`_error`、`_runner`、`_updateState`)。
  检查:`edsl/test/cordis.mjs` 一项(同一视图下停在 FAILED、restart 不清除、提供者消失即 PENDING、换了提供者
  即 ACTIVE;去掉这层即失败);difftest 的 edsl 写法改用 `ViewFail.v` 重放(difftest/README.md "EDSL 写法");
  真实宿主上无可选依赖的演示插件重跑 P2,撞名失败后重启 webServer 即恢复(10.6)。
  (以上是 dsh 的 Cordis。上游 #419 起 `restart()` 也清除失败(上游 `fiber.ts:569-576`),
  与演算的 ORestart 对失败的 fiber 不起作用不同;依赖换了实例仍不重跑。上游 `8dece7f` 已没有 `_setEpoch`、`_error`,
  适配层碰的这些内部要改过才能放到上游上,见 REFERENCE.md 9.2。)

### 10.6 dsh 服务端口(2026-11-29)

端口让 EDSL 的键直接对应宿主已有的服务(`cordis.js` 的 `definePort`;dsh 的端口在 `runtime/dsh.js`):

| 键 | put 的值 | 落到 | 宿主的登记 |
|---|---|---|---|
| `tools` | `{ name, description, parameters, output, execute, when? }` | `tools.register(def, { when })` | owned:经调用者的 `ctx.effect`,同层重名抛错 |
| `webServer` | `{ kind?, path, handler }` | `webServer.register(route)`,`kind` 默认 `exact` | bare:只返回裸 disposer,重名抛错 |
| | `{ upgrade: path, handler }` | `webServer.registerUpgrade` | bare |
| | `{ tapIndex: transform }` | `webServer.tapIndex` | bare |

两种登记在适配层里一样处理:登记返回的 disposer 放进撤销栈,owned 的同时从 fiber 上摘下。于是 bare 登记
也随卸载、中途失败和放弃加载按 LIFO 撤销。checker 的 A 类见证(先登记一批路由、最后才统一登记撤销,中途
撞名就泄漏)和 R1(先做效应、后登记逆)在这种写法下写不出来。宿主拒绝登记时抛错,即演算中被拒的操作,
加载失败并撤销已经登记的部分。端口没有冻结部分,不能 `read`;EDSL 插件也不能 `provide` 端口键。
`tools.restrict` 要 agent 的作用域,属于交集生命期,~~还没有端口~~ 已是 agent 作用域的端口(10.9)。

改写 whale-widget 时(10.7)又加了两种端口:

| 键 | 用法 | 说明 |
|---|---|---|
| `events` | put `{ event, handler }` → `ctx.on(event, handler)`,owned | 环境端口:不是服务,不进 Cordis 的 inject,总在场。监听器是对事件总线的贡献(OPLIB 第 5 节),随卸载撤销。与 `I.on` 不同:`I.on` 的反应是子 fiber,效应入栈;这里的 handler 是载荷,只在调用期运行 |
| `credentials`、`connection`、`deepseekAccount`、`sessionTitle` | `read` 得到宿主服务本身 | 只读端口:服务作为能力交给载荷。服务换了实例,Cordis 按 inject 重载依赖者,与读一个 EDSL 提供者的 F 相同。老宿主上没有的写进 `optional`,出现或消失时重载 |

**在真实宿主上的结果**(`edsl/dsh/demo/`,场景 `checker/real/scenarios/edsl-demo.json`,npm 发布版 dsh
0.2.2-rc.5)。演示插件用 EDSL 写,登记两条路由和一个工具,载荷经 `I.lazy` 惰性构造:

| 步骤 | 结果 |
|---|---|
| 装上 | ACTIVE;`/edsl-demo/*` 两条路由,GET 200;工具已登记 |
| 停用 | 路由 0 条,GET 404;工具消失 |
| 驱动占住第 2 条路由,再启用 | FAILED(`duplicate exact route "/edsl-demo/b"`);第 1 条路由已撤销,GET 404,表上只剩驱动的占位;工具未登记 |
| 撤掉占位,停用再启用 | ACTIVE;两条路由,工具已登记 |
| 停用 webServer | 插件 PENDING,工具随之撤销 |
| 重新启用 webServer | 插件重新 ACTIVE;两条路由重新登记(新的处理器),GET 200;工具已登记 |
| 最后停用 | 路由 0 条,工具 0 个 |

适配层跟上 ViewFail 之后(10.5),又用它重跑了 checker 的 P2 序列(`scenarios/p2-edsl-demo.json`,由
`make-fault-restart.mjs` 生成):占住第 2 条路由后启用,FAILED,第 1 条已撤销;接着重启 webServer,
**ACTIVE,两条路由,GET 200**。原插件在同一序列下内层一直 FAILED,只有重启插件才恢复(checker/FINDINGS.md P2)。
演示插件没有可选依赖,是单个 fiber,所以这里的恢复来自适配层,不是来自外壳结构。

第三行是与 checker 的 A 类插件(dshmarket、dsh-remote、dsh-whale-widget 等)对照的那一步:它们在同样的
撞名下留着第 1 条路由,由已经失败的旧实例应答,直到宿主重启。

写的时候遇到一处:演示插件的 `package.json` 声明了 `"type": "module"`,同目录下 CommonJS 写的载荷要用
`.cjs` 扩展名,否则路由一被调用处理器就抛错(宿主答 400)。

**还没有做的。** ~~演示插件是手写的程序对象,前端还不知道端口键。~~ 已补上(10.8):演示插件与 whale 都由
前端生成。第 9 节第 5 步的两个插件都已改写(10.7、10.10)。

### 10.7 改写 dsh-whale-widget(2026-11-29)

`edsl/dsh/whale/` 是 dsh-whale-widget 0.4.2 的改写。原插件 4926 行,业务逻辑(余额、记账、角色、音效、
信任栅栏)占绝大部分,生命周期只是其中几十行。所以只改写生命周期,业务逻辑作为载荷**原样取自发布包**,
不复制、不改动:

- 原插件的 `apply` 本身就是生命周期代码。`engine.cjs` 把它放在一个只记录的假 ctx 上运行:登记一律只记下来,
  返回空的 disposer;记下的是业务闭包与它们共享的状态。真正的登记全由 EDSL 程序经端口完成。程序最初是手写的
  程序对象,现在写在 `edsl/racket/dsh.rkt`(OCaml 版 `edsl/ocaml/dsh_plugins.ml`),装的是前端生成的 JS(10.8)。
- 记下的状态是资源(5.2 的句柄):获取时运行原插件的 `apply`,释放时运行它 `ctx.effect` 里的清理(其中有它
  自己的计时器)。路由处理器、监听器、`tapIndex` 都是 `I.lazy(载荷, [句柄, …])`,调用期才从资源取出。
- 记下的路由、事件必须与程序声明的清单逐项相同,否则获取失败,以免原插件换了版本而程序还按旧清单登记。

程序的结构与原插件相同:

```
外层 edsl-whale        inject events
  put dnsOrder {set: ipv4first}   原插件在模块顶层设置、从不恢复(checker B 类);起初是资源,现在是层(LAYERS.md L4)
  root ← resource root            import 原插件,运行 apply(假 root),记下 index-inject 行
  put events webserver/index-inject   原插件特意不等服务:桌面端只在宿主启动时收集一次注入表
  spawn 内层
内层 edsl-whale-core   inject webServer credentials connection events,optional deepseekAccount sessionTitle
  read 四个服务;h ← resource core [服务, 路由清单, 事件清单]
  put events ×4;put webServer ×26;put webServer tapIndex
```

内层自己再跑一遍原插件的 root 部分取回调,不从外层拿:spawn 不能带参数,而 root 部分只做登记,跑两遍无害。
手写版本让内层闭包捕获外层的句柄,那在语言里写不出来;改成前端生成时(10.8)按这个结构重写了。

与原插件的差别都在生命周期上:路由撞名时已登记的部分撤销(A 类);dns 解析序随外层卸载恢复(B 类);
`deepseekAccount`、`sessionTitle` 原插件在调用期 `ctx.get`,这里是可选依赖,出现或消失时内层重载。

为此补了两样东西:资源句柄(5.2),以及 `events` 环境端口和四个只读端口(10.6)。

**在真实宿主上的结果**(场景 `checker/real/scenarios/edsl-whale.json`,npm 发布版 dsh 0.2.2-rc.5;
原插件的对照是 `whale.json`、`p2-whale.json`、`whale-index-inject.json` 与 `process-state.json`,
结果见 `checker/FINDINGS.md`):

| 步骤 | 改写 | 原插件 |
|---|---|---|
| 装上 | 外层与内层 ACTIVE;`/dsh-whale*` 26 条路由;index-inject 1 行;dns `ipv4first` | 同 |
| 停用 | 路由 0 条,GET 404;index-inject 0 行;dns 恢复 `verbatim` | dns 仍是 `ipv4first` |
| 驱动占住第 2 条路由 `rua.gif`,再启用 | 内层 FAILED(`duplicate exact route "/dsh-whale/rua.gif"`);表上只剩驱动的占位,`image.png` GET 404;外层照常,index-inject 1 行 | `image.png` 留在表上,由失败的实例应答 |
| 接着重启 webServer(P2) | 内层重新 ACTIVE,26 条路由 | 内层仍 FAILED,错误仍是那次撞名,路由 0 条;只有重启插件才恢复 |
| 撤掉占位,停用再启用 | ACTIVE,26 条路由(新的处理器) | 仍 FAILED,这次撞在自己留下的 `image.png` 上,要重启宿主 |
| 停用 webServer | 内层 PENDING;外层照常,index-inject 1 行 | 同 |
| 重新启用 webServer | 内层重新 ACTIVE,26 条路由重新登记 | 未单独测 |
| 最后停用 | 路由 0 条;`session/event` 上没有它的监听器;index-inject 0 行;dns `verbatim` | dns 仍是 `ipv4first` |

GET 已登记的路由得到 401:原插件的信任栅栏把请求交给宿主的 `connection.requestRejection`,驱动的请求不带
浏览器凭据。这说明应答的是原插件的处理器(对照演示插件(10.6)的 200)。

P2 那一行是 `errors/ViewFail.v` 的 VClear(失败只对它所在的视图有效)。这次运行时适配层还没有跟上 ViewFail,
恢复来自结构:内层有可选依赖,是一个外壳(10.5),外壳 inject 了 webServer,webServer 换了实例,Cordis 重载
外壳,失败的内层随之卸载,新的内层按新的视图加载。之后适配层对所有插件都按 ViewFail 处理(10.5),没有
可选依赖的插件也同样恢复(10.6 末尾的 P2 重跑)。

本地另有 `edsl/test/whale.mjs`(真实 Cordis,宿主服务是桩,7 项),检查同样的几步,外加一项:宿主缓存的旧
处理器在重载后调用即抛错。

**这次改写说明了什么。**

- 生命周期确实只占几十行,且能完全从业务逻辑里剥出来:程序 50 行(26 条路由逐条写出),原插件的生命周期
  bug 全在这一层。
- 原插件的业务闭包共享一大块可变状态。这在 5.1 的纪律下写不出来(载荷不能有共享的可变状态),
  资源句柄给了它一个合法的位置:状态是资源,释放随卸载。
- 原插件的两处注释正是在和 Cordis 的生命周期较劲:对象级 inject 会推迟 index-inject 行(改成局部
  `root.inject`);全部 disposer 收进一个数组、最后一个 `ctx.effect` 统一撤销(撞名时第 1 条路由就漏了)。
  EDSL 里前者是外层加 spawn,后者不用写。
- 没有覆盖的:用假 ctx 记录要求原插件的 apply 只做登记、不依赖登记的返回值;whale 满足,一般插件不一定。
  记下的业务闭包在调用期做什么(读写 `$DSH_HOME` 下的文件、请求余额接口)不归演算管(5.2)。

### 10.8 前端认端口(2026-11-29)

10.6、10.7 的插件起初是手写的程序对象,前端不知道端口:Racket 与 OCaml 的键只有一种,`read webServer`、
`provide tools`、缺 `handler` 的路由都要到运行时才出错,环境端口 `events` 也没有合适的位置。现在两个前端都
认端口,演示插件与 whale 由前端生成(`racket/dsh.rkt`、`ocaml/dsh_plugins.ml`),两边的 AST、JS、分析报告
逐字相同,`edsl/dsh/*/index.mjs` 只是把生成的插件交给 `toCordis`。

**端口表只有一份**:`edsl/hosts/dsh.json`,列出每个端口的服务名(环境端口为 null)、能否 read、put 值的
形状(必需字段与可选字段,可有几种)。Racket 在展开期读它;`runtime/dsh.js` 读它并核对每个可 put 的端口都有
登记 API;OCaml 的 `ocaml/dsh.ml` 按它手写(不一致时运行时的形状检查在 put 时抛错)。

**端口跟宿主走,不跟名字走。** 示例里的 `tools` 是普通 EDSL 键(tools-host 提供),dsh 也有一个叫 `tools`
的端口。所以插件要声明宿主:Racket 写 `#:host dsh`,OCaml 由插件用到的端口决定(端口值带宿主名);生成的
插件对象带 `host: "dsh"`,适配层只对声明了这个宿主的插件把这些键当端口(`definePort(host, key, port)`)。
没有宿主的插件,同名键照旧。

| 检查 | Racket(展开期,`lang.rkt`) | OCaml(类型,`sym.ml`、`dsh.ml`) | 运行时(`cordis.js`) |
|---|---|---|---|
| 端口只能 inject 或 optional | `#:provide` 里写端口即报错 | 端口是 `('k, 'cap) Port.t`,不是 `Key.t`,进不了 `~provide`;用 `?ports`、`?optional_ports` 声明 | provide 端口键即 `EConflict` |
| 不能 provide | `provide` 端口即报错 | `provide` 只收 `Key.t` | 同上 |
| 只有只读端口能 read | 端口表没有 `read` 时报错 | `read_port` 只收 `read_cap` 的端口 | 端口没有 `read` 即抛错 |
| put 值符合形状 | 值必须是 `record` 字面量,字段集合要符合某一种形状 | `put_port` 只收 `'sh arg`,只能由 `Dsh.Make` 的构造子(`route`、`tool`、`listener`…)造出,字段即带标签参数;把路由交给 `tools` 是类型错误 | `checkShape`:手写对象也逃不过 |
| 用到未声明的端口 | 同普通键 | 端口的 `'k` 与普通键共用 `'a`/`'o` | 同普通键 |

反例:`racket/bad/port-{read,provide,shape,literal}.rkt`、`ocaml/bad/port_{read,provide,shape}.ml`,
`check.sh` 确认它们都被拒绝,报错指向源码位置。

为了写出 whale,语言还加了两样:`(x <- resource path e …)` 绑定资源句柄(5.2),OCaml 的 `resource` 相应地
收一个续延;以及 `list` 表达式(资源参数里的路由清单)。`resource` 原来的语句形式照用,只是生成的 JS 多绑
一个变量。

验证:`check.sh` 全过(两版输出逐字相同、反例全被拒、rt.js 与真实 Cordis 上的测试、whale 测试换成生成的
插件后 7 项照过);真实宿主上用生成的插件重跑 `edsl-demo`、`p2-edsl-demo`、`edsl-whale` 三个场景,结果与
手写版相同(10.6、10.7 的表)。

### 10.9 交集生命期(2026-11-29)

插件 P 给 agent A 挂的效应(如 `tools.restrict`)要在 P 与 A 任一方结束时撤销,生命期是两者的交集。
演算的编码(EXTENSIONS.md 第 3 节,`Ext/Intersect.v`,安全、包含、活性、恢复已证):效应是 P 的反应子 fiber,
处理器按事件载荷实例化(`I-React n i e`),子 fiber 依赖 A 的条目键;P 卸载时等子 fiber 退出,A 离开时子 fiber
的目标变为 ⊥,而守卫 `held` 保证在效应撤销之前 A 一项也不撤销。

**语言。** `on` 可以带作用域:

```racket
(define-plugin edsl-dsh-gate
  #:host dsh
  (on "agent/created" (ev) #:scope agent (field ev agent)
    (put restrict (record [deny (list "edsl_demo_echo")]))))
```

`#:scope s e`:反应子 fiber 依赖作用域 `s` 的实例 `e`(`e` 可以用载荷 `ev`)。作用域及其端口在宿主的端口表里
声明(`hosts/dsh.json` 的 `scopes`;dsh 的 `agent` 作用域有一个端口 `restrict`,形状 `{deny, allow?}` 或
`{allow}`)。作用域端口只能在这样的反应里 put。OCaml 版是 `on_scoped ev agent (fun ev -> field ev "agent")
(fun _ here -> put_scoped here restrict (D.deny …) done_)`:处理器收到见证 `'s here`,`put_scoped` 要它,所以
作用域端口在反应之外用不了;`Scope.port` 也不是 `Port.t`,`put_port` 不收。插件只用作用域、不用端口时,OCaml
用 `~host` 写明宿主。两版输出逐字相同。反例 `racket/bad/scope-{outside,unknown,shape}.rkt`、
`ocaml/bad/scope_outside.ml` 都被拒绝。

生成的 JS 是 `I.on(ev, handler, { name, of, ports })`,`of` 由载荷算出作用域实例。

**rt.js。** 照演算的编码实现:子 fiber 另外 inject 键 `agent#<id>`(agent 提供它),`restrict` 的 put 是这个
绑定上的一条贡献。`test/scope.js`(5 项)检查两个方向的撤销,以及守卫:agent 卸载时,在限制撤销之前它连
比 provide 更晚的资源都不释放(50 个随机调度);把 `held` 去掉,这一项即失败。

**Cordis 适配层。** 作用域由宿主声明(`defineScope`,dsh 的在 `runtime/dsh.js`):如何从实例取上下文
(`agent.ctx`)、实例是否还在、怎样观察它结束(`agent/disposed`,载荷的 agent 是同一个对象)。反应子 fiber 是
P 的子 fiber,P 卸载时随撤销栈撤销;同时监视实例结束,结束即 dispose 子 fiber。子 fiber 里 put 到 `restrict`,
落到 `agent.ctx` 的 `tools.restrict(filter)`,返回的 disposer 进撤销栈。宿主插件的事件载荷是宿主的对象,
不冻结。`test/scope.mjs`(真实 Cordis,agent 是一个 fiber,7 项,含前端生成的 gate):两个方向的撤销、两个
agent 互不影响、宿主拒绝(空过滤器)时反应子 fiber 失败而插件与 agent 照常、形状不符在运行时拒绝;不监视
`agent/disposed` 时,agent 先结束那一项即失败。

与演算差的一点:演算保证效应撤销之前 agent 一项也不撤销;Cordis 上 agent 不是 EDSL 的 fiber,它的卸载
不等我们的子 fiber。好在 dsh 的限制登记在 agent 自己的作用域上,agent 结束时宿主连同作用域一起拆掉,
不会残留;剩下的只是次序,不是泄漏。演算里 agent 结束后子 fiber 停在 Inactive,直到 P 卸载才移除;适配层
直接 dispose 它(EXTENSIONS.md 3.2 的"一次性"语义),dsh 的 agent id 不复用,两者没有区别。

**在真实宿主上的结果**(`edsl/dsh/gate/`,场景 `checker/real/scenarios/edsl-gate.json`,先装演示插件;
驱动新增 `agentCreate`、`agentDispose`、`agentTool`:在一个属主 fiber 里 `agentLoop.create(id)` 建 agent,
dispose 属主即结束 agent,`tools.get(name, agent)` 看 agent 作用域里的工具):

| 步骤 | 结果 |
|---|---|
| 建 a1、a2 | 演示插件的工具在 a1、a2 中都看不见,全局仍在;每个 agent 一个反应子 fiber |
| a1 结束 | 它的反应子 fiber 移除;a2 仍受限 |
| 停用插件 | a2 中重新看得见;`agent/created` 上没有它的监听器 |
| 再启用 | a2(早于插件)不受限:反应只对之后的事件;新建的 a3 受限 |
| agent 都结束 | 没有残留的反应子 fiber |

对照 dsh-windows-mcp:它的限制只在 `agent/disposed` 时释放,插件卸载时不释放(PLUGIN-AUDIT,`lib/index.js`
515–566);"停用插件"那一行就是它漏掉的方向。windows-mcp 还会在启用时对已有的 agent 补上限制(经
`agents.list()`);EDSL 的反应只回应事件,这一点要另加一个"对已有实例"的入口,还没有做(后来的 `each` 即是,10.34)。

**对拍(同日)。** rt.js 的带作用域的反应已与 `Ext/Intersect.v` 逐步对拍(difftest/README.md "rt.js 对拍"末段):
`ExtractRt.v` 抽取带处理器族的组件表与 `I-React`(放在 `ViewFail` 的 `vstep` 下),驱动的脚本多了 `emit e`。
长度 4 的 182 856 次运行全部一致;反应子 fiber 不依赖作用域键、或去掉守卫 `held`,都会被查出。

还没有做的:~~rt.js 对拍接 `Intersect.v`~~(已做,见上);作用域只有 dsh 的 `agent` 一个,端口只有 `restrict`(~~`agent.ctx.plugin`
之类挂子插件的还没有~~,`mount` 见 10.59);~~"对已有实例补做"的入口~~(`each`,10.34)。

### 10.10 改写 dsh-windows-mcp(2026-11-29)

`edsl/dsh/wmcp/` 是 dsh-windows-mcp 0.2.11 的改写,程序在 `racket/dsh.rkt`(OCaml 版 `ocaml/dsh_plugins.ml`)。
做法与 whale 相同:业务逻辑原样取自发布包(`engine.cjs`),原插件的 `apply` 在只记录的假 ctx 上运行,真正的
登记由程序经端口完成。原插件做五件事:诊断工具、6 条路由、调度守卫(`tools.guard`)、展开工具,以及按 agent
限制工具的"门"(`agent/created`、`agent/disposed`、`agent/pre-step`、`tools/change` 四个监听器)。

与 whale 不同的一点:原插件的业务状态大多在模块顶层(各会话的授权、设置、`reapplyToolGate`),`apply` 只能跑
一次。所以外层获取它(`root` 资源,记下 root 上的监听器与四个 `inject` 回调,回调先不调用),经键 `wmcp`
把句柄提供给两个子 fiber;子 fiber 各自调用对应的那组回调(`part` 资源,deps 为 `tools` 或 `webServer`)。
为此 `seal` 改为让资源句柄原样通过(否则提供出去的句柄被复制成空对象)。spawn 不带参数,经提供的键把数据
交给子 fiber 正是演算的写法。

```
外层 edsl-wmcp          inject events,optional sessions agents,provide wmcp
  e ← resource root     运行原插件的 apply(假 root)
  provide wmcp {engine: e}
  put events agent/pre-step, tools/change(pre-step 是 waterfall,监听器交回 next() 的结果)
  on agent/created #:scope agent → resource agent [e, agent]   每个 agent 一个门
  spawn 两个子 fiber
edsl-wmcp-tools         inject wmcp tools          三个 ['tools'] 回调;put 诊断工具、展开工具、守卫
edsl-wmcp-web           inject wmcp webServer,optional tools connection   ['webServer'] 回调;put 6 条路由
```

两个子 fiber 分开,与原插件一样:webServer 重启只重载路由那一支,门不受影响。

**门为什么是资源而不是 `restrict` 端口的 put。** deny 集合随授权、展开与工具表变(原插件在 `tools/change`、
`agent/pre-step` 时重算),put 是一次静态的数据,写不出"随外部状态变化的贡献"。所以每个 agent 的门是带作用域
的反应里获取的资源:获取时调用原插件的 `agent/created` 监听器(算 deny,在 agent 的作用域上 restrict),
释放时调用 `agent/disposed` 监听器(撤掉)。交集生命期仍由语言保证(agent 结束或插件卸载都释放),限制的内容
归载荷。原插件的 `agent/created`、`agent/disposed` 监听器不再直接登记。插件启用之前就在的 agent 由 pre-step
监听器补上限制;外层的 `root` 资源释放时对见过的每个 agent 撤掉限制,兜住这一类。这是语言的一个缺口:
状态相关的贡献只能写成资源。

**工具的元数据照原插件重述。** put 的值在加载时必须是数据,而工具的描述、参数与输出 schema 是原插件源码里
的静态数据,所以程序重述它们(从原插件实际登记的定义导出,再生成两版前端的代码);`test/wmcp.mjs` 核对两者
一致。处理器(`execute`、`render`、守卫、路由)仍是 `I.lazy(载荷, [句柄, …])`。

端口表补了几项:`tools`、`webServer` 可以 read(载荷查询工具表与 protocol;登记一律经 put),`tools` 多一种
形状 `{guard}`,`sessions`、`agents` 是只读端口。OCaml 里同一端口的只读一面另起一个值(`tools_view`)。

**本地**(`test/wmcp.mjs`,真实 Cordis,宿主服务与 agent 是桩,7 项):装上、元数据一致、agent 出现即受限且
业务闭包照常(守卫拒绝、展开工具应答)、webServer 重启时路由重新登记而门不受影响、agent 结束即撤、插件卸载时
路由工具守卫与 agent 上的限制都撤、再装路由重新登记。

**在真实宿主上的对照**(同一个场景:`checker/real/scenarios/edsl-wmcp.json` 与 `wmcp-lifecycle.json`,
只差条目 id;原插件是 npm 的 `dsh-windows-mcp@0.2.11`):

| 步骤 | 改写 | 原插件 |
|---|---|---|
| 装上 | 6 条路由;两个工具;a1 中看不见展开工具(默认不授权) | 同 |
| 停用 | 路由 0 条;工具 0 个 | **路由 6 条残留**(旧实例的处理器);工具 0 个 |
| 停用后驱动登记一个同名的 `windows_desktop` | a1 中**看得见** | a1 中**看不见**:限制留在 agent 上 |
| 再启用 | 6 条路由(新的处理器) | 仍是旧实例的 6 个处理器,新实例一条也没登记上 |
| 重启 webServer | 6 条重新登记;a2 仍受限 | 这时才登记上新的 6 条 |
| 最后停用 | 路由 0 条 | **路由 6 条残留** |

第三行是 PLUGIN-AUDIT 记的"插件卸载时 restrict 泄漏",此前只在审计里,这是第一次在真实宿主上看到。

**这次改写说明了什么。**

- 交集生命期在真实插件上可用,但限制的内容是状态相关的,语言只能把它包成资源。要把它也放进语言,需要
  "随外部状态变化的贡献"(如以工具表为依赖,变化即重载反应子 fiber),~~还没有设计~~。已有持续的外部读取 `observe`(10.58)。
- 业务状态在模块顶层的插件,`apply` 只能跑一次;spawn 不带参数,经提供的键交句柄可行,但这个键是全局的,
  等键卫生(第 12 节)。(已解决,10.18:`wmcp` 改为私有名,两个子插件用 `#:local`。)
- 不在 EDSL 里的:安装器改写补丁文件(配置编排,不是生命周期)、后台的版本检查(载荷在调用期之外发起的异步
  工作,5.2 的"闭包作用域"之外)、对已有 agent 的补做(由 pre-step 兜住)。

### 10.11 运行时的原语:计时器(2026-11-29)

`resource` 原来只接载荷模块,`release` 是不是 `acquire` 的逆整块是载荷义务(5.2)。现在它也接**原语**:以名字
写,逆由运行时给出、审一次(清单与判据见 [PRIMITIVES.md](PRIMITIVES.md))。先做的是计时器:

```
(resource interval 1000 (js "payload/tick.js" "beat"))   ; 每秒一次,卸载即停
(resource timeout 50 (js "payload/tick.js" "once"))      ; 50 毫秒后一次,卸载时没到就取消
```

OCaml 里是 `interval ms f k`、`timeout ms f k`。两种写法生成同一行 `I.resource(prim("interval"), [1000, …])`,
与载荷模块的 resource 走同一条路:入撤销栈、交回不透明句柄、释放失败记为泄漏。所以**组合不需要新东西**:程序里
相继的几个 resource 就是顺序组合,撤销栈逆序释放,中途获取失败时已获取的前缀照常释放,这些都是撤销栈已有的
性质(#11 证明了每次获取恰好一个结局)。新增的只是"原语的逆是真的逆"这一条,由 `rt.js` 的 `prims` 一处承担。

- **实现**:`rt.js` 的 `prims`,rt 与 Cordis 适配层共用(适配层不用改:它本来就调 `mod.acquire`/`mod.release`)。
  没有用 dsh 的 `TimerService`(`ctx.interval` 等):那样插件要 inject `timer`,而计时器与宿主无关。两者语义
  相同,只差一处:dsh 的 `ctx.timeout` 到时即从 fiber 上摘下,这里到时后撤销栈上那一项照旧留着,release 什么也
  不做。回调抛错不捕获,与 `TimerService` 相同。
- **回调随释放作废**:release 先作废、再清除计时器,所以宿主已经排进队列的回调在 release 之后也不会运行。回调
  通常是载荷闭包,第一次到时才构造,加载期间载荷效应仍然为零。
- **检查**:原语名与参数个数在展开期(Racket)或类型上(OCaml)检查;毫秒数写成字面量时展开期检查
  (interval 要大于 0,timeout 不小于 0),不是字面量的由 acquire 在运行时检查,不合法即获取失败。
  反例:`racket/bad/prim-unknown.rkt`、`prim-arity.rkt`、`prim-delay.rkt`,`ocaml/bad/prim_arity.ml`。
- **测试**:`examples` 加了插件 `ticker`(两版前端输出逐字相同)。`test/prim.js` 在 rt.js 上用假时钟查 7 项:
  装上时载荷未构造、按时调用、卸载即清除且不再调用、已排进队列的回调在释放后不运行、restart 换新计时器、
  获取失败时前缀照常释放、未知原语。`test/prim.mjs` 在真实 Cordis 上查 3 项,含依赖离开时计时器随插件撤回、
  回来后重新排上。都已接进 `check.sh`。

计时器属于贡献式的逆:每次获取一个新的计时器,释放只清它自己,与别人做什么无关。按 `Services/Tiers.v`,这样的
服务既可撤销又可合流;合流仍只覆盖启动时获取的计时器,反应里获取的只有恢复精确。

### 10.12 运行时的原语:长寿子进程(2026-11-30)

PRIMITIVES.md 第 4 节的第二项。审计里子进程的问题不在"会不会杀",而在**所有者**:进程由外壳或模块级对象持有、
登记晚于启动、只杀直接子进程。原语把启动与终止交给撤销栈上的同一项:

```
(p <- resource process "node" (list "-e" "...") (record [env (record [EDSL_TAG "daemon:"])]))
(put tools (record [name "daemon"] [prio 0] [exec (js "payload/pipe.js" p)]))
```

OCaml 里是 `process ?opts cmd args k`。选项可省,只有 `cwd` 与 `env`;`env` 叠在宿主的环境之上,只进子进程,
不写 `process.env`(PRIMITIVES.md 第 2 节"写 `process.env`"那一行的替代)。

- **逆**:POSIX 上子进程以 detached 启动,自成进程组,release 向整组发 SIGKILL;组长先退出、孙进程还在时组仍在,
  照样杀掉。Windows 上没有进程组,用 `taskkill /T /F` 按父子关系终止进程树,子进程已经退出时什么也不做(父子
  关系已断,pid 也可能被重用)。不在逆之内的:POSIX 上主动 `setsid` 脱离进程组的孙进程,Windows 上父进程先死
  的孙进程。要连这些也兜住,得用 Job 对象(dsh 的 `subprocess` 服务用的就是它)或 cgroup,不是 Node 能单独做的。
- **获取失败**:命令不存在或没有权限时 Node 同步给出 `pid === undefined`,acquire 即抛错,与其余获取失败一样:
  fiber 失败,已获取的前缀照常释放。
- **强制终止**:没有"先请求退出、超时再杀"的体面关闭。那要异步的 release,而演算里释放是一个原子步。要体面
  关闭,由载荷在调用期自己关;release 是兜底。
- **自行退出**:撤销栈上的那一项照旧留着(与 `timeout` 到时相同),不触发重载:进程退出不是演算里的事件。
  载荷经 `exited` 得知。~~要让"后端挂了"驱动生命周期,需要把它做成事件或外部失败,还没有设计。~~ 已做成外部失败,选项 `crash`(10.56)。
- **载荷拿到什么**:句柄交给载荷时换成 `{ pid, stdin, stdout, stderr, exited }`,拿不到 `ChildProcess`,
  所以载荷 kill 不了、unref 不了它,也不会让它脱离所有者。管道在载荷取用之前不流动。
- **没有用 dsh 的 `subprocess` 服务**:它的进程随**提供者**撤销,不随调用者(PRIMITIVES.md 第 1 节),
  且要 inject 宿主服务;与计时器一样,这个原语与宿主无关。

**检查**:命令、参数、选项写成字面量时展开期检查(命令是非空字符串、参数是字符串、选项只有 `cwd` 与 `env`),
其余由 acquire 在运行时检查;参数个数在展开期或类型上检查。反例:`racket/bad/prim-process.rkt`、`prim-args.rkt`。

**测试**:`examples` 加了插件 `daemon`(两版前端输出逐字相同)。`test/proc.js` 在 rt.js 上起真实的进程查 8 项:
装上时载荷未构造、环境只进子进程、工具经子进程的管道回显、卸载即 SIGKILL 且旧闭包作废、restart 换新进程、
卸载时孙进程一并终止、子进程自己退出后组里残留的孙进程照样终止且不记泄漏、命令不存在时获取失败而前缀照常释放、
运行时的参数检查。`test/proc.mjs` 在真实 Cordis 上查 3 项,含依赖离开时子进程随插件终止、回来后起新的。
变异检查:只杀组长时"孙进程一并终止"失败;不以 detached 启动时卸载那一项失败(进程没有退出)。
这些测试只在 POSIX 上跑(`check.sh` 在 WSL 中)。Windows 分支另用一个一次性脚本在 Windows 的 Node 24 上手工跑过:
进程树、自行退出后 release、启动失败、env 都与 POSIX 一致,只是被 `taskkill /F` 终止的进程退出码是 1、没有信号。

~~还没有做的:按调用的短命子进程(工具或路由处理器里起的)。~~ 已有,经调用期作用域获取(10.13 的 `c.run`)。

### 10.13 调用期作用域(2026-11-30)

载荷闭包在调用期(工具执行、路由处理器)发起的工作原先不归任何人:插件卸载后,工具里起的子进程照跑,计时器照响,
请求照发(5.2 末尾、PRIMITIVES.md 第 1 节的"按调用的短命子进程")。闭包随撤销作废(`seal`)只挡住新的调用,
挡不住在途的。

**做法:作用域本身是一个原语。**

```racket
(define-plugin runner
  #:inject (tools)
  (c <- resource calls)
  (put tools (record [name "run"] [prio 0] [exec (js "payload/run.js" c)])))
```

OCaml 里是 `calls (fun c -> ...)`。`calls` 不要参数,句柄交给载荷后换成作用域对象,载荷在调用期经它获取:

| 方法 | 作用 |
|---|---|
| `c.process(cmd, args, opts)` | 同 `process` 原语(10.12);进程退出时即运行它的逆(POSIX 上清理组里残余的孙进程)并移出作用域 |
| `c.run(cmd, args, opts)` | 短命子进程:关掉 stdin,收集输出,兑现 `{ code, signal, stdout, stderr }` |
| `c.timeout(ms, f)`、`c.interval(ms, f)` | 同计时器原语(10.11);单次的到时即移出 |
| `c.release(x)` | 提前释放上面任一项获取的东西 |
| `c.within(async (k) => …)` | 开一个子作用域,函数兑现或拒绝时关闭:一次调用里获取的东西随调用结束释放 |
| `c.signal` | 作用域关闭时中止的 `AbortSignal`,交给 `fetch` 之类 |

示例的载荷每次调用都写成 `c.within((k) => k.run(...))`:调用结束即释放,插件卸载时也释放。

**逆。** 关闭作用域就是先中止 `signal`,再把仍持有的项按获取的逆序各自释放。用的是已经审过的原语的逆,子作用域
是父作用域里的一项,随父作用域关闭。关闭之后再获取即抛错。新增的只有"作用域"这一层簿记,外部世界的逆一个也没有
新增,所以 PRIMITIVES.md 的判据(贡献式的逆)照旧成立:作用域只销毁自己获取的东西。某一项释放失败时,其余照常
释放,关闭最后抛出汇总的错误,撤销栈据此记为泄漏(`errors/Resource.v`)。

**次序。** 闭包要用句柄,所以把闭包贡献出去的 put 必然在 `resource calls` 之后入栈、先撤销。卸载时先作废闭包,
不再有新调用;再关作用域,在途调用获取的东西全部释放。两步之间在途调用还能获取,关闭时一并释放。这是 5.2
"资源句柄"那段的次序论证,换了一种资源而已,不需要新的机制,也不碰适配层(它本来就调 `acquire`/`release`)。

**语言的边界。** 作用域只管经它获取的东西。载荷绕开它(直接 `require("child_process")`、直接 `setTimeout`)
仍然漏,这与载荷义务的其余部分(5.1)相同,要靠载荷 lint(10.15)。`signal` 只是请求:收到中止的 `fetch`
会拒绝,不理它的代码照跑。调用本身不会因作用域关闭而被打断,它只会看到自己获取的东西被释放(子进程以 SIGKILL
结束、计时器不再响、再获取抛错)。

**检查**:参数个数在展开期或类型上检查,反例 `racket/bad/prim-calls.rkt`。

**测试**:`examples` 加了插件 `runner`(两版前端输出逐字相同)。`test/calls.js` 在 rt.js 上起真实的进程,查 10 项:
- 装上时作用域为空、载荷未构造;
- 一次调用的子进程在调用结束时移出;
- 命令退出时留下的孙进程在调用结束前终止;
- 插件卸载时有在途调用:一步一步撤,撤到 put 时工具已作废,作用域还开着,在途进程还在;再撤一步作用域关闭,
  在途的子进程和孙进程终止,调用以 SIGKILL 结束,没有泄漏;
- restart 换新作用域;
- 计时器在作用域里:单次的到时移出,周期的随关闭清除,可以提前释放;
- 关闭之后 `signal` 已中止,再获取抛错;
- 子作用域在调用兑现或拒绝时关闭,父作用域关闭时在途的子作用域一并关闭;
- 不经 `within` 直接起的进程退出即运行逆;
- 某一项释放失败时其余照常释放,关闭抛出汇总的错误。

`test/calls.mjs` 在真实 Cordis 上查 3 项,含依赖离开与插件卸载时有在途调用。

变异检查:关闭时不释放持有的项,在途调用不结束;`within` 不关子作用域,调用结束后作用域不空;进程退出时
不运行逆,直接起的进程留下孙进程(这一项起初没被抓到,因为 `within` 在调用结束时也会关子作用域,把它遮住了,
所以补了"不经 `within`"那一项)。Windows 上用一次性脚本手工跑过短命调用与关闭时终止在途调用,结果一致。

还没有做的:~~载荷 lint(检查载荷不绕开作用域)~~(已有,10.15);作用域里的其余原语(监听端口的服务器、出站连接、Worker,
PRIMITIVES.md 第 4 节第 3 项),它们一进原语库,作用域里也就有了。(服务器与出站连接已加,见 10.14;Worker 见 10.17。)

### 10.14 运行时的原语:监听端口的服务器、出站连接;异步获取(2026-11-30)

PRIMITIVES.md 第 4 节第 3 项里的前两样。

```racket
(s <- resource listen 0 (js "payload/hello.js" "hello"))    ; 端口 0 由系统选;处理器是载荷闭包
(w <- resource connect "ws://127.0.0.1:18644/edsl")          ; 连上才算获取到
```

OCaml 里是 `listen ?opts port handler k` 与 `connect ?opts url k`。调用期作用域里对应 `c.listen`、`c.connect`。

**listen**:在 `host:port` 上起一个 HTTP 服务器。`host` 只收 IP 字面量,默认 127.0.0.1,不经 DNS,默认也不对
局域网开放。释放时停止监听,并销毁所有还开着的连接,包括在途的请求和升级过的连接。只调 `server.close()` 不够:
它只停止接受新连接,Node 19 起再加上关掉空闲的 keep-alive 连接;在途请求和升级过的连接还会把数据交给已经卸载的
插件。载荷拿到 `{ port, host, upgrade(fn) }`:实际端口(回调 URL 要用),和登记升级处理器的入口(只能登记一次)。
释放之后到达的请求不再交给处理器。

**端口号是登记名**(PRIMITIVES.md 第 1 节、审计第 4 节 R3)。两个插件要同一个固定端口时,由操作系统裁决:后来的
获取被拒(EADDRINUSE),即演算里被拒的操作,fiber 失败,已获取的前缀照常释放。这就是端口上的相遇受控,不需要在
语言里另记一张端口表。

**connect**:出站的 WebSocket 连接,用运行时自带的 `WebSocket`(Node 22 起是全局的;没有它的运行时获取即失败)。
连上(open)才算获取到,连不上即获取被拒。释放时由客户端发起关闭。载荷拿到 `{ url, protocol, send, on, closed }`,
拿不到 WebSocket 对象本身。释放之后不再有消息交给载荷,`send` 即抛错。对端断开时,撤销栈上的那一项照旧留着,
与子进程自行退出相同,不触发重载。重连是载荷的事,在调用期作用域里用 `c.connect` 与 `c.timeout` 写:断开的连接
即移出作用域。只做了 WebSocket:审计里的出站连接(onebot-qq 正向 WS、dsh-im 的各通道、ds-harness-remote 中转)
多半是它;裸 TCP 没有插件直接用,官方 SDK 内部建的连接(qqbot)碰不到。

`connect` 有获取超时:`(resource connect url (record [timeout 5000]))`,默认 10 000 毫秒。超时之内没连上,
就放弃这次连接,获取被拒。下面会看到,在途的获取会挡住卸载,超时给这段等待一个上界。

**异步获取。** 这两个原语都得等外部世界的回答:绑没绑上,连没连上。Node 的 `listen` 带 host 时先走 `dns.lookup`,
同步时还不知道结果。所以 `acquire` 可以交回 promise:
- 这时 fiber 记下 `pending`,回答到来之前什么也不做;
- 回答到来后的那一步提交(入撤销栈,交回句柄)或失败(与同步获取失败相同)。

这就是演算里那一个原子的 `LStep`,只是它在宿主里要花时间。

**等回答期间加载要被放弃时(依赖离开、dispose、restart),先让在途的获取落地,再照常卸载。** 转去卸载(divert)
和 restart 都等回答:获取成功就照常提交进撤销栈,接着由卸载按 LIFO 释放;失败就什么也没有。这正是核心演算本来
的规定:`may_step` 让在途的一步在目标变了之后落地(论文的 inertial host)。dsh 的 Cordis 也是这样做的,它卸载
时先等在途的那次迭代。于是每个物理获取都进过撤销栈,#11 的精确结局(`all_unloaded_exact`)直接适用,
errors/RESOURCE-EXACTNESS.md 末段说的"放弃的加载里从未提交的物理获取"在我们的运行时里不会出现。
- rt.js:`Manager.step` 在 loading 时先看 `pending`,再看要不要转去卸载;restart 遇到在途的获取时推迟到提交之后
  (`restartAfter`)。
- 适配层:Cordis 在这次迭代落地之前不跑 disposer。假如这个前提不成立,适配层就大声报错,而不是悄悄兜底。

代价是卸载要等外部世界回答。`listen` 绑定几乎是瞬时的;`connect` 遇到不回握手的对端时,卸载最多等到获取超时。

这一版起初用的是补偿:等回答时就转去卸载,回答晚到时由运行时立即释放,不进撤销栈。这多了一样机制,也多了一条
没有证明的义务(#11 只覆盖已提交的获取),而且在 Cordis 上那条路根本走不到。所以同日改成了现在的做法,补偿已经删掉。

调用期作用域里的 `c.listen`、`c.connect` 不同:作用域关闭(释放)是撤销栈上的一个原子步,等不了回答。所以作用域
关闭后才兑现的请求立即释放,并拒绝调用者。这是作用域这个资源自己的逆的一部分(它要释放经它获取的一切,包括在途
的),不涉及演算的撤销栈。

改 `step` 之后重跑了 rt.js 与抽取的 `step` 的对拍(`difftest/rt/run.sh 3`,核心库与交集库),仍然 0 分歧。
对拍的组件库里没有异步获取,所以这只说明同步的那部分没有变,没有覆盖异步获取本身。

**检查**:端口写成字面量时要在 0..65535,选项字段只能是 `host`;URL 写成字面量时要以 `ws://` 或 `wss://` 开头,
选项字段只能是 `timeout`,写成字面量时要是正整数。反例:`racket/bad/prim-listen.rkt`、`prim-connect.rkt`、
`prim-connect-timeout.rkt`。

**测试**:`examples` 加了插件 `web`、`link`(两版前端输出逐字相同)。

`test/net.js` 在 rt.js 上查 17 项(WebSocket 对端由 `test/wsserver.js` 提供,不引外部库):
- 等回答时 fiber 不走、回答到来后提交;
- 处理器第一个请求到来时才构造;
- 卸载时 keep-alive 的连接销毁;卸载时在途的请求和升级过的连接也销毁;
- 固定端口被占时后来的获取被拒、前缀照常释放;固定端口上 restart 立刻能重新绑定;
- 等回答时 dispose:回答到来之前还在加载,之后先提交、再经撤销栈释放;等回答时 restart:推迟到提交之后;
- 运行时的参数检查;
- connect:收发,卸载时由客户端发起关闭,之后 `send` 抛错;对端断开不触发重载;连不上即获取被拒;
- connect 的超时:对端不回握手时超时即被拒,半开的连接关掉;等握手时 dispose,卸载等到超时为止;选项检查;
- 调用期作用域里的两个原语:断开即移出,关闭作用域时停止监听、关闭连接;`listen` 等回答时作用域关闭,兑现即释放并拒绝。

`test/net.mjs` 在真实 Cordis 上查 7 项,含依赖离开、端口冲突时 FAILED、连不上时 FAILED、等回答时卸载(先提交、
再经撤销栈释放)。

变异检查:
- 释放时不销毁连接:起初没被抓到,因为 Node 自己会关空闲的 keep-alive 连接,所以补了在途请求与升级连接那一项;
- 等回答期间 fiber 照走、释放时不关 WebSocket:都会失败;
- 先转去卸载、丢下在途的获取(没有补偿时就是泄漏)、restart 不等在途的获取、`connect` 不设超时:都会失败
  (最后一个表现为测试挂住)。

Windows 上用一次性脚本跑过:端口冲突被拒、释放后立刻重新绑定、在途请求被重置、WebSocket 收发与由客户端关闭、
连不上被拒,都与 POSIX 一致。

两处写测试时才知道的:
1. 关闭后紧接着的连接得到的是 ECONNRESET 而不是 ECONNREFUSED:监听套接字到这一轮事件循环结束才真正关掉,
   其间到达的连接会被内核重置。两种情况下处理器都收不到请求。
2. 全局 http agent 默认 keep-alive,复用已被我们销毁的连接时会 "socket hang up"。这正是释放的效果,测试里的
   请求因此不复用连接。
3. 测 `connect` 超时时,不回握手的那个对端起初像是留着一个半开的连接,8 秒后还在。其实客户端早关了:服务端的
   套接字没有读数据,处于暂停状态,读不到对端的 FIN,也就永远不会触发 `close`。服务端加上 `resume()` 之后,
   超时那一刻连接就关掉了。

还没有做的:~~Worker~~(已有,10.17);~~`listen` 只有 HTTP,没有裸 TCP;连接没有内置的重连策略~~(已有 `tcp` 与 `reconnect`,10.56);`listen` 没有获取超时(绑定不经
DNS,几乎是瞬时的)。

### 10.15 载荷 lint(2026-11-30)

EDSL 的保证有一部分写的是"载荷满足纪律时成立"(5.1、5.2):载荷是不透明的 JS,演算看不见。原语和调用期作用域
给了载荷一条合法的通道,但拦不住它绕开:直接 `require("child_process")`、直接 `setInterval`、往 `globalThis`
上挂缓存。这些正是审计里最常见的 bug。`edsl/lint.js` 静态检查这条纪律,把保证的措辞从"载荷满足纪律时"收紧到
"载荷通过 lint 时"。

```sh
node lint.js out/racket/examples.js out/racket/dsh.js
```

**查哪些文件。** 从生成的插件出发:`I.lazy("p", …)` 引用的是**闭包载荷**,`payload("p")` 引用的是**资源模块**。
再顺着相对的 `require` 传递,被引用的模块继承引用者的角色(两种都有时按闭包算)。所以 lint 查的正是插件实际会
运行的载荷,不多也不少。

**规则。**

| id | 查什么 | 该怎么写 |
|---|---|---|
| `effect-module` | `require` 会直接作用于外部世界的模块:`child_process`、`net`、`http(s)`、`worker_threads`、`timers`、`vm`… | 经句柄或调用期作用域获取(`c.run`、`c.listen`…) |
| `effect-api` | 引用 `setTimeout`/`setInterval`/`setImmediate`、`WebSocket`、`Worker`(起别名也算),`fs.watch`/`watchFile` | `c.timeout`、`connect` 原语、`watch` 原语(`c.watch`) |
| `global` | `globalThis`、`global`、`window`;`process` 上除只读常量(`execPath`、`platform`…)以外的东西,包括 `process.env` | 跨实例的共享改为服务,环境放进子进程的 `env` |
| `module-state` | 顶层的 `let`/`var`、顶层的可变容器(`new …`、数组或对象字面量)、顶层给属性赋值 | 状态放进资源(10.7 的资源句柄);不可变的用 `Object.freeze` |
| `top-level` | 模块顶层的调用与语句(`require`、`Object.freeze`、`Symbol` 除外) | 模块顶层不能有外部效应(5.2) |
| `dynamic` | `require`/`import` 的参数不是字面量、`import()`、`eval`、`Function` | lint 追不到,报出来而不是放过 |
| `opaque-module` | `require` 了 npm 包 | lint 看不到里面 |
| `unresolved` | 相对的 `require` 找不到文件 | — |

**资源模块是逃生口。** 它的 acquire/release 本来就直接作用于外部世界,逆是载荷义务(5.2),所以不查前两条。
其余照查:模块顶层仍不能有效应,模块级状态仍是跨实例共享的。汇总里把逃生口逐个列出:它们是可信基里 lint
不担保的部分。原语(10.11–10.14)出现之后,大部分资源都能写成原语,逃生口应当越来越少。

**Worker 脚本是第三种角色**(10.17 加的):`prim("worker"), ["p", …]` 引用的脚本跑在自己的线程里,线程
terminate 时它的句柄一并关掉。所以计时器、线程自己的全局、模块级状态、顶层效应都不查;`effect-module` 只查
逃出线程的(`child_process`、`cluster`,以及追不到的 `vm`、`inspector`)。同一个模块被不同角色引用时,按最严的
闭包查。

**例外。** 在那一行行尾,或者单独一行写在它上面:`// payload-lint-allow 规则[,规则]: 理由`。理由必填,规则名要
存在,没用上的 allow 也报错,免得例外清单烂掉。汇总列出全部例外。现有的 14 条例外是两类:
- 测试载荷的计数器(`echo.made` 等),只供测试检查;
- whale、wmcp 的 `engine.cjs` 从 `process.env` 定位原插件的发布包,再动态 `require` 它。

后者正是上次提到的"包进资源里的原插件代码":lint 看不到里面,例外的理由写明它的效应由所在资源的释放兜底。
这样它在报告里是看得见的,不是悄悄放过的。

**为此改的代码。** 三个载荷的分派表 `factories` 与两个 `engine.cjs` 里的 `{ acquire, release }` 对象包上了
`Object.freeze`,如实声明它们不可变。行为不变,whale、wmcp 的测试照过。

**是近似,不是证明。** 追不全的写法(动态 `require`、`eval`)报 `dynamic`,不放过。但 lint 不做数据流:
- 经第三方库间接起进程、经参数传进来的 `setTimeout`、把可变状态藏在闭包外层的函数里,都看不出来;
- 同名的局部变量会被当成全局的计时器而误报,这种保守的误报用 allow 说明。

运行时隔离(`vm`/Realm,第 11 节第 5 条)仍是更强的另一条路,没有做。`effect-module` 一条在运行时的对应见 10.22。

**测试**(`test/lint.js`,接进 `check.sh`,14 项):
- `test/lint/` 下 13 个反例:每条规则一个、例外的写法(没写理由、规则名写错、没用上)、写对了的例外、守纪律的
  载荷、资源模块只报后几条、角色沿 `require` 传递(同一个辅助模块被闭包引用时报,被资源模块引用时不报)。每个
  反例的文件头写明角色与期望的规则(按出现次数)。
- 生成的插件引用的 19 个载荷模块全部通过。

变异检查:资源模块也查效应、不查计时器、不报没用上的 allow、角色不传递,都会失败。起初 `effect-api` 只查对
`setTimeout` 的调用,`const t = setTimeout` 起个别名就绕过去了;改成只要引用到这个名字就报,反例里加了这一行。

作为参考,对两个原插件的入口文件跑一遍(不进测试,按闭包查):
- dsh-whale-widget 0.4.2 报 60 处:模块级状态 30、全局 13、计时器等 9、顶层效应 6、效应模块 2;
- dsh-windows-mcp 0.2.11 报 13 处。

还没有做的:没有数据流,见上;~~监视器(`fs.watch`)还没有原语~~(已有,10.16);lint 只覆盖服务端的载荷,客户端
(DOM)~~还没有 EDSL~~ 有了最小的一份原语(10.60)。

### 10.16 运行时的原语:文件监视器(2026-11-30)

```racket
(resource watch "/tmp/edsl-watch" (js "payload/seen.js" "watcher") (record [recursive #t]))
```

OCaml 里是 `watch ?opts path handler k`,调用期作用域里是 `c.watch(path, handler, opts)`。

- **获取**:`fs.watch(path)`。路径不存在时 Node 同步抛 ENOENT,即获取被拒:fiber 失败,已获取的前缀照常释放。
  获取是同步的,不需要 10.14 的异步那一套。
- **释放**:先作废、再关闭监视器。所以宿主已经排进队列的事件在释放之后也不交给处理器,与计时器(10.11)相同。
- **处理器**:收到 `(eventType, filename)`,`eventType` 是 `"rename"` 或 `"change"`,`filename` 是相对被监视
  路径的相对路径,用平台的分隔符(Windows 上是 `sub\b.txt`)。处理器通常是载荷闭包,第一个事件到来时才构造。
- **选项**:只有 `recursive`(布尔,默认 false),连子目录一起监视。
- **被监视的路径消失**(目录删掉):监视器只是不再有事件。撤销栈上的那一项照旧留着,与子进程自行退出相同,
  不触发重载。监视器自己的错误被吞掉(Node 不挂 error 监听会抛)。
- **不收 `fs.watchFile`**:它按间隔 stat 轮询,同样的事可以用 `watch` 或计时器写。

审计里的监视器问题(PRIMITIVES.md 第 1 节,dsh-remote 的 auto-push)是"放在私有 Map 里统一回收,不能单独撤"。
这里每个监视器各是撤销栈上的一项,随所在 fiber 撤销;在调用期作用域里获取的,可以用 `c.release` 单独撤。
监视器的逆是贡献式的:每次获取一个新的监视器,释放只关它自己。

载荷 lint(10.15)的 `effect-api` 对 `fs.watch` 的提示改为指向这个原语。

**检查**:路径写成字面量时要是非空字符串,选项字段只能是 `recursive`,写成字面量时要是布尔。反例:
`racket/bad/prim-watch.rkt`(想用轮询的 `interval`)、`prim-watch-recursive.rkt`。

**测试**:`examples` 加了插件 `watcher`(监视 `/tmp/edsl-watch`,两版前端输出逐字相同)。

`test/watch.js` 在 rt.js 上,用真实的文件系统,查 9 项:
- 装上时处理器未构造;文件变化交给处理器,递归时子目录里的也算;
- 卸载后不再有事件,而且操作系统里的监视器真的关了:用 `process.getActiveResourcesInfo()` 数 `FSEventWrap`,
  不只是不交事件;
- 宿主已把事件排进队列、随后释放,处理器收不到:临时截住 `fs.watch` 收到的回调,释放后再调用它;
- 依赖离开时随插件关闭,回来后重新获取;
- 路径不存在时获取被拒、前缀照常释放;被监视的目录消失不触发重载、不记泄漏;
- 运行时的参数检查;
- 调用期作用域里的 `c.watch`:可以提前释放,关闭作用域即关闭(监视器同样数到零)。

`test/watch.mjs` 在真实 Cordis 上查 3 项,含依赖离开、插件卸载后不再有事件、没有泄漏。

变异检查:不作废(排进队列的事件照交)、释放时只作废不关闭、`c.watch` 不登记进作用域,都会失败。第二个变异
起初看不出来:只作废不关闭时事件同样收不到,监视器却还开着。所以才加了数 `FSEventWrap` 那一条。

Windows 上用一次性脚本跑过:路径不存在被拒,递归事件收到,释放后没有新事件、监视器句柄归零。

还没有做的:~~客户端(DOM)的监视器,等 EDSL 覆盖客户端时再做~~(`dom-watch`,10.60)。

### 10.17 运行时的原语:Worker 线程(2026-11-30)

```racket
(w <- resource worker "payload/square.js" (record [data (record [factor 3])]))
(put tools (record [name "square"] [prio 0] [exec (js "payload/ask.js" w)]))
```

OCaml 里是 `worker ?opts path k`,调用期作用域里是 `c.worker(path, opts)`。脚本与载荷一样相对 `edsl/` 解析;
`data` 交给线程的 `workerData`(程序里的数据,结构化克隆)。

- **获取是同步的**:脚本不存在时当场被拒,fiber 失败,前缀照常释放。不等 `online`:实测脚本不存在时 Node 也先发
  `online`、再报 MODULE_NOT_FOUND,`online` 当不了"获取成功"的信号。
- **脚本顶层抛错**(线程起来之后才知道):线程退出,撤销栈上的那一项照旧留着,与子进程自行退出相同,不触发重载。
  载荷经 `on("error")` 与 `exited` 得知。
- **逆是 `terminate()`**:线程尽快停下。线程拆除时,它自己的事件循环上的句柄(计时器、服务器与套接字、监视器、
  嵌套的 Worker)一并关掉,所以线程里的效应不需要逐个登记。实测线程里起的 HTTP 服务器在 terminate 之后即
  ECONNREFUSED。终止是请求,线程在下一个机会停下、句柄在拆除时关掉,通常几十毫秒。这与 `process` 原语的 SIGKILL
  同理,release 不等。
- **逃出线程的不在逆之内**:线程里起的子进程是操作系统进程,terminate 之后照样活着(实测,测试里有这一项)。
  所以载荷 lint 给 Worker 脚本单独一个角色(10.15):随线程拆除的东西都放行,`child_process`、`cluster` 照禁。
- **载荷拿到什么**:`{ postMessage, on, exited }`,`on` 的事件是 `message`、`error`、`exit`。拿不到 Worker 对象本身。
  释放之后不再有消息交给载荷,`postMessage` 即抛错。

审计里的 Worker(dsh-context 的 worker 池、cost-meter 的账本写入、prime-memory 的 `stores.backend`)问题在于登记
延后。这里获取即入撤销栈,没有"先起线程、后登记"的窗口。

**检查**:路径写成字面量时要是非空字符串,选项字段只能是 `data`。反例:`racket/bad/prim-worker.rkt`(想设
`resourceLimits`)。lint 的反例:`test/lint/worker-ok.js`(随线程拆除的都不报)、`worker-escape.js`(子进程、
cluster、动态 require 照报)。

**测试**:`examples` 加了插件 `pool`(线程脚本 `payload/square.js`,两版前端输出逐字相同)。

`test/worker.js` 在 rt.js 上查 10 项,测试用的线程脚本在 `test/workers/`:
- 装上时 `data` 交到线程里,工具经消息往返;卸载即 terminate,之后 `postMessage` 抛错;
- terminate 拆掉线程里的句柄:线程起的 HTTP 服务器随之关闭,释放之后线程的消息不再交给载荷;
- 宿主已把消息排进队列、随后释放,载荷收不到(测试临时换掉 `worker_threads.Worker`,记下实例,释放后直接 emit);
- 逃出线程的子进程在 terminate 之后还活着;
- 脚本不存在时获取被拒、前缀照常释放;脚本顶层抛错时错误交给载荷、不触发重载、不记泄漏;
- restart 换新线程;运行时的参数检查;
- 调用期作用域里的 `c.worker`:线程自己退出即移出,关闭作用域即 terminate。

`test/worker.mjs` 在真实 Cordis 上查 3 项,含依赖离开时 terminate、回来后起新线程、没有泄漏。

变异检查:释放时不 terminate、释放后照交消息、不查脚本是否存在、`c.worker` 退出不移出,都会失败。"释放后照交
消息"起初没被抓到:Node 在 terminate 之后本来就不再投递排队的消息,闸门的作用被遮住了。所以 rt.js 改为调用时才取
`worker_threads.Worker`,让测试能换成记下实例的子类,释放后直接 emit。

Windows 上用一次性脚本跑过:脚本不存在被拒、消息往返、terminate 后退出、线程里的服务器随之关闭。

还没有做的:~~`resourceLimits` 等其余 Worker 选项;线程里的子进程只能靠 lint 拦~~(已有 `limits`,线程里的子进程登记给主线程,10.56)。

### 10.18 键卫生(2026-11-30)

跟上 keys/(K1–K6,`keys/theories/Scoped.v` 及其后各文件):插件提供的名字默认只给自己的子树用,要给别的插件用
必须显式导出;导出名有多个提供者时,冲突是一个确定的值,不是失败。

**语言。**

```racket
(define-plugin vault                 ; 私有地提供 secret:只有它 spawn 出的子孙看得见
  #:provide (secret)
  (provide secret (record [kind "vault"]))
  (spawn vault-reader))

(define-plugin vault-reader          ; 私有依赖:沿父链找最近的、私有地提供 secret 的祖先
  #:local (secret)
  (s <- read secret)
  (put secret (record [reader (field s kind)])))

(define-plugin tools-mirror          ; 导出 tools,优先级 1
  #:export ([tools 1])
  (provide tools (record [kind "mirror"])))
```

- `#:provide` 里的名字是私有的(K1),`#:export` 里的是导出的(K2),可以写 `[名字 n]` 带优先级(默认 0)。一个名字
  只能是私有或导出之一(keys/DESIGN.md 待定问题 4 倾向的那种)。
- 依赖分两种:`#:inject`、`#:optional` 是导出名(`Global`),`#:local` 是祖先私有地提供的名字(`Local`)。一个名字
  只能是一种依赖。端口不能写进 `#:local`、`#:export`。
- OCaml 版:`~provide` 是私有的名字,`?export:[(tools, 1)]`,`?local:[secret]`(与 `~inject` 共用键集 `'a`)。
- 生成的插件对象多了 `local` 与 `exports`(导出名 → 优先级);`provide` 仍是全部提供的名字。

示例里 `tools-host`、`config` 改为 `#:export`;wmcp 外层私有地提供 `wmcp`,两个子插件改用 `#:local`,10.10 说的
"这个键是全局的"就此解决。新加的示例:`vault`、`vault-reader`、`tools-mirror`。

**链接期检查。**
- 有秩:名字带来的边只有"导出者 → 依赖这个导出名的插件"。私有依赖只能指向祖先,秩由 spawn 边给出。只按原始
  名字匹配,会在同名私有提供者分属不同分支时造出假环(`ScopedLexicalRank.v` 指出的问题)。
- 私有依赖有祖先(keys/DESIGN.md 1.4):每条 spawn 路径上都有祖先私有地提供它。报 `local x of q: ...`。
- kSub(`ScopedSpawn.v`):子插件依赖的导出名(端口除外),父插件也要声明。子 fiber 不自己选,继承父 fiber 的选择,
  父插件没声明的话子 fiber 永远加载不了。报 `ksub q: ...`。
- 导出名有多个导出者时列出来作为诊断(`export tools: tools-host 0, tools-mirror 1`),最高优先级并列时加注
  "(tie at top priority)"。不是错误。

两版前端的输出(AST、JS、分析报告)仍逐字相同。反例:`racket/bad/local-root.rkt`、`ksub.rkt`(链接期拒绝,OCaml
版是 `negative.ml` 的 `Local_root`、`Ksub`,`check.sh` 现在也检查 OCaml 版的分析反例)、`export-port.rkt`、
`dup-dep.rkt`(展开期拒绝)。`cycle.rkt` 改为经导出名成环:私有名不再产生名字边。

**rt.js**(默认 `keys: "scoped"`,照 `Scoped.v`):
- 键带作用域:fiber 提供名字 `x` 写的是键 `${scope}::${x}`,绑定永远不冲突。作用域是规范路径:根是安装时给的实例 id
  (`install(plugin, { instance })`,默认插件名),同一实例在旧 fiber 移除之前再装即拒绝;第 j 次 spawn 是
  `${scope}/${j}`;反应子 fiber 是 `${scope}/on:${事件}#${名字}`。插入、spawn 不再检查冲突,provide 只剩"同一 fiber
  重复提供"。
- `Local x`:沿父链找最近的、私有地提供 `x` 的祖先。`Global x`:根 fiber 选,候选是导出 `x` 且键可见的 fiber,
  优先级唯一最高者胜出,没有或并列都未解析;`conflicts()` 报告并列。子 fiber 继承父 fiber 当前视图里的选择。
- 选择变了,target 就变,fiber 经 divert / leave 重新加载,即 `X-Divert` / `X-Leave`。
- 没有 `exports` 字段的手写程序对象按"全部导出、优先级 0"读(K6 的保守读法),原有的测试与对拍程序因此不用改。
- `keys: "core"` 保留原来的核心语义(键是全局名字,插入、spawn、provide 时检查冲突),只给与核心演算的逐步对拍用
  (`difftest/rt/run.mjs`)。两种模式在核心报冲突处分开,正是 `ScopedCons.v` 的三处。

**组合**,rt.js 先按最直接的读法做了,之后在 keys/DESIGN.md 第 7 节形式化(`KeysOptional.v`、`KeysIntersect.v`,
安全性与对键扩展的保守性;终止与合流没有重证):
- 可选依赖与键卫生:可选依赖按导出名解析,没有唯一候选时读作缺席;子 fiber 取父 fiber 的选择,过时的选择让它等,而不是
  读作缺席(与 `KeysOptional.v` 对拍查出,已改 `staleInherited`);
- 交集生命期与键卫生:带作用域的反应依赖的作用域实例键,由反应子 fiber 自己选,不继承(形式化里放宽为反应子 fiber
  没继承到的任何导出依赖,多出来的部分链接期检查本来就禁止)。
- `resolved_reachable` 的前提 `Linked`(子组件与处理器在任何载荷下经导出名依赖的名字,父组件都声明)就是链接期的 kSub:
  分析器把反应处理器里的 `spawn` 也记进 spawn 列表(`interp.ml` 的 `On` 分支),kSub 对它们同样检查。所以 EDSL 程序过了
  链接期检查就满足 `Linked`。`kirun_conservative_init` 还要求处理器不看载荷,带作用域的 `on` 按载荷实例化,不在它的范围内。

**适配层**(Cordis):私有名落到按作用域区分的服务名上(`svcPrivate(scope, k)`,逐字符编码,不会撞名),每个实例
一个。子 fiber 在 spawn 时拿到祖先私有名的环境,`#:local` 依赖就 inject 那个服务;环境里没有的,inject 一个永远不会
出现的服务名,fiber 停在 PENDING。Cordis 本来就让提供者等依赖者卸载,私有依赖在依赖者集合里,所以差异 e 在私有依赖上
自然消失。根插件的实例 id 由 `toCordis(plugin, { instance })` 给出。

**适配层的 K4(同日补上)。** 起初导出名仍是一个 Cordis 服务名,第二个导出者照 Cordis 的方式冲突(FAILED)。现在
每个导出名配一个选择器,依赖者一行不用改:
- 每个导出者把服务提供在自己作用域的服务名 `svcExport(scope, k)` 上,互不冲突,并在登记表里记下优先级;
- 每个导出名一个选择器:根上下文下的一个插件,第一次有人导出这个名字时建,监视候选,选出优先级唯一最高的
  可见候选。实测 Cordis 只在提供者 ACTIVE 之后才让 `ctx.get` 看到服务,正是演算的可见性;
- 选择器 spawn 一个别名 fiber:它 inject 胜出者的服务,把同一个 `Binding` 以原来的名字 `svc(k)` 提供出去。依赖者
  照旧 inject `svc(k)`,贡献落在胜出者的 `Binding` 上;
- 选择变了(更好的候选出现、出现并列、胜出者离开),选择器先撤掉旧别名、再按新的胜出者起一个,依赖者随之卸载、
  重新加载,即 `X-Divert` / `X-Leave`。没有候选或最高优先级并列时不起别名,依赖者停在 PENDING;`conflicts(root)`
  报告并列;
- 守卫顺着这条链:胜出者卸载时,Cordis 先等别名 fiber(它 inject 了胜出者的服务),别名 fiber 又先等依赖者,与演算
  的 `held` 相同。子 fiber 也 inject `svc(k)`,拿到的是同一个选择,即 `Scoped.inherit`。

起初考虑过像可选依赖那样给依赖者套外壳。没有采用:外壳本身一直 ACTIVE,依赖者在 Cordis 里的状态就不再反映"target
为 ⊥";别名 fiber 的做法让依赖者的状态照旧是 PENDING / ACTIVE,也不用改依赖者。代价是每个导出名多一个选择器 fiber
和一个别名 fiber,选择器一直挂在根上下文下。

`useKeys("core")` 换回原来的做法(导出名直接提供在 `svc(k)` 上),只给 Cordis 一侧的对拍用(`difftest/cordis/run.mjs`)。

**对拍。**
- rt.js 与核心演算的逐步对拍改用 `keys: "core"`,核心库与交集库(长度 3)仍然 0 分歧。
- Cordis 一侧的 edsl 写法:适配层 spawn 时每次新建插件对象(作用域不同),对拍框架原来按 `apply` 的身份认子 fiber,
  认不出来了。现在 `apply.edsl` 指回 EDSL 程序,框架按程序认。改完之后长度 4 的 269 799 个用例里,分歧仍只有差异 c
  的 1 452 个,与改动前的数字相同。
- rt.js 键卫生模式与 `keys/Scoped.v` 的逐步对拍(同日,`difftest/keys/`,difftest/README.md "rt.js 键卫生对拍"):从 `Scoped.v` 抽取
  `kstep`,每个 rt 步对一个 `kstep`,put 与 provide 的完整键也要对上。起初长度 3 有 56 次分歧,都是同一处:更好的导出者
  出现之后,子 fiber 继承来的选择已经过时,`Scoped.v` 不让它开始、不让它走(`fresh`),rt.js 却只查继承来的键仍可见,
  照走。rt.js 改为继承来的选择要等于现在选会选出的那个,之后长度 3 的 62 804 次运行全部一致。变异检查见那一节。

**测试**:`test/keys.js` 在 rt.js 上查 11 项:
- 两个 vault 实例各有各的 secret;同一实例再装被拒;
- vault-reader 单独装上不加载;最近的祖先遮蔽更远的;
- 父 fiber 卸载时等子 fiber 退出才撤销私有服务(差异 e);
- tools-mirror 出现后依赖者改绑、离开后改回;同优先级并列时双方都装得上、依赖者等待、`conflicts()` 报告;
- 子 fiber 继承父 fiber 的选择;继承来的选择过时时子 fiber 的 target 即为 ⊥(对拍查出的那一处);父插件没声明时子 fiber 不加载;
- `keys: "core"` 仍是原来的语义。

`test/keys.mjs` 在真实 Cordis 上查 7 项:
- 两个实例;私有依赖只能由祖先满足;私有服务撤销时 reader 已经退出;
- K4:tools-mirror 出现后两个导出者都 ACTIVE、依赖者改绑、离开后改回;同优先级并列时双方都 ACTIVE、依赖者停在
  PENDING、`conflicts` 报告、一方离开即解析;胜出者的服务撤掉之前依赖者已经退出(守卫顺着选择器链);pet 与
  pet-helper 一起改绑。

变异检查:
- rt.js:键不带作用域、并列时随便挑一个、子 fiber 自己选不继承、私有依赖取最远的祖先,都会失败;
- 适配层:并列时不检查、别名不 inject 胜出者(守卫链断掉)、选择器不看优先级,都会失败。

适配层其余的测试(`cordis.mjs` 的 50 个随机安装顺序、whale、wmcp 等)经选择器链照过。Cordis 一侧的对拍用
`useKeys("core")`,长度 4 的 269 799 个用例里分歧仍只有差异 c 的 1 452 个,与改动前相同。

还没有做的:~~可选依赖、交集生命期与键卫生的组合的形式化~~(安全性与保守性已做,keys/DESIGN.md 第 7 节;终止与合流后来也已证,10.36、13.6);真实宿主上的 wmcp
场景没有用新版重跑(本地的桩测试 `test/wmcp.mjs` 照过)。

长度 4 的键卫生逐步对拍(`difftest/keys/run.sh 4`)跑完:1 325 588 次运行全部一致。

### 10.19 贡献键(2026-11-30)

跟上 CONTRIB.md(E6a–E6d:`Services/Contrib.v`、`ContribOrder.v`、`Ext/Hygiene.v`):EDSL 键上的贡献不再是无标记的
多重集,而是 `(标记, 名字, 值)`;表与链是存活贡献的函数,与贡献的先后无关。

**标记。** 由运行时按贡献者填:贡献者 fiber 的作用域(10.18 的规范路径)。它不随调度变化,所以合流可以按它陈述
(`Hygiene.v` 用组件 `c` 是同一个道理);同一组件的两个实例作用域不同,标记也就不同,补上了 `Hygiene.v` 自己记下的
局限("同一个组件的两个 fiber 标记相同,彼此的贡献会出现在对方的私有名里")。插件伪造不了标记(CONTRIB.md 的 H3):
值里写 `tag` 字段,展开期就报错,运行时也拒绝。

**名字写在值里。**

```racket
(put tools (record [name "ls"] [public #t] [prio 5] [exec (js "payload/echo.js" "ls --color")]))
```

- `name` 是字符串,`public` 是布尔(默认 `#f`,即私有,与 CONTRIB.md 草拟的宿主 API 相同),`prio` 是非负整数(默认 0)。
- 公开与否是名字的一部分:私有的 `ls` 与公开的 `ls` 是两个名字。于是 `public` 真是名字的函数(`Contrib.v` 的
  `public : Name -> bool`),几个贡献者之间不会对同一个名字说法不一。
- 没有 `name` 的贡献照旧只进多重集与链,不参与表的解析(如 pet 反应里的限制、vault-reader 的回执)。
- 示例里给 LLM 看的工具名(`ls`、`cat`、`dir`、`pet-help`……)都标成公开的。

**推导**(rt.js 与适配层共用一份实现;rt.js 是 `Manager.resolve(键, 名字, { public, tag })`、`Manager.chain`,适配层是
`Binding` 上的同名方法):
- `resolve`:私有名只看读者标记 `tag` 的贡献,公开名看全部;取优先级最高的那些条目,去重后没有即 absent,恰好一个
  即 one,否则 conflict。冲突是值,不让任何 fiber 失败;冲突各方按全序排好(`parties`)。
- `chain`:这个名字下的全部贡献按全序排好:优先级高者在前(`prio_le`),同优先级按标记、再按值的规范序列化决胜。
  值里的函数都序列化成同一个占位,所以只差函数体的两份同标记贡献之间次序不定:这正是 CONTRIB.md 未决问题 3 说的
  "处理器函数本身不可比较",要靠登记时给的名字区分。
- `contributions` 照旧给出多重集,原有的视图与测试不受影响。

**启动程序读不到贡献。** 语言里的 `read` 只读冻结部分 F,没有读贡献的操作,所以 `Covers contrib_meet`(启动期不在
贡献键上 `Read`)按构造成立,即 `covers_no_read`,不用逐对检查名字。解析发生在宿主的分派里(处理请求、调用中间件),
不在启动程序中。

**静态检查。**
- 展开期(Racket):put 到 EDSL 键、值写成 record 字面量时,`tag` 字段报错,`name`、`public`、`prio` 写成字面量时查
  类型。反例 `racket/bad/contrib-tag.rkt`、`contrib-prio.rkt`。OCaml 版的 record 是字符串字段的列表,类型上查不了,
  ~~靠运行时~~;2026-12-22 起由分析器查同样的几条(分析解释保留了字面量与 record 的结构,对 EDSL 键的 put,端口与作用域
  端口除外):`contribution to K carries tag`、`name is not a string`、`public is not a boolean`、`prio is not a
  non-negative integer`,分析不通过即不生成 JS。反例 `ocaml/negative.ml` 的 `Contrib_tag`、`Contrib_prio`(`gen.exe
  contrib-tag`、`contrib-prio`)。Racket 版在展开期就拒绝,到不了分析,所以两版的报告行不会因此不同。
- 链接期:同一个公开名有多个插件贡献时列出来作为诊断(`contrib tools ls (public): shell 0, shell-plus 5`),最高优先级
  并列时加注。为此分析解释保留了字面量与 record 的结构(两版一样,每次 put 仍只记一个事件,分析报告里的路径长度
  不变)。端口与作用域端口不是 EDSL 键,不算。两版输出仍逐字相同。

**不覆盖的。** 端口上的登记(webServer、tools 等宿主服务)不经这层:它们的冲突策略是宿主的事(CONTRIB.md 的 E6f 在
dsh 的 webServer 上做过 H1、H2)。谓词贡献(6.2 第 3 条)还没有放进推导函数(后已放进,10.33)。分层(LAYERS.md)建在这一层之上,演算一侧已证(L1,`Services/Layer.v`),运行时与语言已实现(L2,`runtime/layers.js`,LAYERS.md 第 5 节末尾),所有者已与抽取的 `eff` 逐步对拍(L3,difftest/README.md "分层的对拍"),whale 改写的 dns 已换成层并在真实宿主上对照过(L4,LAYERS.md 第 8 节末尾)。

**测试。**
- `test/contrib.js`(rt.js,8 项):
  - 公开名按优先级解析、链高者在前;
  - 各种安装次序与随机调度下解析和链都相同;
  - 同优先级冲突是值、双方都 ACTIVE、各方按标记排好;
  - 私有名按标记隔离;同一程序的两个实例标记不同,子 fiber 的标记是子 fiber 的作用域;
  - 同一标记的同一份贡献去重;胜出者卸载后解析落到下一个;
  - 带 tag、字段类型不对的贡献被拒。
- `test/contrib.mjs`(真实 Cordis,2 项):同样的解析、链、标记、冲突、隔离与拒绝,经 `Binding`。

**与 Rocq 对拍。** `difftest/ExtractContrib.v` 抽取 `resolve`、`parties`、`chain`(标记、值是自然数,名字是
`(公开?, 编号)`,全序是 `prio_le` 加字典序决胜),`difftest/contrib/run.sh` 在随机多重集上比较 rt.js 的
`resolveContrib`、`chainContrib`:20 000 个多重集、72 万次查询(每个名字、每个读者标记的解析,外加每个名字的链)
全部一致。变异检查:私有名不隔离、top 不去重、决胜时标记倒序、冲突各方不排序,分别有 26 093、757、5 246、2 431 处
不一致。这查的是推导函数本身;贡献随 fiber 存亡的部分由原有的两个逐步对拍(核心与键卫生)覆盖,加了标记之后两者仍然
全部一致。

还没有做的:~~谓词贡献~~(已做,10.33);~~分层~~(已做,LAYERS.md L1–L4);~~OCaml 版对贡献字段的静态检查~~(已做,见上)。

### 10.20 外部读取(2026-11-30)

跟上 `errors/theories/Async.v`(`EExt`)与 `AsyncKind.v`:程序可以向外部世界问一个请求,按回答走不同的分支。

```racket
(define-plugin greeter
  #:inject (tools)
  (g <- ext (record [kind "setting"] [key "greeting"]))
  (if (eq? (field g mode) "loud")
      ((put tools (record [name "greet"] [public #t] [prio 0] [exec (js "payload/echo.js" "HELLO")])))
      ((put tools (record [name "greet"] [public #t] [prio 0] [exec (js "payload/echo.js" "hello")])))))
```

OCaml 里是 `ext req (fun g -> ...)`。请求是值(程序里的数据);回答与 `read` 的结果一样只能交给对象语言的组合子,宿主
层面检查不了。生成的 JS 是 `const x = yield I.ext(请求);`。

**世界是确定的输入。** `Async.v` 把外部世界当成输入 `world c : 请求 → option 回答`,一次运行里同一个请求同一个回答;
按世界展开每个 `EExt`,就是核心程序,核心的定理原样适用,不用重证。运行时这样落实:
- 世界由宿主给出:rt.js 是 `new Manager({ world })`,适配层是 `useWorld(world)`。`world(组件名, 请求)` 返回回答,可以是
  promise;返回 `undefined`、抛错或 promise 拒绝都是外部拒绝;
- 运行时按(组件,请求的规范序列化)记住回答,拒绝也记住。所以"同一个请求同一个回答"按构造成立,不靠世界自觉。restart
  之后仍是同一个回答;
- 重新读世界是编排者替换组件的事(`Async.v` 末段):`forgetWorld(组件名)` 让这个组件下次重新问,再 restart;
- 回答经结构化克隆后深冻结:世界事后改动它的对象影响不了程序,程序也改不了回答;回答不是数据(如含函数)即拒绝;
- 回答是 promise 时复用异步获取的做法(10.14):在途的读取先落地,等回答期间 fiber 不走、也不转去卸载。读取不碰托管
  状态,不进撤销栈,所以没有要释放的东西。

**失败的种类**(`AsyncKind.v`:同一个世界下每个失败的 fiber 恰好一种,与调度无关,运行时可以报告):
- `external`:外部拒绝;
- `program`:程序自己失败(`fail`、程序体抛错);
- `operation`:操作失败(操作被拒、贡献不合格、获取失败、解析不了)。

rt.js 是 `failure(id)`,返回 `{ kind, why }`;适配层把种类记在 Error 上,`failureKind(fiber)` 读出来。种类按最里面的那次
分类算(`fail` 在 exec 里抛出,仍是 program)。

**分析器对任意世界检查**(`ebounded_unfold`、`eadp_unfold`):回答取符号值,`if` 两边都走,所以有界与完整提供不依赖
回答是什么;每个 `ext` 另加一条"拒绝即失败"的路径(`Async.unfold` 把拒绝读成 `PFail`),完整提供只看到达 done 的路径,
不受影响。`greeter` 因此有 3 条路径。两版前端输出逐字相同。

**测试。**
- `test/ext.js`(rt.js,8 项):
  - 按回答分支;
  - 同一个请求只问一次、restart 后仍是同一个回答、`forgetWorld` 后重新问;
  - 世界按组件问;
  - 三种失败的种类;
  - 没有世界与回答不是数据都是外部拒绝;
  - 回答克隆后冻结;
  - promise 回答:等回答时不走,dispose 时在途的读取先落地,再装时直接用记住的回答;
  - promise 拒绝是外部拒绝。
- `test/ext.mjs`(真实 Cordis,3 项):同样的分支与确定性、三种种类(fiber 都停在 FAILED)、promise 回答时停在 LOADING。

变异检查:不记住回答、拒绝报成程序失败、回答不克隆、等回答期间照走,都会失败。加了外部读取之后,rt.js 与核心演算、
与 `keys/Scoped.v` 的两个逐步对拍(长度 3)仍然全部一致(它们的组件库里没有外部读取)。

**逐步对拍(同日)。** 外部读取已进 rt.js 与核心演算的逐步对拍(`RT_LIB=ext sh rt/run.sh`,difftest/README.md "外部读取"):
`ExtractRt.v` 多抽取了扩展程序与 `unfold`,回放用用例的世界展开之后的核心表,回答了的读取检查核心状态不变,并按 `AsyncKind.v`
核对 rt 报的失败种类。带读取的组件库(8 个组件,每个脚本四种世界)长度 3 的 74 352 次、长度 4 的 1 147 280 次运行全部一致;三个变异(拒绝报成程序
失败、不看回答、拒绝时不失败)都会被查出。失败种类的核对对原组件库与交集库同样生效,两者照样全部一致。

**没有做的。** ~~dsh 宿主上还没有现成的世界~~ 已有一个最小的(显示环境与环境变量,10.21);~~读设置、读文件之类还没有~~(已有,10.57),世界由谁给、给什么,是宿主的设计。外部读取没有进键卫生的
对拍(`Scoped.v` 与 `Async.v` 已经合起来:`keys/theories/KeysAsync.v` 证明两种组合次序给出同一张核心表;对拍还没有接,后已接,10.32)。6.2 第 4 条的 dsh-pet 已改写(10.21),外部读取决定拉不拉起桌面 Helper。

### 10.21 改写 dsh-pet(2026-11-30)

`edsl/dsh/pet/` 是 dsh-pet 0.4.9 宿主半侧的改写。与 whale、windows-mcp 不同,业务逻辑取的不是打包后的 `lib/index.js`,而是
包里随附的 TypeScript 源码(`src/host/`),原样、不改动。原因:whale 的写法是在假 ctx 上跑整个 `apply`,而 pet 的桌面 Helper
要不要拉起(有没有图形显示、有没有桌面宠物、Electron 在不在)全在 `apply` 里面决定,打包后的模块只导出 `apply`,外部读取没有
位置。按源码逐步装配,`createDesktopHelper` 交出的 `startHelper` 就到了程序手里。

**程序**(`racket/dsh.rkt` 的 `edsl-pet`,OCaml 版 `ocaml/dsh_plugins.ml`,两版输出逐字相同)照 `src/host/index.ts` 的 `apply`:

```
edsl-pet  inject webServer agentDefaultModel credentials llm commands connection events
          optional deepseekAccount speechToText attachments      原插件在调用期软读,这里是可选依赖
          export petApi7340
  read 五个服务,read? 三个可选服务
  h <- resource core [服务, 清单]       各工厂、四个内置语音实现、两个模块级设定;路由、监听、命令在只记录的假 ctx 上记下
  provide petApi7340 {balance, voice, speech, memory 各 register/list}
  put webServer {kind prefix, path /dsh-pet-7340}
  put events ×3(session/event ×2,agent/error)
  put commands ×3(balance、pet、chat,描述与输入提示照源码重述)
  resource loops h                       余额、碎碎念、梦话、待办的轮询
  g <- ext {kind display};f <- ext {kind env, name DSH_PET_DESKTOP_FORCE}
  if g 或 f = "1":resource helper h     startHelper / stopHelper
```

分析报告 5 条路径:两次外部读取的两个分支,外加各自的"拒绝即失败"。

**宿主一侧补的东西**:端口 `commands`(put `{name, description, handler, input?}` 落到 `commands.register`,owned)与四个只读端口
(`agentDefaultModel`、`llm`、`speechToText`、`attachments`);以及 dsh 的**世界**(`runtime/dsh.js`,10.20 说还没有的那个):只回答
`{kind: "display"}`(非 Linux 恒为真,Linux 看 `DISPLAY`/`WAYLAND_DISPLAY`)与 `{kind: "env", name}`,别的请求一律拒绝。

**与原插件的差别都在生命周期上**:

- 四个内置语音实现,原插件用 `ensure*Provider` 写进模块级注册表,不留 disposer,同 id 已有就跳过,闭包捕获第一次激活的 ctx
  (审计 R1 ✗)。改写直接 `register*Provider`,拿 disposer,随卸载注销;再装时登记的是这次激活的闭包。
- `setCityProvider`、`setDefaultLogger` 是模块级设定。获取时设定、释放时复位成模块的初始值(覆盖式;进程里只有这一个写者)。
  没有做成层:值是函数,层的值域与去重都按数据算(LAYERS.md 第 7 节也把模块级 setter 排除在分层之外)。
- Helper 的启动从 `apply` 末尾的裸调用变成撤销栈上的一项;要不要获取由外部读取决定,分支在分析里看得见。
- 路由、监听、命令中途撞名时,已登记的部分按 LIFO 撤销;core 资源随之释放(语音实现注销、轮询未起)。

**加载源码遇到的三处**(都在 `engine.cjs` 的加载钩子里,`module.registerHooks`):
1. 真实宿主把原插件装在 `node_modules` 下,Node 不对那里的 `.ts` 剥类型(`ERR_UNSUPPORTED_NODE_MODULES_TYPE_STRIPPING`):钩子对这份
   源码调 `stripTypeScriptTypes`。
2. 宿主只为原插件解析它的宿主包(`@deepseek-ai/dsh-credentials`):engine 自己 import 时找不到,在同步钩子里改 parentURL 也不行
   (`next` 直接到默认解析器,绕过宿主的解析)。改为 import 一个"位于"原插件源码目录的虚拟模块,由它转出 `credentialRef`。
3. `paths.ts` 按"构建产物位于 `lib/`,其上一级即包根"算包根(它自己的注释);源码在 `src/host/` 下,算出来的是 `src/`,素材全部
   找不到(路由照样答 200,体是 `{ok: false}`;第一次真实宿主运行即如此,本地测试只看状态码而漏过)。改为把它原样加载在 `lib/` 下
   的一个虚拟路径上,与发布的构建一致。

**测试**:`edsl/test/pet.mjs`(真实 Cordis,宿主服务是桩,7 项,`check.sh` 在找得到原插件源码时跑):装上(路由、命令的元数据与
源码登记的相同、监听、petApi7340、语音实现)、业务照常(`/config` 的体、命令 handler)、卸载无残留(路由、命令、监听、语音实现、
计时器;旧处理器调用即抛 revoked)、再装时语音实现是新的闭包、中途撞名回滚、外部读取决定 Helper 资源、可选依赖出现与消失时重载。
测试设 `DSH_PET_IN_PROCESS=1`,让 `startHelper` 不探测也不下载 Electron(默认配置有一只 `display: both` 的宠物)。变异检查:
轮询不清理、语音实现改回 `ensure*`,都让"卸载"一项失败。

**在真实宿主上**(`checker/real/run-pet.sh`,dsh 0.2.2-rc.5;改写要原插件装着,它的条目由改写的补丁停用;驱动新增 `commands`、
`squatCommand`、`unsquatCommand`):

| 步骤 | 原插件 | 改写 |
|---|---|---|
| 装上 | ACTIVE;路由 1 条;命令 3;session/event ×2、agent/error ×1;`/config` 200;Timeout×5 | 同(外壳与内层都 ACTIVE) |
| 停用 | 路由、命令、监听 0;404;Timeout×1 | 同 |
| `/chat` 被占时启用 | FAILED;路由 0,命令只剩占位,监听 0 | 内层 FAILED;同 |
| 撤掉占位,停用再启用 | ACTIVE,全部回来 | 同 |
| webServer 重启 | ACTIVE,路由重新登记,`/config` 200 | 同 |
| 最后停用 | 无残留;Timeout×0 | 同 |
| `petApi7340` 服务 | 由 pet 提供 | **没有**:EDSL 键在 Cordis 里叫 `edsl_petApi7340` |

原插件的登记都经 `ctx.effect`,所以 Cordis 能看到的这些在两边一样;改写改掉的是驱动看不到的部分(模块级注册表与设定、Helper 的
所有权、显示环境的判断),由本地测试检查。

**没有覆盖的**:
- `petApi7340` 只以 EDSL 的服务名提供,第三方插件按 `petApi7340` 找不到它。要么端口表加"提供到宿主服务名"的写法,要么第三方也写成
  EDSL 插件。
- Electron 下载(最长 10 分钟)在 `startHelper` 里异步发起,卸载中止不了(原插件同样,审计记过);Helper 资源的释放只保证下载完后
  不再拉起。
- 浏览器半侧(猴补丁 `commandUi.candidates`)不在范围内。
- 原插件 `apply` 里 `ctx.emit` 收集入口 URL(只在拉起 Helper 时用)在假 ctx 上什么也收不到,Helper 的"打开"菜单退回已鉴权的站点地址。
- 每个模块级设定的复位是覆盖式的,只在进程里没有别的写者时正确。

### 10.22 运行时的模块闸门(2026-12-01)

lint 只看得到写在载荷里的 `require`(10.15 "是近似"):npm 包里面、运行时才发生的 `require` 都看不到。`edsl/runtime/gate.js`
在 Node 的模块解析上装一个同步钩子(`module.registerHooks` 的 `resolve`),导入者是载荷时按它的角色拒绝 `effect-module` 禁止的
内建模块。这是 docs/research/isolation.md 课题 1 的做法,那里比较过的其余机制(SES、Worker 加权限模型等)都没有做。

**查什么。** 表与 lint 是同一张(`runtime/roles.js`,lint.js 与闸门都从这里取):

| 角色 | 被拒的模块 |
|---|---|
| 闭包载荷(`I.lazy`) | 整张效应模块表:`child_process`、`net`、`dgram`、`http(s)`、`http2`、`tls`、`worker_threads`、`cluster`、`timers`(含 `timers/promises`)、`inspector`、`vm`,带不带 `node:` 前缀都算 |
| 资源模块(`payload("p")`) | 不拒绝(逃生口,5.2) |
| Worker 脚本(`prim("worker")`) | 只拒逃出线程的:`child_process`、`cluster`、`vm`、`inspector` |

角色怎样来也与 lint 相同:rt.js 加载载荷前告诉闸门入口的角色;被载荷 `require` 的模块(相对路径的帮手模块、npm 包,以及它们再
`require` 的)继承导入者的角色,两种角色都引用时按闭包算。和 lint 不同的是这里跟到 npm 包里面:载荷 `require("lib")`,`lib`
里 `require("child_process")` 同样被拒。角色变严时(资源模块先加载的帮手模块又被闭包载荷引用)重查它此前 `require` 过的东西:
模块缓存里的模块不再运行顶层,不重查就漏了。`import()` 与 `require` 经同一个钩子,一样拒绝(Node 22.22.1 实测;研究报告原以为
管不到)。被拒的 `require` 抛 `code` 为 `ERR_EDSL_GATE` 的错误,载荷闭包的构造或调用随之失败,和别的载荷错误一样处理。

Worker 脚本在自己的线程里查:同步钩子不被线程继承,闸门开着时 worker 原语开线程以 `--require runtime/gate-worker.js` 预加载,
线程的入口脚本按 Worker 脚本的角色查。线程不继承 `--import`/`--loader` 一类预加载:Node 22 上线程里同时有 `module.register` 的
异步钩子与同步钩子时,之后的每个 `import` 都抛 `ERR_METHOD_NOT_IMPLEMENTED`(实测,主线程没有这个问题;`edsl/register.mjs`
就是这样一个预加载,`test/gate.mjs` 的 Worker 一项查的正是它)。

**宿主不受影响。** 导入者不是载荷时钩子什么也不做:rt.js、cordis.js、dsh.js、Cordis、测试自己照样 `require("child_process")`
(真实的 dsh 宿主上没有跑过)。
载荷 `require` 到宿主已经加载过的模块(在 `require.cache` 里、没有角色)时不给它角色,宿主的模块不会因为载荷碰过它而被拒。

**开关。** 默认不开。`useGate()` 打开(rt.js 与 cordis.js 都转出它),环境变量 `EDSL_GATE=1` 让 rt.js 加载时就打开。钩子是整个
进程的,而且每次解析都多一次函数调用,所以留给宿主选择,不做成总开着;`check.sh` 在闸门测试之后 `export EDSL_GATE=1`,其后的
全部运行时测试(rt.js 与真实的 Cordis,包括 whale、wmcp、pet 的改写)都在闸门下跑,照过。唯一要改的是 `test/worker.js`
"逃出线程的子进程"一项:它演示的正是闸门要挡的东西,这一项里暂时关掉闸门。

**管不到的**(都实测过,测试里作为已知漏洞断言它们照样拿到 `child_process`):
- `process.getBuiltinModule("child_process")`:不经模块解析。lint 的 `global` 报(碰了 `process`)。
- 借宿主的 `require`:`process.mainModule.require`(lint 报 `global`)、`require.main.require`、`module.parent.require`、
  `require("module")._load`、`createRequire(宿主的路径)`。导入者是宿主模块。后四种 lint 也看不到,见下面"还没有做的"。
- Node 的相对解析缓存:同一目录、同一请求字符串再 `require` 时,`Module._load` 直接命中缓存,不再解析,钩子不运行。所以与资源
  模块同一目录的闭包载荷 `require` 同一个帮手模块时,闸门看不到这次引用,角色不会变严(lint 在这种情况下按闭包查,会报)。
- 宿主已缓存的模块里的 `require`(见上,这是"宿主不受影响"的另一面)。
- 原生插件里的代码,以及一切不经模块的效应:全局的 `setTimeout`、`WebSocket`、`fetch`、`fs.watch`。这些是 lint 的 `effect-api`。
- lint 其余几条(`global`、`module-state`、`top-level`、`dynamic` 里的 `eval`)闸门都不管,仍只靠 lint。

**保证的措辞。** 前提仍是"载荷通过 lint"(其余规则只有 lint 查)。闸门开着时,`effect-module` 一条从"lint 看到的写法"扩到
"运行时真的发生的 `require`":载荷及其依赖(npm 包在内)真的 `require` 了被禁的模块,得到的是一次失败,而不是悄悄生效。
措辞写成"载荷通过 lint,且运行时闸门没有拒绝时成立",除去上面的漏洞清单。仍是"诚实但出错的作者"级,不是安全边界:
漏洞清单里每一条都是有意绕开时一行就做得到的。

**测试**(都接进 `check.sh`,紧跟 lint):
- `test/gate.js`(rt.js 上,13 项):闸门默认不开;闭包载荷直接 `require`(含 `node:` 前缀)、经帮手模块、模块顶层、`import()`
  都被拒;效应模块表逐个核对(运行时与 lint 同一张表),`fs`、`path`、`crypto` 放行;资源模块直接与经帮手模块都放行;角色变严时
  重查;Worker 脚本 `worker_threads`、计时器放行,`child_process` 在线程里被拒,顶层起子进程的 `test/workers/spawn.js` 报错退出;
  宿主(测试自己、process 原语、宿主先加载的模块)不受影响;已知漏洞两项(`getBuiltinModule` 等四种写法、相对解析缓存)。
- `test/gate.mjs`(真实的 Cordis,经适配层,4 项):适配层加载载荷用的是同一份 `I.lazy`/`payload`,不同的是环境(checker 的异步
  钩子、打过补丁的 `Module._resolveFilename`、线程里的两种钩子)。闭包载荷被拒、资源模块放行、Worker 脚本在线程里查、卸载无泄漏。
- 夹具在 `test/gate/`,不进 lint(它们故意违规)。

变异检查,都让测试失败:不拒绝(两个测试都失败)、角色不沿 `require` 传递、角色变严不重查、宿主已缓存的模块也给角色("宿主不受
影响"一项失败)、线程不预加载闸门、线程照传 `--import`(只有 `gate.mjs` 失败,`gate.js` 不带 `--import` 跑)、`roles.js` 的 Worker
表去掉 `child_process`(闸门两个测试与 `test/lint.js` 一起失败,说明两边确实共用一张表)、`I.lazy` 按资源模块登记。

**还没有做的**:`require.main`、`module.parent`、`require("module")` 这几种借宿主 `require` 的写法 lint 也报不出来,可以加进
`dynamic`;相对解析缓存那一条要么接受,要么在 rt.js 里按载荷目录检查(把资源模块与闭包载荷放在不同目录就不会碰上);SES
Compartment(isolation.md 课题 2)才能把全局一类也管起来。

### 10.23 provide 之前不用自己的键(2026-12-01)

分析器原来查三项与提供有关的事:未声明的 provide、反应中的 provide、每条到 `done` 的路径恰好提供每个声明的键一次。
`theories/ProvCheck.v` 的 `ProvOK` 还要求第四项:启动路径上对自己提供的键(不是依赖)的 `read`/`put` 要在同一路径上的
`provide` 之后,否则演算里这一步以 `EUnresolved` 失败。两版分析器都补上了这一项(报告为 `use of k before provide`),
反应不查(反应在 Active 之后运行,自己的键都已提供)。反例 `racket/bad/early.rkt` 与 OCaml 的 `Negative.Early`
由分析器拒绝;examples、dsh、layers 三组的分析输出不变,两版仍逐字相同。

分析器对续延取符号值、对 `if` 取两支,是 `ProvOK` 对全部操作结果量化的保守近似:展开得到的每条路径都过了检查,
Rocq 一侧的判断就成立。`ProvOK` 带来的结论(`provok_total`、`checked_no_self_fail`)见 README 的 Metatheory map。

### 10.24 SES:lockdown 与 Compartment 里的闭包载荷(2026-12-01)

docs/research/isolation.md 课题 2。`test/ses/trial.sh` 对 check.sh 的 29 条运行时测试(rt.js 14 条、真实的 Cordis 12 条,以及 whale、
wmcp、pet 三个改写)各跑三遍,装 ses 1.15.0:

| 运行方式 | 结果 |
|---|---|
| 原样 | 全部通过 |
| 先 `lockdown()`(`test/ses/lockdown.cjs`:`errorTaming: "unsafe"` 保留 `error.stack`,`errorTrapping`、`unhandledRejectionTrapping` 设为 `"none"`;`overrideTaming` 取 `moderate` 或 `severe` 结果相同) | 全部通过,代码不改。默认的 `errorTrapping` 会把 Worker 里的未捕获异常变成线程退出,三条等 `error` 事件的测试因此失败,关掉它即可 |
| 再加 `EDSL_SES=1`:闭包载荷(`I.lazy`)在 Compartment 里加载(`runtime/compartment.js`) | 18 条通过,其中有三个 dsh 插件的改写与 Cordis 一侧的 cordis、keys、contrib、ext、proc、net、worker、scope、layers;11 条失败,原因见下 |

失败的 11 条:
- prim、watch(rt.js 与 Cordis 各一)、proc、net、layers(rt.js)共 7 条:测试自己 `require` 载荷模块,读它的计数(如
  `tick.calls`);Compartment 另起一份模块实例,测试读到的那份没有动。是测试的观察方式,不是载荷的问题;
- calls 2 条(rt.js、Cordis 各一):`payload/run.js` 在闭包里读 `process.execPath`。Compartment 里没有 `process`,这个载荷
  要改成从参数或作用域拿到;
- gate 2 条(rt.js、Cordis 各一):闸门的反例是闭包载荷 `require("child_process")`,Compartment 先以自己的错误拒绝,
  测试等的是闸门的错误信息。

Compartment 里给什么:全局只有 harden 过的 `console` 包装;`require` 只给 lint 允许闭包用的内建模块,给的是 harden 过的
浅包装,宿主的模块对象不被冻结;相对路径的帮手模块在同一个 Compartment 里求值;npm 包拒绝(课题 2 第 5 步没有做)。
反例 `test/ses/compartment.js` 的 8 项都成立:改 `Object.prototype` 抛 TypeError;`require("child_process")` 被拒;
`process.getBuiltinModule`(闸门补不上的口子)与 `setTimeout` 读到 `undefined`;写 `globalThis` 只写到自己的全局;间接 `eval`
与 `Function` 也看不到宿主的全局;帮手模块与包装后的 `path` 照常可用,给包装赋值抛错,宿主的 `path.join` 不变。

没有做的:交给载荷的对象(`c`、句柄、`seal` 出的函数)还没有 harden(第 3 步,已做,10.31);npm 依赖的策略(第 5 步,
已做,10.31);资源模块与 Worker 脚本仍由 Node 加载;dsh 宿主本身在 lockdown 下能否运行。所以 5.1 的措辞只能升到"闭包载荷在 `EDSL_SES=1` 下拿不到宿主的
全局与被禁的内建模块,前提是 realm 已 lockdown";默认仍是 lint 加闸门。

### 10.25 诊断:为什么没在运行(2026-12-02)

`theories/Structured.v` 的 `blame_chain` 证明:落定的状态里,每个停在 Inactive 而没有失败的 fiber 都有一条有限的原因链,
末端是没有提供者的键或失败的提供者,中间是同样停着、秩更低的提供者。rt.js 的 `Manager.why(id)` 按这个形状给出原因树,
`explain(id)` 给出文字:

```
C is not running
  needs k2, provided by:
    B is not running
      needs k0: no fiber provides it
```

状态有 `active`、`failed` (带失败的种类与原因,errors/AsyncKind.v)、`disposed`、`blocked` (带原因)、`ready` (可以开始,
只是还没走到)、`transient` (正在加载或卸载)。键卫生之下原因多三种:导出名的最高优先级并列 (`tie`,K4,列出并列的各方)、
子 fiber 继承的选择过时 (`stale`)、父 fiber 没有声明 (`undeclared`);私有依赖没有祖先提供时是 `missing`,标为 private。
`test/why.js` 逐种检查,另对 300 个随机插件表检查完整性:落定之后每个停着的 fiber 都是 `blocked`,原因链的末端只有上面
几种,即定理在运行时上的样子。

真实 Cordis 上的插件没有静态的提供声明 (PENDING 的 fiber 还没提供过任何东西),同样的原因链由 `checker/predict.mjs`
在启动之前静态给出 (checker/README.md)。

### 10.26 改写 dsh-context(2026-12-04)

`edsl/dsh/context/` 是 dsh-context 0.87.1 宿主半侧的改写。它是 6.4 表里"可选依赖过多"的那个,审计的结论是第 0 层
(S1 大量未注入读取,S3 猴补丁)。业务逻辑与 whale、windows-mcp 一样取自发布包的 `lib/index.js`(压缩 bundle,没有源码),
原样、不改动;浏览器半侧 `lib/client.js` 不在范围内。

**原插件的结构**(在只记录的假 ctx 上跑出来的,`engine.cjs` 文件头):`apply` 在 root 上做十几个 `ctx.effect`(缓存清扫、
worker 池、详情影子、启动回填)、6 个监听器(另有元层的 `internal/get`)、3 次 `sessionProjections.register`、两段系统提示
(在 `inject(['systemPrompt'])` 里),以及 18 次 `ctx.inject`:15 条 POST 路由经 `connection.fetch.register`,
一个持久行的压缩遍历,一个回填的执行者。这些回调共享 `apply` 建的状态,所以和 windows-mcp 一样,`apply` 只跑一次。

**程序**(`racket/dsh.rkt` 的 `edsl-context` 与十八个子插件,OCaml 版 `ocaml/dsh_plugins.ml`,两版由同一张表写出,输出逐字相同):

```
edsl-context  inject sessionProjections events
              optional appReady deepseekAccount credentials settings llm agents agentPresets skills
                       workspaceRegistry attachments dshHomePath sessionQuery sessionPersistence   原插件在调用期从 root ctx 读的
              provide dshctx (私有)
  e <- resource root [服务, 清单]      运行 apply;效应当场运行,清理在释放时逆序运行;其余只记下
  provide dshctx {engine e}
  put sessionProjections ×3            {key, stateVersion, define, onHandle}
  put events ×6                         agent/pre-step 带 prepend
  spawn 十八个子插件
子插件 (#:local dshctx;第 i 个调用原插件的第 i 个 inject 回调,依赖与它相同,part 资源):
  edsl-context-{version,balance,recom,skills,attachment,backfill}   connection                       各 1 条路由
  edsl-context-fleet       connection;optional sessions sessionPersistence                           1 条
  edsl-context-{detail,delta}                                     connection sessions                 各 1 条
  edsl-context-facts       connection;optional sessions sessionProjections                           1 条
  edsl-context-history     connection;optional sessions sessionQuery                                 1 条
  edsl-context-commands    connection sessionQuery;optional sessionPersistence                       1 条
  edsl-context-heads       connection sessionQuery sessions sessionProjectionCache sessionProjections;
                           optional sessionPersistence                                               1 条
  edsl-context-{snapshot,overview}   同 heads 的五个依赖                                              各 1 条
  edsl-context-sweep       sessionProjectionCache storageDomain                                      行压缩
  edsl-context-backfill-runner  sessionQuery sessionProjectionCache sessionPersistence sessions       回填执行者
  edsl-context-prompt      systemPrompt                                                              2 段
```

起初按依赖把 18 个回调分成 7 组(最大的一组 9 条路由),撞名时同组一起回滚;真实宿主上的对照(见下)显出这比原插件粗,
之后改成每个回调一个子插件,与原插件的每回调一个 fiber 对齐。part 资源按序号取回调,并核对它的依赖就是程序写的那一组。

每个可选依赖写在实际读它的那一层:在假 ctx 上调用每条路由,看读取发生在 root 还是哪个子 fiber 的 ctx 上。读了却没声明的名字
读作缺席并记进诊断 `undeclared()`,测试把每条路由各调两次之后检查它为空;改成每路由一个子插件、可选依赖收窄到各自实际读的之后,
这一步查出外层在调用期还读 `sessionPersistence`(起初只调了一条路由,没查出来),已补上。

**端口表补的东西**(`hosts/dsh.json`、`runtime/dsh.js`、`ocaml/dsh.ml`):
- `connection` 加 put `{path, methods, fetch, requestBody?}` → `connection.fetch.register`(owned,重名抛错)。OCaml 版
  `connection` 的能力随之变成 put,只读的一面另起 `connection_view`(同 `tools_view`),whale、pet、windows-mcp 的读取改用它。
- `sessionProjections` put `{key, stateVersion, define, onHandle?}`。宿主的 `register` 有两处与别的登记不同:同一个 key 按引用
  计数共享(`stateVersion` 不同才抛错),所以不是冲突;它异步交出句柄,原插件把句柄交给自己的 gate(`gate.retain`,
  读 `handle.stateOf`)。于是:投影定义里全是载荷的闭包,做成 thunk `define`,端口在 put 时取出并核对 `key`、`stateVersion`
  与程序写的相同;句柄经载荷 `onHandle` 交回,兑现原插件 `register` 拿到的那个 promise(资源里记下的 deferred)。
  程序里看得见的是 key 与版本,业务闭包与句柄都只经载荷流动。
- `systemPrompt` put `{name, define}` → `systemPrompt.section(define())`,段名核对;段的次序由载荷用宿主的 `getSectionOrder` 算。
- `events` 的形状加可选的 `prepend`:原插件的 `agent/pre-step` 是 waterfall,要排在已有监听器之前(给消息补 id)。
  OCaml 版是另一个构造子 `D.prepended`(只有带标签参数时可选参数擦不掉)。
- 十个只读端口:`sessionQuery`、`sessionProjectionCache`、`sessionPersistence`、`storageDomain`、`appReady`、`settings`、
  `agentPresets`、`skills`、`workspaceRegistry`、`dshHomePath`。它们是端口,kSub 不管,所以外层不必为子插件重复声明。

**与原插件的差别**:
- 工具归因不运行。原插件替换 `tools` 服务实例上的 `register`、监听 `internal/get`,从调用栈与"谁刚读过 tools"推断工具属于
  哪个插件(审计 S3 ✗,还原是条件式的)。假 root 上 `tools` 读作缺席,包装不装;`contextHeaders` 里的工具来源只剩 MCP
  与内置的判断,别的插件登记的工具算作未知来源。这是审计的升级路径 (1)"接受归因缺失"。要找回它,得由宿主提供
  "工具所有者"查询,或把 `tools.register` 做成包装层的目标(LAYERS.md 第 2 节),那是宿主的设计。
- 调用期读的服务都是可选依赖,出现或消失时重载对应的 fiber。外层有 12 个,宿主启动期间它们若陆续出现,外层就要重载几次(没有在真实宿主上测),
  每次连十八个子插件一起;原插件不重载,读到什么算什么。
- 版本探测(审计 C2)照旧在 `apply` 里做。兜底分支(老宿主上只登记 3 个兜底投影就返回)与程序的清单不同,获取失败,
  而不是悄悄换一套登记。要把它变成看得见的分支,得把探测做成外部读取,世界由宿主给。

**测试**:`edsl/test/context.mjs`(真实 Cordis,宿主服务是桩,8 项,`check.sh` 在找得到原插件时跑):装上(15 条路由、3 个投影
且句柄交到原插件手里、2 段、6 个监听器);每条路由各调两次之后没有读作缺席的名字;归因不运行;业务照常(backfill 路由应答,`agent/pre-step`
排在宿主的监听器之前并补上 id);可选依赖出现时外层重载、旧处理器调用即抛错、投影引用计数仍是 1;卸载无残留(路由、投影、
段、监听器、计时器);再装;facts 被占时只有 facts 的子插件 FAILED,别的 14 条照常,connection 换实例后恢复。变异检查:端口丢掉 prepend、
丢掉 onHandle,都让测试失败。

**没有覆盖的**:
- root 资源的清理(缓存清扫、worker 池等)在桩宿主上看不出来:这些计时器与线程只在真实的会话流量下才建。把 root 的释放
  改成什么也不做,测试照样通过。
- 行压缩是不可中止的异步遍历(审计 R2 △),释放时停不下来,原插件同样。
- 浏览器半侧不在范围内,它请求的路由由改写应答。

**在真实宿主上**(`checker/real/run-context.sh`,dsh 0.2.2-rc.5;改写要原插件装着,它的条目由改写的补丁停用;驱动新增
`fetchRoutes`、`post`、`squatFetch`、`unsquatFetch`、`projections`,`post` 直接调用 Fetch 路由表里的 fetch,不经浏览器鉴权):

| 步骤 | 原插件 | 改写 |
|---|---|---|
| 装上 | 19 个 fiber ACTIVE;Fetch 路由 15;投影 3 个各引用 1;段 2;agent/pre-step ×1、session/event ×1、session/disposed ×3、session/created ×1;**internal/get ×1**;backfill、version 都 200 | 外层与十八个子插件 ACTIVE(有可选依赖的是外壳加内层);同,只是 internal/get ×0 |
| 停用 | 全部为 0,路由未登记;句柄数回到装上前 | 同 |
| `/facts` 被占时启用 | **全部 ACTIVE**,facts 由占位应答(418),其余 14 条照常:原插件的 `registerPostRoute` 吞掉撞名的异常,那条路由悄悄没了 | `edsl-context-facts` FAILED(`exact Fetch route "/api/dsh-context/facts" is already registered`),其余 14 条照常;外层与别的子插件照常。拆分之前(7 组)是 routes 组 FAILED、同组 9 条全部撤销 |
| 撤掉占位,重启 webServer | facts 仍未登记,fiber 仍全部 ACTIVE | facts 的子插件仍 FAILED(重启 webServer 没有换掉 connection 的实例,同一视图下失败不清除,ViewFail),facts 仍未登记,14 条照常 |
| 停用再启用 | 15 条,facts 回来 | 同 |
| 最后停用 | 无残留 | 同 |

两边在正常路径上的登记、监听器与进程句柄完全一样;撞名时两边少掉的也是同一条路由,每一步的路由条数相同(15、占位时 14+1、
撤掉占位后 14、重启插件后 15)。剩下的差别只有一处:原插件看起来一切正常,实际上少一条路由,在插件重启之前都不会回来;
改写把它变成看得见的失败,`edsl-context-facts` 停在 FAILED 并带着原因。两边都要重启插件才恢复。

### 10.27 改写 dsh-ops(2026-12-04)

`edsl/dsh/ops/` 是 dsh-ops 0.5.5 宿主半侧的改写。它是 6.4 表里"交集生命周期"的那个,审计结论不在模型内(S3:元层监听
`internal/dispatch`,5 处 `agent.ctx.plugin` 把子 fiber 挂进 agent 的上下文)。业务逻辑取自发布包的 `lib/`(253 个编译后的
JS 文件,没有依赖),原样、不改动;浏览器半侧不在范围内。

**原插件的结构。** 它离不开宿主的内部模块(经 `@deepseek-ai/dsh-scope` 读作用域链,经宿主的 `dsh-app-boot` 解析预设的补丁片段),
在桩上跑不出真实的形状,所以结构是在真实宿主上量出来的:驱动新增 `hooksOf`(一个条目的 fiber 子树在各事件上的监听器,
可按 fiber 列出)、`toolNames`(全局或某个 agent 作用域里可见的工具名)、`agentPreset`(选 agent 的预设、读它实际组合的预设)、
`diag`(读改写引擎的诊断)。默认配置、Linux 上:`apply` 是 async 的,root 上一个 effect、一次 `inject(['agentPresets'])`
(ops-ptc 预设,回调结束之后才异步登记),然后依次 `await host.plugin` 挂六个子插件(runtime-settings 与 minimal、standard、
ptc、ops-ptc、cordis 五个 consumer)。consumer 的 `apply` 同步加入模式表(发自己的事件 `dsh-ops/modes`)再 inject 回调,
共 11 个回调:

| 序号 | 所在 | 依赖 | 登记 |
|---|---|---|---|
| 0 | root | agentPresets | 预设 ops-ptc |
| 1 | runtime-settings | typert subprocess | 服务 `opsSettings`(浏览器半侧用)、typert 的描述 |
| 2–4、8–9 | minimal、standard ×2、cordis ×2 | tools systemPrompt sandboxPolicy subprocess | 6 个监听器(agent/created、agent/disposed、session/disposed、session/event ×2、system-prompt/assemble)、1 段 |
| 6–7 | ptc、ops-ptc | 同上 | 另加 system-prompt/change |
| 5、10 | standard、cordis | tools | agent/created、agent/disposed、session/event,元层 internal/dispatch |

每个 agent 的工具不在这些登记里:回调在 agent/created、换预设的会话事件与模式表变化时 reconcile,对覆盖到的 agent 调
`agent.ctx.plugin({inject:['tools']})`,在那个子 fiber 里登记工具(standard、cordis、minimal 的 agent 17 个 `ops_*`,
ops-ptc 与 ptc 的 18 个)。

**程序**(`racket/dsh.rkt` 的 `edsl-ops` 与十一个子插件,OCaml 版 `ocaml/dsh_plugins.ml`,同一张表写出,输出逐字相同):

```
edsl-ops   inject tools events;optional agentPresets sessionProjections;provide opsctx (私有)
  e <- resource root [服务, 清单]   运行原插件与六个子插件的 apply;效应当场运行,清理在释放时逆序运行;inject 回调记下
  provide opsctx {engine e}
  put events tools/change (prepend)  交给各回调记下的 internal/dispatch 函数
  spawn 十一个子插件
子插件 (#:local opsctx;第 i 个调用原插件的第 i 个 inject 回调,依赖与它相同,part 资源):
  edsl-ops-preset             agentPresets                                  put agentPresets {id, define}
  edsl-ops-settings           typert subprocess hostServices                put hostServices {name, define}、typert {package, face, define}
  edsl-ops-{minimal,standard,standard-discovery,cordis,cordis-discovery,ptc,ops-ptc}
                              tools systemPrompt sandboxPolicy subprocess events;optional agents (ptc 两个另加 ptcRuntime)
                                                                            put systemPrompt ×1、events ×6 或 ×7
  edsl-ops-{standard,cordis}-replace   tools events;optional agents        put events ×3
```

六个子插件没有依赖,与 root 同生同灭(原插件里它们只是挂 inject 的容器),所以 root 资源把它们一起跑掉,不再分层;
程序的层次是 root 与 11 个回调,与 dsh-context 相同。记下的清单(子插件名、inject 的次序与依赖、各回调的监听器、段、
provide、typert、dispatch 个数)与程序写的不同即获取失败。监听器按规范次序比较(按事件名排,同一事件保持登记次序)。

**端口表补的东西**:
- `agentPresets` 加 put `{id, define}` → `agentPresets.register`。宿主的 register 是异步的,原插件也是读完补丁片段才调用:
  `define` 交出定义的 promise(资源里的 deferred,原插件调 `register` 时兑现),端口核对 id 之后登记,撤销时调宿主交回的 release。
  OCaml 版 `agentPresets` 的能力随之变成 put,只读的一面另起 `agentPresets_view`(dsh-context 的读取改用它)。
- `typert`(put `{package, face, define}` → `typert.register`,owned;也能 read,交给原插件的假 ctx,它的 register 在那里被记下)。
- `hostServices`(环境端口,put `{name, define}` → `ctx.provide(name, define())`):给宿主的非 EDSL 依赖者提供 Cordis 服务。
  EDSL 自己的 `provide` 把值包成绑定,宿主的依赖者(这里是浏览器半侧的 `opsSettings` remote)读不懂,所以另开这个端口;
  名字不进键的检查,随撤销收回。
- `systemPrompt` 的段名核对放宽一点:段名是 `name`,或 `name` 加实例序号 `:n`。dsh-ops 的段按族编号
  (`ownership.sectionName`:一族里第 n 个登记的叫 `名字:n`,序号只增不减,宿主要求段名唯一),程序写族名。
- 十二个只读端口:`subprocess`、`sandboxPolicy`、`sandbox`、`ptcRuntime`、`shellEnv`、`fs`、`workingDirectory`、`approval`、
  `jobs`、`remote`、`pluginPackages`、`tuiPanels`(原插件在调用期读的服务;默认配置下用到的是前两个与 `ptcRuntime`)。

**与原插件的差别**:
- `dsh-ops/modes` 是原插件自己的事件,只在它内部收发(consumer 加入、退出模式表时发,各回调里的门听它重算),这里换成
  引擎里的一条总线,不经宿主。
- 元层监听 `internal/dispatch`(prepend + global,用 args 数组的同一性在两个监听者之间共享一次归因)换成外层一个公开的
  `tools/change` 监听器(prepend),把同一个 args 数组依次交给两个回调记下的函数,形状照旧是 `(type, name, args)`。这是审计
  升级路径 (1) 的前半。宿主 0.2.2 的 `tools/change` 不带载荷,归因本来就只靠插件自己的窗口(`withToolChange`)。
- 每个 agent 的子 fiber 仍是载荷:挂进别人的上下文还没有端口。也没有用带作用域的反应:attach 不只由 agent/created 触发
  (换预设、模式表变化、启用时已有的 agent 都会 attach),反应给不出它要的保证。它的生命由 part 兜住:part 释放时运行原插件
  的清理(`stopped`、逐个 detach、dispose 子 fiber)。这是 10.10 那个缺口("状态相关的贡献只能写成资源")的第二个例子。
- `ctx.root`:原插件拿它当二十来张模块级 WeakMap 的键,并与真实的 agent 上下文比较(`registrar.js` 的 `owner.root === ctx.root`),
  假 ctx 的 root 若是别的对象,状态会一分为二。所以引擎从声明了的 `tools` 服务上取真实的 Cordis 根(`tools.ctx.root`),外层
  因此依赖 `tools`。载荷由此拿得到根,这是能力上的一个口子,写在引擎的文件头里。
- consumer 的门在调用期从 consumer 自己的 ctx 读 `agentPresets`、`sessionProjections`(判断 agent 的预设),它们是外层的可选依赖;
  出现或消失时外层重载,连同十一个子插件。原插件不重载。第一次在真实宿主上跑时没有声明它们,门读到缺席,没有预设的 agent
  也拿到了工具、standard 的 agent 少了一半;诊断 `undeclared()` 报出这两个名字之后补上。
- 程序是默认配置下的图,Linux 与 Windows 各一张(10.28)。配置改了模式的开关会多出或少掉回调;这时清单不同,获取失败,
  而不是按旧清单登记。Windows 上的结构在原生 Windows 宿主上量过(`checker/real/run.ps1`,同一个 ops-life 场景):五个 consumer 各多一个提示段
  `dsh-ops:tool-bash:<模式>`(共 12 段),每个 agent 多一个 `ops_bash`(standard、cordis、minimal 18 个,ptc、ops-ptc 19 个);
  每个 consumer 多出三组 inject:工作区 ACL 准备(`workspace-preparation.js`,`[sandboxPolicy tools]`,听 `tools/execute`,
  两个 ptc 各两个)、任务等待的提示(`job-wait-guidance.js`,听 `tools/post-execute`)、会话 Bash(`session-shells.js`
  的 `mountSessionBash`,听 `session/event`、`agent/created`、`agent/disposed`)。会话 Bash 的回调里又并列地 inject
  `[sandbox]`、`[jobs]`、`[sandboxPolicy subprocess]`,是嵌套一层的 fiber;它挂到 agent 上的子 fiber 自己也 inject `[tools]`。
  隐藏 pwsh 的 `[tools]` 回调(听 `internal/dispatch`)五个 consumer 都有,Linux 上只有 standard、cordis 两个。停用后什么都不剩;
  段名被占时那个泄漏(失败 consumer 的 ownership 行留下,序号爬到 `:3`、`:4`)在 Windows 上一样复现。
  支持 Windows 要两样东西:程序按平台生成,回调里再 inject 的嵌套部件。两样都在 10.28 里补上了。

**测试**:真实的 dsh-ops 在桩上跑不起来,`edsl/test/ops.mjs`(真实 Cordis,宿主服务是桩,9 项,进了 `check.sh`)用的"原插件"
是 `test/fixtures/ops-shape.mjs`(10.53 起是目录 `test/fixtures/ops-shape/`):与 dsh-ops 0.5.5 同形(同样的六个子插件、11 个回调与依赖、监听器、族名加序号的段、provide、
typert、异步的预设、`agent.ctx.plugin`、按 `ctx.root` 分的模块状态),所以它检查的是程序与引擎,与真实插件的对照在真实宿主上。
各项:装上;读到的服务都声明了、没有越出的登记(诊断 `undeclared()`、`stray()` 为空);一个 consumer 发 `dsh-ops/modes` 时
九个门都收到,宿主上没有这个事件的监听器;`tools/change` 把同一个 args 数组交给两个回调;agent 出现即挂九个子 fiber,
结束即撤;`sandboxPolicy` 换实例只重载依赖它的七个子插件,已有的 agent 重新挂上;卸载无残留(段、监听器、服务、typert、预设、
agent 上的子 fiber);再装;段族被占时只有那个子插件 FAILED,`systemPrompt` 换实例后恢复。变异检查:part 的释放不运行清理、
`toolChange` 给每个回调一个新数组,都让测试失败。

**在真实宿主上**(`checker/real/run-ops.sh life`,dsh 0.2.2-rc.5,场景由 `make-ops-life.mjs` 生成,两边只差条目 id;
改写要原插件装着,它的条目由改写的补丁停用。五个 agent 分别选 standard、ops-ptc、cordis、minimal、ptc 预设):

| 步骤 | 原插件 | 改写 |
|---|---|---|
| 装上 | 7 段;session/event ×16、session/disposed ×7、agent/created ×9、agent/disposed ×9、system-prompt/assemble ×7、system-prompt/change ×2;**internal/dispatch ×2**;dsh-ops/modes ×9 | 同样的 7 段(次序不同)与同样的监听器数;tools/change ×1,没有 internal/dispatch,dsh-ops/modes 不经宿主 |
| 五个 agent | 各自的 `ops_*`:standard、cordis、minimal 17 个,ops-ptc、ptc 18 个 | 逐个相同 |
| 停用 | 监听器、段、agent 上的 `ops_*` 都为 0;进程句柄同装上前 | 同 |
| 再启用,新建 a6 | 已有的 agent 与 a6 都重新有了 `ops_*` | 同 |
| 段名 `mode-ptc` 被占时启用 | ptc 那个回调的 fiber 失败(它的监听器撤了,少一组);**ptc 预设的 a5 仍有 18 个 `ops_*`** | ptc 的子插件 FAILED,监听器同样少一组;**a5 没有 `ops_*`** |
| 撤掉占位 | a5 仍有 18 个;段里少 `mode-ptc` | a5 仍没有;同样少 `mode-ptc`(ViewFail:视图没变,失败不清除) |
| 停用再启用 | 恢复;ptc 两段叫 **`mode-ptc:3`、`mode-ptc:4`** | 恢复;两段叫 `mode-ptc`、`mode-ptc:2` |
| 最后停用 | 无残留 | 同 |

正常路径上两边每个 agent 的工具逐个相同,监听器数相同。差别出在段名被占的那一步,而且是原插件的泄漏:`publication/ptc.js`
里提示段的 effect(第 374 行)在注册清理的 effect(第 375 行)之前,段抛错时清理还没登记,回调的 fiber 失败了,它在共享的
ownership 表里的那一行(`ownScopes` 加的)却留下了。之后别的 consumer 通知这张表时,死掉的那一行照样 attach agent,所以
FAILED 的 consumer 还在给 a5 发布工具,而且没有监听器再维护它们(agent 换预设、结束时没有人 detach)。序号 `:3`、`:4` 也是
这一行留下的痕迹:族里一直有行,计数不归零。改写里段是程序在回调完成之后 put 的,回调先把清理登记完;put 失败时 part 释放,
原插件的清理照常运行,ownership 的行撤掉,a5 的工具一并收回,计数归零。审计记的故障注入见证(`ops-section`)只看了段,
这次看到了它对 agent 的后果。

**这次改写说明了什么。**
- 把子插件挂进别人的上下文仍没有端口;靠资源兜住可以做到不泄漏,但内容(哪些 agent、何时 attach)全在载荷里。
  要放进语言,需要"随外部状态变化的贡献"(10.10),至少是"对某个作用域的实例集合,按谓词维持一个子 fiber"。
- 元层监听可以换成公开事件,只要宿主的公开事件够用;这里够,因为宿主的 `tools/change` 本来就不带载荷。
- 程序是一张静态的图,原插件的结构却随平台与配置变;改写只能覆盖一种,其余在获取时拒绝。
- 引擎要借真实的 Cordis 根给原插件当 WeakMap 的键,这是改写第一次需要越过声明的依赖拿到宿主对象(只当身份用)。

### 10.28 嵌套部件与平台参数(2026-12-04)

10.27 的改写只覆盖默认配置在 Linux 上的那一张图。原生 Windows 宿主上量出来的结构(`checker/real/run.ps1`)多出两样
现在表达不了的东西:回调里再 inject(会话 Bash 的 `[tools]` 回调里并列地 inject `[sandbox]`、`[jobs]`、
`[sandboxPolicy subprocess]`),以及随平台变的图(Bash 一组只在 Windows 上挂)。两件事分开做,先嵌套,再平台。

**嵌套部件。** 语言里已经能写:部件可以私有地 `provide` 自己的句柄,再 `spawn` 孙插件,孙插件把它写进 `#:local`、
把嵌套的依赖写进 `#:inject`。孙插件是部件的子 fiber,只在部件活着且自己的依赖在场时运行,正是原插件里嵌套 fiber
的生命期(外层回调的依赖与内层依赖的交集)。缺的是引擎:回调里的 `inject` 现在被追加到 root 的全局清单上,之后
没有人运行它,也没有人核对它。改成:

- 每个节点(root 或部件)有自己的 inject 清单;回调运行期间的 `inject` 记在这个回调的节点上,回调结束之后的
  inject 记进诊断 `stray()`。
- 部件的资源多一个参数:父资源。父是 root 时取 root 的清单,父是部件时取那个部件的清单;序号在父的清单里计。
  部件的 `want` 多一项 `injects`,记下的嵌套 inject 的依赖要与它逐项相同,否则获取失败,同 root。
- 嵌套部件的清理在它自己的释放里运行;父部件释放之前,孙插件先卸载(子 fiber 先于父),次序由运行时保证,
  引擎不用管。

挂进别人上下文的那一层(`agent.ctx.plugin` 建的子 fiber 里的 `inject(['tools'])`)仍是载荷,不在此列:它的父
不是本插件的 fiber。

**平台参数。** 平台在进程启动时就定了,整个生命期不变,所以不进演算,放在生成那一层:程序是"给定平台,产出一张图"。

- Racket 版加语句 `(platform-case [(win32) s ...] ... [else s ...])`。选择在解释运行时做(生成器把平台设好再跑三个解释),
  输出里没有分支节点:每张图仍是静态的,分析、两版逐字比较照旧逐张做。
- 生成器多一个平台参数:`racket gen.rkt dsh.rkt win32` 写出 `out/racket/dsh.win32.{ast,analysis,js}`;
  不给平台时是 `linux`,输出文件名不变。
- 加载时按 `process.platform` 选对应的那份;没有生成过的平台(例如 darwin,没量过)加载失败,而不是套用别的平台的图。
- 引擎本来就按程序的清单核对原插件实际做的事,图选错了也会在获取时失败;选择只是让失败更早、更明白。

不在这里解决的:运行期会改的配置(模式开关)。它改了要重载,属于重载的粒度,不能当生成参数(那等于整体重载)。
原插件在 apply 时探测的环境事实(pwsh7 伴侣插件装没装)介于两者之间,先当配置看,出现了再说。

**实现。**

- 语言:Racket 版多了 `platform-case` 与 `define-plugin` 的 `#:platform (平台 ...)`(插件只在列出的平台上生成),
  平台名只能是 linux、win32、darwin;没有匹配的子句也没有 else 时生成失败。OCaml 版没有新语法:平台是宿主层面的
  常量 `Sym.platform`(不是 value),插件用普通的 OCaml 条件选语句、选进 `plugins` 的插件,同样只有选中的进入输出。
- 链接期:spawn 了这个平台上没有生成的插件是错误(`spawn X of P: not generated for this platform`),两版逐行相同。
  反例 `bad/platform-name.rkt`(展开期)、`bad/platform-absent.rkt`(链接期,OCaml 版 `Negative.Platform_absent`)、
  `bad/platform-none.rkt`(生成失败)进了 `check.sh`。
- 引擎:每个部件有自己的 inject 清单;部件按"所在子插件、依赖、第几个"认领回调,不再按全局序号(Windows 上序号整体
  错位,同一个部件在两个平台上应该写成同一个)。替换官方工具的 `[tools]` 回调在 Linux 上是该 consumer 的第 0 个 `[tools]`,
  在 Windows 上是第 1 个(第 0 个是会话 Bash),这一处在程序里写成 `platform-case`。核对失败时,报错带上记下的全部清单,
  换版本或平台时照它改程序;量 Windows 结构就是这样做的。
- 程序:Linux 11 个部件,Windows 46 个(多出每个 consumer 的工作区准备、会话 Bash 与它的三个嵌套部件、Bash 提示,
  ptc 的第二个工作区准备,三个只在 Windows 上替换官方工具的部件)。会话 Bash 在调用期读 `sandboxPolicy`、`sandbox`、
  `subprocess`,第一次在 Windows 宿主上跑时没声明,`ops_bash` 没发布,诊断 `undeclared()` 报出名字之后补成可选依赖。
  加载时 `edsl/dsh/ops/index.mjs` 按 `process.platform` 选 `dsh.js` 或 `dsh.win32.js`。

**对照。** 原生 Windows 宿主上(`checker/real/run.ps1`,同一个 ops-life 场景)原插件与改写:每个 agent 的工具逐个相同
(18 或 19 个,含 `ops_bash`);各事件的监听器数相同(模式表的总线、元层 `internal/dispatch` 换成 `tools/change` 的差别同
Linux);12 个提示段相同;停用后什么都不剩;诊断为空。段名被占时原插件的 a5 仍有 19 个工具(泄漏),改写的 a5 只剩
`ops_bash`(独立的会话 Bash 部件照常,失败的 ptc 部件看得见地缺席),与 Linux 上的结论一致。Linux 宿主上重跑,结果与
10.27 相同。

**测试**:`edsl/test/ops-win.mjs`(4 项,进了 `check.sh`)在真实 Cordis 上装 Windows 图,"原插件"是
`test/fixtures/ops-shape/` 的 Windows 形状(`OPS_SHAPE=win32`)。各项:46 个部件 ACTIVE、12 个段、十五个嵌套回调都在
运行;读到的服务都声明了;`jobs` 换实例只有五个 `[jobs]` 嵌套部件重载,外层的会话 Bash 与别的部件不动;卸载时嵌套部件
先于外层清理,无残留。两个测试共用的桩宿主抽到 `test/fixtures/ops-host.mjs`。

**程序由数据生成。**(2026-12-08 起不再生成:Racket 版改用插件模板写,OCaml 版本来就是函数加数据,两个生成器退役并删去,
见 10.50 的第 3 步。下面是当时的做法。)两个改写的部件几乎一样,只差依赖、登记的东西与平台:dsh-context 18 个,dsh-ops 在 Windows 上 46 个,
两版前端各写一遍。这些程序由 `edsl/dsh/context/gen-program.rkt` 与 `edsl/dsh/ops/gen-program.rkt` 生成,数据是量出来的
结构(每个部件的所在子插件、依赖、第几个、可选依赖、登记的事件与段、平台,外层的 inject 清单),写成 S 表达式。生成的
段落在 `racket/dsh.rkt` 与 `ocaml/dsh_plugins.ml` 里用整行的标记圈出,标记之间整段属于生成器(共用部分在
`edsl/dsh/gen-region.rkt`)。换版本或平台时,照引擎核对失败时报出的清单改数据,再运行生成器。`check.sh` 先跑两个生成器的
`--check`,段落与数据不符(被手改过)即失败。这些生成器起初是一次性的 Python 脚本,改成 Racket 之后进了仓库,重新生成的
两段与原来逐字相同(只修了一处过时的注释),`out/` 下的输出没有变化。两版输出逐字相同查的是两个前端的解释一致;数据
记得对不对,要靠引擎的核对清单与真实宿主上的对照。

### 10.29 Cordis 一侧的交集对拍(2026-12-04)

10.9 的带作用域的反应原来只有 rt.js 对拍(`Intersect.v`),Cordis 一侧的 difftest 没有带载荷的事件。现在有了:
`DIFFTEST_LIB=intersect sh difftest/run.sh` 用 edsl 写法,组件库取 rt.js 对拍的那套(`difftest/cordis/gen-intersect.mjs`,
滤掉会撞上已知差异 c 的插入冲突),脚本里多一种动作 `emit`;适配层在 Cordis 上跑,`internal/plugin` 认出反应子 fiber,
记成事件 `react <父> 0 <事件> <组件>`。`Extract.v` 多抽取了 `Intersect` 的程序与 `lvreact`(`vstep` 上的 `OReact`),
`calc/replay.ml` 逐个事件核对,反应在演算里不可走就报分歧。

结果:长度 3 的 2 599 个用例(其中 312 次 I-React)、长度 4 的 39 637 个全部一致。变异检查:反应子 fiber 不依赖作用域
实例的条目键时 270 处分歧。

对拍先查出适配层的一个真 bug:fiber 还在加载时,`ctx.on` 已经挂上,事件来了就起反应子 fiber;演算的 `O-React` 只从 Active
的 fiber 出发。修法是加载完成之前处理器直接返回(`runtime/cordis.js` 的 `loaded`)。

### 10.30 source map 与作者的话(2026-12-04)

Racket 前端知道每条语句在源码里的位置,所以它生成的 JS 带 source map(v3,`out/racket/*.js.map`,JS 末尾一行
`sourceMappingURL`):`stmts` 给每条语句的生成行记下 `define-plugin` 里的位置,前端自己重建的语句(位置在 `lang.rkt` 里)
不记。插件对象的头指向 `define-plugin`。`node --enable-source-maps` 下,载荷里抛出的错误的栈指回 EDSL 源码:
`test/sourcemap.js` 查每个映射行的语句种类与源码一致、每个指令行都有映射,并查一个具体的栈帧(`examples.rkt:34`,
pet 的配置缺席时)。两版输出的比较去掉这一行;OCaml 版不生成 source map(它的位置是 OCaml 源码,签名里没有)。

分析报告(`.analysis`)原来是给 check.sh 比较用的行,作者看不懂。`racket/explain.rkt` 把它写成作者的话,带
`文件:行`(`define-plugin` 的位置):

```
bad/early.rkt:3: 错误: 插件 early 在提供 api 之前就读写了它: 自己提供的键要先 provide 再用, 否则这一步找不到 api, 加载失败.
```

覆盖分析的全部种类(provide 之前使用、未声明的键、反应里 provide、缺 provide 或重复 provide、环、私有依赖没有祖先、
spawn 这个平台上没有的插件、kSub、导出名多个提供者与并列、公开贡献的冲突与不确定的优先级)。`gen.rkt` 写出 `.report`,
分析失败时把错误行打到 stderr。check.sh 查两件事:OCaml 版的 `.analysis` 经 `explain.rkt` 得到的报告与 Racket 版去掉位置
之后逐字相同;六个分析期的反例都以"`文件:行: 错误: `"报出(platform-none 在解释运行时就失败,不经分析)。

### 10.31 SES:harden 交出的参数,npm 包按策略(2026-12-04)

10.24 没有做的两步(docs/research/isolation.md 课题 2 第 3、5 步)。

**harden 交给闭包载荷构造的参数。** 参数来自程序:字面量、F 里的值、事件载荷、原语的资源。`EDSL_SES=1` 时 rt.js
把它们 harden 之后再交出,于是一个载荷改不了别的载荷也拿到的对象,包括函数对象上的属性。范围是运行时自己的对象图:
原型是 `null` 或已被 lockdown 冻结的对象与函数,传递地冻结。两类不碰:
- 原型没有冻结的对象是宿主或 Node 的(子进程的流、宿主插件的事件载荷)。冻结它们会连带冻结 Node 的原型
  (`Writable.prototype`),宿主自己就坏了。这是剩下的口子,由这些对象自己的接口兜着;
- 资源模块给出的资源(逃生口自己的有状态对象,如 pet 的 engine)原样交出。冻结它等于冻结逃生口的内部状态,载荷义务
  5.2 管它。句柄记下获取它的模块,原语的资源照样 harden。

反例 `test/ses/payload/mutate.js`:给参数、嵌套对象、函数加属性,改原型,往数组里 push,都抛 TypeError;拿到的流
仍可写,Node 的流原型没有被冻结。

**npm 包按策略。** LavaMoat 的做法缩到最小:`EDSL_SES_POLICY` 指向一个 JSON,

```json
{ "paths": [解析包的额外目录], "packages": { "包名": { "builtins": [...], "globals": [...] } } }
```

每个包在自己的 Compartment 里求值,全局只有 `console` 与它的 `globals`(给宿主的那个对象本身,如 `Buffer`,要保持
`instanceof`);`require` 只给它的 `builtins`、自己包里的相对路径(走出包即拒绝)和同样列在策略里的包;原生扩展(`.node`)
一律拒绝,包常在 `try` 里试着加载它,拒绝就退回纯 JS 的实现。包拿到的内建模块是模块本身而不是浅包装:浅包装装不下
`class extends require("events")`。代价是包能改那个内建模块对象与它没冻结的原型(`EventEmitter.prototype`),授予即信任,
策略是作者的决定。闭包载荷自己的纪律不变(lint 的效应模块表),不在策略里的包照旧拒绝。

拿 dsh-remote 的依赖试(`test/ses/npm.js`,`test/ses/npm/policy.json`;依赖目录不在时跳过):tweetnacl(要 `crypto`)、asn1(经
safer-buffer 要 `buffer`、`assert`)、ssh2(15 个内建模块,`Buffer`、`process`、计时器与 `WebAssembly` 几个全局;原生的
`sshcrypto.node` 与 cpu-features 被拒,退回纯 JS)都在各自的 Compartment 里加载并工作:nacl 算哈希、取随机数,asn1 编解码,
ssh2 生成 ed25519 密钥。策略缺一项就以"`package ssh2 may not require "dns"`"这样的错误停下,补了两轮。没列的包
(cpu-features)与走出包的相对路径都被拒。

SES 试验全量重跑:lockdown 一列仍全部通过;Compartment 一列仍是 10.24 的那 11 条失败,没有新增(pet 起初因 engine 被冻结
失败一次,即上面资源模块的那一条)。

### 10.32 键卫生 × 外部读取的对拍(2026-12-04)

`keys/theories/KeysAsync.v` 说展开与提升可交换(`ka_tables`),组合的步就是展开之后那张核心表上键的步(`ka_step`),
所以 rt.js 的这个组合不必另外抽取:`ExtractKeys.v` 多抽取了扩展程序与 `kunfold`,replay 先按用例的世界展开每个组件体,
再建键的组件表(difftest/README.md "键卫生 × 外部读取")。组件库 10 个组件,覆盖导出者的出现由世界决定、按回答登记
不同东西、私有名由世界决定、按回答 spawn 继承选择的子 fiber、读取在中途;三种世界。长度 3 的 82 752 次、长度 4 的
1 399 200 次运行全部一致;rt 不看回答、总走回答 0 的分支时 34 534 次分歧。世界不拒绝:拒绝即失败,`Scoped.v` 没有与
errors/ 合起来,外部拒绝已由 `RT_LIB=ext` 在核心上对拍。

### 10.33 带谓词的贡献(2026-12-04)

6.2 第 3 条与 11 节第 2 条。"有 `ls` 才起别名"原来由 view 解释贡献里的 `when` 字段(10.1 的示例),view 由服务作者写,
插件要新的条件时服务未必支持。现在条件进了贡献键的推导函数,不另开机制。

**语义。** 守卫是值的一部分(同 `prio`),是同一个键上名字出现与否的纯谓词:

```
when ::= true | "名字" | { has: 名字, public?: 布尔 } | { not: g } | { all: [g...] } | { any: [g...] }
```

`has x` 对贡献者的标记求值:公开名看全部生效的贡献,私有名只看本标记的。表是 `resolve ∘ effective`:先求生效的贡献,
再照旧解析、排链。

**否定:分层,在存活多重集上现算。** 只允许正条件不够用:"没有 exa 时 ls 用 plain"是常见的写法,同名的默认值可以靠
优先级,跨名字的不行。分层照 Datalog:节点是(名字,私有名时的标记),一份贡献依赖守卫里的各个原子,奇数个 `not` 之下
是负边。秩 `r(n)` 是 n 处各原子 `r(m) + (负 ? 1 : 0)` 的最大值,封顶 N(节点数加一),从 0 迭代到不动点;到顶的节点
在经过负边的环上或依赖这样的环,是坏的:它的贡献都不生效,读它得 `unstratified`。这是值,与 `conflict` 同类,不让任何
fiber 失败(`Contribute` 从不失败的性质保住了)。好的节点按秩逐层求最小不动点,同层只有正依赖,负依赖指向已定的低层。

**证明**(`theories/Services/ContribGuard.v`,不依赖任何公理,CONTRIB.md 第 4 节的表):推导对置换不变;守卫都是
`true` 时就是原来的推导;只有正条件时没有坏节点、结果是最小不动点、对多重集单调(多一份贡献不会让别的失效);好节点上
生效当且仅当守卫成立;有分层函数时没有坏节点;互相否定的一对有两个不动点、没有最小的,所以坏节点是必要的;读取换成
`gresolve` 的服务满足合流与恢复层的服务假设,汇总定理照旧适用。迭代的燃料(秩 N²+1 步、层内 |s|+1 步)够用,且提前在
不动点停下结果相同,所以 rt.js 迭代到不变即可。

**实现与对拍。** `rt.js` 的 `effective` 照同一个算法,`resolveContrib`、`chainContrib` 在生效的贡献上算,适配层共用;
`checkContribution` 检查守卫的形状。`test/contrib.js` 多 6 项:正条件随 ls 生效与失效、正条件的链(最小不动点)、
分层的否定(exa 出现前后 ls 换值)、经过否定的环是 unstratified 且依赖它的也是、私有名的守卫看本标记、与次序和调度
无关。`CONTRIB_GUARDS=1 sh difftest/contrib/run.sh` 对照抽取的 `cgresolve`、`cgparties`、`cgchain`:720 000 次查询全部
一致(其中 9 874 次 unstratified),变异(负边不加一)15 536 处不一致。

没有做的:~~分析器还不看守卫~~(10.51 已做:链接期报出经过否定的环);~~`GContrib` 的键卫生一层~~(已做,`Ext/GHygiene.v`,
CONTRIB.md 第 4 节:私有贡献的守卫只提私有名时,私有读与别的标记的贡献可交换);~~分析器还不检查这个条件~~(10.52 已做)。

### 10.34 按实例集合挂子 fiber(2026-12-04)

10.27 记下的缺口:dsh-ops 把子插件挂进每个 agent 的上下文(`agent.ctx.plugin`),内容全在载荷里。要放进语言,至少要
"对某个作用域的实例集合,按谓词维持一个子 fiber"。

**语义。** `each s h`:作用域 `s` 的每个实例 `i` 一个成员,程序是 `h i`,与 `on` 的作用域子 fiber 一样依赖条目键
`s#i`,put 到作用域端口的落在那个条目上。演算里它就是 `Intersect.v` 的组件族 `i ↦ h i` 全体装上:实例不在的成员依赖
缺席,停在 Inactive,看不见。运行时只在实例出现时把成员实化出来,与全体装上不可区分;成员之后一直留着,实例再出现时
重新加载。与 `on` 的区别是按电平而不是按边沿:插件之后才装、`agent/created` 早已发过的实例也有成员(dsh-ops 的"再启用,
已有的 agent 也重新有了 `ops_*`"不再靠载荷)。

**谓词。** 不另开机制,写在成员的程序里:成员读条目键的冻结值,条件不满足就什么也不做(Active,没有贡献)。实例的
数据变了是条目键重新提供,成员随之重新加载,重新判断。所以"按谓词维持"仍由 `target` 驱动,合流与恢复照旧。

**实现。**
- `rt.js`:指令 `I.each({ name, ports }, h)`。Active 的 fiber 每步检查它的 `each`:导出名 `s#i` 有可见提供者而还没有成员的,
  实化一个(一步一个,日志 `each s#i#<id>`)。`instances(s)` 列出现有实例。
- 语言:Racket `(each s (x) body ...)`,OCaml `each_scoped s (fun x here -> ...) rest`,作用域与端口的检查同 `on #:scope`;
  两版的 AST、分析、JS 逐字相同。`racket/dsh.rkt` 的 `edsl-dsh-each` 是 gate 的按电平版本。
- `test/each.js`:先装的 agent 也有成员;只有 ptc 模式的 agent 拿到工具;三种安装次序、50 个随机调度终态相同;
  实例的数据变了成员按新模式挂或不挂;实例结束工具撤销、同名实例再出现同一个成员重新加载;插件结束全部撤销。

演算里的检验见 10.37(`Ext/Each.v`)。没有做的:~~语言里成员读不到实例条目的冻结值(条目键是运行时才知道的名字,声明表里没有它),谓词目前只能在手写程序
或载荷里写~~(已有 `entry`,10.49);~~适配层不支持 `each`~~(已支持,10.44);~~dsh-ops 的改写还没有换过来~~(覆盖已换,10.49)。

### 10.35 运行期会改的配置(2026-12-04)

11 节第 7 条。平台在进程启动时就定了,是生成参数(10.28);模式开关在运行期会变,不能当生成参数,那等于整体重载。

**配置是外部世界的一部分。** 读配置是外部读取(`EExt`,10.20),改了配置就是换了世界;`Async.v` 的合流说的是同一个
世界下的执行,重新读世界是编排者替换组件的事。所以不需要新的演算,要定的是重载的粒度:

- 粒度是键。每个独立变化的开关由一个组件读、提供一个键;随开关变的结构(多出或少掉的子插件)放进只依赖那个键的
  包装里,包装按读到的值 spawn。一个开关变了,只有读它的组件与依赖它所提供的键的子树重载。
- `Manager.reconfigure(names?)` 把记住的每个回答重新问一遍,回答变了的组件才 `forgetWorld` 并 restart(失败停着的,比如
  原来的回答是拒绝,清掉失败按新世界重来);回答没变的不动,它重载了也得到同一个状态(在重命名意义下)。返回重载了
  的组件名。
- `test/config.js`:三个模式开关;改一个开关只有那个模式的 fiber 走了步,别的模式的贡献连令牌都没变;回答没变时
  一步也不走;关掉即撤下,原来拒绝的项有了回答即重来;同一串变化在 50 个随机调度下终态相同。

没有做的:~~适配层只有 `forgetWorld`,没有 `reconfigure`~~(已有,10.44);dsh-ops 的改写仍是默认配置下的
一张图,开关还没有拆成键(后已按模式开关拆开,10.53)。原插件在 apply 时探测的环境事实(pwsh7 伴侣插件装没装)照 10.28 先当配置看。

### 10.36 键卫生组合的尾巴(2026-12-04)

keys/DESIGN.md 第 7 节。安全性、对键的保守性与沿执行的不变式之前已证,rt.js 已与 `kostep`、`kistep` 逐步对拍。

- **终止与进展。** 键 × 外部读取的终止、进展与合流,键 × 交集的终止与进展已证(`KeysAsyncLive.v`、`KeysIntersectLive.v`;交集的合流本来就不覆盖)。这次补上键 ×
  可选(`KeysOptionalLive.v`,不依赖任何公理):`kotermination_reachable`、`koquiet_settled_reachable`,前提是可选名不同时是
  必需名(`OptNotReq`)、秩沿提供与依赖与 spawn 递增(`OAbove`),静止即落定还要父插件声明子插件的必需导出名(`OSub`)。三者
  同时组合(`KeysTripleLive.v`,只用 `functional_extensionality_dep`):`kttermination_reachable`、`ktquiet_settled_reachable`。
- **没有做的:** 键 × 可选与三者组合的合流。`ScopedConf` 的论证让每个 fiber 的基不变,`orecomp` 却改在场的那一部分,两个终态
  的在场集要在秩的归纳里证相等,是与 `ScopedConf` 同量级的改写。可选一侧的保守性同样没有做。(两者后来都已证,见 13.3、13.6。)
- **适配层一侧。** `test/keys.mjs` 多两项,同一串事件在 rt.js 与适配层上走,每步之后的观察相同:可选依赖 × 键卫生(父子 fiber
  读到同一个胜出者,更好的出现即改读,并列读作缺席而不停住),带作用域的反应 × 键卫生(反应子 fiber 自己选作用域实例,
  更好的实例出现限制即改登记,并列时不登记)。适配层原有的选择器与别名 fiber 已经给出这两种组合,没有改代码。
- **键 × 外部读取的 rt.js 对拍** 见 10.32。

### 10.37 语言特性在演算里的检验(2026-12-05)

原型里有三样东西只在 rt.js 与适配层上测过,演算没有说过它们。

- **按实例集合挂子 fiber(10.34)。** `Ext/Each.v`(不依赖任何公理)。`each` 的一步 `EEach n i e` 就是 `Intersect.v` 的
  `IReact n i e`,只是多一个守卫 `EGuard`:实例的条目键 `ent e` 有可见的提供者,且 `n` 还没有 `e` 的成员。所以带 `each`
  的执行都是 `Intersect.v` 的执行(`ereach_ireach`),安全、包含、终止、不死锁原样成立(`ewf_reachable`、`einv_reachable`、
  `equiet_settled`)。守卫给出的是电平(`each_level`):静止且没有 `each` 步可走时,每个带处理器族 `h` 的 Active fiber,
  对每个条目可见的实例 `e` 都有一个成员子 fiber `h e`,而且它已落定(target 有定义时恰好 Active)。这正是"全族装上"
  在这样的状态下给出的,10.34 的读法因此成立。成员不提供键(`NoProv`,语言本来就拒绝反应里的 `provide`),所以实化
  成员不会冲突(`no_conflict`);守卫不会造第二个成员(`each_once`)。
- **资源句柄经私有键交给子 fiber。** 改写 dsh-context、dsh-ops、dsh-token-diet 都用这个模式:外层获取资源,把句柄
  `provide` 到私有键上,子 fiber 声明这个键并在载荷里用句柄。运行时在资源释放时作废句柄,所以要保证有 fiber 还在解析
  这个提供时,提供者不会释放提供之前获取的东西。`errors/theories/HandleScope.v`(不依赖任何公理)在核心演算上证了它:
  一步对一个 fiber 的累加器只有三种改法,不变、压一项、弹掉栈顶,被弹掉的 `UProv k p` 一定没人依赖(`acc_move`);
  所以只要别的已装上的 fiber 还解析 `p`,累加器里 `UProv k p` 之下的部分(提供之前获取的一切)一步不变(`below_kept`),
  沿整段执行也不变(`below_kept_run`),其中的资源项保持 `Live`(`handle_live`,用 `Resource.v` 的 `Live`)。视图把 `k`
  解析到 `p` 的已装上 fiber 就是这样的 fiber(`dependent_relies`),所以声明了这个键的子 fiber 在它装上的整段时间里
  句柄都有效(`child_keeps_handle`)。这是核心演算的定理,不是扩展:LIFO 撤销加上 `held` 的守卫已经保证了它。
- **put 到可选键要在判断它在场的分支里。** 新加的语言特性,改写 dsh-token-diet 时需要(connection 在场时登记 RPC 通道)。
  演算里已有:`Ext/Optional.v` 的程序按可选键的在场集合选(`xbody T`),在场的可选键进视图,才可以操作。两版前端的
  分析器照这一条检查:`read?` 读到的值经 `present?` 判断后,then 分支里这个键算在场;在场之外 put 到可选键报
  "put to optional key … outside a presence test"(作者的话见 `racket/explain.rkt`),别的未声明的键照旧报 undeclared。
  反例 `racket/bad/opt-put.rkt` 与 OCaml 的 `Negative.Opt_put` 两版都拒绝(`check.sh`)。OCaml 版的写法是
  `put_port_opt port v`,读用 `read_port_opt`;分析器的路径多一种事件 `present`,不计入 maxlen。

### 10.38 dsh-token-diet 的改写(2026-12-05)

dsh-token-diet 0.1.0:一个会话用量与预算插件。apply 在根上建四个服务(用量索引、价格、汇率、预算),一个异步初始化的
`ctx.effect`,三个监听器(`session/event`、`session/created`、`agent/pre-step`,最后一个是预算守卫),一个 RPC 载体,一个
`ctx.inject(['connection'])` 在 connection 到来时重装载体。审计的问题:晚到的 `sessionPersistence` 永远不扫描(C2);connection
消失后留着指向它的 disposer(R2(1));webServer 重启后 `/token-diet` 就没了(FINDINGS)。

**结构。** 宿主半侧,业务逻辑原样取自发布包,与 10.26、10.27 一样在只记录的假 ctx 上跑原插件的 apply:

- 外层 `edsl-token-diet`:注入 `events`,可选 `sessionPersistence`、`agents`;资源 `dsh/diet/root.cjs` 跑 apply,核对记下的
  监听器与 inject 回调与程序声明的清单逐项相同;把资源句柄提供到私有键 `diet`(10.37 第二条);经 `events` 端口登记三个
  监听器;spawn 载体。可选依赖出现或消失,外层重载,索引按新的服务重建(C2 修掉)。
- 载体 `edsl-token-diet-carrier`:私有依赖 `diet`,注入 `webServer`,可选 `connection`。connection 在场时(10.37 第三条)
  资源 `dsh/diet/carrier.cjs` 调原插件记下的 inject 回调,核对它登记的是 RPC 通道 `/token-diet`,程序经 connection 端口的
  `{channel, handler}` 形状登记;不在场时核对它退到了 webServer 的 prefix 路由,经 webServer 端口登记。connection 出现、
  消失、webServer 换实例,都只有载体重载(R2(1) 与 webServer 重启丢通道修掉)。

载体必须是一个 fiber 而不是两个(一个 RPC、一个路由):宿主的 RPC 通道也是同一个 webServer 上的 prefix 路由,两个 fiber
会在 connection 出现的那一刻争同一个路径;一个 fiber 先撤路由再登记通道。通道与守卫共享原插件的同一个预算服务(RPC 的
"放行"要兑现守卫挂起的等待),所以 apply 只跑一次,载体从外层的资源里取处理器。

**宿主端口。** `hosts/dsh.json` 的 connection 多一种 put 形状 `{channel, handler}`,`runtime/dsh.js` 转给
`connection.rpc.handle`。在真实宿主上它对第三方调用者一律抛错(它经 connection 服务自己的 ctx 解析 `webServer`,
checker/FINDINGS.md):原插件就是因此退到了自己的路由,四个用 `rpc.handle` 的插件都受影响。端口在这条错误上改调同一个
服务的 `register(调用者的 ctx, …)`,`rpc.handle` 本来就转给它。

**测试。** `test/diet.mjs`(真实的 Cordis,宿主服务是桩,通道与路由共用一张 prefix 表,8 项):没有 connection 时是路由,
有了换成通道、消失退回路由,都只重载载体;通道与守卫共享预算;晚到的 `sessionPersistence` 让外层重载并扫描;卸载无残留;
再装;通道被占时只有载体 FAILED,监听器照常,占位撤走、webServer 换实例后恢复。真实宿主上的对照(`checker/real/run-diet.sh`):
原插件在 webServer 重启后、晚到时都不登记,改写四处都登记了。两版前端生成的 AST、分析、JS 逐字相同。

没有做的:没有经浏览器认证真的调一次通道(只量了登记);原插件卸载时不清的计时器与在途请求(审计 R2(2)(3))是业务逻辑,
没有改。

### 10.39 deep-view 的改写(2026-12-05)

deep-view 0.1.2:让 agent 在对话里画一个视图(图表、表格、选项)。`install` 在根上(inject `tools`、`connection`、
`sessionController`、`sessions`)建一个待答视图的存储,登记工具 `show_view`、一个 `session/event` 监听器、connection 上的
精确 Fetch 路由 `/api/deep-view`;闭包在调用期读 `agents`(`ctx.get`)、`sessionController`、`sessions`。审计:与旧版 ds-bot
撞名时 `tools.register` 的错误被吞掉(S2),插件看起来正常而工具不在。

**结构。** 与 10.38 同一个模式,不需要新的语言特性:

- 外层 `edsl-deep-view`:资源 `dsh/view/root.cjs` 在假 ctx 上跑 `install` 一次,核对工具名、事件、路由路径与程序的清单;
  句柄提供到私有键 `deepview`(10.37 第二条);经 `events` 登记监听器;spawn 两个子 fiber。
- 工具 `edsl-deep-view-tool`:注入 `tools`,可选 `agents`(原插件调用期的 `ctx.get('agents')`)。资源 `part.cjs` 把读到的
  `agents` 放进假 ctx,闭包只在这个子 fiber 登记着时被调用,读到的就是它当前的视图。工具定义写在程序里,
  逐字段是原插件 `defineTool` 的结果(照记下的定义写出两版前端的文本,`test/view.mjs` 核对相同,原插件换了版本即报出),`execute`、
  `render`、`presentationMeta` 是载荷,取自记下的定义(含 defineTool 的参数校验)。
- 路由 `edsl-deep-view-api`:注入 `connection`、`sessionController`、`sessions`,同样经 `part.cjs` 交给闭包。

撞名只坏工具那一个子 fiber,而且看得见(FAILED);`agents` 出现或消失只重载工具;`sessionController` 换实例只重载路由。

**测试。** `test/view.mjs`(真实的 Cordis,宿主服务是桩,8 项):登记;工具定义与原插件逐字段相同;工具、路由、监听器
共享存储(待答视图经路由读到,用户发消息监听器撤掉它);回答经路由走到 `sessionController` 与 `sessions`;`agents` 出现只
重载工具、之后非根 agent 被拒;`sessionController` 消失只撤路由;卸载无残留、旧处理器作废;工具名被占时只有工具子 fiber
FAILED,占位撤走、tools 换实例后恢复。真实宿主上的对照(`checker/real/run-view.sh`,checker/FINDINGS.md):正常路径
相同;工具名被占时原插件全部 ACTIVE 而工具是占位的那个,改写的工具子 fiber FAILED,带宿主的报错;占位撤走后两边都要
重启插件才登记回来(改写的失败按视图记录,tools 没换,失败不清)。

没有做的:没有经浏览器真的答一次视图(回答的路径在桩上测)。

### 10.40 dsh-agent-compare 的改写(2026-12-05)

dsh-agent-compare 3.3.0:同一个需求做 2–4 版,在隔离的副本里由候选会话各做一版,跑起来预览、验收,用户选一版再采用。
`apply` 是异步的,在一个 fiber 里(inject `tools`、`agents`)按 `agents`/`subagents` 选候选的运行器,建运行记录的存储与比较器
(候选会话、预览进程都归它),挂 `system-prompt/assemble` 与 `agent/pre-step` 两个中间件式监听器,`await comparer.recover()`
收拾上次没跑完的比较,登记工具 `agent_compare_start` 与 `agent_compare_status`,再用 `ctx.inject(['commands'])` 登记 `/ab`、
`ctx.inject(['webServer', 'connection'])` 登记前缀路由 `/agent-compare/api`。闭包在调用期 `ctx.get` 六个没有声明的服务:
`sandbox`、`commands`、`sessionController`、`profileContext`、`workingDirectory`、`llm`。审计(PLUGIN-AUDIT.md)记的是启动期的
`recover()` 与未注入的读取。

**结构。** 还是 10.38 的模式,不需要新的语言特性;宿主表多了只读端口 `subagents`、`profileContext`,`commands` 也能 read。

- 外层 `edsl-agent-compare`:注入 `agents`、`events`,可选 `subagents`(两者都是 `apply` 当时读的,运行器据此选定)。资源
  `dsh/compare/root.cjs` 在假 ctx 上跑 `apply` 一次,核对工具名、事件、`inject` 的服务组与程序的清单;比较器归这个资源,
  释放时运行原插件的清理(`comparer.dispose`)。句柄提供到私有键 `compare`;经 `events` 登记两个监听器;spawn 五个子 fiber。
- `edsl-agent-compare-live`:六个服务都是可选依赖,资源 `part.cjs` 把读到的放进假 ctx。比较器在运行中途也读它们(准备预览
  进程时读 `sandbox`),所以它们不能是工具或路由子 fiber 的依赖;放在一个单独的子 fiber 里,换实例只重载它,外层的比较器与
  正在跑的候选不动。
- 两个工具各一个子 fiber(注入 `tools`),定义逐字段是原插件 `defineTool` 的结果(照记下的定义写出两版前端的文本,
  `test/compare.mjs` 核对),`execute` 与 `render` 是载荷。
- `edsl-agent-compare-ab`(注入 `commands`)与 `edsl-agent-compare-api`(注入 `webServer`、`connection`):资源 `sub.cjs` 在子
  fiber 的视图里重放原插件交给 `ctx.inject` 的回调,回调拿到的子 ctx 里 `commands`、`webServer` 只记录,`connection` 是子
  fiber 读到的真服务(路由的鉴权 `requestRejection` 用它)。记下的命令与路由由程序经端口登记。这与 Cordis 的 `inject` 一样:
  服务每出现一次,回调运行一次,清理随服务消失运行。

与原插件相比:原插件 inject `tools`,`tools` 换实例时整个插件重载,比较器停下,正在跑的候选被取消;改写只重载两个工具的子
fiber。工具名被占时原插件的 `apply` 失败,命令、路由、监听器都不在;改写只坏那一个工具。

一处没有改的:`agents` 在而没有 `create`、`subagents` 又不在时,原插件的 `apply` 抛错。改写的外层同样 FAILED,而失败的 fiber
不因可选依赖出现而重载,之后来的 `subagents` 不会让它恢复(PLUGIN-AUDIT.md 记过这个前提)。要改得改原插件的启动分支,
不在改写范围内。

**测试。** `test/compare.mjs`(真实的 Cordis,宿主服务是桩,7 项):登记;工具与命令定义与原插件逐字段相同;工具、命令、
路由共享比较器,路由经子 fiber 的 `connection` 鉴权,非主对话被拒;没有 `sessionController` 时按 `agents.list` 找会话,它
出现只重载 live,之后经它找会话;`tools`、`commands`、`webServer` 消失各只停下对应的子 fiber,外层不动;卸载无残留、旧
处理器作废;工具名被占时只有那个工具的子 fiber FAILED,原插件同样情形整个 FAILED。真实宿主上的对照
(`checker/real/run-compare.sh`,checker/FINDINGS.md):正常路径相同;工具名被占时原插件整个 FAILED、命令与路由都不在,改写
只有 start 子 fiber FAILED。另有一处不同:`agent/pre-step` 上的中间件排在宿主 `subagent` 的监听器之后(原插件在它之前),
因为改写等 `apply` 跑完才登记。

没有做的:没有经浏览器真的跑一次比较(候选会话、预览进程、采用);这些路径的代码是原插件的,改写只换了它的生命周期。

### 10.41 dsh-plugin-wallpaper-engine 主行的改写(2026-12-05)

dsh-plugin-wallpaper-engine 1.4.3:把 Wallpaper Engine 的壁纸画在 DSH 网页界面后面。包在 profile 里是九行:主行与八个子包行
(字体、玻璃、媒体桥等)。主行的 `apply`(inject `webServer`)先 `ctx.provide('wallpaperEngineHost', …)`(服务值里的 `apply` 是
惰性访问器,指向本次 apply 的宿主会话),再做子包自检(按 patch 里的子包行在仓库与每个 profile 旁 resolve,解析不到就抛),
建宿主会话(token 表、媒体源、转码租约),登记五族 9 条路由,把会话的 dispose 交给 `ctx.effect`。设置路由的 GET 在调用期读
`ctx.loader`,列条目看 dsh-better-sidebar 在不在。子包行 inject `wallpaperEngineHost`(多数还 inject `webServer`),路由由它们
自己登记。

**结构。** 只改写主行,八个子包行照旧。不需要新的语言特性;宿主表多了只读端口 `loader`(只给载荷在调用期读条目,不经它编排)。

- 外层 `edsl-wallpaper-engine`:资源 `dsh/wallpaper/root.cjs` 在假 ctx 上跑主行的 `apply` 一次,核对路由(kind 与路径,按次序)
  与提供的服务名;交给 `apply` 的 `webServer` 只记录,所以外层不依赖 `webServer`。服务经 `hostServices` 端口提供(值取自记下的
  `ctx.provide`),句柄提供到私有键 `wallpaper`,spawn 五个子 fiber。
- 五族路由(诊断 4 条、玻璃预设、设置、缓存目录 2 条、拉绳立绘)各一个子 fiber,注入 `webServer`。设置那一族另有可选依赖
  `loader`,资源 `part.cjs` 把它放进假 ctx。

与原插件相比:原插件主行 inject `webServer`,`webServer` 换实例时整行重载,服务撤销再提供,八个子包行全跟着重启;改写只重载
路由的子 fiber,会话、服务与子包行不动。路由被占时原插件的 `tolerantWebServer` 吞掉本插件命名空间里的撞名(为 1.3.3 的残留
设计),那条路由由别人答而插件看起来正常;改写报成那一族的 FAILED,代价是同族别的路由也不在。子包自检仍在 `apply` 里跑
(原插件的代码不改),检查失败时外层 FAILED,与原插件一样;把它移出启动要改原插件,不在改写范围内。

**测试。** `test/wallpaper.mjs`(真实的 Cordis,宿主服务是桩,原插件的子包行 fonts、mascot-avatar、fx 照旧装,7 项):登记 9 条
路由与服务;子包行经服务装上、登记自己的路由;设置路由在调用期读 `loader`;`loader` 出现只重载设置路由;`webServer` 消失只停下
路由,服务与只 inject 服务的 fx 不动,而原插件主行这时连同 fx 停下;`/diag` 被占只坏诊断一族,原插件吞掉撞名、由占位者答;
卸载无残留,子包行停下,再装回来。原插件静态 import 子包,所以测试要装好的依赖树(`WE_ORIG`)。真实宿主上的对照
(`checker/real/run-wallpaper.sh`,checker/FINDINGS.md):正常路径相同(50 条路由);`webServer` 重启时原插件整族重启,改写的
子包行 epoch 不变;`/diag` 被占时原插件少一条、只在日志里告警,改写诊断一族 FAILED、少四条。

没有做的:八个子包行没有改写(它们各自的生命周期与主行无关,是下一步的候选);没有经浏览器看壁纸。

### 10.42 dsh-skills-manager 的改写(2026-12-05)

@michengai/dsh-skills-manager 1.5.0:在 DSH 里统一加载、管理本机的 Agent Skills(仓库、目录、启停)。`apply` 在一个 fiber 里
(inject `connection`、`skills`、`tools`、`sessions`)建仓库管理器与写队列,在 `skills` 的全局层登记外部技能 provider,在每个
agent 自己的 `skills` 上各登记一个(`agent/created`、`agent/disposed` 两个监听器,装上时按 `ctx.get('agents')` 补登记已有的),
登记工具 `create_skill`(带 `presentCall`)与它的 `tools/pre-execute` 守卫(不是 danger-full-access 就要用户确认),经
`connection.fetch` 登记 48 条路由,另有 `agent-preset/selected` 监听器清缓存。闭包在调用期读 `sessions`、`workspaceRegistry`、
`agentPresets`、`sandboxPolicy`、`sessionProjections`,写技能后 `ctx.emit('commands/change')` 与
`ctx.emit('agent-preset/selected', …)` 通知聊天侧刷新。

**结构。** 还是 10.38 的模式。宿主表有三处补充,都不是新的语言特性:

- `events` 能 read,得到一个发射器 `{ emit(name, ...args) }`,绑在读它的 fiber 上,那个 fiber 卸载后调用即抛错(适配层的
  `read` 因此也拿到 ctx,与 `put` 一样)。之前改写遇到 `ctx.emit` 时只能让它什么也不发(10.21 dsh-pet 的 Helper 菜单);这里不行,
  写完技能不发 `commands/change`,聊天侧的技能列表就不刷新。载荷发出的事件对别的插件(包括 EDSL 插件的 `on`)是外部输入,
  演算里本来就是事件序列里的一项(第 3 节表里"事件 `on`/`emit`,外 → 内"),发射器不改任何 fiber 的生命周期,所以不加扩展。
- `skills` 能 put `{ provider }`(`skills.registerProvider`),全局 provider 由程序登记。每个 agent 上的 provider 仍由原插件
  在资源里登记到 `agent.ctx.skills`:那是 agent 的作用域,与 dsh-ops 一样作为载荷,随外层的资源撤销。
- 工具的形状多一个可选字段 `presentCall`(OCaml 版 `D.tool ?present_call`)。

外层 `edsl-skills-manager`(注入 `events`,可选 `agents`)跑 `apply` 一次,登记三个监听器;`edsl-skills-manager-live` 读 `sessions`、
`events` 的发射器与四个可选服务,经 `part.cjs` 放进假 ctx;工具连同它的守卫、全局 provider、48 条路由各一个子 fiber。
`ctx.baseUrl`(原插件找宿主自带技能目录的退路之一)在宿主上是 profile 的目录,资源取原插件所在 profile 的目录代替。
原插件的 `config`(仓库大小上限、git 超时)这里没有传,用默认值。

与原插件相比:工具名被占时原插件整个失败,路由、provider、监听器都不在;改写只坏工具那个子 fiber。`tools`、`skills`、
`connection` 换实例时原插件整个重载(管理器与写队列重建),改写只重载对应的子 fiber。

**测试。** `test/skills.mjs`(真实的 Cordis,宿主服务是桩,8 项):登记(工具、48 条路由、全局 provider、已有 agent 上的
provider、四个监听器);工具定义与原插件逐字段相同;建技能写进 `DSH_HOME/skills`,之后经发射器发 `commands/change`,路由
`/state` 列出它;守卫平常要确认,`sandboxPolicy` 出现只重载 live、给 danger-full-access 时放行;agent 来去时 provider 跟着登记与
撤销;`tools`、`skills`、`connection` 消失各只停下对应的子 fiber;卸载无残留;工具名被占只坏工具子 fiber,原插件整个 FAILED。
真实宿主上的对照(`checker/real/run-skills.sh`,checker/FINDINGS.md):正常路径相同;工具名被占时原插件路由 0 条、provider 不在,
改写只少工具与它的守卫。

没有做的:没有在真实宿主上建 agent 看每个 agent 上的 provider,没有经浏览器装一个仓库。

### 10.43 dsh-onebot-qq 的改写(2026-12-05)

dsh-onebot-qq 0.11.0:经 OneBot 11 (NapCat) 给 DSH 加 QQ 机器人通道。包里两行:主条目 `dsh-onebot`,设置页的
`onebot-settings-remote`(改主条目的配置,生命周期与主条目无关,照旧)。主条目的 `apply(ctx, config)` 在一个 fiber 里,
inject 十个服务(tools、systemPrompt、agents、sessions、agentDefaultModel、agentPresets、sessionPersistence、
workspaceRegistry、commands、llm):建到 NapCat 的连接(正向 WS 或反向监听)、媒体库、转写器与聊天桥,在一个 effect 里
启动桥(经 `ctx.on` 监听 `session/event`、`session/flush`,按映射文件恢复各聊天的会话)与连接,卸载时逆序停下(桥停下时
撤销它建的 agent)。每个 QQ 聊天一个 agent,经 `agents.create/resume` 建,平台提示词与 qq_* 工具登记在 agent 自己的作用域上。
十个服务中任何一个换实例,整个插件重挂:QQ 连接断开,各聊天的 agent 撤销再恢复。

**配置。** 这是第一个离不开条目配置的改写(连哪个 NapCat、谁是管理员、模式与 token),之前的改写都用默认配置。宿主表多了
环境端口 `pluginConfig`,只读,得到根插件条目的配置(Cordis 交给 `apply` 的 config)的拷贝;适配层把它交给 read(有可选依赖
时外壳原样交给内层)。按 10.35,配置是外部世界的一部分,读它是外部读取(`EExt`);改了配置 Cordis 重启根插件,即换了世界,
重载的粒度是整个插件,与原插件相同。所以不加扩展。资源用原插件的 `Config` 解析它,默认值与校验同原插件。

**结构。** 还是 10.38 的模式,apply 在外层跑一次并当场启动 effect。哪些服务归外层,看桥存下了什么:

- 桥存下的 agent 与会话映射属于 `agents`、`sessions`;启动时的恢复还要用 `agentPresets`、`sessionPersistence`、
  `workspaceRegistry` 与(经 `ctx.get` 的)`loader`。这些是外层的依赖(loader 可选),换实例就重载外层,与原插件一样。
- `commands`、`agentDefaultModel`、`llm` 只在调用期用(斜杠命令、列模型、默认模型),`userQuestions`、`sessionTitle` 原插件
  本来就经 `ctx.get` 在调用期读。它们由 `edsl-onebot-qq-live` 读(后两个可选),经 `part.cjs` 放进假 ctx。前三个在构造时就
  交给了桥,所以假 ctx 交的是转发对象:调用时取 live 当时的服务,live 不在即抛错(原插件对这些错有兜底,命令照常回复)。
- `tools`、`systemPrompt` 原插件 inject 了,但插件层没有用到(agent 的作用域自己有),不声明。
- 两个监听器只记下,由程序经 `events` 登记。宿主表另多了只读端口 `userQuestions`。

**与原插件相比。** commands、agentDefaultModel、llm 换实例只重载 live,QQ 连接不断,agent 不动。effect 里的启动失败(比如
反向模式没有 accessToken):原插件被 Cordis 吞掉,条目显示 ACTIVE 而什么也没在运行;改写的外层 FAILED,带着原因。设置页
那一行改的是原条目 `dsh-onebot` 的配置;补丁不能改条目的 name(只能覆盖字段),改写的条目 id 不同,设置页改不到它,配置要
写在 `edsl-onebot-qq` 条目上。

**测试。** `test/onebot.mjs`(真实的 Cordis,宿主服务是桩,NapCat 是本地的 WebSocket 服务,8 项):按条目配置连上那个
NapCat,两个监听器;`/help`、`/model` 经原插件的桥回复(后者用 live 交的 llm 与 agentDefaultModel);llm 换实例只重载 live,
外层不动、连接不断、回复用新的 llm;llm 消失时 live 停下,命令照常回复只是列不出模型;agents 换实例外层重载、连接重建;
改配置整个重载,连到新的 NapCat;卸载后连接关闭、不再重连;原插件在 llm 换实例时断开重连。原插件要连同依赖装好
(`OB_ORIG`,check.sh 在没设时跳过)。真实宿主上的对照(`checker/real/run-onebot.sh`,checker/FINDINGS.md):反向模式下
agentDefaultModel 停用时原插件整个停下、服务器关掉,改写只停 live,服务器还在;agents 停用时两者一样。

没有做的:没有在真实宿主上接 NapCat 收发消息,也没有建 QQ 聊天的 agent(桩宿主上 agents.create 只抛错);连接与桥仍在
同一个资源里,agents 换实例时连接也跟着断。把连接拆到外层、桥放进依赖 agents 的子 fiber 要照抄原插件 apply 里的接线,
没有做。

### 10.44 适配层的 `each` 与 `reconfigure`(2026-12-05)

10.34、10.35 只在 rt.js 上实现,适配层遇到 `each` 以明确的错误拒绝,也没有 `reconfigure`。这次补上,语义照 rt.js,
不改演算。

**`each`。** 作用域有两种,与 `on #:scope` 相同:

- **键作用域**(宿主没有定义这个作用域名):实例是有可见提供者的 EDSL 键 `s#i`,与 rt.js 的 `instances` 相同。服务名经
  `svc` 编码,认不回原来的键,所以适配层按根另记一张"EDSL 提供过的键名"表,可见性用 `ctx.get(svc(k))`(提供者 ACTIVE;
  scoped 模式下是选择器的别名,即导出名有唯一胜出者)。成员 inject 条目键,实例不在时 Cordis 让它停在 PENDING,不撤;
  实例再出现时同一个成员重新加载。这正是 `Each.v` 的"全族装上,实例不在的依赖缺席"。成员只在本 fiber 卸载时随撤销栈撤销。
- **宿主作用域**(`defineScope`,如 dsh 的 agent):宿主描述多两项,`list(ctx)` 列出现有实例,`appear(ctx, cb)` 报告新实例。
  dsh 的 agent 由 `agents` 服务的 `list()` 列出(宿主的基础设施,不算程序的依赖;不在即没有,出现后补上),新的由
  `agent/created` 报告。实例是宿主的对象,Cordis 的依赖管不到它的生命期,所以实例结束(`watch`)即撤成员,与 `on #:scope`
  的子 fiber 相同。

同步在 `internal/service`、`internal/status` 上触发,只在程序走完、撤销栈没开始跑、fiber 还在 LOADING/ACTIVE 时实化
(进入 UNLOADING 时 `internal/status` 先于 disposer 发出,那时 `ctx.plugin` 抛 INACTIVE_EFFECT);第一次同步就是 fiber 变成
ACTIVE 的那次。实化成员之前先记下它:`ctx.plugin` 同步发 `internal/status`,会重入同步(第一版没有先记,栈溢出)。
rt.js 一步实化一个,适配层一次同步实化所有缺成员的实例,终态相同。

**`reconfigure`。** 与 rt.js 的 `Manager.reconfigure` 相同:重新问记住的每个回答(给了 `names` 就只问这些组件),回答变了的
组件 `forgetWorld` 并重载它在 Cordis 上问过世界的 fiber。重载是 Cordis 的 restart 那一步(修订号加一再 `_refresh`),先清
`_error`:失败的 fiber 在 Cordis 里只有 `update` 才会重来,而 `update` 先发 `internal/commit`(宿主的 loader 据此写回配置),
对已加载的 fiber 还要经 `internal/update` 的 waterfall,宿主可能拦下(失败的 fiber 不经 waterfall,直接 restart;dsh `fiber.ts:805-829`)。
(以上是 dsh 的 Cordis。上游 `8dece7f` 里 `restart()` 也清除失败(#419),`update` 改经 fiber 自己的 `update` 事件 cascade
(#448、#450,`fiber.ts:819`);`_revision`、`_refresh`、`_error` 都已没有。)
这是适配层碰 Cordis 内部的又一处(`_revision`、`_refresh`、`_error`)。记住的回答原先以 NUL 分隔组件名与请求,源码里是
裸的 NUL 字节,改写成 `\u0000` 转义,并把请求存进回答,`reconfigure` 要用它重新问。

**测试。** `test/each.mjs`(10 项):键作用域用 `test/each.js` 的程序与检查,每项同一串事件在 rt.js 上也走一遍,
终态相同(三种安装次序、改模式重新提供、实例结束时成员 PENDING 再出现时同一个成员重新加载、插件结束全撤);宿主作用域
(agent 是桩):先建的 agent 也有成员、agent 结束只撤它的成员、停用再启用已有的 agent 重新有成员、`agents` 晚到时补上;
前端生成的 `edsl-dsh-each` 在 Cordis 上跑。`test/config.mjs`(5 项):`test/config.js` 的程序,改一个开关只重载那一个,
别的模式的贡献对象不换;回答没变时什么也不换;原来拒绝的开关 FAILED,有了回答按新世界重来;只问给出的组件。终态都与
rt.js 相同。变异检查:不先记成员即栈溢出;实例结束不撤成员、`reconfigure` 不清 `_error`,测试都失败。

**没有做的。** dsh-ops 的改写换成 `each` 与按开关拆开的键:要把原插件"哪些 agent 被哪个模式覆盖"(看预设、会话投影与
模式表)从载荷里搬进成员的程序,而成员在语言里还读不到条目的冻结值(10.34),宿主作用域的实例又是不透明的宿主对象。
(覆盖已搬进程序,宿主作用域的条目由宿主描述,见 10.49;按开关拆开见 10.53。)
宿主作用域的 `list` 依赖宿主有列出实例的服务;dsh 有 `agents.list()`,别的作用域要各自补。

### 10.45 dsh-genui 宿主半侧的改写;适配层按条目读配置(2026-12-05)

(12-17:档位后来改为外层的持久数据,端点的 POST 不再经 settings,见 20.6。本节记的是那以前的做法。)

dsh-genui 0.3.4:给 DSH 加生成式卡片界面。宿主半侧的 `apply(ctx, config)` 在一个 fiber 里(inject systemPrompt、webServer):
建一个档位控制,提示段分 off/mini/standard/plus 四档,off 撤段,其余换段的文本;一个 effect 把档位设成 standard、卸载时设成
off;`ctx.inject(['settings'])` 的回调把控制换成"持久化"的那个(启动时按条目配置设档位,改档位时经 `settings.update` 写回);
三条路由:档位端点 `/api/dsh-genui/prompt`(POST 当场换段)、运行时 `/dsh-genui/runtime.js` 与它的 source map。审计记的
C3 ✗(docs/audit/plugins/dsh-genui.md)就在这里:档位是插件自己的状态,settings 先离开再回来,或者从未出现,终态档位不同。

**档位是配置,不是状态。** 原插件的 Config 把 `promptMode`、`promptEnabled`、`showPromptToggle` 标成 volatile:loader 改这几个
字段时不重挂条目,而是就地提交,再发 `loader/volatile-update`(过滤到这个条目的 fiber)。所以档位本来就在条目配置里,
插件内存里的那份是多余的副本。改写去掉副本:三个子 fiber 经外部读取(`pluginConfig`,10.43)读档位,档位端点的 POST 只经
settings 写条目配置,不碰提示段。loader 提交之后,适配层只重载读过档位的子 fiber,段由提示子 fiber 按新档位 put。
按 10.35,这正是换了世界之后的 `reconfigure`,只是范围是一个条目。

**适配层:按条目回答配置。** 10.43 的 `pluginConfig` 是环境端口,只交根插件条目的整份配置,配置一改整个条目重挂。这次另加一种外部读取,请求
`{kind: "pluginConfig", name}` 取一个字段,适配层就地回答(环境端口照旧,onebot 仍用它):

- 回答取 `fiber._effectiveConfig`(没有时取 `config`)的那个字段,缺省为 null。volatile 字段在 schemastery 里是引用,
  回答前递归地取出值(`unwrapConfig`)。第一版没有取,三个字段读到的都是引用对象,档位判断全错,测试全部失败。
- 记住的回答按组件、请求与**条目**分开:同一个组件可以装在两个条目里,配置不同。条目的标识另发:Cordis 的 uid 只在一个根
  Context 里唯一,同一进程里有几个根时会撞(测试里撞了,POST 之后的回答答成了另一个根的)。条目经 `kx.entry` 传给
  spawn、`on`、`each` 的子 fiber,外壳原样交给内层。
- 条目根上登记 `loader/volatile-update` 的监听:重新问这个条目记住的每个回答,回答变了的组件按 10.44 的 `reconfigure`
  重载它问过的 fiber。条目卸载时丢掉它的回答。非 volatile 字段改了,Cordis 照旧重挂整个条目,回答随之重问。

rt.js 不回答 `pluginConfig`(那是宿主的东西),这类程序只在 Cordis 上跑。

**结构。** 外层没有依赖:在只记录的假 ctx 上跑一次原插件的 `apply`,核对路由与 inject 的清单;effect 当场运行;再经原插件
自己的档位端点(假的 POST)切到 mini、plus,于是三档的文本都由原插件的代码生成并记下(`dsh/genui/engine.cjs`)。settings
的 inject 回调只记下、不运行。句柄经私有键 `genui` 交给三个子 fiber:

- `edsl-genui-prompt`(systemPrompt):读段名、`promptMode`、`promptEnabled`,按原插件的 `resolvePromptMode` 的次序选档,
  off 时不 put。分支在分析里看得见。
- `edsl-genui-runtime`(webServer):两条静态路由,处理器取自原插件。
- `edsl-genui-api`(webServer,settings 可选):档位端点。GET 报告条目配置里的档位,POST 的校验与回答同原插件,
  经 settings 写回;没有 settings 时答 503(档位只在条目配置里,没有地方写)。

**与原插件相比。**

- 原插件在当前的 dsh 上**不认持久化的档位**:交给 `apply` 的 config 里这三个字段是 volatile 引用,
  `resolvePromptMode` 判 `config.promptMode` 不是合法档位,`config.promptEnabled !== false` 又恒真,所以启动时总是 standard,
  条目配置里写了 plus 或 off 也一样。改写取出值,按配置走。(这是原插件的缺陷,也是测试里的发现,记在 checker/FINDINGS.md,真实宿主上已复现。)
- settings 离开再回来:原插件退回 standard,改写保持条目配置里的档位(C3)。
- POST 只改了 `showPromptToggle` 时提示段不重 put;改档位时路由不重新登记。
- systemPrompt 换实例:原插件整个重载,三条路由重新登记;改写只重载提示子 fiber。
- 段名被占:原插件整个 FAILED,路由全无;改写只有提示子 fiber FAILED,路由照常,占位撤掉、systemPrompt 重启后恢复。
- 没有 settings 时 POST:原插件只改内存里的档位(重载即丢),答 200;改写答 503。

**测试。** `test/genui.mjs`(真实的 Cordis,宿主服务是桩;settings 的写入像 loader 那样提交 volatile 字段并发事件,9 项):
装上时段与路由逐项相同;POST plus 两边写进 settings 的东西相同、改写不重登记路由;POST off、mini 与只改按钮;settings
离开再回来;没有 settings;配置里已有档位;systemPrompt 重启;段名被占;卸载无残留、再装照常。原插件要在
`PLUGINS_ROOT/dsh-genui/0.3.4` 或 `GENUI_ORIG`,check.sh 在没有时跳过。变异检查:不取出引用,9 项全失败;不监听
`loader/volatile-update`,只剩 1 项通过。

**真实宿主上的对照**(`checker/real/run-genui.sh`,checker/FINDINGS.md):正常路径一样,三档文本与条目配置的写入相同;
上面列的差别都复现了,包括原插件不认持久化的档位(配置写 plus 或 off 后重装,原插件仍是 standard)与 settings 回来时退回
standard。另一处:段名被占后,原插件在占位撤掉、systemPrompt 重启之后仍然 FAILED,改写的提示子 fiber 跟着重启恢复。

**没有做的。** 客户端半侧(浏览器里的自定义元素与样式)不在范围内。补丁把原条目 `genui` 停用、
插入 `edsl-genui`,条目 id 不同,档位端点优先认 `edsl-genui` 的那一行。

### 10.46 dsh-image-gen 宿主半侧的改写(2026-12-05)

dsh-image-gen 0.11.4:给 DSH 加图像生成与编辑(Gemini、OpenAI 兼容、Seedream、DashScope、ComfyUI、订阅 OAuth 通道),外加
画廊、无限画布工作台与灵感库。宿主半侧的 `apply(ctx, config)` 在一个 fiber 里(inject tools、attachments、credentials):
建订阅管理器(OAuth 登录)与画布镜像,一个 effect 定期清理请求图片缓存,六个工具直接 `tools.register`;五个 `ctx.inject`
回调:settings(健康检查;旧版 settings 还经 `installSection` 装设置节)、connection(宿主的准入检查)、webServer(19 条路由,
含订阅登录与状态)、systemPrompt(两段动态上下文 `systemPrompt.context`)、webServer(工作台与灵感库两条路由)。配置的每个
字段都是 volatile,原插件在调用期对引用 `.get()`,所以设置页的修改当场生效、不重挂。

审计(docs/audit/plugins/dsh-image-gen.md)记的两处缺陷:

- **R1**:systemPrompt 回调里在**根** ctx 上 `ctx.inject(["credentials"], …)`,子 fiber 挂在根上。systemPrompt 每换一次实例,
  根上就多一个 credentials 子 fiber 和两份监听器(`credentials/reference-updated`、`credentials/record-updated`)。
- **R2**:订阅登录在 HTTP 处理器里起固定端口(1455、56121、51121)的 OAuth 回调服务器,不归任何 fiber,插件卸载后最长还听
  10 分钟。

**宿主表。** 三处扩展,都是已有模式的照搬:

- `tools` 多一种 put `{ name, define }`:`define` 交出完整的工具定义(原插件 `defineTool` 交出的那个),宿主核对名字。与
  `systemPrompt` 的段、`sessionProjections`、`agentPresets` 相同:程序里写出的是名字,定义的内容由载荷交出。之前的改写把工具
  定义逐字段写在程序里;这里六个工具的描述与参数模式很长,而且载荷的值一律是惰性的闭包,交不出数据,所以换成整份定义。
- `systemPrompt` 多一种 put `{ context, define }`,登记动态上下文(`systemPrompt.context`,每次组装提示时调用 `text`)。
- 环境端口 `liveConfig`,只读,得到 `{ current() }`:载荷在调用期取根插件条目当时的配置(volatile 引用取出值)。这是载荷在
  调用期读外部状态,不进程序的分支;要按配置分支还是用外部读取 `pluginConfig`(10.45)。用 `pluginConfig` 的环境端口
  (10.43)交拷贝的话,volatile 更新之后载荷读到的还是旧值,比原插件差。

**结构。** 外层 `edsl-image-gen` 读 attachments、credentials(原插件 apply 当时就用,订阅管理器存下了它)与 liveConfig,
在只记录的假 ctx 上跑一次 `apply`(交给它的 config 每个字段是 `{ get }`,调用期经 liveConfig 取值)。句柄经私有键 `imagegen`
交给十一个子 fiber:每个工具一个(inject tools);每个 inject 回调一个,在自己的视图里重放回调(`sub.cjs`):

- 回调运行期间,原插件对**根** ctx 的 `inject`、`effect` 落到这个子 fiber 上。systemPrompt 回调里的 credentials 于是随提示子
  fiber 撤销,两个监听器由程序经 `events` 登记在提示子 fiber 上。这修掉 R1,而且不改原插件:根 ctx 本来就是改写交给它的假
  ctx。
- 订阅登录那条路由的处理器由载荷另包一层:回答里有授权地址时记下其中的 `redirect_uri`,外层资源释放时按原插件自己的协议
  关掉那个服务器(向它发一个不带 code 的回调,原插件答错误页并 `close`)。这修掉 R2,也不打补丁。端口在这之间被别的进程
  占去的话,这个回调会落到别人那里;只回环、不带 code,对方答错误即止。
- 回调的返回值若是函数(connection、settings 的回调就是),当作清理。

**测试。** `test/imagegen.mjs`(真实的 Cordis,宿主服务是桩;tools、systemPrompt 的登记像 dsh 那样经调用者的 `ctx.effect`,
配置提交像 loader 那样经 cosmokit 的写入符号就地换引用的值,9 项):装上时工具定义逐字段相同、21 条路由、两段上下文与两个
监听器相同;改 provider (volatile) 两边的上下文都换、工具与路由对象不换;systemPrompt 换实例三次,原插件 credentials 上的监听器
累积到 4 份,改写始终 1 份;tools 换实例原插件整个重载、改写只重载工具;webServer 换实例两边都只重登记路由;要求宿主准入时
connection 不在答 503、回来放行,两边相同;订阅登录后卸载,原插件的回调服务器还在听 1455,改写的关掉;工具名被占时原插件
整个 FAILED、改写只坏那一个工具;卸载无残留、再装照常。原插件要在 `PLUGINS_ROOT/dsh-image-gen/0.11.4` 或 `IMAGEGEN_ORIG`,
check.sh 在没有时跳过。

变异检查:回调运行期间不把根 ctx 的 inject 落到子 fiber 上,提示子 fiber 的清单核对失败;释放时不关登录服务器,登录那一项
失败。

**真实宿主上的对照**(`checker/real/run-imagegen.sh`,checker/FINDINGS.md):正常路径一样(六个工具、21 条路由、两段上下文的
长度);改 provider 两边都热更新、不重挂。R2 复现:订阅登录后停用条目,原插件的回调服务器与它的 10 分钟计时器还在
(TCPServerWrap 2、Timeout 1),改写的关掉(回到 1、0)。R1 在这一版宿主上看不出来:tools 服务依赖 systemPrompt,
systemPrompt 一换实例 tools 也换,原插件 inject 了 tools,整个条目重挂,泄漏的子 fiber 也随之撤掉;改写的外层不依赖 tools,
只有工具与提示子 fiber 重来,路由不动。工具名被占时原插件整个 FAILED、路由全无,占位撤掉、tools 重启之后仍然 FAILED;改写
只坏那一个工具,tools 重启后恢复。

**没有做的。** 没有在真实宿主上调生成接口(要外部服务与密钥)与完成一次 OAuth 登录;客户端半侧不在范围内。旧版 settings
的 `installSection(ctx, …)` 把根 ctx 交给宿主,在改写里落在 settings 子 fiber 上(同 R1 的修法),当前的宿主不走这条路,
没有测。

### 10.47 @tencent-connect/dsh-qqbot 宿主半侧的改写(2026-12-05)

@tencent-connect/dsh-qqbot 0.5.5(条目 `im-qqbot`):用 QQ 官方 Bot SDK(WebSocket)把 QQ 私聊、群聊接到 dsh 的 agent,附带
`qqbot_send_file`、`qqbot_describe_image` 两个工具,以及经 QQ 按钮作答的提问与审批。宿主半侧的 `apply(ctx, config)` 在一个
fiber 里(只 inject agents)。凭据在配置或环境变量里时:先用 `ctx.inject(["webServer"], …)` 回调登记绑定页的五条路由,再建
会话管理器(根 ctx 上听 `system-prompt/assemble`)与 bot,根 ctx 上听 `session/event`、`agent/assistant-stream`(global)、
`approval/request`(global、prepend);一个 effect 定期清理富媒体,另一个 effect 启动 bot、卸载时关掉所有会话与 bot;工具经
`ctx.get("tools")` 直接登记。没有凭据时走扫码绑定,成功后改写 profile 的 `cordis.patch.yml` 触发热重载。

审计(docs/audit/plugins/tencent-connect__dsh-qqbot.md)记的缺陷:

- **S3/R1/C3**:问答通道把 userQuestions 服务**实例**的 `ask` 换成自己的 `qqRoutedAsk`,打上 `__qqQuestionPatched` 标记;
  `uninstall()` 写了但没有人调。卸载后补丁还在;重载后新实例见标记在就跳过安装,旧闭包查的是已经 dispose 的旧会话管理器,
  查不到,于是 QQ 会话的提问不再经 QQ。
- **S1/C2**:tools、llm、attachments、userQuestions、agentPresets、sessionPersistence、compaction 都不声明,经 `ctx.get`
  取;登记什么取决于 `apply` 那一刻这些服务在不在,之后出现也不补。

**宿主表。** 两处扩展:

- `events` 的 put 多一个可选的 `global`(`ctx.on(event, handler, { global: true })`)。dsh 的 `approval/request`、
  `user-questions/request`、`agent/assistant-stream` 都按 agent 作用域派发,根作用域上的监听器要 global 才收得到。
- 只读端口 `compaction`(宿主的 compaction 服务),同别的只读端口。

另外修了 `present?` 的生成代码:原来是 `x !== null`,读到 `undefined`(外部读取的回答是一个对象,缺的字段取出来是
`undefined`)时当成在场;改成 `x != null`,与"缺席读作 null"一致。两个前端同改,生成的代码仍逐字相同。

**结构。** 外层 `edsl-qqbot` 读 `pluginConfig` 与 `agents`,经外部读取取环境变量 `QQBOT_APPID`、`QQBOT_SECRET`,按原插件
`resolveEnv` 的规则选定凭据(配置里是真值、不是 `__FROM_ENV__` 时用配置,否则用环境变量),写进交给 `apply` 的配置(用原插件
自己的 schema 补全缺省值),在只记录的假 ctx 上跑一次 `apply`。没有凭据时外层获取失败:改写不跑扫码绑定,它改写 profile 的
补丁文件,是编排者的事。两个 effect 在外层的资源上当场运行,清理随外层释放。句柄经私有键 `qqbot` 交给六个子 fiber:

- `routes`(inject webServer):重放 webServer 回调,登记五条路由。
- `events`(inject events):原插件在根 ctx 上的四个监听器,`global`、`prepend` 照原样。
- `questions`(inject userQuestions、events):`user-questions/request` 的应答者(global、prepend)。apply 期间 `ctx.get
  ("userQuestions")` 交给原插件的是一个替身,原插件把替身的 `ask` 换成 `qqRoutedAsk`;应答者调它,原插件认得的 QQ 会话由它
  作答,别的交给 `next`。真服务不被改动,这修掉 S3,也不改原插件。应答者随 userQuestions 出现、消失(C2)。
- `send-file`(inject tools)与 `describe-image`(inject tools、llm、attachments):各登记一个工具。`describe-image` 只在
  vision 开着、provider 与 model 都写了时生成(程序经外部读取读条目配置的 vision 分支,同原插件登记它的条件)。apply 期间
  原插件拿到的 llm、attachments 是转发者,调用期转给这个子 fiber 读到的服务。
- `services`(可选读 tools、llm、agentPresets、sessionPersistence、compaction):apply 之后原插件在调用期 `ctx.get` 的
  这些服务由它交给外层的资源,不在时是 `undefined`,与宿主上服务缺席相同。

所以 tools、llm、attachments、userQuestions 换实例或晚到只重载对应的子 fiber,bot 不重连;原插件对这些服务的依赖从"apply
那一刻在不在"变成程序里写出的 inject。

**测试。** `test/qqbot.mjs`(真实的 Cordis,宿主服务是桩;QQ 一侧是回环上的假网关:取 token、`/gateway`、WebSocket 的
Hello/Identify/READY 与下发事件,bot 发出的消息记下来;原插件的 SDK 照常连上,私聊照常建会话,9 项):装上时工具定义逐字段
相同、五条路由、根上四个监听器相同,原插件换掉了 userQuestions.ask,改写不动它、多一个应答者;QQ 会话的提问两边都经 QQ 发出、
经 QQ 回答,别的会话的提问交给浏览器一侧;条目停掉再装上之后,原插件的 userQuestions.ask 还是第一个实例的闭包,QQ 会话的提问
落到浏览器一侧,改写照常经 QQ;卸载后原插件留下补丁;tools 换实例,原插件的工具没有了(它不 inject tools),改写只重载
send-file;userQuestions 晚到,原插件不装问答通道,改写的应答者等它出现;vision 开着时 llm、attachments 晚到,原插件不登记
describe-image,改写等它们出现时登记、消失时撤掉,bot 都不重连;配置写 `__FROM_ENV__` 时两边都取环境变量,没有凭据时改写的
外层加载失败;卸载后载荷的应答者作废。原插件要连同依赖装好(`~/.cache/cordis-check/qqbot-orig` 或 `QQBOT_ORIG`),
check.sh 在没有时跳过。

变异检查:应答者一律交给 `next` 时,QQ 会话提问那一项失败。

**真实宿主上的对照**(`checker/real/run-qqbot.sh`,checker/FINDINGS.md):假 QQ 网关在另一个包里,排在 QQ 插件前面装
(SDK 第一次取 token 失败就不再试),驱动下发私聊、以宿主为它建的 agent 提问。两个缺陷都复现了:宿主启动时 user-questions
还没激活,原插件 apply 那一刻取不到它,问答通道没装,QQ 会话的提问不经 QQ(C2);第一次重载时服务在,原插件换掉
`userQuestions.ask`,提问经 QQ;第二次重载时标记还在,新实例跳过安装,提问又不经 QQ(S3);停用之后补丁还在。tools 换实例,
原插件的工具没有了,外层 epoch 不变。改写三次提问都经 QQ,`userQuestions.ask` 始终是宿主的,tools 换实例后工具还在,bot 只在
重载时重连。

**没有做的。** 没有接真的 QQ 开放平台;群聊、流式回复、审批卡片、文件发送没有在对照里走;扫码绑定不在改写里;客户端半侧
不在范围内。审批的 `prepend`(审计 R3)照原样保留:去掉它会让 QQ 会话的审批落到别的应答者手里,行为就变了。

### 10.48 dsh-prime-memory 宿主半侧的改写(2026-12-06)

dsh-prime-memory 0.26.72(条目 `dsh-memory`):分层蒸馏记忆,捕获对话、抽取原子记忆、整理成场景与画像,每步之前召回注入;本地
SQLite 与嵌入(子进程或 Worker),约 30 个 `memory_*` 工具与 `/dsh-memory/rpc` 管理接口。宿主半侧的 `apply(ctx, config)`
在一个 fiber 里,inject llm、tools、systemPrompt、connection、webServer。启动是一长串 `await`(开库、各 store、嵌入源、起
Worker),之后登记 15 个监听器(`session/event`、`agent/created`、`agent/pre-step` 等,几个 prepend)、`/memory` 命令与两个
会话投影(各在一个 `ctx.inject` 回调里)、工具;`live` 与 `extMemory` 两节是 volatile,三个 `loader/volatile-update` 监听器
按 live 节增删工具组。另有两个 `internal/service` 监听器:settings 上下线后重挂设置页策略,webServer 换实例后重挂路由。

选它而不选另外两个看过的插件:dsh-im 的各个通道共用模块单例与按根键的 WeakMap,由第一个通道建、第一个通道拆,不改原插件就
分不出每个通道一个 fiber;dsh-connect-workbuddy 在运行时 `replace` 与开关工具太多,改写只剩把原插件包一层。prime-memory 的
缺陷则正好是 EDSL 管的那一类。审计(docs/audit/plugins/dsh-prime-memory.md)与 checker 记的:

- **S3/C2**:两个 `internal/service` 监听器按服务"此刻在不在、是哪个实例"补挂设置与路由。
- **S1**:settings、agents、agentDefaultModel、webStartup 不声明,经 `ctx.get` 或直接读属性取。
- **P3**(checker/FINDINGS.md):inject 的服务任何一个重启都重跑 apply,整个记忆引擎(数据库、Worker、计时器)重起一遍,
  `dist/util/filelog.js` 每次给 process 多加一个 `beforeExit` 监听器。

**宿主表。** 四处扩展:

- `commands` 的 put 多一种 `{ name, define }`,同 tools(10.46):值在 put 时由 thunk 交出,适配层核对名字再登记。
- `settings` 原来只能读,现在也能 put:put `{ auto }` 即 `settings.configure({ auto }, entry)`。OCaml 一侧同别的可 put 的端口,
  只读的那一面另起一个值 `settings_view`,别的插件读 settings 的地方都换成它(两个生成器的端口表同改)。策略按条目的根 fiber 记,所以适配层给端口的
  put 多传第四个参数:条目根 fiber。
- 只读端口 `webStartup`。
- 环境端口 `entryId`:读它的 fiber 所在的 loader 条目的 id(沿父 fiber 找,没有 loader 时为 null)。条目的标识同配置一样是外部
  世界的一部分。要它是因为条目:loader 不许两个条目同 id,补丁里的 `name` 只用来核对(不符就跳过这条补丁),改不了条目装的包,
  所以改写不能顶替原插件的条目 `dsh-memory`,只能停用它、另起条目 `edsl-memory`;原插件读写设置时用写死的 id `dsh-memory`
  (`dist/settings.js` 的 `MEMORY_ENTRY_ID`),设置转发者把这个参数换成程序读到的 `entryId`。

另外修了适配层 `pluginConfig` 的回答:原来对条目配置直接 `structuredClone`,配置里有 volatile 的引用时抛 DataCloneError;
改成先展开引用再复制。

**结构。** 根 `edsl-prime-memory` inject `pluginConfig`、`liveConfig` 与 `entryId`,可选读 webStartup(原插件 apply 时取
它的 trustedHosts),在只记录的假 ctx 上跑一次 `apply`,provide 私有键 `memory`:

- 假 ctx 上 `internal/service` 监听器记下不登记(必须正好两个);三个 volatile 监听器记下,由 `live` 子 fiber 代为触发。
  `ctx.inject(['settings'], cb)` 当场以设置转发者回调,`configure` 记下策略;别的 `ctx.inject` 记下,由子 fiber 重放。
- `ctx.get` 的 tools 是记录工具定义的替身(调用期也可),llm、settings 是转发者,webServer 在 apply 期间是记录路由的替身,
  之后交给子 fiber 读到的实例;agents、agentDefaultModel 交子 fiber 读到的服务(不在时 undefined)。别的名字抛错:原插件多要了什么,改写当场失败。
- apply 之后核对:监听器按配置(capture、recall 开没开)与预期逐个相同,注册的工具都在声明的工具表里,策略是 `auto: false`。

十一个子 fiber 都 local 读 `memory`:`settings`(put 策略)、`llm`、`default-model` 与 `routes`(把服务交给根,routes 另 put
`/dsh-memory/rpc`)、`agents`(同样把服务交给根,另见下)、
`commands` 与两个投影(重放 inject 回调,各 put 一个 `{ …, define }`)、`events`(15 个监听器,捕获一对在 `capture.enabled`
下、召回的 pre-step 在 `recall.enabled` 下,读的是外部读取的条目配置)、`tools`(7 个核心工具)、`live`(读 live 与 skills 两节,
按开关各起一个工具组:room、mutate、graph、ruminate、conflict 默认开,graph-admin 与 legacy 默认关,skills 另看
`skills.enabled`)。

**agents 不归根。** 原插件调用期才 `ctx.get('agents')`、`ctx.get('agentDefaultModel')`,但根若读它们,引擎就跟着它们的实例走:
真实宿主上 sessionProjections 一重启,agents 跟着换实例,第一版改写的引擎因此重起了两次(对照见下)。所以它们改由子 fiber 读。
原插件 apply 时还读一次 agents,给已经存在的 agent 补挂召回上下文(`dist/hooks/recall.js:751`),之后建的 agent 由 `agent/created`
接;改写里 apply 时 agents 是 undefined,这一步由 `agents` 子 fiber 代做:在这个根上第一次拿到 agents 时,对其中每个 agent 调一次
记下的召回上下文那个 `agent/created` 监听器。它排在 `events` 之前 spawn;两者获取之间若恰好建了 agent,那个 agent 会漏掉(原插件
在 apply 里同步地先列再听,没有这个窗口)。

所以 tools、llm、webServer、settings、commands、sessionProjections、agents 换实例只重载对应的子 fiber,引擎不重起;它们缺席时引擎照样
起来;live 节热更新时适配层重载读了它的 live 子 fiber,工具组按新值增删,引擎不知道这回事。

**测试。** `test/memory.mjs`(真实的 Cordis,宿主服务是桩,10 项):装上时工具、路由、命令、投影、设置页策略两边相同,原插件根上
有两个 `internal/service` 与三个 volatile 监听器,改写的根上没有(那两种监听器各一个,属于适配层);tools 换实例,原插件引擎
重起(memory.log 里"就绪"两次),改写一次;llm、webServer 各换一次,原插件三次,改写一次,路由在新实例上照常回答;live 节热更新
关掉 graph、打开 legacy,两边增减同样的工具,都不重起;启动时 live 里关了 graph,两边一开始就没有;capture、recall 关掉,两边
监听器一样少;没有 llm、tools 时原插件不启动,改写启动、路由在,服务出现后工具登记上;装上之前已有的 agent 两边都补挂一次召回上下文,agents 换实例后两边都不重复补挂、
引擎都不重起,卸载后撤掉;settings 换实例,策略都在新实例上;卸载后
两边什么都不留。原插件装在 `~/.cache/cordis-check/pm-orig` 或 `PRIME_MEMORY_ORIG`,check.sh 在没有时跳过。

变异检查:live 子 fiber 不触发 volatile 监听器时,热更新那一项失败。

**真实宿主上的对照**(`checker/real/run-memory.sh`,checker/FINDINGS.md):原插件的引擎每起一次多一个 `beforeExit` 监听器(P3),
用它数引擎起了几次。webServer、tools 各重启两次、llm 重启一次、llm 与 webServer 停了再回来,原插件的引擎起了 7 次,两者停着时
条目 PENDING、一个工具都没有;改写 1 次,两者停着时工具都在。live 节热更新与经管理接口(`/dsh-memory/rpc/settings-set`)写开关,
两边工具组增减相同,改写写进的是它自己的条目 `edsl-memory`。停用后两边什么都不留。第一版改写的根读 agents,sessionProjections
一重启引擎重起两次,由此改成子 fiber 读(上面"agents 不归根");llm 重启之后改写少一个 Timeout,是哪个计时器没有查清。

**没有做的。** 引擎内部的 R1(启动中途抛错泄漏 Worker)与 R2(collector 的只读句柄、模块单例)在原插件里,改写只是让它少起几次;
直接 import dsh-reference-session-collector 读它的库(S3 的另一半)照旧;客户端半侧不在范围内;没有接外部记忆服务与远程嵌入。

### 10.49 实例条目;dsh-ops 的覆盖换成 `each`(2026-12-07)

10.34 留下的缺口:成员在语言里读不到实例条目的冻结值。条目键 `s#i` 是运行时才知道的名字,声明表里没有它,
所以谓词只能写在手写程序或载荷里。10.44 记下的另一半:dsh-ops 的改写还没有换成 `each`,"哪些 agent 被哪个
模式覆盖"仍在载荷里。

**语言。** `(v <- entry)`:v 是这个子 fiber 所在实例的条目的冻结值。只能写在带作用域的子 fiber 里,即 `each` 的体与
`on ... #:scope` 的体;别处展开期报错(`bad/entry-outside.rkt`,普通反应也不行,它不依赖任何条目)。OCaml 版
`entry here (fun v -> ...)`,要反应或成员给的见证 `'s here`,所以在别处是类型错误(`bad/entry_outside.ml`)。
两版的 AST 是 `(entry x 续延)`,JS 是 `const x = yield I.entry();`,分析器记一步 `(entry)`,不查声明。

**演算。** 不需要新东西。`Intersect.v` 里带作用域的子 fiber 依赖实例的条目键 `ent e`,`Each.v` 的成员也是,所以
`entry` 就是对这个依赖的 `Read`:它总在场,读到的是提供者的冻结值。条目变了是条目键重新提供,子 fiber 随之重新
加载,这正是 10.34 说的"按谓词维持仍由 `target` 驱动"。语言层面的限制(只在带作用域的子 fiber 里)保证被读的键
确实是依赖。

**运行时。**
- `rt.js`:指令 `I.entry()`,读子 fiber 的 `scope.key` 的绑定,同 `read`(恒等逆,不入栈);不在带作用域的子 fiber 里即
  失败。`test/each.js` 的成员改用它。
- 适配层,键作用域:读 `svc(s#i)` 的冻结部分,条目重新提供时 Cordis 重载子 fiber,与 rt.js 相同。
- 适配层,宿主作用域:宿主描述多两项,`entry(ctx, 实例)` 给出条目,`changed(ctx, 实例, cb)` 报告条目可能变了。
  子 fiber 加载时取一份快照(冻结);`changed` 或每次同步时重新取,不同即撤下子 fiber 按新快照重挂(演算里的条目键
  重新提供)。`each` 的成员与 `on #:scope` 的子 fiber 都这样。第一版在撤下旧的子 fiber 之后才记新快照,撤下时同步发出的
  `internal/status` 重入同步,看到的还是旧快照,于是挂了两个;改成先记快照。
- dsh 的 agent 的条目是 `{ preset }`:agent 当前由哪个预设组合,取法同 dsh 的预设解析(`agentPresets.composedPreset`、
  会话投影、会话头),没有是 null。这两个服务与 `list` 用的 `agents` 一样是宿主的基础设施,不算程序的依赖。agent 所在
  会话的 `session/event` 报告条目可能变了。

示例 `edsl-dsh-each-preset`(两版前端):只有 minimal 预设的 agent 看不到演示工具,换预设即跟上。`test/each.mjs` 新加
5 项:宿主作用域按 `{ preset }` 挂,先建与后建的 agent 一样;会话换预设只重挂那个 agent 的成员,别的会话事件、条目没变时
不动,已结束的 agent 不再重挂;`composedPreset` 先于会话头;`on #:scope` 的子 fiber 也能读条目,别处读即加载失败;生成的
`edsl-dsh-each-preset`。

**dsh-ops 的覆盖。** 原插件每个回调里的门(`presets/builtin.js` 的 `modeGate`)看 agent 的预设是不是这个模式的预设
(`consumer/identity.js` 的 `presetOf`;没有预设登记处时,没有预设的 agent 归 standard),门放行、而且 ownership 表认它
是这一行时,回调才 attach:建 `agent.ctx.plugin` 子 fiber、按 agent 起运行时、登记工具与共享文件的租约。判断与机制
缠在一起,机制(租约、按 agent 的运行时、ownership)都是原插件的代码,搬不进语言。所以只搬判断:

- 外层 `edsl-ops` 在 spawn 十一个部件之后 `each agent (g)`:成员读条目 `v`,预设是哪个模式的就获取那个模式的资源
  `cover`(`e` 是 root 资源);外层读到的 `agentPresets` 缺席时,没有预设的 agent 获取 standard 的。
- `cover` 在引擎的覆盖表里登记 (模式, agent),释放时撤下,两边都在模式表的总线上发 `dsh-ops/modes`。
- 引擎给每个 consumer 的 ctx 换上覆盖表的视图作 `agentPresets`:`composedPreset` 对覆盖到的 agent 答这个模式的预设,
  别的答一个不属于任何模式的名字。原插件的门照原样算,算出的就是程序的判断;总线上的通知让各回调照原样重新协调。

挂不挂由程序决定,怎么挂仍由原插件做。会话换了预设,成员按新条目重新加载:旧模式的 `cover` 释放,那个模式撤下工具;
新模式的获取,挂上。外层的 `agent/created` 监听器因此多一个(`each` 靠它得知新 agent),每个 agent 的成员另听它会话的
`session/event`。

**测试。** 形状替身 `test/fixtures/ops-shape/` 的门改成原插件的样子(`presetOf` 与 `modeOf`,总线与换预设时重新协调),
桩宿主的 agent 带会话头的预设。`test/ops.mjs`(11 项)新加:五个 agent 各选一个预设时,每个回调只挂它模式的那个 agent,
没有预设的谁也不挂;换预设即换模式,选了不属于任何模式的预设即谁也不挂;没有预设登记处时没有预设的 agent 归 standard,
登记处回来即撤。`test/ops-win.mjs`:每个 agent 只由它的模式挂(standard、cordis 各 4 个回调,其余 3 个)。变异检查:把生成
程序里 minimal 的谓词改成别的名字,`test/ops.mjs` 失败(判断确实来自程序,而不是替身自己从会话头读到的);`cover` 释放时
不撤覆盖表,换预设那一项失败。

**在真实宿主上**(`checker/real/run-ops.sh life`,场景多了一步:a1 从 standard 换到 ptc 再换回;cordis 与 standard 的工具
相同,换到 cordis 看不出换没换,第一次跑就是这样,所以改成 ptc):

| 步骤 | 原插件 | 改写 |
|---|---|---|
| 五个 agent | standard、cordis、minimal 17 个 `ops_*`,ops-ptc、ptc 18 个 | 逐个相同 |
| a1 换成 ptc | 18 个,多了 `ops_batch`、`ops_load_sdk`,没有 `ops_discover_tools` | 同 |
| a1 换回 standard | 17 个,回到 `ops_discover_tools` | 同 |
| 停用、再启用、停用再启用、最后停用 | 同 10.27 | 同 10.27;诊断一直为空 |
| 段名 `mode-ptc` 被占时启用 | a5 仍有 18 个(10.27 记的泄漏) | a5 没有 `ops_*`,ptc 的子插件 FAILED |

监听器的差别:改写多一个 `agent/created`(`each` 的),每个 agent 的成员各多一个 `session/event`(条目可能变了)与
`agent/disposed`(实例结束即撤成员);其余与 10.27 相同。

**还没做的。** 按开关拆开的键(10.35):模式的开关决定 consumer 挂哪些回调,程序仍是默认配置下的图。这一条在 10.53
做了。

### 10.50 生成时的抽象(2026-12-08)

语言里没有抽象手段:插件文件只能写 `define-plugin`,体里没有函数、没有 `define-syntax`。重复的结构于是只能
手抄,或者像 dsh-context、dsh-ops 那样由仓库里的 Racket 生成器(`gen-program.rkt`)写出来,生成段落圈在标记里,
`--check` 核对没被手改。生成器是普通 Racket,能写任何东西,它的输出才过检查;读程序的人要同时读生成器和输出。

**原则。** 抽象只存在于生成时:模板在展开期按语法代入,展开完的程序里没有模板,AST、分析、JS 与手写的逐字
相同。模板体只能用这门语言本身写,不开放 `define-syntax`,也不开放生成时的 Racket 计算。安全性不靠限制参数的
种类:模板体代入之后照常过所有检查(键的声明、端口形状、作用域、`entry` 的位置、分析器),写得出的就是手写也
写得出的。所以模板只省抄写,不增加表达力;这正是要的,语言的保证(程序检查不了结果、依赖都声明了)不变。

**形式。**

- 语句模板 `(define-template (名字 参数 ...) 语句 ...)`,写在模块顶层;在语句的位置调用 `(名字 实参 ...)`,
  展开成体里的语句,接在调用处之后的语句前面。参数要么是一个名字,代入任意语法(变量、表达式、键名、字面量);
  要么写成 `(b ...)`,是语句块,实参写成 `((s ...) ...)` 的一个括号,体里 `b ...` 处展开。
  ```racket
  (define-template (cover e g mode) (resource "dsh/ops/cover.cjs" e mode g))
  (define-template (cover-when v e g mode) (when (eq? (field v preset) mode) (cover e g mode)))
  ```
- 字面量表 `(define-literal 名字 (字面量 ...))`,字面量是字符串、整数或布尔。
- 生成时循环 `(for-literal ([m 表]) 语句 ...)`:表是 `define-literal` 的名字或写出的字面量列表,对每个字面量把
  `m` 代入语句、依次展开。不能对运行时的值循环,表不是字面量即报错。
- 生成时选择 `(case-literal m [(字面量 ...) 语句 ...] ... [else 语句 ...])`:m 代入后要是字面量,按它选一组语句,
  别的组不进入程序。与 `platform-case`(10.28)同类:选择在生成时做,输出里没有分支。没有匹配的子句也没有
  else,展开期报错。

**规则。**

- 卫生:模板体里绑定的变量(`(x <- read k)` 的 x)是模板自己的,捕获不了调用处的同名变量,调用处也看不见它;
  体里用的变量都要是参数,否则展开期是未绑定的名字。要让调用处用模板绑定的变量,把这个名字作为参数传进去、在
  体里写在绑定的位置:它就是调用处的名字,作用到调用处其后的语句。
- 不许递归:只能调用定义在调用处之前的模板。模板体里是定义在这个模板之前的,插件体里是定义在这个插件之前的;
  调用自己或之后定义的模板展开期报错。所以展开总会停,展开的深度不超过模板的个数。
- 实参个数要与参数相同;模板名不能当实参传(模板不是值)。
- 只在本模块:模板与字面量表不导出,别的插件文件用不到。跨文件共享以后按需要再定。
- 报错:代入后的检查报错时,位置是模板体里的那一处,消息后面附上展开栈(哪个模板、在哪一行调用的)。source map
  里,模板展开出的语句指向模板体;插件的位置仍是 `define-plugin` 那一行。

**OCaml 版。** OCaml 前端本来就是 OCaml 程序,插件体是普通的表达式,函数与列表就是它的生成时抽象,不需要新
形式:`List.fold_right` 代替 `for-literal`,`match` 代替 `case-literal`。两版的一致仍靠输出逐字比较。

**验证。** 用模板重写已有的生成段落,输出逐字不变;反例:模板递归、调用之后定义的模板、对不是字面量表的名字
循环、`case-literal` 选不是字面量的值、模板体里写 Racket(`displayln`)、实参个数不对、展开出未声明的键、体里用了
不是参数的变量、模板当实参传。

**有意不做的。** 不开放 `define-syntax` 与生成时的 Racket 计算(只有拼接:插件名,以及第 3 步的字符串字面量);模板不能当参数
传,没有高阶模板。需要更多时先看实际的程序缺什么。

**步骤。**
1. 语句模板、字面量表、`for-literal`、`case-literal`;dsh-ops 外层 `each` 里按模式获取 `cover` 的那几行改用它们写。
2. 插件模板:`define-plugin-template`,插件名由片段拼接(`#:name (edsl-ops- 片段)`),顶层的 `for-literal` 展开出
   多个插件。
3. 用插件模板改写 dsh-context 与 dsh-ops 的生成段落,退役两个 `gen-program.rkt`。

**第 1 步。** `lang.rkt` 的模块顶层接受 `define-template` 与 `define-literal`(展开成 `define-syntax`,值是展开期的
记录),语句里认模板调用、`for-literal`、`case-literal`。代入是自己写的语法遍历:模板体先加一个新的宏作用域(卫生),
再把参数换成实参;体里的每个语法节点带上展开栈(语法属性),实参不带,所以实参里的模板调用仍按调用处的规则查。
`raise-syntax-error` 在 `lang.rkt` 里包了一层,消息附上节点带的展开栈。语句的最后一个子句接住别的一切,报"不是这门
语言的语句",位置是那条语句(原来是 `stmts1: bad syntax`,位置在 `lang.rkt` 里)。

正例 `racket/tmpl/with.rkt` 用了全部四种形式:体里绑定变量的模板(调用处其后的同名变量不被捕获)、绑定参数、语句块
参数、模板体调用之前的模板、`case-literal` 选 `for-literal` 的变量、写出的字面量列表。`tmpl/hand.rkt` 是手写的展开,
check.sh 比较两者的 AST、分析、JS,逐字相同;`with.js` 的 source map 指向模板体里的语句。反例是 `bad/tmpl-*.rkt`
九个(见上面的验证),都在展开期被拒;`bad/tmpl-key.rkt` 的消息要带"展开自 模板 tool, 第 6 行调用"。

**第 2 步。** 插件模板:
```racket
(define-plugin-template (tool-plugin n (extra ...))
  #:name (tmpl-tool- n)
  #:inject (config tools extra ...)
  (tool n))

(tool-plugin "solo" (agents))
(for-literal ([n names]) (tool-plugin n ()))
```
`#:name` 之后是 `define-plugin` 的选项与语句,原样代入,所以依赖列表也能由参数给(语句块参数接在 `#:inject` 里)。
名字由片段拼成:片段是名字、字符串或整数,代入之后拼接,拼出别的东西(如 `(field c a)`)即报错;写成一个名字即它本身。
插件模板只能在模块顶层调用,顶层也可以写 `for-literal`;`(spawn (片段 ...))` 按拼成的名字 spawn。语句模板写在顶层、
插件模板写在插件体里,都报错。规则同语句模板:卫生、只能调用之前定义的模板(顶层调用写在定义之前时,Racket
按顺序展开顶层,报的是未绑定的名字)、插件模板体里调用的语句模板要定义在插件模板之前。两次调用拼出同一个名字是
同一个名字定义了两次,位置在后一次调用。展开出的插件的位置(分析报告、source map 的插件头)是调用处。

实现上,模块的插件表不能再从顶层形式里直接读出(模板展开之后才知道有哪些插件):`define-plugin` 展开时把名字记进
展开期的表(每个模块的展开期状态是新的),`#%module-begin` 在末尾放一个宏,展开到它时顶层都已展开过,由它写出
`plugins` 与 `provide`。插件模板与语句模板、字面量表一样是 `define-syntax` 的展开期记录,插件模板的记录同时是宏,
所以顶层的调用由 Racket 照常展开;另两种写在别处时报错说明该写在哪里。

正例接在 `tmpl/with.rkt` 后面:插件模板拼名字、语句块参数接进 `#:inject`、体里调用语句模板、顶层 `for-literal`
展开出三个插件、`spawn` 拼成的名字;`tmpl/hand.rkt` 照样手写,输出逐字相同。`test/sourcemap.js` 认插件头指向模板
调用。反例多五个:`bad/tmpl-plugin-body.rkt`、`tmpl-stmt-top.rkt`、`tmpl-plugin-later.rkt`、`tmpl-name.rkt`、
`tmpl-dup-name.rkt`。

**第 3 步。** dsh-context 与 dsh-ops 的 Racket 程序改用模板写,两个 `gen-program.rkt` 与共用的 `gen-region.rkt` 删掉,
`racket/dsh.rkt` 与 `ocaml/dsh_plugins.ml` 里不再有生成段落的标记。两个平台的 AST、分析、JS 与改写前逐字相同,只有
source map 变了;`racket/dsh.rkt` 少了约 790 行。

- dsh-context:十八个子 fiber 是两个插件模板的调用,一次调用一行,次序即原插件 inject 的次序,实参是名字后缀、回调的
  序号、依赖、可选依赖、路由的末段、提示段(`context-part`);只获取资源、不登记什么的两个是 `context-quiet`。外层
  `edsl-context` 只有一个,照原样写。
- dsh-ops:部件按家族写成插件模板:文件工具与工具发现(`ops-native`)、ptc 两个模式(`ops-ptc-mode`)、替换官方工具
  (`ops-replace` 两个平台都有,`k` 在 Linux 与 Windows 上不同,用 `platform-case`;`ops-replace-win` 只在 Windows 上),
  共用的体是语句模板 `replace-part`;一个监听器是语句模板 `listen`。Windows 上每个 consumer 的 Bash 一组是顶层的
  `for-literal` 对模式表展开:工作区准备、会话 Bash、它的三个子部件、提示段,ptc 与 ops-ptc 多一个工作区准备
  (顶层的 `case-literal`)。预设、运行时设置与外层各只有一个,照原样写。`platform-case` 选完不留痕迹,所以模板体里
  用它与原来只在变化的部件里用,输出相同。
- OCaml 版本来就是函数(`context_child`、`ops_part`)加数据,标记去掉之后照常手写。两版一致仍靠输出逐字比较。

为此语言多了三样,都只在生成时:
- 模板体里 `(子形式 ...)` 对子形式里的语句块参数逐个展开(同 `syntax-rules`),同一个 `...` 里的参数要一样长:
  `(deps <- read deps) ...`、`(record [deps deps] ...)`。依赖的变量就用依赖的名字(卫生保证它不与模板自己的变量冲突)。
- 拼成的字符串字面量 `(literal-append 片段 ...)` 与 `(literal-join 分隔 片段 ...)`,片段是字符串、整数或名字(取名字
  的文字):`(literal-join "," deps ...)` 是依赖组,`(literal-append "consumer-" mode)` 是 owner。叶子语句(`put`、
  `provide`、`resource`、`ext`)展开时先折成字面量,端口形状等检查看到的就是字面量;别处(条件)在表达式里折。片段
  不是生成时的字面量(如 `(field c x)`)即报错。名字片段取文字,不是变量的值:拼出来的总是字面量,读不到运行时的值。
- 顶层的 `case-literal`,同语句里的。

外层的 injects 清单(每个部件的 owner 与依赖组,按平台)仍照原样写在外层,与部件的调用重复;原来生成器从同一张表
算出两者。两边不一致时引擎在获取时核对失败,测试里也会失败,所以没有为了消掉这处重复再加形式(要的是生成时对
调用的列表做遍历,即模板能当数据传)。

测试:`tmpl/with.rkt` 多了 `reader` 模板(`(子形式 ...)`、两种拼接、条件里的拼接、顶层 `case-literal`),`hand.rkt`
照样手写;反例 `bad/tmpl-ellipsis.rkt`(同一个 `...` 里长度不同)、`bad/tmpl-append.rkt`(拼运行时的值)。

dsh-ops 的生成器改为输出
```racket
(define-literal ops-modes ("minimal" "standard" "ptc" "ops-ptc" "cordis"))
(define-template (cover e g mode) (resource "dsh/ops/cover.cjs" e mode g))
(define-template (cover-when v e g mode) (when (eq? (field v preset) mode) (cover e g mode)))
...
    (each agent (g)
      (v <- entry)
      (for-literal ([m ops-modes]) (cover-when v e g m))
      (when (not (present? a)) (when (not (present? (field v preset))) (cover e g "standard"))))
```
两版的 AST、分析、JS 与改写前逐字相同(OCaml 版没动);变的只有 source map 与分析报告里的行号。

### 10.51 分析器报出经过否定的环(2026-12-08)

10.33 留下的:带谓词的贡献经过否定成环时,运行时读这些名字得 `unstratified`,分析器却不看守卫,写程序时看不出来。

**报什么。** 链接期对每个贡献键,取程序里静态可见的全部贡献(每个 `put` 位置一份,反应里的也算;端口与作用域端口
不是贡献键),照 `rt.js` 的 `effective` 同一个算法分层:节点是公开名 `x`,或私有名 `x (in 插件)`(私有名的守卫只看
本标记,静态的标记取插件名;同一插件的几个实例结构相同,合成一个节点不会造出假环);一份贡献的节点依赖它守卫里的
各个原子,奇数个 `not` 之下是负边;秩封顶节点数加一,到顶的是坏节点。有坏节点时,每个见证环报一行:

```
unstratified tools: x -not-> y -not-> x (by left, right) (also: z)
```

环上的箭头标出负边,`by` 是环上节点的贡献者,`also` 是依赖这个环的别的坏节点。见证环按负边 (起点, 终点) 的名字次序挑:
起点是坏节点、还不在已报的环上、终点能走回起点的,取终点到起点的最短路(BFS,邻接按名字次序);一个键上几个互不相干
的环各报一行。`explain.rkt` 写成作者的话,级别是注意:

> 注意: 往 tools 登记的 x、y 的条件经过 "没有" 互相依赖 (x -not-> y -not-> x, 由 left、right 登记): 这几份贡献同时在场时
> 谁都不生效, 读这些名字得到 unstratified, 依赖它们的 z 也是. 这不会让任何插件失败; ……

**为什么是注意,不是错误。** `unstratified` 是值,与 `conflict` 同类,不让任何 fiber 失败(10.33);分析器的错误只留给
演算里会失败的情形(`EUnresolved`、成环的依赖等)。而且静态的多重集是上近似:不同分支里的贡献可能从不同时在场,
报出的环在运行时未必出现,所以说"同时在场时"。反过来,只看写成字面量的 `name`、`public` 与 `when`,守卫有一处不是
字面量的贡献当作没有原子:只会少报,不会多报。只有正条件的环不报(最小不动点良定,10.33)。

**实现。** 两版前端的分析值都多了列表的结构(原来 `list` 是不透明的),守卫的 `all`、`any` 要它;Racket 版在
`sym.rkt` 的 `unstratified`,OCaml 版在 `interp.ml`,算法、次序与写法相同,两版的 `.analysis` 逐字相同。

**测试。** 新的一组插件 `racket/guards.rkt` 与 `ocaml/guards.ml`(check.sh 比较两版的 AST、分析、JS、报告):分层的
否定(没有 exa 时 ls 用 plain)、只有正条件的环、公开名经过否定的环(`y` 的守卫是 `all`)与依赖它的 `z`(`any`)、
一个插件里私有名的环、守卫不是字面量的贡献。报出两行,不报的三种都不报。`test/guards.js` 把生成的 JS 装进 `rt.js`:
这组贡献都无条件在场,静态的多重集就是运行时的,报出的五个名字读出来恰好是 `unstratified`,别的名字都不是。

### 10.52 分析器检查私有条件只提私有名(2026-12-08)

10.33 与 CONTRIB.md 第 4 节留下的:`Ext/GHygiene.v` 证明私有名的读取与别的插件的贡献可交换,对象是读取换成 `hread` 的服务 `GH`;
它与真实的 `GContrib` 读法相同要靠私有贡献的守卫只提私有名(`GuardsOwn`,`hread_closed`),执行之间的对应没有证。守卫提到公开名时,私有名生效与否随别的插件往那个公开名登记而变,不只由本插件决定。

**报什么。** 链接期对 10.51 收集的同一组静态可见的贡献,每个(贡献键,私有节点)若守卫里有公开名,报一行:

```
guard-public tools: r (in peek) has exa
```

列出守卫提到的全部公开名(排序、去重,同一私有名几处 `put` 的合在一起)。`explain.rkt` 写成作者的话,级别是注意:

> 注意: peek 往 tools 登记的私有名 r 的条件提到了公开名 exa: r 生效与否随别的插件往 exa 登记而变, 不只由 peek 自己的贡献决定. ……

注意而不是错误,理由同 10.51:这不会让任何插件失败,运行时照 `gresolve` 求值;只是失去了"私有名只由本插件决定"。
`when "exa"` 是公开名的简写,私有名要写 `{ has: 名字, public: #f }`。只看写成字面量的守卫,与 10.51 相同:只会少报。

**实现与测试。** Racket 版 `sym.rkt` 的 `guard-public`,OCaml 版 `interp.ml` 的 `guard_public`,两版把 10.51 的收集
拆成共用的 `static-contribs`(多带守卫里的公开名与是否私有)。`guards` 这组插件多了 `peek`:私有名 `r` 的条件是
`exa`(报),`s` 的条件只提私有名 `r`(不报)。`test/guards.js` 对照运行时:报出的只有 `r (in peek)`,装上全部插件时它
生效,少装 `exa` 时它缺席。两版的 `.analysis`、报告逐字相同;别的示例(examples、dsh、layers)没有报出这一行。

### 10.53 dsh-ops 按模式开关拆开(2026-12-08)

10.49 留下的:模式的开关(`<模式>.enabled`、`bash`、`hidePwsh`、`hideOfficialTools`、`dynamicTools`、`residentTools`
与 `global` 里的同名项)决定 consumer 挂哪些回调,改写的图却只是默认配置下的那一张。

**先在真实宿主上量原插件**(`checker/real/make-ops-switch.mjs`,`run-ops.sh switch`)。五个 agent 各选一个预设,运行时
改 `standard.enabled`、`ptc.dynamicTools`、`global.hideOfficialTools`,再带着开关关掉的配置重装,每步记 fiber、根 fiber 的
版本号、监听器、提示段与每个 agent 的工具:

| 步骤 | 原插件的根 fiber | 结构 | 工具 |
|---|---|---|---|
| 关 `standard.enabled` | 重挂 | fiber 18 → 16,少了 `mode-standard` 段 | 不变 |
| 关 `ptc.dynamicTools` | 重挂 | 不变 | ptc 的 agent 少 17 个 `ops_*` |
| 关 `global.hideOfficialTools` | 重挂 | fiber 18 → 16,监听器少 10 个 | 不变 |
| 带着开关关掉重装 | 新挂 | 与运行时关掉之后逐项相同 | 同 |

两点。第一,结构只由当前配置决定,与怎样走到这个配置无关,所以拆开之后每一种配置都可以按"那份配置下的图"来写。
第二,开关在 Config 里都标了 volatile,可原插件每改一次都整项重挂:dsh 的 loader 只在 Config 是 Schemastery 时
(`schema['~standard'].vendor === 'schemastery'`)才认 volatile 标记,dsh-ops 0.5.5 的 Config 是自己写的描述
(vendor `dsh-ops`),于是 `equalExceptVolatile` 不成立,走的是重挂(checker/FINDINGS.md)。

**结构规则**(读 `index.js`、`presets/builtin.js` 的 `applyResolvedMode` 与 `presets/defaults.js` 的 `MODE_PLANS`,
形状替身照样实现,真实宿主上的测量与之一致):

- 原生工具一组(standard、cordis):`enabled && residentTools`;
- 发现工具(minimal、standard、cordis):模式与 `global` 的 `dynamicTools` 都开,且 `discovery.enabled`,与 `enabled` 无关;
- ptc 的那一部分(ptc、ops-ptc):`enabled`;
- Linux 的替换:`enabled` 且模式与 `global` 的 `hideOfficialTools` 都开;
- Windows 的 Bash 一组(工作区、bash 与三个嵌套、提示):`enabled` 且两处的 `bash` 都开;替换是
  `enabled && ((hideOfficialTools && nativeFiles) || (hidePwsh && bash))`;ptc 在它那部分之前多一步工作区准备。

一个 consumer 里的回调按次序编号(`k`),前面的部件不挂,后面的号就前移。所以同一个回调在不同配置下的号不同,
这几处要两种部件:`*-discovery` 与 `*-discovery-0`、`*-replace`(Linux,k0)与 `*-replace-1`(Windows,k1)、
`*-workspace-2` 与 `*-workspace-2-0`。

**拆法。** 五个 consumer 不再随原插件的 apply 一起跑。引擎的根资源只跑原插件与 runtime-settings,原插件挂
`consumer-*` 的那一步改成记下名字(诊断用)。每个模式一个包装插件 `edsl-ops-<模式>-mode`:

- 经外部读取读 `pluginConfig` 的四节:这个模式那一节、`global`、`discovery`、`other`;
- 用它们获取新资源 `consumer`(`dsh/ops/consumer.cjs`):照 `index.js` 的样子合并配置、算出有效模式,在假 ctx 上调
  原插件的 `applyResolvedMode`,释放时撤下;
- 经私有键 `opsmode` 把句柄交给这个模式的部件;
- 按上面的规则决定 spawn 哪些部件(`case-literal` 按模式,里面 `platform-case` 按平台)。

部件认领 consumer 记录里的回调,两个部件认领同一个回调即失败,`unclaimed()` 列出没人认领的回调。规则写错时,
多 spawn 的部件找不到回调,少 spawn 的回调落在 `unclaimed` 里,两头都看得见。

配置要走 volatile 路径,改写的 `index.mjs` 另导出一个 Schemastery 的 `Config`(从宿主的 `@deepseek-ai/schemastery` 取),
开关都是 `boolean().default(true)` 并标 volatile。这样 loader 只发 `loader/volatile-update`,适配层只重载外部读取的回答
变了的 fiber(10.45):改了一个模式那一节,只有那个模式的包装重新获取 consumer;改了 `global`,五个包装都重新获取。
外部读取的请求多了 `default?`(`configOf` 在值缺席时回答它),各节缺席时读到 `{}`。

Racket 版用模板写(`if-on`、`when-on`、`when-dynamic`、`if-shell`、`native-parts`、`shell-parts` 等,10.50),
`ops-mode` 一个插件模板对五个模式 `for-literal`;OCaml 版是同名的函数。两版在 Linux 与 Windows 上的 AST、分析与 JS
逐字相同。

**测试。** 形状替身挪到 `test/fixtures/ops-shape/`,多了原插件那几个内部模块(`settings/merged.js` 等)的同名文件,
按规则实现 `applyResolvedMode`,并数每个模式被 apply 几次。`test/ops.mjs`(15 项)新加四项,都经真实 Cordis 的
`loader/volatile-update`:关 `standard.enabled` 只重挂 standard(发现工具前移成 k0),关 `global.hideOfficialTools` 撤下两个
替换,清空配置回到默认,关 `ptc.dynamicTools` 只重新 apply ptc。`test/ops-win.mjs`(5 项)新加:关 `global.bash` 撤下
各模式的 Bash 一组,替换与 PTC 的工作区准备随之前移(`-replace-1` 换成 `-replace`,`-workspace-2` 换成 `-workspace-2-0`),
再开回来全部回到原样。变异检查:替身的规则与程序不一致时、程序里某个部件的号写错时,测试都失败。

**在真实宿主上**(`run-ops.sh switch`,同一场景,原插件与改写):

| 步骤 | 原插件 | 改写 |
|---|---|---|
| 默认 | fiber 18,段 7,工具 57/54/56/24/56 | fiber 33(多出包装、`each` 的成员,同 10.49),段与工具相同 |
| 关 `standard.enabled` | 整项重挂;少 `mode-standard` 段 | 根 fiber 不动;只有 standard 的原生、替换撤下,发现工具换成 `-discovery-0`;段与工具相同 |
| 关 `ptc.dynamicTools` | 整项重挂;ptc 的 agent 少 17 个 `ops_*` | 根 fiber 不动,ptc 的 consumer 重新获取;工具相同 |
| 关 `global.hideOfficialTools` | 整项重挂 | 根 fiber 不动;只撤 standard、cordis 的替换 |
| 开回、带着开关关掉重装 | 与运行时关掉之后相同 | 同;诊断(未声明、越界、未认领)一直为空 |

监听器的差别与 10.27、10.49 相同:原插件的 `dsh-ops/modes` 与 `internal/dispatch` 在改写里是引擎的总线与
`tools/change`,改写的外部读取多一个 `loader/volatile-update`。

**Windows 的真实宿主(2026-12-23,`run.ps1`,同一场景)。** 结果与 Linux 一致:15 步里 75 次工具清单(每步五个 agent)两边
逐项相同;改写的根 fiber 一次没重挂(版本号一直是 `0:41`),原插件每改一次开关都整项重挂;诊断(未声明、越界、未认领)一直为空。
提示段的集合每步相同,只差原插件给重名段发的序号后缀(如 `discovery-tools:2` 对 `:5`、`mode-ptc` 对 `mode-ptc:3`):后缀由原插件
模块里的计数器发,改写每重新获取一次 consumer 就加一,旧段已撤,数目不变。条目配置两边写法不同(原插件的 Config 不是
Schemastery,loader 存整份;改写的 Config 是 Schemastery,只存改过的项),同 Linux。

**还没做的。**重载的粒度是一节配置,不是
一个开关:改了 `global` 的任何一项,五个 consumer 都重新获取,哪怕它的结构不变(比如 `ptc.dynamicTools` 只改工具)。
`other.pwsh7Link` 只影响有效模式的计算,标了 volatile,但没有单独测。

### 10.54 dsh 宿主与非 EDSL 插件在 SES lockdown 下(2026-12-08)

11 第 5 条留下的:10.24 只试了 rt.js、真实的 Cordis 与三个改写的插件,dsh 宿主本身与原样的插件能不能在
lockdown 之后的 realm 里跑,当时说本仓库测不了。真实宿主的线束(`checker/real`)其实可以测:宿主的 node 命令行
加 `-r lockdown-host.cjs`(`HOST_NODE_ARGS`),在宿主的任何模块加载之前 lockdown。选项同 `test/ses/lockdown.cjs`
(`overrideTaming: 'moderate'` 等),`SES_EVAL`、`SES_OVERRIDE` 可以改 `evalTaming` 与 `overrideTaming`;ses 1.15.0。

场景 `make-lockdown.mjs`:B 类那 8 个插件加上 dsh-ops,装上后记 realm 状态(`realm`:`lockdown`、`harden` 在不在,
哪些原型冻结了)与每个条目里不是 ACTIVE 的 fiber(`faults`);建一个 standard 的 agent,记工具、路由、提示段,
跑一轮;再逐个停用、启用这 9 个插件(`restartEach`),每次记不是 ACTIVE 的 fiber。同一场景先不 lockdown 跑一遍作对照。

| | 不 lockdown | `evalTaming` 默认 | `unsafe-eval` + `moderate` | `unsafe-eval` + `severe` |
|---|---|---|---|---|
| 宿主 | 起来 | 起不来 | 起来,原型冻结 | 起来 |
| 9 个插件 | 都 ACTIVE | — | dsh-im 导入失败,其余 ACTIVE | 大批工具 FAILED |
| agent 的工具 | 97 | — | 42 | 0 |
| 路由 | 338 | — | 337 | 324 |
| 逐个重启 | 没有新的失败 | — | 没有新的失败 | 失败随之重现 |

三处不兼容,都不在 Cordis 的生命周期里:

1. **eval。** `cordis-plugin-loader` 求 YAML 里 `!!js` 表达式用的是 `new Function("ctx", "expr", "with (ctx) { return eval(expr) }")`,
   在模块顶层。SES 默认的 `safe-eval` 把 `Function` 换成严格模式的求值器,`with` 是语法错误,宿主在加载 loader 时就退出。
   只能用 `unsafe-eval`,也就放弃了 SES 对 eval 的约束。
2. **override mistake。** 冻结 `Object.prototype` 之后,给普通对象赋值 `constructor` 会因为原型上的同名属性只读而抛错。
   `moderate` 只修 `Object.prototype` 的 `toString` 与 `valueOf`。踩到的有两处,都在依赖里:axios(`reduceDescriptors` 把
   描述符逐个赋给一个普通对象,其中就有 `constructor`),dsh-im 因此导入失败;domino(`NodeFilter.js`),宿主自带的
   `dsh-tool-web` 因此导入失败,于是 agent 的预设组合报 `tool-web: never started`,预设里的工具一个都没登记,
   agent 只剩全局登记的 42 个(记忆、远程、团队任务等),内置的 bash、read、edit 与 dsh-ops 的 `ops_*` 都没有。
3. **`severe` 反过来坏了宿主。** `severe` 把原型上的数据属性都换成访问器,`constructor` 的赋值不再抛错;可宿主的
   `dsh-tools` 判断"普通 JSON 对象"时要 `Object.prototype` 的 `constructor` 是数据属性(`hasIntrinsicConstructor` 读
   `descriptor.value`),换成访问器之后所有工具的 schema 都被拒(`unsupported JSON schema: schema must be a schema object`),
   agent 一个工具都没有。

第 2、3 条是同一个属性的两个要求:依赖要它可以被遮蔽,宿主要它是数据属性。ses 的 `overrideTaming` 只有 `min`、
`moderate`、`severe` 三档,没有一档同时满足。所以答案是:**不改代码就不行**。要接受 lockdown,宿主要去掉 loader 里的
`with`(比如把表达式求值放进 Compartment),`dsh-tools` 的判断要容许访问器形式的 `constructor`(或者改判原型本身),
依赖里的 override mistake 要靠 `moderate` 加上 `constructor` 一项,这需要 ses 支持自定义的修复表,或者依赖自己改。

除此之外,lockdown 下没有看到别的问题:`moderate` 下另外 8 个插件照常 ACTIVE,逐个停用再启用没有新的失败,
进程级状态的计数与对照相近(`globalThis` 多出 lockdown 装上的几个名字)。这只说明加载与生命周期这一层;没有跑业务路径(没有模型,agent 的一轮只到
"no provider/model")。

这对 11 第 5 条的意思:运行时隔离若要用 SES,整个 realm 的 lockdown 不是插件作者一方能决定的,宿主先要能在
lockdown 下跑。EDSL 一侧(rt.js、适配层、改写的插件)在 10.24 已经可以,卡住的是宿主与它的依赖。

### 10.55 在 dsh 0.3.0-rc.4 上重跑真实宿主(2026-12-22)

10.21 起各改写的真实宿主对照原先都在 dsh `0.2.2-rc.5`(Core 是上游 rc.11)上跑。这里把全部 38 个场景(36 个加 qq 一对)在 `0.3.0-rc.4` 上重跑,并用同一版驱动在 `0.2.2-rc.5` 上再跑一遍作对照(`checker/real/README.md` "第三个宿主")。0.3 带的 Cordis 就是本文的基准(dsh `9e7a095`)。dsh-pet、dsh-ops、dsh-agent-compare、dsh-plugin-wallpaper-engine、dsh-skills-manager、dsh-onebot-qq、dsh-genui、dsh-prime-memory 声明的 dsh 版本不含 0.3,靠 `ALLOW_RISK=1` 的版本豁免才装得上。

结论:没有一个改写在 0.3 上比原插件差。两个宿主之间的差异分成三类。

| 类 | 场景 | 0.3 上看到的 | 原因 |
|---|---|---|---|
| 无差异 | demo、p2-demo、gate、whale、dns 三个、pet、deep-view、wallpaper-engine、onebot-qq | 除监听器表、index-inject 表的大小、epoch 计数外相同 | |
| 宿主语义变了 | genui、ops-life 的"段名被占" | 驱动先占段名,插件照常 ACTIVE,段叠在驱动的上面 | 0.3 起同名提示段叠放(同一作用域里后登记的生效),不再抛 `is already registered`。原插件与改写一样 |
| 原插件与宿主 API 不兼容,改写一并继承 | wmcp | restrict 不生效,agent 看得见 `windows_desktop` | 原插件的 `denyFor` 调 `tools.schemas()`,0.3 没有这个方法。改写复用原插件的引擎 |
| | context | 每个阶段 2 个 fiber FAILED `Cannot read properties of undefined (reading 'bind')` | 原插件不加检查地 `sessionProjectionCache.cachedSnapshot.bind(...)`,0.3 没有 `cachedSnapshot` |
| | ops-life、ops-switch | `cannot get property "root" without inject`,另有 `tools.executable is not a function` | 原插件对真实的 ctx 写 `ctx.root ?? ctx`(rc.12 起根是符号键,经代理读 `root` 抛错),并调 0.3 没有的 `tools.executable`。改写的引擎给原插件的假 ctx 已经是真实的根(`engine.cjs`),报错来自原插件拿到的宿主 ctx。改写拆成的 fiber 更多,所以 FAILED 的个数比原插件多 |
| | memory-compare | 投影读数 ×0 | sessionProjections 的接口变了,原插件与改写一样 |
| | image-gen | POST 答 503 `forbidden` | 原插件的准入在有 `connection` 时调 `connection.requestRejection(req)`,0.3 没有这个方法,抛错被它转成 503。改写的路由仍是原插件的 |
| | agent-compare、skills-manager | GET 由 403 变 400;技能 provider 多了宿主自带的两个 | 宿主的回答与自带内容变了,原插件与改写一样 |
| 原插件的"晚到即永远不"在 0.3 的启动次序下露出 | token-diet | 原插件首次装上时没有载体,插件重启后才有;改写首次装上就有 | 0.3 的 `connection.rpc.handle` 改为从调用者的 ctx 取 webServer;启动时 connection 先于 webServer 就绪,原插件这一次登记失败,退到 webServer 路由时 webServer 也还没就绪,之后不再重试(这正是 `token-diet-late-webserver` 要看的缺陷,0.2.2 上只在 webServer 停用再启用时出现)。改写的载体子 fiber 把 webServer 当作依赖(10.38),等它到了才登记 |
| | qq-questions | 原插件首次装上时工具 0/1,重载后 1/1;改写始终 1/1 | 原插件不声明 tools,按 apply 那一刻它在不在登记工具(10.47 的 C2),0.2.2 上 tools 重启后工具就丢了;0.3 启动时 tools 晚于它就绪,同一个缺陷在首次装上时就出现 |

改写这边只改了一处注释:`runtime/dsh.js` 里 `connection` 的 RPC 通道原先写"rpc.handle 经 connection 服务自己的 ctx 解析 webServer,第三方调用者一律抛错",那是 0.2.2 的行为;0.3 改为用调用者的 ctx,调用者 inject 了 webServer 就直接成功,退回 `register(ctx, ...)` 的分支在 0.3 上用不到。

### 10.56 资源自己结束、重连、裸 TCP 与 Worker 的空缺(2026-12-22)

10.12–10.17 的原语各留了几处"还没有做的"。这一节把它们补上,语言、两个前端与运行时一起改。

**资源自己结束即外部失败。** 原来子进程自己退出、线程自己退出、连接被对端断开,撤销栈上的那一项照旧留着,
不触发重载,"后端挂了"只有载荷经 `exited`、`closed` 知道,生命周期不知道。现在 `process`、`worker`、`connect` 多一个
选项 `crash`(布尔,默认假):为真时资源自己结束即所在 fiber 外部失败(`rt.js` 的 `Manager.crash`)。

- Active 的 fiber 离开 Active(在途事件照样作废,同 `restart`),卸载完停在 Inactive,失败种类是 `external`
  (errors/AsyncKind.v 的三种之一);加载中的放弃加载;正在等异步获取的,等它落地、进撤销栈之后再失败,所以 10.14 的
  "每个物理获取都进过撤销栈"不变。
- 失败对卸载时的视图有效(errors/ViewFail.v 的 VClear):依赖换了提供者或消失即清除、重新加载;`restart` 对失败的
  fiber 不起作用(同演算的 ORestart);`reset` 清除。所以"后端挂了"之后的恢复要么等依赖变,要么由宿主决定重来,
  不会自己反复重启。
- 卸载时由撤销栈释放的不算:release 先作废,资源随后的退出事件不再上报。调用期作用域里没有所在 fiber,
  `c.process` 之类带 `crash` 即被拒。
- 演算里没有"Active 的 fiber 失败"这一步。它读作"重载(O-Restart)之后,同一个视图下的加载在这个资源的获取处被外部
  拒绝"的缩写,区别只在不重放获取之前的前缀:那段前缀的效应在重载里先做后撤,终态相同。这是读法,没有在 Rocq 里证。
- 运行时的做法:获取时 `withCrash` 交出"所在 fiber 的失败入口",原语的 `acquire` 当场取走(`takeCrash`)。
  Cordis 适配层里,加载中的由指令循环在下一条指令前抛出(种类 external),Active 的照 Cordis 自己记加载失败的写法
  (`fiber.ts` 的 `_reload`:记下 `_error`,epoch 置为 INACTIVE)再开始卸载,失败的视图记在 `viewFail` 的 FVIEW 上,
  依赖换了才清除。

**connect 的重连。** 选项 `reconnect` 是 `(record [delay 毫秒] [tries 次数])`(默认 1000 与 5)。断开后第 n 次尝试在
delay·2^(n−1) 毫秒后发起,每次尝试同样有获取超时;连上即恢复,交给载荷的句柄不变,`reconnect` 监听器被调用,
计数清零;tries 次都连不上才算最终关闭,这时 `close` 监听器被调用、`closed` 兑现,带 `crash` 的再让 fiber 失败。
断开期间 `send` 抛错(句柄的 `connected` 为假),不排队,要不要补发是载荷的事。重连是这一项资源内部的事,不经
撤销栈,不触发重载;释放时取消等着的尝试、关掉在途的连接。第一次就连不上仍是获取被拒,不重试:那时 fiber 还在加载,
失败是确定的回答。

**裸 TCP。** `(s <- resource tcp port handler [opts])` 与 `listen` 相同,只是不经 HTTP:每个进来的连接
(`net.Socket`,宿主的对象,不冻结)交给处理器。端口号是登记名,与 `listen` 共用操作系统的端口空间,被占即获取被拒;
释放即停止监听并销毁开着的连接。调用期作用域里是 `c.tcp`。

**Worker 的 limits。** 选项 `limits` 交给 Node 的 `resourceLimits`,字段只能是 `maxOldGenerationSizeMb`、
`maxYoungGenerationSizeMb`、`codeRangeSizeMb`、`stackSizeMb`,值是正数。撞上限制时 V8 终止线程(退出码 1),
带 `crash` 的 fiber 随之失败。

**线程里的子进程。** 10.17 说线程里起的子进程逃出 terminate,只能靠 lint 拦,闸门开着时在运行时拒绝 `require`,
但闸门看不到 `process.getBuiltinModule`。现在 worker 原语开的线程都预加载 `runtime/worker-children.js`(与闸门开不开
无关):它把 `child_process` 模块对象上的 `spawn`、`fork`、`exec`、`execFile` 换成登记版,每起一个子进程就经
BroadcastChannel 把 pid 报给主线程,退出时再报一次;释放 worker 时主线程终止还活着的那些(POSIX 上 SIGKILL 这个进程,
Windows 上 `taskkill /T`),释放之后才报到的当场终止。换的是模块对象,所以 `getBuiltinModule` 拿到的也是登记版。
限度:POSIX 上只到子进程这一层,孙进程不在逆之内;`*Sync` 不换(返回时子进程已经结束);收尸本是线程的事件循环
的事,线程已拆,终止了的子进程留作僵尸,直到宿主进程退出。lint 对 Worker 脚本仍禁 `child_process`(写法上的检查
照旧),闸门仍在线程里拒绝它的 `require`;登记是兜底。

**前端。** Racket 版在展开期查选项的字段名,`crash` 的字面量要是布尔,`reconnect` 的字面量要是正整数,`limits` 的
字段只能是那四个、字面量要是正数(反例 `bad/prim-crash.rkt`、`prim-reconnect.rkt`、`prim-limits.rkt`、`prim-tcp.rkt`,
`prim-worker.rkt` 改为拼错的 `resourceLimits`)。OCaml 版的签名多一个 `tcp`,选项照旧是 `value`,字面量不查(与 10.14
以来的其余选项相同)。`examples` 多三个插件 `echo`(tcp)、`backend`(process 带 crash)、`relink`(connect 带
reconnect 与 crash),两版输出逐字相同。

**测试。** `test/crash.js`(rt.js,两版的输出各跑一次)与 `test/crash.mjs`(真实的 Cordis):tcp 的往返、端口冲突与
卸载;process 带与不带 crash;失败对视图有效;crash 发生在等异步获取时;作用域里拒绝 crash;worker 带 crash、limits
撞上限制;connect 的重连、tries 用尽、等重试时释放。`test/worker.js` 原来断言"线程里的子进程在 terminate 之后还活着",
改为断言它被终止,另加闸门看不到的 `getBuiltinModule` 一例。`check.sh` 整套通过。

### 10.57 读文件与读设置(2026-12-22)

10.20 的外部读取只定了接口:世界 `world(组件, 请求)` 给回答,运行时记住它;dsh 的世界(10.21)只答显示环境与环境变量。
这一节给出两种宿主都用得上的读取,写在 `runtime/world.js`,dsh 的世界收下它们。请求仍是程序里的数据,两个前端不用改。

**读文件** `{ kind: "file", path, as? }`。`path` 是绝对路径或以 `~/` 开头,别的写法拒绝:没有隐含的基准目录,回答才只由请求
与外部世界决定。`as` 是 `"text"`(默认)或 `"json"`。文件不存在答 `null`:这是确定的回答,程序可以按它分支(没有配置文件就用
默认值);超过 1 MiB、不是普通文件、读不了、JSON 解析失败都拒绝,即加载失败,种类 external。

**读设置** `{ kind: "setting", ns, field? }`。宿主设置里配置条目 `ns` 当前的值,经 `settings.describe({ redactSecrets: true })`
取:密钥已脱敏,进不了控制流。`field` 是点分的路径。条目不在(没装、没在运行、没有表单)或路径上没有这一项答 `null`。
审计里读别的条目的设置都是在 apply 里直接调 `settings.describe()`(dsh-better-sidebar 读 aionui-panel、linxin666 的 dsh-pet
找自己的行),结果取决于当时装了哪些行,也不随设置变化;这里它成了外部读取,分支在分析里看得见,变化经 reconfigure 重载。

- 世界要 settings 服务。适配层把提问的 fiber 的 ctx 作为世界的第三个参数交来(`askWorld(组件, 请求, ctx)`),dsh 的世界经
  `ctx.get("settings")` 取。这个参数不是语义的一部分:回答仍按(组件, 请求)记住,重新问时交的是第一次提问的那个 ctx。
- 设置一改就要重新问。用 `ext` 读的只读一次,要重新读是编排者的 `reconfigure`;用 10.58 的 `observe` 读时,dsh 的世界在
  loader 发出 `loader/config-update`(每次条目的配置改动落到树上)与任一 fiber 的状态变化时通知,运行时重新问,回答变了的
  才重载(10.35)。脱敏的密钥改了,回答不变,不重载。(本节最初让读过设置的组件一律自动重载,10.58 改成只对 `observe`。)
- rt.js 一侧没有 ctx,世界由测试或宿主拼:`new Manager({ world: (n, req) => world.answer(req, { settings }) })`。

**测试。** `test/world.js`(rt.js,5 项):文本、JSON、`~/`、回答深冻结;不存在答 null 与六种拒绝;读设置的整条、一项、
不在;设置改了只重载回答变了的组件;没有 settings 服务即拒绝。`test/world.mjs`(真实的 Cordis 加 dsh 的世界,3 项):
脱敏的回答;读文件的 null 与拒绝(FAILED,种类 external);`observe` 的那几项见 10.58。

### 10.58 持续的外部读取 observe(2026-12-22)

10.10 记下的缺口:dsh-windows-mcp 按 agent 限制工具,deny 集合随工具表、授权与展开变,`put` 只是一次静态的数据,所以限制只能
包成资源。语言缺的是"随外部状态变化的贡献"。这里的做法是不给 put 加新语义,而让读取持续:

```
(x <- observe e)
```

与 `(x <- ext e)` 相同,是一次外部读取,回答只能交给对象语言的组合子;另外让世界在回答可能变了时通知运行时,运行时随即对这个
组件 `reconfigure`(10.35):重新问,回答变了才重载,没变什么也不做。重载之后程序按新回答再走一遍,它的 put 随之换成新的,
撤销照旧按 LIFO。所以贡献随外部状态变化,而每一次变化都是演算里已有的东西:换了一个世界(外部输入),接着 `Reconfigure.v`
的那一步重载。同一个世界下的执行照旧合流;两次变化之间的终态由那时的世界决定。

**世界的接口。** 世界(`world(组件, 请求, ctx?)`)可以带 `world.watch(组件, 请求, notify, ctx?)`:`observe` 的请求第一次问时
运行时调用它订阅,回答可能变了时世界调 `notify()`,交回取消订阅的函数。回答被忘掉(`forgetWorld`,包括 reconfigure 里的
那一次)即取消,重载时重新订阅。世界没有 `watch`,或者 `watch` 对这个请求交回 `undefined`,`observe` 就与 `ext` 相同。
rt.js 里通知同步地 reconfigure(记进 `Manager.observed`),之后照常 settle;适配层把同一轮事件循环里的通知并成一次,在下一轮
reconfigure:世界常在宿主的登记调用里同步通知,那时再读宿主的表可能撞上重入。适配层里订阅挂在提问的 fiber 上,提问的 fiber
换了(重载、换实例)就换新的 ctx 重新订阅。

**dsh 的世界。** 新请求 `{ kind: "tools", prefix? }`:当前登记的工具名(`tools.getAll()` 的 name,去重排序),给了 `prefix`
只要以它开头的;`tools/change` 时通知。读设置(10.57)在 `loader/config-update` 与任一 fiber 的状态变化(被改的条目重启之后
`describe` 才读得到新值)时通知。通知只是"可能变了",回答没变不重载,所以自己的重载引起的状态变化不会循环。

**限度。** 回答若含自己的贡献,每次重载都会改变回答,永不停:往 `tools` 登记工具的插件 `observe` 整张工具表就是这样。
示例 `lister` 用 `prefix` 把自己排除在外。运行时与分析器都不查这一点:回答由宿主的世界算,语言看不到它与端口的关系。要查,
得在宿主表里声明"这种请求反映哪个端口",分析器再对 observe 了它又 put 到那个端口的插件报注意,没有做。
wmcp 的门也还没有改写成 observe:deny 集合由授权与展开(原插件模块顶层的状态)和工具表一起算,算法在载荷里,
程序拿到的工具名列表没法在对象语言里变成 deny 集合。(已做,10.61:资源模块当来源,集合在载荷里算,限制由程序 put。)observe 给出的是"读到的外部状态一变就重载"这一半;
另一半(在程序里由外部状态算出贡献)仍受"对象语言只有组合子"的限制。

**前端。** Racket 的 `(x <- observe e)`,OCaml 签名里的 `observe`;AST 的头是 `observe`(其余同 `ext`),JS 是
`yield I.observe(e)`,分析里与 `ext` 相同(回答取符号值,另加拒绝即失败的路径)。`reach.mjs`、`cert.mjs`(计入外部读取,
定理照旧是 Async.v,变化之后的重载是 Reconfigure.v)、`upgrade.mjs` 与 source map 的测试把它当 `ext`。示例多一个插件
`lister`,两版输出逐字相同。

**测试。** `test/world.js`(rt.js):生成的 lister 在带 `watch` 的世界里,回答变了即重载、前缀之外的变化不重载、旧订阅随
回答被忘掉而取消;`ext` 读同一个请求不订阅;世界没有 `watch` 时 `observe` 与 `ext` 相同。`test/world.mjs`(真实的 Cordis 加
dsh 的世界):`observe` 读设置在 `loader/config-update` 之后回答变了的重载、只改了密钥的不动、`ext` 读的不重载;生成的 lister
随 `tools/change` 重载。

### 10.59 挂进作用域实例的上下文 mount(2026-12-22)

10.27、10.34 记下的缺口:dsh-ops 用 `agent.ctx.plugin` 把子插件挂进每个 agent 的上下文,子插件 `inject(['tools'])` 拿到的是
那个 agent 自己的工具表,登记的工具只有这个 agent 看得到。`each` 已经给出"每个 agent 一个成员",缺的是"成员起的子插件跑在
agent 的上下文里"。

```
(each agent (a)
  (mount edsl-dsh-agent-tool))
```

**语义。** `(mount p)` 在演算里就是 `spawn p`:子 fiber 的程序、依赖、秩、撤销都一样,生命挂在父 fiber 的撤销栈上(父 fiber
卸载时子 fiber 先于更早的效应撤销)。差别只在依赖从哪里解析:挂进去的子插件是作用域实例上下文里的插件,不继承父 fiber 的
选择,像根 fiber 一样自己选;祖先私有地提供的键也不在那个上下文里。宿主据此把它经端口登记的东西落到实例自己的服务上
(dsh 的 agent 上下文里 `tools` 是 agent 那一层)。只能写在带作用域的子 fiber 里(`each` 的成员与 `on … #:scope` 的反应),
而且那个作用域要能挂子插件:端口表里作用域标 `"mount": true`,dsh 只有 `agent` 标了。

**前端。** Racket 的 `(mount p)`:不在 `each` 或 `on #:scope` 的体里、或所在作用域没标 mount,展开期报错
(`bad/mount-outside.rkt`)。OCaml 签名里 `mount : 's here -> 's Scope.mount -> plugin -> prog -> prog`:要反应或成员给的
见证 `'s here`(`bad/mount_outside.ml`),再要只有标了 mount 的作用域给得出的 `'s Scope.mount`(`Dsh.agent_mount`;
`Scope.mount` 对没标的作用域抛 `Invalid_argument`,在生成时)。AST 的头是 `mount`(其余同 `spawn`),JS 是
`yield I.mount(p)`。分析里秩与报告行的 `spawn=` 把 mount 边与 spawn 边一样算;链接期 kSub(父插件要声明子插件依赖的导出名)
不经 mount 边,私有依赖经 mount 边到达的算没有祖先(`bad/mount-local.rkt`)。checker/link 读 `.ast` 时把 mount 当 spawn 边
(SpawnClosed 与秩);`reach.mjs`、`cert.mjs`、`upgrade.mjs` 也把它当 spawn。示例多两个插件:`edsl-dsh-agent-tool`(往 tools
登记一个工具)与 `edsl-dsh-mount`(每个 agent 挂一个它),两版输出逐字相同。

**运行时。** rt.js 没有宿主的上下文:`I.mount` 是带标记的 spawn,只查位置(不在带作用域的子 fiber 里即失败
`mount outside a scoped child`),子 fiber 记为 `mounted`,按根 fiber 的方式解析依赖。适配层(cordis.js)取所在作用域实例
的上下文(作用域描述的 `ctxOf`),在它上面 `plugin`;撤销栈上记的处置在子插件已随实例的上下文结束时什么也不做。键作用域
(不是宿主的作用域)没有上下文,mount 在那里是失败。

**测试。** `test/mount.js`(rt.js):父 fiber 不声明 tools 时 spawn 的子 fiber 卡住(kSub)、mount 的照常加载,实例与插件
结束即撤下;不在带作用域的子 fiber 里(启动程序、普通反应)mount 是失败。`test/mount.mjs`(真实的 Cordis,agent 桩的上下文
`isolate('tools')`,各有自己的工具表):生成的 `edsl-dsh-mount` 让先建与后建的 agent 各在自己的表上拿到工具,全局的表不动;
agent 结束只撤它那份,插件结束全撤;停用再启用不重复;同样的成员写 spawn,工具落到全局的表上;不在作用域里与键作用域里
mount 失败,什么也不登记。

**限度。** 私有依赖经 mount 到达时报的是通用的"不是每条路径上都有祖先"。

**dsh-ops 的改写不改用 mount(2026-12-23 决定)。** 改写复用原插件(dsh-ops 0.5.5)按 agent 的那层代码,而那层代码自己在
宿主给的 agent 对象上建子 fiber:`publication/native.js`、`publication/ptc.js`、`discovery/controller.js`、
`integration/diagnostics.js`、`session-shells.js` 五处 `agent.ctx.plugin({ inject: ['tools'], apply(scoped) { entry.ctx = scoped } })`,
之后经 `entry.ctx` 登记工具。agent 对象直接来自宿主,引擎看不到这次调用,没法把它转到程序 mount 的子插件上。要转,只能交给
原插件包装过的 agent,让 `ctx.plugin` 通到程序;但原插件处处拿 agent 与宿主交来的 agent 比同一性(工具调用的 `exec.agent`、
`when` 的 `activation.agent`、提示段的 `context.scope`、传给 `tools.executable` 的 agent,20 个文件里 74 处),每一处都得在
包装与真实之间翻译,还要重跑真实宿主上的对照。即使做了也覆盖不全:原插件还直接用 `agent.ctx.effect`、
`agent.ctx.on('agent/pre-step')`、`agent.ctx.tools.restrict`,不经子 fiber。而"哪些 agent 挂、何时挂"已经在程序里
(10.49 的 `cover` 资源驱动原插件的 reconcile),剩下的只是子 fiber 由谁建。所以不做:mount 留给不复用原插件按 agent
那层代码的改写(新写的插件,或把那层也改写掉的版本)。

### 10.60 客户端原语:节点、全局监听、DOM 监视器(2026-12-22)

PRIMITIVES.md 的审计在客户端列了三类没有逆、或者有逆也没人调的东西:DOM 节点(deep-view、qqbot 的 `<style>`、genui 的
`<script>`)、全局监听(prime-memory 的 `window.addEventListener`)、DOM 监视器(archive-manager、skills-manager 监视
`document.body`)。服务端的同类东西早已是原语(计时器、监视器),客户端缺的是同样的三项:

```
(n <- resource dom-node "#toolbar" "span" (record [attrs (record [class "edsl-badge"])] [text "-"]))
(resource dom-listen "window" "keydown" (js "payload/dom.js" "key" n))
(resource dom-watch "#log" (js "payload/dom.js" "count" n) (record [childList #t] [subtree #t]))
```

**语义。** 与别的原语一样是演算的外部资源(`errors/Resource.v`):获取成功即撤销栈上一项,释放由运行时给出;获取被拒即加载
失败,先拿到的按 LIFO 撤掉。`dom-node` 建元素挂到选择器找到的元素末尾,释放即摘下;`dom-listen` 只收 `window` 与
`document` 两个目标(元素上的监听由载荷经节点句柄挂,随节点摘下而去,不需要单独的逆);`dom-watch` 是 MutationObserver,
释放即断开。监听器与监视器释放时先作废再摘,宿主已排进队列的回调不再交给处理器(与计时器相同)。页面不满足(没有 document、
选择器找不到元素)是获取被拒。`attrs` 不收 `on*`:行内处理器是一段不经载荷的脚本,行为一律经载荷挂在句柄上。

**实现。** 三个原语在 `runtime/dom.js`,不依赖 Node,只在获取时读 `globalThis.document`、`window`、`MutationObserver`;
rt.js 的 `prims` 指向它们,所以 Manager 与适配层不用改。前端:Racket 的原语表多三行,字面量参数在展开期查(选择器、事件名
非空,标签是元素名,`dom-listen` 的目标,选项字段与类型,`on*` 属性;`bad/prim-dom-attr.rkt`、`prim-dom-target.rkt`、
`prim-dom-watch.rkt`);OCaml 签名多 `dom_node`、`dom_listen`、`dom_watch`。AST 是 `(resource dom-node …)`,JS 是
`prim("dom-node")`。示例多一个插件 `badge`,两版输出逐字相同。

**测试。** `test/dom.js`(rt.js,两版示例各跑一遍,假 DOM):badge 挂上徽标、keydown 显示按键、`#log` 子树里的新节点计数;
卸载全撤,之后的事件什么也不做,没有持有的资源;没有 `#log` 时加载失败,已挂的徽标与监听器也撤掉;运行时的参数检查。
`test/dom.mjs`(真实的 Cordis):装上与卸载、页面不满足时 fiber 失败且不留东西。

**限度。** 这是"客户端 EDSL"的最小一份:原语与检查有了,生成的模块还从 `rt.js` 取运行时,而 rt.js 顶层要 `fs`、`net`、
`child_process`,不能直接打包进浏览器;要在真实页面上跑,得把 Manager 与适配层里与 Node 无关的部分拆出来,再定客户端插件
怎么拿到宿主的端口(dsh 客户端的 `commandUi`、`sidebarRight` 之类)。lint 的客户端角色也没有做(lint 是别人的路线)。
`customElements.define` 没有逆(PRIMITIVES.md),不做成原语。

### 10.61 资源作来源;wmcp 的门改用 observe(2026-12-23)

10.58 留下的:wmcp 的门没法改写成 `observe`。deny 集合由原插件模块顶层的状态(各会话的授权、展开过的工具)与工具表一起算,
算法在载荷里,对象语言只有组合子,拿到工具名列表也变不成 deny 集合。改写原先把整个门包成资源:获取时在宿主 agent 上调用原插件
的 `agent/created` 监听器,由原插件自己 `restrict`,之后的重算(`tools/change`、`agent/pre-step`、开关、展开工具)也都是原插件
直接改宿主 agent 的工具表。限制是载荷的效应,撤销靠原插件的 `agent/disposed` 写对(5.2 的载荷义务)。

**做法:让资源模块当外部读取的来源。** 计算留在载荷,效应搬回程序:

```
(on "agent/created" (ev) #:scope agent (field ev agent)
  (g <- resource "dsh/wmcp/agent.cjs" e (field ev agent))
  (d <- observe (record [kind "source"] [of g]))
  (when (field d any)
    (put restrict (record [deny (field d deny)]))))
```

- **语义。** 请求 `{ kind: "source", of: 句柄, key? }` 由句柄背后的资源模块作答:模块除了 `acquire`、`release`,再给
  `read(资源, key)`(交回数据)与可选的 `watch(资源, key, notify)`(交回取消订阅)。资源模块的状态对演算是外部世界的一部分,
  与宿主的工具表同类,所以这仍是 10.20 的外部读取:回答按(组件,请求)记住,`observe` 在通知后 reconfigure,回答变了才重载
  (`Reconfigure.v`)。句柄没有内容,请求里的句柄换成运行时按获取次序发的号(`<source#号>`)再进规范序列化,两次获取是两个
  来源。资源释放即不再作答,作为来源时的订阅随之取消;reconfigure 不再重问已释放的来源(那次获取已经撤销)。不是资源句柄、
  原语、没有 `read` 的模块都是程序错误。
- **wmcp。** 门资源给原插件一个 agent 的**替身**:同一个宿主 agent 始终是同一个替身(原插件的 `WeakMap`、`Set` 照旧可用),
  替身的工具表把 `restrict` 记下来而不落到宿主。原插件只经三处拿到 agent,都换成替身:root 上监听器的载荷、工具与调度守卫的
  `exec.agent`、`agents` 服务的 `list()`(10.59 说 dsh-ops 有 74 处,这里只有这三处,所以能做)。`read` 交回
  `{ any, deny }`(deny 排好序),`watch` 在原插件改了记下的集合时通知(原插件撤旧、登新在同一次调用里,通知并到微任务末尾)。
  程序 `put restrict`,撤销由运行时给出;原插件碰不到宿主 agent 的工具表。冻结的对象上 Proxy 不能改写属性,替身退成以原对象
  为原型的对象。
- **重载的粒度。** reconfigure 按组件,反应子 fiber 的组件是 `edsl-wmcp/on:agent/created`,所有 agent 的门同属一个组件:一个
  agent 的集合变了,所有 agent 的门重新获取(原插件的 `agent/disposed` 再 `agent/created`),各自的限制撤下再登记。终态正确,
  代价是 O(agent 数) 次重挂。要按成员重载,reconfigure 得按 fiber 记回答,没有做。
- **义务。** 原来是"原插件的 `agent/disposed` 撤掉 `agent/created` 挂的限制"(释放是获取的逆,纯义务);现在限制是程序的贡献,
  剩下的是 `read` 无外部效应、`watch` 在集合变了时通知。通知漏了只是限制旧一些,不会留下撤不掉的东西。

**实现。** `rt.js`:`handle` 记下模块与号;`sourceReq` 在请求进规范序列化之前把句柄换成号并查形状;`withSources(world)` 包一层
世界,来源请求由模块作答,其余交给原来的世界;`release` 取消订阅。`Manager` 的 `world` 是访问器,设置时包上。适配层
(`cordis.js`)同样包,`rerun` 跳过已释放的来源。前端不用改:请求就是一个含句柄的记录,两版生成的 AST、分析与 JS 逐字相同。

**测试。** `test/world.js`(rt.js)多三项:来源的回答由 `read` 给出,两次获取不撞;资源通知后重新问、变了重载(重新获取资源)、
旧订阅随释放取消;普通值、原语、没有 `read` 的模块都是程序错误。`test/wmcp.mjs`(真实的 Cordis)多一项:登记一个桥接工具并发
`tools/change`,原插件在替身上重算,程序经 `observe` 读到新集合,a1 上换成一份新的限制(始终只有一份);同一个集合再通知一次不重载;
撤掉工具回到原样。原有的七项照旧通过,其中"插件卸载时 agent 上的限制撤销"现在由撤销栈给出。升级检查器把 `edsl-wmcp` 报为要重启
(反应体变了)。

**在真实宿主上重跑**(`checker/real/run.sh edsl-wmcp scenarios/edsl-wmcp.json`,dsh 0.2.2-rc.5):与 10.10 表里"改写"一列逐行相同:
装上时 a1 看不见展开工具;停用后路由与工具都撤、驱动占住同名工具时 a1 中看得见(限制随撤销栈撤下);再启用 6 条新路由;
a2 出现即受限;webServer 重启后路由重新登记、a2 仍受限;最后停用不剩路由。场景里没有改变 deny 集合的步骤(要真实的
MCP 桥登记 `mcp__windows__*` 工具,WSL 上没有),这一条只在 `test/wmcp.mjs` 上查。

**没做的。** 按成员重载见上。

## 11. 待定问题

1. **宿主语言**:第 4.2 节的两步走是否成立,取决于抽取路线。(抽取随 ROUTES.md 第 8 条冻结,Racket 与 OCaml 两版暂时并行。)
2. ~~**谓词贡献中的否定**:分层,还是只允许正条件?~~ 已定为分层,在存活多重集上现算,经过否定的环读作 unstratified(10.33)。
3. ~~**异步初始化**:外部读取操作,还是一律移到反应中?~~ 已定为确定的外部读取(`errors/Async.v`,6.2 第 4 条)。
4. ~~**可选依赖的重载语义**:可选提供者出现时是否一定重载依赖者?不重载则合流取决于时机。~~
   已定为出现与消失都重载(EXTENSIONS.md 1.2);"出现时不重载"的写法不建模,运行期才读的服务放进反应。
5. **载荷隔离的强度**:只靠 lint,还是在运行时用 `vm`/Realm 之类加一层隔离?(lint 已有,10.15;运行时的模块闸门已有,10.22,
   只管 `effect-module` 一条,可选;docs/research/isolation.md 的结论是不用 `vm`、ShadowRealm 与进程级权限模型。SES 的试验见 10.24:
   lockdown 与 rt.js、真实的 Cordis、三个改写的 dsh 插件共存;闭包载荷可以选择在 Compartment 里加载。dsh 宿主与非 EDSL 插件
   不改代码就不能接受整个 realm 冻结,见 10.54:loader 里的 `with` 要 `unsafe-eval`,`Object.prototype.constructor` 上
   依赖的 override mistake 与宿主 `dsh-tools` 的判断要求相反。)
6. ~~**键卫生进语言的方式**~~ 已定(10.18):`#:provide` 是私有的,`#:export` 列导出名与优先级,`#:local` 是私有依赖;OCaml 版用 `~provide`、`?export`、`?local`。原来的问题:`#:provide` 拆成私有与导出两个列表,还是每个 `provide` 带可见性?
   私有键按实例区分(K3),OCaml 版的多态变体键集怎样表达"实例"?
7. ~~**随平台与配置变的图**~~:平台已定为生成参数(10.28);运行期会改的配置定为外部世界的一部分,重载的粒度是键,
   `reconfigure` 只重载回答变了的组件(10.35)。

## 12. 演算之后的进展对语言的要求(2026-11-29)

原型之后,errors/、keys/ 与贡献键(CONTRIB.md)都已形式化,原型和垫片在以下几处与它们不一致。
按"演算自足、语言跟随演算"的方向,要改的是语言和垫片。

| 演算 | 现在的原型 | 要做的 |
|---|---|---|
| **失败按视图记录**(errors/DESIGN.md 第 1 节,`ViewFail.v`):target 不再是失败时的视图,失败自动清除,fiber 重新加载 | **已完成**:`rt.js` 在 `L-Unloaded` 时记下视图,Inactive 时按 `VClear` 清除失败;对拍的演算实例换成 `ViewFail.v`。Cordis 适配层也已跟上(10.5),difftest 的 edsl 写法按 `ViewFail.v` 重放 | — |
| **资源释放失败**(`Resource.v`):S 照常撤销,记入 `leaked`,只作诊断 | **已完成**:`rt.js` 维护 `released`/`leaked`,`edsl/test/run.js` 检查释放失败时其余资源照常释放、每个获取都已释放或记为泄漏 | — |
| **外部读取 `EExt`**(`Async.v`、`AsyncKind.v`) | **已完成**(10.20):签名加 `ext`;分析器对任意世界检查有界与完整提供,外加拒绝即失败的路径;rt.js 与适配层的世界按组件与请求记住回答,失败报告区分外部拒绝、程序失败、操作失败;已进 rt.js 与核心的逐步对拍(展开后的表,核对失败种类) | 与键卫生的组合已形式化(`keys/theories/KeysAsync.v`,两种次序给出同一张核心表,`ka_step`);rt.js 已对拍(10.32) |
| **键卫生**(keys/,K1–K3):提供的键默认只给子树,显式导出;私有键按实例区分;导出名有多个提供者时冲突是确定的值 | **已完成**(10.18):签名区分私有与导出、`Local` 与 `Global` 依赖;链接期检查私有依赖有祖先、kSub;`rt.js` 实现名字解析、导出名选择与改绑;适配层支持私有名、私有依赖与导出名多提供者(选择器与别名 fiber);rt.js 键卫生模式已与 `keys/Scoped.v` 逐步对拍 | 组合已形式化(keys/DESIGN.md 第 7 节):安全性、对键的保守性,以及沿执行的不变式 `unchosen_reachable`、`resolved_reachable`;rt.js 已与 `kostep`、`kistep` 逐步对拍;终止与进展(含三者组合)已证,适配层一侧已测(10.36);键 × 可选与三者组合的合流、可选一侧的保守性已证(13.3) |
| **贡献键**(CONTRIB.md,E6a–E6d):贡献带宿主填写的标记;私有名按 `(tag, name)` 区分,公开名冲突是确定的值;中间件链按规范次序 | **已完成**(10.19):`put` 由运行时打标记(贡献者的作用域);私有名与公开名;`resolve` 与按 `prio_le` 排好的 `chain`,rt.js 与适配层共用,已与抽取的 `resolve`、`parties`、`chain` 对拍 | 谓词贡献已放进推导函数(10.33);分层(LAYERS.md,L1–L4 已完成) |
| **带参数的反应**(`Ext/Intersect.v`) | **已完成**(10.9):`on` 带作用域时按事件载荷实例化,子 fiber 依赖作用域实例的条目键;rt.js 已与 `Intersect.v` 对拍(长度 4 全部一致) | ~~Cordis 一侧的 difftest 还没有带载荷的事件~~ 已有(10.29,长度 4 全部一致);按实例集合挂子 fiber 见 10.34,演算里的检验 `Ext/Each.v` 见 10.37 |

垫片的改动应当先于签名的改动做,这样上表每一行的改动都有对照物可测。`rt.js` 与抽取的 `step` 的对拍已经有了
(第 8 节),它找到并修掉了一处守卫的 bug:`_undo` 原先只在撤到 provide 那一项时才等依赖者,演算的 `held`
要求整个卸载都等。上表各行要进对拍,需要相应的演算实例:失败按视图记录要从 `errors/ViewFail.v` 抽取,
键卫生要从 `keys/Scoped.v` 抽取,贡献键要以 `Services/Contrib.v` 为服务。restart 已补上,含 restart 的用例
已进对拍;失败按视图记录已按 `ViewFail.v` 对拍(difftest/README.md "rt.js 对拍")。

资源的逆(5.2 的载荷义务)打算缩到原语上:`resource` 由宿主提供的成对原语顺序组合而成,义务只剩"每个原语的逆
是真的逆"。插件实际碰到的外部资源与哪些能做成原语,统计在 [PRIMITIVES.md](PRIMITIVES.md)。

## 13. 没有演算保证或刻画的部分(2026-12-05)

原型做的事里,哪些演算没有说过,或只给出相对的保证。按缺口的性质分四类;每条注明出处。

### 13.1 可信基:只有对拍

| 部分 | 现状 |
|---|---|
| 前端与生成器 | "初始 AST 与 `Prog` 一一对应"只在设计上成立(3.3),没有机械化的桥;分析器(符号续延、`if` 取两支)是 `ProvOK` 的保守近似,论证是文字的(10.23) |
| `rt.js` | 手写,与抽取的 `step` 逐步对拍(第 8 节);抽取路线冻结(第 9 节第 7 项) |
| 适配层 `cordis.js` | 碰 Cordis 内部(`_disposables`、`_setEpoch`、`_error` 等,10.5;按 dsh 的 Cordis,上游 `8dece7f` 已没有 `_setEpoch`、`_error`,见 REFERENCE.md 9.2);可选依赖的外壳与内层、键卫生的选择器与别名 fiber 只有测试与 `DIFFTEST_STYLE=edsl` 的对拍 |
| 闭包作废 `seal` | 演算只说贡献撤走;宿主缓存的闭包调不到,是运行时加的机制,Rocq 里没有对应(5.2) |

### 13.2 相对保证:义务在载荷或原语

- **原语的逆。** 计时器、`process`、`listen`、`connect`、`watch`、`worker` 的逆是真的逆,是义务,由测试与变异检查(10.11–10.17)。
- **调用期作用域。** `calls` 的簿记,以及作用域关闭后才兑现的 `c.listen`/`c.connect` 立即释放,是作用域自己的逆的一部分,不经演算的撤销栈(10.13、10.14)。
- **异步获取。** 读作一个原子的 `LStep`,对应 `may_step`。这个读法已证(`errors/theories/AsyncAcquire.v`,13.6):
  运行时在核心状态旁边记下在途的获取,擦掉记录就是核心执行;在途的获取总能落下;没有能走的步时没有在途的获取。
  `rt.js` 的实现与模型的对应仍然只靠测试:对拍的组件库里没有异步获取(10.14)。
- **载荷纪律。** lint、模块闸门、SES 都是工程手段;闸门有已知漏洞清单,不是安全边界(10.15、10.22、10.24)。
- **闭包在调用期做什么**,以及它发起的异步工作卸载后是否停止,不归演算管(5.2)。

### 13.3 演算有对应,证明没覆盖到

- **反应与 `each`。** `on`(含 `#:scope`)与 `each` 的安全、终止、不死锁已证,合流不覆盖(`Intersect.v` 本来就不覆盖,6.2 第 5 条)。
- **键卫生的组合。** 键 × 可选的合流已证:组件不 spawn 时是控制合流(`keys/theories/KeysOptionalConf.v`),
  有 spawn 时是改名下的一致(`keys/theories/KeysOptionalSpawn.v` 要求 spawn 出的组件与反应组件不声明可选名,
  `keys/theories/KeysOptionalSpawnB.v` 去掉了这一要求),三者组合的生命周期执行也合流(`keys/theories/KeysTripleConf.v`)。
  可选一侧的保守性也已证(`keys/theories/KeysOptionalCons.v`):没有私有名时组合与可选扩展走同样的步,
  例外是 `ScopedCons` 的三处,以及子 fiber 的在场集合读父 fiber 的选择、与现在可见的不一致时。
- **分层。** 所有者的正确性(真实对象等于存活层的 `eff`)不证,由对拍检查;"没有声明的层保持原来的次序"已证(`Layer.v` 的 `cchain_free`,13.6);
  组合层吞下观察的异常、补调 `go` 是所有者的义务;装上所有者之前的漂移(base 何时取)未决(LAYERS.md 第 9 节第 1 条)。
- **带谓词的贡献。** 推导函数已证(`ContribGuard.v`),分析器报出经过否定的环(10.51);`GContrib` 的键卫生一层已证到读取换成 `hread` 的服务 `GH`(`Ext/GHygiene.v`;汇总定理的前提是 `GReadsOwn` 等,不含 `GuardsOwn`)。私有贡献的守卫只提私有名(`GuardsOwn`)时 `GH` 与 `GContrib` 在守条件的状态上读法相同(`hread_closed`),两者执行的逐步对应没有证(CONTRIB.md 第 4 节),分析器报出不守这一条的私有贡献(10.52)。
- **`reconfigure`。** 演算里换世界是编排者替换组件;只替换回答变了的组件、其余不重载,与全部替换(即在新世界里重新开始)等价,
  已证(`errors/theories/Reconfigure.v`,13.6),但定理里没有世界:哪些组件变了(`chg`)、新版本是谁(`rep`)都是任意参数,只要求未变的
  组件取自身(`rep c = c`),另要 `NoFailed`。把 `chg` 读成"回答变了"是建模约定,由 `unfold_agree` 支撑:两个世界对程序可能问的每个请求
  回答相同时,展开得到同一个核心程序;运行时只比较走过的路径上问过的请求,
  两者在请求都出现在"结果决定后面问什么"的操作之前时一致(开头读配置就是这样)。适配层的 `reconfigure` 与 rt.js 相同(10.44)。

### 13.4 改写的模式:演算没有说过

10.38–10.43、10.45–10.48 的改写都建在这些模式上。

- **live 子 fiber 把服务交给外层的闭包。** 子 fiber 经 `part.cjs` 把读到的服务放进外层资源的假 ctx 或转发对象(10.40、10.42、10.43),
  信息从子 fiber 流进父 fiber 的载荷状态。`HandleScope.v`(10.37)证的是反方向:子 fiber 用父 fiber 的句柄时句柄有效。
  这个方向现在有了刻画(`errors/theories/LiveCell.v`,13.6):把写入读作 live 的一次获取,写入存活期间 live 已装上,
  它视图里的每个供给都还绑着、提供者装着且撤不走;写入只在同一个视图下存活,换提供者必须先撤销写入。
  live 不在时转发对象抛错,后果由原插件自己兜底;闭包拿到服务后做什么仍不归演算管。
- **在假 ctx 上跑原插件的 `apply`,核对清单。** 核对是运行期的断言;`sub.cjs` 重放 `ctx.inject` 回调同样如此(10.40)。
- **挂在 agent 作用域上的东西。** dsh-ops 的 `agent.ctx.plugin`、skills-manager 每个 agent 上的 provider、onebot 每个聊天的 agent,
  都在载荷里,只由外层资源的释放兜住。`each` 有了 `Each.v`,适配层也已支持(10.44);dsh-ops 的"哪个 agent 归哪个模式"已搬进
  外层的 `each agent`(10.49),怎么挂(`agent.ctx.plugin` 子 fiber、租约、ownership)仍在载荷里。
- **`events` 的发射器。** 载荷发的事件论证为外部输入(10.42);事件在插件之间形成闭环时,事件序列不再是独立给定的输入。
  反应的合流本来就不覆盖,所以没有丢掉已有的定理,但这一条没有刻画。(2026-12-17:程序里的发出有了 `emit`,有刻画,见第 18 节;
  10.42 的发射器是工具调用期载荷闭包里的发出,写不进程序,仍按外部输入论证。)
- **`pluginConfig` 读作外部读取。** 论证,没有新的形式化(10.43)。volatile 字段的就地更新读作只换这个条目的世界,适配层按条目记住回答并 `reconfigure`(10.45);条目这一维演算里没有,同样是论证。
- **宿主服务满足服务规格。** 汇总定理把服务规格当作假设;dsh 宿主的 `tools`、`webServer`、`connection` 等是否按贡献服务的语义
  工作(如撞名即拒绝),不在证明之内。端口还对宿主有修补,如 `rpc.handle` 改调 `register`(10.38)。

### 13.5 对照:已有刻画的

失败按视图记录(`ViewFail.v`)、释放失败记为泄漏(`Resource.v`)、外部读取(`Async.v`、`AsyncKind.v`)、键卫生的安全性(keys/)、
资源句柄经私有键交给子 fiber(`HandleScope.v`)、在场分支里 put 可选键(`Ext/Optional.v`)、`each` 的电平(`Ext/Each.v`)、
诊断 `why`(`Structured.v` 的 `blame_chain`)。source map 与作者的话(10.30)是工具,不需要演算。

### 13.6 补上的形式化(2026-12-05)

上面各节列出缺口之后,挑了能在演算里说清、对改写有用的几条补证。都不被核心导入。

| 缺口 | 文件 | 定理 | 说了什么 |
|---|---|---|---|
| 异步获取(13.2) | `errors/theories/AsyncAcquire.v` | `rrun_erase`、`rreach_reachable`、`rinv_run`、`commit_enabled`、`rquiet_settled` | 运行时 = 核心状态 + 在途集合:发起只给停在操作上的 fiber 打标记,提交就是核心的 `LStep`,其余核心步照走(在途 fiber 的 step、divert、restart 除外)。擦掉发起步就是核心执行,所以核心定理(含 `ResourceExactness.v` 的资源结果)都成立;在途的获取总能落下;没有能走的步时在途集合为空、核心状态 quiet |
| live 子 fiber 交出服务(13.4) | `errors/theories/LiveCell.v` | `write_fresh`、`write_view_step`、`write_view_run`、`write_handle` | 写入读作 live 的获取(撤销项 `UOp`)。写入存活时 live 已装上,视图里每个供给仍按原 pid 绑着、提供者装着并持有供给且被依赖(撤不走);保留写入的步也保留视图,所以对象里不会有过期的服务;外层对象经私有键交给 live 时,对象活得比写入长 |
| 键 × 可选的合流(13.3) | `keys/theories/KeysOptionalConf.v` | `kocontrol_confluence`、`koselect_confluence` | 组件不 spawn、起点满足 `CInv` 且 fiber 都是根时,两个结束于 quiet 且无失败的执行留下相同的 fiber、相同的基组件(Active 的连同在场选择)、作用域与私有环境、相同的 Active 集合与选择、相同的绑定者与候选,所以解析与平局相同。证法沿用 `ScopedConf` 的秩归纳,目标换成先选在场再选导出的 `bt'` |
| 键 × 可选的合流,有 spawn(13.3) | `keys/theories/KeysOptionalSpawn.v` | `kospawn_confluence` | spawn 出的组件与反应组件不声明可选名(父组件可以)时,两个结束于 quiet 且无失败的执行,把 Inactive 根的过时在场集合与选择规范化之后在改名下一致:同样的组件(含在场集合与选择)与活跃性、对应的绑定者、≃ 的服务状态、相同的解析与平局。子组件声明可选名时,第一次 begin 会把父 fiber spawn 的组件换成按父 fiber 选择读出的组件,核心的轨迹不变式(`Episode.Corr`)不允许,这一情形见下一行 |
| 键 × 可选的合流,子组件声明可选名(13.3) | `keys/theories/KeysOptionalSpawnB.v` | `kospawn_confluenceB` | 去掉上一行的要求:子 fiber 第一次 begin 重选在场集合时,轨迹不变式改在基组件上读(`ProjEpisode.v`),核心引理用在只差反应列表的表上(做法同 `Ext/OptSpawn.v`)。两个结束于 quiet 且无失败的执行,把每个 Inactive fiber 换成下一次 begin 会选的之后在改名下一致,解析与平局相同。不用任何公理 |
| 可选一侧的保守性(13.3) | `keys/theories/KeysOptionalCons.v` | `kosim`、`ko_back`、`ko_fwd`、`koback_run`、`kofwd_run` | 没有私有名、依赖都是导出名时,组合的基表就是可选扩展的表,两边在 `ScopedCons.R` 下走同样的步。分开的是 `ScopedCons` 的三处,再加子 fiber:它的在场集合读父 fiber 的选择,父 fiber 不声明它的可选名或选择过时时与现在可见的不同。根总是一致;子组件不声明可选名时两个方向沿执行都成立。`ScopedCons.sim` 改为只要较弱的不变式 `KW`。只用函数外延 |
| 三者组合的合流(13.3) | `keys/theories/KeysTripleConf.v` | `ktspawn_confluence` | 组合的生命周期执行就是 `oprogE None`、`TSpawns` 上 `kostep` 的生命周期执行,所以上一行的结论对它成立;spawn 出的组件与处理器实例都可以声明可选名。反应不在合流里,同核心。只用函数外延 |
| 没有声明的层的次序(13.3) | `Services/ContribOrder.v`、`Services/Layer.v` | `csort_free`、`cchain_free` | 没有声明要在谁外面的两层,`chain` 排在前面的那个在 `cchain` 里也在外面,有环被打破时也一样 |
| `reconfigure`(13.3) | `errors/theories/Reconfigure.v` | `reconfigure_outcome`、`reconfigure_agree`、`reconfigure_static`、`unfold_agree` | 选择性替换留下的组件是全部替换的一个排列,经 `Orchestrator.dynamic_agree_perm` 两者的终态在改名下一致,也与只插入新版本的冷启动一致(`chg`、`rep` 是任意参数,未变者 `rep c = c`,要 `NoFailed`;与世界的联系是建模约定);两个世界对程序可能问的请求回答相同时,展开得到同一个核心程序(用了函数外延),这是那个约定的根据 |

不打算形式化的(理由见上文各条):反应的合流、所有者的正确性、原语的逆与宿主服务规格、agent 作用域上的载荷(dsh-ops 的覆盖已换成 `each`,10.49;挂的机制仍在载荷里)、`pluginConfig`、`seal`。

## 14. 12-09 以后的形式化对语言的要求(2026-12-17)

第 12、13 节写于 12-08 以前。此后形式化多了可替换性与迁移(P1)、无毛刺(P2)、事件投递(P3)、重载保留状态(P4)、
波及范围(L1–L5)、前提的格与统一陈述 `Unified.unified_clauses`、`summary_clean`,以及链接期检查的原型 `checker/link/`
(PROPERTIES.md、LEDGER.md、CONTRACT.md、LOCALITY.md)。语言一条都还没有接上。
第 4 至 13 节原定的部分已经做完,只剩 Windows 真实宿主上的开关场景(ROUTES.md 第 5 条)。下面按"新定理能直接变成
语言或运行时的什么"排列,先后即建议的次序。

| # | 事项 | 依据 | 要做的 | 怎样算做完 |
|---|---|---|---|---|
| 1 | 契约证书:把 EDSL 插件放进前提的格(**已做**,第 15 节) | LEDGER 第 6、7 节,`unified_clauses`,`OpenWorld.link_checked` | 按格逐条核对每条插件义务在 EDSL 里是按构造、分析器检查还是在载荷里(CONTRACT.md 只写了 S1、S2、L1、R1、R2、C1 按构造;C2–C5、R3、R4 没有逐条写);分析器对每个插件输出它满足的前提与因而得到的条款;`checker/link/` 接进 `check.sh` | 每个 EDSL 插件有一份证书,写明每条前提靠什么成立(按构造、分析器检查、载荷纪律、假设);链接期的 `CheckedIn` 在分析器与前端可信的前提下有了结论(LEDGER 第 7 节说真实插件没有);15 个改写各有一行"原插件在 PLUGIN-AUDIT 第一部分的档位 → 改写的档位" |
| 2 | rt.js 采用让 L4 与 Fresh 成立的调度(**已做**,第 16 节) | `reach_L4_patient`、`fresh_begin_patient`、`fresh_done_patient`(含 spawn);按秩调度含 spawn 时失败(`ReachRank.v`);真实 Cordis 两者都不是(LOCALITY.md 3.2 节末) | rt.js 改为耐心调度;看适配层在 Cordis 上能强制到哪一步 | checker 在 Cordis 上复现过的两个 L4 反例与 Fresh 检查在 rt.js 上跑过,不再出现;适配层的结论写明 |
| 3 | 持久数据进语言;升级检查(**已做**,第 20 节;dsh-genui 的档位已搬进来,20.6) | PROPERTIES.md 第 4 节的 R1–R4(`update_static`、`upgrade_valid`、`upgrade_rollback`);`Subst.v`、`SubstSkip.v`、`Migrate.migrate_midrun`、`SubstSummary.v` | 声明持久数据,带校验与迁移;写入即更新(即写即重载);校验不过退回旧版本;R3 的写法(启动时读、运行时写而不重启)写不出来。另做升级检查器:读新旧两份 `.ast`,判断逐行 `CompR`(同形状、跳过私有步、换表示),通过时只重查新行的前提 | 先写设计文档;实现后至少一个改写过的插件把载荷里的持久状态搬进新构造,升级检查器在 dsh-ops 等的 EDSL 版本之间跑过 |
| 4 | `emit` 进对象语言(**已做**,第 18 节) | `Events.v`(发出是一串反应,`RegBus`)、`retired_never_runs`;PROPERTIES.md 3.6、3.8 节 | `emit` 由语言给出,不再是载荷里的 `events` 发射器;rt.js 只投递给 Active 的处理器,离开 Active 时就作废在途事件 | 13.4 节"`events` 的发射器"一条改为有刻画;插件之间成环的事件仍然没有(反应不在合流内) |
| 5 | (可选)诊断加上波及范围(**已做**,第 19 节) | L1、L2 与 L3 的数值界(`Reach*.v`、`ReachCost.v`) | `Manager.why`/`explain` 之外,从 `.ast` 静态回答"改了 X 会重启谁、至多几次" | 对 dsh 的整张表给出预测,并在 rt.js 上对照 |

几点说明:

- **原插件到改写的等价仍然只能对照。** 原插件是 TS 代码,不在模型里,给不出 `ProgR`(PROPERTIES.md 1.7 节末)。
  第 3 项的升级检查器管的是 EDSL 到 EDSL 的升级,不是改写本身。
- **第 1 项也是对 LEDGER 第 7 节的回应。** 真实插件的清单来自 scan,`ProvOK`、`Bounded` 没有结论;EDSL 插件是唯一能给出
  这两项结论的来源。证书是自动算出的,不是机械化验证的:前提到条款由 Rocq 证明,插件满足前提这一段靠分析器(Racket 写的
  保守近似)与"初始 AST 与 `Prog` 一一对应"(13.1),运行时与载荷另有各自的可信基。证书的意义是把这条链写明,不是消除它。
  要再缩小一段,可以把初始 AST 打印成 Rocq 项,由 Rocq 判定 `ProvOK`、`Bounded` 与秩;`Prog` 是浅嵌入,这要先给 EDSL
  一个一阶的深嵌入与可靠的布尔检查器,工作量不小,暂不做。
- **第 2 项只改我们自己的运行时。** L4 与 Fresh 的执行条件是调度条件,不是插件义务,所以 Cordis 做不到不影响定理;
  rt.js 与适配层的调度归我们定。
- **顺带要同步的文字。** 13.4 节的事件一条改指向第 4 项与 P3;13.3 节 `reconfigure` 一条可以引用 `subst_midrun`
  (中途换表);"卸载后不留东西"的说法改引用 `summary_clean`、`summary_clean0`;第 9 节的表更新到本节。
- **不做的。** TS 前端(另行决定);运行时抽取与前端到 `Prog` 的机械化的桥(随 ROUTES.md 第 8 条冻结)。

## 15. 契约证书(2026-12-17)

第 14 节第 1 项。`edsl/cert.mjs` 读一张表的 `.ast` 与 `.analysis`,对每个插件(根组件连同它 spawn 出的子孙)写出它满足
前提的格里的哪些原子、每条靠什么成立、因而到达哪个保证点。原子与点沿用 PLUGIN-AUDIT.md 第一部分 1.1、1.2 节(M B E K T D V;
生命周期、活性、恢复、合流),改写后的插件可以与原插件的审计逐行对照;点与 `Unified.unified_clauses` 的对应是:生命周期
是不要前提的条款,活性是 `Ranked` 与 `Obligations` 下的条款,恢复是 `RecTier`,合流是 `ConfTier`。秩、`Covers` 与
`SpawnClosed` 用 `checker/link/` 的 `checkIn` 在整张表上查。`check.sh` 对五张表都跑链接期检查与证书,有 ✗ 就失败,
证书写在 `out/racket/*.cert`;`test/cert.mjs` 是反例(分析器报错得 T ✗,环得 B ✗,宿主服务与资源得 △,组合与反应如实标出)。

**证书是自动算出的,不是机械化验证的。** 前提到条款由 Rocq 证明;插件满足前提这一段靠分析器(`sym.rkt` 的保守近似)
与"初始 AST 与 `Prog` 一一对应"(13.1),生成的 JS 与运行时只有对拍。△ 是另靠一条约定才成立的原子,照审计的写法允许并标注。

### 15.1 逐条核对:每条义务在 EDSL 里靠什么

| 原子 | 检查项 | 在 EDSL 里 | 判定 |
|---|---|---|---|
| M | S1、S2 | 按构造:只能碰声明的键,provide 的键在插件头里静态声明 | ✓ |
| M | S3 | 载荷纪律:`lint.js`、模块闸门、可选的 SES(10.15、10.22、10.24);签名里没有猴补丁、编排别的插件的形式 | △ |
| B | L1 `Bounded` | 按构造:语言没有递归,分析器把路径列尽(`maxlen` 即界) | ✓ |
| B | L2 秩 | 链接期:`sym.rkt` 的 `link-check` 与 `checker/link/` 的 `checkIn`;键卫生之下只有导出名进全局的图 | ✓,有环则 ✗ |
| E | R1、R2 | 按构造:效应与逆一起入栈,`on`、`each` 编译成子 fiber | ✓ |
| E | R4 | 资源原语:原语的逆是真的逆、载荷里的工厂没有外部效应,都是义务(13.2) | 用了 `resource` 时 △ |
| K | R3 `Covers` | EDSL 取 `G` 为全关系,对贡献键按构造成立;宿主服务是否按贡献服务工作是假设(13.4),撞名时宿主可能报错而不是给值 | 只碰 EDSL 的键时 ✓,碰宿主服务时 △ |
| T | C1 `TotalProv` | 分析器:每条到 done 的路径恰好提供每个声明的键一次,自己的键在 provide 之后才用(`ProvOK`,10.23) | ✓,报错则 ✗ |
| D | C2 | 按构造:`if` 只能按操作结果(`read`、`read?`、`ext`、`entry`)分支;条件里出现载荷值时,确定性靠载荷工厂没有外部效应 | ✓;条件含载荷值时 △ |
| D | C4、C5 | 按构造:签名里没有 dispose 子 fiber、读分发结果的形式 | ✓ |
| V | C3 | EDSL 自己的键是贡献服务(`Contrib.v` 已证);宿主服务的逆与状态无关是假设 | 只碰 EDSL 的键时 ✓,否则 △ |

另外两样不是原子,证书单独写出:

- **用到的扩展。** 可选依赖、键卫生、外部读取、资源、反应、带谓词的贡献,各附它的定理在哪里、到哪一步。用了反应时点写成
  "合流(反应除外)":合流定理不含 `O-React`,同核心。
- **没有证过的组合。** 程序一侧的四项扩展(可选依赖、键卫生、外部读取、反应)两两组合里,证过的是键卫生与其余三项
  (`KeysOptional*.v`、`KeysAsync.v`、`KeysIntersect.v`),以及可选依赖 × 外部读取(`errors/theories/OptionalAsync.v`,15.4)、外部读取 × 反应(`errors/theories/AsyncIntersect.v`,
  第 17 节);可选依赖 × 反应只证了安全与包含(`Ext/OptIntersect.v`,第 17 节),证书单列为"部分证过的组合"。资源每步都是核心步(`Resource.rrun_core`),带谓词的贡献在服务
  一侧,不算在内。同时用到两项没证过组合的扩展时,各项的定理逐项成立,合起来只是论证。

### 15.2 结果

五张表共 83 份证书,都到合流,没有 ✗:examples 16、dsh 22、dsh.win32 22、layers 13、guards 10。dsh 的 22 份里 5 份是
"合流(反应除外)"。没有一处条件含载荷值,D 全是 ✓。剩下的 △ 只有三类:M(S3 靠载荷纪律,每份都有)、E(用了资源的)、
K 与 V(碰宿主服务的,改写都碰)。

起初没有证过的组合出现在 6 份 dsh 证书里(dsh.win32 相同,examples 1 份):

| 组合 | 插件 |
|---|---|
| 可选依赖 × 外部读取(已证,15.4) | edsl-pet、edsl-genui、edsl-qqbot、edsl-prime-memory、edsl-ops |
| 可选依赖 × 反应(安全与包含已证,第 17 节) | edsl-wmcp、edsl-ops |
| 外部读取 × 反应(已证,第 17 节) | edsl-ops |

可选依赖 × 外部读取最常见,已补证(15.4);外部读取 × 反应也已补证(第 17 节)。没有证过的组合现在一份也没有;edsl-wmcp、
edsl-ops(examples 的 pet)的可选依赖 × 反应是部分证过的,活性与恢复没有为组合重证。

### 15.3 改写前后

原插件一栏取 PLUGIN-AUDIT.md 第一部分 2.2 节(审计按各包最新版本,括号里是改写所据的版本),原子按 M B E K T D V 排列。

| 原插件 | 原子(原) | 极大点(原) | 改写 | 原子(改写) | 点(改写) |
|---|---|---|---|---|---|
| dsh-agent-compare 3.3.0 | △ ✓ △ △ ✓ △ ✓ | 合流 | edsl-agent-compare | △ ✓ △ △ ✓ ✓ △ | 合流 |
| dsh-onebot-qq 0.11.2(0.11.0) | △ ✓ △ △ ✓ △ ✓ | 合流(设置条目按编排者计) | edsl-onebot-qq(主条目) | △ ✓ △ △ ✓ ✓ △ | 合流 |
| dsh-plugin-wallpaper-engine 1.5.2(1.4.3) | △ ✓ △ △ △ ✗ ✓ | 活性 + 恢复 | edsl-wallpaper-engine(主行) | △ ✓ △ △ ✓ ✓ △ | 合流 |
| dsh-token-diet 0.1.0 | △ ✓ △ △ ✓ ✗ ✓ | 活性 + 恢复 | edsl-token-diet | △ ✓ △ △ ✓ ✓ △ | 合流 |
| dsh-pet 0.4.12(0.4.9) | △ △ ✗ △ ✓ ✗ △ | 活性 | edsl-pet(宿主半侧) | △ ✓ △ △ ✓ ✓ △ | 合流 |
| dsh-whale-widget 0.4.2 | △ ✓ ✗ ✓ ✓ △ △ | 活性 | edsl-whale | △ ✓ △ △ ✓ ✓ △ | 合流 |
| @michengai/dsh-skills-manager 1.5.7(1.5.0) | △ ✓ ✗ △ ✓ △ ✓ | 活性 | edsl-skills-manager | △ ✓ △ △ ✓ ✓ △ | 合流 |
| dsh-genui 0.3.4 | ✓ ✓ △ ✗ ✓ ✓ ✗ | 活性 | edsl-genui(宿主半侧) | △ ✓ △ △ ✓ ✓ △ | 合流 |
| dsh-image-gen 0.12.6(0.11.4) | △ ✓ ✗ △ ✓ ✓ △ | 活性 | edsl-image-gen(宿主半侧) | △ ✓ △ △ ✓ ✓ △ | 合流 |
| deep-view 0.1.2 | △ ✓ △ ✗ ✓ ✗ ✓ | 活性 | edsl-deep-view(宿主半侧) | △ ✓ △ △ ✓ ✓ △ | 合流 |
| dsh-windows-mcp 0.2.19(0.2.11) | ✗ ✓ ✗ △ ✗ ✗ △ | 不在模型内 | edsl-wmcp | △ ✓ △ △ ✓ ✓ △ | 合流(反应除外);可选 × 反应只证了安全与包含(第 17 节) |
| dsh-context 0.91.0(0.87.1) | ✗ ✓ △ △ ✓ ✗ ✗ | 不在模型内 | edsl-context(宿主半侧) | △ ✓ △ △ ✓ ✓ △ | 合流 |
| dsh-ops 0.5.7(0.5.5) | ✗ △ ✗ ✗ △ ✗ ✗ | 不在模型内 | edsl-ops(宿主半侧) | △ ✓ △ △ ✓ ✓ △ | 合流(反应除外);可选 × 反应只证了安全与包含(第 17 节) |
| dsh-prime-memory 0.31.0(0.26.72) | ✗ △ ✗ △ ✓ ✗ △ | 不在模型内 | edsl-prime-memory(宿主半侧) | △ ✓ △ △ ✓ ✓ △ | 合流 |
| @tencent-connect/dsh-qqbot 0.5.5 | ✗ △ ✗ ✗ ✓ ✗ ✗ | 不在模型内 | edsl-qqbot(宿主半侧) | △ ✓ △ △ ✓ ✓ △ | 合流 |

读这张表要注意几点:

- **✗ 都变成了 ✓ 或 △,但两边判的不完全是同一件事。** 审计读的是整个原插件;改写多是宿主半侧,客户端、子包行、设置条目照旧
  (各节 10.x 写明了范围)。
- **K 的 ✗ 是对同装的某个插件说的,证书只看本表。** deep-view 与旧版 DS Bot、两个 dsh-genui 之间的撞名在改写里还在,只是
  撞名时只坏一个子 fiber、看得见地失败(10.39、10.45);证书的 K 是 △,条件"与谁同装"照旧要写。
- **V 的 ✗ 变成 △ 是因为逆换成了端口的逆。** 原插件状态相关的逆(如 dsh-ops 的 #928)若在改写里放进资源的释放,就落在 E 的 △
  (原语与工厂的义务)上,证书看不出来。
- **M、K、V 的 △ 去不掉。** 它们是载荷纪律与宿主服务的规格,不在语言能管的范围里(13.2、13.4)。

### 15.4 可选依赖 × 外部读取(2026-12-17)

`errors/theories/OptionalAsync.v`。两项扩展都是"造一张核心表",组合就是把两个构造叠起来,做法同 `keys/theories/KeysAsync.v`。
组件对可选键的每种在场情形有一个带外部读取的程序(`obody T`)。

- **两种次序是同一张表**(`oa_tables`):先按世界展开每个变体、再做可选扩展的构造,与先把变体提升到 `(c, S)`、再做外部读取的
  构造,得到相等的核心表。于是可选扩展的定理(含 `ExtSummary.v` 的扩展版汇总定理)与外部读取的定理对组合都成立。用了函数外延。
- **义务在带读取的程序上陈述,对每个世界成立**:秩沿从带读取的程序读出的依赖序 `OAAbove` 递增且有上界(起初还要每个变体有界,读取不计步;2026-12-21 起不要),
  就得到 `XObligations`(`oa_obligations`);每个变体完整提供就得到 `XTotal`(`oa_total`)。
- **四层**:`oa_wf`、`oa_live`、`oa_recovery`、`oa_confluence`,即 `ExtSummary` 的四层用在组合上,不用公理。服务一侧的
  `Covers` 同 `Async.v`,留在展开后的表上陈述:它读展开后程序的操作,随世界而变。
- **含义稳定**(`oa_stable`):没有读取的表在任何世界下展开后就是它自己,可选扩展的组件就是组合的组件。

证书(`cert.mjs`)把这一对记为已证,edsl-pet、edsl-genui、edsl-qqbot、edsl-prime-memory 不再有未证的组合。

## 16. 耐心调度(2026-12-17)

第 14 节第 2 项。L4(一批输入之后每个 fiber 至多开始一次)与 Fresh(开始与转为 Active 时整个上游都是当前的)在有 spawn 时
只对耐心的调度成立(`ReachPatient.reach_L4_patient`、`GlitchPatient` 的 `fresh_begin_patient`、`fresh_done_patient`);按秩调度
不够(`ReachSpawn.twice_rank`)。耐心(`Patient`)是:只在没有别的生命周期步可走时才 `L-Begin`,这时没有 fiber 在加载或卸载,
每个 Active 的 fiber 都与目标一致(`Progress.down_stuck`)。真实 Cordis 既不耐心也不按秩,两个反例都复现过(checker/reach/)。
这是调度条件,不是插件义务,所以 Cordis 做不到不影响定理;rt.js 与适配层的调度归我们定。

### 16.1 rt.js

`Manager` 多了选项 `schedule`,默认 `"patient"`:`settle` 每一步先试开始加载以外的步,都走不动、也没有 fiber 在加载或卸载
(含在等外部读取或异步获取回答的)时,才开始一个。原来的调度留作 `"eager"`,只作对照。耐心调度走的仍是演算的标签,所以对拍照样适用。

`test/patient.js`:

| 检查 | eager | patient |
|---|---|---|
| `twice`(插入 A;A spawn G、P 后失败),500 个随机次序 | 5 个次序里 D 开始两次 | D 一次也不开始:A 加载时 G、P 只能等着,A 失败就撤走 |
| `twice_rank`(重启 X、插入 D),500 个随机次序 | 468 个次序里 D 开始两次 | D 都只开始一次 |
| 随机组件表(4–11 个组件,有秩,带 spawn 与加载失败),落定后施加一批 1–3 个输入(插入、处置、重启),共 1200 批 | 3 批里有 fiber 开始两次;同一个 Fresh 检查报出 9 次过时的上游 | 每批每个 fiber 至多开始一次;2445 次开始与转为 Active 时上游都是当前的 |

逐步对拍(`difftest/rt/run.sh 3`,`rt/run.mjs` 默认耐心,`RT_SCHEDULE=eager` 对照原来的):核心 53 240 次(两种调度各一遍)、
外部读取 74 352 次、带作用域的反应 11 348 次,全部一致。`check.sh` 的其余测试不受影响。

### 16.2 适配层

Cordis 什么时候开始加载由它自己决定,适配层改不了。适配层能做的是一道闸门(`usePatient()`,默认关闭;`EDSL_PATIENT=1`
让整个进程打开):组件体在第一条指令之前等着,直到别的 EDSL fiber 都不在加载或卸载,按到达次序先到先过。等着的 fiber 一条指令
也没执行,在演算里还是 Inactive;等的时候每一轮事件循环交出一次,上游变了 Cordis 就在那次迭代上放弃它。"卸载"看 Cordis 的
状态 UNLOADING(从进入它起算,那时 disposer 未必已经在跑,它要先等依赖者卸完)。

`test/patient.mjs` 把两个反例写成 EDSL 程序,经适配层放到真实 Cordis 上,时序同 checker/reach/(twice_rank 里慢卸载的 R
不是 EDSL 插件:EDSL 写不出慢的撤销):

| 反例 | 闸门关着 | 闸门开着 |
|---|---|---|
| `twice` | Cordis 调 apply 1 次,组件体 1 次 | apply 0 次 |
| `twice_rank` | apply 2 次,组件体 2 次(同真实 Cordis) | apply 2 次,组件体 1 次 |

- **twice 在适配层上本来就走不出来。** 适配层每条指令交出一次,A 失败撤走 G 时 Y 还在等外部读取,Cordis 在 Y spawn P 之前就放弃它;
  checker 的原始版本里 Y 是一段 `await` 之后直接 spawn,Cordis 插不进去。演算里的窗口在 A 的 LIFO 撤销中间(P 已移除、G 还没撤),
  适配层里那只是几个微任务。
- **闸门开着,Cordis 自己仍会多"开始"一次**(twice_rank 的第二次 apply),但那一次停在闸门前就被放弃,什么也没做。按演算数
  (组件体执行的次数)是一次。
- **只管 EDSL 的 fiber。** 宿主与别的插件不经适配层,闸门看不到也拦不住;混装时 L4 与 Fresh 只对 EDSL 这一部分的加载次序成立。
- **兼容。** `EDSL_PATIENT=1 sh check.sh` 整套通过,含 15 个改写在真实宿主上的对照。代价是 EDSL fiber 的加载串行化。闸门默认
  仍关着:要不要在宿主上默认打开,看串行加载的代价,另行决定。

## 17. 扩展组合补齐(2026-12-17)

第 15.2 节剩下的两对,都涉及反应。反应(交集生命期,`Ext/Intersect.v`)是"处理器族 `E -> C`,`I-React n i e` 是处理器在 `e` 处
实例化了的表下的核心 `O-React`",也是造核心表,组合仍是把构造叠起来。

### 17.1 外部读取 × 反应

`errors/theories/AsyncIntersect.v`。组件有带外部读取的程序(`Async.EProg`)与处理器族。

- **两种次序是同一张表**(`ai_tables`):先按组件的世界展开程序、再给交集扩展(`table_u`,在负载 `x` 处取 `progE x`),与先在 `x`
  处实例化处理器、再做外部读取的构造(`atable x`,`Async.prog'`),对每个 `x` 得到相等的核心表。于是组合的每一步都是某张外部读取表的
  核心步(`ai_step`)。用了函数外延。
- **义务在带读取的程序上陈述,对每个世界成立**:秩沿从带读取的程序读出的序 `AIAbove`(提供、spawn、每个处理器实例)递增,
  就得到 `ExtSummary.IObligations`(`ai_obligations`)。
- **三层**:`ai_wf`、`ai_live`、`ai_recovery`,即 `ExtSummary` 交集一栏的安全(含包含)、活性、恢复。合流不覆盖,同核心。

### 17.2 可选依赖 × 反应

`theories/Ext/OptIntersect.v`。组件有可选依赖与处理器族。`xtab x` 是处理器在 `x` 处实例化了的可选依赖表(`None` 时没有处理器);
`I-React n i e` 是可选扩展在 `xtab (Some e)` 下的 `O-React n i`,其余标签是可选扩展在 `xtab None` 下的规则。这些表只差处理器
列表,除了 `O-React` 没有规则读它(`xstep_tables`)。

- 每一步是某张表的核心步、重选在场集后的核心 `L-Begin`,或核心 `O-Restart`(`oistep_core`);
- 安全:`WF` 沿每个执行成立(`oiwf_reachable`);包含同 `ExtSummary.isum_wf`(`oi_contained`):装上的 fiber 活在父 fiber 与它
  解析到的每个提供者之内,还有别的 fiber 解析某个 Unloading 的 fiber 的提供时,后者什么也不撤;
- 保守性:处理器不看负载时就是可选扩展(`oi_of_optional`);没有可选键时就是交集扩展(`oi_of_intersect`)。

**活性与恢复没有为组合重证。** 两项扩展各自成立,但这一对不能像 17.1 那样靠"同一张表"搬过来:可选扩展不只是换表,它多了
重选在场集的 `X-Begin` 与在场集变了就卸载的规则,交集扩展的活性证明没有这两条;反过来反应子 fiber 由可选扩展没有的规则造出。
要证得把 `OptTermination.v` 的度量与 `IntersectLive.v` 的"按状态选的表"合起来,工作量与两者之一相当,暂不做。

### 17.3 证书

`cert.mjs` 把外部读取 × 反应记为已证;可选依赖 × 反应单列为"部分证过的组合",写明证了哪几层。五张表现在没有"没有证过的组合";
部分证过的出现在 dsh 与 dsh.win32 的 edsl-wmcp、edsl-ops,examples 的 pet。

## 18. 发出事件(2026-12-17)

第 14 节第 4 项。程序里可以写 `(emit ev e)`(OCaml 版 `emit ev e p`):发出事件 `ev`,载荷是值 `e`。

### 18.1 含义

发出不是程序对键的操作,`Prog` 里没有对应的构造子。按 PROPERTIES.md 3.4.1,发出是运行时在这一刻替环境给出的一串 `O-React`
(`Events.v` 的 `emit_labels`):每个 Active、没有被处置、挂了 `ev` 处理器的 fiber,每挂一次起一个反应子 fiber,按登记的
次序。程序随后接着走。于是初始 AST 与 `Prog` 的对应(13.1)在 `emit` 处是"略去这一步,另记一串输入";`Events.v` 的
`emit_exact`(恰好一次)、`emit_only_active`,`EventsOrder.v` 的 `emit_fifo`、`EventsSurv.v` 的 `emit_survival_quiet` 直接适用,反应的定理(第 13.3 节、
`ExtSummary` 的交集一栏)也照常适用,因为发出引出的只是 `O-React`。

- **只投递给 Active。** rt.js 原来就只投递给 Active(`Manager.emit`);适配层原来要等撤销栈走到这条登记才停止投递(Cordis 要等
  依赖者都卸载完才跑 disposer,PROPERTIES.md 3.2 节),现在进入 UNLOADING 就不再投递。
- **离开 Active 即作废在途事件。** 已投递、处理器子 fiber 还没开始的事件,在反应者离开 Active 的那一刻处置(`O-Dispose`),
  不等卸载走到退役它。依赖者还装着时守卫 `held` 让卸载什么都撤不了,原来这段时间里处理器照样可以开始(PROPERTIES.md 3.8 节 E6 的
  `late_processing`);处置了又不在装着的 fiber 永远不会运行(`retired_never_runs`)。rt.js 的选项 `voidOnLeave` 默认打开,
  适配层同样(`useVoidOnLeave`,默认打开,关掉只为对照)。这是 PROPERTIES.md 3.6 节对 Cordis 的建议在我们自己的运行时里的落实。
- **事件图无环。** 发出由生命周期步引出,不再是独立给定的输入。处理器(连同它 spawn 出的组件的启动程序)发出自己正在处理的
  事件,或者经别的处理器绕回来,反应就没有尽头,终止定理不覆盖。契约证书在 B 上查这个图:边 `e → e'` 当某个 `e` 的处理器
  发出 `e'`;有环即 B ✗。事件名是字面量,所以图是静态的。
- **恢复。** 发出没有逆。引起的反应属于接收者,发出者卸载不撤销它们;发出者自己的绑定照常恢复(`irecovery`)。
- **合流。** 不覆盖,同反应。
- **载荷里的发出不变。** 10.42 的 `events` 发射器在工具调用期由载荷闭包调用,写不进程序,仍按外部输入论证(13.4)。

### 18.2 实现

- 两版前端:签名多一个 `emit`,三个解释各加一处(AST `(emit "ev" e rest)`、JS `yield I.emit("ev", e);`、分析器的事件
  `(emit ev)`);Racket 版的形式 `(emit ev:str e)`,事件名必须是字面量。`examples` 加了 `door`(收到宿主的 `agent/created`,发出
  `door/open`)与 `bell`(收到 `door/open`,登记一个工具)。五张表两版输出仍逐字相同。
- rt.js:指令 `I.emit` 调 `Manager.emit`;反应的 spawn 项标记为反应,`_leave`(离开 Active 与 `restart`)处置还没开始的反应子 fiber,
  记在 `voided` 里。
- 适配层:`emit` 调 Cordis 的 `ctx.emit`(宿主与别的插件的监听器也收到,它们不经适配层);投递检查 `live()`;反应子 fiber 的程序
  开始前记为在途,`internal/status` 报出本 fiber 离开 LOADING/ACTIVE 时处置在途的。(以上是 dsh 的 Cordis。上游 `8dece7f` 里
  `ctx.on`、`ctx.emit` 已弃用(#478,仍能用),`internal/status` 换成组件登记处自己的 `status` 事件(#448,`fiber.ts:720`;旧名的监听器转发过去,已弃用,`events.ts:385-403`)。)

### 18.3 检查

| 检查 | 结果 |
|---|---|
| `test/emit.js`(rt.js,两版的 `examples`) | door → bell 的链;处置以后、卸载中都收不到;PROPERTIES.md 3.8 节 E6 的实例(R 提供 r 给 E,强制重启 R)300 个随机次序:不作废时 220 个次序里在途的处理器在 R 卸载期间开始,作废时一个也没有;发出者收不到自己的事件,载荷冻结 |
| `test/emit.mjs`(适配层,真实 Cordis) | 链;R 在 UNLOADING(等慢卸载的 E)时收不到;在途事件:不作废时处理器执行 1 次,作废时 0 次 |
| `test/cert.mjs` | 处理器发出自己的事件、经 spawn 的启动程序绕回来,B 都是 ✗ |
| 逐步对拍(`difftest/rt/run.sh 3`) | 带作用域的反应 11 348 次、核心 53 240 次全部一致:作废记成反应者离开之后的一串 `O-Dispose`,演算照样重放 |

`check.sh` 整套通过,含 15 个改写在真实宿主上的对照。

## 19. 波及范围的静态诊断(2026-12-17)

第 14 节第 5 项。`edsl/reach.mjs` 读一张表的 `.ast` 与 `.analysis`,对每个组件回答"改了它(重载、重启或处置)会重启谁、至多
几次、至多多少步",写成 `out/racket/*.reach`。依据是 LOCALITY.md 3.1、3.2 节:

- **波及集**(L1、L2):含 X、声明了集合中某个组件导出的名字的组件(依赖或可选依赖)、集合中组件的 spawn 后代,取最小的。
  按组件表静态计算,是实际走步集合的上近似。波及集之外 Active 的 fiber 一步也不走,拥有的绑定不变。键卫生之下私有名只给后代,
  后代本来就在集合里。不含反应与 `each` 的成员(L1 的执行不含 `O-React`)。
- **至多一次**(L4):单个输入之后,耐心的调度下每个 fiber 至多开始加载一次(`reach_L4_patient`,含 spawn)。
- **步数**(L3):`ReachCost.reach_L3_bound` 的粗界,`c(r)` 取波及集中秩为 `r` 的组件个数,Kb 取波及集中最长的启动路径,A 再加上
  反应登记数。Rb 是整张表的秩上界,所以界很粗(LOCALITY.md 3.2 节末):秩 0 的一个组件在 Rb = 2 的表里也有约 5×10¹⁰。照实算出,
  只作上界。

### 19.1 在 rt.js 上对照

`test/reach.mjs` 照 `.ast` 搭每张表的骨架:依赖、可选依赖、私有依赖、提供与导出(连同优先级)、spawn 照原样,程序只是依次 provide、
spawn(不跑载荷,不挂反应)。宿主的名字从依赖里去掉,宿主在整段执行里不变。落定以后对每个 fiber 单独 `restart` 一次,再耐心地落定,
查 L1(走了步的组件都在静态波及集里)、L4(每个 fiber 至多开始一次)、L3(步数不超过界)。

| 表 | 重启次数 | 静态波及集(组件数之和) | 实际走步 | 最多步数 |
|---|---|---|---|---|
| examples | 20 | 52 | 38 | 65 |
| dsh | 121 | 236 | 236 | 175 |
| dsh.win32 | 205 | 413 | 413 | 857 |
| layers | 13 | 13 | 13 | 3 |
| guards | 10 | 19 | 19 | 41 |

dsh 上静态波及集是紧的:插件之间没有导出名的依赖,波及集就是插件自己与它的子组件,重启时都要走。examples 松一些:依赖 `tools`
的组件都在 `tools-mirror` 的波及集里,但 `tools-mirror` 重启时它们看到的是同一个更高优先级的提供者吗,取决于宿主那边的 `tools`。

### 19.2 对照查出的:键卫生下 L4 要先开始提供者

起初 examples 上 L4 不成立:重启 `tools-mirror`(导出 `tools`,优先级 1;`tools-host` 也导出,优先级 0)以后,依赖 `tools` 的 fiber
开始了两次。`tools-mirror` 卸载、还没重新开始的那段时间里,`tools` 的选择回落到 `tools-host`,依赖者按它开始加载;`tools-mirror`
上来以后选择又变回去,依赖者再来一次。耐心挡不住:那时没有 fiber 在加载或卸载,依赖者与 `tools-mirror` 都可以开始。

`reach_L4_patient` 是核心的定理,一个键只有一个提供者,依赖者在提供者 Active 之前没有 target。键卫生的优先级回退在核心之外,
L4 对它没有证明,这是一个反例。rt.js 的耐心调度因此加了一条:开始加载时,若某个 fiber 的导出依赖眼下由低优先级的候选提供(或没有
候选),而更高优先级的导出者正 Inactive、有 target,就先不开始它;都在等时照常开始(`providersFirst`,默认打开)。加上以后五张表
369 次重启都满足 L4;关掉作对照,examples 有 1 次重启里有 fiber 开始两次。这只是对照,没有证明;键卫生 × 耐心调度的 L4 留作
形式化的后续。

2026-12-23 补了形式化(`keys/theories/KeysPatient.v`,LOCALITY.md 第 3.2 节),结论两条:

- `providersFirst` 一般不够。反例:P 导出 z;H 依赖 z,以优先级 1 导出 tools;L 以优先级 0 导出 tools;D 依赖 tools。落定以后
  重启 P,H 跟着下去,等 P 时没有 target,`providersFirst` 不拦 D;D 选 L 开始,P、H 上来以后 D 再开始一次
  (`Counter.twice_patient`,计算验证)。五张表的 369 次重启没有碰到这种形状。
- 证明了的条件是 `KPatient`:开始 n 时,n 与每个 Active fiber 的每个导出依赖上,所有还可能变成 Active 的 fiber 及其可能 spawn
  的组件,若导出这个名字,优先级都严格低于某个在场的候选。它只保安全:一个永远上不来的高优先级导出者会让依赖者永远不开始。
  rt.js 若照搬,要保留现在"都在等时照常开始"的退路,走了退路的那次就不在定理的保证之内。

随后 rt.js 改用这个条件(`_guarded`、`_unthreat`,选项名仍是 `providersFirst`,默认打开):耐心调度里,要开始的 fiber 与每个
Active 的 fiber 都受保护时才开始;都挡住时照常开始,记进 `Manager.fallbacks`。可能 spawn 谁取插件对象可选的 `spawns` 字段
(静态上界),没给就只算插件自己,这时 spawn 出来的导出者不在守卫之内。与演算的一处不同:rt.js 里失败的 fiber 在 target 变了以后
会清掉错误重来,守卫照演算把失败的当作不会再上来。`test/patient.js` 加了上面的反例(不等导出者时 D 开始两次;等时 50 个随机
次序都只一次、不走退路);`test/reach.mjs` 的骨架给出 `spawns`,五张表 380 次重启都满足 L4,没有一次走退路,关掉作对照
examples 仍有 1 次重启里有 fiber 开始两次。

`check.sh` 生成 `.reach` 并跑 `test/reach.mjs`,整套通过。

## 20. 持久数据与升级检查(2026-12-17)

第 14 节第 3 项。设计见 [PERSIST.md](PERSIST.md),依据是 PROPERTIES.md 第 4 节的 R1–R4 与可替换性(`Subst.v`、`SubstSkip.v`、`SubstSummary.v`)。

### 20.1 语言

```racket
(define-plugin counter
  #:inject (tools)
  #:data ([count int 0] [label string "count"] [tags (list string) (list "demo")])
  (spawn counter-view)
  (on "count/bump" (ev)
    (update-data [count (field ev n)])))

(define-plugin counter-view
  #:inject (tools)
  #:data inherit
  (d <- data)
  (put tools (record [name (field d label)] ...)))
```

- `#:data ([f 类型 默认值] ...)` 声明根的数据。类型只有 `int`、`string`、`bool`、`(list string)`、`(list int)`,默认值在展开期
  查(与类型不符、字段重名、别的类型都报错)。子组件写 `#:data inherit`,读祖先根的数据。
- `(x <- data)` 读,得到冻结的记录。不对应 `Prog` 的构造子:数据是组件名的一部分(PROPERTIES.md 4.4.1),插件是按数据选出的程序。
  没有 `#:data` 而读即展开期报错。
- `(update-data [f e] ...)` 写,只能写在反应里(启动程序里写会自己重启自己),字段要声明过(`inherit` 的子组件不知道字段,
  由分析器查不到的部分交给运行时的校验)。含义是给根发一次 `UUpd`:校验不过丢掉,与当前相同什么也不做,否则记下并重启根。
- 不重启的写(R3)写不出来:读到的是冻结值,载荷拿不到数据的可写引用,`update-data` 一定重载。
- OCaml 版:`plugin ~data:(Sym.Data.Fields [ ("count", Sym.Data.Int 0); ... ])` 或 `~data:Sym.Data.Inherit`,`data (fun d -> ...)`,
  `update_data [ ("count", v) ] rest`。`update_data` 的类型要求 `no_provide`(反应体的类型),启动程序里写由分析器报出。
- 输出:AST 头部在 `export` 之后多一项 `(data ("count" int 0) ...)` 或 `(data inherit)`,体里是 `(data x b)` 与 `(update-data (record ...) p)`;
  JS 头部多一行 `data: {"fields": [["count", "int", 0], ...]},`,指令是 `I.data()` 与 `I.updateData(rec)`。两版逐字相同,
  source map 认这两种指令。

### 20.2 运行时

- **rt.js。** `Manager.data` 按根的实例名存数据,没有的取默认值(冷启动)。`writeData(id, patch)` 是写的唯一一条路(`I.updateData`
  与宿主一侧都经它):校验(`dataValid`:恰好是声明的字段,类型相符)、比较、记下、`restart(root)`,返回 `rejected`/`same`/`restart`。
  生效的写与升级记进 `writes`,它们在演算里是输入,不是程序的步。`upgrade(id, plugin)` 按自动迁移 τ 迁移数据并校验,通不过即
  退回(`upgrade_rollback`;自动迁移下不会发生);通过则重启根,根回到 Inactive、子孙都已退役的那一步换上新版本与迁移后的数据,
  再照常加载。重启、重置不改数据。
- **适配层。** 数据放在条目根 fiber 的配置里(`config.edslData`)。写调条目根的 `fiber.update({ ...config, edslData })`:Cordis
  发 `internal/commit`(宿主的 loader 据此写回磁盘,数据跨进程保留),默认的尾巴重启条目根。读从 `config` 取;存着的数据不合当前
  声明时(插件换了版本、配置原样留着)按同一个自动迁移恢复(`dataRecover`:同名且类型相符的留下)。校验在调 `update` 之前,
  不过就不调。子组件经 kx 知道所在条目的根插件(起初 `toCordis` 转交选项时漏了它,子组件读不到根的声明,测试查出)。

### 20.3 升级检查器

`edsl/upgrade.mjs old.ast new.ast` 逐个插件按名字配对,判定照 PERSIST.md 4.1:

- **不变**:头部与体 α 等价。
- **同形状**(`CompR`、`subst_midrun`,R、O 取相等,可以中途换):R、O 取相等时,体逐步同形、值相同,剩下的自由只有失败的说明文字
  (spawn 的子组件改了是子组件那一行的事)。所以这一档实际上就是"只改了报错的话"。要放宽得让 R 不是相等,比如把载荷值按
  文件散列比较,这一版不做。
- **只差私有步**(`CompS`、`subst_skip`、`SubstConclude`):一侧多做没人看的私有键上的 `put`(本插件提供、不导出、表里没有组件依赖
  或私有依赖它、本插件不读它,且同一路径上已经提供过),或这种键上读了不用的 `read`。
- **要重启**:其余,给出第一处不同(头部的哪几项,或体里第一步不同的操作);数据的声明变了另给自动迁移的报告(带过、取默认值、
  丢掉旧值、删掉)。波及范围是新旧两张表上 `reach.mjs` 的波及集取并。
- **新增、删除**。

能换的两档只重查新 `.analysis` 里这一行(OK 与 maxlen,`SubstSummary`),新行分析不过即降为要重启;有要重启或新增的行时,新表整张
用 `checkIn` 重查。

在 dsh 的一次真实升级上跑过:git 历史里 10.53 之前的 `dsh.ast`(7547a17,存为 `test/fixtures/upgrade/dsh-7547a17.ast`)到现在,
即 dsh-ops 按模式开关拆开。结果不变 101、要重启 10、新增 7,动到的全在 dsh-ops:9 个部件的私有依赖变了(改由模式包装私有地提供),
根 `edsl-ops` 的 consumer 资源参数变了,新增的是 5 个模式包装与 2 个拆出的 discovery 部件;新表整张重查通过。没有一行落在
能换的两档,与这次升级的性质相符(改的是结构)。

### 20.4 检查

| 测试 | 内容 | 结果 |
|---|---|---|
| `racket/bad/data-*.rkt` | 没有声明而读、启动程序里写、写没有声明的字段、默认值与类型不符、不支持的类型 | 5 个都在展开期报错 |
| `test/persist.js`(两版的 examples) | 冷启动读默认值、子组件读根的数据;反应里写,根恰好重新开始一次;类型不对与写回原值都不重启;宿主一侧改 label,子组件按新名字登记;重启与重置不改数据、换一个 Manager 带着数据装上读到它;升级按自动迁移带过字段、类型变了的丢掉旧值并报告 | 8 项通过 |
| `test/persist.mjs`(真实 Cordis) | 生成的 counter 在 Cordis 上写即更新、提交配置;写一次重启一次,类型不对、写回原值、未声明的字段都不调 `update`;带着 `edslData` 装上即读到,不合声明的按自动迁移恢复 | 3 项通过 |
| `test/upgrade.mjs` | 小表上的各档判定(α 等价、只差失败说明、多一步私有 put、私有键有人依赖或自己读、导出键上多一步、新行分析不过、数据声明变了、新增删除)与 dsh 的那次真实升级 | 9 项通过 |

`check.sh` 跑以上全部,整套通过;契约证书多了"持久数据"一条说明(examples 19 份,仍都到合流)。

### 20.5 没做的

- ~~**改写过的插件搬进新构造。**~~ 已做,见 20.6。
- **对拍补上写入。** rt.js 记下了 `writes`,`difftest/rt/` 的随机组件表还不带数据,写入没有进逐步对拍。
- **迁移函数**与**中途换的数据迁移**(`Migrate.migrate_midrun`):见 PERSIST.md 4.3、第 6 节。
- **载荷文件的散列。** 检查器看不到载荷内容的变化,同形状这一档也因此窄。

### 20.6 dsh-genui 的档位搬进持久数据

10.45 的改写里,提示档位是条目配置的 volatile 字段:档位端点的 POST 经 `settings.update` 写配置,loader 提交后发
`loader/volatile-update`,适配层只重载读了档位的两个子 fiber。档位因此不在程序里,写的路径要靠 settings 与 loader 的约定。
现在档位是外层 `edsl-genui` 的持久数据:

```racket
(define-plugin edsl-genui
  #:data ([chosen bool #f] [mode string "standard"] [show bool #t])
  ...
  (on "dsh-genui/prompt" (x)
    (update-data [chosen #t] [mode (field x mode)] [show (field x show)])))
```

- 端点的 POST 校验请求(同原插件),先回答,再经 `events` 发 `dsh-genui/prompt`;外层的反应 `update-data`,写即重启外层,
  提示子 fiber 按新的档位 put。端点子 fiber 不再依赖 settings,也不再要 `part.cjs` 资源(删掉了)。
- 提示与端点两个子 fiber 写 `#:data inherit`。没选过档位(`chosen` 为 `#f`)时照旧读条目配置里的 `promptMode`、`promptEnabled`、
  `showPromptToggle`,所以原来存在配置里的档位照样生效;选过以后数据优先。这是从宿主的条目格式到 `edslData` 的迁移,没有删掉旧字段。
- 数据经适配层写进条目配置的 `edslData`(`fiber.update`,loader 收到 `internal/commit` 写回)。

与原插件、与搬迁前的改写相比(`test/genui.mjs`,10 项):

| 场景 | 原插件 | 搬迁前的改写 | 现在 |
|---|---|---|---|
| POST 换档 | 当场换段,写 settings | 写 settings,重载提示与端点子 fiber | 写数据,重启外层(运行时路由也重新登记) |
| 只改按钮 | 段不动 | 段不动 | 外层重启,段重放 |
| 写回原值 | — | — | 什么也不做(`update_revert`) |
| 没有 settings | 内存里换段,重载即丢 | 答 503 | 照常写进数据 |
| settings 离开再回来 | 退回 standard | 仍是写过的档位 | 仍是写过的档位 |

代价在第一、二行:写即重启根(R2),粒度从"读了档位的子 fiber"变成整个外层,外层的资源(在假 ctx 上跑一次原插件的 `apply`)
也重来。好处是写的路径在程序里(分析器、证书、升级检查器都看得到),不再依赖 settings 与 loader 的 volatile 约定,没有 settings
也能写。粒度能不能收回来,要让数据属于子组件而不是根,语言现在没有这一层。

升级检查器把这次搬迁也报出来:`test/fixtures/upgrade/dsh-1f829a6.ast`(搬迁前)到现在,不变 115、要重启 3(外层的数据声明是新的,
三个字段都取默认值,即没选过、照旧读配置;提示与端点子 fiber 的头部变了),新表整张重查通过。`check.sh` 整套通过。

**在真实宿主上重跑(2026-12-23,`checker/real/run-genui.sh`,dsh 0.2.2-rc.5)。** 场景多记两样:条目配置里的 `edslData`
(loader 记着的选项)与 profile 的 `cordis.patch.yml` 里这个条目的那几行。第一次重跑查出数据**根本没有持久**,两处:

1. loader 收到 `internal/commit` 时按插件的 `Config` 简化后写回选项(`schema.simplify(config)`)。`Config` 取自原插件,是
   Schemastery 的 object,简化只留声明过的键,其余都是默认值时整份简化成 `null`,`edslData` 两种情况都丢掉。数据只活在
   `fiber.config` 里,条目一重装就退回配置里的旧档位字段。修法:适配层的 `keepData(Config)` 包一层,`simplify` 之后把
   `edslData` 放回去,其余(校验、默认值、volatile 标记)照旧;`dsh/genui/index.mjs` 导出包过的。`test/genui.mjs` 多一项,
   用原插件的 Config 复现丢失,再查包过的留下。
2. 修了第一处,loader 的选项里有了 `edslData`,重装也还在,可磁盘上仍然没有:loader 只把根配置文件里的条目写回磁盘,bundle 层
   插入的条目(插件包自己的 `cordis.patch.yml` 插入的,EDSL 改写都是)的改动留在内存里,宿主一重启就没了。原插件的档位能落盘,
   是因为它经 settings 写,而 settings 走 `configEditor.edit(条目, change)`:在 profile 的 `cordis.patch.yml` 里写这个条目的
   `config`,再让 loader reconcile。修法:适配层加 `useDataWriter`,宿主有自己的持久化时由它写;`runtime/dsh.js` 注册一个,
   有 `configEditor` 服务就经它只改 `edslData` 一项(条目随 reconcile 带着新配置重启,与 `fiber.update` 的写即重启同一个结果),
   没有就退回 `fiber.update`(桩宿主、测试)。

修完的结果:每次写数据,profile 的 `cordis.patch.yml` 里多一行 `edsl-genui` 的 `config.edslData`;条目重装后档位与按钮都是
写过的值(数据优先于配置里的档位字段);settings 停用期间写也照常落盘。其余步骤与原插件的对照同搬迁前(段名被占只坏提示子 fiber,
占位撤掉、systemPrompt 重启后恢复;停用后不剩段与路由)。数据跨**宿主进程**保留这一步(停掉宿主再起)没有单独跑,依据是
configEditor 写的就是宿主启动时读的那个补丁层。

## 21. 局部回卷(2026-12-23)

`theories/Ext/Rewind.v` 的局部回卷在 rt.js 上的实现,程序写成 freer 形式。Cordis fork 上原先的版本(`c24e2f1`)只能重跑程序、按位置认回留下的效应(docs/SUGGESTIONS.md 8.1 第 2 条);这里从撤到的地方真正续上,并与演算逐步对拍(difftest/README.md"局部回卷的对拍")。

### 21.1 写法

插件声明 `freer: true` 时,`body()` 交回一个节点,而不是生成器:

```js
{ op: I.put("b", 1), next: (out) => /* 下一个节点 */ }   // 一条指令和它的续延
{ done: true }                                         // 加载完
```

节点是值,同一个节点可以再走一次。`_run` 每把一项压进撤销栈,就在这一项上记下交出这条指令的节点(`at`)。回卷之后从栈顶那一项的 `at` 继续,即对它调 `next`。生成器做不到这一点:它只能跑一次,也不能复制。不声明 `freer` 的插件照旧用生成器,行为不变。

演算的程序本来就是这个形状:`POp k a κ` 里的 κ 就是 `next`。

### 21.2 规则

一个 fiber 声明了 `rewind: true` 和 `freer: true`、是根 fiber、不提供、没 spawn 过,它的 target 变了时不整个卸载,而是:

| rt.js 的一步 | Rewind.v | 做什么 |
|---|---|---|
| `rewind ks divert\|leave` | `es_rewind` | 转去卸载(`f.rew`),ks 是声明的依赖里解析变了的键 |
| `done` | `es_done` | 撤销栈只剩不碰 ks 的 put 与读(`Kept`)时,回到 Loading 并等着(`f.wait`)。视图去掉 ks,程序换成栈顶的 `at` |
| `resume` | `es_resume` | 等着时,全部依赖都能解析、留下的键没变,就换上完整的视图,照常加载 |
| `give divert`,或 `restart` | `es_give` | 等着时留下的键变了、被 dispose 或 restart,就放弃(`f.give`),转去卸载 |
| `deeper ks'` | `es_deeper` | 放弃途中又有键变了(ks'),而栈里只剩不碰 ks' 的项,就带着 ks ++ ks' 再等 |
| `undo`、`unloaded` | `es_undo`、`es_rew_unloaded`、`es_unloaded` | 撤不到 `Kept` 就一直撤,卸载完回到普通的 fiber |

2026-12-24 起 rt.js 还留下不碰任何键的资源与 `on` 登记(第 32 节)。`Ext/RewindKeyFree.v` 证明这仍是 `Kept`:资源读作世界键上的操作,`on` 登记不是项。

演算允许的比 rt.js 做的多:ks 可以任取,`Kept` 成立后还可以接着撤,被 dispose 的 fiber 也可以更深地回卷。rt.js 每处都取一个确定的选择:ks 取变了的键,`Kept` 一成立就停,dispose 之后不再回卷。

等着的 fiber 处在 Loading,视图里没有去掉的键,所以不挡那些键的提供者卸载(守卫 `held` 只看视图)。它也不挡耐心调度(第 16 节):"没有 fiber 在加载"不把等着的算进去,否则去掉的键的提供者永远开始不了。

### 21.3 前端

两版前端都可以声明回卷:Racket 写 `#:rewind`,OCaml 写 `~rewind:true`。声明了的插件生成 freer 形式,其余插件的输出一个字节都不变。

- **形式。** 每条指令是 `return { op: 指令, next: (输出) => { 余下 } };`,`done` 是 `return { done: true };`,`fail` 是 `return { op: I.fail(…), next: null };`。
- **处理器。** `on`、`each` 的处理器写成 `(x) => { … }`,也是 freer 形式。运行时给反应子 fiber 带上父插件的 `freer`。
- **顺序组合。** 生成器形式里,`(when c s)` 之后的语句靠带标签的块和 `break` 接上;freer 形式里 `break` 跨不过续延的函数边界,于是把后面的语句写成局部函数 `const L1 = () => { … };`,两个分支走完都 `return L1();`。
- **AST。** 多一项 `(rewind)`。链接检查、证书、波及分析、升级检查照常读它。
- **拒绝。** 声明了回卷又提供或导出,Racket 版在展开期报错,OCaml 版在生成时报错(`invalid_arg`)。rt.js 只回卷不提供的根 fiber。被 spawn 的插件、spawn 过的插件声明了也不回卷,只是照常卸载,这一点没有做成静态检查。

这正是 21.4 第一条所说的"由 DSL 生成时按构造保证":语言里没有可变变量,前缀绑定的值只经续延的参数流到后缀,续延调第二次时看到的是同一组值。示例是 `racket/rewind.rkt` 与 `ocaml/rewind_plugins.ml`(两版逐字相同),`test/rewind.js` 在 rt.js 上跑它们:换了 config 的提供者之后,读 config 之前的 put 留着,之后的重做,反应照常。

### 21.4 前提与局限

- **续延要能调第二次。** 后缀不能改写前缀捕获的可变状态,状态要放在续延的参数里。手写的节点不检查这一点;前端生成的按构造满足(21.3)。
- **输出。** 撤销栈的每一项除了节点,还记下这条指令的输出,续上时把它交给 `next`。put 的输出是 `undefined`,对应 `Services/Listeners.v` 的输出 `tt`;读的输出是读到的值。对拍覆盖 put 与读(difftest/README.md"局部回卷的对拍"),读到的值除外:演算的输出是 `tt`。
- **读入栈。** 生成器写的插件,读不入撤销栈(第 2 节)。freer 插件的读入栈,逆是恒等,和演算一样(演算的读也是 `POp`)。否则,按换掉的键上读到的值做的 put 不在那个键上,`Kept` 会把它留下,留下的就是按旧值做的效应。读入栈之后,这样的 put 压在读的上面,要撤到读之前才算 `Kept`。比较用插件写的名字(`name`),所以键卫生模式下也能回卷。
- **Cordis 上照常从头跑。** `runtime/cordis.js` 遇到节点就用 `fromFreer` 逐条交出指令,和生成器一样跑;Cordis 不能从中间续上。(12-25:`fromFreer` 删去,通用线拒绝 freer 程序,见第 34 节。)
- **恢复点由 rt.js 计算,演算只给前提。** `es_done` 的程序 P 由前提 `Tr`/`Corr` 刻画,规则本身不计算它。对拍用 `ExtractRewind.v` 的 `rwalk` 沿留下的项走程序体,读出前提要求的程序,再要求 rt.js 续上之后每一步的指令都与它相同。`rwalk` 满足前提这一点没有证明。

## 22. 局部 catch(2026-12-24)

有了 freer 形式(第 21 节),程序可以标一个选择点:`try A else B`。A 中途失败时,fiber 不整个卸载,而是撤到选择点,保留之前的项,改走 B。演算一侧是 `theories/Ext/Catch.v`,rt.js 与它逐步对拍(difftest/README.md"局部 catch 的对拍")。

### 22.1 写法

```racket
(try ((put tools (record [name (field cfg prefix)] …))
      (when (not (field cfg enabled)) (fail "disabled")))
     (else (put tools (record [name "plain"] …))))
```

OCaml 写 `try_ 主体 handler`。两条路走完都接着往下。生成的 JS 是 freer 形式,用两条控制指令:

```js
return { op: I.try((() => { /* handler 的节点 */ })()), next: () => {
  /* 主体; 走完是 */ return { op: I.endTry(), next: () => { /* 余下 */ } };
} };
```

`I.try(handler)` 开一个选择点,`handler` 是节点,而不是函数。`I.endTry()` 关掉最近开的那个。两条都不是演算的步:`freerGen` 在交出下一条指令之前就处理掉它们,不进撤销栈,也不出现在 rt.js 的日志里。

用了 `try` 的插件自动生成 freer 形式,不必另外声明。前端先按生成器形式试渲染一遍,见到 `try` 就改用 freer 形式重来。生成的插件有 `freer: true`,但没有 `rewind: true`。

### 22.2 规则

`_ctl` 在 `I.try` 处记下一帧 `{depth: 撤销栈的长度, handler}`,在 `I.endTry` 处弹掉。每压一项进撤销栈,这一项也记下当时开着的帧(`frames`),这样局部回卷续上时(第 21 节)也能恢复它们。

加载中失败时,如果还有开着的帧,且 fiber 满足下面的条件,就记下最内层的那一帧(`f.catching`):

- 是根 fiber;
- 不提供;
- 没 dispose;
- 撤销栈里没有 spawn 项;
- 失败是程序失败(`fail`、抛错)或操作失败(被拒、解析不了)。

| rt.js 的一步 | Catch.v | 做什么 |
|---|---|---|
| `undo` | 核心的 `LUndo` | 照常一项项撤 |
| `catch` | `cs_catch` | 撤到这一帧记下的栈深时,回到 Loading:错误清掉,程序换成 handler,外层的帧照旧开着 |
| `begin` | `cs_home`,然后 `LBegin` | 重新加载从主体开始:上回走过的 handler 不算数 |

撤到栈深之前被 dispose 的,不再接,一直卸载到底。handler 里再失败,由外层的帧接住(嵌套);没有外层的帧就整个卸载。

演算允许的比 rt.js 做的多。`cs_catch` 不规定在哪个栈深接,只要求留下的项恰好是 handler 那一路的一段前缀(`Tr`/`Corr`);它也不管 `endTry`。rt.js 取一个确定的选择:最内层的开着的帧,撤到它的栈深就接。这样留下的正是选择点之前的项。主体做过的项都撤掉了,哪里也不再持有,所以不留痕迹(`catch_no_trace`)。

### 22.3 前端

- **AST。** 多一种形式 `(try 主体 handler)`。`reach.mjs`、`cert.mjs`、`upgrade.mjs` 把它当作 `seq` 那样往两边走。
- **分析。** 路径开头记一个 `(try)`,主体与 handler 的路径都列出。主体失败的路径也检查声明。
- **拒绝。** 分析器拒绝两种写法:`try in a plugin that provides`(提供或导出了名字),`try in reaction`(写在反应里)。rt.js 在这两处都不接,try 写了也不起作用。反例是 `racket/bad/try-provide.rkt`、`racket/bad/try-react.rkt` 与 OCaml 版的 `Negative.Try_provide`、`Try_react`。spawn 过的插件也不接,这一点没有做成静态检查。
- **示例。** `racket/catch.rkt` 与 `ocaml/catch_plugins.ml`,两版逐字相同。`test/catch.js` 在 rt.js 上跑它们,另有手写节点的检查:撤到选择点、嵌套、关掉之后的失败、重新加载回到主体、提供者与 dispose 了的不接。

### 22.4 前提与局限

- **外部失败不接。** `ext` 被拒、子进程崩溃之类取决于世界与调度。接住它们,加载的结局就随世界与调度变了。程序失败与操作失败在同一个视图下是确定的。
- **合流与终止没有证明。** catch 让加载的结局取决于它的失败。程序失败在固定视图下是确定的,所以合流应当保持,但没有证明。终止要求 handler 不绕回主体:前端写出的选择点只会从主体换到 handler,对拍的实例(`(i, sw)` 里 sw 只增不减)也是这样,但没有给出度量。
- **在 Cordis 上不接。** `fromFreer` 跳过两条控制指令,直接走主体:主体里的失败照常让加载失败。(12-25 删去,见第 34 节。)
- **恢复点由 rt.js 计算,演算只给前提。** 同 21.4 末条:对拍用 `ExtractCatch.v` 的 `cwalk` 沿留下的项走 handler 那一路的程序,读出前提要求的程序,再要求 rt.js 之后每一步的指令都与它相同。`cwalk` 满足前提这一点没有证明。

## 23. 试运行(2026-12-24)

`Manager.dryRun(what, { instance, limit })` 按现在的状态把一次加载走一遍,不改状态,也不执行效应。它交回会走的每条指令、结局和留下的效应。`what` 有两种:

- 已安装的 fiber 的 id:当作它此刻从头加载,它自己现有的绑定不算冲突;
- 一个插件对象:当作此刻装上的根。

### 23.1 做什么,不做什么

| 指令 | 试运行里 |
|---|---|
| `read`、`readOpt`、`entry`、`data`、`await` | 照常解析,交回真的值;freer 插件的读记进效应(同 rt.js 入栈) |
| `put`、`provide`、`spawn`、`on`、`each` | 只记下。`provide` 只与别人的绑定或自己重复的冲突 |
| `emit` | 不投递 |
| `updateData` | 不写 |
| `resource` | 不获取,句柄是占位 `{ dryRun: true }`。DSL 只能把句柄交给载荷,所以占位不影响控制流 |
| `ext` | 用记住的回答(`this.answers`),没有就停下 |
| `par` | 按 rt.js 的默认挑法(轮流)交错 |

选择点照 rt.js 的规则接住失败(`_catchable` 的那些前提),撤到帧的深度,改走 handler。

结局(`outcome`)有六种:

| 结局 | 含义 |
|---|---|
| `active` | 走完 |
| `failed` | 加载失败。效应为空:失败的加载什么也不留 |
| `blocked` | 依赖不在,开始不了 |
| `needs-world` | 要问一个还没记住回答的 `ext` |
| `waits` | `await` 的键不在(第 26 节) |
| `limit` | 走满了步数上限 |

### 23.2 预测成立的条件

条件是:从现在到这个 fiber 加载完,别的 fiber 一步也不走。演算里 fiber 自己的 `LStep` 只看视图与绑定,所以这时预测等于真的加载。别的 fiber 走了,视图或绑定就可能变,预测作废。

这一点没有证明,有测试。`test/dryrun.js` 跑 2000 个随机程序(带 `try`、`provide`、`fail` 与读),比较三样:预测与一次独自加载相同,试运行前后状态的规范序列化(`snapshot()`)不变。另查了已安装的 fiber、`needs-world`、资源与 `emit`,以及生成的 `namer`、`nested`。`test/par.js` 末项对带 `par` 的随机程序也查了一遍。

## 24. 有界循环(2026-12-24)

```racket
(loop (n (field cfg names)) #:max 4
  (put tools (record [name n] …)))
```

OCaml 写 `loop ~max:4 e (fun n -> …)`。语义是:对列表 `e` 的每一项走一遍体,再接着往下。`e` 不是列表,或长过上界,就是程序失败(`loop: not a list of at most 4`),可以被 `try` 接住。

**上界是写在源码里的正整数常量。** 启动程序因此仍然有界(第 19 节的 L1,`Bounded`)。演算本来就允许按读到的值决定程序走向(续延 κ 依赖输出),循环只是把有限次的展开写短了。不需要新的演算规则。

**两种生成形式。**

- 生成器形式:`for (const x of xs) { …; continue; }`。
- freer 形式:按下标递归的局部函数 `const L = (i) => { … return L(i + 1); }; return L(0);`。`continue` 跨不过续延的函数边界,所以要这样写。

插件里同时有 `try` 等时会改用 freer 形式。

**分析。** 循环有四类路径:

- 值不对时的失败路径;
- 走零次的路径;
- 每条走到体末尾的路径重复上界那么多次;
- 体里失败的路径,照原样。

所以循环里 `provide` 会被拒:零次的路径漏了 provide,两次的路径提供了两次。反例是 `racket/bad/loop-provide.rkt` 与 `Negative.Loop_provide`。

**示例与测试。** 示例是 `racket/catch.rkt` 的 `lister`(try 包着循环)与 `plain-lister`(生成器形式),OCaml 版逐字相同。`test/loop.js` 检查以下几点:

- 两种形式;
- 超过上界时 `lister` 改走 handler,`plain-lister` 整个失败;
- 列表变了与空列表;
- 值不是列表;
- freer 形式的重跑。

## 25. fiber 内的并发(2026-12-24)

```racket
(par ((a <- ext (record [ask "left"]))
      (put tools (record [name "left"] … (js "payload/echo.js" a))))
     ((b <- ext (record [ask "right"]))
      (put tools (record [name "right"] …))))
(put tools (record [name "gathered"] …))
```

OCaml 写 `par [ a; b ]`。`par` 至少要两个分支。各分支交错着走,全走完再接着往下。分支里绑定的名字出不了分支。

### 25.1 运行时

生成的是 freer 形式:

```js
return { op: I.par([(() => { /* 分支 0 */ })(), (() => { /* 分支 1 */ })()]), next: () => { /* 余下 */ } };
```

每个分支是一个走到 `{ done: true }` 的节点。

**每个 fiber 上真的交错**(12-25 起；原先只在不提供的根 fiber 上，见 34.3)。fiber 记着一组分支(`f.threads`),每步挑一个分支走一条指令。默认轮流;构造选项 `threads: 种子` 改成随机挑,这是对拍用的。一个分支在等外部回答(`ext`、异步获取)时,别的分支照走。各分支共用撤销栈,分支里压的项标上 `par`。

几条规则:

- **到了的回答先落地。** 这一步就是那个分支的那条指令,在交错里排在这里。
- **分支失败。** 这个分支停下,别的分支不再开始新指令。在途的回答都落地之后,整个加载才失败(`f.failAfter`)。之后落地又失败的丢掉,只算先失败的那个。`par` 外面的 `try` 照常接住。
- **视图变了、`restart`、`crash`。** 都等在途的回答落地,再转去卸载。不分支的加载本来就这样等。
- **分支里嵌套的 `par` 依次走。** 一个分支走完再走下一个(`chainFreer`)。这是交错的一种,也是固定的一种。(12-25 以前子 fiber、提供者里也这样依次走。)
- **分支里不能有选择点和等待。** 分支里的 `try` 是程序失败:撤到它的栈深,会连别的分支的项一起撤掉。键不在时分支里的 `await` 也是程序失败:分支停下时别的分支的项撤不回来。
- **回卷不从分支里的项续上。** `keptBy` 要求栈顶不是 `par` 项:续上的位置只记了一个分支。

在 Cordis 上(`fromFreer`)依次走各分支。(12-25 删去,见第 34 节。)

### 25.2 演算

`theories/Ext/Par.v`。一次加载走出的交错,是按指令生效的次序排成的一个顺序程序。在途的指令生效在它落地的那一步;它不读视图和绑定,所以早发出去不改变什么。`ps_pick` 让 Inactive 的 fiber 换成同一个插件的另一个交错(`sib`,所提供的键相同),之后照常加载。(12-25 起对根与子 fiber 都成立,原先只对根,见 34.3。)

交错是边走边定的,所以这一步要事后读:给定一次运行时的加载,交错就是它走出的次序,开始之前换成的就是这个组件。`Catch.v` 的 `cs_home` 是只有一个固定兄弟的特例。

证明的是 `par_wf_run` 与 `par_no_trace`,`prun_core` 说核心的运行都是扩展的运行。换组件时 fiber 什么也不持有,`Rewind.v` 的换记录引理照用。

### 25.3 对拍

运行时那一侧(交错的读法要靠它成立)由 `test/par.js` 对拍。做法:

1. 生成随机程序:`par` 嵌套至多三层,分支里有 put、read、ext、fail 与嵌套 par,par 外有 try。
2. 用随机的分支挑法、随机到来的异步回答跑一次。
3. 从日志取出走出的交错:立即走完的指令记在走的那一步;在途的记在落地的那一步;推迟的失败排在之后落地的回答后面。
4. 把程序里的 `par` 换成按这个交错逐条交出各分支指令的顺序程序,在不交错的运行时下再跑一遍。不交错的部分由 `difftest/rt` 对拍演算。
5. 比较这个 fiber 的每一步日志、结局、撤销栈与绑定。

20000 个随机程序全部一致。其中走了交错的 5002 个,分支等过回答的 1392 个,失败 5371 个,被 try 接住 880 个。`check.sh` 每次跑 2000 个。

### 25.4 前端

- **AST。** 多一种形式 `(par 分支 …)`,`reach.mjs`、`cert.mjs`、`upgrade.mjs` 逐个分支往下走。
- **生成形式。** 用了 `par` 的插件生成 freer 形式(同 `try`)。
- **分析。** 各分支的路径依次接起来。检查只看一条路径上有什么,不看次序,所以这样接与任何交错的结果都相同。
- **拒绝。** 分析器拒绝四种写法:`par in a plugin that provides`、`par in reaction`、`try inside a par branch`、`await inside a par branch`。反例是 `racket/bad/par-provide.rkt`、`par-try.rkt`、`par-await.rkt` 与 OCaml 的 `Negative.Par_provide`、`Par_try`、`Par_await`。
- **示例。** `racket/catch.rkt` 的 `gatherer`(两边逐字相同)。`test/par.js` 在生成的模块上查:`left` 等回答时 `right` 先登记,两个都到了再登记 `gathered`。

### 25.5 局限

- **交错的读法由测试支撑,没有证明。** 证明的只是换组件这一步保持不变式。
- **终止与合流不覆盖。** 它们都是关于固定组件的,换组件后的运行是两次换之间的核心运行。
- **没有共享变量,分支之间也不传值。** 分支只能通过各自的效应互相看见。启动程序看不到贡献(第 3.1 节),所以分支之间实际上看不见彼此。

## 26. 加载中途等待(2026-12-24)

```racket
(define-plugin late-namer
  #:inject (tools)
  #:optional (config)
  (put tools (record [name "early"] …))
  (cfg <- await config)
  (put tools (record [name (field cfg prefix)] …)))
```

OCaml 写 `await k (fun x -> …)`,`k` 是可选键。`await` 读可选键 `k`:在场时与 `read` 相同;不在时不失败,fiber 停在这条指令上(`f.awaiting`),等它出现。

### 26.1 运行时

**停着的 fiber 仍是 Loading,但不算在加载。** 耐心调度照样开始别的 fiber,提供 `k` 的那个也就能开始。不这样,等待者与提供者会互相等。`explain` 报告它在等哪个键,以及那个键为什么不在。

**键出现即视图变了。** 不提供的根 freer fiber(没 spawn 过、没 dispose)走第 21 节的局部回卷,不必声明 `rewind`:

1. 只撤碰过 `k` 的项,例如之前 `readOpt k` 得到 null 的那一读和它之后的项;
2. 从撤到的地方续上,重走到 `await`,这回读到值。

之前的项留着,token 不变。别的 fiber(生成器形式、提供者)照常卸载、重新加载。

为此 `_changedKeys` 也比较可选键(视图里记作 `?k`),`dropView` 去掉 `k` 时连 `?k` 一起去掉。以前声明了 `rewind`、又有可选依赖的插件,可选键一变就整个卸载;现在也按它回卷。

### 26.2 演算

`await k` 就是对可选键的 `read k`,只是运行时在键缺席时不走这一步。缺席时走这一步会失败,不走则什么也不改变;调度本来就可以不走任何一步。所以停着的运行仍是演算的运行。

键出现后的就地续上是 `theories/Ext/RewindOpt.v`(2026-12-24 补证),它把 `Rewind.v` 与 `Ext/Optional.v` 合在一起。`Optional.v` 里,fiber 的组件是一对 `(c, S)`:基础组件,加上开始加载时在场的可选键。在场集一变就重载。`RewindOpt.v` 在 `Optional.v` 的扩展步之外加一条 `ro_grow`,前提如下:

- fiber 在转去卸载之后、没有失败;
- 是不提供、没 spawn 过、没 dispose 的根。

这时它可以停在撤到一半的地方,变成 `(c, present γ c)` 的 Loading:

- 留下的项不动;
- 视图是新的依赖此刻解析出的(`resolve`);
- 续上的程序由前提给出,同 `es_done`、`cs_catch`:新组件按新视图的一段轨迹(`Tr`),恰好产生了留下的项(`Corr`)。

它相当于 `Rewind.v` 的 `es_done` 紧接 `es_resume`,中间按 `Optional.v` 的 `X-Begin` 换在场集。新视图在续上时已经齐了,所以不需要去掉键的那个组件。

| rt.js 的一步 | RewindOpt.v |
|---|---|
| `rewind k divert` | `ro_x`:`Optional.v` 的转去卸载(在场集变了) |
| `undo` | `ro_x`:核心的 `LUndo` |
| `done` 之后 `resume` | `ro_grow` |

证明的定理:

- `ro_wf_run`:安全,什么也不假设;
- `ro_no_trace`:恢复,撤掉的项不留痕迹,前提同 `StateInv.sinvw_step`;
- `rorun_x`:`Optional.v` 的运行都是扩展的运行;
- `ro_grow_empty`:全部撤光时前提总能满足,这一步就是 `Optional.v` 的重载;
- `ro_kept_pid`:留下的、碰新依赖的项,都是在新视图给的那个 pid 下做的。所以碰了换过提供者的键的项,以及碰了消失的可选键的项,都留不下。

`Print Assumptions` 是 closed。

演算不规定撤到哪里。前提本身可以计算判定:`theories/Ext/RewindOptResume.v`(2026-12-24)的 `cresume` 沿保留的项走新组件的程序体并逐项检查,前提成立当且仅当它有结果(`premise_iff`);程序体不随在场集变、保留的键提供者没换时一定有结果(`ro_grow_same_body`)。它不会自动成立,因为程序体按在场集选。rt.js 的停止点满足前提、续点等于 `cresume` 这一点没有证明,由测试支撑:`test/await.js` 跑随机程序(带 put、read、`readOpt k`、多个 `await k`,三成是生成器形式),比较先装等待者、后装提供者,与先装提供者的一次加载,结局相同。3000 个里就地续上 2145 个,重新加载 855 个。另查了:

- token 不变、不撤;
- 撤到那一读之前;
- 生成器形式与提供者整个重来;
- 不挡耐心调度;
- `dispose`、`restart`、试运行(`waits`)与 `explain`;
- 分支里的 `await`。

### 26.3 前端

- **形式。** AST 多 `(await k x 体)`,同 `read?` 那样绑定。
- **生成形式。** 用了它的插件生成 freer 形式:就地续上要从节点重走。
- **检查。** 展开期查 `k` 在 `#:optional` 里;OCaml 版由键的类型查(`'o Key.t`)。分析里与 `read?` 一样记进报告行的 `read?=`。
- **示例。** `late-namer`,两边逐字相同。`test/await.js` 在生成的模块上查:先装停在 `await config` 上,`config` 装上后登记,`early` 不撤。

## 27. 在 fork 上跑 freer 程序(2026-12-24)

第 21–26 节的扩展原先只在 rt.js 上。现在 fork（`alpha-beta-eta/cordis`，私有）的分支 `feat/freer` 把它们做成了包 `@cordisjs/freer`，跑在 fork 的核心上。fork 的提交：`c24e2f1` 是核心的回卷(含 27.3 查出的修复)，`a5b0fe5` 是这个包。用法见包的 `README.md`。

本节记的是包最初的做法：核心重跑 `apply`、按位置认领留下的效应，包读核心的内部状态。fork 线(第 33 节)把这些换成了加载句柄(33.2)，包不再重跑、不再读内部；这里的对拍与发现照旧成立。

### 27.1 为什么不改适配层

`runtime/cordis.js` 是照 dsh 带的那份 Cordis 写的。它监听 `internal/plugin` 事件，把 fiber 状态当数字比较，还接住了 `_setEpoch`，把 epoch 当字符串处理。fork 基于上游 4.0.0-rc.16（`8dece7f`），这几处都变了：事件改名为 `internal/fiber`，`FiberState` 是字符串，epoch 是数字。所以 `test/cordis.mjs` 经 `CORDIS_ENTRY` 指到 fork 时，第二项就失败。它的 `settle` 收不到 fiber，什么都没加载就返回了；改成看 `internal/fiber` 以后，每个 fiber 又都因为 `epoch.indexOf is not a function` 失败。指到上游 `2d9c081` 时，前几项能过，到第 244 行 `restart().catch` 失败（`restart()` 不再返回 promise）。适配层要移植到 4.x 才能在 fork 上跑生成的插件，这是另一件事，本节没做。现在适配层在这些版本上直接拒绝,见第 28 节。

这次的包不经过适配层。它直接用 fork 的 `rewind: true`（`c24e2f1`），每个效应都走一次 `ctx.effect`，用的是同一个 setup 函数；每次访问都记进 fork 的回卷日志（`_noteAccess`）。服务变了，fork 撤到第一次访问它之后、等它回来，然后重新调用 `apply`。包这时不从头跑程序：它按次序接管留下的效应，补记留下的访问，然后从撤到的那条访问的节点续上。

### 27.2 各项扩展怎样落到 fork 上

| 扩展 | rt.js | fork 上的包 |
|---|---|---|
| 就地回卷（第 21 节） | 撤销栈的项记下节点，从最后一项留下的项之后续上 | fork 撤效应、等依赖；包从撤到的那条访问续上，快照里带着当时开着的选择点 |
| 局部 catch（第 22 节） | 撤到选择点，走 handler | 同样撤（逆序、一个一个），并把选择点之后的访问从包的记录和 fork 的日志里一起去掉 |
| 加载中途等待（第 26 节） | 停在 `await` 上，仍是 Loading，但不算在加载 | 加载在这里结束，fiber 是 ACTIVE，`inspect(fiber).awaiting` 写着在等哪个键；键出现时 fork 按可选服务的变化回卷，包从 `await` 续上 |
| fiber 内的并发（第 25 节） | `f.threads`，按步交错 | `apply` 里的循环：在等 task 的分支不挡别的分支，task 真的同时在途；轮转规则与 rt.js 相同；回卷时整个 par 区域算一步 |
| 有界循环（第 24 节） | 前端展开 | 组合子 `loop(xs, max, body, k)` |
| 试运行（第 23 节） | `Manager.dryRun` | `dryRun(组件, { services })`，结局的名字与 rt.js 相同 |

`par` 区域算一步：区域走完时，把区域里的访问挪到区域开头（包的记录与 fork 的日志都挪）。这样，区域里读过的键一变，整个区域都撤掉，续上时从 par 节点重新交错。

### 27.3 对拍

`test/fork.mjs` 生成随机程序：两个必需键 a、b，一个可选键 k，指令有 put、read、`readOpt k`、`await k`、fail、嵌套的 try、带两三个分支的 par。同一个程序一边在 rt.js 上跑（声明 `rewind`），一边经包在 fork 上跑。事件有 k 出现、a 或 b 重启、b 消失与回来。每个事件之后比较三样：fiber 的阶段，a、b 上贡献的值（按次序），这一步撤掉的项数。种子 3、11、29 各跑 2000 个，全部一致；其中约四成带 par，每轮在 fork 上就地续上约 1430 次，catch 约 330 次。比较时放宽了三处，每处都对应一条已知的差别：

1. **b 不在时，失败与等待都记作"在等 b"。** rt.js 按 ViewFail（`errors/ViewFail.v`）在依赖消失时就清除失败；fork 的 `feat/retry-failure-on-new-view` 要等必需服务都齐了、视图确实换了才重试，这期间仍是 FAILED。b 回来以后，两边都重新加载。
2. **带 par 的程序不比撤销数，停着等的时候也不比留下了多少项。** rt.js 留下的最后一项若落在 par 区域里，就不续上，整个重新加载（`keptBy` 的 `acc[0].par`）。包续在区域之后那条访问上，或者续在 par 节点上，撤得少。
3. **撤销数只要求 fork 不多于 rt.js。** rt.js 从最后一项留下的项之后续上。这一项与撤到的位置之间如果有 catch 过的主体，那个主体会再走一遍：put 一次，失败，再撤一次。包从撤到的那条指令续上，不重走。2000 个程序里遇到 1 次。

不放宽这几处时，差别都落在这三类里。对拍过程中还查出、修掉了这些问题：

- 包把 par 里的失败当成不能 catch 的。rt.js 让 par 外面的选择点接住它（撤到选择点就撤掉了所有分支），包改成与它相同。
- 包的轮转游标跨 par 区域沿用，与 rt.js 每个区域从零数不同，交错因此不同。
- 回卷前后程序读到的东西都没变时，包原先从头重跑，fork 再按位置接管效应。这时一个形状相同的效应（同一个 setup、同一个标签）被接到了另一个位置上，按位置接管认不出来（SUGGESTIONS.md 8.1 第 2 条说的"认回只能是启发式的"）。现在包记下加载停在哪里（`await` 或程序末尾），从那里续上。对拍里 put 的标签也带上了键和值。
- fork 核心的一个错（修复并进了 `c24e2f1`）：回卷着等的 fiber 不理会提交时不在、后来出现的可选服务。留下的前缀是按它不在时读的，在新视图下已经不是一次加载的前缀了。核心原先跳过所有不在保留视图里的名字，现在只跳过回卷放掉的那些，这样的可选服务照样再往前撤到第一次访问它处。包的测试 "an optional key that appears meanwhile rewinds deeper" 在不带这个修复的核心上失败（a 上留着 `[1, 'none']`）。

fork 的测试：包 15 个，加上核心的 `rewind.spec.ts` 8 个，全过。fork 的全量测试里失败的只有 WSL `/mnt/d` 上的 39 个环境失败（fs 的 FIFO 与文件监视、package-manager、hmr、http 的 WebSocket），与 `FORK.md` 记的相同。typecheck 与 lint 都干净。

### 27.4 没做

- **包只有 freer 的核心指令。** 有 read、readOpt、await、fail、try、par、effect、task，以及组件自带指令到这些指令的翻译（对拍用它把 rt.js 的 put 翻成 effect）。provide、spawn、on 这些 EDSL 指令没有：它们让 fiber 有提供或有子 fiber，fork 本来也不回卷这样的 fiber。生成的插件要整个在 fork 上跑，得先移植适配层（27.1）。
- **包读 fork 的内部状态。** 用到 `_log`、`_replay`、`_committed`、`_noteAccess`，以及 catch 时截短 `_log`。所以包只能跑在 fork 上，不能跑在上游 Cordis 上。(已由 33.2 的加载句柄去掉；包仍只能跑在 fork 上。)
- **续点满足 `es_done` 的前提：演算一侧已证，实现一侧靠对拍。** 包续在撤到的那条指令上，比 rt.js 续得细。`Ext/RewindResume.v`（2026-12-24）证了：沿保留的项走程序体算出的续点（`resume`），在不带编排的扩展执行到达的每个状态里都满足 `Ext/Rewind.v` 的 `es_done`、`es_deeper` 的 `Tr`/`Corr` 前提。所以剩下的只是包与 rt.js 的续点等于这个算出的续点，仍由对拍支撑；`Ext/RewindOpt.v` 的 `ro_grow` 的前提不会自动成立（程序体按在场集选），`Ext/RewindOptResume.v` 把它化成一个计算判定（`cresume`）并给出充分条件。
- **rt.js 那两处保守的地方可以照包的做法改。** 一处是 par 区域里的项让 rt.js 不续上，另一处是 rt.js 从最后一项留下的项之后续上。改了以后，对拍就不必放宽第 2、3 处。

## 28. Cordis 的版本与代际(2026-12-24)

适配层 `runtime/cordis.js` 碰 Cordis 的内部:状态的数值、epoch 的形状、`_setEpoch`、`_error`、`_revision`、`_refresh`、`_effectiveConfig`。这些在各份 Cordis 里不一样。以前适配层不问用的是哪一份,换一份只会在运行中出错或悄悄做错(第 27.1 节在 fork 上遇到的就是这样)。现在先认人,认不出、对不上就拒绝。

### 28.1 两样都要对上

- **版本**:包名 @ 版本号,取自 `package.json`。只认版本表(`runtime/cordis-versions.js` 的 `VERSIONS`)里登记的,不按"大概兼容"放行。
- **代际**:Fiber 原型上有哪些方法(只用 `in` 看,不调用)。每一代有一条探针,一份 Cordis 必须恰好让一条成立,而且是版本表给这个版本写的那一代。版本号对、实物不对(`package.json` 与源码不是同一份,或者两份 Cordis 混用了)同样拒绝。

| 版本 | 代际 | 来源 | 探针 | 适配层 |
|---|---|---|---|---|
| `@deepseek-ai/cordis@4.2.1` | `dsh-4.2` | deepseek-harness 的 `vendor/cordis`(`9e7a095`) | 有 `resolveConfig`、`_setEpoch`,没有 `_bump` | 支持 |
| `cordis@4.0.0-rc.14` | `upstream-rc14` | 上游 `1d10b98` | 有 `_bump`、`_setEpoch`,没有 `isReady`、`resolveConfig` | 不支持:没有 `_error`、`_effectiveConfig` |
| `cordis@4.0.0-rc.15` | `upstream-rc15` | 上游 `2d9c081` | 有 `isReady`、`_setEpoch`,没有 `_advance` | 不支持:同上,事件 `internal/plugin` 改名为 `internal/fiber` |
| `cordis@4.0.0-rc.16` | `upstream-rc16` | 上游 `8dece7f` | 有 `_advance`,没有 `_setEpoch`、`_noteAccess` | 支持(第 29 节) |
| `cordis@4.0.0-rc.16+fork.6` | `fork-rc16` | 私有 fork 的 `main`(`3219692` 起) | 有 `_advance`、`present`、`fail`、`report`、`hold`、`reconfigure`、`load`、`version` | 支持,fork 线的后端(第 33 节) |

fork 原先与上游 rc.16 版本号相同,fork 提交 `4bee750` 起改成 `4.0.0-rc.16+fork`,加载句柄(`3219692`)起是 `4.0.0-rc.16+fork.6`。`.2`–`.5` 是整理 fork 历史以前的中间版本,已经合进 fork 的提交,不再存在;`+fork` 那几个提交也不登记,按第 28 节的规矩拒绝。semver 比较时忽略 `+` 之后的部分,所以 fork 里 `^4.0.0-rc.16` 的依赖照样满足。`@cordisjs/freer` 在核心没有加载句柄时直接报错。

### 28.2 身份从哪里来

- **经加载钩子运行时**:`edsl/register.mjs` 在 `checker/register.mjs` 之上记下身份(`checker/` 封存,不改它)。
  - 用 `CORDIS_ENTRY` 时,从入口往上找第一个 `package.json`,它的 name 必须是 `cordis` 或 `@deepseek-ai/cordis`。来源里记下那个目录的提交号,工作区有改动时注明。
  - 用 dsh 带的那份时,`checker/.vendor/SOURCE` 里记着复制时 dsh 的提交,`package.json` 从 dsh 仓库的同一个提交取(`git show`),不读 dsh 的工作区。
- **别的宿主**:调 `useCordis({ name, version, Fiber })`,`Fiber` 是宿主用的那份 Cordis 导出的类。

两样都没有时,`toCordis` 抛错,不猜。所有经适配层的测试、教程、`difftest/run.sh` 都改用 `--import ./edsl/register.mjs`。

### 28.3 什么时候查

- `toCordis` 时查版本表、代际与适配层是否支持,不对就同步抛给宿主,插件根本装不上。
- 每次 `apply` 再查 fiber 是不是这份 Cordis 的 `Fiber` 的实例。两份 Cordis 混用时,加载在第一条指令之前失败。
- `test/fork.mjs` 也先认人:构建出来的核心必须是 `cordis@4.0.0-rc.16+fork.6`,实物是 fork 一代。

### 28.4 检查

`test/versions.mjs` 在加载钩子选的那份 Cordis 上检查:

- 身份就是期望的版本,实物的代际与版本表相同,只有一条探针成立;
- 按入口 `require` 到的 `Fiber` 与 `import` 到的是同一个;
- 适配层支持的版本上插件能加载,不支持的 `toCordis` 抛错,写明缺什么;
- 拿这份 Cordis 的 `Fiber` 自称表里任何别的版本,都因代际对不上被拒;自称不认得的版本被拒;
- 适配层收到另一个类的 fiber 时被拒。

`check.sh` 对五份都跑一遍:dsh 带的,`D:\cordis`(rc.14),`D:\cordis-latest`(rc.15),fork 的镜像分支 `upstream-main` 导出到 `~/.cache/cordis-edsl/upstream-<提交>`(rc.16),fork 的工作区(rc.16+fork.6)。不在的跳过,并说明跳过了哪一份。

### 28.5 后果与没做

- **(写这一节时)只有 dsh 带的那份能跑生成的插件。** 这是原来就有的事实,现在写明了。第 29 节之后 rc.16 与 fork 也能跑。`difftest/run.sh` 的 EDSL 写法(`DIFFTEST_STYLE=edsl`)在上游 rc.14 上会被拒:rc.14 没有 `_error`,原先跑得通只是因为失败按视图记录那几处没被触发,结果并不可靠。核心组件库的对拍不经适配层,不受影响。
- **适配层移植到 4.x 没做**(已由第 29 节做完)。要支持 rc.16 与 fork,得按代际分开适配层碰内部的那几处:失败按视图记录(rc.16 起由核心的视图重试承担,fork 另有 `feat/retry-failure-on-new-view`)、Active 时的外部失败、重载、配置读取。分开以后,在版本表里把对应版本标成支持,`test/versions.mjs` 就会跑"能加载"那一项。
- **dsh 升级 vendor 时要重新登记。** dsh 换了 Cordis 却没改版本号时,探针多半还能区分出来;探针也认不出时就拒绝,要新加一代。新加一代时,同时补版本表与探针,并在 `test/versions.mjs` 上跑过。

## 29. 适配层按代际分内核(2026-12-24)

第 28 节先认人;这一节让认出来的 rc.16 一代也能用。`runtime/cordis.js` 碰 Cordis 内部的地方收成一个内核接口 `K()`,按代际各写一份,别处只经它碰 fiber。版本表里 `cordis@4.0.0-rc.16`(上游 `8dece7f`)改成支持;当时的 fork 也按 rc.16 一代处理,后来 fork 有了只用公开接口的内核(第 33 节)。rc.14、rc.15 仍不支持:它们与 dsh 一代、rc.16 一代都不同,而且没有在用的宿主。

### 29.1 内核接口

| 方法 | dsh 4.2.1 | rc.16 一代 |
|---|---|---|
| `is(f, 名)`、`live(f)` | 状态是数(`PENDING`=0 … `UNLOADING`=5),live 是 1、2 | 状态就是名字,live 是 `LOADING`、`ACTIVE`、`UPDATING` |
| `gone(f)` | `uid === null` | `isDisposed` |
| `detach(ctx, d)` | 从 `fiber._disposables` 删掉 | `fiber.leak(d)`(公开方法) |
| `failure(f)` | `_error` | `_failure.reason` |
| `viewFail(f)` | 接住 `_setEpoch`(第 2 节) | 接住 `_advanceInactive`,见 29.2 |
| `crash(f, err)` | 记 `_error`,epoch 置 `__INACTIVE__`,`_unload` | 记 `_failure`,调 `_advance` |
| `reload(f)` | 清 `_error`,`_revision++`,`_refresh()` | `restart()` |
| `config(entry)` | `_effectiveConfig ?? config` | `config` |
| `report(ctx, e)` | `ctx.logger.error` | `fiber._reportError`(rc.16 没有 `ctx.logger`,读未声明的属性会抛错) |
| `selfStatus(ctx, cb)` | `ctx.on("internal/status")`,再摘下 | 上游同左;fork 挂在根上下文上,见 29.3 |

内核按 `cordisProfile()` 的 key 记住,不会在一次运行里换。没有对应内核的代际,`K()` 抛错。

### 29.2 ViewFail 在 rc.16 一代

rc.16 的 epoch 只是一个递增的数,不含依赖实例,所以不能像 dsh 一代那样拿 epoch 当视图。rc.16 一代里,视图是这次加载提交的绑定 `_committed`(依赖名到实现)。

- 每次加载开始时,`viewFail` 记下 `_committed` 里本 fiber inject 的那几项。
- 每个 fiber 的 `_advanceInactive` 只包一层:先交给原来的推进。推进完停在 `FAILED`、没有处置、暂存的绑定 `_staged` 与记下的视图不同,就清除 `_failure`,再推进一次:依赖齐了就重新加载,缺了就停在 `PENDING`。
- 先到 `FAILED` 再清除,与演算的先 L-Unloaded 再 VClear 一致。最初的写法在推进之前清除,卸载完直接从 `UNLOADING` 到 `PENDING`。difftest 的重放据 `FAILED → PENDING/LOADING` 认出 VClear,所以那样写会有 16 个用例分歧(difftest/README.md"rc.16 一代上的对拍")。
- 卸载结束时 Cordis 也走 `_advanceInactive`,所以失败的加载卸载期间视图变了,不用像 dsh 一代那样另外等卸载完(`recheckLater`)。

fork 另有"视图齐了就重试"(`feat/retry-failure-on-new-view`)。适配层这一步在依赖消失时就清除失败;fork 那一步看到失败已经清除,什么也不做,两者不冲突。

### 29.3 fork 与上游 rc.16 的一处差别

两者只有一处是适配层看得见的。fork 的 `fix/skip-hooks-of-inactive-fibers`(提交 `f99ab14`,fix(core): skip listeners of a fiber that is not live)让不再 live 的 fiber 挂的监听器收不到任何事件:fiber 一离开 ACTIVE 就停止投递,不等依赖者卸载。第 18 节的作废在途事件靠本 fiber 自己挂的 `internal/status` 监听器看见"自己进入 UNLOADING",到了 fork 上这条事件就投递不到。`test/emit.mjs` 的"作废"一项在 fork 上因此失败(处理器执行了 1 次)。

所以 fork 的内核(现在是第 33 节的 `FORK_KERNEL`)把 `selfStatus` 挂在根上下文上(根 fiber 一直 live),off 仍由撤销栈调。适配层另外两处 `internal/status` 监听(按名选择的同步)只看别的 fiber,自己不 live 以后收不到正合适,不改。

### 29.4 两代语义不同、测试按代际写的地方

测试只经 `test/gen.mjs` 看 Cordis 的状态与内部:`STATES`、`FIBER_EVENT`(dsh 一代是 `internal/plugin`,rc.16 一代是 `internal/fiber`)、`gone`、`failure`、`commits`。下面几处是 Cordis 自己的语义不同,测试按代际写,不算适配层的差别:

- **restart 一个失败的 fiber。** dsh 一代的 `restart` 不清除失败。rc.16 的 `restart` 清除失败并重新加载,同一份坏配置再失败一次,最后仍是 `FAILED`。`test/cordis.mjs` 只看最后的状态,两代相同。
- **提交配置。** dsh 一代经宿主上下文的 `internal/commit` 事件报告被接受的配置(dsh 的 loader 据此写回磁盘)。rc.16 没有这个事件,改由装插件时给的 fiber 选项 `commit` 回调报告。第 20 节的持久数据照样写进条目根的配置,但 rc.16 上的宿主要在 `ctx.plugin(插件, 配置, { commit })` 里接住它,才写得回磁盘。`test/persist.mjs` 经 `commits(root)` 观察,两代都是提交一次。
- **update 的默认尾巴。** dsh 一代的 `update` 默认重启。rc.16 在 Active 的 fiber 上发 `update` 事件,没有监听器拦下时默认尾巴同样重启。所以第 20 节的写即重启两代相同。

### 29.5 检查

- `check.sh` 的"同一组适配层测试在 rc.16 一代上":`test/cordis.mjs`、`gate`、`scope`、`each`、`config`、`keys`、`contrib`、`ext`、`prim`、`proc`、`calls`、`net`、`watch`、`worker`、`crash`、`mount`、`dom`、`world`、`layers`、`patient`、`emit`、`persist` 与教程第 8 节,在上游 rc.16(fork 的 `upstream-main` 导出到缓存)与 fork 工作区上各跑一遍,任何一项失败 `check.sh` 就失败。dsh 一代照旧跑原来那一段。
- `test/versions.mjs` 在 rc.16 与 fork 上走"能加载"那一支。

### 29.6 没做

- **宿主改写的测试只在 dsh 上跑。** `whale`、`wmcp`、`pet`、`context`、`ops`、`diet`、`view`、`compare`、`wallpaper`、`skills`、`onebot`、`genui`、`imagegen`、`qqbot`、`memory` 拿 dsh 的宿主包与原插件做对照,宿主是 dsh,用的就是 dsh 带的 Cordis。换成 rc.16 没有意义。
- **difftest 的驱动**(写这一节时没移植,随后做了)。`difftest/cordis/run.mjs` 现在先认人,再按代际读 Cordis。EDSL 写法在 dsh、上游 rc.16、fork 上的结果完全相同;fork 的 fn、gen 写法多出一组 clear,来自 fork 自带的视图变了就重试。数字见 difftest/README.md"rc.16 一代上的对拍"。`check.sh` 跑这些对拍,并断言分歧的种类不超出那里列的几种,EDSL 写法在三份上分歧数相同。
- **rc.14、rc.15 不支持。** 见 28.1 的表。

## 30. freer 程序在 Cordis 上分层运行(2026-12-24)

> 2026-12-25 撤下：通用线不再跑 freer 程序，也不再模拟它们(第 34 节)。分层的代码已从适配层删去；本节留作记录，其中的规则仍是 fork 线对拍 rt.js 时用的对照(30.2)。测试 `layered.mjs`、`layered-diff.mjs` 改名为 `freer.mjs`、`freer-diff.mjs`，只在 fork 线上跑。

第 21–26 节的扩展原先只在 rt.js 上算数。经适配层装到 Cordis 上时，freer 程序与生成器程序一样：任何依赖变了都整个重新加载。第 27 节的 `@cordisjs/freer` 只能跑在 fork 上，而且没有 provide、spawn、on 这些 EDSL 指令。这一节让适配层自己在三份 Cordis（dsh 4.2.1、上游 rc.16 `8dece7f`、当时的 fork）上跑出回卷与加载中途等待，不改核心，也不读核心的回卷日志。这是通用线的做法；fork 线现在不分层，freer 程序交给 fork 的包（第 33 节）。

### 30.1 按键分层

Cordis 的 fiber 只能整个重载，没有办法从中间续上。可是一个 fiber 的子 fiber 只在它自己 inject 的依赖变了时重载，上面的 fiber 不动。所以把程序按"第一次碰哪个键"切成几段，每段一个 fiber：

- **根层**不 inject 任何依赖，从程序开头跑。
- 程序第一次碰一个声明的依赖键 k（`read`、`readOpt`、`await`、`put` 的键；环境端口、作用域端口不算）时，这一层到此加载完，开一个子 fiber（层）从这个节点接着跑。
  - `read k`、`await k`、`put k`：层 inject k（私有依赖 inject 祖先私有服务的名字）。k 换了提供者，Cordis 只重载这一层与更深的层，上面层里的效应留着，这就是局部回卷。
  - `await k`：k 不在时这一层停在 PENDING，之前的效应留着，k 出现即续上，这就是加载中途等待。
  - `readOpt k`：层是只看 k 的外壳（`makeShell` 只看这一个键），k 来去或换提供者都从这一读重开。之后在同一层里 `await k` 而 k 不在，就停在那里，k 出现时外壳从那一读重开。
- 层接着上一层的 spawn 与反应计数，子 fiber 的作用域名与不分层时相同。层的名字是 `插件名~键`。

层只看声明的依赖，不看值。所以程序的形状（先碰哪个键）可以随读到的值变：每层从自己的节点往下走，下一层开在哪里由这一层这次走到哪里决定。

### 30.2 与 rt.js 对齐的几条

随机对拍（30.5）查出了分层与 rt.js 不一致的地方，改成下面几条：

1. **必需依赖缺着时，哪一层也不往前走，已有的效应不撤。** rt.js 里目标要求声明的依赖都解析得到，缺一个 fiber 就停着；局部回卷时没碰过的键缺了，留下的效应照样留着（`keptBy`），只是不再往前走。适配层的每一层开始跑之前先看必需依赖是否都在。缺了就停在这里（这一层算加载完），它们都回来时开一个**续层**（`插件名~+`），从同一个节点接着跑。续层不 inject 什么，所以依赖换提供者不会重跑它。根层开始时缺依赖也是这一条：什么也不做，齐了由续层从头跑。
2. **没声明 rewind 的插件只在停在 await 时回卷；spawn 过的插件不回卷。** rt.js 的 `_rewindKeys` 要求插件声明 rewind，或者此刻停在 await 上；加载完的、没声明 rewind 的 freer 插件，依赖一变就整个卸下重新加载。适配层在根上记下这次加载是否走完（走到程序末尾的那一层设标记，它被撤时清掉）。走完以后，下面两样任何一样发生，都整个重新加载根：根看到声明的依赖的解析变了（包括程序没碰过的键），或者走完的那一层因为它的键变了被撤。重新加载推到下一轮事件循环做，不在 Cordis 撤一层的中途做。rt.js 的 `_rewindKeys` 还要求撤销栈里没有 spawn：根上记着活着的子 fiber 数，不为零时（不论是否声明 rewind、是否停着）任何声明的依赖变了都整个重新加载。
3. **一层失败，整个插件失败。** 演算里一处失败撤掉全部效应。层的失败交给根（`K().crash(root, err)`），根卸载时撤掉所有层。根不 inject 依赖，Cordis 的视图里没有它们，所以 ViewFail 由根上的监听做：记下失败时各声明依赖的服务，之后任何一个变了就清除失败、重新加载（`K().reload`）。监听挂在根上下文上，因为 fork 不给不 live 的 fiber 投递事件（29.3）。根层自己失败（程序第一条就失败）也走这个监听：它把错误抛给 Cordis，只是不再 crash 一次。
4. **par 区域是一步。** rt.js 在根 fiber 上交错地走 par 的各分支，撤销栈里区域的项带着 `par` 标记；回卷撤到区域里，或者撤完以后栈顶是区域的项，`keptBy` 都不让续上，于是整个区域撤掉，从区域之前续上。适配层把一个 par 区域放进一层（`插件名~||`，不 inject 什么），区域里按顺序走（`chainFreer`），碰到的键不另开层，记作区域的键。本层看着依赖的变化：区域的键变了，重做本层；区域走完以后，一次变化要撤掉区域之后执行过的每一条指令时（按执行那条指令的层持有的键算：持有变了的键的层会重做），区域就成了栈顶，也重做本层。这个判断在变化的那一刻算清，不等 Cordis 真的撤完。最初的写法是"区域之后的指令数降到零就重做"，可 catch 撤掉那些指令时也会降到零，重做又走到同一处失败、再 catch，转不停。
5. **局部 catch 跨层。** 每层带着开着的选择点：开它的那一层，与那时那一层撤销栈的深度。失败可以接住时（同 rt.js 的 `_catchable`：顶层插件、不提供、没有活着的 spawn、程序失败或操作失败），交给最内层选择点的那一层：它撤到那个深度（这之后它自己的效应与开的层一起撤掉），开一个续层（`插件名~!`）从 handler 接着跑，选择点只剩外面的。选择点是本层开的就当场做；是祖先层开的就推到下一轮（祖先要撤掉本层，不在本层的加载中途撤），这时祖先若已经撤了（回卷或整个重新加载），这次失败随它作废。
6. **屏障之后看全部依赖。** rt.js 的 `keptBy` 要求留下的每一项都是不碰变了的键的 put 或读，或者不碰任何键的资源与 `on` 登记（第 32 节）。`each`、`provide` 不属于这几种，所以回卷一定撤到它们下面，不管变的是哪个依赖。之后停在那里，等变了的键回来。资源与 `on` 留在执行它们的那一层，那一层的键变了才随之重做，与 rt.js 撤到读那个键为止相同。适配层在程序第一次遇到 `each`、`provide`（与层目标的 put）时开一个**屏障层**（`插件名~#`，不 inject 什么），它持有全部声明的依赖（之后碰键不再开层），任何一个依赖变了，就从屏障那条指令重做本层。重做时若必需依赖缺着，就照第 1 条停在层首，同 rt.js 等在屏障之前。最初资源与 `on` 也是屏障，第 31 节的 onebot 改写因此每换一次调用期的服务就重连一次；第 32 节放宽了规则。屏障出现在 par 区域里时，区域的任何依赖变了都重做整个区域（rt.js 里区域的项带 `par` 标记，撤到它们就整个区域撤掉）。
7. **反应子 fiber 与 each 成员算 spawn，只从走完的程序起。** rt.js 把它们作为 `spawn` 项压进撤销栈（`react: true` 与 each 的成员），所以有它们在就不回卷，也不接住失败；`emit` 与 `_each` 只到 Active 的 fiber。适配层把它们计入根上活着的子 fiber 数（第 2 条），只在这次加载走完而且不在重新加载时投递事件、实化成员。分层时 Active 指程序走完，也就是最深一层加载完；不能用单层 fiber 的 live。
8. **提供的东西在走完时才看得见；提供的插件与嵌套的插件不回卷。** rt.js 的绑定只在提供者 Active 时可见（`visible`），停在 await 上的提供者，它的 `provide` 别人还看不到。适配层在分层插件执行 `provide` 时只造绑定（自己读得到），走完那一刻才真的 `ctx.provide`；占用冲突到这时才报，整个插件失败。`_rewindKeys` 要求根 fiber、不提供，所以提供了东西的插件与 spawn 出来的插件，只要声明的依赖变了，都整个重新加载（第 2 条的条件加上这两种）。
9. **外部回答变了，从根整个重来。** rt.js 的 `reconfigure` 按组件名 restart，失败停着的清掉失败重来。适配层原先记的是问的那个 fiber。分层时那是某一层，插件失败以后它已经撤了，回答变了就找不到人重启。现在记根层的 fiber。

### 30.3 代价与没做

- **fiber 多。** 每碰一个依赖键一层，可选键的层是外壳加内层两个 fiber。第 31 节的 onebot 改写，主条目在 dsh 上是 20–25 个 fiber，拆成外层与 live 子 fiber 的写法是 12–14 个（都含约 10 个宿主桩）。
- **par 按顺序走**（rt.js 的 `chainFreer`），不交错。最后的贡献（多重集）相同，次序与 rt.js 的交错不同。分支里的 await、try 照分析的规则不许写（rt.js 运行时也当作程序失败），对拍不生成。
- **重做比 rt.js 多。** par 区域的层被重做时，区域之后的东西一起重做；rt.js 有时只撤到区域之前。最后的状态相同，put 与撤销的次数多。
- **屏障让分层退回整层重做。** 有 each、provide 的程序，屏障之后的部分随任何依赖重做，与 rt.js 一致，局部回卷只留在屏障之前。资源的获取次数，适配层比 rt.js 多一些，主要在有 provide 或嵌套的例子：这两种整个重新加载，Cordis 一侧会走过 rt.js 合并掉的中间状态（30.5 有数）。
- **put 的键也分层。** 它让提供者换了时这一层与更深的层重做，与 rt.js 撤销栈里 put 项记的键一致；代价是每个 put 过的键多一层。

### 30.4 不分层的插件

只有 freer 形式的插件（`plugin.freer`）分层。生成器写的插件仍是一个 fiber，任何依赖变了整个重新加载。`await` 只能出现在 freer 程序里，出现在别处时适配层报错。

### 30.5 检查

- `test/layered.mjs`（8 项）：声明 rewind 时只撤读 b 之后的效应；不声明时加载完以后 b 消失整个卸下、回来从头重做；不声明但停在 await 时照样局部回卷，b 缺着时 k 来了也不走；await；可选读；先可选读后 await；失败与重新加载；卸载。每一项都数每个值 put 了几次、撤了几次。
- `test/layered-diff.mjs`：随机 freer 程序配随机的依赖变化，一边 rt.js，一边 Cordis。每组变化之后比较 a 上的贡献（多重集）、作用域端口 e 上的值、是否失败、还占着的资源与持久数据。
  - 程序：必需键 a、b、c（a 也是 put 的键，所以"往读过的键上 put"也在里面），可选键 k、j；指令有 put、read、readOpt、await，按读到的值 put，读到的值是 3 的倍数时失败，无条件失败；结构有 spawn（子插件读 b、往 a 上 put）、两三个分支的 par（分支里没有 await、try、spawn、par）、try（主体里可以有 par、await，嵌套至多两层，主体里失败得多些）。顶层长 2–8，一半声明 rewind。
  - 别的指令：
    - `resource`：同步或异步获取，两边各数获取与释放，比较还占着的；
    - `ext` 与 `observe`：世界的回答随"版本"变，`observe` 订阅，奇数请求异步回答，7 被拒；
    - `on`：反应往 a 上 put，读到的是事件载荷；
    - `each`：键作用域 inst 的实例 inst#1、inst#2，成员读条目，往 a 与端口 e 上 put；
    - `provide p`：另有一个消费者读 p，往 a 上 put 5000+n；
    - `data` 与 `updateData`：`#:data` 的写即重启；
    - 私有依赖 q：两成的例子里，插件由一个私有地提供 q 的父插件 spawn。
  - 依赖：五个键各自随机地初始在或不在；2–5 组变化（换提供者、消失、出现），三成的组有两个变化，中间不等系统平静，后一个变化落在加载中途。换提供者时先撤旧的、走到平静再装新的：rt.js 不让新提供者在旧的还没卸完时装上，Cordis 上这时装上的新提供者接不过服务。只撤掉（drop）时不等平静，同一组的后一个变化落在提供者卸载的中途；同一组里先 drop 再 add 同一个键时，add 之前先等平静。用到 `on` 的程序还有 emit 事件，用到 `observe` 的有世界换版本，用到 `each` 的有实例的来去。
  - 结果：种子 1–6 各 300 例、种子 7 的 1000 例，dsh、上游 rc.16、fork 上全部一致。
    - 种子 7 的 1000 例里，变化的步有 140 步留下一部分效应，146 步清空，4 步整个换掉；110 例经历过失败。
    - rt.js 一边：接住失败（catch）21 次，交错走 par 361 次，spawn 669 次，局部回卷 218 次，资源获取 386 次，外部回答 371 次。
    - 比较的快照里，有活着的反应子 fiber 的 48 次，有 each 成员（端口 e 有值）的 212 次，消费者读到 p 的 259 次，数据写过的 48 次，读到私有 q 的 19 次。
    - 一例最多 71 个 fiber（dsh），63 个（rc.16、fork）。
  - 资源获取次数（第 32 节的规则下）：种子 7 上 rt.js 386 次，Cordis 一侧 dsh 469 次、rc.16 与 fork 各 446 次；Cordis 多的 45–52 例，少的 2–4 例。第 32 节以前（资源是屏障）rt.js 456 次，Cordis 514–537 次。多出来的主要在有 provide 或嵌套的例子：这两种整个重新加载，一组里几个变化落在加载中途时，Cordis 每一步都重做一遍，rt.js 在一次 `idle` 里把中间状态合并了。少的几例反过来：rt.js 走过的中间状态 Cordis 没走。最后占着的资源两边总相同（比较里有它）。
  - 经过：生成器只有 put、读、await 时，对拍查出了 30.2 的第 1、2 条；放宽键与变化时机以后没有新的分歧，查出的两处是测试自己的错（rt.js 的 fiber id 从 0 起，`if (prov[key])` 把 0 号提供者当成不在；随机数原先是线性同余，换个种子只是同一条序列错开几位，改用 mulberry32）。加进 spawn、par、try 以后查出：spawn 过不回卷（第 2 条后半）；par 区域是一步（第 4 条）；catch（第 5 条）；根层自己的失败没有 ViewFail（第 3 条末）；以及实现里的两个错：par 层在区域里往层描述带下来的 held 集合里加键，重做时区域的键已经"持有"，不再看着它们（现在每次加载复制一份）；推后的 catch 找到的祖先已经撤了时，原先当作整个插件失败，把新一轮加载也弄坏了。
  - 加进其余指令以后查出：
    - 第 6–9 条（第 6 条起初把资源与 `on` 也当屏障，后来按第 32 节放宽）；
    - 适配层原有的两个错：
      - freer 插件的 each 成员没有把 freer 形式的处理器转成生成器（`asGen`，`on` 早就转了），成员一加载就失败。之前没有 freer 插件用 each，所以一直没露出来。
      - 条目的根没有数据声明时，`updateData` 当作操作失败，rt.js 当作写被拒（报告，不失败）。
    - 测试自己的一处：嵌套时 W 不是条目的根，它的数据声明不算数，两边都应当报"没有数据"。
  - 还没覆盖：宿主定义的作用域（defineScope，如 dsh 的 agent）上的 on/each、mount、层目标（`layer` 的 put）、scoped 键模式。
  - 每一例结束时拆掉这一例装的插件。最初没有拆，又有一版重新加载写在 Cordis 撤一层的中途：某一例里没停下的重新加载就一直转，带进后面所有的例子，最后吃光了 WSL 虚拟机的内存。现在拆掉、推后重新加载，并在输出里报一例最多几个 fiber。

## 31. 用回卷与中途等待改写 dsh-onebot-qq(2026-12-24)

> 2026-12-25：`edsl-onebot-qq-rw` 是 freer 程序，只在 fork 线上跑(第 34 节)。dsh 带的 Cordis 是通用线，拒绝它；`test/onebot-rw.mjs` 在 dsh 上现在只检查拒绝。下面的三方对照是分层还在时做的，等基于 fork 的 dsh(33.8)再在 fork 线上重做。

10.43 把 dsh-onebot-qq 0.11.0 的主条目改写成两个 fiber：外层 `edsl-onebot-qq` 持有 QQ 连接与桥（引擎）、提供私有键 onebot；live 子 fiber `edsl-onebot-qq-live` 读调用期的服务（commands、agentDefaultModel、llm，后两个可选），经 `part.cjs` 放进引擎。拆开是因为生成器程序的任何依赖一变都整个重新加载，调用期的服务要放进单独的 fiber，换实例时才不断开 QQ 连接。

有了分层（第 30 节），不必拆。`edsl-onebot-qq-rw`（`racket/dsh.rkt`、`ocaml/dsh_plugins.ml`，两个前端生成的 `dsh.js`、`dsh.ast`、`dsh.analysis` 相同）照原插件的 `apply` 写成一个 `#:rewind` 的程序：

1. 读构造引擎要用的六个服务，可选读 loader，建引擎（`root.cjs`），挂两个事件监听；
2. `await commands`、`await agentDefaultModel`、`await llm`：调用期的服务改成可选键，还没有时引擎照常起，停在 await 上；
3. 可选读 userQuestions、sessionTitle，把它们交给引擎（`part.cjs`）。

调用期的服务换实例、消失、回来，只撤回到读它的那一层，引擎与两个监听器不动。不要私有键 onebot，也不要 `#:local`。OCaml 前端为此加了 `await_port`。

### 31.1 对照

`test/onebot-rw.mjs` 在 dsh 上让三种写法走同一组场景：split（10.43 的两个 fiber）、rw（这一节）、orig（发布包 0.11.0 的原插件，`OB_ORIG` 指到它）。宿主服务是桩，NapCat 是本地的 WebSocket 服务。每格是连接建立/断开（累计）、`/model` 的回复、fiber 数：

| 步骤 | split | rw | orig |
|---|---|---|---|
| 装上，llm 还没有 | 1/0 · 无模型 · 12 | 1/0 · 无模型 · 20 | 0/0 · 未连 · 10 |
| llm 出现 | 1/0 · p1: m1 · 14 | 1/0 · p1: m1 · 25 | 1/0 · p1: m1 · 11 |
| llm 换实例 | 1/0 · p2: m2 · 14 | 1/0 · p2: m2 · 25 | 2/1 · p2: m2 · 11 |
| commands 换实例 | 1/0 · p2: m2 · 14 | 1/0 · p2: m2 · 25 | 3/2 · p2: m2 · 11 |
| llm 消失 | 1/0 · 无模型 · 12 | 1/0 · 无模型 · 20 | 3/3 · 未连 · 10 |
| llm 回来 | 1/0 · p3: m3 · 14 | 1/0 · p3: m3 · 25 | 4/3 · p3: m3 · 11 |
| agents 换实例 | 2/1 · p3: m3 · 14 | 2/1 · p3: m3 · 25 | 5/4 · p3: m3 · 11 |
| 卸载 | 2/2 · 未连 · 10 | 2/2 · 未连 · 10 | 5/5 · 未连 · 10 |

rw 每一步的连接次数与 `/model` 回复都与 split 相同。原插件把 llm 写进 inject，llm 没有时根本不连，换实例时整个重载、断线重连。agents 换实例时三者都重建连接：桥存下的 agent 属于引擎，引擎要换。

### 31.2 两种写法比

- **rw 照原插件的顺序写**，不用想哪些服务该拆到哪个 fiber、怎样经私有键把引擎交下去。split 的拆法（外层、私有键、live 子 fiber）在 rw 里由分层自动做出来。
- **fiber 多**：rw 比 split 多 8–11 个（30.3）。
- **rw 只在 dsh 上对照过。** 分层本身在三份 Cordis 上对拍过（30.5），但宿主改写的测试只在 dsh 上跑（29.6）。真实宿主上的对照（`checker/real/`）没有做。

## 32. 回卷留下不碰键的资源与 on 登记(2026-12-24)

第 30 节的对拍加进资源以后，适配层与 rt.js 在这一处分开了：适配层把资源留在执行它的那一层，只有那一层的键变了才释放；rt.js 的 `keptBy` 只留 put 与读，资源在栈里时，什么依赖变了都撤到它下面。适配层照 rt.js 改了（30.2 第 6 条最初的样子）以后，第 31 节的 onebot 改写每换一次 llm、commands 就断线重连一次（9 次连接，split 是 2 次），比原插件拆成两个 fiber 的写法还差，改写就没有意义了。

rt.js 的限制来自 Rewind.v 的 `Kept`：留下的项都是不碰 ks 的 `UOp`。rt.js 把它读成"只留 put 与读"，比 `Kept` 保守：资源在演算里也是操作，只是在世界键上（32.4）。现在放宽这一点。

### 32.1 规则

回卷留下的项（rt.js 的 `keptBy`）：不碰 ks 的 put 与读，以及资源与 `on` 登记，后两种不论 ks 是什么。其余前提不变：
- freer；
- 声明 rewind 或停在 await 上；
- 根 fiber，不提供；
- 栈里没有 spawn 项（反应子 fiber 与 each 成员都是 spawn 项）；
- 栈顶不是 par 项。

理由（32.4 有形式化）：
- 资源的参数与 `on` 的处理器只用到程序走到那里时手上的值，它们来自更早的项；回卷只在这些更早的项都留下时才留下资源与 `on`，所以那些值没有变。
- 等着的 fiber 处在 Loading，事件不投递给它；已经起了的反应子 fiber 是 spawn 项，有它们时根本不回卷。
- 留下的资源由撤销栈照常释放，回卷放弃（`es_give`）时也一样。

不放宽的：
- `each`：成员是 spawn 项；`each` 项本身跟着作用域键的实例集合变。
- `provide`：提供的插件本来就不回卷。
- 层目标的 put：它碰一个键，应当像 put 那样按键算，这里没做。

### 32.2 实现

- **rt.js**：`keptBy` 认 `KEYFREE`（`resource`、`on`）。异步获取在回答到来时才进撤销栈，原先这一处不记续点（`at`、`out`、`frames`）。资源项从来不会留在栈顶，所以不要紧；现在会了，提出 `_mark`，两处都记。
- **适配层**：`resource`、`on` 不再是屏障（30.2 第 6 条），留在执行它们的那一层。

### 32.3 检查

- `test/rewind.js` 加三项：
  - 资源与 `on` 在读 a 之前：a 换提供者时资源不重新获取，登记留着，emit 照常起反应；有了反应子 fiber 以后再换 a，整个重来，资源释放了重新获取。
  - 资源在读 a 之后：随读 a 撤掉，重新获取。
  - 异步获取的资源：回卷留下它，从它之后继续。去掉 `_mark` 时这一项失败。
- `test/onebot-rw.mjs`：rw 每一步的连接次数与 `/model` 回复又与 split 相同，表与 31.1 一样。
- `test/layered-diff.mjs` 在新规则下：种子 1–6 各 300 例、种子 7 的 1000 例，三份 Cordis 上全部一致。种子 7 上 rt.js 的资源获取从 456 次降到 386 次，少的就是回卷留下、不再重新获取的那些。

### 32.4 形式化

`theories/Ext/RewindKeyFree.v` 证明这条规则不需要新的项，它就是 Rewind.v 的 `Kept`。读法（编码 `Enc`）：
- put 与读是它们的键上的操作；
- 资源的获取是世界键 `kr` 上的操作，同 `errors/theories/Resource.v`：服务把这种操作标成获取，被管理的状态记下句柄；
- `on` 登记不是项：演算里处理器是组件的 `reacts`，只给 Active 的 fiber 跑，回卷不撤它们；
- `each` 登记也不是项，它的成员、反应子 fiber、spawn 是 `USpawn`；provide 是 `UProv`。

在这个读法下：
- `rt_kept`：rt.js 的 `keptBy ks` 成立、`kr` 不在 `ks` 里时，编码出的累加器满足 `Kept ks`。`rt_ks_world`：rt.js 的 `ks` 只列声明的键，世界键不是声明的键，所以条件成立。
- `rt_nosp`：没有 spawn 项（rt.js 的 `_rewindKeys` 要求）给出 `NoSp`，即 `es_rewind` 的前提。
- `rt_done`：rt.js 走的那一步就是 `es_done`。所以 Rewind.v 的安全、恢复、合流、终止与活性定理都管得到放宽后的规则。
- `rt_kept_old`：旧规则蕴含新规则，以前的回卷照旧发生。
- `rt_needs_world`：世界键若在去掉的键里，带获取的累加器都不是 `Kept`，这个条件去不掉。
- 实例 `Examples/RewindEx.v` 的 `keyfree_instance`：把键 0 读作世界键（它的提供者 A 在 D 回卷期间不变），`es_done` 在 `r2` 留下的那一项就是一次获取，`rewind_instance` 的合流就是留下资源、重做变了的键之后部分的那次回卷。

没有证明的是读法本身，它是建模的主张：资源是世界键上的操作，回卷期间世界键的提供者不变；`on` 登记的行为同组件的静态反应。rt.js 在程序执行 `on` 时才登记，可是事件只到 Active 的 fiber，那时程序已经走完，登记都在。`Print Assumptions` 对各定理都是 `Closed under the global context`。

## 33. fork 线：在 fork 上只用公开接口(2026-12-25)

接 dsh 和上游 Cordis 的 EDSL 离不开适配层：那两份 Cordis 不归我们管，演算要的语义只能在 `runtime/cordis.js` 里补，有几处还得碰 Cordis 的私有成员。私有 fork(`alpha-beta-eta/cordis`)归我们管，所以在 fork 上，演算要的语义写进 fork 的核心和包里，适配层只做翻译、只用公开接口。EDSL 的后端因此分成两条线。

### 33.1 两条线

| | 通用线 | fork 线 |
|---|---|---|
| 跑在哪 | 上游 Cordis(现在是 rc.16，`8dece7f`)、dsh 带的 Cordis 4.2.1 | 私有 fork(核心 `4.0.0-rc.16+fork.6`)，以及将来基于 fork 的 dsh |
| 语义由谁实现 | 适配层自己实现：撤销栈、外部世界、持久数据，必要时碰 Cordis 的内部(第 28、29 节)；freer 程序不支持(第 34 节) | fork 的核心与包实现，适配层只做翻译 |
| 参照 | rt.js 与演算 | 演算；rt.js 是另一份实现，不是规格 |
| 目标 | 在现有的 Cordis 上兼容地跑 | 语义正确，适配层尽量薄 |

- **语言相同，通用线少一块。** 两版前端在两条线上一样，生成器程序两条线上都能跑。freer 程序(`#:rewind`、`try`、`par`、`await`)只在 fork 线上跑，通用线拒绝(第 34 节)。
- **fork 线可以更精确。** 比如 par 区域上留下的效应更多，`reconfigure` 等异步回答到来再比较。这些差别逐条登记成两条线之间允许的差别(33.5)，不为了与 rt.js 一致而在 fork 线上退回去，也不必先改 rt.js。哪边与演算一致，由与演算的对拍决定。
- **只有 fork 能做好的特性**，通用线上拒绝，不模拟、不悄悄降级。清单见 34.3：局部回卷、局部 catch、加载中途等待、par 的真并发。
- **通用线保留它的故障模拟。** 通用线仍在适配层里模拟几样核心层面的语义，靠碰内部：失败按视图清除(rc.16 接住 `_advanceInactive`，dsh 改 `_error`、`_revision`、`_refresh`)，Active 时的外部失败(rc.16 直接写 `_failure` 再 `_advance`)。拿掉以后生成器插件的失败就与演算的 ViewFail 不同。这几处碰内部是在现有 Cordis 上兼容地跑的代价，经代际内核集中在 `K()` 里，版本表核对实物。(原先这里还有 freer 程序的分层，第 30 节；12-25 撤下，见第 34 节。)

站在通用线上，有几样不值得改用 fork 的接口：与 rt.js 共用一份实现、对拍过；生成器插件的撤销是一整个撤销器，fork 的效应落不到栈里的位置上；改用会与 rt.js 对拍出分歧。在 fork 线上这些理由都不成立：共用的实现正是该去掉的重复，检查改为直接与演算对拍(difftest)；撤销器是适配层自己的结构问题，fork 线改结构，让每项撤销都是一个 fiber 效应；与 rt.js 的分歧按上面的原则登记。

### 33.2 fork 里为此改的

fork 的 `main` 上四个提交，用法写在 fork 的 `FORK.md` 与 `docs/guide/advanced/declarations.md`。核心版本是 `4.0.0-rc.16+fork.6`(`3219692` 起)。

**失败按视图记录、`fail`/`report`、串行撤销**(`23f5bff`)：

- **失败按视图记录。** 原先(`feat/retry-failure-on-new-view`)要求必需服务都齐了、至少一个换了实现，才清除失败；现在任何一个服务换了实现或者消失就清除，即 `errors/ViewFail.v`。依赖消失时 fiber 回到 PENDING，不停在 FAILED。
- **`fiber.fail(reason)`**：加载以外的外部失败(资源自己结束，10.56)，失败属于当前执行的视图，同加载失败。**`fiber.report(error)`** 经 `error` 事件报告。
- **`serial: true`**：卸载时逐个撤销，后登记的先撤；默认仍并发。这时 provide 的逆不等子 fiber(`fix/wait-children-reading-ancestor-provision` 那一步)：晚于它的子 fiber 已经先撤完，早于它的按 LIFO 在它之后撤，等它就永远等不到。
- **抛错的加载不回卷。** 依赖在加载中途变了时，核心按"被取代的加载"不记失败，但失败的加载没有续点，整个撤销，不留前缀。
- **排在退役提供者后面的加载**，等的绑定在加载结束前就撤了时，重新加载，不把抛了错的那次加载提交成 ACTIVE。这是 `feat/queue-retiring-provider`(SUGGESTIONS.md 2.1，已提为 #358)留下的错。

撤销按 LIFO 串行原先打算改核心的默认值。查下来上游 `941dc51`(#418)已经在 `8dece7f` 里：组件 `apply` 交出的 disposer 收进同一个效应，按后进先出逐个撤。所以默认值不改，只给要逐项登记效应的包加了可选的 `serial`。上游作者已经选了默认并发(SUGGESTIONS.md 第 4 节第 1 条)，这一项不送上游。

**`hold`、资源自己结束、重读外部世界、持久表的写**(`ac9ba90`)：

| 原先缺的 | fork 里补的 | 对应适配层的 |
|---|---|---|
| 只有异步获取 | `fiber.hold(acquire, release, label)`：同步获取，当场交回值；`acquire` 交回 promise 时抛 `TypeError`；`release` 可以交回 promise，撤销等它 | `resource` 指令的同步分支 |
| 资源自己结束 | `acquire` 收到 `end(reason)`。加载中的 fiber 在下一个效应处失败(没有就在加载完时)，活着的经 `fiber.fail` 失败，都是 `ExternalError`(`what: 'resource'`)。释放之后再调 `end` 不起作用 | `withCrash` / `onCrash`(10.56) |
| 没有 `observe` | `fiber.external(key, read, { watch })`：第一次记住回答时订阅，通知之后下一轮重读，同一轮里的多次通知并成一次；`forget` 时取消订阅 | `watchWorld`(10.58) |
| 没有 `reconfigure` | `registry.reconfigure(component, key?)`：重读记住的回答，变了的就换掉，读过它的 fiber 重启，其余不动；`equals` 默认按纯数据的结构比较(`sameData`) | `reconfigure`(10.35) |
| 没有按条目的配置回答 | `external(..., { scope: 'fiber' })` 只为这一个 fiber 记住回答；`fiber.reconfigure(key?)` 只重读它的回答 | `askConfig`、`reconfigureEntry`(10.43、10.45) |
| 持久表的写不重启 | `PersistentTable.update(key, f, { validate, equals })`：写入后重启快照里有这个键的 fiber，于是它们看得见新值；值没变不写，`validate` 不通过也不写 | `updateData`(第 20 节) |

**嵌套的效应属于外层效应**(`52f2a7e`)：

- 一个效应的 setup **同步**执行期间，同一个 fiber 上登记的效应(`ctx.effect`、`fiber.hold`、`ctx.on`、`ctx.plugin` 等)属于它：列在它的 `getEffects()` 子项里，随它撤销，setup 抛错时随它回滚。原先它们是 fiber 的顶层效应：在回卷日志里位置不对，局部 catch 撤到外层效应时也撤不到它们，所以包的 `effect` 里不能调 `hold`。
- 撤销次序：外层先跑自己的撤销，再按登记的逆序撤子项。这就是把登记次序摊平以后的后进先出：子项登记在外层的撤销函数交回之前。
- 回卷日志只记外层一项，留下外层就留下它的子项。
- 不算嵌套的：setup 里 `await` 之后登记的，以及 setup 派发事件(`emit`、`bail`、`cascade` 等)时监听器登记的。监听器是别的代码，不属于派发它的 setup。实现上 setup 栈是全局的，每次调用监听器压一道屏障。
- `leak()` 一个嵌套的效应(比如交出去的子 fiber)时，从外层的子项里摘掉，外层撤销时不再处置它。

**加载句柄：回卷只给续跑加载的包用**(`3219692`)。fork 原先让任何组件声明 `rewind: true`，续跑时把 `apply` 整个重跑一遍，第 i 次 `ctx.effect` 按 setup 的源码与 label 去对留下的第 i 个效应(第 27 节)。这对普通 TS 组件没有道理：两次运行的局部变量不同(留下的闭包看的是上一次的)，"同一个效应"只能靠源码文本猜。freer 包本来就不重跑：程序是值，包存着节点，从撤到的那条访问续上。所以：

- **普通组件不回卷。** 依赖一变整个重新加载，与上游相同；写了 `rewind: true` 也不起作用。freer 才能做的控制流(就地续上、局部 catch、par)只在 freer 包里。
- **组件选项 `resume`**，只给自己跑加载、能续跑的包用(值可以是谓词，每次要回卷时问它；`@cordisjs/freer` 用它实现"只在停在 await 时回卷")。有这个选项的组件，每次加载有一个加载句柄 `fiber.load`(`Load`)：

| 成员 | 作用 |
|---|---|
| `pending` | 还有几个留下的效应没认领；从头加载时是 0 |
| `current` | 是不是这个 fiber 当前的加载(卸载、重启、回卷都会放弃它) |
| `adopt()` | 按登记次序认领下一个留下的效应：不再 setup，交回它的 disposer；没有可认领的抛 `TypeError` |
| `discard()` | 放弃续跑：抛出核心的信号，留下的效应撤掉，从头加载 |
| `access(name)` | 记一次访问(回卷的切点按它算)，交回 `fiber.version(name)` |
| `mark()`、`undoTo(mark)`、`canUndo` | 选择点：记下日志的位置；撤回到那里(后登记的先撤，逐个等)并忘掉之后的访问；只有不提供服务、没有子 fiber 时可以撤(`Ext/Catch.v`) |
| `atomic(mark)` | par 区域算一步：区域里的访问挪到区域开头(`Ext/Par.v`) |

- 核心只核对两件事：续跑的加载在认领完之前登记了别的效应，或者加载完还有没认领的，都从头加载。认领哪一个、从哪里续，是包的事。
- `fiber.version(name)`：依赖在当前执行里绑定的实现的不透明版本，换了实现就变，不在时 `undefined`。`isControl(error)`：核心给跑加载的包的信号(排在退役提供者后面、续跑被放弃)，包原样抛回，不当作失败。
- **`@cordisjs/freer`** 只经 `fiber.load`、`fiber.version`、`isControl`，不碰核心的私有成员、不按类名认错误。选项 `rewind: true | 'await' | false`(`false` 的程序也有加载句柄，谓词恒为假，局部 catch 照用)、`catch`、`patient`、`end`(程序走完时登记的效应，停在 await 时不登记)；一律 `serial`；`ExternalError` 不包成可以接住的失败；被放弃的加载在下一个 `await` 处停下，par 的分支同样，程序不再往下走。核心没有加载句柄时拒绝。

这与 `Ext/ForestResume.v` 的读法一致(33.9)：演算里续点是 `resume` 从留下的项算出来的(`forest_done_same`)，不是从重跑里认出来的；包从存着的节点续上，按次序认领 n 个留下的顶层节点(`log_cut`)，正是这件事。

### 33.3 适配层在 fork 线上

- **内核** `FORK_KERNEL`：`state`、`isLive`、`isDisposed`、`snapshot`、`leak`、`fail`、`restart`、`report`、`config`，都是公开的。`viewFail` 什么也不做(核心自己清除)。`failure` 把核心的 `ExternalError`(没有 `kind`)记为外部失败，资源自己结束时报它的 `cause`(适配层的 `crash: ...`)，与通用线相同。`selfStatus` 挂在根上下文上(29.3)。
- **可选依赖**用核心的：`build` 交给核心 `{ inject, optional, ... }`，加载时按 `fiber.present` 算在场集。核心在在场集变了(出现、消失、换实现)时整个重新加载，即 Ext/Optional.v 的"一律重载"，不再套外壳 fiber。
- **每个插件都交给 `@cordisjs/freer`**，不走 `makeApply`：
  - freer 程序(`nativeFreer`)：EDSL 的节点译成包的节点。`read`、`readOpt`、`await` 一个声明的依赖时交给包(包记下访问)，读到的服务值再换成程序看到的值(冻结部分，或者端口读出的值)；`try`、`endTry`、`par`、`fail` 原样；其余每条指令是包的一个 `effect`，由 `machine` 执行，这次执行登记的撤销项就是这个 effect 的撤销。异步的资源获取与外部读取接一个 `task` 等回答，获取再接一个 effect 提交。
  - 生成器插件(`genFreer`)：把生成器包成一次性的 freer 链(每个节点的 `next` 只调一次，不回卷、不 catch)，每条有效应的指令是包的一个 `effect`。于是生成器插件的每项撤销也是 fiber 的效应，按 `serial` 逆序撤。开头是一个什么也不做的 `task`：生成器在加载开始以后才第一次 `next`，与 `makeApply` 相同，反应子 fiber 的程序还没开始时可以作废(第 18 节)。
  - `machine` 是从 `makeApply` 里提出来的一次加载的指令执行，通用线的生成器插件与 fork 线共用一份。
  - rt.js 的规则落在包的选项上：嵌套的与提供东西的插件 `rewind: false`，声明 rewind 的 `true`，其余 `'await'`；顶层、不提供的才 `catch`；`each`、`provide`、层目标的 put 的 effect 碰全部声明的依赖(屏障，30.2 第 6 条)，put 碰它的键，资源、`on` 与其余指令不碰键(第 32 节)。
  - `provide`：生成器插件当场让别人看见(与通用线、演算的 `PProvide` 相同)；freer 程序的到 `end` 时才真的提供(30.2 第 8 条，它的 Active 是走完)。当场 provide 撞上退役提供者时，那一项不留在待提供的集合里，否则重新加载走完时会再 provide 一次、撞上自己。
  - 子 fiber 不从 fiber 上摘下。`fiber.leak` 也会把子 fiber 移出核心的子 fiber 表，核心与包于是以为程序没有 spawn，照样回卷、接住失败。不摘时卸载会再调一次处置，处置是幂等的。
  - 每个 fiber 一份状态，跨加载保留：留下的效应(比如 `on` 的登记)的闭包属于创建它的那次加载，"程序走完了没有"要从这份共享状态读。程序走完以后才登记的撤销项(反应子 fiber、each 成员)各是 fiber 上的一个效应。
  - 根 fiber 在 freer 的标记之前登记自己的 `edsl volatile` 效应，回卷留下任何效应就留下它；续跑的加载(`load.pending > 0`)先 `adopt()` 它，不再登记。
- **资源**由核心的 `fiber.hold` 登记释放(`commit` 的 `held`)。获取仍由适配层做，`hold` 的 `acquire` 只交回已经拿到的句柄；释放时的统计(`resources`)与 leak 记录不变。`hold` 在包的 `effect` 的 setup 里调用，属于那个效应(33.2 的嵌套效应)：撤销次序、回卷与局部 catch 都由核心管。资源自己结束交给 `hold` 的 `end`。资源在加载中途结束以后，核心拒绝之后的效应；正在等的另一个异步获取回来时若本 fiber 的资源已经结束，适配层当场释放它，加载以外部失败结束。
- **外部读取**是 `fiber.external(canon(req), read, { scope, watch, equals })`：按 fiber 作答的(`pc`)用 `scope: 'fiber'`，否则 `'component'`；`equals` 按 `canon` 比较。`watch` 的通知到来时，下一轮对整个组件做 `registry.reconfigure`，与通用线、`Reconfigure.v` 相同；只重读通知的那一个键不够。`reconfigure` 在 fork 线上返回 Promise(异步回答到来再比较)。`useWorld`、`forgetWorld` 经 `registry.forget` 忘掉旧回答。
- fork 线的分支在 `runtime/cordis.js` 里只有三处：`build`、外部读取、外部世界的 API；没有拆成单独的文件。

### 33.4 没有改用的

- **持久数据**不改用 `PersistentTable`。语义不同：`PersistentTable` 的快照跨重启保留(`Persist.v` 的模型)，EDSL 的 `#:data` 是条目的配置，每次加载重新读，loader 可以改它。把一个映射到另一个，要么丢掉 loader 的改写，要么丢掉跨重启的快照。等基于 fork 的 dsh 有了以条目配置为后端的 `Storage`(33.8)，再看。
- **贡献键与 each** 不改用 `@cordisjs/contrib`、`@cordisjs/each`。按演算评估：它们与适配层的实现由同样的规则推出，语义相同，而适配层的实现还与键卫生、选择器绑定、宿主作用域接在一起，改用没有语义上的收获。对照时查出 `@cordisjs/contrib` 一处与演算不同：不带读者的 `chain(name)` 只取一个标签，演算的 chain 取全部标签。这改在 fork 里(带读者时取读者的标签)。

### 33.5 两条线之间登记的差别

- **par 区域上包留得比 rt.js 多。** `layered-diff` 在 fork 线上放宽一处，只对带 par 的程序：一行里 Cordis 留下的 a 可以多于 rt.js(多重集包含 rt.js 的)，其余字段仍须相等。回卷之后留下的最后一项落在 par 区域里时，rt.js 把整个区域撤掉，包留着它、从区域之后续上(27.3 第 2 条)；两边续上以后相同，不同只在停着等的时候。rt.js 的这处保守可以照包的做法改，要连同 `Ext/Par.v` 的规则一起动，没做。
- **`test/patient.mjs`**：闸门关着时 `twice` 场景的组件体在通用线上执行 1 次，fork 线上 2 次(`twice_rank` 两条线都是 2)。生成器插件在 fork 线上开头多一步，Y 赶在 A 的撤销窗口里 spawn 了 P，这正是演算里的窗口(P 已移除、G 还没撤)。通用线上那个窗口只有几个微任务，Y 插不进去。所以这条差别是 fork 线离演算更近。
- **耐心调度。** fork 线上用核心的 `patient`(等任何 fiber 都不在加载、卸载)，适配层的闸门只看 EDSL 的 fiber(第 16 节)。`EDSL_PATIENT=1` 只在 dsh 上跑整套。
- **difftest 的 fn、gen 写法多一组 clear**(18 例变 27 例)：依赖消失时清除失败(见证 `s11195`：insert P, insert F, dispose #0)。核心演算没有 VClear，所以重放判为分歧；这正是对齐 ViewFail 的效果。EDSL 写法不受影响。
- **资源获取比 rt.js 多**(种子 7：rt.js 386 次，Cordis 429 次)，原因同 30.5：有 provide 或嵌套的例子整个重新加载，几个变化落在加载中途时 Cordis 每一步都重做。

### 33.6 检查

- **fork 自己的测试**：core、persist、freer、contrib、each、layers、supervisor 七个包 731 个测试全过，lint 干净(`typecheck` 在 freer 测试里有三处 `internal/error` 的类型错误)。全仓库失败的 39 项与 fork 的 `FORK.md` 记的环境失败相同(WSL `/mnt/d` 上的 fs、package-manager、hmr 的文件监视、http 的 WebSocket)。
- **`edsl/check.sh`** 在两条线上都过。通用线：`layered-diff` 在 dsh 与 rc.16 上各 300/300，difftest edsl 553、intersect 0、fn-rc16 672、gen-rc16 680。fork 线(`fork-rc16`)：同一组适配层测试(`generic_on`)全过，`test/versions.mjs` 走"能加载"那一支；`fork.mjs` 500/500(就地续上 358 次，留着效应却没有续点 0 次)；difftest edsl 553(只有 insert-refused，与通用线相同)、intersect 0、fn 699、gen 707。
- **`layered-diff` 在 fork 线上**(`check.sh` 以外)：种子 1–6 各 300 例、种子 7 的 1000 例全部一致，par 放宽 3、3、1、0、0、0、6 行；种子 7 一例最多 36 个 fiber(dsh 71、rc.16 63)，资源获取 rt.js 386 次、Cordis 429 次。

### 33.7 一路查出的错

把所有插件压到 fork 的包上、跑 `layered-diff`、`fork.mjs`、difftest 与 EDSL 测试时查出，都已修掉：

- fork 核心：`serial` 下 provide 等子 fiber 等不到；抛错的加载被回卷，留下了前缀(`layered-diff` 种子 3 第 22 例：`[rewind] put 1; resource 2; ext 7`，ext 被拒的同时 b 消失)；排在退役提供者后面的加载在绑定撤走后被当成 ACTIVE 提交；资源在加载中途结束后，加载要到走完才失败；`hold` 的释放不能是异步的，串行撤销的次序会乱。
- fork 核心：效应 setup 里新登记的效应是顶层的(见 33.2)。改成嵌套以后 `mount.mjs` 又查出一处：适配层的 `each` 在 setup 里同步收到 `internal/status`，监听器建的成员子 fiber 被收进了正在跑 setup 的那个效应，agent a1 结束时 a2 的工具也撤了。于是规定监听器不算嵌套。
- `@cordisjs/freer`：被放弃的加载要到下一个效应才停，程序在两者之间照样往下走；核心的排队与续跑信号被包成操作失败，局部 catch 会接住。
- `@cordisjs/contrib`：`chain` 与演算不同(33.4)。
- 适配层：`fiber.leak` 移走子 fiber(`layered-diff` 种子 1 第 4 例)；外部读取只重读通知的键(种子 1 第 270 例，observe)；资源结束后回来的异步获取没人提交，资源丢了(`crash.mjs`，释放计数少一)；`on` 处理器里的局部变量遮住了提出来的 `st`。
- 生成器插件的 `provide` 起初沿用 freer 程序的规则推迟到走完：difftest 的 EDSL 写法在 fork 上有 3815 个分歧(原先 553)，多出的两组是 `fail`(见证 `s347`：`insert PF`)与 `instr`(见证 `s240`：`insert Pw`，Cordis 先登记了贡献，演算的下一步是 `PProvide`)。演算的 `PProvide` 当场生效，推迟只对 freer 程序成立，改回当场 provide。

### 33.8 没做

- **基于 fork 的 dsh。** 还没有这样的 dsh。它会是版本表里 fork 线的一个新条目(包名与版本号按 dsh 的，加 fork 标记，另立代际探针)。dsh 宿主那一层(`runtime/dsh.js`：端口、作用域、配置写回、loader 的 `loader/volatile-update`)要改成走 fork 的接口：条目的配置用 `external(..., { scope: 'fiber' })` 加 `fiber.reconfigure`；持久数据用 `PersistentTable.update`，存储写一个以条目配置为后端的 `Storage`。宿主改写的测试(29.6)到那时也在 fork 线上跑。
- **后端没有拆成单独的文件**，版本表的条目也没有写明属于哪条线(现在按代际选内核与 `build` 的分支)。检查在 `check.sh` 里按 Cordis 分段，没有按线重排。
- **宿主改写的测试只在 dsh 上跑**，同 29.6。

### 33.9 形式化

`theories/Ext/EffectForest.v` 与 `ForestResume.v`。演算的撤销栈是平的：一条指令压一项，资源获取是世界键上的一个 `UOp`(32.4)。fork 上一条指令是一个外层效应加它的嵌套效应，每个 fiber 的效应是一片树林。所以要证的是一个精化：把树林按顶层节点读成平的栈(读法 α)，正好是演算的累加器。拆开是四条：

1. **撤销次序**：对任意一串配对良好的登记(setup 的开始与结束成对，嵌套成括号)，树林的撤销次序(外层先撤自己，再按逆序撤子项)等于摊平后登记次序的逆序。所以分组不改变后进先出，演算的 `LUndo` 一项对应实现里一棵子树的若干步(带停顿的模拟)。
2. **切点**：回卷与局部 catch 留下前 n 个顶层节点，等于在摊平的序列上留下一个前缀，切点落在括号边界上。所以 `Rewind.v` 的 `es_done`、`Catch.v` 的 `cs_catch` 要的"留下的项是一段运行的前缀"(`Tr`/`Corr`)在实现上成立，`RewindResume.v` 的续点论证照搬。
3. **失败原子性**：setup 抛错时，回滚之后树林与之前相同。这对应演算里失败的操作不压项。
4. **一条指令一项**：包的每条 effect 指令恰好产生一个顶层节点(它的子项不算)，读法 α 下顶层节点与演算累加器的项一一对应；外部回答与监听器登记的效应不在里面(屏障与 `await` 两条规则)。

前三条只是关于括号序列与树的组合事实，不碰演算，单独成一个文件。模型：一个 fiber 的运行是事件序列，`Open e`(setup 开始)、`Close e`(setup 返回，`e` 连同收集到的子项登记)、`Abort`(setup 抛错)、`Bar`/`EndBar`(派发调用监听器，或别的 fiber 的 setup 在跑)；`exec` 是核心的记账：打开的 setup 的帧栈(`None` 是屏障)、顶层树林、回滚跑过的撤销。证了的：

- `undo_rev`：树林的撤销次序(先撤自己，再逆序撤子项)等于后序的逆序。`wb_undo`：括号良好、没有屏障与失败的运行(`WB s f`)，`exec` 从空状态建出 `f`，后序就是关闭的次序，所以撤销次序正好是关闭次序的逆序。
- `exec_barrier`：一段监听器的运行只在顶层加它自己的树，不碰本 fiber 打开的帧与它们收集到的。
- `exec_abort`、`abort_atomic`：抛错的 setup 让帧与树林照旧，收集到的按逆序撤掉。
- `wb_cut`、`exec_cut`、`undo_cut`、`log_cut`：留下前 n 个顶层节点，等于运行在括号边界上切成两段，前一段走完时没有打开的 setup；丢掉的先撤；回卷日志(根的序列)在同一处切开。
- `acc_of`、`acc_cut`、`acc_kept`、`undo_blocks`：给每个顶层节点一个演算的项(`it`)，累加器是 `rev (map it f)`，新的在头。`LUndo` 先弹的那些项正是丢掉的节点，剩下的是留下的节点；每个顶层节点的撤销是一块，演算的一次 `LUndo` 对应实现里撤一棵树。

接到续点论证的是 `theories/Ext/ForestResume.v`：

- `pop_dropped`：从树林读出的累加器开始，`LUndo` 弹出与丢掉的顶层节点一样多的项，剩下的正是留下的节点读出的累加器。
- `forest_done`、`forest_deeper`：回卷中的 fiber 持有留下的节点的累加器、它们不碰 `ks`(`Kept`)时，`RewindResume.resume` 算出的程序 P 满足 `es_done`(或 `es_deeper`)的前提，这一步可以走；而且 P 沿着恰好与留下的顶层节点一样多的事件走到，即回卷日志里留下的条数(`log_cut`)。fork 的 freer 包正是在第 n 个留下的效应之后续上。
- `forest_done_same`、`forest_deeper_unique`：对留下的项，满足 `Tr` 前提的程序只有 `resume` 算出的那一个。所以 fork 续上的，就是演算的续点。

这些定理在 `RI` 下陈述(`done_resume` 也是)，`RI` 沿不带编排的扩展运行成立(`ri_init`、`ri_run`)。`Print Assumptions` 对各定理都是 `Closed under the global context`。覆盖的范围：屏障与失败是作为一段运行的引理给出的，靠 `exec_app` 接到括号良好的段之间；没有把"段里还有屏障或失败"的一般运行写成一个关系。第四条是读法本身，与 32.4 一样是建模的主张，由 `layered-diff`、`fork.mjs` 对拍支撑。

## 34. 通用线不支持 freer 程序(2026-12-25)

局部回卷、局部 catch、fiber 内的并发、加载中途等待(第 21、22、25、26 节)只在 fork 线上。通用线(dsh 4.2.1、上游 rc.16)遇到 freer 程序就拒绝，不再用第 30 节的分层去模拟，也不退回"当生成器整个重载地跑"。

### 34.1 为什么

- **分层是模拟，模拟有边界。** Cordis 的 fiber 只能整个重载，分层把一个程序按"第一次碰哪个键"拆成子 fiber，拼出回卷与等待。拼出来的东西各有缺口：par 只能按顺序走(30.3)，等外部回答的分支挡住别的分支，而对拍只比最后的多重集，看不出来，这就是 33.1 说的悄悄降级；catch 跨层要推迟一轮；屏障之后退回整层重做；fiber 多(一例最多 71 个，fork 线 36 个)，资源获取也多。
- **这几样控制流要的是核心层面的东西。** 续点、选择点、区域算一步，fork 的加载句柄(33.2)直接给出，`Ext/ForestResume.v` 证了 fork 续上的就是演算的续点。通用线上没有对应的东西，只能靠 fiber 的结构去近似，每一处近似都要另外对拍、另外登记。
- 所以按 33.1 的原则：只有 fork 能做好的特性，通用线拒绝。

### 34.2 规则

- 前端只在插件用了 `#:rewind`、`try`、`par`、`await` 时生成 freer 形式(Racket 的 `lang.rkt`，OCaml 的 `interp.ml` 见到 `try_`、`par`、`await` 就改用 freer 形式)。所以"是 freer 程序"就是"用了这几样控制流"，适配层看插件的 `freer` 标记。
- 通用线的 `build` 遇到 freer 插件就抛错：`toCordis` 时就报，一条指令也不跑。生成器插件 spawn 一个 freer 子插件时，这条 spawn 是操作失败。
- 有界循环(第 24 节)不受影响：生成器形式里它是 `for … of`。试运行(第 23 节)是 rt.js 的，也不受影响。
- rt.js 照旧实现这几样：它是参照实现，不是哪条线的后端。

### 34.3 fork 线的特性清单

只在 fork 线上的特性，通用线上一律拒绝(34.2)。以后加的只有 fork 能做好的特性，也记在这里。

| 特性 | 写法 | fork 线上靠什么 | 依据 |
|---|---|---|---|
| 局部回卷 | `#:rewind` | 加载句柄：`adopt` 认领留下的效应，`access` 记访问，包从撤到的那条访问续上(33.2) | `Ext/Rewind.v`；`Ext/ForestResume.v` 证了续上的就是演算的续点(33.9) |
| 局部 catch | `try … else …` | `load.mark`、`undoTo`：撤回到选择点，走 handler | `Ext/Catch.v` |
| 加载中途等待 | `await k` | 包的 `resume` 谓词 `'await'`：停下的加载是 ACTIVE，`inspect(fiber).awaiting` 写着在等哪个键；键出现时回卷，从 `await` 续上 | `Ext/RewindOpt.v`；第 26 节 |
| par 的真并发 | `par` | 包的 par 循环：一个分支在等 task(外部读取、异步获取)时，别的分支照走，各分支的 task 同时在途。分支失败时等在途的 task 都落地，再让 par 失败；`par` 外面的 `try` 接得住。回卷时整个区域算一步(`load.atomic`) | `Ext/Par.v`；fork 的测试 "runs the other branches while one waits for a task"(`packages/freer/tests/index.spec.ts`) |

par 的真并发单列一项，因为通用线以前给过它的弱化形式：分层时 par 区域按顺序走(30.3)，等回答的分支挡住别的分支，只比最后多重集的对拍看不出来。现在通用线不给弱化形式，直接拒绝。

par 交错的范围，fork 线与 rt.js 曾经不同：

- **rt.js** 原先只在不提供的根 fiber 上交错，子 fiber、提供者里依次走(`chainFreer`，25.1)。
- **fork 的包**在每个 fiber 上都交错，包括子 fiber、提供者，以及 34.4 以后原样交给包的 `on`、`each` 处理器。
- 分支里嵌套的 `par`，两边都依次走。

依次走是交错的一种，所以 `freer-diff.mjs` 比较多重集时两边一致。下面先对照 `Ext/Par.v`(2026-12-25 核实)，再把 rt.js 改成在每个 fiber 上交错：


- **提供者从来都在范围内。** 交错是 `ps_pick`：一个 Inactive 的 fiber 在下一次加载之前换成另一种交错(`sib`)。对提供，它只要求换上的交错提供同样的键(`Hsprovs`)，不要求不提供。核实时它还要求 `parent f = None`，只对根，见下面的推广。
- **rt.js 比演算保守。** rt.js 不在提供者里交错，演算没有这一条；Par.v 文件头的"只在不提供的根上交错"说的是 rt.js 的做法，不是定理的前提。所以 fork 的包在根提供者里交错，在 Par.v 证的范围之内。
- **推广到子 fiber(12-25 证)。** 原先 `ps_pick` 的前提是 `parent f = None`，换上的记录 parent 置为 `None`，所以 fork 的包在子 fiber(spawn 出来的、`on` 的反应、`each` 的成员)里的交错不在证的范围内。现在 `ps_pick` 去掉这个前提，换上的记录保留原来的父 fiber。所需的是 `Rewind.v` 的 `sw_wf_par`：新记录是根，或者保留原来的父 fiber，`WF` 都成立。理由是父 fiber 的撤销栈没动，里面仍有这个子 fiber 的 `USpawn`；父 fiber 也不会是它自己，因为它不持有 `USpawn`(`Hnosp`)。原来的 `sw_wf` 是它的特例，签名不变。`par_wf_step`、`par_sinvw_step`、`par_no_trace` 的陈述不变，现在对任何 Inactive fiber 的换都成立。
- **所以 fork 的包在每个 fiber 上交错，都在 Par.v 证的范围之内。**
- **rt.js 也改成在每个 fiber 上交错(12-25)。** 原来的限制只是跟着演算当时的范围走，没有运行时自己的理由；`_run` 与 `dryRun` 里各一处条件改成只看是否在分支里。回卷与局部 catch 照旧只在不提供的根上，分支里的项照旧标 `par`。两边范围相同了，这一条差别不用再登记。
- **运行时一侧的对拍。** 分支失败、视图变了，都等在途的回答落地，再失败或卸载。`edsl/test/par.js` 的随机对拍现在把程序轮流放在根、提供者(走完再 provide)、spawn 出来的子 fiber 上跑。2000 个程序全部与走出的交错的顺序程序一致：三种各约 667 个，其中交错了的根 165、提供者 166、子 fiber 170。fork 的包由 fork 的测试与 `freer-diff.mjs` 支撑。

不在清单里的：有界循环(第 24 节)在生成器形式里也能写；试运行(第 23 节)是 rt.js 的。

### 34.4 改了什么

- `runtime/cordis.js`：删去分层(`buildLayer`、`rootFailer`、`freerStep`，以及 `makeApply`、`makeShell` 里与层有关的部分)，约 240 行；`makeApply` 只跑生成器。`touched`、`BARRIER_OPS` 是 fork 线记访问与屏障用的，留下。
- 删去 rt.js 的 `fromFreer` 与适配层的 `asGen`。它们把 freer 程序压平成生成器：`try` 直接走主体，`par` 按顺序走(第 21、22、25 节说的"在 Cordis 上"就是它)。分层以后它只剩一个用处：freer 插件的 `on`、`each` 处理器。fork 线上这些处理器原先也经它压平，`par` 因此按顺序走；现在处理器与插件同形，freer 插件的子 fiber 带 `freer` 标记，处理器原样交给包，`on` 的开头同 `genFreer` 是一个什么也不做的 task(在途事件在程序开始之前可以作废，第 18 节)。`test/catch.js` 里测 `fromFreer` 的一项删去，`loop.js`、`rewind.js` 改用 rt.js 的 `freerGen`。
- 测试：`layered.mjs`、`layered-diff.mjs` 改名为 `freer.mjs`、`freer-diff.mjs`。fork 线上照旧完整地跑；通用线上只检查拒绝(`test/gen.mjs` 的 `LINE` 与 `rejectsFreer`)。`onebot-rw.mjs` 在 dsh 上只检查拒绝 `edsl-onebot-qq-rw`。
- 第 30、31 节在 dsh 与 rc.16 上的数字是历史记录。

### 34.5 没改的

- **通用线仍模拟两样核心语义**：失败按视图清除(ViewFail)，Active 时的外部失败(33.1)。它们不是控制流，生成器插件也要；拿掉的话，通用线上的失败就与演算不同。
- **前端不分线。** 同一个程序照样生成，拒绝发生在装插件时。要在编译期就报，得让前端知道目标是哪条线，没做。
- **onebot 的 `#:rewind` 改写**在 dsh 上跑不了，三方对照要等基于 fork 的 dsh(33.8)。

### 34.6 检查

`edsl/check.sh` 全过。
- **通用线**：`freer.mjs`、`freer-diff.mjs` 在 dsh 与上游 rc.16 上都只检查拒绝。其余适配层测试照旧全过。difftest 的 edsl 写法在 dsh、rc.16、fork 上都是 553(只有 insert-refused)，intersect 0，fn-rc16 672、gen-rc16 680，与删分层以前相同。EDSL 写法本来就不用 freer 程序。
- **fork 线**：`freer.mjs` 8 项过，`freer-diff.mjs` 300/300(种子 1，par 放宽 3 行；另跑种子 7，300/300)，`fork.mjs` 500/500，difftest fn 699、gen 707。处理器原样交给包以后，这几项都没有变。
- `onebot-rw.mjs` 要 `OB_ORIG`，这次没有装原插件，check.sh 跳过了它；它在 dsh 上走的拒绝路径与 `freer.mjs` 相同。
