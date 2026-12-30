# 插件 EDSL:按构造满足组件义务(设计草案)

目标:提供一个写插件的嵌入式语言,由它生成 Cordis 插件的 JS 代码,使组件义务(`Summary.v` 的
有界、有秩、相遇受控、完整提供,以及 PLUGIN-AUDIT 的 S1–S3、L1、R1–R2，即上一轮的 (a)–(e))随构造成立,或在编译期、链接期检查。
(2026-12-21 起 `Summary.v` 的活性只要有上界的秩,合流只要秩,都不再要有界与完整提供;语言照旧保证这两条,见 15.1。)

本文只做设计,不含证明与实现。服务一侧沿用 OPLIB.md 的贡献模型,本文讨论插件一侧。

文中的 Cordis 指 dsh 的 Cordis(DeepSeek Harness `9e7a095` 里 vendored 的那份,Core 是上游 `v4.0.0-rc.12` 加 dsh 的补丁),
第 10 节的适配层与测试起初都跑在它上面;上游 Cordis(`8dece7f`)不同的地方随文注明。2026-12-24 起适配层按代际认 dsh 的
`@deepseek-ai/cordis@4.2.1`、上游 rc.16 与私有 fork(第 28、29、33 节),12-29 起还认 dsh 0.4 带的 `4.3.0`(第 38 节),12-26 起还认换上 fork 核心的 dsh 兼容包(第 37 节);freer 程序只在 fork 线上跑(第 34 节)。哪些文件、测试属于哪条线,见 [README.md](README.md)"两条线"。
第 10 节(原型记录)与第 21–37 节(freer 扩展与两条后端线)的正文分别在 [PROTOTYPE.md](PROTOTYPE.md) 与
[FREER.md](FREER.md),节号不变。
从现有形式归纳的设计原则(2026-12-27)见 [PRINCIPLES.md](PRINCIPLES.md)。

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
| 按回调身份注销(上游 #242 之前,dsh `87fda08` 之前;上游 `8dece7f` 与 dsh `9e7a095` 带的 Cordis 都已按 hook 身份注销,与令牌相同) | 按令牌撤回 | `put` 返回按令牌撤回的 disposer |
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
| 现有代码 | 当时有 `programs/cordis*.rkt` 的调度器可直接复用 (2026-12-30 已删) | 无 |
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

- **交集生命周期**(10.9):带作用域的反应 `(on ev (x) #:scope agent e …)` 即演算的 `I-React n i e`
  加上对 agent 条目键的依赖(EXTENSIONS.md 第 3 节,`Ext/Intersect.v`);`tools.restrict` 是 agent 作用域的端口。
  把子插件挂进别人的上下文用 `(mount p)`(10.59);dsh-ops 的改写(10.27)不改用它(理由见 10.59),仍把这一层留在载荷里,由回调的资源兜住。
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

状态截至 2026-12-26。原定的签名、Racket 与 OCaml 两版前端、运行时 `rt.js`、可选依赖的演算扩展、第一批改写与差分测试都已完成，过程见第 10 节以后各节。剩下的：

1. **基于 fork 的 dsh**(第 37 节)已收尾。dsh 经兼容包换上 fork 的核心(现在是 `@deepseek-ai/cordis@4.2.1+fork.14`，21.6；下面的对照与测试是在 `.11` 及以前做的，37.6、37.7)，不改源码。真实宿主上 26 个场景对照，原插件只有 image-gen 一处行为不同，是 fork 的失败按视图清除。dsh 自己的测试(72189 个)里只在兼容包上失败的剩 7 个，都查明原因、决定不补(37.6)。留下的是兼容层碰 fork 内部的几处(37.4)，以及跟进 dsh 的新版本：两条线都锚定在 dsh 0.3.0-rc.4(`9e7a095`)；dsh 已到 0.4.0-rc.1(`a27af8b`，带 `@deepseek-ai/cordis@4.3.0`，不在版本表里，拒绝)，没有迁移。
2. **rt.js 的两处保守**(27.4)：par 区域里的项让 rt.js 不续上；rt.js 从最后一项留下的项之后续上。
3. **fork 线对拍的缺口**(34.7)：层目标的 put、scoped 键模式、反应里的 par、宿主定义的作用域上的 on/each 与 `mount` 都已补。补的时候查出 fork 线上一处资源泄漏，已修(34.8)。
4. **前端不分线**(34.5)：拒绝 freer 程序发生在装插件时，不在编译期。
5. **客户端原语**(10.60)：生成的模块还不能直接在浏览器里跑。
6. **暂缓的**：Rocq → OCaml → JS 的运行时抽取(随 ROUTES.md 第 8 条冻结，`difftest/Extract.v` 已能把 `step` 抽到 OCaml)；证书的机械化(第 14 节)。

## 10. 原型(2026-11-19)

原型阶段的记录(61 个小节)在 [PROTOTYPE.md](PROTOTYPE.md),小节号 10.N 不变,本文其余各节说的 10.N 都指那里。概要:

- **语言与工具**(10.1–10.4、10.8、10.11–10.20、10.22–10.25、10.28–10.37、10.50–10.52):两版前端与垫片 `rt.js`,运行时的原语,
  调用期作用域,载荷 lint,键卫生与贡献键,外部读取,模块闸门,SES,诊断,嵌套部件与平台参数,source map,带谓词的贡献,
  按实例集合挂子 fiber,运行期会改的配置,生成时的抽象,分析器的两项检查,以及语言特性在演算里的检验。
- **Cordis 适配层与 dsh 宿主**(10.5、10.6、10.9、10.44、10.54–10.61):适配层(含按视图记录失败)、dsh 服务端口、交集生命期、
  `each` 与 `reconfigure`、SES lockdown 下的 dsh、在 dsh 0.3.0-rc.4 上重跑,以及资源自己结束、读文件与读设置、observe、
  mount、客户端原语、资源作来源。
- **改写真实插件**(10.7、10.10、10.21、10.26、10.27、10.38–10.43、10.45–10.49、10.53):十几个 dsh 插件宿主半侧的改写,
  业务逻辑原样作载荷,生命周期写成 EDSL 程序,都在真实宿主上与原插件对照过。

## 11. 待定问题

1. **宿主语言**：第 4.2 节的两步走是否成立，取决于抽取路线。抽取随 ROUTES.md 第 8 条冻结，Racket 与 OCaml 两版暂时并行。
2. **载荷隔离的强度**：只靠 lint(10.15)与可选的模块闸门(10.22)，还是在运行时再加一层隔离？docs/research/isolation.md 的结论是不用 `vm`、ShadowRealm 与进程级权限模型。SES 的 lockdown 与 rt.js、真实的 Cordis、改写的插件共存，闭包载荷可以在 Compartment 里加载(10.24)；dsh 宿主与非 EDSL 插件不改代码就接受不了整个 realm 冻结(10.54)。

已定的问题(谓词贡献中的否定 10.33、异步初始化 6.2、可选依赖的重载语义 EXTENSIONS.md 1.2、键卫生进语言 10.18、随平台与配置变的图 10.28 与 10.35)，结论都在所引的节里。

## 12. 演算之后的进展对语言的要求(2026-11-29)

原型之后，errors/、keys/ 与贡献键(CONTRIB.md)都已形式化。按"演算自足、语言跟随演算"的方向，语言和垫片都已跟上，并各自进了对拍：

- **失败按视图记录**(`errors/ViewFail.v`)：rt.js 与适配层都按 `VClear` 清除失败(10.5)。
- **资源释放失败**(`Resource.v`)：照常撤销，记入 `leaked`，只作诊断。
- **外部读取**(`Async.v`、`AsyncKind.v`)：10.20；与键卫生的组合 `keys/theories/KeysAsync.v`(10.32)。
- **键卫生**(keys/，K1–K3)：10.18；与 `keys/Scoped.v` 逐步对拍，组合与终止见 10.36、13.3。
- **贡献键**(CONTRIB.md)：10.19；谓词贡献 10.33，分层的所有者见 LAYERS.md。
- **带参数的反应**(`Ext/Intersect.v`)：10.9；Cordis 一侧 10.29，按实例集合挂子 fiber 10.34、`Ext/Each.v` 10.37。

对拍还找到并修掉 rt.js 的一处守卫：`_undo` 原先只在撤到 provide 那一项时才等依赖者，演算的 `held` 要求整个卸载都等。

资源的逆(5.2 的载荷义务)缩到原语上：`resource` 由宿主提供的成对原语顺序组合而成，义务只剩"每个原语的逆是真的逆"。插件实际碰到的外部资源与哪些能做成原语，统计在 [PRIMITIVES.md](PRIMITIVES.md)。

## 13. 没有演算保证或刻画的部分(2026-12-05)

原型做的事里,哪些演算没有说过,或只给出相对的保证。按缺口的性质分四类;每条注明出处。

### 13.1 可信基:只有对拍

| 部分 | 现状 |
|---|---|
| 前端与生成器 | "初始 AST 与 `Prog` 一一对应"只在设计上成立(3.3),没有机械化的桥;分析器(符号续延、`if` 取两支)是 `ProvOK` 的保守近似,论证是文字的(10.23) |
| `rt.js` | 手写,与抽取的 `step` 逐步对拍(第 8 节);抽取路线冻结(第 9 节第 6 项) |
| 适配层 `cordis.js` | 通用线碰 Cordis 内部,按代际集中在内核 `K()`,版本表核对实物(第 28、29 节);fork 线只用公开接口,语义在 fork 的核心与 `@cordisjs/freer` 里(第 33 节)。可选依赖的外壳与内层、键卫生的选择器与别名 fiber 只有测试与 `DIFFTEST_STYLE=edsl` 的对拍 |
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
  2026-12-30 起 10.40、10.42、10.43 不再手写这个模式,写成 `#:late`(PARTS.md 第 3 节):载荷 `part.cjs` 换成原语 `cell`,刻画不变。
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
| 被放弃的加载收尾(FREER.md 35) | `errors/theories/Settling.v`、`errors/theories/Compensation.v` | `sstep_project`、`srun_erase`、`halted_frozen`、`land_enabled`、`halted_exits`、`squiet_settled`、`settling_exact`;`crun_erase`、`Example.orphan_outlives`;`pending_loading`、`pending_waits`、`split_erase`、`Table.lost_outlives` | fork 的 `Load.settling`:每一步都是上一行运行时的一步,也是资源账本的一步;目标转向之后只落地在途的一步,之后停在原地直到 divert 或 restart;没有 fiber 装着时没有在途、没有停住的,入账的获取各计一次。对照:fork.7 适配层的补偿有一条执行,结束时 fiber 全移除、日志为空,获取仍被占着。发出与落地之间不等(36 节调度器找到的缺口)也一样落空 |
| live 子 fiber 交出服务(13.4) | `errors/theories/LiveCell.v` | `write_fresh`、`write_view_step`、`write_view_run`、`write_handle` | 写入读作 live 的获取(撤销项 `UOp`)。写入存活时 live 已装上,视图里每个供给仍按原 pid 绑着、提供者装着并持有供给且被依赖(撤不走);保留写入的步也保留视图,所以对象里不会有过期的服务;外层对象经私有键交给 live 时,对象活得比写入长 |
| 获取期间询问调用期引用(PARTS.md 3.2) | `errors/theories/LateRef.v` | `rrun_core`、`late_irrelevant`、`rquiet_core`、`late_confluence` | 获取写成可以询问引用的载荷,询问按当时的状态回答。正在加载的 fiber 自己的引用一律答"没有"、获取只问自己的引用时,每一步都是核心的一步,引用怎样回答不影响走到的状态,合流照旧。两个前提各有反例(`Examples`)。只在核心演算上,不含反应与各项扩展 |
| 静止时的调用期引用(PARTS.md P-5) | `errors/theories/LateQuiet.v` | `good_step`、`fill_settled`、`safe_step`、`cell_quiet`、`late_cell_quiet` | 没有能走的步、外层 Active 时,`#:late` 展开出的块还在,单元格里是提供 p 当且仅当键此刻可见的提供是 p:有提供者时不过期,没有时为空。前提是图无环、块没有失败;不要服务的合流前提。只在核心演算上,不含反应与各项扩展 |
| 只有块动(PARTS.md P-3) | `errors/theories/BlockLocal.v` | `kid_reachable`、`sealed_frozen`、`block_local`、`outer_local`、`late_sealed_frozen` | 从可达、落定的状态起,块依赖的键的提供者被卸载、重启、重置或新插入,外层与别的块的记录与目标不变,也没有步可走。前提是在场的只有块依赖那个键,块与它 spawn 出来的不提供键;嵌套块用一般形式。是 L1 的推论,不含执行中途的反应 |
| 键 × 可选的合流(13.3) | `keys/theories/KeysOptionalConf.v` | `kocontrol_confluence`、`koselect_confluence` | 组件不 spawn、起点满足 `CInv` 且 fiber 都是根时,两个结束于 quiet 且无失败的执行留下相同的 fiber、相同的基组件(Active 的连同在场选择)、作用域与私有环境、相同的 Active 集合与选择、相同的绑定者与候选,所以解析与平局相同。证法沿用 `ScopedConf` 的秩归纳,目标换成先选在场再选导出的 `bt'` |
| 键 × 可选的合流,有 spawn(13.3) | `keys/theories/KeysOptionalSpawn.v` | `kospawn_confluence` | spawn 出的组件与反应组件不声明可选名(父组件可以)时,两个结束于 quiet 且无失败的执行,把 Inactive 根的过时在场集合与选择规范化之后在改名下一致:同样的组件(含在场集合与选择)与活跃性、对应的绑定者、≃ 的服务状态、相同的解析与平局。子组件声明可选名时,第一次 begin 会把父 fiber spawn 的组件换成按父 fiber 选择读出的组件,核心的轨迹不变式(`Episode.Corr`)不允许,这一情形见下一行 |
| 键 × 可选的合流,子组件声明可选名(13.3) | `keys/theories/KeysOptionalSpawnB.v` | `kospawn_confluenceB` | 去掉上一行的要求:子 fiber 第一次 begin 重选在场集合时,轨迹不变式改在基组件上读(`ProjEpisode.v`),核心引理用在只差反应列表的表上(做法同 `Ext/OptSpawn.v`)。两个结束于 quiet 且无失败的执行,把每个 Inactive fiber 换成下一次 begin 会选的之后在改名下一致,解析与平局相同。不用任何公理 |
| 可选一侧的保守性(13.3) | `keys/theories/KeysOptionalCons.v` | `kosim`、`ko_back`、`ko_fwd`、`koback_run`、`kofwd_run` | 没有私有名、依赖都是导出名时,组合的基表就是可选扩展的表,两边在 `ScopedCons.R` 下走同样的步。分开的是 `ScopedCons` 的三处,再加子 fiber:它的在场集合读父 fiber 的选择,父 fiber 不声明它的可选名或选择过时时与现在可见的不同。根总是一致;子组件不声明可选名时两个方向沿执行都成立。`ScopedCons.sim` 改为只要较弱的不变式 `KW`。只用函数外延 |
| 三者组合的合流(13.3) | `keys/theories/KeysTripleConf.v` | `ktspawn_confluence` | 组合的生命周期执行就是 `oprogE None`、`TSpawns` 上 `kostep` 的生命周期执行,所以上一行的结论对它成立;spawn 出的组件与处理器实例都可以声明可选名。反应不在合流里,同核心。只用函数外延 |
| 没有声明的层的次序(13.3) | `Services/ContribOrder.v`、`Services/Layer.v` | `csort_free`、`cchain_free` | 没有声明要在谁外面的两层,`chain` 排在前面的那个在 `cchain` 里也在外面,有环被打破时也一样 |
| `reconfigure`(13.3) | `errors/theories/Reconfigure.v` | `reconfigure_outcome`、`reconfigure_agree`、`reconfigure_static`、`unfold_agree` | 选择性替换留下的组件是全部替换的一个排列,经 `Orchestrator.dynamic_agree_perm` 两者的终态在改名下一致,也与只插入新版本的冷启动一致(`chg`、`rep` 是任意参数,未变者 `rep c = c`,要 `NoFailed`;与世界的联系是建模约定);两个世界对程序可能问的请求回答相同时,展开得到同一个核心程序(用了函数外延),这是那个约定的根据 |

不打算形式化的(理由见上文各条):反应的合流、所有者的正确性、原语的逆与宿主服务规格、agent 作用域上的载荷(dsh-ops 的覆盖已换成 `each`,10.49;挂的机制仍在载荷里)、`pluginConfig`、`seal`。

## 14. 12-09 以后的形式化对语言的要求(2026-12-17)

12-09 以后形式化多了可替换性与迁移(P1)、无毛刺(P2)、事件投递(P3)、重载保留状态(P4)、波及范围(L1–L5)与统一陈述 `Unified.unified_clauses`(PROPERTIES.md、LEDGER.md、CONTRACT.md、LOCALITY.md)。据此排的五项都已做：

1. 契约证书(第 15 节)；
2. 耐心调度(第 16 节)；
3. 持久数据与升级检查(第 20 节)；
4. `emit` 进对象语言(第 18 节)；
5. 波及范围的静态诊断(第 19 节)。

几点仍然成立：

- **原插件到改写的等价只能对照。** 原插件是 TS 代码，不在模型里，给不出 `ProgR`(PROPERTIES.md 1.7 节末)。升级检查器管的是 EDSL 到 EDSL 的升级，不是改写本身。
- **证书是算出来的，不是机械化验证的。** 前提到条款由 Rocq 证明；插件满足前提这一段靠分析器(Racket 写的保守近似)与"初始 AST 与 `Prog` 一一对应"(13.1)，运行时与载荷另有各自的可信基。要再缩小一段，可以把初始 AST 打印成 Rocq 项，由 Rocq 判定 `ProvOK`、`Bounded` 与秩；这要先给 EDSL 一个一阶的深嵌入与可靠的布尔检查器，暂不做。
- **调度条件归我们定。** L4 与 Fresh 的执行条件是调度条件，不是插件义务；Cordis 做不到不影响定理，rt.js 与适配层的调度归我们定。

## 15. 契约证书(2026-12-17)

第 14 节第 1 项。`edsl/cert.mjs` 读一张表的 `.ast` 与 `.analysis`,对每个插件(根组件连同它 spawn 出的子孙)写出它满足
前提的格里的哪些原子、每条靠什么成立、因而到达哪个保证点。原子与点沿用 PLUGIN-AUDIT.md 第一部分 1.1、1.2 节(M B E K T D V;
生命周期、活性、恢复、合流),改写后的插件可以与原插件的审计逐行对照;点与 `Unified.unified_clauses` 的对应是:生命周期
是不要前提的条款,活性是 `Ranked` 与 `Obligations` 下的条款,恢复是 `RecTier`,合流是 `ConfTier`。秩、`Covers` 与
`SpawnClosed` 用 `checker/link/` 的 `checkIn` 在整张表上查。`check.sh` 对当时的五张表都跑链接期检查与证书(12-27 是七张表加教程),有 ✗ 就失败,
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

| 反例(dsh 带的 4.2.1 上;fork 线上的差别见 FREER.md 33.5) | 闸门关着 | 闸门开着 |
|---|---|---|
| `twice` | Cordis 调 apply 1 次,组件体 1 次 | apply 0 次 |
| `twice_rank` | apply 2 次,组件体 2 次(同真实 Cordis) | apply 2 次,组件体 1 次 |

- **twice 在适配层上本来就走不出来。** 适配层每条指令交出一次,A 失败撤走 G 时 Y 还在等外部读取,Cordis 在 Y spawn P 之前就放弃它;
  checker 的原始版本里 Y 是一段 `await` 之后直接 spawn,Cordis 插不进去。演算里的窗口在 A 的 LIFO 撤销中间(P 已移除、G 还没撤),
  适配层里那只是几个微任务。
- **闸门开着,Cordis 自己仍会多"开始"一次**(twice_rank 的第二次 apply),但那一次停在闸门前就被放弃,什么也没做。按演算数
  (组件体执行的次数)是一次。
- **只管 EDSL 的 fiber。** 宿主与别的插件不经适配层,闸门看不到也拦不住;混装时 L4 与 Fresh 只对 EDSL 这一部分的加载次序成立。
- **兼容。** `EDSL_PATIENT=1 sh check.sh` 整套通过,含当时 15 个改写在真实 Cordis 上(宿主服务是桩)的测试。代价是 EDSL fiber 的加载串行化。闸门默认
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
| `test/emit.js`(rt.js,当时两版的 `examples`,12-27 起只跑 Racket 版) | door → bell 的链;处置以后、卸载中都收不到;PROPERTIES.md 3.8 节 E6 的实例(R 提供 r 给 E,强制重启 R)300 个随机次序:不作废时 220 个次序里在途的处理器在 R 卸载期间开始,作废时一个也没有;发出者收不到自己的事件,载荷冻结 |
| `test/emit.mjs`(适配层,真实 Cordis) | 链;R 在 UNLOADING(等慢卸载的 E)时收不到;在途事件:不作废时处理器执行 1 次,作废时 0 次 |
| `test/cert.mjs` | 处理器发出自己的事件、经 spawn 的启动程序绕回来,B 都是 ✗ |
| 逐步对拍(`difftest/rt/run.sh 3`) | 带作用域的反应 11 348 次、核心 53 240 次全部一致:作废记成反应者离开之后的一串 `O-Dispose`,演算照样重放 |

`check.sh` 整套通过,含当时 15 个改写在真实 Cordis 上(宿主服务是桩)的测试。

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
- **适配层。** 数据放在条目根 fiber 的配置里(`config.edslData`)。写调条目根的 `fiber.update({ ...config, edslData })`:dsh 带的
  Cordis(4.2.1)发 `internal/commit`(rc.16 一代改由 fiber 选项 `commit`,FREER.md 29.4;宿主的 loader 据此写回磁盘,数据跨进程保留),默认的尾巴重启条目根。读从 `config` 取;存着的数据不合当前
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

在 dsh 的一次真实升级上跑过:git 历史里 10.53 之前的 `dsh.ast`(7547a17,存为 `test/fixtures/upgrade/dsh-7547a17.ast`)到 10.53 之后的
(`d9a52f3`,存为 `test/fixtures/upgrade/dsh-d9a52f3.ast`),即 dsh-ops 按模式开关拆开。结果不变 101、要重启 10、新增 7,动到的全在 dsh-ops:9 个部件的私有依赖变了(改由模式包装私有地提供),
根 `edsl-ops` 的 consumer 资源参数变了,新增的是 5 个模式包装与 2 个拆出的 discovery 部件;新表整张重查通过。没有一行落在
能换的两档,与这次升级的性质相符(改的是结构)。

### 20.4 检查

| 测试 | 内容 | 结果 |
|---|---|---|
| `racket/bad/data-*.rkt` | 没有声明而读、启动程序里写、写没有声明的字段、默认值与类型不符、不支持的类型 | 5 个都在展开期报错 |
| `test/persist.js`(当时两版的 examples,12-27 起只跑 Racket 版) | 冷启动读默认值、子组件读根的数据;反应里写,根恰好重新开始一次;类型不对与写回原值都不重启;宿主一侧改 label,子组件按新名字登记;重启与重置不改数据、换一个 Manager 带着数据装上读到它;升级按自动迁移带过字段、类型变了的丢掉旧值并报告 | 8 项通过 |
| `test/persist.mjs`(真实 Cordis) | 生成的 counter 在 Cordis 上写即更新、提交配置;写一次重启一次,类型不对、写回原值、未声明的字段都不调 `update`;带着 `edslData` 装上即读到,不合声明的按自动迁移恢复 | 3 项通过 |
| `test/upgrade.mjs` | 小表上的各档判定(α 等价、只差失败说明、多一步私有 put、私有键有人依赖或自己读、导出键上多一步、新行分析不过、数据声明变了、新增删除)与 dsh 的那次真实升级 | 9 项通过 |

`check.sh` 跑以上全部,整套通过;契约证书多了"持久数据"一条说明(examples 19 份,仍都到合流)。

### 20.5 没做的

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

升级检查器把这次搬迁也报出来:`test/fixtures/upgrade/dsh-d9a52f3.ast`(搬迁前,即公开历史 `d9a52f3` 的 `out/racket/dsh.ast`)到当时的 `dsh.ast`,不变 115、要重启 3(外层的数据声明是新的,
三个字段都取默认值,即没选过、照旧读配置;提示与端点子 fiber 的头部变了),新表整张重查通过。到 cordis-rocq `f8fc1f3` 的 `dsh.ast` 是不变 114、新增 3、
要重启 4:之后新增了 `edsl-dsh-agent-tool`、`edsl-dsh-mount`、`edsl-onebot-qq-rw`,`edsl-wmcp` 改用 `observe`(10.61)也要重启。`check.sh` 整套通过。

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

## 21–37. freer 扩展与两条后端线(2026-12-23 起)

这十七节在 [FREER.md](FREER.md),节号不变,本文其余各节说的第 21–37 节都指那里。

- 21 局部回卷,22 局部 catch,23 试运行,24 有界循环,25 fiber 内的并发,26 加载中途等待:rt.js 上的扩展与它们在演算里的依据。
- 27 在 fork 上跑 freer 程序,28 Cordis 的版本与代际,29 适配层按代际分内核。
- 30 freer 程序在 Cordis 上分层运行,31 用回卷与中途等待改写 dsh-onebot-qq,32 回卷留下不碰键的资源与 on 登记:30 已撤下,31 的改写只在 fork 线上跑。
- 33 fork 线:在 fork 上只用公开接口;34 通用线不支持 freer 程序。
- 35 被放弃的加载在收尾,36 确定性调度器穷举交错,37 基于 fork 的 dsh(兼容包)。

## 依赖块与调用期读取(2026-12-30)

[PARTS.md](PARTS.md):就地写一段有自己依赖的程序(`part`),与只在调用时才取、变了不重载的键(`#:late`)。两样在两个前端都已实现(OCaml 版 `ocaml/blocks.ml`):`part` 是语法糖(`racket/parts.rkt`,展开成 `provide` 加 `spawn`);`#:late` 展开成原语 `cell` 加一个块,引用只在所在 fiber 是 Active 时取得到。
agent-compare、onebot-qq 与 skills-manager 用它们改写以后各只剩一个插件(`racket/dsh.rkt`),不再手写 live 子插件。
