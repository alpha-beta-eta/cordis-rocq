# EDSL 的设计原则(2026-12-27)

目的:EDSL 的形式是按审计一条条加出来的(PROTOTYPE.md 10.x、FREER.md 第 21–37 节),每个插件的写法变成一个新形式,
没有回头归纳过。本文从现有的形式里总结出九条原则,并按它们改了语言。

**状态**:原则已落实到语言,见第 4 节的逐条记录。起点是 `622ee7a` 的 [REFERENCE.md](REFERENCE.md);现行规则以 REFERENCE.md 为准。
还没做到的列在第 6 节。Racket 与 OCaml 两个前端生成逐字相同的 AST 与 JS;表层写法不同的地方(读的形式)在第 4 节说明。

## 1. 清点:改之前与改之后

| 类别 | 改之前(`622ee7a`) | 改之后 |
|---|---|---|
| 头部选项 | 9 个 | 10 个:多了 `#:freer`(P8) |
| 读 | 7 个形式:`read` `read?` `await` `ext` `observe` `entry` `data` | 1 个形式 `(x <- read 来源 [策略])`,来源是键、`(world e)`、`entry`、`data`,策略是 `#:wait`、`#:live`(P2) |
| 写与提供 | `provide` `put` `update-data` | 不变 |
| 子插件 | `spawn` `mount` | 不变 |
| 事件 | `on`、`on #:scope`、`each`、`emit`、`fail` | 不变 |
| 资源 | `resource`,原语 12 个 | 不变 |
| 控制 | `when` `if` `try` `loop` `par` | 不变 |
| 生成期 | 8 个,与控制混在一节 | 8 个,单列一节(P7) |
| 调用期作用域的方法 | 13 个,手写 | 原语表生成 8 个,另有 `run` `release` `within` `signal` `active`(P5) |
| 位置限制 | 逐条列出 | 每条标明出自哪条不变量,报错带标记(P4) |

核心是站得住的:每条语句是演算里的一步,能撤销的把逆压进撤销栈;分析枚举每条到末尾的路径;载荷值进不了控制流
(REFERENCE.md 第 4 节);宿主端口是数据表(`hosts/*.json`),前端与运行时共用;原语只收贡献式的逆(PRIMITIVES.md)。
乱在外围:同一件事有几个名字,同一个维度拆成几个形式,位置限制逐条列出而看不出来由。

## 2. 原则

### P1 三类语句

每条运行期语句属于三类之一:读(建立依赖,绑定冻结的值)、贡献(对外产生效应,同时把逆压进撤销栈)、控制(只决定走哪条路)。
不属于这三类的是例外,要说明理由并限定位置。现在有三个:`emit`(没有逆:事件是瞬时的,靠"只投递给 Active 的 fiber"和
"事件图无环"约束)、`update-data`(效果是重启根,只能写在反应里)、`fail`(终止这条路,只能是最后一条)。分类与例外集中写在
REFERENCE.md 第 3 节开头。

### P2 读即依赖

读到的东西变了,组件就要从读的那一步起重来(或整体重载)。各种读的差别只在两个维度上:来源,与缺席或变化时怎么办。

| 写法 | 来源 | 缺席或变化时 | AST |
|---|---|---|---|
| `(x <- read k)`,`k` 必需 | 键的冻结部分 | 缺席:不开始加载;换提供者:重载 | `read` |
| `(x <- read k)`,`k` 可选 | 可选键 | 缺席:得到"缺席"值;在场集变了:重载 | `read?` |
| `(x <- read k #:wait)` | 可选键 | 缺席:停在这里等 | `await` |
| `(x <- read (world e))` | 外部世界 | 同一次运行里不变;编排者 `reconfigure` 才重问 | `ext` |
| `(x <- read (world e) #:live)` | 外部世界 | 世界通知变了:重问,回答变了即重载 | `observe` |
| `(x <- read entry)` | 作用域实例 | 实例结束:反应子 fiber 撤销 | `entry` |
| `(x <- read data)` | 根的持久数据 | 写了:根重启 | `data` |
| `(x <- read config)` | 条目配置(`#:config` 声明) | 不合声明:外部失败;配置改了:按新配置重来 | `ext` |

一个键可选与否只在头部说一次(`#:optional`),读的地方不再重复;只有要等时写 `#:wait`。表层只有一个 `read`,AST 照旧分七种,
因为它们是演算里不同的步(`Optional.xbody` 按在场集选变体、`EExt`、`Persist` 按数据选程序等)。新的读不起新名字,而是落进某个格子。

OCaml 版的组合子是带类型的宿主 API(`read`、`read_opt`、`await`、`ext`、`observe`、`entry`、`data`),它们的类型随键的种类不同,
合成一个要靠 GADT 区分键的种类,收益只在命名上,没有做。

### P3 逆的来源分级

一项贡献的逆由谁给出,决定了保证有多强:

1. 运行时:`provide`、`put` 到 EDSL 键、`spawn`、资源原语。审一次,所有插件共用。
2. 宿主:端口登记返回的 disposer。宿主的义务,宿主表上一次声明。
3. 载荷:资源模块的 `release`。每个插件自己的义务,证书的 M 一格标 △。

能下沉到上一级的就下沉。新原语必须是贡献式的逆(PRIMITIVES.md 判据);覆盖式的写法不收进原语库,而是建议宿主换成贡献式接口。

### P4 位置限制由不变量推出

位置限制是少数几条不变量的推论,每条限制标明出处;不出自不变量的标"实现范围",说明是哪一层还没做到。不变量:

- **I1 提供的线性**:每条到末尾的路径恰好提供每个声明的键一次。
- **I2 反应不改冻结部分**:反应子 fiber 随时生灭,依赖者读到的冻结部分不能随之变。
- **I3 不自反馈**:组件看不到自己的输出,也不触发自己的重启。
- **I4 局部撤销只撤这一段自己做的项**:局部撤销(catch、回卷、分支失败)撤掉的,只能是从选择点起这一段自己做的项。
  同一个 fiber 里交错着走的别的分支还以为自己的项在。
- **I5 先确立在场再用**:对一个键的操作之前,同一条路径上要先有确立它在场的一步(自己的 `provide`、读可选键之后的在场测试)。

对照表见第 3 节与 REFERENCE.md 8.2。

### P5 一个概念一个名字、一张表

同一件事只定义一次,别处机械地取用:

- 资源原语只有一张表(`runtime/rt.js` 的 `prims`)。每个原语声明它在调用期作用域里的样子(`scope`:进不进、同步还是异步获取、
  资源自己结束的信号、交出令牌还是句柄),作用域的方法由表生成。
- 计时器:`resource interval`/`timeout` 与 `c.interval`/`c.timeout` 现在是同一张表的两处取用;宿主的 `cordis-plugin-timer` 是宿主的,
  EDSL 不用。
- 名字不撞车:持续的外部读取不再叫 `observe`(写成 `#:live`),组合层的角色 `observe` 就只有一个意思;世界与资源模块的通知接口
  从 `watch` 改叫 `subscribe`,宿主作用域表里实例结束的通知从 `watch` 改叫 `onEnd`,`watch` 只剩文件监视原语一个意思。

### P6 冲突解决只有一个模型

几个提供者或几份贡献争同一个位置时,优先级唯一最高的胜出;并列时**不替任何人做选择**,由谁接手看读者能不能处理冲突:

| 位置 | 读者 | 并列时 | 出处 |
|---|---|---|---|
| 同名贡献 | 读贡献的插件,能看到冲突值 | 读到冲突值,不让谁失败 | CONTRIB.md |
| 导出名的提供者 | 依赖者,只能用一个服务 | 谁都不生效,依赖者等待 | PROTOTYPE.md 10.18 |
| 层 | 所有者,必须给出一个实际值 | 按公开的规则(标记的字典序)决胜,并报告并列 | LAYERS.md 2.4 |

三种处理都由这一条推出:能处理冲突的读者拿到冲突,不能处理的等,必须给出值的由所有者按公开规则决胜并报告。哪一种都不让
插件失败:导出名与贡献的并列,分析器报成"注意";层的并列由所有者在运行时报告。规则写进了 REFERENCE.md 第 2 节。

### P7 生成期与运行期分层

生成期的形式展开完就没了,输出里不留痕迹,展开出的语句照常过全部检查。REFERENCE.md 3.8 单列这些形式,3.1–3.7 是运行期的
全部语句。Racket 版的实现也分开:生成期的形式在 `racket/gentime.rkt`,`lang.rkt` 导入并原样导出;语句位置上的模板调用、
`for-literal`、`case-literal` 仍由 `lang.rkt` 的 `stmts1` 分派,用的是 `gentime.rkt` 导出的展开期函数。`platform-case` 留在
`lang.rkt`:它在解释时按目标平台选,不是展开期的形式。

### P8 后端能力在头部声明

`try`、`par`、`(read k #:wait)` 只在 fork 线上能跑(FREER.md 第 34 节)。写了它们的插件头部要有 `#:freer`(`#:rewind` 也算),
否则 Racket 版展开期报错,OCaml 版生成时 `invalid_arg`(`~freer:true`)。作者看头部就知道一个插件在通用线上能不能跑。
`loop` 不是 freer 形式,生成器形式也能写。

### P9 加形式的门槛

新形式要同时满足:

1. 审计或改写里有多个插件需要;
2. 不能由已有形式组合得到,也不能作为已有形式的参数(P2 的格子、原语表的一行、贡献的一个字段);
3. 归得进 P1 的一类,或者写清楚为什么是例外;
4. 位置限制能由 P4 的不变量推出,推不出的要标明是实现范围。

**语法糖例外于第 2 条。** 第 2 条防的是核心膨胀:多一种语句,演算、每个解释、每个后端都要多一条规则。语法糖展开完就没了,不增加这些,
所以能由已有形式组合得到的写法也可以加,条件是:

- 完全由展开定义:展开以后的程序照常过全部检查,不许长出展开解释不了的行为;
- 多个插件需要(即第 1 条,这里不能放宽,否则方言会越长越多)。

例外只给写法。展开时用到的新原语,照原语审(P3:逆是不是贡献式的);展开解释不了的行为是新语义,要单独说明理由并证明。
例子是 [PARTS.md](PARTS.md) 第 10 节:依赖块 `part` 属于例外,`#:late` 要的 `cell` 与"Active 之前取不到"不属于。

## 3. 位置限制逐条对照

| 限制 | 出处 | 类别 |
|---|---|---|
| 每条路径恰好 `provide` 每个声明的键一次 | I1 | 不变量 |
| `provide` 不能写在 `loop` 里 | I1:零次的路径漏了,两次的提供两次(FREER.md 24) | 不变量 |
| `provide` 不能写在反应里 | I2 | 不变量 |
| `update-data` 只能写在反应里 | I3:启动程序里写会重启自己(EDSL.md 20.1) | 不变量 |
| `#:live` 读到的回答不要含自己的贡献 | I3:否则每次重载都改变回答,永不停 | 不变量,分析只查工具表(REFERENCE.md 3.1) |
| `read` 只读冻结部分 F,读不到贡献 | I3 的一种保证:启动程序看不到共享状态 | 不变量 |
| 发出者收不到自己的事件;事件图无环 | I3 | 不变量 |
| `par` 的分支里不能写 `try` | I4:撤到它的栈深会连别的分支的项一起撤(FREER.md 25) | 不变量 |
| `par` 的分支里不能写 `#:wait` 的读 | I4:分支停下时别的分支的项撤不回来 | 不变量 |
| 往可选依赖 `put` 要写在在场测试里 | I5 | 不变量 |
| 自己提供的键先 `provide` 再读写 | I5 | 不变量 |
| 被 spawn 的插件声明了 `#:rewind` 也不回卷,照常卸载 | 演算的回卷也只对根(`es_rewind` 的 `parent f = None`);spawn 过的 2026-12-27 起也回卷 | **实现范围** |
| `try`、`par`、`#:wait` 要求头部 `#:freer` | P8 | 后端能力 |
| 作用域端口、`(read entry)`、`mount` 只在作用域体里 | 绑定的作用:那里才有实例 | 作用域 |
| `fail` 只能是最后一条 | P1 的例外本身 | 例外 |

**catch 的前提是怎么放开的(2026-12-27)。** 第一版对照把 `try` 的三条限制当作 I4 的粗略近似,理由是"撤掉提供会牵连已经读到
它的插件"。核对 Rocq 证明后发现这不成立:局部 catch 撤掉的项走的是核心的 `LUndo`,带着核心自己的守卫(提供只在没人持有时撤回,
子 fiber 先于它的 spawn 项处置),牵连的处理与整体卸载相同,不是局部撤销的语义问题。`Ext/Catch.v` 原来要求接住失败的 fiber
是根、不提供、不持有 spawn 项,证明其实用不到:

- "不提供"只用来说明 fiber 的视图里没有自己拥有的绑定(`noprov_owner`),而核心的 `WF` 本来就有这一条(`wf_view` 的第三项);
- "不持有 spawn 项"只用来在 `wf_parent` 里排除一种情形,换成"保留的 spawn 项由新记录照样持有"就够了(`Rewind.sw_wf_any`);
- "是根"换成"新记录保留原来的 parent",`sw_wf_any` 同样成立。

去掉三条前提后 `catch_wf_run` 与 `catch_no_trace` 照样成立,`Print Assumptions` 是 `Closed under the global context`,依赖它们的文件
全部重新编译通过。所以这三条限制先归为实现范围:rt.js 的 `_catchable` 与 fork 核心的 `canUndo` 还按旧前提判断,前端照旧拒绝。

**运行时跟上(2026-12-27)。** 两条线一起放开(P8),三条限制随之去掉(上表不再列出;FREER.md 22.5):

- rt.js 的 `_catchable` 与试运行只看没 dispose、失败的种类;撤到选择点本来就经 `_undo`,守卫照旧。
- fork 核心的 `canUndo` 只要求没处置(fork `6c75e52`,`4.0.0-rc.16+fork.11`)。原先以为要把提供与子 fiber 记进撤销日志,核对后
  发现它们本来就是日志里的效应(`ctx.provide`、`ctx.plugin` 都经 `fiber.effect`),`undoTo` 调的是它们自己的撤销,带着守卫;
  只有 `canUndo` 这一道闸。适配层给包的 `catch` 选项同步放开;版本表加 `+fork.11` 与兼容包 `4.2.1+fork.12`,旧的改为不支持。
- `difftest/ExtractCatch.v` 的 `ccatch` 去掉三条前提、保留 parent,`cwalk` 走提供项与 spawn 项;对拍加了提供者、spawn 过的、
  子 fiber 的选择点,长度 3 全部一致(difftest/README.md)。
- 分析器去掉 `try in a plugin that provides`、`try in reaction` 与它们的作者的话;两个反例改成 `catch.rkt`、`catch_plugins.ml`
  里的正例 `try-provider`、`try-reactor`,在 rt.js(`test/catch.js`)与 fork 线(`test/freer.mjs`)上都跑。

**提供键的 fiber 回卷(2026-12-27)。** `Ext/Rewind.v` 的 `es_rewind` 原先要求回卷的 fiber 不提供(`cprovs = []`)。现在换成
`TotF`:组件的程序在每条走到 `Done` 的路径上提供它的每个键,也就是核心的 `Total` 只对这一个组件;不提供的组件平凡满足。

- **回卷撤掉自己的提供。** `Kept` 不变,留下的只有不碰 `ks` 的操作项,所以提供键的 fiber 回卷时要撤掉它的每个提供项。撤提供项走
  核心的 `LUndo`,守卫 `held` 照旧:先等依赖它的 fiber 卸载。回卷期间它是 `Unloading`,它的绑定本来就不可见(`visible` 要求
  提供者 Active),依赖者的 target 变成 ⊥,它们照核心的规则卸载。等着与放弃中的 fiber 不持有提供项(阶段不变式里的 `NoUP`),
  所以它们的绑定不在,视图里也不会有自己的绑定(`noup_owner`,由 `wf_bind`)。
- **续上的程序仍会提供。** 留下的项都是操作,轨迹 `Tr` 不经过 provide,所以从续点出发的每条路径仍提供每个键(`tr_pif`、
  `kept_adp`),`ProvideInv` 照样保持。
- **活性换了证法。** 原来让回卷中的 fiber 撤空再卸载,依据是"项都是操作,`held` 不挡";现在提供项可能被依赖者挡住。新证法:
  等着与放弃中的先各自卸载(它们没有提供项,不会被挡,`settle_all`),再取核心的 `exists_quiet` 到静止状态的运行;从只有运行
  与回卷两种阶段的状态出发,核心运行就是扩展运行(`lift_lrun`:回卷中的 fiber 是 `Unloading`、没有 spawn 项,它的核心步只有
  `LUndo`、`LUnloaded`),而静止状态里没有 `Unloading` 的 fiber(`Progress.quiet_settled_r`),所以没有 fiber 还在回卷。
- **终止性先只到叶子。** `Ext/RewindTerm.v` 原来的度量依赖"回卷的 fiber 谁也不依赖":它撤提供项会改别人的 target,度量不付
  这笔账。所以那里的关系先换成 `LeafStep`(扩展步,且之后不在 `PRun` 的 fiber 都不提供)。同一天换成按秩逐层的度量,限制去掉
  (第 4 节第 11 条)。
- 安全(`ext_wf`、`ext_tinv_run`)、合流(`rewind_confluence`)、异步安全(`async_*`)、活性(`rewind_settles`)对提供键的根都成立,
  `Print Assumptions` 都是 `Closed under the global context`;后面的文件(`RewindResume`、`RewindOpt`、`Catch`、`Par`、
  `RewindEx`、`Unified` 等)重新编译通过。

**运行时跟上(2026-12-27)。** 两条线一起放开(P8),`#:rewind` 与 `#:provide`、`#:export` 同用的拒绝随之去掉(FREER.md 21.5):

- rt.js 的 `_rewindKeys` 去掉"不提供"。`keptBy` 本来就不留提供项,与 `Kept` 一致;撤提供项走 `_undo`,守卫 `held` 挡住整个卸载,
  依赖者卸载完才撤(离开 active 时 `visible` 已不把它的绑定给依赖者)。`TotF` 不用运行时查:分析保证每条路径恰好提供每个声明的键
  一次(REFERENCE.md 8.2 的 I1)。
- fork 核心 `+fork.12`(fork `5eb502f`):`_canRewind` 不再要求没有提供;`_rewind` 先像卸载一样等依赖者放手;提供在日志里留一条记录,
  切点不晚于第一个提供,所以留下的前缀里没有提供(嵌在 effect 里的也算)。适配层给包的 `rewind` 选项不再看 `provides`。版本表加
  `+fork.12` 与兼容包 `4.2.1+fork.13`,`+fork.11` 与兼容包 `.12` 改为不支持。
- `difftest/ExtractRewind.v` 的 `RRewind` 把 `provs = []` 换成 `rtotf`;对拍加了两个提供键的回卷组件与一个依赖者,长度 3 全部一致,
  另加的自检 `no-held`(回卷时不看守卫)被查出(difftest/README.md)。
- 反例 `rewind-provide` 改成 `rewind.rkt`、`rewind_plugins.ml` 里的正例 `x-maker`(提供 x 的回卷插件)与依赖者 `x-user`,
  在 rt.js(`test/rewind.js`)与 fork 线(`test/freer.mjs`)上都跑。

**持有 spawn 项的 fiber 回卷(2026-12-27)。** `es_rewind` 原先还要求回卷的 fiber 不持有 spawn 项(`NoSp`)。这一条去掉了,只留"是根":

- **回卷撤掉自己的子 fiber。** `Kept` 不变,不留 spawn 项,所以 `es_done` 之前每个 spawn 项都要撤掉。核心撤 spawn 项分两步:
  `LRetireChild` 处置子 fiber(守卫 `held` 照旧),子 fiber 照核心的规则卸载、移除,然后 `LUndo` 才撤这一项(要子 fiber 已不在)。
  扩展演算加一条 `es_retire`:回卷中的 fiber 走核心的 `LRetireChild`,阶段不变。
- **证明的改动。** 换记录的引理(`sw_main` 等)本来要 `Hnosp`,现在在 `es_done` 处由 `Kept` 推出(`kept_nosp`);等着与放弃中的
  阶段仍记着 `NoSp`。`RewindResume` 里原来由阶段不变式取 `NoSp`(`phi_nosp`),换成只要求 `acc` 里的子 fiber 在这一步里组件不变
  (`SpF`、`NFr`,核心步由 `step_names` 给出)。终止性的度量里回卷中的 fiber 那一项改成核心的 `muW`:它对 `Unloading` 用
  `Termination.Wt` 计项,子 fiber 还没处置的 spawn 项算 2,所以 `LRetireChild` 与 `LUndo` 都让它变小(`TermWF.muW_drop`),
  别的 fiber 的这一项由原来的框架引理保持(`ew_other`)。`lift_step` 把回卷中的 `LRetireChild` 译成 `es_retire`,所以活性与
  `rewind_stuck` 的论证不变。`RewindOpt` 的整段跳转(`ro_grow`)是另一条规则,随后也去掉"不提供"与 `NoSp`(第 4 节第 14 条)。
- **运行时。** rt.js 的 `_rewindKeys` 去掉"没有 spawn 项"。`keptBy` 本来就不留 spawn 项,`_undo` 撤到它时先处置子 fiber(日志
  `retire #m`)、等它移除再撤,与 `LRetireChild`、`LUndo` 一致。fork 核心 `+fork.13`(fork `0abf12c`):`_canRewind` 不再要求没有子
  fiber,`_rewind` 的切点不晚于第一个处置子 fiber 的效应(子 fiber 自己的效应,或嵌着它的效应),子 fiber 的 `dispose` 本来就等它
  卸载完、移除。版本表加 `+fork.13` 与兼容包 `4.2.1+fork.14`,`+fork.12` 与兼容包 `.13` 改为不支持。
- **对拍。** `difftest/ExtractRewind.v` 的 `RRewind` 去掉 `rnosp`,回卷中的 `LRetireChild` 映到 `es_retire`;组件 c6(先 spawn 再
  put)从"不能回卷"变成能回卷,另加 c14(读之后 spawn);长度 3 全部一致,自检 `no-retire`(回卷撤 spawn 项时不处置子 fiber)被查出。
- 生成的正例 `s-maker`(读 config 之后 spawn `s-kid` 的回卷插件)在 `rewind.rkt`、`rewind_plugins.ml` 里,在 rt.js 与 fork 线上都跑。
- **"是根"没有去掉。** 非根的 fiber 等着时组件是 `drop c ks`,而核心的不变式要子 fiber 的组件就是父 fiber 的 spawn 项与程序里
  spawn 的那个(`Progress.SpawnProv`、`Episode.Corr` 的 `co_spawn`)。放开它要改这两条核心不变式,另作决定。
  (2026-12-30 更正:不必改核心,见第 6 节与 PARTS.md 5.4。)

回卷的终止性(`Ext/RewindTerm.v`)随后也推广到提供者(第 4 节第 11 条)。

## 4. 逐条记录

1. **P4:限制按不变量组织**。REFERENCE.md 8.1、8.2;`racket/explain.rkt` 与 `racket/lang.rkt` 的报错末尾标出不变量或"实现范围",
   OCaml 的类型错误不带标记。
2. **P5:调用期作用域由原语表生成**。`runtime/rt.js` 的 `prims` 每项多一个 `scope` 属性,`openScope` 由它生成方法;
   `test/calls.js`、`watch.js`、`net.js`、`worker.js`、`proc.js`、`prim.js` 不改照过。REFERENCE.md 7.2 的表改成指向原语表。
3. **P5:改掉撞车的名字**。`world.watch` → `world.subscribe`,资源模块的 `watch` → `subscribe`,宿主作用域表的 `watch` → `onEnd`
   (`runtime/rt.js`、`cordis.js`、`dsh.js`,`dsh/wmcp/engine.cjs`,测试)。组合层的角色 `observe` 不改:语句 `observe` 没有了,它不再撞车。
4. **P8:头部声明 `#:freer`**。Racket 版的语法参数 `freer-decl`,在 `try`、`par`、`#:wait` 处检查;OCaml 版 `~freer:true`,生成时检查。
   反例 `racket/bad/freer-undeclared.rkt` 与 OCaml 的 `Negative.Freer_undeclared`。
5. **P2:读只有一个形式**。`racket/lang.rkt` 的 `stmts1`;旧写法在展开期报错并给出新写法(反例 `racket/bad/old-read.rkt`)。
   全部 `.rkt` 插件机械改写,生成的 AST、JS、分析报告与改写前逐字相同。
6. **I4 与 catch 的前提**。`theories/Ext/Catch.v` 去掉"根、不提供、不持有 spawn 项"三条前提,`theories/Ext/Rewind.v` 加
   `sw_wf_any`;docs/extensions/EXTENSIONS.md 第 9 节同步。I4 改回"只撤这一段自己做的项",`try` 的三条限制改标实现范围;
   随后运行时跟上,三条都去掉(第 3 节末)。
7. **P1、P6、P7 写进 REFERENCE.md**:第 3 节开头的三类语句与例外,第 2 节的并列规则,3.8 单列生成期的形式。
8. **提供键的 fiber 回卷**。`theories/Ext/Rewind.v` 的 `es_rewind` 去掉"不提供",换成 `TotF`;`theories/Ext/RewindTerm.v`
   的终止性先限定在叶子的回卷(`LeafStep`),随后推广(第 11 条)。前端的拒绝先留着,理由改为运行时;随后 rt.js 与 fork 核心(`+fork.12`)跟上,
   拒绝去掉(第 3 节末)。
9. **I3:`#:live` 不含自己的贡献**。分析器(`racket/sym.rkt` 的 `live-check!`、`ocaml/interp.ml` 的 `live_check`)查工具表:
   `#:live` 地读 `(record [kind "tools"] …)` 的插件或反应,它与它的反应往 `tools` 登记的名字不能落在 `prefix` 之内,看不出来的
   也拒绝。OCaml 版的分析为此保留端口值的结构(`'sh arg = value`)。反例 `racket/bad/live-self.rkt` 与 `Negative.Live_self`。
   世界的别的种类程序语句写不进去,只有载荷能;spawn 出的子插件不算。
10. **P7:生成期的形式单列模块**。`racket/gentime.rkt` 放模板、插件模板、字面量表、顶层的 `for-literal` 与 `case-literal`、
   `literal-append` 与 `literal-join` 的折叠,以及带展开栈的报错;`lang.rkt` 从 1031 行减到 780 行。插件模板展开出的
   `define-plugin` 改取调用处的词法上下文。生成的 AST、JS、分析报告与报错不变(check.sh 通过)。
11. **回卷的终止性对提供者成立**。`theories/Ext/RewindTerm.v` 的度量改成按秩逐层:每个 fiber 一项 `nuE`,放在它的组件的秩那一层,
   层与层从低到高按字典序比(`Phi`、`phi_drop`)。fiber `n` 的一步不改秩不超过它的别的 fiber(核心步由 `TermWF.muW_other`
   的论证;撤提供项改的是声明这个键的 fiber 的 target,它们在上面;只换 `n` 的记录的回卷步不碰绑定与别的 fiber),`n` 自己那一项
   变小或消失。`rewind_terminates`、`rewind_stuck`、`rewind_converges` 对一切扩展步成立,不再有 `LeafStep`、`NoSpawnLeaf`,
   编排之后的终止也不再排除反应。走不下去的状态的论证换成活性的那套:等着与放弃中的总能走,其余核心步都是扩展步
   (`lift_step`),所以静止,静止里没有 `Unloading`。新前提一条 `Hrank_drop`(去掉声明的键不改秩;`drop c ks` 提供与 spawn 的
   同 `c`,在 `Above` 下面的东西与 `c` 的相同,所以从上往下量的秩同时满足 `Hrank` 与它)。`Print Assumptions` 全部 `Closed under the global context`;实例 `RewindEx` 照过。
12. **持有 spawn 项的 fiber 回卷**。`es_rewind` 去掉 `NoSp`,加 `es_retire`(核心的 `LRetireChild`);终止性的回卷项改用 `muW`。
   rt.js、fork 核心 `+fork.13` 与对拍跟上(第 3 节)。
13. **I1 的检查有证明**。`theories/Edsl/ProvLinear.v`:EDSL 语句的语法 `Stmt`、组合的检查 `i1_errors`(每个键的提供次数到 2 为止)、
   语句表示的核心程序 `tr`;`i1_sound`:检查不报错时每条到 `PDone` 的路径恰好提供每个声明的键一次,`i1_adp`:于是 `AllDoneProv`,
   即 `TotF`。分析器的 I1 结论与抽取的检查对拍(`difftest/i1/`,接进 `check.sh`),故意读错循环、`try`、`par`、`if` 的检查都被查出。
   `try`、`par`、`#:wait` 在检查之内,不在定理之内。
14. **键出现时就地续上,提供者与 spawn 过的也算**。`theories/Ext/RewindOpt.v` 的 `ro_grow` 去掉"不提供"与 `NoSp`,只留根、没 dispose:
   rt.js 早就对提供者与 spawn 过的根就地续上(FREER.md 26.1),演算原先没覆盖。证明不用这两条:新视图解析到的绑定的所有者是活动的,
   回卷的 fiber 在卸载(`visible_spec`);留下的 spawn 项由 `Rewind.sw_wf_any` 保持 `wf_parent`。`ro_grow_fresh` 的前提从"不提供"
   换成"不活动"。`Ext/RewindOptResume.v` 的三条定理改以 `OnlyOps`(留下的都是操作)为前提,rt.js 从不留提供项与 spawn 项。
15. **P2:条目配置有了声明**(2026-12-28)。头部 `#:config`,读法 `(x <- read config)`,落进"外部世界"那一格:展开成已有的 `ext`,AST、
   分析器、证书与演算不变,校验只在 `runtime/rt.js` 的 `checkConfig` 一处,两个运行时共用。起因是写测试看守时每个字段都要手写检查
   (`dsh/testwatch/README.md`)。`config` 只在写了 `#:config` 的插件里是配置,别处仍是普通的键名,原有的程序不受影响;两者同时写是
   展开期错误(反例 `racket/bad/config-key.rkt`)。只有 Racket 版。

## 5. 不收拢的

- **`on` 与 `each`**:前者按边沿(每来一个事件起一个反应),后者按电平(维持与实例集合一一对应的子 fiber,晚装的插件也看得见早
  已出现的实例)。语义不同,两者都要。
- **资源模块**:载荷义务的逃生口,P3 的第 3 级。保留,但新的常见资源应做成原语。
- **`spawn` 与 `mount`**:依赖解析的位置不同(沿用父插件的选择,还是在作用域实例的上下文里自己解析),不是同一个形式的两个参数。
- **层的几种写法**:值、包装、组合角色、对象目标是所有者推导实际值的不同方式,数目由宿主的目标决定,不是语言的原语;它们在
  宿主表里声明,不算进语言的形式。
- **OCaml 版的读组合子**:见 P2。

## 6. 还没做到的

- **回卷的 fiber 仍是根**(`es_rewind` 的 `parent f = None`):被 spawn 的插件声明了 `#:rewind` 也照常卸载(REFERENCE.md 8.2)。放开不必
  改核心不变式 `SpawnProv` 与 `Corr` 的 `co_spawn`(2026-12-30 更正第 3 节的说法),缺的是含 spawn 的回卷合流(PARTS.md 5.4)。
- **`#:live` 不含自己的贡献**(I3):分析只查工具表与插件自己的反应;spawn 出的子插件登记的工具、载荷写进世界的东西不查。
