# 给插件作者的契约

本文写给写 Cordis/dsh 插件的人：你要做到什么，换来什么，怎么知道自己做到了。状态截至 2026-12-15。

契约的形状就是汇总定理（`theories/Summary.v`）：

> 若每个服务满足它的规格，每个插件满足它的义务，则系统有这些生命周期性质。

义务分成四档，对应汇总定理的四层。做到哪一档，就换来哪一层的保证。档位与检查项沿用审计的编号（[PLUGIN-AUDIT.md](PLUGIN-AUDIT.md)），前提的精确含义见 [LEDGER.md](LEDGER.md)。

## 1. 你换来什么

宿主对你的插件保证下面这些。第 2 节的义务做到哪一档，保证就到哪一列。

| 保证 | 定理 | 要求的档位 |
|---|---|---|
| 你运行期间，你依赖的服务一直活着；你开始加载时，依赖都已就绪 | `Ordering.provider_outlives`、`begin_requires_deps` | 0 |
| 你清理的时候，你依赖的服务还在，没有被拆掉一部分 | `Ordering.unload_waits` | 0 |
| 你登记的效应按后进先出逐项撤销 | 演算的卸载规则（[RULES.md](RULES.md)） | 0（Cordis 并发撤销，见第 5 节） |
| 你读到的依赖始终是同一份一致的快照；同一段生命里两次读同一个依赖，读到的是同一个版本 | `GlitchTVC.tvc_reachable`、`single_version`、`GlitchSerial.episode_serial` | 0 |
| 提供者撤回后重新提供，你会重新加载，不会拿着过期的值继续运行 | DESIGN.md 差异 b；`NoReuse.no_use_after_withdraw` | 0 |
| 事件只在你 Active 时送达，每条有效登记恰好一次 | `Events.emit_exact`、`emit_only_active` | 0（扩展模型；Cordis 会送给卸载中的插件，`Examples/EmitUnload.cordis_delivers_unloading`） |
| 输入停下来以后，生命周期步会终止；你没运行时，一定缺某个依赖 | `summary_live`、`Glitch.inactive_missing` | 1 |
| 你被卸载以后，你做过的一切，包括运行期在事件处理器里做的，都被精确撤销 | `summary_recovery`、`Runtime.effect_exact` | 2 |
| 你的插件在任何调度、任何安装顺序下，终态都一样，并且等于静态组装 | `summary_confluence`、`summary_static` | 3 |
| 你可以把插件换成外界看不出区别的实现，依赖你的插件察觉不到 | `Subst.step_rel`、`subst_midrun` | 与档位无关，要求新旧两版逐行相关 |
| 换了实现以后，汇总定理的前提里，只有新版本自己的几项要重新检查 | `SubstSummary.v`；静止即落定与合流两条结论不用任何检查就能搬回（`SubstConclude.v`） | 同上 |
| 别的插件出错或违规，不影响你所在的那组守规矩、自成一体的插件 | `ClosureLoc`、`ClosureProj`、`RecoveryLoc`、`LiveLoc` | 这组插件满足相应各档 |

## 2. 你要做到什么

"自己能查"一栏是关键：标"否"的义务是对整张组件表说的，你一个人做不到，要宿主或插件市场在链接期检查。

| 档 | 义务 | 怎样做到 | 审计中常见的违反 | 自己能查？ | 工具 |
|---|---|---|---|---|---|
| 0 | S1 只访问 inject 的服务和自己 provide 的服务 | 读什么就 inject 什么；可有可无的依赖声明为可选依赖 | `ctx.get` 读未注入的服务（dsh 非测试代码中 368 处） | 是 | `checker/scan.mjs`；EDSL 按构造 |
| 0 | S2 provide 的键是静态的，不与别人冲突 | 在插件元数据里声明全部 provide | 运行时才决定 provide 什么；与别的插件同名 | 静态性：是；不冲突：否 | EDSL 按构造；冲突见第 4 节 |
| 0 | S3 不越出模型 | 不用 `internal/*` 钩子，不猴补丁，不把效应挂到别人的 ctx 上，不编排别的插件 | 插件市场、自更新、替换 `globalThis.fetch`、改 `Fiber.prototype` | 是 | 审计；编排别的插件的，改按编排者义务（[EXTENSIONS.md](EXTENSIONS.md)） |
| 1 | L1 启动程序有界 | 启动时不做无界循环 | — | 是 | EDSL 按构造 |
| 1 | L2 inject、provide、spawn 的关系无环 | 不依赖只有自己后代才会提供的服务 | — | 否 | EDSL 链接期检查；`checker/predict.mjs` |
| 2 | R1 启动期的效应都登记在 fiber 上，中途抛错也一样 | 每做一个效应就立即登记它的逆，或者放进 `ctx.effect` | 先登记一批路由，最后才统一登记撤销：中途一次撞名，前面的就泄漏（checker A 类，5 个插件）；丢弃登记的返回值（A′ 类） | 是 | checker 的故障注入；EDSL 按构造 |
| 2 | R2 运行期的效应由子 fiber 或 `ctx.effect` 承载 | 事件处理器里创建的东西，挂在处理器的子 fiber 上 | 模块级的 `threadDisposers`；detached 的子进程 | 是 | EDSL 的 `on` 编译成子 fiber |
| 2 | R3 相遇受控：登记的名字不与别的插件撞 | 用贡献键登记（撞名是值，不是失败）；内部名用私有键 | 路由、工具名、提示段撞名 | 否 | `checker/scan.mjs` 报告跨插件撞名 |
| 2 | R4 分清该登记的临时资源与有意持久的外部状态 | 端口、计时器、子进程用 `resource` 原语；文件与配置有意保留的，明确写出 | `process` 监听器每重装一次多一个 | 是 | checker 的进程级探针 |
| 3 | C1 完整提供：每条走到底的路径都 provide 声明的每个键 | 不在某个分支里漏掉 provide | — | 是 | `ProvCheck.v` 的逐组件检查；EDSL 编译期枚举路径 |
| 3 | C2 启动分支不依赖调度 | 不按"某个未注入的服务此刻在不在"、分发结果、环境探测来分支 | 启动时读一次服务就复用 ctx：服务重启后功能静默消失（checker C2 类，4 个插件） | 是 | 可选依赖（`Ext/Optional.v`）；确定的外部读取（`errors/Async.v`） |
| 3 | C3 所用服务的逆与状态无关 | 选用逆与状态无关的服务操作 | — | 否，取决于服务 | — |
| 3 | C4 不直接 dispose 启动时 spawn 的子 fiber | 要单独回收的子 fiber，在事件处理器里创建 | — | 是 | — |
| 3 | C5 启动期不读有序分发的结果 | — | — | 是 | — |

审计的 26 个热门插件里，没有一个到第 3 档；到第 2 档的 5 个，到第 1 档的 7 个，其余 14 个不在模型内（[PLUGIN-AUDIT.md](PLUGIN-AUDIT.md)）。差距主要不在作者故意绕开，而在 Cordis 允许的自然写法不满足义务。

## 3. 自然的写法与满足契约的写法

| 自然的写法 | 问题 | 满足契约的写法 |
|---|---|---|
| 先做效应，最后统一登记逆 | 中途抛错就泄漏（R1） | 每个效应立即登记逆；或用 EDSL，效应与逆一起入栈 |
| `ctx.get` 读一个没 inject 的服务 | 不在依赖者集合里，卸载顺序没有保证；启动分支依赖调度（S1、C2） | inject 它；可有可无的声明为可选依赖 |
| 启动函数里 `await` 外部 IO | 操作不再是原子步（D6） | 两段式操作：`prepare` 可以 `await`，`commit` 同步完成（DESIGN.md D6）；或 EDSL 的外部读取 |
| 模块级变量、`globalThis` 上共享状态 | 不随插件卸载撤销；跨实例互相干扰 | 放进服务，或用 `resource` 原语获取 |
| 撞名时吞掉错误，"复用"已有的登记 | 把自己的接口让给了别的插件 | 贡献键：撞名是一个确定的值，自己不会被顶替 |
| 用 `globalThis` 上的闸门保证只挂载一次 | 哪个实例在跑取决于激活顺序 | 键卫生：私有键按实例区分，同一个插件可以装两份 |
| 子插件不经 inject 读父插件的服务 | 父插件并发卸载时，子插件清理阶段读不到（差异 e） | 声明为私有依赖（keys/ 的 `local:`），宿主会等子插件退出 |

用 EDSL 写（[EDSL.md](EDSL.md)），第一列的大部分写不出来：S1、S2、L1、R1、R2、C1 按构造成立，`Covers` 在 EDSL 内取全关系也按构造成立。代价是要重写，表达力有缺口（EDSL.md 6.2 节）。15 个真实插件已经改写过，都在真实宿主上对照过。

## 4. 怎么知道自己做到了

| 时机 | 工具 | 查什么 | 性质 |
|---|---|---|---|
| 写的时候 | EDSL 分析器（`edsl/racket/sym.rkt`） | 未声明的键、未声明的 provide、每条到 `done` 的路径恰好提供每个声明的键一次、有秩 | 按构造或编译期 |
| 提交之前 | `edsl/lint.js` | 载荷不引用 `ctx`、`globalThis`，没有模块级可变状态 | 静态 |
| 提交之前 | `checker/scan.mjs` | 未注入读取（S1）、跨插件撞名（R3） | 静态，有漏报误报 |
| 测试 | `checker/` 的 `check`、`pair` | 卸载再装、故障注入、服务晚到、提供者重启下，给出违反各档的最短调用序列 | 有界枚举：报出的一定真实，没报的不等于没有 |
| 装之前 | `checker/predict.mjs` | 哪些插件会卡住，以及原因链 | 对照过真实 Cordis |
| 链接期 | 宿主或插件市场；原型是 `checker/link/` | 秩（无环）、`Covers`（同一键上的操作对）、提供集合两两不相交 | 开放世界下只对新加入的插件增量检查（`OpenWorld.link_checked`），新插件提供了已装插件在等的服务时整体重查秩；读 EDSL 的 `.ast`、scan 的报告或 JSON 清单 |

## 5. 宿主这边还欠你的

契约是双向的。演算对宿主的要求，真实 Cordis 还有几处没做到（[LEDGER.md](LEDGER.md) 第 3 节）：

- **撞名在插入时拒绝**（差异 c）：Cordis 在运行时 provide 才抛错。在这之前，S2 的"不冲突"只能靠你和别的作者协调。
- **串行撤销**（差异 e）：Cordis 并发执行你的 disposer。互相依赖的效应，要么放进同一个 `ctx.effect`，要么用 EDSL 的适配层。
- **事件不送给卸载中的插件**：Cordis 会送。你的处理器在卸载期间仍可能被调用。

## 6. 服务作者

写服务的人另有一份义务：每个操作给出精确的逆（`WellBehaved`），相关操作撤销互不干扰（`RevertIndep`），合流一档还要交换性（`ConfHyps`），以及操作和逆都逻辑原子（DESIGN.md D6）。最省事的办法是用贡献模型与操作库（[CONTRIB.md](CONTRIB.md)、[OPLIB.md](OPLIB.md)）：只有读冻结部分与放一条贡献两种操作，这些义务按构造成立。逻辑原子性可以用 `checker/linear.mjs` 测。

## 7. 契约没覆盖的

- **别的插件不能篡改你。** 猴补丁、替换进程全局，不是生命周期能管的（[research/isolation.md](../research/isolation.md)）。
- **外部 IO 的失败与重试。** 演算只保证生命周期步终止；`prepare` 永远不返回，不在保证之内。
- **你的业务逻辑对不对。**
