# 路线

本文记录项目原定的八条路线，以及另外两条调研线。每条都写明目标、做了什么、还要做什么，状态截至 2026-12-16。
细节以各条后面列出的文档为准，本文只做索引和汇总。

| # | 路线 | 当前取舍 | 状态 |
|---|---|---|---|
| 1 | 形式化 Cordis 论文 | 主线 | 核心完成，后续投入在调研课题上；12-15 在 Rocq 9.0.1 下全部编译通过；按读者写了三个入口和前提账本；12-16 第二轮审查的发现全部处理完 |
| 2 | 重构 Cordis 论文 | 进行中 | 笔记到 R7、三项扩展（含 E1f、E2a–E2d）、键的卫生、错误处理、贡献与分层；12-16 dsh0–dsh5 更新到 12-16 的结果，并按第二轮审查改正 |
| 3 | 扩展或修改 Cordis 的设计 | 进行中 | 扩展很多（12-14 加了重载保留状态、errors/ 下的可替换性与重启不留痕迹）；差异 c 的一部分已提为 cordis#358，其余建议未反馈 |
| 4 | 插件审计 | 进行中 | 枚举与插桩都已做，另加静态扫描、线性一致性、预测；difftest 做到 T2（受控的完成时机与模型侧换序）；给插件作者提了 32 条 issue（12-09：修复关闭 21、不修关闭 6、开着无回复 5）；checker 有了基线与消融，负载下结论稳定；预印本中英初稿，checker 报告 12-10 重写英文稿并译成中文 |
| 5 | 按构造保证插件性质（EDSL） | 原定部分完成 | 语言、运行时都有；15 个真实插件改写过，都在真实宿主上对照过；dsh-ops 按开关拆开，SES lockdown 试过（宿主不改代码不行）；原定的只剩 Windows 真实宿主上的开关场景；12-17 按 12-09 以后的形式化排了五项后续（EDSL.md 第 14 节），五项都已做；同日写了参考手册与入门教程 |
| 6 | 静态分析与 lint 辅助写插件 | 另一个人在做 | 本仓库的 `checker/scan.mjs` 与之有重叠 |
| 7 | Cordis 科普 | 进行中 | 先拆概念，再用 `manager/` 拼装；第一部分 1–12 篇、第二部分 A–E 有初稿，结语未写 |
| 8 | Cordis 实现的完全形式化（或实现抽取） | 远期，暂时完全不做 | 冻结 |
| — | Rust 版 Cordis | 将来要做，现在只调研 | 调研已有 |
| — | PL 调研课题 | 原计划外，服务于第 1、3 条 | 一、二梯队大部分完成，三梯队各做了第一步；12-11 至 12-15：波及范围全部已证（L3 的数值界按秩递归，较粗），大性质 P1–P4 的主要定理已证；12-17 课题线原列五项（按状态的撤销独立、升级、LPU 第 4 步、局部回卷、持久表与原子升级）都有了 Rocq 版 |

## 1. 形式化 Cordis 论文

**目标。** 形式化论文（arXiv:2608.25512v1）第 3–4 章。论文和 Cordis 都不是权威，所以实际做成的是一个自足的演算及其 Rocq 形式化。

**做了什么。**
- 主线 R0–R7 全部完成（原在 [DESIGN.md](calculus/DESIGN.md) 第 4 节）：

  | 阶段 | 内容 |
  |---|---|
  | R0 | 设计文档 [DESIGN.md](calculus/DESIGN.md);规则草案见 [RULES.md](calculus/RULES.md) |
  | R1 | 服务规格层(已完成:`Service.v`、`Services/Registry.v`、`Services/EventBus.v`) |
  | R2 | 演算(已完成:`Calculus.v`;例子 `Examples/Basic.v`) |
  | R3 | 元理论:保持性(已完成:`Preservation.v`)→ 顺序与解析一致(已完成:`Ordering.v`)→ 恢复精确性(已完成:`Recovery.v`)→ 进展(已完成:`Progress.v`、`Termination.v`)→ 合流(已完成:控制层面 `Confluence.v`,服务状态 `ServiceSeq.v`、`StateInv.v`、`Episode.v`、`StateConf.v`,含 spawn 的系统 `SpawnConf.v`,编排与生命周期交错、与静态组装一致 `Dynamic.v`)|
  | R3′ | 服务覆盖(已完成):忽略顺序的监听器 `Services/Listeners.v`,注册表的合流假设 `Services/RegistryConf.v`,和服务组合子与通用合流定理 `Compose.v`,例子 `Examples/Composed.v` |
  | R4 | §3.2–3.3 的必要部分(已完成):独立性假设按键、按 fiber 放宽(`CoPair`,`Recovery.v`、`ServiceSeq.v` 及合流各部分);观察等价 `Observe.v` |
  | R5 | 运行期效应 k(已完成):`Calculus.v` 的 `O-React`,各元理论文件的对应情形,`Runtime.v` |
  | R6 | 其余暂缓项(已完成):重启 `O-Restart`(`Calculus.v` 及各元理论文件);派生形式 `Derived.v`(isolate、check);r 用"条目即键"编码;o 定为范围外 |
  | R7 | §3 与 §4 的衔接(已完成,`Bridge.v`):§3.1 的 setoid 与部分函数读法;`⟦·⟧` 及其与步骤的对应;定理 45;定义 44 推出演算的独立性假设 |

- 汇总定理 `Summary.v`，分安全、活性、恢复、合流四层；12-14 加了推论 `summary_clean`：插入过的组件都又处置掉时，以静止、无失败结束的执行里一个 fiber、一个绑定都不剩；12-16 的 `summary_clean0` 只要秩，允许失败。
- 核心不用公理（[README](../README.md) "Axioms"）。
- 12-13：`ProjEpisode.v` 移进核心。
- 12-15：在 WSL 的 Rocq 9.0.1 下从头编译，core、errors/、keys/、iris/ 全部通过，约四分钟，没有警告，94 处 `Print Assumptions` 都是 Closed。README 写的版本是 9.1。没编的只有 `difftest/`、`viz/` 下的抽取文件。
- 12-16：第二轮审查（REVIEW2，审查记录已删除，见提交 `7bf8708`）的发现全部处理：唯一的空真 S1 与建模疏漏 G1 改了定理；打包的前提 U1、I1、I5、I7 在定理里拆开（`Unified.unified_clauses`、`FailLoc.v`、核心合流只对组件体里出现的操作要求服务前提、`summary_clean0`）；其余夸大与不一致改了文档；R6、G6 的引理搬进 `ReachPatient.v`、`GlitchFresh.v`。core、errors/、keys/ 在 Rocq 9.1 下重编通过。
- 12-15：按读者把结果写成三个入口，共用一份前提账本：[PROMISES.md](PROMISES.md)（用户，按装、卸、重启、升级、撞名、出错列承诺）、[CONTRACT.md](CONTRACT.md)（插件作者，按档列义务、换来的保证和检查工具）、[DIGEST.md](DIGEST.md)（研究者，可以带走的想法、反例清单、与先例的对照），[LEDGER.md](LEDGER.md)（每条前提由谁负责、怎样检查、哪些性质用到、去掉以后的反例）。

**还要做什么。** 核心没有缺口。后续结果都记在调研课题一节。

## 2. 重构 Cordis 论文

**目标。** 把论文重写成以自足演算为对象的笔记。

**做了什么。**
- 博客仓库 alpha-beta-eta.github.io 的 `source/dsh0.rkt` 是核心笔记，内容与 R0–R7 和汇总定理相同：
  - 正文：服务、程序、fiber、派生概念、规则、元理论；
  - 附录 A：单组件语义；
  - 附录 B：服务的等价；
  - 附录 C：逐条对照论文；
  - 附录 D：Rocq 定理对应表。
- `dsh1.rkt`：三项扩展，以及按扩展给插件重新分层；12-03 补上 E1f、监督者、发出编排的 fiber、group 的对账；12-05 补上 reluctant 反例（`Reluctant`）、ESR、按电平的反应（`Each`）、扩展上的值的改变（`ExtOrdering`）。
- `dsh2.rkt`（12-03）：键的卫生（keys/），含词法模拟与组合；12-05 按 12-04 的结果更新组合一节（`KeysAsyncLive`、`KeysOptionalLive`、`KeysIntersectLive`、`KeysTriple(Live)`）。
- `dsh3.rkt`（12-03）：错误处理（errors/）：失败按视图记录、合流包含失败、接纳队列、外部读取、资源释放失败；12-05 补上经键交出的句柄（`HandleScope`）。
- `dsh4.rkt`（12-03）：贡献键、受限的操作库、分层（CONTRIB.md、OPLIB.md、LAYERS.md）；12-05 补上带守卫的贡献（`ContribGuard`）。
- `dsh5.rkt`（12-05）：演算与相邻框架的对照：`TwoPhase`、`Reversible`。原先在这里的 `ProvCheck`、`Waits`、`Structured`、`Predict`、`RecoveryDep`、`NoMigration` 已于 12-13 并入 dsh0。
- `dsh.rkt`：更早的一版，只有"可撤销效应"和"反应式余效应"两节。
- 仓库里的 [RULES.md](calculus/RULES.md) 与 `dsh0.rkt` 讲的是同一套内容。

**还要做什么。**
- 11-30 以后的成果已全部进笔记（12-05）：扩展补进 dsh1、dsh3、dsh4。12-13 起 dsh0 定为对核心的完整描述：核心本身的结果都进 dsh0，dsh5 只放与相邻框架的对照。已并入 dsh0 的有：无毛刺（`Glitch`）、`NoReuse`、生命期嵌套与归因链、无死锁（`Waits`）、`RecoveryDep`、`NoMigration`、静态预测、`restart_invisible`/`back_to_old`、含反应的合流（`ReactConf`、`ReactSurv`、`ReactTwo`、`ReactRace`）、`ProvCheck`，以及波及范围的 L1、L2、L5、F、M0–M2。12-16 补进笔记的有：dsh0 的波及范围一节加上 L3 的两种数值界、L4（各种调度条件与三个反例）、按闭包的保证（C-loc 的活跃与服务状态部分、局部的 F）、Live-loc、Rec-loc、M3，新增"可替换性与迁移"（P1 的同步、中途换表、跳过私有步、搬前提与搬结论，P4 的迁移）与"事件投递"（P3）两节，汇总一节加上 `summary_clean0` 与统一陈述 `unified_clauses`，附录 D 补齐对应；dsh5 的无毛刺几档（P2-tvc、P2s、Fresh、`RecoveryGroup`）先前已写，这次补上 `GlitchSafe`、`twice_not_fresh`，并按审查 G2、G3 改成版本层面与"论证而非定理"；dsh1–dsh4 按审查 S3、S4、S5、X1、X2、X3、X5、X6 改正（`Ext/Reload`、`Ext/SubstOptional`、errors/ 的 `vrestart_invisible`、`vback_to_old` 与各可替换性版本先前已写）。`CatalogExtension` 是证明用的基础设施，`iris/`、`tla/` 的有界模型与 Iris 证明暂不进笔记（`iris/` 后删去）。
- 12-18 局部回卷收紧 `es_deeper` 并补存在形式的活性（`rewind_settles`、`deeper_bound`，EXTENSIONS 第 7 节）。
- 12-19 局部回卷的终止（`Ext/RewindTerm.v`）：不带编排的执行都有穷，停下时全部回到 run 并静止，不要公平性；还没进 dsh1（后已进 dsh1 的局部回卷一章）。
- 12-18 第三轮审查（REVIEW3，审查记录已删除，见提交 `7bf8708`）：没有空真，也没有错误；同日把已证的加强并进主线（`RecoveryAfter` 不要 `HK`、`Total`，`recovery_exact_after`，`recover_visible`，`takeover_sel`，`otp_acts_only_on_failure`，`persist_agree_surv`、`persist_live`，回卷安全不要秩、`rewind_no_trace` 覆盖编排），反例写进例子（`gives_depend_on_schedule_conf`、`rewind_loop`（同日随 `es_deeper` 收紧改为 `rewind_loop_gone`）、`upg_not_congruence`），文档按发现改正。
- 12-20、12-21 第四轮审查"没做"各条的第二次尝试并进主线：终止与活性不再要程序有界（`TermWF.termination_wf`；`Obligations` 只剩秩加上界，`Unified.Ranked` 只剩秩），有界只留给步数的数值界、`LiveLoc` 与几处扩展的终止；控制层合流不能去 `Total`（`ConfNoTotal.control_confluence_needs_total`），无 spawn、完整服务假设下可以（`confluence_no_total`）；另有 `ReactActive`、`EventsReg`、`ComposeU`、`RecoveryAfterGroup`、`ReachPar`、`ReachStateND`、`RewindTerm` 只要叶子不 spawn，以及反例 `LiveLocBound`、`ReachRankSpawn`、`ReachTwiceLocal`。前提的现状见 [LEDGER.md](LEDGER.md)。同日第三次尝试（`644e49c`、`b128653`、`404cf37`、`42734fe`）：服务层合流各档都不要 `Total`（`StateConf.confluence_no_total` 起到 `Summary.summary_confluence`，`Unified.ConfTier` 去掉 `cf_total`；自带副本的平行层仍要，在做；后由 `e25e82f`、`c83b9d4` 做完），可选依赖的可替换性不要 `XLocal`（`Ext/SubstOptGen.v`），`reach_L4_rank` 不要 `NoSpawnInv`（`ReachRankAny.v`），L1、L2、L3 全族有 `_par` 版本（`ReachSelf.v`），恢复的 After 加强推到 Dep 与按键的 Loc（`RecoveryAfterLoc.v`，按操作对的反例 `RecoveryLocPair.v`）。还没进笔记（dsh0 里活性前提的说法要随之改）。（之后 12-21、12-22 合并变体（清点与逐步进度原在 VARIANTS.md，2026-12-22 已删去，最后见于提交 ed79068）：`ReachPar`、`ReachSelf.v` 并入 `Reach.v`，`_par` 版本合成一条以 `SelfFree` 为前提的陈述；`ReachStateND` 并入 `ReachState.v`，`ReachRankAny.v` 并入 `ReachRank.v`，`Ext/SubstOptGen.v` 并入 `Ext/SubstOptSub.v`；反例移进 `theories/Counterexamples/`；Optional、Keys、ViewFail 与局部回卷的终止改走 `TermWF`，也不再要程序有界。dsh0 的活性前提已按第四轮审查改过。）
- 12-18 补进笔记的有：dsh0 加只在操作之后要求撤销独立（`RecoveryAfter`）、不静默失败（`Explain.no_silent_failure`）与原因消失后自动恢复（`recover_auto`、`failed_stays`）；dsh1 加监督者的升级（`Escalate`）、持久表与原子升级（`Persist`）、局部回卷（`Rewind`）一章；dsh2 加撞名接手（`Takeover`）；dsh4 改正冻结部分的恢复（由 `RecoveryAfter` 得到）；dsh5 加 LPU 第 4 步（`RecoveryLPU`）。各附录的 Rocq 对照表同步。
- 定 RULES.md 与 `dsh0.rkt` 谁为准，避免两边分别维护。

## 3. 扩展或修改 Cordis 的设计

**目标。** 扩展或修改 Cordis 的既有设计。按"演算自足"的方针，目前的做法是扩展演算，再把与 Cordis 的差别整理成建议。

**做了什么。**
- 核心之外的扩展（`theories/Ext/`，[EXTENSIONS.md](extensions/EXTENSIONS.md)）：可选依赖（E1a–E1f）、编排者（E2）、交集生命期（E3），以及扩展版汇总定理（E4）。
- 12-02：编排输入改由 fiber 发出（E2a，`Ext/Emit.v`），O1、O4、O5 按构造成立（语法性的，没有定理依赖它们）；group 按 id 对账成员（E2b，`Ext/Reconcile.v`），补上论文 §5.2.1 只断言的那条捷径；嵌套读法按依赖编码（E2c），成员随 group 停、随 group 回。
- 12-02：去掉可选依赖合流的子组件限制（E1f）：被 spawn 的组件和处理器也可以声明可选依赖（处理器只是组件表允许：与核心一样，合流不含 `O-React`）。核心按子 fiber 的完整组件做的两处检查改为只比较基组件，核心不改（`ProjEpisode.v`，重做 `Ext/OptSpawn.v`、`Ext/OptDynamic.v`）；合流定理不再用到函数外延性。
- 12-02：group 对账按 spawn 嵌套的严格版本（E2d，`Ext/Nested.v`）：成员是 group fiber 的子 fiber，撤下的成员当场离开 group，成为自己卸载的孤儿根（同上游，cordis#305），group 的组件随成员列表一起变。两步都保持核心不变式；对账发出即完成，终点是"留下的成员按原次序，接上新成员"。随后去掉"group 不能作成员"的限制：嵌套 group 的改动沿祖先链写回到根，每层都保持核心不变式，要求祖先都是 Active 的 group。审查（REVIEW N1、N2，审查记录已删除，见提交 `7bf8708`）发现两处错误，已改：group 族原先对所有短列表都给出 group，与秩的良基性矛盾，端到端定理空真，现在只对可容许列表（`Adm`，须分层）给出，深度由它限定；`greconcile` 原先每步用同一条路径，现在每步带着上一步 retag 后的路径。`Ext/NestedEx.v` 给出深度 2 的具体实例，两步对账由计算执行到底，`nested_complete` 适用。
- keys/：键卫生。
- errors/：失败进模型，包括按视图记录失败、准入队列、外部读取、资源释放失败。
- 贡献模型与操作库 [OPLIB.md](extensions/OPLIB.md)、[CONTRIB.md](extensions/CONTRIB.md)。
- 分层 L1–L9（[LAYERS.md](extensions/LAYERS.md)）。
- 12-14：重载保留状态（[PROPERTIES.md](properties/PROPERTIES.md) 第 4 节，`Ext/Reload.v`）：持久数据并进组件名，更新编译成处置加插入；任意交错的更新与升级终态确定，被拒绝的升级不生效（编译时丢弃），旧版本照常运行。errors/ 下补上允许失败的重启不留痕迹与装了再卸等于没装（`errors/theories/DynamicF.v`），以及失败视图、接纳队列、外部读取、可选依赖各自演算里的可替换性（见调研课题一节）。
- 对 Cordis 的差异与建议记在 [DESIGN.md](calculus/DESIGN.md) 第 2 节：
  - 差异 c、e 有 TLA+ 最短反例（[tla/](../tla/)）；
  - 建议 m 有 `checker/scan.mjs` 的未注入读取清单。
- 相关的实验在私有仓库 cordis-lab（从 manager M11 起步）。

**已反馈的。**
- [cordiverse/cordis#358](https://github.com/cordiverse/cordis/issues/358)（2026-11-17，open；12-12 有一条回复，见 [SUGGESTIONS.md](SUGGESTIONS.md) 2.1 节）：
  重载提供者时，旧实例还在卸载，新实例永久 FAILED。
  - 这是差异 c 的一个实例：插入时不检查提供冲突，到 `provide` 时才抛错，而且不重试。
  - issue 提的修法是与正在卸载的 fiber 冲突时等待，而不是失败。这与 errors/ 的准入队列一致：`Admit.v` 算出两次执行，`Queue.v` 证明排队后只有一种结局（`q358_one_outcome`：从请求新提供者的状态出发穷举全部调度，只有一个终点，即 `q358_obs`；之前的步骤是固定的一种交错）。

**别人提的、与本仓库相关的。**
- [cordiverse/cordis#305](https://github.com/cordiverse/cordis/issues/305)（2026-11-10，Nada Amin，12-06 已关闭，见下）：
  手动调用 `ctx.effect` 返回的 disposer 之后，清理还在途，它依赖的提供者就可能先被卸载。
  - 原因：effect 在调用用户的清理函数之前，就把自己从所有者列表里摘掉了，之后的卸载看不到这件在途任务。
  - 这是 Cordis 守卫（差异 g）的一个漏洞，出在单独撤销效应（差异 k、q）的路径上。
  - 演算里到不了这个状态：单独撤销一个效应就是 `O-Dispose` 它的子 fiber，子 fiber 被移除之前仍解析提供者的 provision，所以守卫 `held` 成立，提供者不撤回。当时的 `iris/Guard.v` 证的也是这件事：客户还持有引用时，状态不会被释放（`iris/` 后删去，见提交 `7bf8708`）。
  - 2026-12-02 重测（`difftest/cordis/effect-inflight.mjs`，DESIGN.md 2.1 节）：上游 `1d10b98` 仍可复现；dsh 的分支不复现，dsh 在 `c5b1a79` 已经让效应在异步清理完成之前留在所有者的列表里，可以作为给上游的修法。
  - 2026-12-06 上游关闭 #305，修复是 #316、#353，做法与 dsh 的相同（12-19 按上游 `dd7bc8c` 核对）。
- 12-19：各文档里的建议汇成一份清单 [SUGGESTIONS.md](SUGGESTIONS.md)，按上游 `dd7bc8c` 重新核对了现状，排了提交的次序与形式。

**还要做什么。**
- 按 [SUGGESTIONS.md](SUGGESTIONS.md) 第 5 节的次序提交；每条对外提之前先确认，并在新版上重跑复现。
- 差异 c 的其余部分还没提：
  - 一般情形下在插入时就检查冲突（强制执行 `Component.provide` 元数据，#307 之前叫 `Plugin.provide`）；
  - 依赖成环时永远 PENDING、不报错。

  这些可以等 #358 有回复再跟进，并附上 `Queue.v` 的结论。
- 把建议 e、m 反馈给 Cordis（p 上游已改，只剩 dsh 的分支要同步；次序见 SUGGESTIONS.md 第 5 节）。按上游 `8dece7f`（2026-12-21）
  看，e、m 仍未改：卸载时 disposer 仍按逆序启动、`Promise.all` 并发执行（`fiber.ts:786-802`），核心也仍没有可选依赖。
- 暂不做的：
  - 分层所有者的增量推导（LAYERS.md 3.2）；
  - E2d 留下的一条：把对账的终点 `G (kept ++ N)` 与 `G L` 联系起来（重排彼此独立的 `USpawn` 项，EXTENSIONS.md 2.6）。

## 4. 插件审计

**目标。** 枚举调用序列，并给 Cordis 本体插桩，检查真实 dsh 插件。

**做了什么。**
- 人工审计：[PLUGIN-AUDIT.md](audit/PLUGIN-AUDIT.md) 先按四档审了 26 个插件（第二部分），再按前提的格重审了本地全部 65 个（第一部分），[EMIT-AUDIT.md](audit/EMIT-AUDIT.md) 审了 dsh 的事件分发，[PRIMITIVES.md](../edsl/PRIMITIVES.md) 统计插件碰到的外部资源。
- `checker/`：在真实 Cordis 上跑插件，枚举调用序列，报出破坏各层保证的最短序列（[REPORT.md](../checker/REPORT.md)、[FINDINGS.md](../checker/FINDINGS.md)）。
- `difftest/`：给 Cordis 插桩，把事件逐步重放到抽取的 `step` 上，约 27 万个编排脚本，只分歧于差异 c、e。
- 12-08：difftest 的 T2，服务操作与它的逆何时完成由测试控制（每个脚本 8 种放行次序）。仍只分歧于差异 c、e，差异 e 多出两种样子：提供者撤回自己的服务时，它在这个服务上的撤销还在途；同一 fiber 的撤销不按 LIFO 完成（登记表上的逆可交换，终态无害）。后半：模型一侧对可交换的逆换序之后，长度 4 每种写法约 3.7 万个用例换序走通，之后的执行都在演算之内；剩下的只有提供者先撤回自己的服务、它在这个服务上的撤销还在途这一组。
- 12-06：三轮审计与真实宿主复现整理成给插件作者的 issue 草稿，33 个仓库 56 条（[audit/issues/](audit/issues/README.md)），每条对照 npm 最新版与源码 HEAD 重新核对过。连同 11-26 至 11-28 的第一批 9 条，共提交 32 条。
- 12-09：32 条的回复状态（audit/issues/README.md"回复情况"）：修复关闭 21，按 not planned 关闭 6，开着、无回复 5。
- 12-09：cordis-check 预印本的中英初稿（[preprint/](../preprint/README.md)）：Cordis 与 dsh、checker、所研究的插件、缺陷（归成三类）、issue 与维护者的回应、局限；附录列出全部 32 条。作者与可用性 URL 还是占位。
- 12-10：checker 的基线与消融（[reports/ablation.md](../checker/reports/ablation.md)）：`CHECK_TEMPLATES` 选模板，六个配置跑在基准的插件版本与 dsh `fcc0ad46` 上，按根因去重。只装上、卸载、再装得到 22 个缺陷中的 9 个；故障注入多出 7 个；提供者重启多出 2 个，服务晚到多出 1 个。随后修了三处让结论随负载变化的原因：稳定等待的上限放宽到 10 s，快照前等宿主的调用、登记与 fiber 都不再变化，注入的故障按无故障运行中那次调用的参数与次数定位。修完后，16 个 worker 共享的池跑完整配置，一次得到全部 50 个见证（22 个缺陷），不用单独重跑，用时 145 worker 分钟（原先 202）；存下的 50 个见证三轮内全部重放成功。
- 12-10：checker 报告（[checker-report/](../checker-report/)）重写英文稿的摘要与引言（四条性质、以 dsh-windows-mcp 为贯穿的例子、消融），并译成中文（`main.zh.tex`）。
- 12-10：复核 dsh-pet#457。维护者按 not planned 关闭，没有关联的修复，main 上仍只经 `ensure*` 登记一次语音提供者。草稿里说"很可能"的那一步（dispose 之后经第一个 ctx 读注入的服务）已在 dsh 内置的 Cordis 上确认：会抛错，重新启用后仍抛（`difftest/cordis/stale-ctx.mjs`）。
- 原计划之外加了三样：
  - `checker/scan.mjs`：静态扫描，与审计的判定 24/26 一致；
  - `checker/linear.mjs`：按 D6 测逻辑原子性，dsh 的 storage-domain 和 credentials-local 都通过；
  - `checker/predict.mjs`：启动前预测哪些插件会卡住，在真实 Cordis 上对照，可比的 25 个全部一致。

**还要做什么。**
- ~~difftest 的 T2：由测试控制服务操作的完成时机~~（12-08 已做，difftest/README.md"受控的完成时机"，后半的模型侧换序也已做）。
- ~~Cordis 一侧的 difftest 加上带载荷的事件~~（12-04 已做，EDSL.md 10.29）。
- 线性一致性还没测的：webServer、tools 的第 2 条（通知时机）；settings/config-editor。
- 和第 6 条划清 `scan.mjs` 的边界。
- 预印本：填上作者与可用性 URL，checker 的数字变了就同步正文。预印本（[preprint/](../preprint/README.md)）与 checker 报告（`checker-report/`）两份稿并存，数字要一起同步。
- 开着、无回复的 5 条 issue 继续跟；dsh-pet#457 已在 Cordis 上确认（12-10），真实宿主上的复现还没做。

## 5. 按构造保证插件性质（EDSL）

**目标。** 用 EDSL 写插件，让义务按构造成立。设计见 [EDSL.md](../edsl/EDSL.md)，原型在 `edsl/`。
写插件的人看 [edsl/TUTORIAL.md](../edsl/TUTORIAL.md)（入门，例子由 `check.sh` 运行）与 [edsl/REFERENCE.md](../edsl/REFERENCE.md)（逐条的规则，12-17）。

**做了什么。**
- **前端**：Racket 和 OCaml 两版，共用同一个 tagless final 签名，生成结果逐字相同。
  - 签名覆盖：`Read`/`Put`、`provide`、`spawn`、`on`、`resource`、`ext`、键卫生、可选依赖、带作用域的反应、`each` 与实例条目 `entry`。
- **静态分析**：未声明的键、完整提供、有秩、有界、provide 之前不用自己的键、私有依赖必须有祖先。
- **运行时**：
  - `rt.js` 实现演算语义：LIFO 撤销、按令牌撤回、失败按视图记录、键卫生、贡献键、外部读取；
  - 资源原语：计时器、子进程、调用期作用域、服务器与连接、文件监视器、Worker；
  - `layers.js`：分层的所有者；
  - `cordis.js`：接到真实 Cordis 的适配层；
  - `dsh.js`：dsh 的服务端口；
  - `Manager.why`/`explain`：输出"为什么没在运行"的诊断。
- **改写的真实插件**：dsh-whale-widget、dsh-windows-mcp、dsh-pet（宿主半侧），都在真实宿主上与原插件对照过；dsh-context（宿主半侧，工具归因不运行）也已对照：正常路径完全一样；撞名时两边少的是同一条路由，原插件悄悄缺席，改写的那个子插件看得见地失败。dsh-ops（宿主半侧，默认配置，Linux 与原生 Windows）也已对照：每个 agent 的工具逐个相同；段名被占时原插件留下失败 consumer 的 ownership 行，继续给 agent 发布工具，改写把它们一并收回。dsh-token-diet（宿主半侧，EDSL.md 10.38）也已对照：原插件在 webServer 重启或晚到后丢了 `/token-diet`，改写都登记上了；对照还查出宿主的 `connection.rpc.handle` 对第三方调用者一律抛错（checker/FINDINGS.md）。deep-view（宿主半侧，EDSL.md 10.39）也已对照：正常路径一样；工具名被占时原插件吞掉错误、看起来正常，改写只有工具那个子 fiber 看得见地失败。dsh-agent-compare（宿主半侧，EDSL.md 10.40）也已对照：正常路径一样；工具名被占时原插件整个失败，命令与路由都不在，改写只坏那一个工具的子 fiber。dsh-plugin-wallpaper-engine 主行（EDSL.md 10.41，八个子包行照旧）也已对照：正常路径一样；webServer 重启时原插件整族重启，改写的子包行不动；路由被占时原插件吞掉撞名，改写那一族看得见地失败。dsh-skills-manager（EDSL.md 10.42）也已对照：正常路径一样；工具名被占时原插件整个失败、路由全无，改写只坏工具那个子 fiber。dsh-onebot-qq 主条目（EDSL.md 10.43）也已对照：调用期的服务（agentDefaultModel）重启时原插件整个停下、QQ 一侧的服务器关掉，改写只停 live；反向模式缺 accessToken 时原插件吞掉启动失败、条目仍显示 ACTIVE，改写的外层看得见地失败。
- **验证**：
  - rt.js 与抽取的 `step` 逐步对拍，覆盖到各扩展；
  - EDSL 程序经适配层在 Cordis 上对拍，只剩差异 c。
- **载荷纪律**：`lint.js` 只查 EDSL 生成物里的载荷；运行时有模块闸门；SES 试验通过。

**还要做什么**（EDSL.md 6.2、11、12）。
- 12-04 做完的：带谓词的贡献（否定按分层，`ContribGuard.v`，EDSL.md 10.33）；按实例集合挂子 fiber（`each`，10.34）；运行期会改的配置（`reconfigure`，10.35）；键卫生组合的终止与进展、适配层一侧的组合（10.36）、键 × 外部读取的对拍（10.32）；Cordis 一侧带载荷的反应对拍（10.29）；source map 与作者的话（10.30）；SES 下 harden 交出的参数、npm 包按策略（10.31）。
- 12-05 做完的：`each` 在演算里的检验（`Ext/Each.v`）；资源句柄经私有键交给子 fiber 的保证（`errors/theories/HandleScope.v`，核心演算的定理）；put 到可选键要在判断它在场的分支里（分析器的新检查，对应 `Ext/Optional.v`）；dsh-token-diet 与 deep-view 的改写（EDSL.md 10.37–10.39）。dsh-agent-compare、wallpaper-engine 主行、dsh-skills-manager 与 dsh-onebot-qq 主条目的改写（EDSL.md 10.40–10.43，宿主表多了只读端口 subagents、profileContext、loader、userQuestions，events 能 read 得到发射器，skills 能 put provider，环境端口 pluginConfig 交条目配置）。
- 12-05 随后：适配层支持 `each`（键作用域与宿主作用域）与 `reconfigure`，终态与 rt.js 相同（EDSL.md 10.44）。dsh-genui 宿主半侧的改写（EDSL.md 10.45）：档位从插件状态改成经外部读取读的条目配置，适配层按条目回答 `pluginConfig`、volatile 更新只重载读过它的子 fiber；测试里查出原插件在当前 dsh 上不认持久化的档位，真实宿主上的对照复现了（checker/FINDINGS.md）。dsh-image-gen 宿主半侧的改写（EDSL.md 10.46，宿主表多了 tools 的 `{ name, define }`、systemPrompt 的动态上下文与环境端口 liveConfig）：审计的两处缺陷都修掉，真实宿主上复现了原插件卸载后 OAuth 回调服务器还在听，改写的关掉。@tencent-connect/dsh-qqbot 宿主半侧的改写（EDSL.md 10.47，宿主表的 events 多了 `global`，多了只读端口 compaction，`present?` 把 undefined 也当缺席）：问答由猴补丁改为 `user-questions/request` 的应答者，可选服务各进一个子 fiber；真实宿主上（驱动旁边起假 QQ 网关）复现了原插件启动时取不到 userQuestions 就不装问答通道、第二次重载后补丁指向已 dispose 的会话管理器，改写三次都经 QQ。
- 12-06：dsh-prime-memory 宿主半侧的改写（EDSL.md 10.48；宿主表的 commands 多了 `{ name, define }`，settings 能 put 设置页策略，多了只读端口 webStartup 与环境端口 entryId；适配层的 `pluginConfig` 先展开 volatile 引用再复制）：记忆引擎在根上起一次，设置、路由、命令、投影、监听器与八个工具组各一个子 fiber，工具组随 volatile 的 live 节开关。真实宿主上原插件的引擎随 webServer、tools、llm 的重启起了 7 次，改写 1 次；llm 与 webServer 停着时原插件没有工具，改写照常。没选 dsh-im（通道共用模块单例，不改原插件分不出每通道一个 fiber）与 dsh-connect-workbuddy（运行时 replace 与开关工具太多）。
- 12-07：实例条目 `(v <- entry)`（EDSL.md 10.49）：`each` 与 `on #:scope` 的子 fiber 读所在实例的条目，两版前端、rt.js、适配层都有；宿主作用域的条目由宿主描述（dsh 的 agent 是 `{ preset }`），条目变了子 fiber 按新值重挂。演算不用改：它就是对条目键这个依赖的 `Read`。dsh-ops 的"哪个 agent 归哪个模式"搬进外层的 `each agent`，原插件的门照程序的覆盖表判断；挂的机制仍是载荷。
- 12-08：生成时的抽象（EDSL.md 10.50）的第 1 步：语句模板 `define-template`、字面量表 `define-literal`、`for-literal`、`case-literal`，只在 Racket 前端（OCaml 前端用普通函数）。模板按语法代入、卫生、不许递归，展开完照常检查，输出里没有模板；报错附上展开栈。dsh-ops 外层 `each` 按模式获取 cover 的几行改用它们写，输出逐字不变。第 2 步：插件模板 `define-plugin-template`（名字由片段拼成，选项与依赖列表也能代入），顶层 `for-literal`，`spawn` 拼成的名字。第 3 步：dsh-context 与 dsh-ops 的 Racket 程序改用模板写（语言多了 `(子形式 ...)`、拼成的字符串字面量、顶层 `case-literal`），两个生成器退役，输出逐字不变，`dsh.rkt` 少约 790 行。
- 12-08：分析器报出经过否定的环（EDSL.md 10.51）：链接期按 `rt.js` 同一个算法对静态可见的贡献分层，每个见证环报一行注意（`unstratified` 是值，不是错误）；两版前端相同；新的一组插件 `guards` 与 `test/guards.js`，报出的名字在运行时恰好读作 `unstratified`。
- 12-08：键 × 可选与三者组合的合流（keys/DESIGN.md 第 7 节）：`KeysOptionalSpawnB.v` 去掉子组件不声明可选名的限制，轨迹不变式改在基组件上读，核心引理用在只差反应列表的表上，`ProjEpisode.v` 的秩归纳拆出一般形式 `final_agreeG`；`KeysTripleConf.v` 把三者组合的生命周期执行化成 `KeysOptional` 的，直接得到合流。前者不用公理，后者只用函数外延。
- 12-08：可选一侧的保守性（keys/DESIGN.md 第 7 节，`KeysOptionalCons.v`）：没有私有名时组合与 `Ext/Optional.v` 在 `ScopedCons.R` 下走同样的步，例外是 `ScopedCons` 的三处，以及子 fiber 的在场集合读父 fiber 的选择、与现在可见的不一致时；子组件不声明可选名时两个方向沿执行都成立。`ScopedCons.sim` 改为只要较弱的不变式 `KW`。只用函数外延。
- 12-08：`GContrib` 的键卫生一层（CONTRIB.md 第 4 节，`Ext/GHygiene.v`）：私有贡献的守卫只提私有名时，私有读只看本标记的私有贡献（`gresolve_private_local`，两边封顶不同，秩与各层照样相同）；卫生层的读取按这个求值，在守条件的状态上就是 `gresolve`，服务假设、覆盖与汇总定理同 E6d。不用公理。
- 12-08：分析器检查私有条件只提私有名（EDSL.md 10.52）：私有名的贡献，守卫提到公开名时链接期报一行注意，两版前端相同；`guards` 多了插件 `peek`，`test/guards.js` 对照运行时。
- 12-08：dsh-ops 按模式开关拆开（EDSL.md 10.53）：先在真实宿主上量原插件，结构只由当前配置决定；它的开关标了 volatile 却每次整项重挂（Config 不是 Schemastery，loader 认不出标记，checker/FINDINGS.md）。改写每个模式一个包装，按自己那一节配置获取 consumer 资源、按规则 spawn 部件；真实宿主上改开关时根 fiber 不动，只重挂那个模式，工具与提示段每步与原插件相同。
- 12-08：dsh 宿主与非 EDSL 插件在 SES lockdown 下（EDSL.md 10.54，真实宿主的线束加了 `HOST_NODE_ARGS`）：不改代码不行。loader 用 `with` 求值，要 `unsafe-eval`；`moderate` 下 axios、domino 踩 `constructor` 的 override mistake（dsh-im 与宿主的 dsh-tool-web 导入失败，agent 只剩 42 个工具），`severe` 下宿主的 dsh-tools 拒掉所有 schema。其余插件的加载与逐个重启照常。
- 剩下的：本条原定的部分都做完了；Windows 真实宿主上的开关场景没有跑。
- 12-17：对照 12-09 以后的形式化（P1–P4、前提的格与 `unified_clauses`、`summary_clean`、`checker/link/`）排了后续，按次序（EDSL.md 第 14 节）：
  1. （12-17 已做，EDSL.md 第 15 节：83 份证书都到合流，剩下的 △ 是载荷纪律、资源与宿主服务；6 个插件用到没证过的扩展组合，最常见的可选依赖 × 外部读取随后已补证（`errors/theories/OptionalAsync.v`，EDSL.md 15.4）；涉及反应的两个组合也已补：外部读取 × 反应四层都证（`errors/theories/AsyncIntersect.v`），可选依赖 × 反应证了安全与包含（`Ext/OptIntersect.v`，活性与恢复没有重证），EDSL.md 第 17 节）契约证书：按格逐条核对插件义务在 EDSL 里的落点，分析器对每个插件输出满足的前提与得到的条款，`checker/link/` 接进 `check.sh`，让 EDSL 插件的 `CheckedIn` 在分析器与前端可信的前提下有结论（证书是自动算出的，不是机械化验证的）；附 15 个改写前后的档位对照；
  2. （12-17 已做，EDSL.md 第 16 节：rt.js 默认耐心，两个反例与随机组件表上 L4、Fresh 都成立；适配层加了可选的闸门，组件体至多执行一次，Cordis 自己的开始次数管不到）rt.js 改为耐心调度，让含 spawn 的 L4 与 Fresh 在 EDSL 运行时上成立（Cordis 做不到），用 checker 复现过的反例检验；
  3. （12-17 已做，设计 PERSIST.md，实现 EDSL.md 第 20 节：`#:data`、`(x <- data)`、只在反应里的 `update-data`，写即重启根、校验不过丢掉、写回原值不动；rt.js 与适配层都有，适配层的数据放在条目配置里、经 `fiber.update` 写回；升级检查器 `upgrade.mjs` 在 dsh 10.53 前后的真实升级上跑过；dsh-genui 的档位随后搬进持久数据，EDSL.md 20.6，写即重启整个外层，粒度变粗，真实宿主上的场景没有重跑）持久数据进语言（按 P4：写入即更新、校验与迁移、校验不过退回旧版本），另做 EDSL 到 EDSL 的升级检查器（按 P1 的 `CompR` 与迁移，通过时只重查新行的前提）；先写设计文档；
  4. （12-17 已做，EDSL.md 第 18 节：语言的 `emit`，只投递给 Active，离开 Active 即作废在途事件，rt.js 与真实 Cordis 上都对照过；证书查事件环）`emit` 进对象语言（按 P3：只投递给 Active，离开 Active 时作废在途事件）；
  5. （12-17 已做，EDSL.md 第 19 节：`reach.mjs` 给出波及集、至多一次与步数界，在 rt.js 上五张表对照；查出键卫生下 L4 要先开始提供者，rt.js 已改，没有证明）可选：诊断加上波及范围的静态预测。
- 演算执行这个解释：被 rt.js 与抽取的 `step` 的逐步对拍取代，不再做。
- 宿主语言用哪一个，原本看抽取路线。抽取随第 8 条冻结，Racket 和 OCaml 两版暂时并行。

## 6. 静态分析与 lint 辅助写插件

**目标。** 对现有的 TS 插件做静态分析和 lint，帮作者写出满足义务的插件。这条由另一个人负责。

**本仓库相关的部分。**
- `checker/scan.mjs`：扫描 TS 插件里的未注入读取与撞名，这正是本条的范围。
- `edsl/lint.js`：只查 EDSL 生成物里的载荷，属于第 5 条，不算本条。

**还要做什么。** 和负责人对一下 `scan.mjs`：交给对方、作为对方的测试材料，或者只留作审计证据。

## 7. Cordis 科普

**目标。** 在知乎上写面向读者的科普。

**做了什么。**
- `manager/` 的 M0–M12（[manager/README.md](../manager/README.md)）是第二部分的底子：
  - 每层都是一个能用的插件管理器，比上一层多一个用户看得见的功能；
  - 分层依据是"用户在上一层会碰到什么问题"；
  - 从头到尾用同一套例子插件；
  - M12 放开纪律，每一处失效配一个反例，接到插件审计。
- [popsci/](../popsci/) 放已写好的文章，每篇一个 `.md`，配一个同名的 `.rkt`，`racket <文件>` 可直接运行。

**写法（2026-12-02 定）。** 目的是让读者理解 Cordis 本身的想法，不是教形式化，也不是带读论文。
- 正文不出现 Rocq 定理名、论文编号和形式记号，每个概念都落到 Cordis 的 API 上（`ctx.effect`、`ctx.provide`、`inject`、`dispose` 等）。
- 基本的概念直接讲概念本身，例子只用来说明一个条件为什么不能少。
- 每个概念配一段几十行的 Racket，只用最基本的形式；只读文字也要能跟上。
- 本仓库对 Cordis 的改进建议不混进正文，单独成一节"Cordis 现在不这样做"，结语再汇总。
- 每篇约三千字。

**提纲（2026-12-03 细化）。**

第一部分（上）：一个插件。

| 篇 | 题目 | 要点 | Cordis 里的落点 | 单独标出的建议 |
|---|---|---|---|---|
| 1 | 效应与逆 | 每件事同时交出逆；逆与效应同时生成；逆作用在撤销那一刻的状态上 | `ctx.effect`、`ctx.on` 的返回值 | —— |
| 2 | 撤销的顺序 | 后做的先撤；每个逆面对的正是它离开时的样子 | 按登记逆序启动；生成器效应内部串行 | 不同效应之间也串行 |
| 3 | 失败与回滚 | 加载到一半抛错，用栈撤掉已做的；每件事做完马上登记；逆本身失败 | `apply` 抛错、生成器中途抛错、disposer 抛错被吞 | —— |
| 4 | 复原到"看起来一样" | 撤干净的标准是使用者分辨不出，不是逐字节相同 | 监听器顺序、内部编号 | —— |
| 5 | 互不干扰 | 回答第 1 篇的提示符反例；各碰各的；同名冲突；共享的东西做成服务 | 同名登记的处理 | 插入时检查冲突；贡献模型 |

第一部分（下）：多个插件。

| 篇 | 题目 | 要点 | Cordis 里的落点 |
|---|---|---|---|
| 6 | 服务 | 只通过服务共享：服务有主人，主人走了就收回 | `ctx.provide`、`inject` |
| 7 | 依赖与等待 | 缺服务时等着（PENDING）而不报错；成环永远等，是作者的义务 | `inject`、状态 |
| 8 | 先停使用者，再撤提供者 | 别人在用我的服务时不撤；cordis#305 与 dsh 的修法；回到第 2 篇的子 fiber 读父服务 | `dependents` |
| 9 | 声明，而不是编排 | 用户只说装哪些插件，其余由运行时推出来 | `restart`、`impl.uid` |
| 10 | 异步加载与中途变化 | 加载到一半依赖变了，在途的一步取消还是落地 | 异步 `apply`、epoch |
| 11 | 父子插件与事件里的效应 | 子插件与处理器里的子 fiber，可单独撤销，生命期套在父插件里 | `ctx.plugin`、处理器里的 `ctx.effect` |
| 12 | 结果不依赖次序 | 装的顺序与交错不影响终态；需要哪些前提；随机调度演示 | —— |

第 8 篇是第一部分的高潮，篇幅可以长一些。

第二部分：拼装，用 `manager/` 的 M0–M12，并成 5 篇。每篇开头列出用到第一部分哪几号概念，顺带检验第一部分有没有拆漏。

| 篇 | 层 | 内容 | 概念 |
|---|---|---|---|
| A | M0–M1 | 注册与卸载 | 1–5 |
| B | M2–M3 | 服务、依赖、依赖变化 | 6–9 |
| C | M4–M6 | 子插件、运行时反应、异步加载 | 10–12 |
| D | M7–M11 | ctx 与 `apply`、配置、作用域与事件；M7 可选依赖、M8 交集生命期 Cordis 没有，标成扩展 | —— |
| E | M12 | 放开纪律：真实 Cordis 允许什么，每处失效一个反例，落到插件作者守则（接插件审计） | —— |

最后一篇结语：汇总各篇"Cordis 现在不这样做"，成一份建议清单。

**还要做什么。**
- 第一部分第 1–12 篇、第二部分 A–E（`popsci/21`–`25`）已有初稿（2026-12-03）。
- 拆漏检查（写第二部分时做的）：第二部分用到、第一部分没有单独讲的有三处，都在 M10–M11：
  - 换配置（`fiber.update`、`replace`）：第 10 篇只在 epoch 里提到配置版本；
  - 隔离（`isolate`）：等于在不同作用域里给同一个名字各配一个主人，可补进第 5 篇；
  - 有序的事件分发（`emit`、`bail`、`prepend`）：第 4、12 篇各提了一句。
  可以补成第一部分的一篇（暂名"配置、作用域与事件"），或者认定它们只在第二部分 D 篇出现。
- 第 2 篇"Cordis 现在不这样做"补上并发撤销的来历与理由：`395f0a3` 把"发出不等"改成 `Promise.all`，cordiverse/cordis#296 只是把注释写成约定；可为并发说的理由是卡住的 disposer 不拖住别的、快、依赖应显式表达。
- 核实第 1 篇"Koishi 建在 Cordis 上"；发知乎前确认 Markdown 与代码块的兼容。
- 结语还没写。
- 第二部分的文章已改用读者能懂的说法（引用的演示输出里仍有"视图"，文中有解释）；manager/README 和各层注释里的内部术语（provision、视图、held 等）还没换，README 的定位也还没补上科普用途。

## 8. Cordis 实现的完全形式化

**目标。** 证明 Cordis 的实现精化演算，或者改做实现抽取（Rocq → OCaml → JS）。

**当前取舍。** 远期目标，暂时完全不做。

**已有的、与它相邻的工作。**
- 停在现状，不再往下推：`tla/` 的有界模型。守卫在 HeapLang 里的 Iris 证明（`iris/Guard.v`）已删去，见提交 `7bf8708`。
- 不属于本条：
  - `theories/TwoPhase.v` 证的是演算层面的模拟，归第 1 条；
  - `difftest/Extract*.v` 的抽取只用作测试 oracle，归第 4 条。
- 一并冻结：EDSL.md 第 9 节第 7 项"评估运行时抽取"，以及调研课题里的 Iris 精化。

**外部的相关工作。**
- Nada Amin（Harvard）在准备用 [LemmaScript](https://lemmascript.org/) 验证 Cordis 的生命周期，依据是 cordis#305 开头的说明。
  - LemmaScript 出自 Midspiral 团队，做法是在 TypeScript 代码里用 `//@` 注释写 `requires`、`ensures`、`invariant`，再由 `lsc check` 检查。
  - 这是直接验证 TS 实现，与本条同类，与本仓库的演算互补：演算给出实现应当满足的规格与定理。
  - 截至 2026-12-02 没找到公开的成果或仓库，她在 cordis 下也只提过 #305 一个 issue。
  - 本条解冻之前，至少要先看她做到了哪一步。

## Rust 版 Cordis

**当前取舍。** 将来要做，现在只调研。

**做了什么。** [docs/research/rust/](research/rust/README.md) 有三份报告：
- 语言机制：撤销日志不交给 `Drop`；结构由注册表维持；取消 future 对应 `L-Divert`。
- 插件形态。
- 保证手段：四条路线及推荐顺序。

**还要做什么。** 开工前重新核对快变的事实，如 async drop 的状态（报告按 2026-11-25 写）。

## PL 调研课题

**目标。** 原计划之外。给演算一个理论定位，并找可以动手的课题（[docs/research/README.md](research/README.md)）。

**做了什么。**
- 三个梯队各课题的状态见 [research/README.md](research/README.md) 的"课题排序"，这里不重复。
- 课题线五项（12-17）：
  - 按状态的撤销独立（`RecoveryAfter.v`）：`Recovery.v` 把用独立性的两处改成只在当前绑定状态上陈述（`ShiftAt`、`CommAt`、`R_step_at`），原有定理签名不变；合流层的不变式 `SInv` 把绑定状态写成在途操作的重放，撤销一个 fiber 就是从这段历史里删去它的操作（`remove_owned`），所以挪过新操作只在"a 之后"的状态上要求（`RevAfterFull`），对逆的交换不再有要求。前提只有良态、逆一致与 `HRA`，不要秩，也不要组件体有界、提供完整（12-18，REVIEW3 A1），所以对任何组件表成立。`Hind` 推出 `HRA`（`hind_hra`），在逆与状态无关的服务上它包含 `recovery_from_init`，多出的前提只有逆一致 `HUI`。起点也可以是任意可达、且 n 没有待撤项的状态（`recovery_exact_after`）。按值撤回的 `FrozenContrib`、`Listeners` 有了恢复精确性（`frozen_recovery`、`listeners_recovery`），两个插件放同一条目的例子里 `Hind` 与 `HindD` 都不成立（`ex_not_hind`、`ex_not_hind_dep`、`ex_recovery`）。12-20 有了一组 fiber 的版本（`RecoveryAfterGroup.v`：`recoveryN_from_init_after`、`summary_recovery_group_after`）与逐键版本（`recovery_key_after`、`recoveryN_key_after`）；Rec-loc 的这种版本做不出（[LOCALITY.md](properties/LOCALITY.md) 第 4 节 Rec-loc），与 `CoPairD` 的叠加只能省掉失败的一半，没有写。
  - 监督者的升级与监督非根 fiber（`Ext/Escalate.v`、`Ext/EscalateEx.v`）：监督者按当前状态里的名字对任意 fiber 重置或重启，从某个监督节点的预算里扣，或者放弃一个根；子 fiber 的修复不动根台账（`ledger_keep`）。第 0–2 层原样成立（`erun_wf`、`erun_live`、`erun_recovery`），修复次数不超过预算之和（`erun_budget`）；用户输入加被放弃的根留下的幸存者相同，终态就一致并等于静态组装（`esc_agree`、`esc_static`、`esc_same_gives`）。OTP 式升级写成策略（`otp_fix`、`otp_give`），只在遇到失败时动作（`otp_acts_only_on_failure`）。放弃哪些根取决于调度：操作不交换的表上（`gives_depend_on_schedule`），合流一档下也是（`gives_depend_on_schedule_conf`：没有操作的服务上两个根抢着 spawn 同一个键的提供者，REVIEW3 B1）。
  - LPU 第 4 步（`RecoveryLPU.v`）：每个绑定的执行投影成 `Reversible.v` 存储 LTS 上的一条轨迹（`Track_step`：终点等于绑定状态，各线程的栈逐项等于累加器的待撤项），`erase_rews` 用交换与抵消删去被跳过的 fiber 的全部步骤，`recovery_lpu`：前提与 `recovery_from_init` 相同，结论是真实状态 ≃ 删去 n 的步骤以后那条轨迹的终点。连到 `Recovery.v` 的影子的 `shadows_agree` 用了 `recovery_from_init`，所以这不是影子陈述的独立第二证明（REVIEW3 A7）。只有从初始状态出发的版本。
  - 局部回卷（`Ext/Rewind.v`、`Examples/RewindEx.v`）：等待中的 fiber 跑 `drop c ks`（去掉若干键的同一组件），所以状态仍是核心状态。TInv、WF 保持（`ext_tinv_run`、`ext_wf`，12-18 起不要秩），不回卷的运行就是核心运行（`lrun_erun`），撤掉的项不留痕迹（`rewind_no_trace`），回卷运行全部回到 run 并静止、无失败时，与整体重载的核心运行在控制状态与绑定状态（≃）上一致（`rewind_confluence`；这是相对于一次核心执行的陈述，不是 TLA `Canonical` 的原样）。实例里回卷保留了一个操作。为此 `Confluence.v`、`StateConf.v` 各抽出以终态不变式为前提的 `_st` 形式，原定理签名不变。
  - 持久表与原子升级（`Ext/Persist.v`）：持久表 `pt : K -> V` 放在演算旁边，写入不记逆、不重启（`write_invisible`、`table_keeps`），版本在插入时读自己键上的条目，成为 `Ext/Reload.v` 的组件。原子的 `PUpg p c' τ` 先迁移条目再处置、插入，新版本拒收时什么都不发生（`upgrade_atomic_noop`）；被接受时与"处置、迁移、插入"编译出同样的输入（`upgrade_decompose`，Hayden 定理 1 的对应物，在这种编码下是按定义成立的；只对升级是最后一个输入成立，不是同余，REVIEW3 B3），拒收时拆开的做法已经丢了插件、迁移了表（`decompose_rejected`）。第 0、1 层与 Sₑ 上的恢复精确性原样成立（`persist_wf`、`persist_live`、`persist_recovery`），τ 的 GJB96 有效性单独陈述（`pupgrade_valid`），合流以持久表为输入（`persist_static`、`persist_cold`、`persist_agree`；只要幸存者相同的 `persist_agree_surv`）。
- 含反应的合流（12-10、12-11）：定理 A（`ReactConf`）、定理 B（`ReactSurv`、`ReactTwo`），以及只要求上游静止不够的反例（`ReactRace.upstream_race`）。
- 波及范围（[LOCALITY.md](properties/LOCALITY.md)，12-11 至 12-14）：第 7 节表里的各步都已证，都在核心，不用公理。
  - 一次改动：L1（波及集外的 fiber 一步都不走，`Reach.v`；中途的输入与不落定的起点 `ReachMulti.v`；含反应 `ReachReact.v`；输入与反应合在一个执行里 `ReachMR.v`），L2（`ReachState.v`），L5（紧性，`ReachTight.v`），含反应的 L2、L5（`ReachStateR.v`、`ReachTightR.v`，后者后并入 `ReachTight.v`）。L3 有度量形式，以及按秩递归的数值界（`ReachCost.v`，12-15）和按 fiber 的界（`ReachFiber.v`，论文定理 73 的形式，12-15）。
  - L4（至多重新开始一次）：无 spawn 时，单输入对所有调度成立（`ReachOnce.v`），多输入下有反例（`Counterexamples/ReachTwice.v`），存在形式、先拆后建的所有执行、按秩调度都已证（`ReachExists.v`、`ReachRank.v`），反应作为单个输入也成立；含 spawn 时，单输入对所有调度、按秩调度都有反例（`Counterexamples/ReachSpawn.v`），耐心的调度下成立，存在形式也成立（`ReachPatient.v`）；单输入下排除持有子 fiber 的加载失败（安全的执行，例如没有加载失败）后对所有调度成立（`ReachSafe.v`，12-15）。
  - 一个坏插件：失败等同于不存在（F，`FailAbsent.v`；对提供者闭包的局部版本 `FailLoc.v`）；对依赖闭的组件集，合流（C-loc，`ClosureLoc.v`、`ClosureProj.v`）、恢复（Rec-loc，`RecoveryLoc.v`，并入了 `RecoveryDep` 的放宽）、活性（Live-loc，`LiveLoc.v`，第 2、3 层比原陈述窄）单独成立。
  - 插件集合上的单调性：M0–M2（`Locality.v`、`LocalityBinds.v`），开放世界的链接与增量组装 M3（`OpenWorld.v`）。
- 大性质 P1–P4（[PROPERTIES.md](properties/PROPERTIES.md)，12-12 至 12-14）：主要定理都已证。
  - P1 可替换性：同形状版、按键索引的关系、跳过私有操作（含纯读取与私有 provide），前提搬到换行以后的表，结论经模拟搬回；errors/ 的失败视图、接纳队列、外部读取与可选依赖的演算里也成立。
  - P2 无毛刺：P2c、P2a、P2b、P2-tvc、单输入下、耐心调度下与安全执行里的 Fresh，P2s 的事务粒度（版本层面）；输入粒度只有逐个输入的切换引理，串行次序是论证，没有形式化。
  - P3 事件投递：建模文档 [PROPERTIES.md](properties/PROPERTIES.md) 第 3 节，登记精确、投递恰好一次，Cordis 送给卸载中 fiber 的反例，与定理 B 的连接。
  - P4 重载保留状态：建模文档 [PROPERTIES.md](properties/PROPERTIES.md) 第 4 节，更新与升级的终态确定，写了不重启的反例。
  - 具名推论：`summary_clean`、多个 fiber 整体撤销（`RecoveryGroup.v`）、`NoReuse`、`restart_invisible` 与 `back_to_old`（errors/ 下允许失败的版本也有）。
- 调研报告：波及范围的文献（12-11，[research/locality.md](research/locality.md)）；相关研究保证的大性质（12-12，[research/literature-properties.md](research/literature-properties.md)）；A 组、B/C/D 组精读（12-13，[research/close-reading-a/](research/close-reading-a/README.md)、[research/close-reading-bcd/](research/close-reading-bcd/README.md)）；待读文献的链接（12-13，[research/reading-list.md](research/reading-list.md)）。

**还要做什么。**
- 课题线：
  - 12-17 做完原列的五项（见上），各自留下的：
    - 按状态的撤销独立与 `CoPairD` 叠加：要在 `StateInv` 的删除论证里用上 `LoadFree`；
    - 升级：合流一档下放弃集合也取决于调度（12-18 由反例回答，REVIEW3 B1）；排除 spawn 冲突以后是否确定，监督者重新插入被它放弃的根，时间窗口；
    - LPU：一般起点的 `recovery_exact`（中途状态的待撤项不记录操作本身），`RecoveryDep` 与扩展上的投影；
    - 局部回卷：12-18 收紧了 `es_deeper`（新去掉的键非空、都是还没去掉的依赖，对应 TLA 的 `Changed # {}`，REVIEW3 C4 的循环随之消失，`rewind_loop_gone`），证了存在形式的活性（`rewind_settles`：总有一段执行回到全部 run 并静止）与再深一层的次数上界（`deeper_bound`）；12-19 证了终止（`Ext/RewindTerm.v`：不带编排的扩展执行都有穷，`rewind_terminates`；走不下去时全部回到 run 并静止，`rewind_stuck`、`rewind_converges`；不要公平性，因为回卷的 fiber 不提供键，它的步不改别人的目标，度量是非叶 fiber 的核心向量加叶 fiber 按阶段的量）；12-20（第四轮审查）存在形式的活性推广到任意扩展执行（含编排与反应）到达的状态（`rewind_settles_run`、`rewind_settles_orch`，起点只要 `TInvW`，12-21 起不要程序有界），终止推广到夹着不含反应的编排步的执行（`rewind_converges_orch`），终止与活性都不再要 `Total`；12-20 终止的 `NoSpawn` 减弱为只要叶子组件不 spawn（`NoSpawnLeaf`），编排步里也允许非叶组件的反应；还剩含叶子反应的编排之后的终止，完全去掉 `NoSpawnLeaf`，带编排的合流，提供键的 fiber 回卷，续延由前提给出而不是计算；
    - 持久状态：运行中的读取（PROPERTIES.md 4.7 节 R5），演算内部发生的持久写入，绑定内的 Sₑ × Sₚ 拆分，持久值上的 ≃。
  - Iris 精化随第 8 条冻结。
- 波及范围（LOCALITY.md 第 3.2、7 节）：
  - 对照 Cordis：L1 的检测已做（12-15，`checker/reach/l1.mjs`）。随机组件表在两个 Cordis 版本上都没有违反；真实插件里只有 dshmarket 违反，原因是它在 effect 里通过外层上下文建 fiber，也就是 spawn 到了别的作用域，演算没有这种操作。L4 与 Fresh 的调度条件已核对（12-15，LOCALITY.md 第 3.2 节末）：Cordis 依赖齐了就开始加载，既不耐心也不按秩；`twice` 与 `twice_rank` 两个反例在真实 Cordis 上都复现了（`checker/reach/`），能直接用的只有无 spawn 的单输入版与安全执行的单输入版。Fresh 也测了（`checker/reach/fresh_cases.mjs`）：Cordis 同步传播"不可用"，多输入的 `ReachTwice` 走不出来；唯一的违反是提供者在 UPDATING 中上游重启，要有更新输入在途，单输入版不受影响。
- 大性质（PROPERTIES.md）：
  - P1 可替换性的细节与剩下的几项见 PROPERTIES.md 1.7 节：同形状版（`Subst.v`，可以在运行中途换行；关系按键索引，私有键上两边可以用不同的表示，`Examples/SubstHandle.v`），跳过私有操作（`SubstSkip.v`），前提搬到新表（`SubstSummary.v`），结论搬回（`SubstConclude.v`），errors/ 下的 `SubstVF.v`、`SubstQueue.v`、`SubstFailConf.v`、`SubstAsync.v`、`SubstOptionalVF.v`，可选依赖下的 `Ext/SubstOptional.v`。
  - P2 无毛刺：与真实串行执行比较状态的形式未证。已证的是 P2c、P2a、P2b（`Glitch.v`），P2-tvc（每段生命只读一个版本，含被中止的卸载段，`GlitchTVC.v`），单输入下、耐心调度下与含 spawn 的安全执行里的 Fresh（`GlitchFresh.v`、`GlitchPatient.v`、`GlitchSafe.v`），P2s 的事务粒度（每段生命在 `L-Begin` 处读到一份已提交的快照，`GlitchSerial.v`）与输入粒度的历史形式（每个输入在一个切换点生效，`GlitchCut.v`）。
  - P3 事件投递：已证登记精确与投递恰好一次（`Events.v` 的 `hook_exact`、`emit_exact`）、Cordis 送给卸载中 fiber 的反例（`Examples/EmitUnload.v`），以及定理 B 对只有登记的总线成立、在静止状态发出时不要求上游落定（`EventsSurv.v`）；定理 A 因令牌与 hook 顺序可见而用不上；顺序与订阅区间的边界（`EventsOrder.v`、`Examples/EmitInFlight.v`，12-15）：投递按 hook 与发出的先后命名、先进先出，处理器的开始不保序，在途事件在反应者退役它时被丢弃，退役前仍可能被处理。
  - P4 重载保留状态：已证更新的终态确定与升级（`Ext/Reload.v` 的 `update_static`、`upgrade_static`、`upgrade_rollback`）、卸载后效应状态精确（`reload_recovery`）、写了不重启的反例（`Examples/WriteNoRestart.v`），以及数据迁移（状态表示改变的键，中途换行时迁移存储、在途续延与逆，`Migrate.v`、`Examples/MigrateHandle.v`，12-15）。
- 统一的陈述：12-15 已做（`Unified.v`，LEDGER.md 第 6 节末）。各条性质各成一个条款，执行条件写在条款里；12-16 起每个条款只带自己的前提（`unified_clauses`），两档服务规格分开选，原来的单一前提 `Contract` 留作推论（REVIEW2 U1）；12-20（第四轮审查）起终止与静止即落定分成两条，后者与 `CleanP` 只要 `Above` 良基，合流档只要秩（`ConfTier G rank`），两档的服务规格只对组件体里出现的操作要求；事件投递与重载作为实例。没收进来的：耐心调度的版本、`LiveLoc` 与 `RecoveryLoc` 的局部形式、errors/ 下允许失败的版本（另一个演算）。
- 链接期检查：12-15 有了原型 `checker/link/`（秩、`Covers`、提供集合两两不相交，按 `OpenWorld.link_checked` 增量，必要时整体重查秩）。在 dsh 宿主加 28 个真实插件上，27 个增量通过，查出 `dsh-remote` 与 `ds-harness-remote` 都提供 `dshRemote`。还没有接进宿主或插件市场。
- 用户期望三条（12-17 已做）：不静默失败（`Explain.no_silent_failure`，推广 `Structured.blame_chain`，不要求完整提供，原因链的终点是失败、无人提供或提供者没提供）；原因消失后自动恢复（`Explain.recover_visible`：落定时没失败的插件在运行当且仅当它声明的键都可见，12-18 起，不要 `CInv0`、秩；`recover_auto` 是它的推论；`root_predict`、不要秩上界的 `root_predict_rank`：没处置过的根是否运行只取决于当前装着的、没失败的插件；边界 `failed_stays`：核心里的失败要重置才重试，errors/ 里因依赖而起的会自动重试）；撞名时赢家离开另一方接手（`keys/Takeover.takeover`、`takeover_sel`、`takeover_tied`，新不变式 `SpawnParent`；剩下的一方被选中、依赖者没失败是终点前提，败者是否重载没有定理）。实例 `Examples/ExplainEx.v`、`TakeoverEx`。
