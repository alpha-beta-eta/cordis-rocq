# 给研究者的摘要

本文写给研究插件管理器、动态组件、增量计算、可逆计算的人：这个项目里有哪些可以带走的想法，每条的边界在哪里，和已有工作是什么关系。状态截至 2026-12-15。

## 1. 一段话

对象是一个自足的生命周期演算（`theories/Calculus.v`，规则见 [RULES.md](calculus/RULES.md)）。它出自论文 *A Programming Paradigm for Spatiotemporal Composability*（arXiv:2608.25512v1）第 3–4 章，按插件运行时 Cordis 重新设计，但不以论文或 Cordis 为准。插件是服务操作上的程序：它依赖一些键、提供一些键，效应带精确的逆，卸载时逐项撤销；fiber 有四个状态，依赖变了就重新加载。整个 Rocq 开发约 11.3 万行（2026-12-26 时 `theories/`、`errors/`、`keys/` 合计），核心演算与元理论不用公理（§3.1 的几个引理与几处扩展的保守性结论用了函数外延性，见 [README](../README.md) "Axioms"），在 Rocq 9.1 下编译（12-15 在 Rocq 9.0.1 下从头编译约四分钟）。

调研的结论是（[docs/research/README.md](research/README.md)"总体结论"）：演算处在几个领域的交点上，每个方向都有精确的局部对应（自由单子与处理器、高阶锁、结构化并发、可逆计算的 Square Property、ESR），但下面三样东西，没有哪个领域同时具备：

- 共享可变服务上的精确撤销；
- 动态满足的余效应（依赖在运行时出现、消失，插件随之加载、卸载）；
- 合流：任意调度的终态都一样，并且等于静态组装。

## 2. 可以带走的想法

每条给出：想法、定理、说明边界的反例、与先例的对照。

### 2.1 合流定义了期望状态

没有人写出期望状态，但合流定理说任意调度、任意安装顺序的终态都等于静态组装，于是静态组装就是期望状态。由此得到一条与 Anvil（OSDI 2024）同形的最终稳定协调（ESR）定理，而且对每个调度都成立，不需要公平性。

- 定理：`Dynamic.dynamic_confluence`、`static_assembly`（两个终态都静止、无失败）；只有插入时任意安装顺序 `Ext/Orchestrator.install_order`；`Ext/ESR.esr`。
- 边界：OSGi DS 默认的 reluctant 策略破坏合流（`Counterexamples/Reluctant.reluctant_not_confluent`）；启动时实时读别人的贡献也破坏合流（`Examples/LiveReadSchedules.v`）；有失败的终态要另走 errors/ 的版本（errors/ 的 `DynamicF.vdynamic_agree`）。
- 对照：DSU 与组件模型按计划执行重配置，Nix 靠构造保证结果唯一，Kubernetes 由用户写出期望状态（[docs/research/incremental.md](research/incremental.md)、[components-dsu.md](research/components-dsu.md)）。

### 2.2 守卫是拓扑屏障："至多一次"不靠调度器

卸载守卫（还有依赖者时不撤销提供者的任何一项）让一次改动的波及集先自上而下卸载完，提供者才重新加载。于是单个输入之后，每个 fiber 至多重新开始一次，对所有调度成立。

- 定理：`ReachOnce.reach_L4`。
- 边界：多个输入在途时不成立（`ReachTwice.two_inputs`）；有 spawn 时单输入也不成立（`ReachSpawn.twice`），按秩调度也救不了（`twice_rank`，起点没有 spawn 项时也不行，`ReachRankSpawn.rank_spawn_twice`）；起点必须整体落定，只要求波及集内落定不够（`ReachTwiceLocal.twice_local`）；耐心的调度下成立（`ReachPatient.reach_L4_patient`）；单输入时，只要加载失败的 fiber 不持有子 fiber，对所有调度也成立（`ReachSafe.reach_L4_safe`）。
- 对照：pluto、PIE、Jane Street Incremental、Acar 的"至多一次"都靠调度器排序；Build Systems à la Carte 明说重启式调度器不是最小的（[LOCALITY.md](properties/LOCALITY.md) 第 3 节、[docs/research/locality.md](research/locality.md)）。

### 2.3 恢复精确性就是因果一致性

卸载一个插件以后，存储等于一个跳过它全部操作的影子执行（按 ≃）。在服务存储上，`Witnessed` 就是 Loop Lemma，`RevertIndep` 就是 Square Property，于是按交换独立步和抵消改写迹，终点不变。

- 定理：`Recovery.recovery_exact`；`Reversible.rews_cofinal`、`store_loop`、`store_square`、`omission_lpu`；一组 fiber 按任意顺序卸载（`RecoveryGroup.recoveryN_exact`；合流档的服务前提下 `RecoveryAfterGroup.recoveryN_from_init_after`）。
- 边界：并发执行同一 fiber 的逆，逆不可交换时恢复失败（TLA+ 反例，[tla/](../tla/)）；按回调注销监听器不是精确的逆（`EventBus.on_by_callback_not_witnessed`）。
- 对照：Lanese–Phillips–Ulidowski 的因果一致性。守卫比因果安全更强：它连与依赖者没有因果关系的效应也冻结了（[docs/research/reversibility.md](research/reversibility.md)）。

### 2.4 波及范围是一条可以证明的定理

一次改动之后，依赖链之外的 fiber 一步都不走（L1）。L1 的波及集是静态的上近似，并不紧；对重启与撤除，实际波及集（按此刻的绑定与父子关系读出）里原本 Active 的 fiber，在任何走到静止的执行里都必定要动（L5；起点只要实际波及集里的 fiber 落定，系统别处可以还有执行在途）。合流只比较终态，"每次都全部重启"也满足合流；L1 排除了它。

- 定理：`Reach.reach_L1`、`ReachMulti.reach_L1_multi`、`ReachReact.reach_react`、`ReachTight.reach_L5`、`reach_L5_dispose`。
- 边界：L3 有两种数值界。按秩的粗界（`ReachCost.reach_L3_bound`，按波及集里每个秩的 fiber 数递归，每层平方一次；秩上界只取波及集中的组件及其可 spawn 的组件）；按 fiber 的界（`ReachFiber.fiber_bound`，S(n) ≤ (3Kb+4)·(V(n)+2) + 2(A−Kb)，论文定理 73 的形式，常数比 K+3 大是因为卸载按撤销项逐步走，只要组件不在自己之上，不要秩，[LOCALITY.md](properties/LOCALITY.md) 第 3.2 节）。两种数值界都要程序有界；终止本身不要（`TermWF.termination_wf`）。
- 对照：Kramer–Magee 把"不打扰未受影响的部分"写成设计目标而没有证明；Hammer 证了范围给定时的不可观察；pluto 的最小性只对一个算法成立（[docs/research/locality.md](research/locality.md)）。

### 2.5 冲突是唯一的非单调来源

把静态组装读成 Datalog，它是一个正程序，对插件集合无条件单调。实际组装里唯一的非单调是提供冲突：后到者失败，谁后到取决于调度，正是 CALM 所说"需要知道全体"的那一类。键卫生把冲突变成只取决于候选集合的值，单调性就回来了。

- 定理：`Locality.act_mono`、`add_keeps`、`remove_frame`、`impact_exact`；开放世界的链接 `OpenWorld.link_checked`、`link_confluence`、`incremental`。
- 边界：冲突是 M1 唯一的例外（[LOCALITY.md](properties/LOCALITY.md) 第 5 节）。
- 对照：CALM；Abate 等（ESEM 2009）的强依赖与影响集；Cardelli（POPL 1997）的链接检查。OSGi 服务查找并列时按注册次序决胜，依赖调度；"并列即等待"在检索到的系统里没有先例（[docs/research/hygiene.md](research/hygiene.md)）。

### 2.6 故障隔离写成假设—保证

一组依赖闭的插件，只要自身满足义务，它们的合流、恢复、活性就不受组外插件失败或违规的影响。对组外只假设安全性质，服务状态的部分另要求组内组件体里出现的操作满足合流一档的服务前提。

- 定理：`ClosureLoc.closure_agree`、`ClosureProj.closure_state`、`RecoveryLoc.summary_recovery_loc`、`LiveLoc.finitely_many_U`、`eventually_settled`。失败等同于不存在（`FailAbsent.fail_absent`、`fail_two`）要求整张表有秩、装着的组件都完整提供；局部版本（`FailLoc.fail_absent_loc`、`fail_two_loc`）只对一个对提供者封闭的组件集要求这些，组外的违规也隔离。
- 边界：服务状态的部分必须要求组外插件不操作组内的键，否则组外插件一次成功、一次失败，就在组内的键上留下不同的操作；局部活性需要按动作的弱公平，因为组外的 fiber 可以一直占住调度，组内的秩也必须有上界（`LiveLocBound.live_loc_needs_bound`：组内无穷的 spawn 链）；证出的第 3 层要求组内外之间没有依赖边或 spawn 边，组外依赖者挡住组内的情形没有证（[LOCALITY.md](properties/LOCALITY.md) 第 4 节）。
- 对照：Abadi–Lamport（只有安全性的环境假设才能组合）；seL4 的完整性证明（只对良构主体成立）。同一形状的定理这里也有：插件只能改自己声明的键，以及按键限定别人可用的操作（[INTEGRITY.md](properties/INTEGRITY.md)）。

### 2.7 无毛刺就是事务版本一致性

把一段生命看成事务：视图是它读的版本，累加器是迹，到 Active 算提交，卸载算中止。每段生命，包括被中止的，都只读一个版本；它在开始加载处串行化，读到一份已提交的版本快照并一直保持（快照指读哪个 provision 的哪个版本，不是存储的值：值上会读到别的生命尚未提交、之后被撤销的写）；每个输入在一个切换点生效。

- 定理：`Glitch.glitch_free`（FRP 意义的无毛刺）、`GlitchTVC.tvc_reachable`、`GlitchSerial.episode_serial`、`GlitchCut.v`。
- 边界：一致性对所有调度成立，当前性不是：Fresh 只在单输入（`GlitchSafe.v`，含 spawn 时要求执行安全；共用的一步在 `GlitchFresh.v`）或耐心调度（`GlitchPatient.v`）下成立；与真实串行执行比较状态的形式没有证。
- 对照：FRP 的无毛刺；事务内存的 opacity，后者要求被中止的事务也一致，`tvc_reachable` 覆盖了这一点。

### 2.8 可替换性是带名字双射的星形模拟

两个外界看不出区别的插件，在任何组装里互换，执行一步对一步地对应；一侧可以多做私有键上的操作，执行在改名下双向对应。私有键可以在两边用不同的表示。

- 定理：`Subst.step_rel`、`subst_midrun`、`SubstSkip.subst_skip`、`subst_skip_back`；`SubstConclude.confluence_back`。
- 边界：状态表示变了的键不能在运行中途直接切换；先迁移状态（存储、在途续延、累加器里的逆）就可以，此后与不切换的执行逐步对应（`Migrate.migrate_midrun`）。迁移要有左逆，旧代码的每个操作要在新表示上有对应。
- 对照：Leroy 的星形图加翻转引理；私有键就是 Ahmed 的"岛"，不需要演化世界或 prophecy（[docs/research/close-reading-a/](research/close-reading-a/README.md)）。

### 2.9 其余对应

| 想法 | 位置 | 对照 |
|---|---|---|
| `Prog` 是操作签名上的自由单子，各种解释都是处理器；余效应的满足是动态的 | `Bridge.v`；EDSL | [docs/research/effects-coeffects.md](research/effects-coeffects.md) |
| 父子生命期加依赖边构成 DAG；子失败不传给父；依赖者自动重启，相当于按依赖关系的 `rest_for_one` | `Ordering.parent_waits_child`、`Structured.v` | 结构化并发、Erlang 监督树（[docs/research/concurrency.md](research/concurrency.md)） |
| 失败只对它所在的视图有效，依赖变了就清除 | `errors/ViewFail.v` | 构建系统"按输入缓存失败"；与 LVars 的 quasi-determinism 不同类（[docs/research/failures.md](research/failures.md)） |
| 私有键按实例改名 | keys/ | 宏卫生（[docs/research/hygiene.md](research/hygiene.md)） |
| 覆盖式改写变成对规范排序的层做折叠 | `Services/Layer.v` | CLOS 标准方法组合；Rewind（POPL 2027）是同一问题的反方向解法（[docs/research/layers-advice.md](research/layers-advice.md)、[retractable-folds.md](research/retractable-folds.md)） |
| 贡献是声明式数据，视图交给宿主，撤回不再是扩展点所有者的义务 | `Services/Contrib.v` | Eclipse、VS Code、IntelliJ 的扩展点（[docs/research/extension-points.md](research/extension-points.md)） |

## 3. 反例清单

每个反例说明某条前提不能去掉。完整的前提表见 [LEDGER.md](LEDGER.md)。

| 反例 | 位置 | 说明 |
|---|---|---|
| 两个输入在途，依赖者开始两次 | `ReachTwice.two_inputs` | L4 要单输入 |
| 加载中的父 fiber 回卷，拿走已 Active 的子 fiber | `ReachSpawn.twice`、`twice_rank` | L4 要无 spawn，或耐心的调度，或失败的加载不持有子 fiber（`ReachSafe`） |
| 不同父 fiber spawn 的提供者竞争同一个键 | `ReactRace.upstream_race` | 含反应的合流只要求上游静止不够 |
| reluctant 策略 | `Counterexamples/Reluctant.reluctant_not_confluent` | 依赖变了要重新加载，合流才成立 |
| 启动时实时读别人的贡献 | `Examples/LiveReadSchedules.v` | `Covers` 不能放过读与贡献这一对 |
| 按回调注销监听器 | `EventBus.on_by_callback_not_witnessed` | 逆要精确 |
| Cordis 把事件送给卸载中的插件 | `Examples/EmitUnload.cordis_delivers_unloading` | 投递要求只送给 Active |
| 写了数据却不重启 | `Examples/WriteNoRestart.write_no_restart` | 重载模型里数据只能经更新改变，不重启的写入不在模型内 |
| Cordis 的接纳做法：同样的输入，结局取决于调度 | `errors/Counterexamples/Admit.v` | 冲突要在插入时判定，或者排队 |
| 两个根各私有地提供对方读的名字，按名字的秩不存在 | `keys/ScopedLexicalSimExamples.v` | 键卫生要按词法的秩 |
| 两段式 `L-Begin` 提交前不复查目标；并发撤销同一 fiber | [tla/](../tla/) | 控制规则要原子；同一 fiber 内要串行 |

## 4. 和真实系统的接触

- **审计**：按前提的格重审本地下载的全部 65 个 dsh 插件（2026-12-17，[PLUGIN-AUDIT.md](audit/PLUGIN-AUDIT.md) 第一部分）：9 个到合流，41 个不在模型内（其中编排者 13）。更早按汇总定理四层审 npm 下载量最高的 26 个时，没有一个到合流一层，14 个不在模型内。
- **checker**：在真实 Cordis 上枚举调用序列，在 16 个插件上找到 50 个最短见证，归并为 15 个插件里的 22 个缺陷，都在真实宿主上得到确认（其中 2 个的后果与预测不同；另有 3 个见证是桩的误报）（[checker/REPORT.md](../checker/REPORT.md)）。给插件作者提了 32 条 issue，截至 2026-12-28 修复或解决 25 条。
- **差分测试**：约 27 万个编排脚本，在真实 Cordis 上记录事件、在抽取出的 `step` 上重放，只在两处设计差别上分歧（[difftest/](../difftest/)）。
- **其他**：Cordis 式实现的 TLA+ 有界模型（[tla/](../tla/)）；向上游提了 [cordiverse/cordis#358](https://github.com/cordiverse/cordis/issues/358)，2026-12-29 由声明式的 `provide` 修复（[#503](https://github.com/cordiverse/cordis/pull/503)，尚未发布）。

## 5. 怎么读这个仓库

| 想看 | 入口 |
|---|---|
| 演算本身 | [RULES.md](calculus/RULES.md)、`theories/Calculus.v` |
| 四层汇总定理 | `theories/Summary.v` |
| 每条定理在哪个文件 | [README.md](../README.md) 的"Layout"与"Metatheory map"两张表 |
| 设计取舍、与论文和 Cordis 的差别 | [DESIGN.md](calculus/DESIGN.md) |
| 原来四条之外的大性质 | [PROPERTIES.md](properties/PROPERTIES.md)、[LOCALITY.md](properties/LOCALITY.md)、[INTEGRITY.md](properties/INTEGRITY.md) |
| 扩展 | [EXTENSIONS.md](extensions/EXTENSIONS.md)、[errors/](../errors/)、[keys/](../keys/) |
| 前提与反例 | [LEDGER.md](LEDGER.md) |
| 文献对照 | [docs/research/README.md](research/README.md) |

除 README 外，设计文档与笔记基本是中文的。

## 6. 还开放的问题

- **对实现的精化。** 证明 Cordis（或"适配层加 Cordis 控制层"）精化演算，是第 8 条路线，冻结。研究者最可能先问的就是这一条。
- **一般性。** 这是"带可撤销效应的动态组件"的一般理论，还是 Cordis 的模型？与 OSGi、Erlang 监督树、Kubernetes 的 reconcile 循环、systemd 的单元依赖、VS Code 扩展宿主的对照散在 docs/research/ 里，没有收拢成一个结论。
- **统一的陈述。** `Unified.unified_clauses` 把大部分性质收成一条定理，每个条款只带自己的前提（[LEDGER.md](LEDGER.md) 第 6 节末）；前提不来自整张表的几条还在外面：耐心调度的 L4 与 Fresh、`LiveLoc` 的局部活性、`RecoveryLoc` 的局部恢复。
- **文献里有、这里还没有的。** 原子升级、可串行化视图的串行执行形式、全抽象的另一半、机密性（[docs/research/literature-properties.md](research/literature-properties.md)）。
- **定量。** 按 fiber 的步数界已有（`ReachFiber.v`，V(n) ≤ 1 + Σ_{m≺n} S(m) 同论文），每个 target 变化至多付一个加载周期 3Kb+4；时间与重启次数没有单独的界。
