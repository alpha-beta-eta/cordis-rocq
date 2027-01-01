# 前提账本

本文把各条定理用到的前提列在一处：每条前提是什么、由谁负责、怎样检查、哪些性质用到它、去掉以后有什么反例。状态截至 2026-12-15。

它是三个入口文档共用的底账：

- [PROMISES.md](PROMISES.md)（给用户）：每条承诺的"限定"一栏，指向这里的前提；
- [CONTRACT.md](CONTRACT.md)（给插件作者）：契约左边的"义务"，就是这里归在插件作者名下的那几行；
- [DIGEST.md](DIGEST.md)（给研究者）：每条想法"边界在哪里"，就是这里的"去掉以后"一栏。

同一条前提，对三类读者是三种东西。以 `Covers` 为例：对用户，它说明保证在什么时候失效；对作者，它说明要和别人协调什么；对研究者，它说明这条前提为什么去不掉。

## 1. 服务一侧

服务作者对自己的服务负责。贡献模型与操作库（[CONTRIB.md](extensions/CONTRIB.md)、[OPLIB.md](extensions/OPLIB.md)）里的服务，这些前提按构造成立。

| 前提 | 一句话 | 检查方式 | 用到它的性质 | 去掉以后 |
|---|---|---|---|---|
| `WellBehaved`（`Service.v`） | 每个操作给出的逆，把状态恢复到操作之前（按 ≃） | 对每个服务证一次；贡献服务已证（`Contrib.contrib_well_behaved`）；汇总定理只对组件体里出现的操作要求（`OpUsed`，`RevertibleU`、`ConfHypsU`） | 恢复、合流 | 按回调注销监听器时，逆不精确（`EventBus.on_by_callback_not_witnessed`） |
| `RevertIndep`（`Service.v`） | `G` 相关的两个操作，在不同令牌下撤销互不干扰 | 同上 | 恢复（`Revertible G` 的第二半） | — |
| `ConfHyps`（`Compose.v`） | 合流一档的服务规格：操作与撤销的交换性等 | 同上；各服务分开证，对服务的和封闭（只对组件体里出现的操作也封闭，`ComposeU.sum_hyps_u`）；汇总定理用的是只对组件体里出现的操作的 `ConfHypsU`（`confhyps_u` 由 `ConfHyps` 推出） | 合流、重启不留痕迹、重载（能卸干净另有不要它的 `summary_clean0`） | — |
| 逻辑原子（[DESIGN.md](calculus/DESIGN.md) D6） | 每个操作对抽象状态的修改集中在一个同步片段里，期间不调用会重入的回调 | `checker/linear.mjs` 测试；EDSL 与 `prepare/commit` 按构造 | 演算的全部定理要适用于真实代码，都要它（这是建模前提，不在 Rocq 里） | 先读、`await`、再按旧值写回会丢失更新（`checker/linear.mjs` 的对照组） |

## 2. 插件一侧

插件作者对自己的组件负责。其中秩和 `Covers` 本质上是对整张组件表说的，作者一个人检查不了，要在链接期检查。

| 前提 | 一句话 | 局部可查？ | 检查方式 | 用到它的性质 | 去掉以后 |
|---|---|---|---|---|---|
| `Bounded`（`Termination.v`） | 启动程序没有无界循环 | 是 | EDSL 按构造（没有一般递归）；审计项 L1 | 步数的数值界（`ReachCost.reach_L3_bound`、`ReachFiber.fiber_bound`）；局部活性（`LiveLoc`，只对 U）。终止（含回卷终止 `Ext/RewindTerm`）、L1、L4、合流与"静止即落定"都不要它（`TermWF.termination_wf`） | 生命周期步仍然终止（程序是归纳定义的，每条路径有限），只是没有统一的步数上界 |
| 秩（`Obligations`：沿 `Above` 递增、有上界） | 依赖与 spawn 的关系没有环 | 否，链接期 | EDSL 链接期检查；装插件时由 `checker/link/` 检查，开放世界下只对新加入的部分增量检查（`OpenWorld.link_checked`）；审计项 L2 | 终止、合流、L4、L3 的数值界；秩的上界只有终止要（合流只要 `RankInc`），"静止即落定"只要 `Above` 良基（`summary_settled`） | 组件 inject 只有自己的后代才会提供的服务时，永远停在 PENDING，不报错（DESIGN.md 2.1 节 c） |
| `TotalProv`（`Summary.v`） | 每条走到 `Done` 的路径，都提供组件声明的每个键 | 是 | `ProvCheck.v` 把它化成逐组件的检查（`provok_total`）；EDSL 编译期枚举路径；审计项 C1 | 故障隔离（`Unified` 的隔离条款、C-loc 在可达状态上的 `closure_agree_run`）、`Structured` 的归因链（经 `ActiveBinds`）。合流已不要（12-21）：服务满足合流规格时各层都去掉了（`StateConf.confluence_no_total`、`SpawnConf.spawn_confluence`、`Dynamic.dynamic_agree`、`Summary.summary_confluence`）；只看控制层、不带服务规格时必需（`ConfNoTotal.control_confluence_needs_total`，反例的服务违反令牌无关）。自带副本的平行层（反应层、可选依赖、errors/、keys/）也去掉了（REVIEW4 retry total3），只有其中的控制层结果仍要（errors 的 `Classify.vcontrol_confluence`、`FailConf.cinv_vreach`，keys 的 `ScopedConf.kcontrol_confluence` 等、`KeysOptionalConf`） | 插件自己造成 `EConflict`、`EUnresolved`（`ProvCheck.checked_no_self_fail` 排除的情形） |
| `Covers G`（`Summary.v`） | 程序可能相遇的每一对操作（`CoPair`）都在 `G` 里 | 否，链接期 | 只对同一个键上的操作对检查（`checker/link/`，服务的 `G` 写在规格文件里）；EDSL 取 `G` 为全关系，按构造成立；审计项 R3 | 恢复、合流 | 启动时实时读别人的贡献，两种调度的终态不同（`Examples/LiveReadSchedules.v`，`contribution_and_live_read_are_not_covered`）。有策略时可以拆开：服务对开放的操作查一次，组件各自守规（`PolicyMeet.policy_covers`，[INTEGRITY.md](properties/INTEGRITY.md) 第 4 节） |
| 只访问声明的键（差异 m） | 不用 `ctx.get` 绕过 inject | 是 | 演算里按构造；`checker/scan.mjs` 静态扫描（与审计在 24/26 个插件上一致）；EDSL 按构造；审计项 S1 | 全部（越界的插件不在模型内） | dsh 非测试代码中有 514 处（dsh `9e7a095` 即 0.3.0-rc.4；计 `.ts/.tsx/.js/.mjs/.cjs`，去掉 `test/`、`tests/`、`__tests__/` 与 `*.test.*`、`*.spec.*`） |
| 提供的键静态声明 | 运行时 provide 的键落在声明的提供集合内 | 是 | EDSL 按构造；审计项 S2 | 全部 | — |
| 不直接 dispose 启动时 spawn 的子 fiber（`SLInv`，`Dynamic.v`） | 要单独回收的子 fiber，放进事件处理器里创建 | 是 | 审计项 C4 | 合流 | 一次执行里父 fiber 保留原生命期，另一次里重新 spawn，终态不同（DESIGN.md 差异 q） |
| 载荷纪律（[EDSL.md](../edsl/EDSL.md) 5.1 节） | 载荷不捕获 `ctx`、不碰 `globalThis`、工厂没有外部效应、`release` 逆 `acquire` | 是 | `edsl/lint.js` | EDSL 插件的全部保证 | 载荷越界，保证就漏了 |

## 3. 宿主一侧

这几条不是插件的义务，而是演算对运行时的要求。真实 Cordis 只满足其中一部分；下表各条两个 Cordis（dsh 的与上游）现状相同。

| 前提 | 演算的要求 | Cordis 现状 | 弥补方式 |
|---|---|---|---|
| 提供冲突在插入时拒绝（差异 c） | `O-Insert` 拒绝与在场 fiber 提供集合相交的组件 | 运行时 provide 才抛错；上游 `2fa9086`（#503，尚未发布）起按声明在加载前检查，撞名的等待而不是被拒绝 | 链接期对整张表检查提供集合两两不相交（`checker/link/`，在 dsh 的真实插件里查出 `dsh-remote` 与 `ds-harness-remote` 都提供 `dshRemote`）；keys/ 让冲突变成值 |
| 单个 fiber 内串行按 LIFO 撤销（差异 e） | 逐项撤销 | `Promise.all` 并发，按登记的逆序启动 | EDSL 适配层自己维护撤销栈（difftest 中差异 e 的分歧降为 0）；或要求同一 fiber 的逆两两可交换 |
| 每条控制规则在一个同步片段内完成（D6） | 规则是原子步 | 沿用 Cordis，未证明 | TLA+ 给出拆开时的 TOCTOU 反例（[tla/](../tla/)） |
| 守卫 `held`（差异 g） | 还有依赖者时不撤销任何一项 | 一致；单独撤销效应的路径原有漏洞（上游 #305），两边都已修（上游 #353，dsh `c5b1a79`） | 不需要 |

## 4. 执行条件

这些不是谁的义务，而是某些定理只对一部分执行成立。对外说这些定理时，条件必须一起说。

| 条件 | 含义 | 哪些定理要它 | 去掉以后 |
|---|---|---|---|
| 终态无失败（`NoFailed`） | 两个静止的终态里都没有失败的 fiber | 核心的合流、重启不留痕迹（能卸干净的 `summary_clean0` 允许失败） | errors/ 的版本去掉了它（`vdynamic_agree`、`vrestart_invisible`），失败也在改名下一致 |
| 起点落定、单个输入 | 在落定状态上施加一个输入 | L1（`reach_L1`）、L4（`reach_L4`）、Fresh | L1 有多输入和起点未落定的版本（`reach_L1_multi`、`reach_L1_unsettled`）；L4 多输入时不成立（`ReachTwice.two_inputs`），起点落定也不能只要求波及集内（`ReachTwiceLocal.twice_local`） |
| 无 spawn | 组件体里没有 `spawn` | L4（`reach_L4`）、按秩调度的 L4 | 有 spawn 时单输入的 L4 也不成立（`ReachSpawn.twice`），按秩调度也不成立（`twice_rank`）；单输入时可换成安全的执行（`reach_L4_safe`） |
| 安全的执行（`SafeRun`） | 加载失败的 fiber 不持有 spawn 项（没有加载失败即可，`NoFailRun`） | 含 spawn、单输入的 L4（`reach_L4_safe`、`reach_L4_react_safe`）与 Fresh（`fresh_begin_safe`、`fresh_done_safe`） | `ReachSpawn.twice` 的执行不安全（`twice_unsafe`） |
| 耐心的调度（`Patient`） | 只在没有别的生命周期步可走时才 `L-Begin` | 含 spawn 的 L4（`reach_L4_patient`）、含 spawn 的 Fresh | 真实 Cordis 不耐心，两个反例都复现了；EDSL 的 rt.js 默认耐心，适配层有可选的闸门（[EDSL.md](../edsl/EDSL.md) 第 16 节） |
| 按秩调度（`RankOK`） | 秩更低的 fiber 都不能 `L-Leave` 时，才开始秩更高的（它们仍可加载、卸载、撤销） | 多输入、无 spawn 的 L4（`reach_L4_rank`，起点可以有 spawn 项） | `ReachTwice` 的坏调度正是违反它；按秩调度时无 spawn 也不能去（`ReachRankSpawn.rank_spawn_twice`） |
| 对 U 公平（`FairU`） | U 有动作可走时，U 的某个 fiber 之后会走 | 局部活性第 3 层（`LiveLoc.eventually_settled`） | U 外的 fiber 可以一直占住调度（第 3 层的封闭条件已排除 U 外的依赖者） |
| 依赖闭的组件集 U | U 对提供者封闭，C-loc 的服务状态部分还要求 `Foot(U) ⊆ U` | 故障隔离（`ClosureLoc`、`ClosureProj`、`RecoveryLoc`、`LiveLoc`） | U 外的插件成功或失败，会在 U 的键上留下不同的操作（[LOCALITY.md](properties/LOCALITY.md) 第 4 节） |

模型边界不是执行条件：重载模型（`Ext/Reload.v`）把数据并进组件名，改数据的输入只有更新与升级，都编译成处置加插入，所以模型里每个执行都"数据只经更新写入"。写了不重启不在模型内；它的后果另用两张表的拼接演示（`Examples/WriteNoRestart.write_no_restart`，终态取决于重启时机）。

## 5. 扩展各自的前提

| 扩展 | 多出的前提 | 说明 |
|---|---|---|
| 可替换性（`Subst.v`） | 两张表逐行相关（`CompR`、`ProgR`）：形状相同，对应操作相关（关系在公共键上是观察等价时，`rel_indist` 给出不可区分） | `SubstSkip.v` 放宽到一侧多做私有操作；换掉一行以后，新行只需自己的几项检查（`SubstSummary.v`） |
| 接纳队列（`errors/Queue.v`） | `HSpawnRoot`：spawn 出的组件不提供可插入组件提供的键 | 是 spawn 的静态义务 |
| 键卫生（keys/） | `kSub` 等，见 [keys/DESIGN.md](../keys/DESIGN.md) 2.5 节 | 保守性定理说明所有键都导出时就是核心 |
| 事件投递（`Events.v`） | 发出建模成一串反应 | 与反应合流定理的连接只到定理 B（`EventsSurv.v`）；顺序只到投递，处理器的开始不保序（`EventsOrder.v`） |
| 重载（`Ext/Reload.v`） | 数据并进组件名 | 见上一节 |
| 迁移（`Migrate.v`） | 按键的迁移 `μ`、`μo`、`μa`，`μ`、`μo` 有左逆，`μa k a` 与 `a` 相关（`HμA`） | 只用于不重启的换版本；重启式的升级不需要 |

## 6. 性质 × 前提

✓ 表示要这条前提，空白表示不要。

每一行给出一条性质的最小前提。前提集合按包含排序，构成一个格；满足一组前提，就得到最小前提包含于其中的全部性质，所以前提越强、性质越多。这些行排不成一条链：恢复（服务可撤销、`Covers`）与活性（有上界的秩）互不包含，合流只用到活性前提里的秩（不要秩有上界），却不包含 `Revertible`。CONTRACT.md 的四档是这个格里从底到顶的一条极大链。服务规格一列只对组件体里出现的操作要求（`OpUsed`）。

| 性质 | 定理 | 服务规格 | `Covers` | `Bounded` | 秩 | `TotalProv` | 终态无失败 | 执行条件 |
|---|---|---|---|---|---|---|---|---|
| 安全 | `summary_wf` | | | | | | | |
| 终止 | `summary_live` 前一半 | | | | ✓，有上界 | | | |
| 静止即落定 | `summary_settled_a`（推论 `summary_settled`、`summary_settled_r`） | | | | `Above` 无环（`Acyclic`；`Above` 良基或无上界的秩都推出它） | | | |
| 恢复精确性 | `summary_recovery`；逐键、插件仍装着时的 `summary_recovery_key` | `RevertibleU` | ✓ | | | | | |
| 合流 | `summary_confluence` | `ConfHypsU` | ✓ | | ✓，无上界 | | ✓ | 两个终态都静止 |
| 能卸干净 | `summary_clean0_a`（推论 `summary_clean0`、`summary_clean0_r`） | | | | `Above` 无环 | | | 插入的都已处置，终态静止 |
| 波及范围 | `reach_L1` | | | | 组件不 spawn 自己，或起点满足 `ParLt`（`Reach.SelfFree`）；起点可达时不要（`Reach.reach_L1_reachable`） | | | 起点落定 |
| 至多重启一次 | `reach_L4` | | | | ✓ | | | 起点落定、单输入、无 spawn；或含 spawn 而执行安全（`reach_L4_safe`） |
| 步数的数值界 | `reach_L3_bound`、`fiber_bound` | | | ✓ | ✓；`fiber_bound` 只要组件不在自己之上（`~ Above c c`） | | | `reach_L3_bound` 起点落定、单输入 |
| 故障隔离 | `closure_agree` 等 | 只对 U | 只对 U | 只对 U，只有局部活性（`LiveLoc`）要 | 只对 U | 只对 U | 只对 U | U 依赖闭 |
| 可替换性 | `step_rel`、`subst_midrun` | | | | | | | 两张表逐行相关 |
| 中途迁移 | `migrate_midrun` | | | | | | | 两张表在迁移的图下逐行相关；迁移有左逆，旧操作在新表示上有对应 |
| 无毛刺 | `glitch_free`、`tvc_reachable`、`episode_serial` | | | | | | | |
| 事件投递 | `emit_exact`、`emit_only_active` | | | | | | | |
| 重载保留状态 | `update_static`、`upgrade_static` | `ConfHypsU` 形式 | ✓ | | ✓，无上界 | | ✓ | （模型边界：数据只能经更新改变） |

统一陈述（`Unified.v`，2026-12-15，12-16 拆开前提）把这张表收成一条定理 `unified_clauses`：每个条款带它的证明用到的前提，不多要。安全性、无毛刺（P2c、P2-tvc、事务粒度的 P2s）、可替换性与迁移、故障隔离不要前提（隔离对集合的秩与完整提供写在条款里）；L1、L4、Fresh 要秩（`Ranked`，12-21 起不再含有界）；终止要有上界的秩（`Obligations`，12-21 起就是秩加上界，`Terminates`）；静止即落定（`SettledP`）与全部卸完后一个 fiber、一个绑定都不剩（`CleanP`）只要 `Above` 无环（`Acyclic`，2026-12-26 起；`Above` 良基 `WfAbove` 与任何秩都推出它），后者允许失败；活性（`Liveness`）是终止与静止即落定的合取；恢复要恢复档 `RecTier G1`（`RevertibleU G1`、`Covers G1`）；合流要合流档 `ConfTier G2 rank`（`ConfHypsU G2`、`Covers G2`、`RankInc rank`，不要有界，也不要秩有上界；12-21 起不要 `TotalProv`），两个关系分别选。两档的服务规格都只对组件体里出现的操作要求。执行条件不是定理的前提，而写进各自的结论条款，例如 L4 与 Fresh 的条款是"单输入、起点可达且落定，并且无 spawn 或执行安全"时如何。事件投递与重载固定了服务或组件名的形状，作为实例单列（`unified_events` 只要 provide 出空登记表，`unified_reload` 只要合流档）。原来的单一前提 `Contract`（同一个 G 要两档）留作推论 `unified`。没有收进来的是前提不来自整张表的几条：耐心调度的 L4 与 Fresh（调度条件）、`LiveLoc` 的局部活性（公平性）、`RecoveryLoc` 的局部恢复（对集合的不变式）。

只满足一档的服务：两档互不蕴含（`Services/Tiers.v`），旧的 `Contract` 对这样的服务、任何组件表都不成立。拆开以后它们得到另一档以外的全部条款。`Examples/UnifiedStore.v` 是变量存储上的实例：两个写者在同一个键上相遇（`Covers` 不空），除合流外的条款都成立（`store_clauses`），`Contract` 不成立（`store_no_contract`）。

## 7. 账本暴露的缺口

- **出错时前提最多。** 合流一档同时要服务规格、秩、`Covers` 和终态无失败（有界、秩的上界与完整提供已不要），而用户最需要保证的正是有插件出错的时候。errors/ 和故障隔离是两条补救的路，都还没有收进汇总定理。
- **两条全局义务没有局部的替代。** 秩和 `Covers` 要知道整张表。开放世界检查（`OpenWorld.v`）把它们变成增量的链接期检查。12-15 有了原型 `checker/link/`，但还要宿主或插件市场在装插件时调用它；真实插件的清单来自 scan 这个 lint，有误报，逐组件的 `ProvOK`、`Bounded`（现在只给步数的数值界与按闭包的活性）也只有 EDSL 插件有结论。
- **宿主一侧的前提只有测试。** 差异 c、e 和"每条规则一个同步片段"，都要靠精化证明才能变成定理（[ROUTES.md](ROUTES.md) 第 8 条，冻结）。
- **执行条件在对外表述里容易丢。** L4 和 Fresh 的条件依赖调度。12-15 核对过真实 Cordis（上游 `2d9c081`、dsh `fcc0ad4`）：既不耐心也不按秩，两个 L4 反例都复现了，能直接用的只有单输入、无 spawn 或执行安全的版本（[LOCALITY.md](properties/LOCALITY.md) 第 3.2 节末）。`Unified.v` 的条款只收了这两种。
