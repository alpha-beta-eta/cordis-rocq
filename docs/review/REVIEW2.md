# 形式化审查，第二轮

2026-12-16，针对提交 `dde98c0`。范围是第一轮（[REVIEW.md](REVIEW.md)，2026-12-02，提交 `0847a9a`）以后新增或改动的定理：
`theories/`、`theories/Ext/`、`theories/Services/`、`errors/`、`keys/` 下 133 个 `.v` 文件，约 4.3 万行。
问题与第一轮相同：不问能不能编译，而问每条定理的陈述是不是文档说的那样，前提有没有让它比文档说的弱，有没有空真，结论是否平凡。

方法也与第一轮相同：用 `coqc` 在临时文件里 `About`、`Print Assumptions` 每条主定理，对照 README、ROUTES、LEDGER、PROMISES、CONTRACT、
DIGEST、LOCALITY、PROPERTIES 等文档的每一处描述；对可疑的前提写小证明，或者算一次具体执行。**[已验]** 表示用 coqc 检查过，
**[推断]** 表示读代码得出、没有机械检查。严重程度沿用第一轮的四档：**错误**（含空真）、**夸大**、**前提偏强**、**文档不一致**。

按主题分五组审查，各组的详细报告在 [review2/](review2/) 下，检查用的 `.v` 文件在 [review2/checks/](review2/checks/) 下
（在仓库根目录用 `coqc -Q theories Cordis <文件>` 复现；errors/ 下的另加 `-Q errors/theories CordisErr`，keys/ 下再加
`-Q keys/theories CordisKeys`）。`Unified.v` 一节由汇总者自己审。本轮没有改动任何 `.v` 文件和文档，只列提议，由作者决定。

## 总结

**没有一条主定理空真，也没有前提互相矛盾。** 第一轮 N1 那样的问题这一轮没有出现。N1、N2 的修正经核对确实有效：
`Ext/NestedEx.v` 的 `ex_complete` 把 `nested_complete` 用到一个深度 2、两步对账的真实执行上，全部前提由实例给出（X7 节）。
`Contract` 本身也非空（U2）。所有主定理的 `Print Assumptions` 都是 Closed。

问题集中在三类：

1. **文档把论证写成了定理。** 最重的几条都属于这一类：`GlitchCut` 没有构造出串行次序（G3）；`emit_exact` 只是关于标签列表的陈述，发出本身可能卡住（G1）；
   P2s 的"已提交的快照"只对版本号成立，在值上不成立（G2）；Live-loc 第 3 层把 U 与外部之间的边全部排除了（I3）；
   `Reconfigure.v` 的"世界"不在陈述里（X1）；"L1 的范围是紧的"（R1）。
2. **打包的前提把对整个服务、整张表的要求带进了本来不需要它的结论。** 涉及 `Unified.Contract`（U1）、F 的全局秩与完整提供（I1）、
   C-loc 服务状态部分的服务前提（I5）、L3 数值界里的全局秩上界（R2）、迁移的 `HμA`（S6）。
3. **结论平凡，或者缺非空的实例。** 平凡的有 FIFO 就是计数器单调（G4）、P2c 就是 `wf_view`（G5）。缺实例的有：`SubstCounter` 合流那一半空真，
   `confluence_back` 在仓库里没有不空真的实例（S1）；keys 的 `*Live.v` 没有任何实例（X 组"Live 版本"一段）。

另有一条构建状态问题：工作区里 errors/、keys/ 的 `.vo` 早于核心最近的改动，加载时报 "inconsistent assumptions"（X8）。
对当前核心重编后全部通过（本轮已在工作区重编）。

## 1. `Unified.v`

### U1. `Contract` 用同一个 G 要两档服务规格：前提偏强 [已验]

- 文档：LEDGER.md 第 6 节末"统一陈述把这张表收成一条定理：前提只有一个 `Contract`"；README 第 146、233 行。
- 实际：`Contract` 要 `Revertible Σ G`、`ConfHyps Σ G`，G 是同一个。这两档都只是对服务的要求，与组件表无关，而
  `Services/Tiers.v` 自己写着"两档互不蕴含"。所以只满足一档的服务上，不论组件表是什么，`Contract` 都不成立，统一定理
  一条结论也给不出，包括 LEDGER 第 6 节表里不要任何前提的安全性、L1、无毛刺和可替换性。
- 证据：`checks/unified/StoreVacuous.v`。变量存储上 `~ Unified.Contract VS prog G Kb rank Rb` 对任何 `C`、`prog`、`G` 成立，
  空表也一样；而空表满足恢复档（`Revertible` 加 `Covers`）。
- 提议：把 `unified` 改成每个条款带自己的前提（安全无前提；活性、L1、L4、Fresh 要 `Obligations`；恢复要 `Revertible G1` 加
  `Covers G1`；合流要 `ConfHyps G2` 加 `Covers G2`、`Obligations`、`TotalProv`；隔离只要秩与 U 上的 `TotalProv`），
  `Contract` 留作推论。至少应在 LEDGER 写明：只满足一档的服务不在统一陈述之内。

### U2. `Contract` 与 `OneInput` 都可以满足：无问题 [已验]

`checks/unified/UnifiedEx.v` 给出 Registry 上的两组件表（提供者提供键 0；依赖者依赖键 0、注册一个名字、私有地提供键 1），证明它满足
`Contract`（G 取 `Tiers.reg_tier`），并且这张表从 `init` 跑九步以后两个 fiber 都是 Active；在这个状态上，处置提供者满足 `OneInput`。
两条引理都是 Closed。所以 `unified` 的前提不空，L1、L4、Fresh 的条款在非平凡状态上有内容。

### U3. `Covers` 也把组件和它自己配对：说明 [推断，读定义]

`CoPair` 允许 `c = c'`，条件只是两者的提供集合不相交，而不提供任何键的组件与自己总是不相交。所以不提供键的组件做的每个操作，都要与
它自己的操作在 G 里相关；比如在 `reg_tier` 下，一个注册名字却不提供键的组件违反 `Covers`。这是对的（同一组件的两个实例可以并存），
U2 的依赖者因此私有地提供了键 1。建议在 CONTRACT.md 写明这一点，插件作者很容易在这里卡住。

另外 README 第 233 行说统一陈述含 P2s，其实只收了事务粒度的 `episode_serial`，见 G7。

## 2. 全部发现

详细的论证、文档原话（带行号）与证据在各组报告里。

| 编号 | 位置 | 严重程度 | 一句话 |
|---|---|---|---|
| S1 | `Examples/SubstCounter.bare_conclusions` | **错误（空真）**，已改 | 合流那一半的前提 `ConfHyps Counters Gs` 对任何 `Gs` 为假；`confluence_back` 没有不空真的实例 |
| G1 | `Events.emit_exact` | 夸大，已改 | "每条登记恰好收到一次"只对标签列表成立；反应者被处置后仍是 Active，发出在可达状态卡住 |
| G2 | `GlitchSerial.episode_serial` | 夸大，文档已改 | "已提交的快照"只对 pid 成立，值上可以读到后来失败的 fiber 的未提交写 |
| G3 | `GlitchCut.v` | 夸大，文档已改 | 串行次序、"episode 看到前缀"没有定义也没有定理，只有逐个输入的切换引理 |
| I3 | `LiveLoc` 第 3 层 | 夸大，文档已改 | 前提合起来排除了 U 与外部之间的一切依赖边和 spawn 边，U 是孤立子系统 |
| X1 | `errors/Reconfigure.v` | 夸大，文档已改 | `chg`、`rep` 是自由参数，与世界、回答无关；另要两边 `NoFailed` |
| S2 | `Subst.subst_midrun` | 夸大，文档已改 | 对 R、O 没有观察性条件；取全关系时公共键上两边状态可以不同 |
| R1 | DIGEST、LOCALITY 论 L5 | 夸大，文档已改 | 只证了实际波及集里原本 Active 的 fiber 必动，且只对重启；L1 的静态波及集不紧 |
| R2 | `ReachCost.reach_L3_bound` | 夸大，文档已改 | 界随整张表的秩上界增长（每高一层平方一次），不是"与其余部分无关" |
| U1 | `Unified.Contract` | 前提偏强，已改（拆开前提） | 同一个 G 要两档规格；只满足一档的服务上统一定理什么也不说 |
| I1 | `FailAbsent.v` | 前提偏强，已改（局部版本 `FailLoc.v`） | 要整张表有秩、每个 Active fiber 都完整提供；一个无关插件违规，F 就用不上 |
| I5 | `ClosureProj` 服务状态部分 | 前提偏强，已改（见第 4 节） | `UniformInv`、`TokIrr` 对全部操作量化，U 外才用的服务也要满足 |
| I7 | `Summary.summary_clean` | 前提偏强，已改（`summary_clean0`） | 结论只需可达、静止与秩，`ConfHyps` 等多余；PROMISES 的对照不对 |
| X3 | keys 的组合 `*Live` | 前提偏强，文档已改 | 秩仍按原始名字算，K3 的限制原样存在，文档未写明 |
| S6 | `Migrate` 的 `HμA` | 前提偏强（轻），文档已改 | 对服务的每个操作都要求，不只在途代码用到的 |
| G4 | `EventsOrder.emit_fifo` | 夸大（结论平凡），文档已改 | "先进先出"就是计数器单调 |
| G5 | `Glitch` P2c | 夸大（轻），文档已改 | 闭包不起作用，P2c 就是 `wf_view` |
| S3 | `SubstSkip.TraceR` | 夸大，文档已改 | 丢掉的是全部 `L-Step`、`L-Undo`，不只是被跳过的 |
| S4 | `Ext/Reload.upgrade_rollback` | 夸大（轻），文档已改 | 被拒绝的升级在编译期就丢掉了，没有"尝试再回滚" |
| I2 | PROMISES:72 | 夸大，文档已改 | F 只比较是否 Active，不比较绑定与服务状态 |
| I4 | `LiveLoc` 第 1、2 层 | 文档不一致，文档已改 | 第 1 层只说有限、没有界；第 2 层要 `Pacc` |
| I6 | `RecoveryLoc.summary_recovery_loc` | 文档不一致，文档已改 | 要求 n 终态仍在，不含已移除 |
| I8 | checker/link README | 文档不一致，文档已改 | "27 个增量通过"实际只查了秩与冲突 |
| I9 | OpenWorld、LOCALITY | 文档不一致（轻），文档已改 | 根的冲突插入是构造不出，不是被 `NoFailed` 排除 |
| I10 | `Locality.v` 头注释 | 文档不一致（轻），文档已改 | 仍说绑定要靠 `static_assembly` |
| I11 | PROMISES:20 | 夸大（轻），文档已改 | 引的是静态预测的引理，搬到状态上要落定、无失败、全局秩 |
| R3 | `ReachFiber` | 文档不一致，文档已改 | 要求 fiber 在执行开始时已分配，README 写成对所有 fiber |
| R4 | `ReachRank` 等 | 文档不一致，文档已改 | 漏写"组件体不 spawn" |
| R5 | LOCALITY:149 | 夸大 [推断]，文档已改 | `twice_rank` 同时违反两条前提，不能说明各自必要 |
| R6 | LOCALITY:155 | 无问题，已补进 `ReachPatient.v` | "两个反例都不耐心"成立 |
| G6 | PROPERTIES:254 | 文档不一致（轻），已补进 `GlitchFresh.v` | "ReachTwice 是 Fresh 的反例"成立但未写成定理 |
| G7 | README:233 | 文档不一致（轻），文档已改 | 统一陈述只含事务粒度的 P2s |
| S5 | LEDGER、PROMISES、DIGEST | 文档不一致，文档已改 | "数据只经更新写入"是建模选择，不是执行条件 |
| X2 | `Ext/GHygiene.v`、EDSL.md | 文档不一致，文档已改 | `GuardsOwn` 不是任何汇总定理的前提 |
| X4 | keys/README | 文档不一致，文档已改 | 文件表漏五行，一处引用指错 |
| X5 | `Ext/Each.v` | 夸大（轻），文档已改 | 按组件认成员，`h` 不单射时两实例共用一个子 fiber |
| X6 | `Services/ContribGuard.v` 注释 | 夸大（注释），文档已改 | 坏节点的刻画只证了一个方向 |
| X7 | `Ext/Nested.v` | 无问题，已加注释 | N1、N2 已修好；`gprovs` 被迫为空，参数多余 |
| X8 | errors/、keys/ 的 `.vo` | 构建状态 | 早于核心的改动；重编后全部通过 |
| U2 | `Unified.Contract` | 无问题 | 前提非空，有具体实例 |
| U3 | `Covers` | 说明，文档已改 | 组件与自己配对，不提供键的组件操作受限 |

各组报告：[Reach 系列](review2/reach.md)（R）、[隔离、单调性与恢复](review2/iso.md)（I）、
[无毛刺、反应与事件](review2/glitch.md)（G）、[可替换性、迁移与重载](review2/subst.md)（S）、
[errors/、keys/、Ext、Services](review2/ext.md)（X）。每份报告末尾列了逐条核对过、没有问题的定理；X 组还列了没有看的文件
（errors/ 里改动过的旧文件、Ext 与 Services 里的小改动、keys 的部分前提），那些留待下一轮。

## 3. 建议的处理顺序

1. **S1**：唯一的空真。换一个满足 `ConfHyps` 的服务（例如监听器服务）重做 `SubstCounter` 的合流一半，让 `confluence_back` 有一个不空真的实例；
   同时补一条 `~ ConfHyps Counters Gs`。
2. **G1**：这是唯一可能牵涉演算本身的一条。`deliver` 只查 `is_active`，没查 `disposed`，这是建模疏漏。改 `deliver`，再补一条"发出能走完"的定理；
   或者至少把文档改成对标签列表的陈述。
3. **G3、G2、I3、X1、R1、R2**：改文档，把它们写成定理实际说的内容；G3 的串行次序如果要保留成结论，需要另证。
4. **U1、I1、I5、I7**：把打包的前提拆开，或在文档写明适用范围。U1 的拆法见 U1 节。
5. 其余的文档不一致一次改完；R6、G6 两个已验的引理可以直接补进仓库。
6. 构建：每次改核心以后重跑 `errors/build.sh`、`keys/build.sh`（X8）。

## 4. 已改（2026-12-16）

- **S1。** `Counters` 去掉了从未用过的 `Put`，`Incr` 的输出改为常量，于是两次增量连同输出都可交换，服务满足合流档：
  `counters_confhyps : ConfHyps Counters GI`（`GI` 关联两次增量、两次读取）。`bare_instance` 给出一张具体的表
  （`CP` 提供公共键，`CT` 是带计数的插件，`CW` 是另一个写者，操作全是增量），证明它满足 `bare_conclusions` 的全部前提；
  `bare_runs` 算出换行以后的表确实运行，公共键上两次增量都落下，值为 2。`confluence_back` 因此有了一个不空真的实例。
  `checks/subst/B_counter_confhyps.v` 现在编译不过（`Put` 已不存在），这是预期的。
- **G1。** `deliver` 与 `Events.Active` 都改为要求 fiber 没有被处置，与 `O-React` 的守卫一致；`emit_exact`、`emit_only_active` 的
  "Active"随之指"Active 且未处置"。新定理 `emit_runs`：在 `EInv` 下，若这次发出的每个处理器编号都有对应的处理器，且处理器组件不提供键，
  则 `EmitStep` 存在，整次发出走完。编号有效随后也从组件推出了：不变式 `OpSrc`（累加器里的操作项都来自所在 fiber 的组件体，
  记录写明是哪个操作）由每一步保持（`osrc_step`），`emit_runs_reachable` 在可达状态上只要求组件条件（`HandlersNamed`、处理器不提供键、
  provide 时登记表为空），`Examples/EmitInFlight.v` 的 `emit_always_runs` 是前提成立的实例。`checks/glitch/G3.v` 现在编译不过（已处置的反应者不再出现在 `emit_labels` 里），这是预期的。
- 两处改动都只影响 `Examples/SubstCounter.v`、`Events.v`、`EventsSurv.v`（一行证明）及其下游；核心、errors/、keys/ 全部重编通过，
  相关定理都是 Closed。
- **其余文档发现（2026-12-16）。** R1–R5、I1–I11、G2–G7、S2–S6、X1–X6、U1、U3 都按"定理实际说的内容"改了文档与 `.v` 头注释：
  - 夸大的改成定理的陈述（R1 L5 只对实际波及集、R2 数值界随表的秩上界增长、G2 版本层面而非值、G3 串行次序是论证、I3 第 3 层排除跨边、
    X1 `chg`/`rep` 是任意参数而与世界的联系是建模约定、S2 `subst_midrun` 要观察性关系才谈得上不可区分、S3 `TraceR` 丢掉全部内部步、
    S4 被拒绝的升级在编译期丢掉、X5 成员按组件认、X6 只证了一个方向）；
  - 前提偏强的写明适用范围（U1 写进 LEDGER 第 6 节末，I1、I5、I7、S6 写进 LOCALITY、PROMISES，X3 写进 keys/DESIGN 第 7 节）；
  - 不一致的逐处改正（I8 checker/link 的增量检查范围、I10 `Locality.v` 头注释、X2 `GuardsOwn`、X4 keys/README 补五行并改正引用、
    S5 "数据只经更新写入"移到模型边界）；U3 写进 CONTRACT.md 第 2 节；X7 在 `Ext/Nested.v` 加了注释。
  - R6、G6 的引理后来搬进了仓库，见本节末。
  - 改动的 `.v` 文件只动了注释；核心从 `Locality.v` 起、errors/、keys/ 全部重编通过。
- **U1（2026-12-16，拆开前提）。** `Unified.unified_clauses` 让每个条款只带它的证明用到的前提：安全性、无毛刺、可替换性与迁移、
  故障隔离不要前提（隔离对集合的秩与 `TotalProv` 写进条款，即 `ClosureLoc` 的局部前提）；L1、L4、Fresh 要 `Ranked`（有界与秩）；
  活性要 `Obligations`；恢复要 `RecTier G1`；合流要 `ConfTier G2`，`G1`、`G2` 分别选。原 `GlitchP` 里的 Fresh 拆成 `FreshP`。
  `Contract` 保留，`unified` 改为由 `unified_clauses` 推出的推论（隔离取全局形式 `IsolationG`）；`unified_reload` 只要 `ConfTier`。
  `Examples/UnifiedStore.v` 是只满足恢复档的实例：变量存储上两个写者在同一个键上相遇，`store_clauses` 给出除合流外的全部条款，
  `store_no_contract` 说明旧前提在这里不成立。`checks/unified/` 的两个文件照旧编译通过。全部 Closed。
- **I7（2026-12-16）。** `Summary.summary_clean0`：插入过的组件都又处置掉时，静止的终态里一个 fiber、一个绑定都不剩，前提只有有上界的秩，
  不要服务规格、`Covers`、`Bounded`、`TotalProv`，也不要求无失败。原来借用合流不变式 `PInv` 的两处换成了无条件的不变式：
  spawn 所有权从 `tinv_step` 里拆成 `Termination.so_step`（不要 `Bounded`）；根的保持与根账本只靠良构与 spawn 所有权
  （`SpawnConf.rk_step_ws`、`Dynamic.ledger_life_w`、`ledger_orch_w`，原引理改为它们的推论）；父的名字小于子（`Summary.ParLt`）由每一步保持。
  `Unified` 里这一条从 `ConfluenceP` 拆出来，成为只要 `RankB` 的条款 `CleanP`。PROMISES 第 29 行改为引 `summary_clean0`，A′ 类的对照在第 27 行。
- **I1（2026-12-16）。** `theories/FailLoc.v`：F 的全部结论对一个对提供者封闭的组件集 U 陈述，前提只对 U 要求（U 内的秩与上界、
  U 的 fiber 落定且提供它声明的键，后者由 U 上的 `TotalProv` 在可达状态上给出，`failok_run`）。U 的 fiber 可以失败，U 外不要求任何东西。
  全局版本是 U 取全体的特例（`failok_global`）。`Examples/FailLocEx.v` 用 `checks/iso/F1.v` 的表：`CInv0` 不成立、全局秩不存在，
  取 U 为无辜组件时 `fail_absent_loc` 给出它与不装失败组件的执行活跃与否一致（`innocent_agrees`）。全部 Closed。
- **I5（2026-12-16）。** `ClosureProj` 的 `WellBehaved`、`UniformInv`、`TokIrr` 只对 U 的组件体里出现的操作要求（`OpU`）。
  核心合流证明（`StateInv` 到 `ProjEpisode`、`ReactConf`）的这三条前提改为只对某个组件体里出现的操作（`Recovery.OpUsed`）：
  `ServiceSeq` 的重放引理带一个操作谓词（`_on` 版本，旧名字保留为全体操作的特例），挂起列表、fiber 的块里的操作来自组件体
  （`StateInv.pend_used`、`StateConf.blocks_used`），轨迹停在组件体内（`Episode.tr_sub`）。原来对全体操作给出前提的调用处
  用 `wb_all`、`ui_all`、`ti_all` 转换，结论不变。全部 Closed。
- **R6、G6（2026-12-16）。** 检查文件里的三条引理搬进仓库：`ReachPatient.v` 末尾的 `twice_not_patient`、`twice_rank_not_patient`（由 `reach_L4_patient` 推出 `ReachSpawn.v` 的两个反例都不耐心），`GlitchFresh.v` 末尾的 `twice_not_fresh`（`ReachTwice.v` 的坏调度里 D 开始时视图不新鲜）。LOCALITY 第 3.2 节、PROPERTIES 第 254 行改为引用它们。全部 Closed。
