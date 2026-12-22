# 变体清单

本文清点 Rocq 部分"同一条性质换一组前提或换一个扩展、另开一个文件"的情形，逐个说明能不能合并、降为推论或删掉。状态截至 2026-12-21（`0e79b23`）。本文只清点，没有改动任何 `.v` 文件。第 0–4 节是当时的清点与计划，文件名、定理名都按那个提交；此后按计划做的合并与删改见第 5 节。

判断"被覆盖"时只看陈述：甲的结论相同、前提更少，或者前提相同、结论更强，就说乙被甲覆盖。陈述上看得出来的写"覆盖"；需要实例化或补一步才推得出的写"看来覆盖"，并写明还差什么。

## 0. 规模与成因

| 位置 | `.v` 文件数 | 说明 |
|---|---|---|
| `theories/`（含 `Services/`、`Examples/`，不含 `Ext/`） | 129 | 主干 |
| `theories/Ext/` | 34 | 扩展：Optional、Intersect、Rewind、Nested 等 |
| `keys/theories/` | 29 | 作用域键：Scoped、Keys* |
| `errors/theories/` | 31 | 故障与视图：ViewFail、Fail*、Async 等 |
| `docs/review/review{2,3,4}/checks/` | 159 | 评审用的补丁副本，不参与构建（`docs/review/` 后已整个删除，见提交 `7bf8708`） |
| `difftest/`、`viz/`、`iris/` | 11 | 抽取与对照测试，不在本文范围内（`viz/`、`iris/` 后已删除） |

变体多，主要有三个成因：

1. **减弱前提、加强结论都另开新文件。** REVIEW4 的汇总说得很直接："新结果多放在新文件里"（REVIEW4 第 254 行；审查记录已删除，见提交 `7bf8708`）。旧文件随后被新文件 `Require`，旧定理并不会改写成新定理的推论，于是两份陈述并存。
2. **同一定理保留两种前提形式。** L1/L2 一族的每条主定理都有 `Hirr` 版和 `_par` 版（`ReachSelf.v`、`ReachPar.v`）；后者用的是可达状态都满足的 `ParLt`。
3. **每个扩展都把核心性质重证一遍。** Ext、keys、errors 三棵树各自给出 progress、termination、confluence、spawn 等核心性质的扩展版，见第 2 节。

## 1. 主干 `theories/`

### 1.1 Reach 一族（23 个文件）

按性质分组：

| 性质 | 文件 | 变动的轴 |
|---|---|---|
| L1：触及范围外不动 | `Reach`、`ReachMulti`、`ReachReact`、`ReachMR`、`ReachPar`、`ReachSelf` | 运行中允许 {只有生命周期步, 再加输入, 再加反应, 两者都加}；`Hirr` 还是 `ParLt` |
| L2/L3：绑定与度量不动 | `ReachState`、`ReachStateND`、`ReachStateR` | 要不要 `Decl`；有没有反应 |
| L3 的数值界 | `ReachCost`、`ReachFiber` | 整个运行的界；单个纤程的界 |
| L4：每个纤程最多开始一次 | `ReachOnce`、`ReachSafe`、`ReachPatient`、`ReachRank`、`ReachRankAny`、`ReachExists` | 调度类：任意调度且不 spawn，安全运行，耐心调度，按秩，存在式 |
| L5：触及范围收不紧 | `ReachTight`、`ReachTightR` | 有没有反应 |
| 反例 | `ReachTwice`、`ReachTwiceLocal`、`ReachSpawn`、`ReachRankSpawn` | — |

处置：

| 文件 | 建议 | 依据 |
|---|---|---|
| `ReachRank.reach_L4_rank` | **降为推论** | `ReachRankAny.reach_L4_rank_any` 的陈述正好少了 `NS γ`，其余相同（已做：`ReachRankAny` 并入 `ReachRank`，见第 5 节） |
| `ReachTight.reach_L5`、`reach_L5_dispose` | **降为推论** | `ReachTightR` 文件头写明 `reach_L5_react` "even without reactions" 也更强（无反应时 `Grown` 就是相等）。`ReachTight` 的引理仍被 `ReachTightR` 用，文件保留（已做：`ReachTightR` 并入 `ReachTight`，`reach_L5` 即原 `reach_L5_react`） |
| `ReachExists.reach_L4_exists` | **看来覆盖**：可以降为推论，但会丢掉一点信息 | `ReachPatient.reach_L4_exists_spawn` 不要 `Hns`。不过它少了"前一段 `ld` 里没有纤程开始"这一分段信息；要是没有人用那一分段，`ReachExists` 就可以只剩 `run_until` 这类工具引理 |
| `ReachStateND` | **合并进 `ReachState`** | 文件头说三部分里只有第二部分读 `Decl`。`ReachState.reach_L2_L3` 可以把 `Decl` 只放在第二部分上，`SInvN` 成为主不变式 |
| `Reach`、`ReachMulti`、`ReachReact` 的 L1 主定理 | **看来覆盖**：可以都从 `ReachMR` 实例化 | `ReachMR` 的运行同时允许输入和反应，其余几种是它的特例：没有输入时种子取 `Seed`，没有反应时 `Fired` 为空。但要验证，`Fired` 为空时 `ConeR` 是否就是 `ConeN`，有没有多出来的部分。`Reach.v` 定义了 `ConeN`，被 80 处引用，文件本身保留 |
| `Hirr` / `_par` 双形式 | **只留 `_par`** | `ParLt` 在可达状态上都成立（`ReachParAll`）。`Hirr` 版只在从不可达的 `TInvW` 状态出发时才多出一点东西。Reach 文件之外只有一处用 `Hirr` 版：`Unified.v:375` 由秩推出 `Hirr`（`Reach.irr_of_rank`）再用 `reach_L1`，改成从可达性得 `ParLt` 即可。之后 `Hirr` 版可以删掉，`ReachSelf` 并入 `ReachPar` |
| `ReachStateR` | 保留 | 它的 L3 只说"没有反应发生的地方度量不动"，比 `ReachState` 弱，并不覆盖 |
| `ReachCost`、`ReachFiber` | 保留 | 两种不同的界 |
| 四个反例 | 保留，建议移到 `theories/Counterexamples/` | 它们划定边界，不是重复 |

### 1.2 L4 与 Fresh 的平行副本（Glitch 一族的一半）

`GlitchFresh`、`GlitchSafe`、`GlitchPatient` 三个文件分别对应 `ReachOnce`、`ReachSafe`、`ReachPatient`，在同样的调度类下证 Fresh。三份的论证都是同一个模式：

1. 证明在该调度类下，每次 `L-Begin` 时所有 Active 纤程都是当前的（`ActCur`）；
2. 由 `GlitchFresh.fresh_of` 得出 Fresh。

**建议参数化**：写一条通用定理"若运行中每次 `L-Begin` 都发生在 `ActCur` 状态，则 `fresh_begin`/`fresh_done` 成立"，三个调度类各自只提供第 1 步的引理（`ReachOnce` 的两段不变式、`ReachSafe.UInvS`、`ReachPatient.stuck_pinv`）。三个 Glitch 文件就缩成三条推论。

`Glitch`、`GlitchCut`、`GlitchSerial`、`GlitchTVC` 是 P2 的不同子性质（P2c、输入粒度、片段粒度、TVC），不是变体，保留。

### 1.3 Recovery 一族（9 个文件）

这一族是一个三维矩阵：{单个纤程, 一组纤程} × {`Hind` 处处成立（恢复一档）, 只在操作之后成立的 `HRA`+`HUI`（合流一档）} × {全局, 去掉依赖对（Dep）, 按键与组件局部（Loc）}。

| | 全局 | Dep | Loc |
|---|---|---|---|
| 单个，`Hind` | `Recovery` | `RecoveryDep` | `RecoveryLoc` |
| 一组，`Hind` | `RecoveryGroup` | — | `RecoveryGroupLoc`（含 Dep 那样的收窄） |
| 单个，`After` | `RecoveryAfter` | `RecoveryAfterLoc`（`recovery_dep_after`） | `RecoveryAfterLoc`（`recovery_loc_after`） |
| 一组，`After` | `RecoveryAfterGroup` | — | — |

另有 `StateInvLoc`（`After` 列用的按键不变式）、`RecoveryLPU` 与 `Reversible`（因果一致性，另一种证法）、`RecoveryLocPair`（反例）。

处置：

- **陈述之间的覆盖关系**：`CoPairD ⊆ CoPair`，所以 `RecoveryDep` 覆盖 `Recovery` 的主定理；`RecoveryLoc` 的 `HindL` 又只对 `kn` 内、`cn` 参与的对提要求，看来覆盖 `RecoveryDep`（取 `kn` 为全体键时，还要核对 `HindL` 去掉的那些对是否正好就是依赖对）。一组纤程取单元素集，应当退化为单个纤程的版本（看来覆盖，要补一条实例化引理）。
- **建议参数化**：把矩阵收成两条定理（`Hind` 一档、`After` 一档），每条都对"一组纤程 `inN` + 键集 `kn` + 只要 `CoPairD`"陈述，其余格子都是实例。矩阵里空着的两格（一组 + Dep/Loc）也就顺带有了。工作量主要在 `RecoveryGroup` 那种"保持各自次序的交错"不变式与 `RecoveryLoc` 按键局部化的结合上。
- `Recovery.v` 被 619 处引用（`OpUsed`、`CoPair`、`Hind` 等定义都在这里），文件保留，只把主定理改成推论。
- `RecoveryLPU`、`Reversible` 保留：结论是另一种形式（与抹去 `n` 的步后的迹相等），不是重复。
- `RecoveryLocPair` 保留（反例）。

### 1.4 其余主干

| 文件 | 建议 | 依据 |
|---|---|---|
| `Termination.termination` | **降为推论** | `TermWF.termination_wf` 从 `TInvW` 出发，不要 `HK`。`Termination.v` 的度量与 `TInvW` 被大量引用，文件保留（已做：旧终止定理删去，见第 5 节） |
| `ReactSurv.react_survival` | **降为推论** | `ReactActive.react_survival_active` 只假设 `UpA`，结论里含 `Up`；`up_iff` 说明 `Up` 就是 `UpA` 加上没有被 dispose 的成员 |
| `Events.emit_runs_reachable` | 已经降为推论，**删掉旧证明** | `EventsReg.emit_runs_reg` 前提更弱，且已有 `emit_runs_reachable_of` |
| `Compose.sum_hyps` | 已经降为推论，同上 | `ComposeU.sum_hyps_u` 只对用到的操作提要求，且已有 `sum_hyps_u_of` |
| `FailAbsent` / `FailLoc` | 保留两份，但可以让前者从后者推出 | `FailLoc` 只对闭集 `U` 提要求；两者的结论形状不同（前者与无故障状态比较，后者比较两个都有故障的状态），取 `U` 为全体还要补一步 |
| `ClosureLoc` / `LocalityBinds` | 不用动 | `settled_frame_binds` 已经是 `closure_binds` 取补集的推论 |
| `Subst` / `SubstSkip` | **看来覆盖**，优先级低 | `ProgS` 包含了"同形"的情形。但 `Subst.v` 的 `Rel` 被 `Migrate` 等文件用，改动面大 |
| `Confluence` → `StateConf` → `SpawnConf` → `Dynamic` | 保留 | 这是分层的结论（控制状态、服务状态、spawn、动态插入），不是变体。`StateConf.state_confluence` 也许能从 `SpawnConf` 取"不 spawn"推出，但收益不大 |
| `ConfNoTotal`、`LiveLocBound`、`ReactRace`、`ReachTwice*` 等 | 保留 | 反例 |
| `Summary` / `Unified` | 保留两份 | `Summary` 是原来四条性质的打包，`Unified` 是全部性质的统一陈述；两者都只汇总陈述，不重复证明 |

## 2. 扩展：Ext、keys、errors

规模：`theories/Ext` 16.8k 行，`keys/theories` 20.3k 行，`errors/theories` 11.1k 行。

### 2.1 扩展 × 性质矩阵

行是扩展，列是核心性质，格子里是给出该性质的文件。

| | 安全 | 进展 | 终止 | 控制合流 | 状态合流 | spawn 合流 | 动态 | 恢复 | 可替换 | 保守 |
|---|---|---|---|---|---|---|---|---|---|---|
| Optional | `Optional` | `OptProgress` | `OptTermination`（经 `Reselect`） | `OptConfluence`† | `OptState` | `OptSpawn` | `OptDynamic` | `OptRecovery` | `SubstOptional`（及 `SubstOptSub`，内含原 `SubstOptGen`） | `Optional` |
| Intersect | `Intersect` | `IntersectLive` | `IntersectLive`（经 `TermWF`） | — | — | — | — | `Intersect` | — | — |
| Keys | `Scoped`、`ScopedSafety` | `ScopedProgress`（经 `Reselect`） | `ScopedTerm`（经 `Reselect`） | `ScopedConf`†（经 `Reselect`） | 含在 spawn 里 | `ScopedSpawn` | `ScopedDynamic` | — | — | `ScopedCons` |
| Keys 词法秩 | — | `ScopedLexicalSim` | `ScopedLexicalSim` | `ScopedLexicalPaths` | — | `ScopedLexicalPaths` | `ScopedLexicalSim` | — | — | — |
| Keys × Optional | `KeysOptional` | `KeysOptionalLive`（经 `Reselect`） | `KeysOptionalLive`（经 `Reselect`） | `KeysOptionalConf`†（经 `Reselect`） | — | `KeysOptionalSpawn`、`KeysOptionalSpawnB` | `KeysOptionalDynamic` | — | — | `KeysOptionalCons` |
| Keys × Intersect | `KeysIntersect` | `KeysIntersectLive` | `KeysIntersectLive`（经 `ScopedTerm`） | — | — | — | — | — | — | — |
| ViewFail | `ViewFail` | `ViewFail` | `VTermination`（经 `TermWF`） | `Classify`†、`FailConf` | `StateConfF` | `SpawnConfF` | `DynamicF` | — | `SubstVF`、`SubstFailConf` | — |

† 仍要 `Total`；核心与 `OptState` 的状态合流已经不要（`e25e82f`）。四列都另有不要 `Total` 的控制合流（服务假设下）：`OptState.xconfluence_no_total`、`ScopedSpawn.kcontrol_confluence_nt`、`KeysOptionalSpawnB.kocontrol_confluence_nt`、`FailConf.vcontrol_confluence_nt`（后者只从不经反应可达的状态出发）。

另有一类"薄层"文件：把扩展的执行规约到一张核心组件表，直接套用核心定理，代价很低。它们是 `KeysTriple*`、`KeysAsync*`、`OptIntersect`、`OptionalAsync`、`AsyncIntersect`、`Async`、`Queue`、`Resource`、`Superseded`，保留即可。冗余几乎全在 Optional、Keys、Keys × Optional、ViewFail 这四行"重证"的格子里，每格几百到一千多行。

### 2.2 处置

**定理已被覆盖（陈述可见）**

- `OptConfluence.xcontrol_confluence` 被 `OptState.xconfluence_no_total` 覆盖。`OptState.v` 第 655 行原话："The conclusions of [OptConfluence.xcontrol_confluence] and of [xstate_confluence], from [PInvW] and [NoSpawnInv], with no [xTotal]"。前提从 `CInv` 加 `xTotal` 换成 `PInvW ∧ NoSpawnInv`，严格说只在两者都成立的状态（例如可达状态）上可比。文件要保留，`OptState`、`OptSpawn`、`OptDynamic` 都用它的引理；能删的只是主定理。

**看来覆盖**

- `KeysOptionalSpawn`（953 行）看来被 `KeysOptionalSpawnB` 覆盖：后者文件头写 "The hypotheses are those of [KeysOptionalSpawn] without [ONoOpt]"。但两者结论的规范化不同（`onorm` 只管 Inactive 的根，`onormB` 管所有 Inactive 纤程），不变式也不同。`SpawnB` 只从前者取了 `xr`，`KeysTripleConf` 只调用 `kospawn_confluenceB`。做法：把 `xr` 移进 `SpawnB`，补一条"在 `ONoOpt` 下 `onormB` 与 `onorm` 一致"的引理，然后删掉 `KeysOptionalSpawn`。
- `Classify.vcontrol_confluence` 的结论被 `FailConf.vconfluence_failures` 包含，后者不要 `Total`，也不要"失败集合相同"。但后者只对从 `vinit` 可达、没有反应的执行成立，所以不是严格覆盖。另外 `Classify.v` 头注释里的 "layer 2 (to do)" 已经过时（`FailConf` 就是第二层）。

**前提落后于核心，应该跟上**

- 去掉 `Total`：`OptConfluence`、`ScopedConf`、`KeysOptionalConf`、`Classify` 四个控制层文件，照 `OptState.xconfluence_no_total` 的做法给出不要 `Total` 的版本。（已做，见第 5 节。）
- 终止改走 `TermWF`：`OptTermination`、`ScopedTerm`、`KeysOptionalLive`、`VTermination` 是四份数值度量的拷贝，都要 `Bounded Kb`。这一条与下面的合并一起做最省事。（四份都已做，见第 5 节。）

**可以合并（几乎是同一份证明的拷贝）**

- **"重选扩展"框架**：Optional（重选是否出席）、Keys（重选绑定）、Keys × Optional（两者都有）三列的终止、进展、合流证明是一个模式。去掉前缀以后的共享引理名：`OptTermination` 与 `ScopedTerm` 22 个（`phi_drop_gen` 两边都有；合并进 `Reselect` 后已删），`ScopedTerm` 与 `KeysOptionalLive` 15 个，`OptSpawn` 与 `KeysOptionalSpawnB` 28 个，`ScopedSpawn` 与 `KeysOptionalSpawn` 23 个，`OptConfluence` 与 `ScopedConf` 12 个，`OptDynamic` 与 `ScopedDynamic` 14 个。`OptSpawn` 与 `KeysOptionalSpawnB` 的文件头用几乎相同的话描述两处替换（`SpawnProv` 换成 `TG [γ]` 表；`co_spawn` 改在基组件上读）。参数可以取一个 record：基组件投影 `base : C' → C`；只作用于 Inactive 纤程、保持 `base` 的重选；新鲜性检查；重选后的目标；以及一条引理"扩展步要么是 `progG γ` 上的核心步，要么是重选后接 `L-Begin`"。三列都成为它的实例。`ProjEpisode.final_agreeG` 已经是这个方向的一半。粗估能省 6k–8k 行，矩阵里 Keys × Optional 的动态、Intersect 的合流等空格也会顺带填上。
- **ViewFail 的合流**：`StateConfF` 头注释说 "This file repeats [StateConf.v] up to [final_evs]"，`SpawnConfF` 说 "This file repeats [SpawnConf.v] with failures allowed"。共享名字分别为 16 个和 48 个。核心只在 `final_fiber` 一处用到 `NoFailed`；把核心 `StateConf`/`SpawnConf` 的 `Final` 参数化，让它允许带失败标记的 Inactive 纤程，这两个文件就能变成实例。（已做，见第 5 节"6 ViewFail"与"6 ViewFail·spawn"。）
- `SubstOptSub`（95 行）与 `SubstOptGen`（332 行）：都是 `SubstOptional` 的续篇，互不覆盖，可以并成一个文件。（已做，`8bf7c90`，见第 5 节第 3 行。）
- `Hygiene` / `GHygiene`：`GHygiene` 头注释写 "The rest is [Hygiene.v] over [GH]"，名字都加了 `g` 前缀，看来是整份复制。如果无守卫的贡献能嵌入有守卫的贡献，`Hygiene` 就可以写成实例。（验证过：字面的嵌入走不通也不需要，两边结果类型不同（`Res` 与 `GRes`）；改为对 `RSvc` 的读取参数化，见第 5 节"6 Hygiene"。）

**保留**

- 反例：`Reluctant`、`Admit`、`EscalateEx.gives_depend_on_schedule`、`ScopedLexicalExamples.unqualified_rank_is_impossible`。
- 实例：`Examples*`、`ExamplesConf`、`NestedEx`、`FailExamples`、`OptionalViewFailExamples`、`ScopedLexicalSimExamples`。
- 独立结果：`Takeover`、`Rewind*`、`Nested`、`Reconcile`、`Emit`、`Persist`、`Reload`、`ESR`、`Each`、`Supervisor`、`Escalate`、`Resource*`、`HandleScope`、`LiveCell`、`AsyncAcquire`、`AsyncKind`、`IdealFail`、`FailCrux`、`Queue`、`Reconfigure`、`ExtOrdering`、`ExtSummary`。
- `errors/theories/Superseded.v` 名字像过时文件，其实不是：它给出 4.0 节的语义，被 `OptionalViewFail` 导入。

## 3. 评审副本 `docs/review/*/checks/`

（`docs/review/` 连同第四轮的 `checks/` 后已整个删除，删除前最后一个提交是 `7bf8708`。下面是当时的分析。）

159 个文件都是评审时生成的补丁副本：删掉某条前提或改掉某个不变式后，对仓库里的 `Cordis` 定义重编，用来证明"这条前提可以去掉"。它们不是变体，也不参与构建，但有两个问题：

- 统计 `.v` 文件时会把数目抬高一倍多；
- 主干一改，它们就可能编译不过，又没有人重编，会悄悄失效。

建议：每轮评审的修改都已落进主干的，就把该轮的 `checks/` 删掉，在 README 里记下删掉之前的 commit，需要复现时从那个 commit 取。REVIEW2、REVIEW3 的修改都已应用（各轮文档的"已改"一节）；REVIEW4 还在应用中，先保留。

## 4. 建议的顺序

按"收益 / 风险"排，前面的几乎是机械改动：

1. **把已被覆盖的定理改成推论，删掉旧证明**：`ReachRank.reach_L4_rank`、`ReachTight.reach_L5*`、`Termination.termination`、`ReactSurv.react_survival`、`Events.emit_runs_reachable`、`Compose.sum_hyps`、`OptConfluence.xcontrol_confluence`。文件都保留（引理与定义有人用），只是主定理变成一两行。
2. **去掉 `Hirr` 版**：先改 `Unified.v:375`，再删 L1/L2 一族的 `Hirr` 形式，`ReachSelf` 并入 `ReachPar`。
3. **合并小文件**（前两项已做；`KeysOptionalSpawn` 评估后保留，见下文）：`ReachStateND` 并入 `ReachState`；`SubstOptSub` 与 `SubstOptGen` 合并；删掉 `KeysOptionalSpawn`（先移走 `xr`，补一条一致性引理）。
4. **把反例移进单独目录**（`theories/Counterexamples/` 等），不改内容，只改 `_CoqProject` 与 `Require`。
5. **清理评审副本**：删掉 REVIEW2、REVIEW3 的 `checks/`，记下删除前的 commit。
6. **参数化**（工作量大，各自单独做）：
   - Fresh 的三份（`GlitchFresh`、`GlitchSafe`、`GlitchPatient`）收成"每次开始时 `ActCur`"一条通用定理；
   - Recovery 矩阵收成两条（`Hind` 一档、`After` 一档），对"一组纤程 + 键集 + `CoPairD`"陈述；
   - ViewFail 的 `StateConfF`/`SpawnConfF` 改成核心 `Final` 参数化后的实例（已做）；
   - "重选扩展"框架统一 Optional、Keys、Keys × Optional 三列，同时把终止改走 `TermWF`、控制合流去掉 `Total`。

第 1 至 5 步不改任何结论，只减少重复；第 6 步会让一些定理的陈述变形，要同步改 `docs/LEDGER.md` 等引用定理名的文档。

## 5. 进展（2026-12-21）

按第 4 节的顺序做了一遍。`theories/`、`errors/`、`keys/` 三棵树合计删掉约 3600 行、加了约 1650 行；`docs/review` 删掉约 5000 行。三棵树都完整重编通过，改动过的主定理 `Print Assumptions` 都是 Closed。每一项单独一个提交。

| 步 | 做了什么 | 提交 |
|---|---|---|
| 1 | `ReachRankAny` 并入 `ReachRank`，`reach_L4_rank` 改用不要 `NS γ` 的证明，旧证明删去；`ReachTightR` 并入 `ReachTight`，`reach_L5` 即原 `reach_L5_react`；`Termination` 删去要有界体的四条终止定理，只留度量（`TermWF` 是主证明） | `d5eeb0d`、`ffc1209`、`99b0651` |
| 2 | `Reach` 一族每条定理只留一种陈述，前提是 `SelfFree`（`Hirr` 或 `ParLt`）；`ReachSelf`、`ReachPar` 删去 | `5d66c2b` |
| 3 | `ReachStateND` 并入 `ReachState`（不变式拆成不读 `Decl` 的 `SInv` 和读 `Decl` 的 `FInv`，`Decl` 只是第二部分的前提）；`SubstOptGen` 并入 `Ext/SubstOptSub` | `9778397`、`8bf7c90` |
| 4 | 反例移进 `theories/Counterexamples/`（九个）与 `errors/theories/Counterexamples/`（`Admit`），内容不变 | `4b81248` |
| 5 | 删掉第二、三轮评审的 `checks/`，`docs/review/README.md` 记下删除前的提交 `4b81248`（`docs/review/` 后已整个删除，见 `7bf8708`） | `3333263` |
| 6 Fresh | `GlitchFresh` 只留 `fresh_of` 与通用的 `fresh_begin_of`/`fresh_done_of`（在 `ActCur` 状态上开始或激活即 Fresh）；`GlitchSafe`、`GlitchPatient` 都经由它；无 spawn 的单输入版成为 `GlitchSafe` 的推论（`dinv_safe`：无 spawn 时每段执行都安全），`GlitchFresh` 那份两段式论证删去 | `a91385d` |
| 6 ViewFail | 核心 `StateConf` 加 `FinalE`（不要求 `NoFailed`），服务状态的论证（`final_items_e` 至 `state_agree_e`）都在它上面证，原来的 `Final`/`FinalW` 版本是推论；`StateConfF` 从 497 行缩到 115 行，只剩 `vstate_confluence`。`SpawnConfF` 中不看失败的部分（`SLInv`、规范名、`RootKeep`、块引理，约 40 条）改用核心的，核心补 `roots_match_e`；1260 行缩到 739 行 | `d3ef7b7`、`3db50fa` |
| 6 Recovery | `RecoveryGroup` 加一个"一组纤程 + 键集"的引擎 `RNL_step_at`：组内纤程只在键集 `kn` 内操作（`GOp`，按状态给出），良态、平移与交换只在 `kn` 内要求（`HwbL`、`ShiftAtNL`、`CommAtNL`），`kn` 外两个存储相等（`OutEq`）。`RN_step_at` 是 `kn` 取全体键的实例，`RecoveryLoc.RL_step_at` 是组取 `{n}` 的实例（`RL_RNL`/`RNL_RL`），两者陈述不变。`RN`、`RL` 各自的逐步证明删去；`RecoveryLoc` 975 行缩到 625 行，`RecoveryGroup` 838 行增到 1183 行 | `3832010` |
| 6 重选·终止 | `Ext/Reselect.v`：一份重选扩展的终止证明，度量是 `TermWF` 的良基度量（`muR`），不要有界程序。扩展给出新鲜性检查、X-Begin 的准备 `bprep`、重选后的目标 `bt` 与不变式，证明五条义务（`HT`、`HR`、`HS`、`Hbt`、`HB`）。Optional（`OptTermination`，821 行缩到约 330 行）、Keys（`ScopedTerm`，1312 行缩到 920 行，准备是 `kprep`）、Keys × Optional（`KeysOptionalLive`，1631 行缩到 1266 行，准备 `obprep` 先重选在场再 `kprep`）都是它的实例；`Kb` 与有界体的假设从三列及其下游（`ExtSummary`、`OptionalAsync`、`ScopedLexical*`、`KeysAsyncLive`、`KeysIntersectLive`、`KeysOptional*`、`KeysTriple*`）删去 | `4d0244c`、`881c7b8` |
| 6 重选·合流 | 不要 `Total` 的控制合流：组件不 spawn、起点没有 spawn 项时每个 fiber 都是根，spawn 合流的改名是恒等，于是 `ScopedSpawn.kcontrol_confluence_nt`、`KeysOptionalSpawnB.kocontrol_confluence_nt` 由 spawn 合流推出（候选换成解析与并列，另加服务状态一致）；ViewFail 的是 `FailConf.vcontrol_confluence_nt`（从不经反应可达的状态出发）；Optional 已有 `OptState.xconfluence_no_total`。旧的要 `Total` 的定理保留（前提不可比） | `c83b9d4` |
| 6 重选·副本 | spawn 与动态的三对拷贝改用核心里的三个共享文件：`HandlerTables.v`（只差反应列表的表 `tblR`/`RG`，核心不变式在表之间的转换，`inv2_TG`；扩展只给出 `kids` 与 `kids_in`），`OptSpawn` 与 `KeysOptionalSpawnB` 是实例；`Refiber.v`（改换 Inactive 纤程的组件 `RFk keep`，`keep` 只要求不改变提供的键；良态、`Item`、`TInvW`、`PInvW`、`SLInv` 的保持），`OptState`、`ScopedSpawn`、`KeysOptionalSpawn`、`KeysOptionalSpawnB` 的 `RF`/`ORF` 引理都成为一行的实例；`RootLedger.v`（根账本按关系 `Rec` 记录插入的输入与根的组件，帧、插入、其余编排步、最终标签与满射），`OptDynamic`（`Rec` 是基组件相等）与 `ScopedDynamic`（另加根的形状）是实例。七个文件共 5905 行缩到 5174 行，新增 611 行，净省约 120 行：省下的主要是三处可以分别出错的地方，不是行数 | `5f8e6b5` |
| 6 VTermination | ViewFail 的终止改走 `TermWF`：度量是 `TermWF.muW` 的三元组，只给视图过时的失败纤程（`Inactive` 带错误、`Unloading` 带错误）一个"过时"项，排在 `VClear` 之后它会去的位置之上；其余纤程直接用 `muW_drop`、`muW_other`。`Kb` 与 `HK` 删去，不变式从 `TInv` 换成 `TInvW`；552 行缩到 501 行。仓库里没有别的文件用到它，下游不用改 | `cec8afe` |
| 6 RewindTerm | 局部回卷的终止改走 `TermWF`：非叶纤程的度量是 `TermWF.PhiW` 的向量（只数非叶），叶纤程是按名字排的三元组表，三元组为（类别，已声明键数，`TermWF.M`）、按字典序（`ltE`），表按 `ListDec` 比较。类别 3 是还能回卷的运行，2 是回卷中，1 是等待或放弃，0 是在目标上的运行，原来靠 `Kb` 算出的常数 `Bm'`、`Bwait`、`Big` 与 `lb_len` 都不要了。`Kb` 与 `HK` 删去，`TN` 从 `TInv` 换成 `TInvW`，新增 `cinv_tn`（从 `Confluence.CInv`），`rcinv_tn` 改为把 `Kb` 作为参数；下游只有 `Examples/RewindEx.v` 少传两个参数；1050 行变 1067 行（文件头写了新度量，另加 `ltE` 的良基证明）。至此仓库里没有终止证明还沿用数值度量 | `ea40239` |
| 6 ViewFail·spawn | 核心 `SpawnConf` 里沿规范名的归纳对"纤程上的标记"和"终态"参数化（`Section Marked`：`CorrespG`、`bind_move`、`corr_step`、`corresp_all`、`AgreeLG`、`final_agree_g`），终态 `FX` 只要是 `FinalE` 加 `SLInv`，归纳步 `Pair` 作为假设。核心取无标记与 `FinalSW`（`corr_pair_w` 经 `corr_g`/`g_corr` 给出 `Pair`），`final_agree_w`、`final_agree`、`AgreeL`，以及 keys/ 的 `ScopedSpawn`、`KeysOptionalSpawn` 用到的 `Corresp`、`corr_pair_w` 陈述都不变；`SpawnConfF` 取失败标记 `failmark` 与 `FinalS` 加 `FailChar`，只留自己的 `corr_pair`（三分类），`Corresp`、`bind_move`、`corr_step`、`corresp_all`、`final_agree` 的证明删去，`AgreeL` 成为 `AgreeLG failmark`。`SpawnConfF` 743 行缩到 569 行，核心 `SpawnConf` 1206 行增到 1283 行；`DynamicF` 调 `final_agree` 时少传 `Rb`、`Hbnd`。不必把 `IdealFail` 搬进核心：看失败的只有归纳步 | `1e3ae6b` |
| 6 Hygiene | 无守卫的贡献嵌入有守卫的贡献这条路不用走：`Contrib` 按定义就是读取取 `resolve` 的 `RSvc`，`GHygiene` 的 `GH` 是读取取 `hread` 的 `RSvc`，两者只差读取。`Ext/Hygiene.v` 开头加一个对任意读取 `rd` 的节 `HygieneR`，只用两条假设：读取只看条目的多重集（`rd_perm`），别的标记下的贡献不动私有名的读取（`rd_other`）。改写、相遇关系、服务假设、覆盖与汇总定理都在里面证一次，汇总定理的结论是 `AgreeL`（恢复是逐键置换）。`Hygiene` 节取 `rd := resolve`（`resolve_perm`、`read_other_cons`），`GHygiene` 取 `rd := hread`（`hread_perm`、`gread_other_cons`），各自把 `AgreeL` 读到 `resolve`、`gresolve`/`hread` 上；所有定理名与陈述不变，`own_rf_other` 与 `filter_rf` 不再需要（`rd_other_rf` 由前两条推出）。`Hygiene` 321 行变 478 行，`GHygiene` 398 行缩到 289 行，合计多 48 行：实例的陈述照抄原样，省下的是一份证明 | `37fcaf3` |
| 6 重选·进展 | `Reselect` 加节 `RProgress`：不变式是它自己的（良态、pid 唯一、秩沿静态 `Above` 与 spawn 项上升、`bprep` 成功时做什么、失败处 `bt` 无定义），没有生命周期规则可走的状态上每个 fiber 都 settled（`rquiet_settled`）。核心的 `down_stuck_in` 做主要的事，用在表 `rtab γ` 上：`x` 的处理器是 `γ` 里秩高于 `x` 的 fiber 的组件，所以扩展不必给出表，也不必有可判定相等。`ScopedProgress.kquiet_settled`、`KeysOptionalLive.koquiet_settled` 是实例，各自约 150 行的证明删去；秩的上界不再用到，`Rb` 与上界假设从这两条及只经它们用到上界的定理（`ScopedConf`、`ScopedSpawn` 的 `final_norm2`/`fresh_norm`、词法与路径的进展与控制合流、`Takeover`）删去 | `d4a438d` |
| 6 重选·控制合流 | `Reselect` 加节 `RConfluence`：两个 quiet、无失败的终态，若执行保留起点的 fiber 与各自组件的固定部分（`stat`，提供的键只由它决定），则 fiber、活跃性、可见性、键的所有者都一致（`rcontrol_confluence`）。扩展给出：目标读哪些键（`Rel`，提供者秩更低）与"这些键可见性一致时 `bt` 同样有定义"（`HBT`）。`ScopedConf.kcontrol_confluence`（`kstat`、`kbt_agree`）与 `KeysOptionalConf.kocontrol_confluence`（`ostat`、`kobt_agree`，不变式另加每个 fiber 是根）是实例，候选与选择由各自从可见性推出；两份秩归纳、`act_bt`、`owner_k`、`act_bt'`、`owner_ko` 删去，陈述不变；`KeysOptionalConf` 的多余变量 `Rb`、`Hbnd` 也删去。Optional 的 `OptConfluence` 走核心的 settled 分析，不改 | `6346eb2` |
| 6 重选·动态 | 矩阵里 Keys × Optional 的动态一格：`keys/theories/KeysOptionalDynamic.v`，`ScopedDynamic` 与 `OptDynamic` 的对应，范围同 `KeysOptionalSpawn`（`ONoOpt`）。根账本取 `RootLedger` 的 `Rec := krec`（基组件第一个分量与插入给出的根形状），生命周期步的帧由 `ScopedDynamic.kstep_frame`（经 `orecomp` 时先换一次纤程）与核心 `core_frame` 给出，根保持的部分就是 `OKRootKeep`；结论 `kodynamic_agree`、`kodynamic_confluence`、`kostatic_assembly`，最后的比较是 `final_agreeO`。约 330 行 | `6346eb2` |
| 残留引理 | 按 `.glob` 统计，`theories/`、`keys/`、`errors/`、`difftest/`、`iris/`、`viz/` 里没有任何引用、docs 也没有点名的引理删去，删完重编再统计，直到不动点：共 102 条引理、一个定义、一个 Ltac，47 个文件，净删 586 行。大多是前几步合并的残留：`Recovery` 引擎的 `R_load`/`R_undo` 包装，`SpawnConf`、`StateConf` 被 `_e` 版取代的引理，`Termination` 里旧数值终止定理用的引理，`Hygiene`/`GHygiene` 的实例包装，`ServiceSeq` 里 `_on` 版取 `True` 的特化，`Rewind` 带载入上界的 `CInv` 沿执行保持（`ext_cinv`、`post_c`）。Theorem 与 Corollary 都保留（可引用的陈述），§3 代数文件的引理和说明不变式之间关系的引理（`sinv_tinv`、`covers_coversd`、`loadfree_reach` 等）也保留 | `01eed83` |

**评估后保留的**

- `ReactSurv.react_survival`、`Events.emit_runs_reachable`、`Compose.sum_hyps`：已是几行的推论，被别的文件用，没有可删的旧证明。
- `OptConfluence.xcontrol_confluence`：与 `OptState.xconfluence_no_total` 前提不可比（`CInv` 加 `xTotal` 对 `PInvW` 加 `NoSpawnInv`），不能写成推论。重选框架的控制合流（"6 重选·控制合流"）也不必套：Optional 的 quiet 状态就是核心意义上的 settled，核心的 `active_iff`、`owner_iff` 直接可用，换成 `Reselect` 的实例不会更短。保留。
- `KeysOptionalSpawn`：不能由 `KeysOptionalSpawnB` 便宜地推出。两者的规范化不同：`onfib` 让 spawn 出的纤程原样参与比较，在 `ONoOpt` 下结论更强；`onfibB` 先把它们规范成 `ox`。不变式也不同（`PInv` 对 `PInvB`）。保留。
- `SpawnConfF` 的 `corr_pair`（按无目标、Active、失败三分类）看失败轨迹，留在 errors/；它外面的归纳已并进核心（"6 ViewFail·spawn"）。

**没有做的**

- Recovery 矩阵（已按下面的分析做了引擎一项，见上表"6 Recovery"）：细看以后，第 1.3 节"收成两条定理"的提法不准。矩阵的格子分两层：
  - **引擎**（不变式及其逐步保持）只有三个：单个纤程 `Recovery.R`（`R_step_at`）、一组纤程 `RecoveryGroup.RN`（`RN_step_at`）、单个纤程加键集 `RecoveryLoc.RL`（`RL_step_at`，即 `R` 再加"键集外两个存储相等"）。每个引擎都以"当前状态上的平移与交换"（`ShiftAt`/`CommAt` 及其 `N`、`L` 版）为参数，各约 350 行。
  - **供给者**（由服务假设或不变式给出平移与交换）每格一个：`Hind`、`CoPairD` 加 `LoadFree`、按组件的 `HindL`、`After` 档的 `SInvW` 或按键的 `SInvL`。它们的前提本来就不同（例如 `Recovery.recovery` 不要 `LoadFree`），不能都写成一条定理的实例。
  真正重复的是三个引擎。做法是写一个"一组纤程 + 键集"的引擎 `RNL`（`RN` 加键集外相等，平移与交换只在键集内要求，组内纤程只在键集内操作作为不变式），让 `RN`、`RL` 成为它的实例，删掉两份各约 350 行的逐步证明；矩阵里空着的"一组 + 局部"两格随之可做。`R` 在 `Recovery.v` 里，是全仓库的基础，要成为实例得先把它的定义部分拆出来，改动面大，可以不动。新引擎本身约 450 行证明，要把 `RN_load_at`/`RN_undo_at` 与 `RL_load_at`/`RL_undo_at` 合起来重写。
- 重选框架（终止、进展、控制合流、不要 `Total` 的控制合流、spawn 与动态的拷贝都已做，见上表"6 重选"）：剩下的是各扩展自己的规范化（`norm`、`onorm`、`onormB`）与按秩的对应引理（`present_corr`、`fill_root`、`choose_corr` 等）。它们读的是各自的重选规则（在场集合、绑定、两者），共享的部分已在 `ProjEpisode.final_agreeG`；再抽一层要给出"重选结果由较低秩的对应决定"的抽象条件，收益不明，没有做。第 2 节"粗估能省 6k–8k 行"偏高：三对拷贝合并后净省约 120 行。

Recovery 的引擎已合并（`3832010`）。剩下的：
  - "一组 + 局部"（`Hind` 一档）已做：`RecoveryGroupLoc`。组内纤程的组件都在组件集 `cg` 里（`GI`，像 `RecoveryLoc` 的 `CI` 一样沿执行携带，`along_gi` 由各纤程的 `CI` 给出），服务假设是 `RecoveryLoc` 的那几条，对 `cg` 的每个组件都要求（`HindG`）。供给者不用另写：组内每个纤程 `m` 取 `RecoveryLoc` 的逐纤程引理（`n := m`），组内不同纤程彼此也算外来者。`After` 一档的"一组 + 局部"没有做。
  - `Recovery.R` 没有改成实例（理由同上）。
  - 重选框架：终止、进展、控制合流（`Reselect`）、不要 `Total` 的控制合流、spawn 与动态的共享引理（`HandlerTables`、`Refiber`、`RootLedger`）已做，Keys × Optional 的动态一格补上（`KeysOptionalDynamic`）；各扩展的规范化与按秩对应未合并。spawn 合流不抽成通用定理：三份按秩对应（`ScopedSpawn.corr_step`、`KeysOptionalSpawn.corr_stepO`、`ProjEpisode.final_agreeG`）共享的部分已在核心（`corr_pair_w`、`final_fiber_w`、`SpawnConf` 的 `Section Marked`），不同的正是根怎样由更低秩补上组件，而这一步读各自的重选规则；通用定理要把它作为参数，等于把三份各自的部分原样交回去。
