# 波及范围：论文与形式化共同的缺口

本文说明原始论文（arXiv:2608.25512v1，转写见博客仓库 `source/cordis_paper.rkt`）和本仓库的形式化原先共同缺的一类性质：**一次改动、一个坏插件，影响只到它波及的那一部分系统为止**。论文把这类性质当作动机和案例研究的结论，元理论里却没有对应的定理；我们的四层汇总定理（安全、活性、恢复、合流）也没有。

本文先对照论文的主张与定理（第 1 节）、形式化动手之前的状况（第 2 节），再给出三组陈述：一次改动的波及范围（第 3 节）、坏插件的波及范围（第 4 节）、插件集合上的单调性（第 5 节），最后对照调研报告（第 8 节）。本文原是设计文档，三组陈述现在都已证明，都在核心里，不用公理；正文按结果改写过，逐日的进度见提交历史。节号沿用原来的，别处按节号的引用仍然有效。状态截至 2026-12-22。

| 组 | 陈述 | 主要定理 |
|---|---|---|
| 一次改动 | L1 只有波及集走步；L2 波及集外的状态不变；L3 代价只由波及集支付；L4 每个 fiber 至多开始一次；L5 L1 对重启是紧的 | `Reach.v`（及含中途输入、反应的版本）、`ReachState.v`、`ReachCost.v`、`ReachFiber.v`、`ReachTight.v`；L4 见 3.2 节的表 |
| 坏插件 | F 失败即缺席；C-loc 合流按闭包；Live-loc 活性按闭包；Rec-loc 恢复按 fiber | `FailAbsent.v`、`FailLoc.v`、`ClosureLoc.v`、`ClosureProj.v`、`LiveLoc.v`、`RecoveryLoc.v` |
| 单调性 | M0 预测单调；M1 加入；M2 移除；M3 开放世界检查 | `Locality.v`、`LocalityBinds.v`、`OpenWorld.v` |

## 0. 术语：不是论文的"局部 / 全局"

论文的"局部"与"全局"指的是另一回事：

- **局部**（local）temporal / spatial composability：单个组件、单个累加器的性质（§3.1 的定理 7，§3.2 的分类）。
- **全局**（global）形式：一个 fiber 的保证在别的 fiber 交错执行时仍然成立（§4.3 开头："one fiber's guarantee surviving whatever the other fibers do in between"）。定理 68（恢复精确性）、定理 70（顺序）、定理 71（解析一致）都是这个意义上的全局。

本文讨论的是第三个维度：保证或扰动**覆盖系统的哪一部分**。为了不和论文的用词混淆，下文称之为**波及范围**，把一次改动可能牵动的 fiber 集合称为**波及集**。用户口中的"局部化"指的就是这个：把以整个系统为单位的前提和结论，缩小到波及集或依赖闭包上。

## 1. 论文主张了什么，证明了什么

### 1.1 主张

论文在三个地方把波及范围当作卖点：

1. **引言 §1.2.1、§1.2.2。** VSCode 卸载一个扩展要重启整个扩展宿主，"affecting all loaded extensions"；自我修改的 agent harness 若每次都整体重启，"in-flight tasks are disrupted repeatedly; even worse, a faulty self-modification can disable the very process needed to recover"。§1.2.3 批评进程级重启丢掉别处的缓存与连接。这些都在说：动一个组件，不该牵动别的组件。
2. **§5.2.2 热模块替换。** 只替换受影响的模块，不重启进程。
3. **§5.3 Koishi 案例。** HMR "re-applies edited plugins on save while preserving cache state and live connections elsewhere in the system"；运行时重配一个提供者，"reactivates only the dependents whose resolved dependency changed"。

贡献第 4 条说元理论"carries spatiotemporal composability from a single component to a whole system"。读者会自然地以为上面这些主张已经包含在内。

### 1.2 定理

§4.3 的结果逐条看，没有一条说出"只有波及集动"：

| 论文 | 说了什么 | 为什么推不出波及范围 |
|---|---|---|
| 引理 59(1) | 一步里，表只在本步作用的 fiber、或作用者声明的键上变 | 单步的框架性质；一步的作用者是谁，它不管 |
| 定理 64 保持性 | 每条规则保持良构 | 不涉及谁走步 |
| 定理 68、推论 69 恢复精确性 | 卸载 n 撤掉的恰好是 n 的贡献 | 只说 n 的撤销对别人无害，不说别人没被卸载 |
| 定理 70、71 顺序与解析一致 | 提供者比依赖者活得久；过渡期内解析不变 | 讲依赖边上的先后，不讲依赖边之外 |
| 定理 73 进展 | 无死锁；每个 fiber 的步数有界，界由 ≺ 下方所有 fiber 递归给出 | 界和结论都以整个系统为单位 |
| 定理 80 合流 | 静止终态与按依赖序一次装好的静态组装一致 | 只比较终点 |

关键是定理 80。考虑一个调度：重载插件 P 时，先让**所有** fiber 卸载，再按依赖序全部重装。它的终点与静态组装一致，满足定理 80 的结论，而这恰恰是引言批评的"粗粒度重启"。所以合流再强，也区分不了"只重载依赖者"和"整体重启"，区分二者的必须是一条关于**过程**的定理。论文 §4.4 的 Configuration 一段也明说，修订的组合步骤"is held to its endpoint rather than to its steps"。

### 1.3 全局前提

论文的定理前提同样以整个系统为单位：

- 定理 73：≺ 无环，**每个** `len(e_n) ≤ K`，名字集合有限。
- 定理 80：**每个**组件对其 provision 完全（定义 76），终态整体静止。
- §4.4 Failure：合流排除失败的 fiber，并说"has to"。

于是一个插件违反任一前提（迭代器无界、provision 不完全、失败），整个系统的进展或合流定理就不再适用，对与它毫无关系的插件也一样。这与引言"a faulty self-modification can disable the very process needed to recover"的担忧正好相反：论文在实现层面避免了这件事，定理层面却没有。

§4.4 Failure 一段还有一处说得太窄："the two quiescent states then differ in that fiber's lifecycle state and, by Corollary 69, in nothing else"。一个 fiber 在一种调度下失败、在另一种下完成，它提供的键在前者不可见，**它的依赖者**在两边的生命周期状态也不同。两个终态的差别是失败 fiber 的波及集，而不只是它自己。这正是本文要补的那条定理的一个实例。

## 2. 形式化的现状

下面是动手之前的情况，第 3–5 节的结果补上了这里说的缺口。

`Summary.v` 的四层与论文同构，前提同样是全局的：

| 层 | 前提 | 全局在哪里 |
|---|---|---|
| `summary_wf` | 无 | — |
| `summary_live` | `Obligations rank Rb` | 每条 `Above` 边降秩，秩有上界（12-21 起不要 `Bounded`，`TermWF.termination_wf`）；其中"静止即落定"只要 `Above` 无环（`summary_settled_a`） |
| `summary_recovery` | `RevertibleU G`、`Covers G` | `Covers` 对整张表；良态只对组件体里出现的操作（`OpUsed`），原来的 `Revertible` 要求**所有**操作 `WellBehaved` |
| `summary_confluence`、`summary_static` | `ConfHypsU`、`Covers`、`RankInc`、两端 `NoFailed`（12-21 起不要 `TotalProv`） | 全部组件；两端都没有任何失败（不要 `Bounded`，也不要秩有上界） |

已有的、与波及范围相关的结果都是零散的：

- `Structured.v`：`fail_step_local`、`unload_local`、`retire_local`。单步版本：失败的那一步、撤销与卸载完成的一步、退役子 fiber 的一步，不改变别人的 target。没有对整个执行成立的版本。
- `Ordering.v`：`value_moves`，即论文定理 70(3)：绑定的值只被声明或提供该键的 fiber 改动。
- `Predict.v`：终态的 Active 集合是组件表的函数（`predict_settled`、`predict_static`），按秩递归计算。单调性离这里很近，但没有陈述。
- `CatalogExtension.v`：只插入闭切片内组件的输入序列，在加入切片外声明的大目录上逐步重放结果相同。这是"加声明不影响旧插件"，不涉及切片外组件被插入之后的情形。
- `errors/FailConf.v`：`vconfluence_failures`，在 errors/ 的义务下两次执行的失败集合相同；`vstatic_assembly` 让含失败的终态与含失败的静态组装一致。没有"失败等同于缺席"的陈述。
- `keys/` 的保守性：全部导出时扩展与核心走相同的步。讲的是扩展对核心的保守，不是插件之间。

## 3. 缺口一：一次改动的波及范围

### 3.1 波及集

对一个输入 `i` 和组件表，**波及集** `Cone(i)` 是包含下列 fiber 的最小集合：

1. `i` 直接作用的 fiber（插入的、退役的、移除的）；
2. 若 m 在集合中，则声明了 m **可能**提供的键的 fiber（论文的 m ≺ n，按 `deps`/`provs` 静态计算）；
3. 若 m 在集合中，则 m 的 spawn 后代。

这里按组件表静态计算，是一个上近似；实际走步的集合可能更小。例如 P 的组件**可能**提供 k，但实际没有安装 k（没有 `TotalProv` 时），那么声明 k 的 fiber 本来就不活跃，P 重载时它也不会动。

第 2 条按"可能提供"传递，而不是按"提供的内容变了"传递。这是核心按 pid 比较解析（DESIGN 差异 b）的直接后果：提供者重载后 pid 一定是新的，依赖者一定要重载，即使新 provision ≃ 旧的。按内容截断（构建系统的提前截断）能让波及集在内容未变的提供者处停下，但核心做不到，原因与可能的扩展见第 8 节。

### 3.2 陈述

设 γ 可达、静止且落定，在 γ 上施加输入 `i` 得到 γ'，再从 γ' 走任意一段不含 `O-React` 的生命周期执行：

- **L1（生命周期范围）。** 每一步的作用者都在 `Cone(i)` 中。写成不变式：□(n ∉ Cone(i) ∧ γ 中 n 为 Active → n 为 Active)，即波及集之外在 γ 中为 Active 的 fiber，在整段执行中一直是 Active，不停机。
- **L2（状态范围）。** 键 k 的绑定的拥有者若不在 `Cone(i)` 中，则在整段执行中不变；k 的值只被 `Cone(i)` 中声明 k 的 fiber 的操作与撤销改动（`value_moves` 的整段版本）。波及集内没有 fiber 声明的键，绑定在整段执行中保持不变。
- **L3（代价）。** 执行的步数不超过 `Cone(i)` 上论文定理 73 的界之和，与系统其余部分的大小无关。（证出的数值界里，秩上界只取波及集中的组件及其可 spawn 的组件，见本节末 L3 的数值界。）
- **L4（至多一次）。** 波及集中的每个 fiber，在这段执行中至多 `L-Begin` 一次。按规范名（`SpawnConf.CN`）计数，因为 spawn 的子 fiber 每次是新名字。
- **L5（紧性）。** 在 `TotalProv` 下，对 `IRestart`（以及撤除），波及集中原本 Active 的 fiber 都至少走一步。所以 L1 的范围对重启是紧的，不能再缩小。（证出的是对实际波及集的紧性，静态波及集并不紧，见本节末 L5。）

L1 是缺口的核心，它把"整体重启"排除在外，并与合流互补：合流管终点，L1 管过程。

措辞上，L1 是**相对静态依赖关系的最小性**，与 Build Systems à la Carte 定义 2.1 的后半句对应，不宜叫"最优"：pluto 证明的 optimality 相对上一次的依赖图，依赖稳定性假设，并且按内容判断。L3 是比自调整计算更粗的界：后者按实际重算的工作计（Acar 的定理 7、Ley-Wild 等的定理 5），L3 按波及集静态求和，而波及集是实际走步集合的上近似。L5 补的是 Kramer–Magee 声称而没有证明的"最小"。文献对照见 [docs/research/locality.md](../research/locality.md)。

**L4 能不能对所有调度成立**，取决于起点和输入的个数。[docs/research/incremental.md](../research/incremental.md) 第 3.3 节说"一个 fiber 可能在一次输入后被 divert 多次"，并在课题 D 第 2 条提议只对按秩调度证明"至多一次"。按单个输入、静止起点重新检查，情况比那里说的好：`IIns` 不会让波及集中原本 Active 的 fiber 离开；`IDis` 撤掉的键永久消失，波及集中的 fiber 只离开、不再开始；`IRestart` 时守卫让波及集按秩从高到低全部卸载完，提供者才重新加载，依赖者重新开始时看到的提供者都已是新实例。所以单个输入、静止起点、无 spawn 时，L4 对所有调度成立（`reach_L4`）。这一点超出了所有先例：pluto、PIE、Jane Street Incremental、Acar 的"至多一次"都靠调度器的排序（缓存、拓扑或高度队列、时间序队列），Build Systems à la Carte 明说重启式调度器不是最小的。我们靠的是守卫：它让波及集先自上而下卸载完，提供者才重新加载，起到拓扑屏障的作用。多个输入在途、或者有 spawn 时情况不同，见下面的表。

L1 与 L4 合起来，才是构建系统最小性的完整对应物（第 8 节）。

**L1**（[theories/Reach.v](../../theories/Reach.v)）。

- `reach_L1`：γ₀ 满足可达状态的不变式 `TInvW` 并且落定，施加一个输入（插入、撤除、强制重启、重置，即 `InputAt`）得到 γ₁，再从 γ₁ 走任意一段生命周期执行到 γ。那么波及集外的 fiber 在 γ 中的记录与 γ₀ 中相同，target 也相同，并且没有生命周期规则可用：原本 Active 的保持原来的视图，原本 Inactive 的不会被 `L-Begin`。这比上面的不变式强。`reach_changed` 是它的逆否：记录变了的 fiber 不可能在波及集外。
- 波及集 `ConeN` 在 γ₁ 上按 fiber 名计算，就是第 3.1 节的三条。spawn 已经算进去：第 2 条的"可能提供"包括组件体中可能 spawn 出的组件（`SpawnStar`、`FeedsS`），执行中新建的 fiber 一律算作波及集内（`InZ`）。核心不用排中律，波及集的成员关系不可判定，所以"在波及集外"写成否定形式 `~ InZ`。
- 前提：起点满足 `Reach.SelfFree`（组件不 spawn 自己 `Hirr`，或父的名字小于子 `ParLt`，每一步保持）。可达状态上 `ParLt` 自动成立（`Reach.reachable_tinv_par`），所以 `reach_L1_reachable` 在可达、落定的起点上不要任何关于组件表的前提。不要 `Bounded`，也不要秩。
- 证明只用一个不变式 `RInv`：波及集外的 fiber 记录不变，它们依赖的键的绑定与拥有者不变、拥有者也在波及集外，新 fiber 都由波及集内的 fiber 经 spawn 传下来。第 3.3 节担心的守卫 `relied` 没有出现：L1 只说波及集外不动，不说波及集内能走完。
- **含反应**（[theories/ReachReact.v](../../theories/ReachReact.v) 的 `reach_L1_react`、`reach_react`）。执行中可以夹着任意多次反应，每次按一个输入算，波及集是它的处理组件的（`ConeR`，由 γ₁ 和实际发生的反应 `FiredIn ls` 决定）。反应者本身不进波及集：它仍是 Active、视图不变，只是撤销列表上多了 spawn 项（`Grown`）。代价是 `FeedsR` 沿反应也传递，没有反应发生时比 `ConeN` 略大。
- **中途输入、起点不落定**（[theories/ReachMulti.v](../../theories/ReachMulti.v)）。执行中可以在任何时刻施加输入（`MRun`），种子放大为 `SeedM`：输入作用的 fiber，以及起点上可能被执行中插入的组件（`SeedC`）喂到的 fiber。插入只允许 `SeedC` 中的组件，撤除、重启、复位只作用于不在波及集外的 fiber。`outside_frozen_multi`、`reach_L1_multi`；起点不落定时把不落定的 fiber 也放进种子（`reach_L1_unsettled`），这就是第 3.4 节"取所有在途输入的波及集之并"。
- **中途输入与反应合在一个执行里**（[theories/ReachMR.v](../../theories/ReachMR.v)）：`outside_frozen_mr`、`reach_L1_mr`、`reach_L1_mr_unsettled`，波及集是 `ConeR`，种子是 `SeedX`。

**L2**（[theories/ReachState.v](../../theories/ReachState.v) 的 `owner_frame`、`free_frame`、`reach_L2_L3`），分两条。其一，γ₁ 中拥有者在波及集外的绑定，pid 与拥有者在整段执行中不变。其二，一个键若没有任何从波及集出发、经 spawn 可达的组件声明它（`ReachDecl`），它的绑定在整段执行中完全不变，值也不变。反过来读：绑定只被这样的组件的 fiber 改动。只有第二条要起点满足 `Decl`。证法是逐步保持的不变式（`SInv`，第二条再加 `FInv`），没有另立框架关系。

**L3**，三种形式。

- **度量形式**（`measure_frame`）。终止度量（`Termination.Phi`）按秩做字典序，不是步数。波及集外每个 fiber 对度量的贡献（`contrib`）在整段执行中不变，每一步都在走步 fiber 的秩上降低度量（`phi_drop`），走步者在波及集内（`run_steps_inside`）。所以执行的长度只由波及集支付。
- **按秩的数值界**（[theories/ReachCost.v](../../theories/ReachCost.v) 的 `reach_L3_bound`，一般形式 `cost_bound`）。从落定的 γ₀ 施加一个输入得到 γ₁；取覆盖 γ₁ 上波及集的名字列表 Z，A ≥ Kb 是 Z 中 fiber 撤销列表长度的上界。那么从 γ₁ 出发的任何一段生命周期执行，步数不超过 Lb(c, Rb+1)，其中 c(r) 是 Z 中秩为 r 的 fiber 个数，M = 2A + 6Kb + 24，Lb(c, 0) = 0，Lb(c, r+1) = Lb(c, r) + M·c(r) + Lb(c, r)·M·(c(r) + Lb(c, r))。界与波及集外有多少 fiber 无关；Rb 只要界住 Z 中 fiber 的组件及其经 spawn 可达的组件的秩（`HbZ`，第二轮审查 R2、第四轮 RC4）。证法按秩归纳（`at_rank`）。这个界很粗，按秩每层平方一次。
- **按 fiber 的界**（[theories/ReachFiber.v](../../theories/ReachFiber.v)），对应论文定理 73 的 S(n) ≤ (K+3)(V(n)+1)。`fiber_bound`：fiber n 走的步数 S(n) ≤ Cy·(V(n)+2) + 2(A−Kb)，V(n) 是 n 的 target 变了的步数，Cy = 3Kb + 4 是一个加载周期（开始、至多 Kb 个效应步与结束、转向或离开、至多 2Kb 个撤销步、卸载完）。多出的一个周期与 2(A−Kb) 付的是起点：n 可能正在周期中间。`turns_lower`、`fiber_lower`：target 的每次变化都发生在秩更低的 fiber 的一步上。`turns_pre_le`、`fiber_pre`：照论文只数 ≺ 前驱，S(n) ≤ Cy·(Σ_{m≺n} S(m) + 3) + 2(A−Kb)，与论文的递归同形（只对执行开始时已分配的 fiber）。常数比论文大，因为论文把卸载算一步，这里每个撤销项一步。逐 fiber 的界不要秩，只要组件不在自己之上（`Hab`）。

**L5**（[theories/ReachTight.v](../../theories/ReachTight.v) 的 `reach_L5`）。紧性对静态波及集不成立："可能提供"与"可能 spawn"会把实际不受影响的 fiber 也算进来。所以 L5 针对**实际波及集** `ConeA`：从 γ₀ 的绑定与父子关系读出，含被重启的 fiber、依赖它们所绑定的键的 fiber、以及它们的子；`cone_actual_in` 说它包含于静态波及集。定理：重启之后，任何一段走到静止的执行（可以夹着反应），都不可能让 `ConeA` 中原本 Active 的 fiber 始终不变（有反应时是始终 `Grown`）。撤除同样成立（`reach_L5_dispose`），插入与复位时结论空真（`reach_L5_idle`）。起点只要 `ConeA` 中的 fiber 落定；不要 `TotalProv`，只要 `Above` 良基。证明对 `ConeA` 归纳，关键正是第 3.3 节担心的守卫：依赖者若始终不动，它仍解析着提供者的 provision，`held` 拦下提供者的每一个撤销，提供者卸载不完，静止状态却是落定的，矛盾。

**含反应的 L2、L3**（[theories/ReachStateR.v](../../theories/ReachStateR.v) 的 `state_frame_react`、`reach_L2_L3_react`、`measure_frame_react`）。L2 的两条照旧，"从波及集出发可达"换成经 spawn 与反应可达（`ReachDeclR`）。L3 只说度量在哪里不动：波及集外、没有发生过反应的 fiber，贡献不变；反应会在撤销列表上压 spawn 项、抬高度量，所以含反应的执行谈不上"由谁支付"。

**L4**。每个 fiber 名至多 `L-Begin` 一次（不限于波及集：波及集外的 fiber 由 L1 根本不走步）。结果按条件列如下：

| 组件体 | 输入与起点 | 调度 | 结果 |
|---|---|---|---|
| 无 spawn | 单个输入，起点落定 | 任意 | 成立：`ReachOnce.reach_L4`（允许失败，不要 `TotalProv`）；单个反应作输入同样成立（`reach_L4_react`） |
| 无 spawn | 单个输入，只有波及集内落定 | 任意 | 不成立：`ReachTwiceLocal.twice_local` |
| 无 spawn | 多个输入在途 | 任意 | 不成立：`Counterexamples/ReachTwice.v` 的 `two_inputs` |
| 无 spawn | 任何可达状态 | 存在一种 | 成立：`ReachExists.reach_L4_exists`、`reach_L4_reachable`（"先拆后建"） |
| 无 spawn | 满足 `TInvW` 的任何状态 | 先拆后建（`TFirst`） | 成立：`ReachExists.reach_L4_tfirst` |
| 无 spawn | 满足 `TInvW` 的任何状态 | 按秩（`RankOK`） | 成立：`ReachRank.reach_L4_rank`；秩最低者先走 `reach_L4_lowest` |
| 有 spawn | 单个输入，起点落定 | 任意 | 不成立：`Counterexamples/ReachSpawn.v` 的 `twice` |
| 有 spawn | 多个输入 | 按秩 | 不成立：`ReachSpawn.twice_rank`、`ReachRankSpawn.rank_spawn_twice` |
| 有 spawn | 单个输入，起点落定 | 任意，但执行安全（`SafeRun`） | 成立：`ReachSafe.reach_L4_safe`；没有加载失败 `reach_L4_nofail`；反应作输入 `reach_L4_react_safe`；先拆后建 `reach_L4_tfirst_safe` |
| 有 spawn | 满足 `TInvW` 的任何状态 | 耐心（`Patient`） | 成立：`ReachPatient.reach_L4_patient`；存在形式 `reach_L4_exists_spawn`、`reach_L4_reachable_spawn` |
| 键卫生（keys/） | 单个输入（重启），起点落定 | 耐心；或耐心加 rt.js 的 `providersFirst` | 不成立：`KeysPatient.Counter.twice_patient` |
| 键卫生（keys/），有 spawn | 满足 `KTInv` 的任何状态（可达状态都满足） | 耐心且受保护（`KPatient`） | 成立：`KeysPatient.kreach_L4_patient`；实例 `Counter.guarded_once` |

- **单输入为什么成立**（`reach_L4`）。以起点 n₀ 自己的 `L-Begin` 为界分两段。之前是下行段（`DInv`）：没有 fiber 在加载，可见绑定只减不增，n₀ 以外谁也不能开始；每个"在下行"的 fiber 都有一个秩更低的原因（`cause`），n₀ 回到 Inactive 时对秩归纳得没有别的 fiber 在下行（`no_down`）。之后是上行段（`UInv`）：每个 Active 或 Loading 的 fiber 的 target 都等于视图，开始过的 fiber 不会回到可开始的状态。
- **多输入为什么不成立**（`two_inputs`）。第一个输入还没落定，第二个输入就让依赖者的提供者离开；在提供者走 `L-Leave` 之前，依赖者可以对着旧实例开始，随后 divert、再开始一次。起点只要求波及集内落定也不够（`twice_local`）。
- **按秩**：fiber 只在秩比它低的 fiber 都不能 `L-Leave` 时开始。证明取不变式 `Hold`：牢固（`Firm`：Active、target 等于视图、解析到的提供者也牢固），或注定失效（`TD`，被父退役以后 target 永远是 None）。`ReachTwice.v` 的坏调度正是违反这一条。
- **spawn 为什么破坏它**（`twice`）。无 spawn 时，加载中的 fiber 失败不会拿走任何可见的东西；有了 spawn，它的子 fiber 可以在它加载期间就 Active，它一回卷，可见绑定就少了。按规范名计数也救不了。两条恢复的路：排除持有子 fiber 的加载失败（安全的执行，`twice_unsafe` 说 `twice` 不安全），或限制调度为耐心的（只在没有别的生命周期步可走时才开始，`twice_not_patient`、`twice_rank_not_patient`，第二轮审查 R6）。
- **键卫生下的 L4**（[keys/theories/KeysPatient.v](../../keys/theories/KeysPatient.v)）。导出名的选择取当时唯一最高优先级的可见候选。依赖者若在更高优先级的导出者还没上来时开始，就选中低的；那个导出者变成 Active 以后，依赖者的选择过时，只好离开再开始一次。EDSL 的静态诊断在 rt.js 上对照时（[EDSL.md](../../edsl/EDSL.md) 第 19 节）先查出这一点。耐心挡不住（`Counter.twice_patient`：P 导出 z，H 依赖 z、以优先级 1 导出 svc，L 以优先级 0 导出 svc，D 依赖 svc；落定以后重启 P，H 跟着下去，D 先开始，选了 L）。rt.js 的修补 `providersFirst`（有更高优先级的导出者 Inactive 且有 target 时先不开始）在同一条执行里也放行：那时 H 在等 P，没有 target。
  `KPatient` 在耐心之外要求：`L-Begin n` 时，n 与每个 Active fiber 都受保护（`Guarded`）。它们依赖的每个导出名 y 上，凡是还可能变成 Active 的 fiber（不 Active、没失败，`Pending`），连同它可能 spawn 出的组件（`KReach`），要么不导出 y，要么导出的优先级严格低于某个在场的候选（`Unthreat`）。于是候选只增不减，新增的都在顶之下，没有选择会过时；扩展步就是核心步（根的 `X-Begin` 先选好选择），`ReachPatient` 的不变式 `PInv` 按每一步当前状态的表 `progG γ` 带过去。前提只多了按原始名字算的秩（`KAbove`）及其上界。保护所有 Active fiber 这一条是为第一次开始：起点上 Active 的 fiber 可能受威胁，它日后离开会带走在它之后开始的依赖者。
  这个条件只保安全。一个永远上不来的导出者（它自己的依赖缺着）会让它导出的名字一直不受保护，依赖这些名字的 fiber 在 `KPatient` 下永远不开始；若某个 Active fiber 受这样的导出者威胁，一切开始都被挡住。所以没有 `patient_exists` 那样的存在定理，`Counter.guarded_once` 只说明前提在一个实例上都能满足。把"还可能变成 Active"收窄到真正有望上来的导出者、从而得到活性，还没做。rt.js 的耐心调度已改用这个条件，挡住所有开始时照常开始并计数（EDSL.md 19.2）。不 spawn 时条件可判定，检查器是 `kpatient_b`（`kpatient_b_sound`）。

**真实 Cordis 满足哪一种条件**（两个 Cordis 都如此。实验在上游 `2d9c081` 与 dsh `fcc0ad4` 上跑；代码按上游 `8dece7f` 与 dsh `9e7a095` 核对过，结论不变）。

- Cordis 没有全局调度器。一个 fiber 的依赖全部可解析时就立刻开始加载，不管别的 fiber 是否还在加载或卸载（上游的 `_notify`、`_advance`、`_load`，上游 `fiber.ts:644-709`、`929-937`；dsh 的 `_refresh`、`_setEpoch`，dsh `fiber.ts:639-668`）。所以它既不保证耐心，也不保证按秩。安全也不由它保证：插件先 spawn 子 fiber、后加载失败，执行就不安全。
- 两个 spawn 反例都在真实 Cordis 上复现了（[checker/reach/](../../checker/reach/README.md)）：`twice` 与 `twice_rank`，D 都开始了两次。2026-12-23 在上游 `8dece7f` 与 dsh 的 Cordis 4.2.1（dsh `9e7a095`）上重跑，结果相同；脚本已移到 [cordis-check](https://github.com/alpha-beta-eta/cordis-check) 的 `core/reach/`。
- 所以对 Cordis 能直接用的只有两条：无 spawn 时单输入的 `reach_L4`；含 spawn 时单输入且没有持有子 fiber 的加载失败的 `reach_L4_safe`。耐心与按秩的版本只能作为对 Cordis 的建议：若要保证每个 fiber 至多开始一次，`L-Begin` 要等到别的生命周期步都走完。
- 多输入的反例 `ReachTwice` 在 Cordis 上走不出来：提供者离开 ACTIVE 时 Cordis 同步通知依赖者（上游 8dece7f `fiber.ts:711-727`，dsh 9e7a095 `fiber.ts:609-622`），演算里"目标已失去、还没 `L-Leave`"的窗口不存在。例外是上游的 UPDATING：更新处理器还没返回时窗口重新打开（8dece7f `fiber.ts:500-502`、`:644-646`、`:808-815`）（dsh 的 Cordis 没有 UPDATING）。Fresh 的对应情况见 [PROPERTIES.md](PROPERTIES.md) 第 2.5 节。

### 3.3 为什么应当成立

动手之前的论证：论文定理 73 的证明 (B) 已经用到了关键的一点，一个 fiber 的 target 只读它的 `τ`、提供者的生命周期状态、以及提供者表的定义域，从不读绑定的值。按步归纳：波及集外的 fiber，其 deps 的提供者都在波及集外，父也在集合外，所以它的 target 只读波及集外的字段；这些字段没变，它的 target 就不变，它在 γ 中静止，就没有规则可用。担心的难点是守卫 `relied`：波及集内的提供者能不能卸载，取决于依赖者；但依赖者按定义也在波及集内，这个读取不跨出集合。L2 原计划照 seL4 的完整性证明（Sewell 等，ITP 2011）定义框架关系，再由传递性提升到整段执行。

结局：L1 正是按这个论证证的，守卫在 L1 里根本没有出现，却成了 L5 证明的关键；L2 用的是逐步保持的不变式，没有另立框架关系（3.2 节）。

### 3.4 要处理的情形

- **反应。** `O-React` 是外部输入，每个反应各自作为一个输入，有自己的波及集。已做（`ReachReact.v`、`ReachStateR.v`、`ReachTight.v`，3.2 节），没有用到 `ReactConf.v`：L1 只需要一步反应的形状。L4 里单个反应作为输入时成立，中途的反应算作多个输入。
- **惯性宿主。** 论文 §4.4 的 Asynchrony：落地的 L-Divert 仍是波及集内 fiber 的步，不影响 L1。
- **起点不静止。** 波及集取所有在途输入的波及集之并。已做（`ReachMulti.v`、`ReachMR.v`）：起点上不落定的 fiber 放进种子。
- **扩展。** 可选依赖：一个键**出现**也会让声明它为可选的 fiber 重载，第 2 条要把可选依赖算进去。交集生命期：效应同时是父和提供者的波及对象。键卫生：私有名只在子树内解析，波及集可以更小。这几条都没有做。

## 4. 缺口二：坏插件的波及范围（旧性质的局部化）

### 4.1 闭包

对 fiber 集合 U，若 U 对"提供者"和"父"封闭（论文定义 74 的支持关系 ◁ 向下封闭），称 U 为**依赖闭的**。另记 `Foot(U)` 为 U 提供的键，以及所有在这些键上做操作的 fiber，不论其是否在 U 中。

### 4.2 陈述

- **C-loc（合流按闭包）。** 设 U 依赖闭，U 的组件满足秩与 `TotalProv`（原计划还有 `Bounded`，证出的版本不要），并且 `Foot(U)` 中相遇的操作对都被 `Covers` 覆盖，两个终态在 U 上都没有失败。那么两次执行（相同输入）的静止终态，在 U 的 fiber 和 U 提供的键上 `AgreeL`，无论 U 外的插件是否失败、是否违反义务。这是假设—保证的形式，对外部只假设安全性质：外部在 `Foot(U)` 上的操作被覆盖，并且只通过声明的操作改动 U 的绑定。Abadi 与 Lamport 指出只有安全性的环境假设才能组合，seL4 的完整性也是这种主观形式：定理只对良构主体成立，其余主体任意。
- **F（失败即缺席）。** 在 errors/ 的义务下，含失败集合 F 的静止终态，在 F 的波及集之外，与"从输入中去掉 F 中的根"的静态组装一致；F 的波及集之内，失败的 fiber 和依赖它的 fiber 都不活跃。这修正了 §1.3 指出的论文那句话：两种调度的差别是失败 fiber 的波及集。非形式的先例是构建工具的 keep-going：GNU make `-k` 的文档写"the target that failed, and those that depend on it, cannot be remade, the other prerequisites of these targets can be processed all the same"，Bazel、Nix 措辞相同，但都没有定理。
- **Live-loc（活性按闭包）。** 设 U 依赖闭且满足 `Bounded` 与秩。分三层陈述：
  1. 不需要公平性：任何执行中 U 的 fiber 走的步数有界（证出的 `finitely_many_U` 只说不会无穷多次，不给界；按 fiber 的界见 `ReachFiber.fiber_bound`）；
  2. 局部无死锁：U 中还有未落定的 fiber 时，某个 U 中 fiber 的生命周期动作可走，或者某个依赖 U 的外部 fiber 的退出动作可走；
  3. 对每个 fiber 的每个生命周期动作加**弱公平**（TLA 的 WF），则 U 中每个 fiber 最终落定，并保持落定，直到下一个输入到达。
- **Rec-loc（恢复按 fiber）。** `summary_recovery` 已经按 fiber 陈述，`Covers` 也是按键的；只剩 `Revertible` 要求所有操作 `WellBehaved`，可收窄到该 fiber 的撤销项所在键上的操作，以及与它们相遇的操作。

**状态。** 四条都已证，形式与上面的陈述有出入：Live-loc 的三层都比原陈述窄（第二轮审查 I3、I4），C-loc 的服务状态部分要求 `Foot(U) ⊆ U`（见本节末）。

- **F**（[theories/FailAbsent.v](../../theories/FailAbsent.v)）。在落定状态上，没有失败的 fiber 是否 Active，恰好由 `predict` 对"有未失败 fiber 的组件"的列表给出（`live_comps`、`predict_failed`）：失败的 fiber 像从没插入过一样被略去。
  - `fail_absent`：含失败的落定状态，与组件恰为未失败组件、并且没有失败的落定状态，在活跃与否上一致。后者就是"去掉失败的根"的静态组装。
  - `fail_two`：两个组件相同的落定状态，各自可以有不同的 fiber 失败；在两边失败组件的波及集（`Locality.Cone`）之外，没有 fiber 失败，活跃与否一致。这就是第 1.3 节对论文 §4.4 那句话的修正。
  - `fail_dependent`：声明了某个键、而这个键只可能由失败的 fiber 提供，那么这个 fiber 不活跃。
  - 定理只讲落定状态，所以不论失败从何而来都成立，不需要放在 errors/。只覆盖活跃集合，没有覆盖绑定与服务状态。
  - **局部版本**（[theories/FailLoc.v](../../theories/FailLoc.v)）。`FailAbsent.v` 的前提是全局的（整张表有秩，每个装着的 Active 组件都完整提供，审查 I1），一个无关插件违反就用不上。局部版本只对一个对提供者封闭的组件集 U 要求 U 内的秩、状态良构、U 的 fiber 落定（失败的也算）、U 的 fiber 提供它声明的键（`ProvideOn`）；U 外什么都不要求。结论对 U 的 fiber 陈述（`predict_failed_loc`、`fail_frame_loc`、`fail_absent_loc`、`fail_two_loc`、`fail_dependent_loc`），全局版本是特例（`failok_global`）。`Examples/FailLocEx.v` 用审查 I1 的反例表：全局 F 用不上，取 U 为无辜组件时局部 F 成立（`innocent_agrees`）。
- **C-loc 的活跃部分**（[theories/ClosureLoc.v](../../theories/ClosureLoc.v) 的 `closure_agree`）。只对 U 作假设：U 对提供者封闭，U 内提供者的秩低于依赖者，状态良构，U 的 fiber 落定、没有失败，并持有它声明提供的每个键的 provision 项（`LocalOK`）。U 外可以失败、卡在加载、无界、provision 不完全、没有秩。两个这样的状态，只要 U 的组件出现的相同，U 的每个 fiber 活跃与否就一致；只可能由 U 提供的键（`UKey`），绑定也一致（`closure_binds`、`closure_unbound`）。对可达状态，`closure_agree_run` 只要求 U 的 fiber 落定、没有失败（`URest`），以及 U 上的 `TotalProv` 与秩。
- **C-loc 的服务状态部分**（[theories/ClosureProj.v](../../theories/ClosureProj.v) 的 `closure_state`）。U 对提供者与共同提供者封闭，对 spawn 双向封闭，并且 `Foot(U) ⊆ U`。义务只对 U 要求：`TotalProv`、U 内的秩、U 的两个组件之间的操作对被覆盖（`CoPairU`），服务层的 `WellBehaved`、`UniformInv`、`TokIrr` 也只对 U 的组件体里出现的操作要求（`OpU`，审查 I5）。两次执行从初始状态出发，U 留下的根组件序列相同（U 外的输入可以不同），终态中 U 的 fiber 都落定、没有失败（`USettled`），那么两个终态在 U 上 `AgreeL`：U 的 fiber 按规范名一一对应，活跃与否相同，绑定下的服务状态相等。
  - 证法是投影（`proj`）：只保留 U 的 fiber、它们拥有的绑定、计数器与日志。U 的 fiber 走一步，在把 U 外组件换成空组件的程序（`progU`）里从投影出发也能走（`sim_step`）；U 外的 fiber 走一步，投影只是计数器变大、多出日志（`frame_step`）。最后直接套用核心的 `final_agree`。为此核心合流证明改成只对组件体里出现的操作要求服务假设（`Recovery.OpUsed`）。
  - 终态落定不必假设（`closure_quiet`）：只要终态在 U 及其上方（`Up`）的 fiber 上静止，并且这些组件有沿 `Above` 递增的秩，U 的 fiber 就落定。依赖 U 的外部 fiber 可以推迟 U 的卸载，所以秩要往上覆盖。证明把 `quiet_settled` 局部化（`quiet_settled_on`）。U 的 fiber 没有失败仍是假设，因为失败取决于操作的结果，不取决于调度。
  - 含反应的版本是 `closure_stateR`：两次执行可以发生任意反应，再加上 U 中规范名相同的 fiber 留下相同的存活反应（`RxMatchU`，U 外不要求）。
  - **原陈述要改的一处。** 原陈述让 U 外的 fiber 在 `Foot(U)` 上做操作，只要求被 `Covers` 覆盖。但 U 外的插件不受义务约束时，可以一次执行中成功、另一次中失败：成功时它在 U 的键上做的操作留在终态里，失败时随卸载撤销，U 提供的键的服务状态两边就不同。所以要求 `Foot(U) ⊆ U`：在 U 提供的键上可能做操作的组件都算进 U。只读这些键的外部依赖者不必进 U。另外两条封闭也用得到：与 U 的组件提供同一个键的组件在 U 中（否则投影后冲突检查变松），U 外的组件不能创建 U 的组件（否则 U 外的一步会改变投影）。
- **Rec-loc**（[theories/RecoveryLoc.v](../../theories/RecoveryLoc.v)）。取 fiber n，组件为 cn，再取一个包含 cn 可能做操作的每个键的可判定键集 kn。对服务只要求：kn 中的键上任何组件可能做的操作都 `WellBehaved`；cn 的操作与其他组件在同一个键上的操作在不同令牌下撤销独立，但 cn 依赖而对方提供该键的操作对除外（`CoversN`）。结论与 `summary_recovery` 相同（`summary_recovery_loc`），并且在 kn 之外，真实存储与影子存储逐字相等（`recovery_loc_from_init`）。n 只要在执行中某一刻以 cn 出现过就行（`recovery_loc_seen`）；另有 `recovery_exact_loc` 与逐键的 `recovery_key_loc`。
  - "只在操作之后"的版本：`RecoveryAfterLoc.recovery_loc_after` 对 kn 内的键要求 `CoPairD` 对在操作之后的状态上撤销独立（第四轮 RE7），靠新不变式 `StateInvLoc.OrdInv`（同一绑定上依赖方的项都排在提供方之后）。再收窄到 cn 参与的操作对不行：`RecoveryLocPair.loc_pairs_not_enough`。
  - 原陈述说收窄到"该 fiber 的撤销项所在键上的操作"；撤销项随执行变化，这里取它的静态上界。`RecoveryDep.v` 是另一个方向的收窄（去掉依赖者对提供者的那一类操作对），已经并进 `CoversN` 的例外（`coversd_coversn`）。
- **Live-loc**（[theories/LiveLoc.v](../../theories/LiveLoc.v)）。U 对提供者、共同提供者封闭，对 spawn 双向封闭，不要 `Foot(U) ⊆ U`；`Bounded` 与秩只对 U 要求。
  1. `finitely_many_U`：任何一条生命周期执行中，U 的 fiber 只走有限步，不需要公平性，U 外的 fiber 可以一直走。度量是 `Termination.v` 的度量，取在投影上：U 的一步让它下降，U 外的一步不改它。这一层仍要 U 有界（度量是数值的 `Phi`，没有换成 `TermWF`）；U 内秩有上界不能去（`LiveLocBound.live_loc_needs_bound`）。原陈述要步数的界，这里只说有限；按 fiber 的界见 `ReachFiber.fiber_bound`。
  2. `local_progress`：对任何向上封闭的组件集 P，P 要么落定，要么 P 中某个 fiber 有生命周期动作可走。比原陈述窄：外部依赖者进入卸载后，它的撤销还可能等它自己的依赖者，这条链一直往上走，所以整个上方要算进 P。
  3. `eventually_settled`：U 两个方向都封闭时，在对 U 公平的调度下（`FairU`，可由按动作的弱公平 `WFair` 推出，`wfair_fairU`、`eventually_settled_wf`），U 在某个时刻落定，不论 U 外怎么运行。关键是 `out_persist`：U 外的一步不会关掉 U 中已经可走的动作。原陈述的后半句"保持落定"也已证（`stays_settled`，合起来是 `settles_for_good`），只要第 1 层的封闭条件。

### 4.3 说明

- C-loc 里 `Foot(U)` 必须包括 U 外的 fiber：U 外的插件在 U 提供的键上做操作，会改变 U 中 fiber 读到的值，这部分相遇检查省不掉。按依赖闭包取 U，按状态取的范围要大一些。（证明时改成把这些插件都算进 U，即 `Foot(U) ⊆ U`，理由见 4.2 节末。）
- Live-loc 是唯一需要新成分的地方。没有公平性，一个无界的插件可以一直占住调度，U 中的 fiber 永远轮不到。van Glabbeek 与 Höfner 的 Cateline 例子（巴黎有人吃可颂，伦敦有两人无休止地互相打电话）正是这个情景。
- **守卫让 U 外的依赖者能阻塞 U。** U 只对提供者与父封闭，U 中的提供者 u 卸载时却要等 U 外依赖它的 fiber o 先离开。这就是第 2 层要把"依赖 U 的外部 fiber 的退出动作"算进去的原因。在我们的规则下，o 的退路都有界：u 进入 Unloading 后 o 的 target 变了，`L-Divert o` 一直可走（`Calculus.v` 中 `LDivert` 只要求 target ≠ 视图）；撤销项有限；u 不可见期间 o 不能重新 `L-Begin`。所以按动作的弱公平就够了，不必要求 o 有界。（这一情形没有证：`eventually_settled` 的前提让 U 外没有依赖 U 的 fiber，那里弱公平的用处只是 U 外的 fiber 可以一直占住调度。）惯性宿主是例外：那里 `L-Divert` 只能在当前迭代落地后发生，一个无界加载的 o 可以永远不离开。这时要么要求依赖 U 的外部 fiber 满足 `Bounded`，要么只陈述 U 不必卸载的输入。这在演算里不成问题：`L-Divert` 只要求 target 与视图不同（`may_step` 只拦 `PDone`），`Prog` 是归纳类型，每段加载都有尽头，演算里的惯性问题因此不出现。严格的惯性宿主是 Cordis 层的问题，宿主代码可以不停，演算写不出来，所以这一条只作对 Cordis 的提醒，不再证。终点合流 C-loc 只比较静止状态，不受这个问题影响。
- **全局终止不是 lock-free。** 定理 73 说每个执行都有限，比 lock-free 强：后者允许无穷执行，只要总有某个调用完成。所以 `Ext/ESR.v`"不需要公平性"的确切含义是"所有执行都终止"，更接近整个系统的有界 wait-freedom。Live-loc 需要公平性，类似 starvation-freedom：wait-free 能不要公平性，是因为它只数进程自己的步；需要等别的 fiber，才需要公平性。
- F 与 C-loc 的关系：F 可看作 C-loc 在"U = 失败集合的波及集之补"上的特例，再加上与静态组装的比较。
- F 与监督者：`Ext/Supervisor.v` 的 `sup_rest_for_one` 已经说，在无失败的终态，声明的键都由 Active fiber 提供的 fiber 是 Active，所以重启一个提供者会把依赖者带回来，监督者不必点名。那是终点上"该回来的都回来了"；F 补的是另一半："不该受影响的从没受影响"，并且允许终态有失败。

## 5. 缺口三：插件集合上的单调性

把缺口一的终点读成静态的形式。记 `A(S)` 为组件集合 S 的静态组装（`Predict.v` 的终态 Active 集合与绑定）：

- **M0（预测单调）。** `Predict.v` 的 `act` 对组件列表单调：L ⊆ L' 时 `act L j c` 蕴含 `act L' j c`。`act` 读成 Datalog 是 `active(c) :- ⋀_{k∈deps c} ∃c'. provides(c',k) ∧ active(c')`，全称量词只跑过规则自己声明的键，是一个正程序，所以**无条件**单调，有冲突也成立。
- **M1（加入）。** 若 S ⊆ S'，且 S' ∖ S 的组件与 S 的组件没有 provision 冲突，则 `A(S)` 中 Active 的 fiber 在 `A(S')` 中仍是 Active，并且在 S' ∖ S 的波及集之外，两者的绑定相同。由 M0 加上无冲突时实际组装等于 `predict`（`predict_settled`）得到。
- **M2（移除）。** 记影响集 Is(P,S) = {c | c 在 `A(S)` 中 Active，在 `A(S ∖ {P})` 中不 Active}，要证 `Is(P,S) ⊆ Cone(P)`，并且 `A(S ∖ {P})` 在 Is 之外与 `A(S)` 相同。这是 Abate 等（ESEM 2009）强依赖与影响集的对应物；他们对"每个含 p 的健康安装"量化，我们的组装唯一，量化退化成差。唯一提供者、`TotalProv` 下 Is 应等于波及集中原本 Active 的部分。
- **M3（开放世界检查）。** 照 Cardelli 引理 5-11 的形状（POPL 1997）："S 检查通过，P 检查通过，S ⇔ P，则 S ∪ P 检查通过"，其中 ⇔ 是 P 声明的键与 S 的提供一致、二者的提供不相交；Cardelli 的导出不相交正是无提供冲突。再单独加上 Cardelli 没有的两条：S ∪ P 的组装在 P 的波及集之外等于 S 的组装（由 M1）；增量组装等于从头组装（由合流与静态组装）。OSGi Resolver 按构造保留已有连线，却不保证后一条，可作对照。`ProvCheck` 已经把 `TotalProv` 化成逐组件的检查，`Bounded` 本来是逐组件的；秩与 `Covers` 需要链接期检查，二者都可以只针对 P 涉及的键增量计算。

非单调不在 `predict` 里，而在实际执行的组装里：核心中两个组件提供同一个键时，后提供者以 `EConflict` 失败，谁后提供取决于调度。这正是 CALM 所说"需要知道全体"的那一类非单调，冲突检查要知道全部提供者。冲突因此是 M1 唯一的例外，这条边界也由此变得精确。keys/ 中冲突按优先级解析成值，那是 CALM 意义上真正的"改主意"，应当单独写成一条撤回引理：更高优先级的提供者只取代同名键上的低优先级者，波及范围是被取代者的波及集。它不是削弱后的 M1。

M1、M2 与合流放在一起就得到 L1 的终点版本；L1 本身比它们强，因为它还排除了中途的扰动。

**状态。** M0–M3 都已证。

- **M0–M2**（[theories/Locality.v](../../theories/Locality.v)）。M0 是 `act_mono`。框架性质 `act_frame_in`：两个组件列表在 P 之外一致，则 P 的波及集之外预测相同（波及集可以只取列表内的组件，`ConeIn`）。M1 是 `add_keeps` 与 `add_frame`。M2 是 `remove_only_off`、`remove_frame`、`impact_in_cone`；`cone_off` 与 `impact_exact` 是精确版本：每个键在列表中至多一个提供者时，移除 P 关掉的恰好是 P 波及集中原本为开的部分，这是 L5 在静态组装上的形式。`settled_frame` 经 `predict_settled` 把框架性质搬到实际状态。`impact_in_cone` 的结论带双重否定，因为 `Cone` 的成员关系不可判定；它的逆否 `remove_frame` 没有这个问题。
- **原先留下的两处**（[theories/LocalityBinds.v](../../theories/LocalityBinds.v)）。绑定：`settled_frame_binds`，一个键若所有可能的提供者都在波及集外，两个落定、无失败、组件在 P 之外一致的状态绑定情况相同，拥有者是同一组件的 fiber（就是 `ClosureLoc.closure_binds` 取 U 为波及集的补）。绑定下的服务状态是 C-loc 服务状态部分的事。按实例移除：`remove_one`、`remove_one_dup`。
- **M3**（[theories/OpenWorld.v](../../theories/OpenWorld.v)）。义务对一个组件列表陈述（`CheckedIn L`）：`ProvOK`、L 内的秩及其上界、L 内两个组件的操作对被覆盖。
  - 相对化：L 通过检查、对 spawn 与反应封闭、输入只插入 L 的组件，那么合流与静态组装成立，与表中其余组件无关（`open_confluence`、`open_static`）。
  - 链接：S 通过、P 通过、S ⇔ P，则 S ++ P 通过（`link_checked`、`link_confluence`）。⇔（`Compat`）只涉及 P：S 的组件既不依赖 P 的新组件提供的键，也不由它们创建；S 与 P 的组件在同一个键上的操作对被覆盖。提供不相交不进 ⇔：根的冲突插入被 `O-Insert` 拒绝，spawn 的冲突是失败，合流定理排除。
  - 增量组装等于从头组装（`incremental`），直接由合流得到。"S ∪ P 的组装在 P 的波及集之外等于 S 的组装"就是 `Locality.settled_frame`。

## 6. 不属于这个缺口的

- **装上再卸掉等于没装。** 由 `static_assembly` 直接得到，已写成具名推论 `Dynamic.back_to_old`（见 [PROPERTIES.md](PROPERTIES.md) 第 5 节）。
- **插件之间观察上的无干扰**（P 读到的值只取决于它的依赖闭包）。在共享可变服务上不成立：执行过程中别人对键 k 的操作会改变 P 读到的值。它只在冻结读取的贡献模型下成立（`Services/FrozenContrib.v`），适合作为贡献模型的性质，不放进核心。论文定理 80 之后也说明了它只讲状态，不讲沿途的 emission。

## 7. 次序与落点

| 步 | 内容 | 落点 |
|---|---|---|
| 1 | M0、M1、M2 | `Locality.v`、`LocalityBinds.v` |
| 2 | L1，含 spawn；中途输入与不落定的起点 | `Reach.v`、`ReachMulti.v` |
| 3 | L2、L3、L5 | `ReachState.v`、`ReachCost.v`、`ReachFiber.v`、`ReachTight.v` |
| 3' | L4 | `ReachOnce.v`、`ReachExists.v`、`ReachRank.v`、`ReachSafe.v`、`ReachPatient.v`；反例在 `Counterexamples/`；键卫生下的在 `keys/theories/KeysPatient.v` |
| 4 | 反应作为输入 | `ReachReact.v`、`ReachStateR.v`、`ReachMR.v`；L5 的 `ReachTight.v` 本身允许反应 |
| 5 | C-loc、F | `ClosureLoc.v`、`ClosureProj.v`、`FailAbsent.v`、`FailLoc.v` |
| 6 | Live-loc | `LiveLoc.v` |
| 7 | Rec-loc、M3 | `RecoveryLoc.v`、`RecoveryAfterLoc.v`、`OpenWorld.v` |

各步都已完成。其余事项：

- **笔记。** 按 ROUTES.md 第 2 条的约定，核心的结果进 `dsh0.rkt`，以上各条都已写入 dsh0 的"波及范围"一节。
- **对照 Cordis。** 论文算法 3（`notify`）只对 `fiber.inject` 含变动键的 fiber 调用 `refresh`，形状与 L1 一致。checker 的检测见 `checker/reach/l1.mjs`：随机组件表在上游 `2d9c081` 与 dsh `fcc0ad4` 的 Cordis 上各跑 2000 轮，没有违反，波及集外的 fiber 连 `refresh` 都没有被调用过；28 个真实插件逐个重启宿主服务，共 1428 个输入，有 1 处违反，出在 dshmarket。它在 webServer 作用域的 effect 里通过外层插件的 `ctx` 建 fiber，这个 fiber 挂在插件下面，却跟着 webServer 重启。这不是 Cordis 的调度违反 L1，而是 Cordis 允许 spawn 到别的作用域，演算的 spawn 只能建出自己的孩子；要把它纳入演算，波及集就得按建立者计算。详见 `checker/reach/README.md`。
- **对论文的建议。** L1 与 F 都已证，可以建议论文把 §5.3 的"reactivates only the dependents whose resolved dependency changed"落到一条定理上，并改正 §4.4 Failure 中"in nothing else"的说法。

## 8. 与已有调研的关系

这个缺口在 11-25 的调研里已经发现了一半，当时没有往下做。下面按报告列出对应关系，以及它们对本文陈述的影响。12-11 针对本文又做了一轮调研，结论与文献表见 [docs/research/locality.md](../research/locality.md)，上文各节已按它修改：L1 的措辞与 L5、L4 超出先例的一点、L2 的证法、C-loc 的假设—保证形式、Live-loc 的三层与守卫带来的阻塞、M0 与影响集、M3 照 Cardelli、Kramer–Magee 的改正。

### 8.1 增量计算与构建系统（[docs/research/incremental.md](../research/incremental.md)）

- **最小性。** 第 1 节引 Build Systems à la Carte 的定义 2.1：每次构建每个任务至多执行一次，而且只执行传递依赖于已改变输入的任务。第 3.3 节的结论是演算"无对应定理"。这条定义正好拆成本文的两条：后半句"只执行传递依赖者"是 L1，前半句"至多一次"是 L4。L1 可以看作最小性在一个有共享可变状态、有撤销的模型上的对应物。
- **纵向与横向。** 第 3.4 节把整体重载分成两层：纵向，一个 fiber 撤销整个累加器；横向，受影响的是提供者的整个上闭包。本文只讨论横向，L1 说横向最多到波及集为止。纵向对应"只重做后缀"，即课题 B 的局部回卷，现有 `tla/Rewind.tla` 的有界模型。它与 L1 互补，在 L1 证出之后接着做最自然：局部回卷能把一个波及集内 fiber 的重载缩短，但不改变波及集本身。
- **提前截断。** 第 3.3 节与课题 C 说明核心做不到按内容截断：依赖者在提供者绑定上的写入随 `UProv` 撤销一起消失。[docs/research/recheck.md](../research/recheck.md) 第 1.1 节补充：在冻结读取的贡献服务上，依赖者的效应是一列贡献，可以改指到新 pid，所以截断的障碍只剩工程上的。对本文的影响是：第 3.1 节按"可能提供"传递的波及集，是核心的正确定义；带截断的扩展可以有更小的波及集（在内容未变的提供者处停下），那是一条扩展上的 L1，不放进核心。
- **课题 D。** 第 1 条（`view_coherent`，菱形依赖中不会出现新旧混搭）与本文无关；第 2 条就是 L4 的多输入部分，已在第 3' 步做完：按秩调度时至多一次（`ReachRank.v`）。

### 8.2 动态组件与 DSU（[docs/research/components-dsu.md](../research/components-dsu.md)）

- **quiescence 与 tranquility 主要讲时机。** Kramer–Magee 要求被改的节点及所有可能向它发起事务的节点都被动化；Vandewoude 等批评这样"被动化的范围大，打扰正常运行"，tranquility 把条件缩到直接邻居，以降低扰动。两者都是"某一刻能否安全动手"的前提（报告问题 4）。
- **改正。** 读了原文才知道，Kramer–Magee 其实说了扰动到哪里：摘要要求"cause no disturbance to the unaffected part of the operational system"，§II.A 要求管理系统从变更说明确定"a minimal set of nodes which are affected by the change. The rest of the system should be able to continue its execution normally"，并按连接图静态构造出这个集合（CPS）。但这是设计目标加一个构造，没有关于执行的定理，"最小"也没有证明。上面"代价是被动化的范围大"一句，components-dsu.md 1.1 节把它写成了 Kramer–Magee 的自述，实际是 Vandewoude 等的批评。详见 [docs/research/locality.md](../research/locality.md) 第 1.2 节。
- **对本文的意义。** DSU 文献把"低扰动"当作设计目标，却把它放在动手的前提里；L1 把它变成关于执行的定理。报告的对照表里 tranquility 一行记为"无对应，也不应该有"：把守卫放宽到只看局部，依赖者会看到被拆了一半的服务。L1 不需要那种放宽，波及集内照旧整体卸载，波及集外本来就不动。这是 L1 可以对外主张为新结果的依据之一。
- 报告同一问题还说明 BGP13、Aeolus 都按计划执行或只问可达性，不讨论任意执行的汇合，所以也没有范围性质。

### 8.3 结构化并发与监督（[docs/research/concurrency.md](../research/concurrency.md)）

- **OTP 的监督策略是范围的选择。** `one_for_one`、`one_for_all`、`rest_for_one` 决定一个子进程终止后重启谁，由用户为每个监督者选定。演算里没有这个选择：范围由依赖边决定，就是波及集。`Ext/Supervisor.v` 的 `sup_rest_for_one` 是它在终点上的形式（第 4.3 节），L1 应用到 `IRestart` 上，就是同一件事在过程上的形式。
- **Neykova 与 Yoshida（CC 2017）。** 他们从多方协议抽取进程间的因果依赖，静态计算故障后需要恢复的最小范围，在部分协议上优于 Erlang 内建的静态策略。这和本文按组件表静态计算波及集是同一个思路，可以作为 F 与 L1 的对照文献。报告是转述，引用前要读原文。
- 报告指出没有检索到 OTP 监督树（含重启强度）的完整机械化语义，所以 F 和监督者升级（已做，见 `Ext/Escalate.v`）放在一起，也有对外的价值。

### 8.4 小结

| 本文 | 已有调研 | 状态 |
|---|---|---|
| L1 | 最小性的后半句（incremental 3.3）；DSU 的低扰动目标（components-dsu 1.1） | 调研只指出没有定理；已证（`Reach.v`） |
| L4 | 最小性的前半句；incremental 课题 D 第 2 条 | 单输入、静止起点、无 spawn 时对所有调度成立；按秩调度成立（课题 D 第 2 条）；其余情形见 3.2 节的表 |
| 波及集的定义 | 提前截断（incremental 课题 C，recheck 1.1） | 核心按 pid；更小的波及集留给冻结读取上的扩展 |
| 纵向（不在本文） | 局部回卷（incremental 课题 B，`tla/Rewind.tla`） | 接在 L1 之后做了：TLA+ 版与 Rocq 版（`Ext/Rewind.v`） |
| F | OTP 策略、`sup_rest_for_one`、Neykova–Yoshida（concurrency 1.3） | 终点上"该回来的都回来"已证（`sup_rest_for_one`）；"不该动的没动"在终点上是 `fail_two`，在过程上是 L1：`Reach.v` 的执行允许失败，波及集外的 fiber 一步不走 |
