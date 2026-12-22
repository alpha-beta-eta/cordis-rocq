# 波及范围：论文与形式化共同的缺口

本文说明原始论文（arXiv:2608.25512v1，转写见博客仓库 `source/cordis_paper.rkt`）和本仓库的形式化共同缺的一类性质：**一次改动、一个坏插件，影响只到它波及的那一部分系统为止**。论文把这类性质当作动机和案例研究的结论，元理论里却没有对应的定理；我们的四层汇总定理（安全、活性、恢复、合流）也没有。本文先对照论文的主张与定理，再列出形式化已有的零散结果，然后给出三组待证的陈述和建议的次序，最后（第 8 节）对照 11-25 的调研报告：那里已经发现了这个缺口的一半（构建系统的最小性"无对应定理"），当时没有往下做。本文起初只是设计；状态截至 2026-12-16：第 7 节表里的各步都已证，各节末有说明；L3 的数值界 12-15 也已证（第 3.2 节末，按秩递归的粗界和按 fiber 的界）。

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

`Summary.v` 的四层与论文同构，前提同样是全局的：

| 层 | 前提 | 全局在哪里 |
|---|---|---|
| `summary_wf` | 无 | — |
| `summary_live` | `Obligations rank Rb` | 每条 `Above` 边降秩，秩有上界（12-21 起不要 `Bounded`，`TermWF.termination_wf`）；其中"静止即落定"只要 `Above` 良基（`summary_settled`） |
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

措辞上，L1 是**相对静态依赖关系的最小性**，与 Build Systems à la Carte 定义 2.1 的后半句对应，不宜叫"最优"：pluto 证明的 optimality 相对上一次的依赖图，依赖稳定性假设，并且按内容判断。L3 是比自调整计算更粗的界：后者按实际重算的工作计（Acar 的定理 7、Ley-Wild 等的定理 5），L3 按波及集静态求和，而波及集是实际走步集合的上近似。L5 补的是 Kramer–Magee 声称而没有证明的"最小"。文献对照见 [research/locality.md](../research/locality.md)。

L4 能不能对所有调度成立，取决于起点和输入的个数。[research/incremental.md](../research/incremental.md) 第 3.3 节说"一个 fiber 可能在一次输入后被 divert 多次"，并在课题 D 第 2 条提议只对按秩调度证明"至多一次"。按单个输入、静止起点重新检查，情况比那里说的好：

- **`IIns`**：波及集中原本 Active 的 fiber 不依赖新组件提供的键（否则那个键原本就要有提供者，插入会冲突），所以没有 fiber 离开；每个 fiber 的 target 只会从 ⊥ 变为有定义，至多 `L-Begin` 一次。
- **`IDis`**：被撤的组件的键永久消失，波及集中的 fiber 只离开、不再 `L-Begin`。
- **`IRestart`**：守卫让波及集按秩从高到低全部卸载完，提供者才撤回、重新加载。所以一个依赖者能重新 `L-Begin` 时，它看到的提供者都已是新实例，之后不再变。

据此猜测，**单个输入、静止起点时 L4 对所有调度成立**（无 spawn 时；spawn 的子 fiber 每次是新名字，要按规范名重新陈述）。这个版本已证，而且允许失败（本节末）。这一点超出了所有先例：pluto、PIE、Jane Street Incremental、Acar 的"至多一次"都靠调度器的排序（缓存、拓扑或高度队列、时间序队列），Build Systems à la Carte 明说重启式调度器不是最小的。我们靠的是守卫：它让波及集先自上而下卸载完，提供者才重新加载，起到拓扑屏障的作用。

多个输入在途时，L4 一般不成立。依赖者可能先对着一部分新实例、一部分还没离开的旧实例开始加载，旧实例随后离开，它就 divert 后重来。incremental.md 说的"divert 多次"应当就是这种情形，但还没有写出具体例子。多输入的情形分两步：

- 先给出一个两次输入交错时某个 fiber 加载两次的例子，说明 `termination` 只给出上界（已做，本节末）；
- 再看哪种形式成立：存在形式（存在一个执行满足 L4），或调度形式（按秩调度，即课题 D 第 2 条的提法）。两种都已证（本节末）。

L1 与 L4 合起来，才是构建系统最小性的完整对应物（第 8 节）。

**状态（2026-12-11）。** L1 已证，见 `theories/Reach.v`，不用公理。证出的形式比上面的不变式强，覆盖面也更宽：

- `reach_L1`：γ₀ 满足可达状态的不变式 `TInvW`（良构、`Prov`、`Inv2`、spawn 所有权，不含载入界）并且落定，施加一个输入（插入、撤除、强制重启、重置，即 `InputAt`）得到 γ₁，再从 γ₁ 走任意一段生命周期执行到 γ。那么波及集外的 fiber 在 γ 中的记录与 γ₀ 中相同，target 也相同，并且没有生命周期规则可用：原本 Active 的保持原来的视图，原本 Inactive 的不会被 `L-Begin`。`reach_changed` 是它的逆否：记录变了的 fiber 不可能在波及集外。
- 波及集 `ConeN` 在 γ₁ 上按 fiber 名计算，就是第 3.1 节的三条。spawn 已经算进去：第 2 条的"可能提供"包括组件体中可能 spawn 出的组件（`SpawnStar`、`FeedsS`），执行中新建的 fiber 一律算作波及集内（`InZ`）。所以第 7 节第 4 步只剩反应，现已完成（本节末）。
- 核心不用排中律，波及集的成员关系不可判定，所以"在波及集外"写成否定形式 `~ InZ`：不可能在波及集内。
- 证明只用一个不变式 `RInv`：波及集外的 fiber 记录不变；它们依赖的键，绑定的 pid 与拥有者不变，拥有者也在波及集外；γ₁ 中已有的 fiber 组件不变；新 fiber 都由波及集内的 fiber 经 spawn 传下来。波及集内的一步只改它自己的组件可能提供的键，依赖这些键的 fiber 按第 2 条在波及集内；它只撤除自己的子 fiber，而波及集内 fiber 的子也在波及集内。第 3.3 节担心的守卫 `relied` 在证明里没有出现：L1 只说波及集外不动，不说波及集内能走完，后者是 Live-loc 的事。
- **反应**，`theories/ReachReact.v` 的 `reach_L1_react` 与 `reach_react`。执行中可以夹着任意多次反应（`O-React`），在波及集内外、任何时刻都行。每次反应按一个输入算，波及集是它的处理组件的：依赖处理组件（或它可能 spawn、可能反应出的组件，`RStar`）可能提供的键的 fiber，以及它们的子。反应者本身不进波及集：它仍是 Active、视图不变，只是撤销列表上多了新子 fiber 的 spawn 项（`Grown`）。所以波及集 `ConeR` 由 γ₁ 和实际发生的反应（`FiredIn ls`）决定。波及集外的 fiber 组件、父、撤除标记不变，life 不变或只多了反应的 spawn 项，target 与输入前相同，没有生命周期规则可用。`reach_react` 是不带其他输入的版本，从落定状态直接走含反应的执行，单个反应作输入是它的特例。代价是 `FeedsR` 沿反应也传递，没有反应发生时比 `ConeN` 略大：波及集内 fiber 可能反应出的组件的依赖者也算进来，因为执行中新建的 fiber 也可能反应。不变式 `RRInv` 照 `RInv`，把"记录不变"放宽为 `Grown`；反应一步不读波及集，只要说明新子 fiber 来自一个发生了的反应。
- 假设中没有 `Bounded`：它原先只是 `TInv` 的保持（`tinv_step`）要用，12-21 起不变式换成不含载入界的 `TInvW`。秩已换成更弱的"组件不 spawn 自己"（`Hirr`，`Termination.lstep_effects_irr_w` 要用）：有秩（`irr_of_rank`）或 `Above` 良基（`irr_of_wf`）都推出它。L1、L2 与 L3 的度量形式（`reach_L1`、`reach_L2_L3`、`measure_frame`）都只要 `Hirr`；度量形式的结论里出现 `Kb`，对任何 `Kb` 成立。
- 起点可达时连 `Hirr` 也不要（2026-12-20）：父的名字小于子（`Summary.ParLt`，每一步保持）已经排除 fiber 持有自己的 spawn 项（`Reach.selffree_own`）。所以 L1 族的定理（`reach_L1`、`ReachState`、`ReachMulti`、`ReachReact`、`ReachMR`、`ReachStateR` 的各条）都以起点满足 `Reach.SelfFree`（`Hirr` 或 `ParLt`，每一步保持）为前提；可达状态上 `ParLt` 自动成立（`Reach.reachable_tinv_par`），`reach_L1_reachable` 在可达、落定的起点上不要任何关于组件表的前提，组件可以 spawn 自己。（12-20、12-21 曾经每条定理各有 `Hirr` 版与 `_par` 版两份，12-21 合成一份。）L5 不需要：它的 `Hirr` 由活性本来就要的 `Above` 良基推出。

L2、L3、L5 随后也已证，不用公理，形式与上面的陈述有出入：

- **L2**，`theories/ReachState.v` 的 `owner_frame`、`free_frame`、`reach_L2_L3`，分两条。其一，γ₁ 中拥有者在波及集外的绑定，pid 与拥有者在整段执行中不变。其二，一个键若没有任何从波及集出发、经 spawn 可达的组件声明它（作依赖或提供都算，`ReachDecl`），它的绑定在整段执行中完全不变，值也不变。反过来读：绑定只被这样的组件的 fiber 改动，与上面"k 的值只被声明 k 的波及集内 fiber 改动"一致。证法照第 3.3 节，是逐步保持的不变式，没有另立框架关系。只有第二条要起点满足 `Decl`：第一条与 L3 的度量形式由不含声明的不变式 `SInv` 给出，第二条在它之上再加 `Decl` 与"未声明的键不动"（`FInv`）；`reach_L2_L3` 只把 `Decl` 放在第二条前面。（12-21 以前，不要 `Decl` 的两条在 `ReachStateND.v` 里照抄了一遍证明。）
- **L3**，`measure_frame`。形式化的终止度量（`Termination.Phi`）按秩做字典序，不是步数，所以没有可以"在波及集上求和"的数值界。证出的是度量形式：波及集外每个 fiber 对度量的贡献（`contrib`）在整段执行中不变；而每一步都在走步 fiber 的秩上降低度量（`phi_drop`），走步者在波及集内（`run_steps_inside`）。所以执行的长度只由波及集支付。难处在于：度量以低秩为高位，一步在走步 fiber 的秩上下降，在更高的秩上可以任意上升，因为 target 跟着变的依赖者可以有任意多个，新建的子 fiber 也是。要把它换成一个自然数，就得给"一步能抬高多少个高秩 fiber"一个界，这个界依赖执行中 fiber 的个数，而 fiber 的个数又由 spawn 决定。数值界见下一条：不重做终止证明，按秩把这个度量拆开计数。
- **L3 的数值界**（2026-12-15），`theories/ReachCost.v` 的 `reach_L3_bound`（一般形式 `cost_bound`）。从落定的 γ₀ 施加一个输入得到 γ₁；取任何覆盖 γ₁ 上波及集中 fiber 的名字列表 Z，A ≥ Kb 是 Z 中 fiber 撤销列表长度的上界。那么从 γ₁ 出发的任何一段生命周期执行，步数不超过 Lb(c, Rb+1)。其中 c(r) 是 Z 中秩为 r 的 fiber 个数，M = 2A + 6Kb + 24，Lb(c, 0) = 0，Lb(c, r+1) = Lb(c, r) + M·c(r) + Lb(c, r)·M·(c(r) + Lb(c, r))。界只依赖 Kb、Rb、A 与 c，与波及集外有多少 fiber 无关。Rb 只要界住 Z 中 fiber 的组件以及它们经 spawn 可达的组件的秩（`HbZ`），与表的其余部分无关；`Hrank` 仍对整张表。（原先 Rb 是整张表的秩上界，即使波及集只在秩 0，表每高一层界也至少平方一次，第二轮审查 R2：Kb = A = 0、波及集一个秩 0 的 fiber 时，Rb = 0 得 24，Rb = 1 得 13848。第四轮 RC4 把它收窄到现在的 `HbZ`。）起点只要 `TInv` 与落定，不要 `Decl`。A 要不小于 Kb；反应会在 Active fiber 的撤销列表上压 spawn 项，所以撤销列表可以比 Kb 长。
  证法按秩归纳（`at_rank`）。称 Z 中的名字与 γ₁ 时还没分配的名字为内部的。每个内部 fiber 对度量的贡献至多 M（`mu_le`；撤销列表只在加载时增长，而加载中的不超过 Kb，`acc_step`）。秩 r 的一步降低秩 r 上的内部度量，更高秩的步不碰它，更低秩的步可以抬高它，但不超过 M 乘秩 r 的内部 fiber 个数（`phi_le`）；秩 r 的内部 fiber 只由更低秩的步 spawn 出来，一步至多一个（`cnt_step`）。所以秩 r 的步数至多 M·c(r) + L·M·(c(r) + L)，L 是更低秩的步数。每一步都由内部 fiber 走，这就是 `run_steps_inside`。
  这个界很粗，按秩每层平方一次。按 fiber 的界见下一条。
- **L3 按 fiber 的界**（2026-12-15），`theories/ReachFiber.v`，对应论文定理 73 的 S(n) ≤ (K+3)(V(n)+1)。从任何满足 `TInv` 的状态出发、fiber n 的撤销列表不超过 A（A ≥ Kb）的一段生命周期执行里，n 走的步数 S(n) ≤ Cy·(V(n)+2) + 2(A−Kb)（`fiber_bound`），V(n) 是之后 n 的 target 变了的步数，Cy = 3Kb + 4 是一个加载周期：`L-Begin`，至多 Kb 个效应步和结束加载的一步，转向或离开，至多 2Kb 个撤销步（每项一步，子 fiber 两步：先 `L-RetireChild` 再 `L-Undo`），`L-Unloaded`。证法是势函数 `psi`（按生命周期为 `psiL`）：n 在 target 下一次变化之前还可能走的步数，加上 `L-Remove` 的一步。一个周期在 `L-Begin` 时整个记账，包括它将压入的项的撤销；卸载完还要重新加载的 fiber 多记一个 Cy。n 自己的一步让势至少降一（`psi_own`）；别的 fiber 的一步只在 n 的 target 变化时抬高它，至多 Cy（`psi_other`、`psiL_cmp`：n 的生命周期不变，子 fiber 的标志只降不升）；势始终不超过 2Cy + 2(A−Kb)（`psi_le`）。多出的一个周期和 2(A−Kb) 付的是起点：n 可能正在周期中间，撤销列表至多 A 项（反应会压 spawn 项），要先卸载再重新加载。只用 Cy·(V(n)+1) 不够：已对着变了的 target 加载了 Kb 个 spawn 的 fiber，不再有 target 变化时，仍可转向、卸载、重新开始、加载 Kb 个 spawn 后失败、再卸载，共 5Kb + 5 步。
  论文证明的 (B) 用 n 的 ≺ 前驱的步数界定 V(n)。这里（`turns_lower`、`fiber_lower`）：执行开始时已分配的 fiber，target 的每次变化都发生在秩严格更低的 fiber 的一步上，所以 S(n) ≤ Cy·(L+2) + 2(A−Kb)，L 是执行中秩低于 n 的步数。照论文只数 ≺ 前驱也成立（`turns_pre_le`、`fiber_pre`，同样只对执行开始时已分配的 fiber；执行中 spawn 出的 fiber，创建它的是父的一步，父不是 ≺ 前驱，`ReachSpawn.twice` 里就有这样的 fiber）：target 的变化要么发生在组件可能提供 n 的某个依赖键的 fiber 的一步上（m ≺ n），要么是 n 被弃置的那一步，后者至多一次；所以 V(n) ≤ 1 + Σ_{m≺n} S(m)，S(n) ≤ Cy·(Σ_{m≺n} S(m) + 3) + 2(A−Kb)，与论文的递归 B(n) = (K+3)(2 + Σ_{m≺n} B(m)) 同形。依据是 `visible` 只读键的绑定与拥有者的生命周期，两者都只被提供该键的 fiber 改动（`visible_nofeed`）。和论文的差别在常数：Cy = 3Kb + 4 比 K+3 大，是演算的差别，论文把卸载算一步，这里每个撤销项一步、子 fiber 的项两步。逐 fiber 的界与按 ≺ 前驱的递推（`fiber_cost`、`fiber_bound`、`turns_pre`、`turns_pre_le`、`fiber_pre`）不要秩，只要组件不在自己之上（`Hab : ~ Above c c`，即不 spawn 自己、不提供自己依赖的键，2026-12-20）：n 自己的一步不改它自己的 target（`target_self`）。按秩计数的 `turns_lower`、`fiber_lower` 仍要秩。
- **L5**，`theories/ReachTight.v` 的 `reach_L5`。紧性对静态波及集不成立："可能提供"与"可能 spawn"会把实际不受影响的 fiber 也算进来，例如只声明了某键、却没有提供它的组件的依赖者。所以 L5 针对**实际波及集** `ConeA`：从 γ₀ 的绑定与父子关系读出，含被重启的 fiber、依赖它们所绑定的键的 fiber、以及它们的子。定理是：重启之后，任何一段走到静止的生命周期执行，都不可能让 `ConeA` 中原本 Active 的 fiber 的记录始终不变。`cone_actual_in` 说 `ConeA` 包含于 L1 的静态波及集；差集里有"可能提供"却没有绑定的情形，也有原本 Inactive 的 fiber 等，没有引理刻画它。L5 对重启（`reach_L5`）与撤除（`reach_L5_dispose`）成立；插入与复位时 `ConeA` 中没有原本 Active 的 fiber，结论空真（`reach_L5_idle`）。起点不必整体落定：只要 `ConeA` 中的 fiber 在 γ₀ 落定，系统别处可以还有执行在途，与 `reach_L1_unsettled` 一致。L5 不需要 `TotalProv`，也不要数值的秩，只要 `Above` 良基（`Hwf`，`quiet_settled` 要用），12-21 起不要 `Bounded`。
- L5 的证明是对 `ConeA` 归纳。依赖者若始终不动，它仍解析着提供者的 provision，守卫 `held` 拦下提供者的每一个撤销，提供者卸载不完；子 fiber 若始终不动，父既不能不改动它就退役它，也不能在它还在时撤销 spawn。静止状态是落定的，卸载中或已撤除的 fiber 不落定，所以提供者（父）从没离开，也始终不动，与归纳假设矛盾。第 3.3 节担心的守卫在这里正是证明的关键。
- **含反应的 L2、L3、L5**。执行中可以夹着任意反应，波及集用 `ReachReact.ConeR`。
  - L2：`theories/ReachStateR.v` 的 `state_frame_react`、`reach_L2_L3_react`，两条与上面相同，只是"从波及集出发可达"换成经 spawn 与反应可达，起点还包括发生了的反应的处理组件（`ReachDeclR`）。
  - L3：`measure_frame_react`。波及集外、并且没有发生过反应的 fiber，对度量的贡献不变。发生过反应的不行：反应在它的撤销列表上压入 spawn 项，这一项计入度量。反应会抬高度量，所以含反应的执行谈不上"由谁支付"，这里只说度量在哪里不动。不变式 `SInvR` 是 `RRInv` 加上 `SInv` 的各条，另加一条：波及集外、没有发生过反应的 fiber，记录完全不变。
  - L5：`theories/ReachTight.v` 的 `reach_L5` 本身就允许反应（撤除的版本 `reach_L5_dispose`，起点同样只要 `ConeA` 落定；12-21 以前，只含生命周期步的版本与含反应的版本 `ReachTightR.v` 分开证，后者覆盖前者，前者已删）。反应不算移动：它只把 spawn 项压到一个 Active、未撤除的 fiber 上，视图不变，所以它解析的东西不变，也不碰别的已有 fiber。于是陈述为：任何一段走到静止、夹着生命周期步与反应的执行，都不可能让 `ConeA` 中原本 Active 的 fiber 始终 `Grown` 于它在 γ₀ 的记录（`GRun`）。没有反应时 `Grown` 退化为相等，正是上面 L5 的陈述。证明是上面的归纳，"钉住"引理多处理一种步：反应只发生在 Active、未撤除的 fiber 上，已经离开的提供者不会因反应回到原样。
  - L4：反应要当输入算，见下面 L4 的几条。单个反应作为输入时 L4 成立（`reach_L4_react`）；执行中再夹着反应，就是多个输入在途。

- **L4**，`theories/ReachOnce.v` 的 `reach_L4`，无 spawn（组件体中没有 `spawn`），失败允许。从落定的 γ₀ 出发，施加一个输入（插入、撤除、强制重启或复位）得到 γ₁，此后任何一段生命周期执行中，每个 fiber 名至多 `L-Begin` 一次。不限于波及集：波及集外的 fiber 由 L1 根本不走步。定理对所有调度成立，不需要调度器排序，也不需要 `TotalProv`。起点必须整体落定，不能像 L1、L5 那样只要求波及集内的 fiber 落定：`ReachTwiceLocal.twice_local` 把 `ReachTwice` 的两个输入换序，起点上 E 在卸载、A 仍对着旧的 E，这时插入 D，波及集只有 D，"波及集内落定"空真成立，D 照样开始两次。
- L4 的证明以 n₀ 自己的 `L-Begin` 为界分两段。之前是下行段（不变式 `DInv`）：没有 fiber 在加载，没有 fiber 变为 Active，所以可见绑定只减不增；n₀ 以外空闲或卸载中的 fiber 都没有 target，因而谁也不能 `L-Begin`。一个"在下行"的 fiber（卸载中、Active 而无 target、或已撤除）总有一个秩更低的原因：n₀ 或另一个在下行的 fiber，它仍持有对这个 fiber 的撤销项，即这个 fiber 解析着的 provision，或它的 spawn（`cause`）。n₀ 回到 Inactive 时撤销列表为空，对秩归纳得没有别的 fiber 在下行（`no_down`），所以 n₀ 开始加载时其余部分都已落定。之后是上行段（不变式 `UInv`）：每个 Active 或 Loading 的 fiber 的 target 都等于它的视图，`L-Leave` 与 `L-Divert` 都不适用；Active 的拥有者走不了步，可见绑定一直可见；加载失败只会停在带错误的 Inactive，不会回到可开始的 `Inactive None`。所以开始过的 fiber 不会再开始。
- **多输入的例子**，`theories/Counterexamples/ReachTwice.v` 的 `two_inputs`。E 提供 k0，A 依赖 k0 并提供 k1，D 依赖 k1，没有操作、没有 spawn。落定的 γ₀ 中 E、A 为 Active。第一个输入插入 D，第一个输入还没落定，第二个输入就强制重启 E。A 的 target 此时已是 ⊥，但在走 `L-Leave` 之前它仍是 Active，所以 D 可以对着旧的 A 开始加载；A 随后离开，D 只能 divert，等 E、A 重新加载后再开始一次。若 A 先离开，D 就等着，只开始一次。两种调度都走到静止，终态的 fiber 与绑定相同。实例满足 `reach_L4` 的全部前提（`twice_hyps`），所以出问题的只是第二个输入。`ReachOnce` 的论证要求波及集先拆完、再有东西开始；第二个输入在中途到来，可以在波及集内的 fiber 已经开始之后，再让它的提供者离开。这个例子里存在形式成立，一般版本见下一条。
- **存在形式**，`theories/ReachExists.v` 的 `reach_L4_exists`、`reach_L4_reachable`，无 spawn。从任何可达状态出发，不论有多少输入在途（也不论之前有过什么反应），总有一段生命周期执行走到静止，其中每个 fiber 名至多 `L-Begin` 一次。调度是"先拆后建"：先只走 `L-Begin` 以外的生命周期步，直到没有可走的（由终止性，这一段有尽头）；这一段不开始任何 fiber。它停下的状态里没有 fiber 在加载或卸载，没有已撤除的 fiber，每个 Active 的 fiber 都与 target 一致（`Progress.down_stuck`，从 `quiet_settled` 的证明中拆出：那个证明本来就只用 `L-Begin` 以外的规则）。这正是 `ReachOnce` 上行段的不变式 `UInv`，之后不论怎样调度，都没有 fiber 离开，也没有 fiber 开始两次。比单输入的 `reach_L4` 更一般的是起点：不要求落定。更弱的是量词：只说存在这样的调度。
- **先拆后建的所有执行**，`ReachExists.v` 的 `reach_L4_tfirst`。把上一条的调度写成一类执行（`TFirst`）：第一个 `L-Begin` 只在没有别的生命周期步可走时发生，之后不再限制。这一类中的每个执行，从任何满足 `TInvW` 的状态出发，每个 fiber 名至多开始一次。证明就是上一条的后半：停下的状态满足 `UInv`。组件体可以 spawn，只要第一次开始以后没有持 spawn 项的加载失败（`SafeRun`）：`ReachSafe.reach_L4_tfirst_safe`，原定理由它重证（`reach_L4_tfirst_again`）；它与 `reach_L4_patient` 互不包含。
- **按秩调度**（2026-12-14），`theories/ReachRank.v` 的 `reach_L4_rank`，无 spawn。这是课题 D 第 2 条的原提法。条件（`RankOK`）是：fiber n 只在秩比它低的 fiber 都不能 `L-Leave` 时 `L-Begin`（它们仍可加载、卸载、撤销，`LowerStuck`）；秩最低者先走的调度满足它（`reach_L4_lowest`）。起点是任何满足 `TInvW` 的状态，撤销列表里可以有反应留下的 spawn 项，不论有多少输入在途，每个 fiber 名至多开始一次。（起初还要求起点没有 spawn 项 `NoSpawnInv`，12-21 去掉，原来的证明随之删去。）被撤下的子 fiber 在离开前仍是 Active，于是把 `Firm` 放宽为 `Hold`（firm，或"注定失效" `TD`：target 永远是 None），每个生命周期步都保持它。组件体无 spawn（`Hns`）仍不能去（`ReachRankSpawn.rank_spawn_twice`）。`ReachTwice.v` 的坏调度正是违反这一条：D 开始时，秩更低的 A 还能 `L-Leave`。
  证明不用两段式。称一个 fiber 牢固（`Firm`）：它 Active，target 等于视图，它解析到的提供者也牢固。n 在 `RankOK` 下开始时，它解析到的每个提供者都牢固（`begin_firm`）：提供者的秩比依赖者低，一个 target 与视图不同的 Active fiber 可以走 `L-Leave`，`RankOK` 不允许，对秩归纳。牢固的 fiber 没有生命周期步；另一个在场的 fiber 不会提供同一个键（`wf_disjoint`），所以别的 fiber 的一步只有一种办法动它：持有它的 spawn 项的父退役它。这时它被撤除，target 永远是 None（"注定失效" `TD`），在离开之前仍是 Active。于是不变式取 `Hold`（牢固，或注定失效），每个生命周期步都保持它（`hold_step`）。所以 n 要么 target 一直等于视图，divert 不了，加载完成后一直 Active 或失败后停在带错误的 Inactive；要么注定失效。两种情形都不会回到可开始的 `Inactive None`（`Locked`、`locked_step`）。无 spawn 时失败也撤不掉 n 读的东西；`ReachSpawn.v` 的反例里，D 开始时 A 还能走加载步，`RankOK` 本来就不允许。
- **含 spawn 时按秩调度也不成立**，`ReachSpawn.v` 的 `twice_rank`。X 提供 x 并 spawn 一个 P，P 提供 k，D 依赖 k，R 依赖 x，秩依次为 0、1、2、3。落定的起点里 X、它的子 P、R 都 Active；两个输入：插入 D，强制重启 X。X 在卸载，但 R 还解析着 x，守卫拦住了 X，它一步也走不了；P 还 Active、可见，于是秩比 R 低的 D 先开始。R 离开以后 X 退役 P，D 离开，X 重新加载、spawn 新的 P，D 第二次开始。执行的每一步都是有步可走的 fiber 中秩最低的那个走的（`lowrunb` 逐步计算验证）。缺口是被拦住的父：它此刻没有步，却会在之后拿走一个秩比正在开始的 fiber 还低的子。`twice_rank` 同时违反 `ReachRank.v` 的两个前提（组件体不 spawn、起点没有 spawn 项），说明两者不能一起去掉。组件体不 spawn 单独也必要（2026-12-20，`ReachRankSpawn.rank_spawn_twice`）：从 `ReachSpawn` 第一个实例的 `g1` 出发（撤销列表都空，满足 `NoSpawnInv`），一段按秩调度的执行让 D 开始两次。起点没有 spawn 项不必要（12-21，见上一条）。
- **反应作为输入**，`theories/ReachOnce.v` 的 `reach_L4_react`，无 spawn（处理器也是组件，同样不 spawn）。从落定的 γ₀ 出发发生一个反应，此后任何一段生命周期执行中，每个 fiber 名至多 `L-Begin` 一次。反应新建的子 fiber 就是输入作用的 n₀；做反应的 fiber 只在撤销列表上多了一项 spawn，视图、活跃与否都不变，所以所有 fiber 的可见绑定与 target 都不变，起点满足下行段的不变式（`dinv_react`），之后照搬 `reach_L4` 的计数。执行中途再发生反应，就是多个输入在途，L4 对所有调度不成立的理由与 `ReachTwice.v` 相同；存在形式（`reach_L4_exists`）本来就不限起点之前有过什么反应。
- **含 spawn 时单输入也不成立**（2026-12-14），`theories/Counterexamples/ReachSpawn.v` 的 `twice`，满足 `reach_L4` 除无 spawn 之外的全部前提（`spawn_hyps`）。五个组件：A 依次 spawn G 和 P，然后失败；G 提供 j；Y 依赖 j，spawn 一个 P；P 提供 k；D 依赖 k。落定的 γ₀ 中只有 Y 和 D，都在等（没有谁提供 j 或 k）。输入是插入 A。A spawn 出 G、P，两者加载完，D 对着 P 开始，Y 对着 G 开始。A 随后失败，回卷时先退役 P：D 离开，P 卸载后被移除。G 还没退役，Y 仍对着它加载；P 已经不在，Y spawn 新的 P 不再冲突，新 P 加载完，D 第二次开始。原先猜测的形状是"两个组件都可能 spawn 同一个键的提供者"，这里就是 A 与 Y。
- 这说明 `ReachOnce` 上行段的论证缺的是什么：无 spawn 时，加载中的 fiber 失败不会拿走任何可见的东西，因为它的提供要到 Active 才可见；有了 spawn，它的子 fiber 可以在它加载期间就 Active，它一回卷，可见绑定就少了。按规范名（`SpawnConf.CN`）计数也救不了，D 是顶层 fiber。要恢复 L4，可以排除"持有子 fiber 的加载中 fiber 回卷"，见下一条；另一条路是限制调度，见再下一条。
- **含 spawn 时，安全的执行里单输入的 L4 成立**（2026-12-15），`theories/ReachSafe.v` 的 `reach_L4_safe`。称一步是安全的（`SafeStep`），如果这一步里加载失败的 fiber 不持有 spawn 项，也就是回卷时没有子 fiber 要退役；执行的每一步都安全，执行就是安全的（`SafeRun`）。从落定的 γ₀ 出发施加一个输入，此后任何一段安全的生命周期执行中，不论怎样调度，每个 fiber 名至多 `L-Begin` 一次，组件体可以 spawn。没有加载失败的执行都安全（`NoFailRun`、`nofail_safe`、`reach_L4_nofail`）；反应作为单个输入时同样成立（`reach_L4_react_safe`）。`twice` 的执行不安全（`twice_unsafe`）：A 失败时持有 G 与 P 的 spawn 项。条件比"有已加载子 fiber"严一点：子 fiber 还没加载完时回卷也排除了。
  证明沿用 `ReachOnce` 的两段。下行段本来就不需要无 spawn：这一段里没有 fiber 在加载，生命周期步不会新建 fiber（`ReachOnce.no_new`），`ReachOnce.dinv_step` 已去掉这条前提，`DInv`、`cause`、`no_down` 原样使用。上行段的不变式 `UInvS` 是 `UInv` 去掉 Loading 的 fiber 不 spawn 的两条：Active 与 Loading 的 fiber 的 target 等于视图，Unloading 的 fiber 带错误且不持有 spawn 项，没有已撤除的 fiber。加载步现在可以新建 fiber，新 fiber 名字新鲜、空闲、未撤除（`load_fibers`）；加载失败的 fiber 由安全性不持有 spawn 项，回卷时不退役任何子 fiber，所以始终没有 fiber 被撤除，可见绑定只增不减（`vis_keep`）。计数（`u_count`）把"空闲"放宽为"空闲或还不存在"：开始过的 fiber 不会回到 `Inactive None`，执行中新建的 fiber 此前没有这个名字。
- **含 spawn 时，耐心的调度下 L4 成立**（2026-12-14），`theories/ReachPatient.v` 的 `reach_L4_patient`。称一段执行是耐心的（`Patient`），如果它只在没有别的生命周期步可走时才 `L-Begin`。从任何满足 `TInvW` 的状态出发，不论有多少输入在途、之前有过什么反应，每段耐心的生命周期执行里每个 fiber 名至多开始一次，组件体可以 spawn。上面两个反例都不耐心：`twice` 里 D 开始时 A 还在加载；`twice_rank` 里 D 开始时 R 还能 `L-Leave`。由 `reach_L4_patient` 推出两者都不是 `Patient`：`ReachPatient.v` 的 `twice_not_patient`、`twice_rank_not_patient`（12-16，第二轮审查 R6）。
  证明只用一个不变式 `PInv`：Active 与 Loading 的 fiber 的 target 等于视图；Unloading 的 fiber 都是失败后在回卷（带错误）；加载中或卸载中的 fiber 持有的子 fiber，若还在，都是 Inactive（`Kids`）。耐心的执行开始一个 fiber 时，没有别的生命周期步可走，由 `Progress.down_stuck`，没有 fiber 在加载或卸载，Active 的都与 target 一致，`PInv` 成立（`stuck_pinv`）。此后这个 fiber 加载期间一直有自己的步可走，所以谁也不能开始，它 spawn 出的子 fiber 只能空闲着；它若失败，回卷时撤除的也只是这些空闲的子。于是没有 Active 的 fiber 被撤除，可见的绑定不会减少（`vis_keep`），target 等于视图一直保持，开始过的 fiber 不会回到可开始的 `Inactive None`，也不会以同名重新出现（新 fiber 的名字不小于 `next`，`Avail`）。
  反过来，耐心的执行总能走到静止（`patient_exists`）：有 `L-Begin` 以外的步就走它，否则走一个 `L-Begin`，都没有就是静止，由终止性，这样走有尽头。所以存在形式在含 spawn 时也成立（`reach_L4_exists_spawn`，从任何可达状态出发 `reach_L4_reachable_spawn`）。它比 `ReachExists.v` 的先拆后建更严：那里只要求第一次 `L-Begin` 之前拆完，之后任意；这里每次 `L-Begin` 之前都要求没有别的步。无 spawn 时前者就够了，有 spawn 时后者是必要的，`twice` 就是先拆后建的执行。

- **L1 含中途输入、起点不落定**，`theories/ReachMulti.v`。执行中可以在任何时刻施加插入、撤除、强制重启、复位（`MRun`），起点也不必落定。波及集仍是 `ConeN`，在起点上计算，种子放大为 `SeedM`：输入作用的 fiber（`Seed`），以及起点上依赖某个键、而执行可能插入的组件（`SeedC`）或它可能 spawn 的组件可能提供这个键的 fiber。插入只允许 `SeedC` 中的组件；撤除、重启、复位只允许作用于不在波及集外的 fiber。结论与 `reach_L1` 相同：波及集外的 fiber 记录、target 不变，没有生命周期规则可用（`outside_frozen_multi`；落定起点的形式 `reach_L1_multi`）。起点不落定时，把起点上不落定的 fiber 也放进种子即可（`reach_L1_unsettled`；落定与否可判定，`settled_fiber_dec`），这就是第 3.4 节"取所有在途输入的波及集之并"：在途输入留下的不落定 fiber 就是它们的种子。不变式 `MInv` 照 `RInv`，只改一条：执行中新建的 fiber 经 spawn 来自起点上波及集内的 fiber，或来自 `SeedC` 中的组件；插入的组件可能提供的键，只喂给种子里的 fiber。中途的反应由 `ReachReact.v` 单独处理，两者合在一个执行里见下一条。

- **中途输入与反应合在一个执行里**（2026-12-14），`theories/ReachMR.v`。执行可以在任何时刻插入 `SeedC` 中的组件、撤除或重启或复位不在波及集外的 fiber、在任何 fiber 上发生会触发的反应（`XRun`）。波及集是 `ReachReact.ConeR`，种子放进 `ReachMulti.v` 的那一份：输入作用的 fiber，以及起点上经 spawn 与反应（`FeedsR`）被可能插入的组件喂到的 fiber（`SeedX`）；触发的处理器照 `ReachReact.v` 另加种子。结论同 `ReachReact.v`：波及集外的 fiber 记录只多了反应的 spawn 项（`Grown`），target 不变，没有生命周期规则可用（`outside_frozen_mr`；落定起点 `reach_L1_mr`，不落定起点 `reach_L1_mr_unsettled`）。不变式照 `RRInv`，只改一条：执行中新建的 fiber 经 spawn 与反应来自起点上波及集内的 fiber、触发的处理器或插入的组件（`SrcX`）。

**键卫生下的 L4（2026-12-17，对照，没有证明）。** 上面的 L4 都是核心的：一个键只有一个提供者。EDSL 的静态诊断在 rt.js 上对照时（[EDSL.md](../edsl/EDSL.md) 第 19 节）查出，导出名有低优先级的候选时，耐心的调度也挡不住开始两次：最高优先级的导出者重启期间，选择回落到低优先级的候选，依赖者按它开始；导出者上来以后选择变回去，依赖者再来一次。rt.js 在耐心调度里先开始提供者（更高优先级的导出者正等着开始时，先不开始依赖者）以后，五张表上都满足 L4。键卫生 × 耐心调度的 L4 还没有形式化。

L3 的两种数值界都已证：按秩递归的粗界（`ReachCost.v`），按 fiber 的界（`ReachFiber.v`，论文定理 73 的形式，V(n) 由 ≺ 前驱的步界定，常数更大）。L4 的情况：无 spawn 时，单输入对所有调度成立，多输入下对所有调度不成立（反例已有），存在形式、先拆后建的所有执行、按秩调度都已证，反应作为单个输入时也成立；含 spawn 时，单输入对所有调度、按秩调度都有反例，耐心的调度（每次开始前没有别的步）下成立，存在形式也成立，单输入下排除持有子 fiber 的加载失败（安全的执行）后对所有调度成立。

**真实 Cordis 满足哪一种条件**（2026-12-15 核对，上游 `2d9c081`，以及 dsh 自带的那份）。
- Cordis 没有全局调度器。一个 fiber 的依赖全部可解析时，`_refresh` 算出新的 epoch，`_setEpoch` 立刻开始加载（`fiber.ts` 的 `_reload`），不管别的 fiber 是否还在加载或卸载。所以它既不保证耐心，也不保证按秩：两种调度条件都由不得插件，Cordis 也不满足。（`8dece7f` 起这几个方法改为 `_notify`、`_advance`、`_load`，`fiber.ts:644-709`、`929-937`，依赖齐了仍立刻开始加载，或先进入异步校验的 VALIDATING；结论不变。）
- 安全不是调度条件，而是执行的性质：插件先 spawn 子 fiber、后加载失败，执行就不安全。这是插件会写出来的形状，Cordis 不排除它。
- 两个反例都在真实 Cordis 上复现了（[checker/reach/](../checker/reach/README.md)）：`twice`（单输入，A spawn 后失败）与 `twice_rank`（两个输入，没有失败），D 都开始了两次。
- 所以对 Cordis 能直接用的只有两条：无 spawn 时单输入的 `reach_L4`；含 spawn 时，单输入且没有持有子 fiber 的加载失败的 `reach_L4_safe`（没有加载失败的执行都算）。耐心与按秩的版本只能作为对 Cordis 的建议：若要保证至多重新开始一次，`L-Begin` 要等到别的生命周期步都走完。Fresh 的耐心版（`GlitchPatient`）同理不适用于 Cordis，安全版（`GlitchSafe`）的适用范围与 `reach_L4_safe` 相同。
- 多输入的 L4 反例 `ReachTwice` 在 Cordis 上走不出来，D 只开始一次：提供者离开 ACTIVE 时 Cordis 同步通知依赖者，目标已失去的 Active fiber 当场转入卸载，演算里"目标已失去、还没 `L-Leave`"的窗口不存在。例外是 UPDATING：更新处理器还没返回时，fiber 的上游变了也仍然可用，窗口重新打开。
- Fresh 在 Cordis 上测过（`checker/reach/fresh_cases.mjs`，12-15）：上面几个场景里上游都是当前的，两个 spawn 反例违反的只是 L4；唯一的违反是提供者在 UPDATING 中、上游重启、这时插入的依赖者对着它开始并激活。这要有更新输入在途，单输入、落定起点的 Fresh 不受影响。见 [PROPERTIES.md](PROPERTIES.md) 第 2.5 节。

### 3.3 为什么应当成立

论文定理 73 的证明 (B) 已经用到了关键的一点：一个 fiber 的 target 只读它的 `τ`、提供者的生命周期状态、以及提供者表的定义域，从不读绑定的值。按步归纳：

- 波及集外的 fiber，其 deps 的提供者都在波及集外（否则按第 2 条它就在集合里），父也在集合外；
- 所以它的 target 只读波及集外的字段；
- 若这些字段到目前为止都没变，它的 target 不变；它在 γ 中静止，target 不变就没有规则可用。

难点在于守卫 `relied`：波及集内的提供者能不能卸载，取决于依赖者；但依赖者按定义也在波及集内，所以这个读取不跨出集合。引理 79（删除）的证明里已有类似的论证（"No surviving step loses a premise"）。

L2 的证法可以照 seL4 的完整性证明（Sewell 等，ITP 2011）：定义一个自反、传递的框架关系 `Frame_Cone(γ₁, γ₂)`，证每一步都满足它，再由传递性提升到整段执行。

### 3.4 要处理的情形

- **反应。** `O-React` 是外部输入，波及集外的 fiber 也可能在执行中途收到事件。L1 只针对生命周期步；反应各自作为一个输入，有自己的波及集（反应子 fiber 及其依赖者）。已按这个思路做完 L1（第 3.2 节末），没有用到 `ReactConf.v`：L1 只需要一步反应的形状。
- **惯性宿主。** 论文 §4.4 的 Asynchrony：落地的 L-Divert 仍是波及集内 fiber 的步，不影响 L1。
- **起点不静止。** 若施加 `i` 时别的改动还在途，波及集应取所有在途输入的波及集之并。已做（`ReachMulti.v`，第 3.2 节末）：起点上不落定的 fiber 放进种子。
- **扩展。** 可选依赖：一个键**出现**也会让声明它为可选的 fiber 重载，第 2 条要把可选依赖算进去。交集生命期：效应同时是父和提供者的波及对象。键卫生：私有名只在子树内解析，波及集可以更小。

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

**状态（2026-12-12）。** F、C-loc、Rec-loc 与 Live-loc 都已证，都在核心里，不用公理。Live-loc 的三层都比原陈述窄（第二轮审查 I3、I4）；F 原来的前提是全局的（I1），12-16 补了对 U 的局部版本，见下：

- **F**，`theories/FailAbsent.v`。在落定状态上允许失败时，没有失败的 fiber 是否 Active，恰好由 `predict` 对"有未失败 fiber 的组件"的列表给出（`live_comps`、`predict_failed`）：失败的 fiber 像从没插入过一样被略去。由此：
  - `fail_absent`：含失败的落定状态，与任何一个组件恰为未失败组件、并且没有失败的落定状态，在活跃与否上一致。后者就是"去掉失败的根"的静态组装（失败的是子 fiber、父还 Active 时，这样的状态经根输入造不出来，只能用 `ODispose` 单独处置子 fiber）。
  - `fail_two`：两个组件相同的落定状态，各自可以有不同的 fiber 失败。在两边失败组件的波及集（`Locality.Cone`）之外，没有 fiber 失败，活跃与否一致。这就是第 1.3 节对论文 §4.4 那句话的修正：两个终态的差别是失败 fiber 的波及集。
  - `fail_dependent`：声明了某个键、而这个键只可能由失败的 fiber 提供，那么这个 fiber 不活跃。
  - 定理只讲落定状态，所以不论失败从何而来，有没有 errors/ 的义务都成立；errors/ 的静止状态是落定的（`ViewFail.vquiet_current`）。原计划把 F 放在 errors/，现在不需要。与 `Locality.v` 一样，只覆盖活跃集合，没有覆盖绑定与服务状态。F 的前提是全局的：整张表有秩（包括从未插入的组件，表里一个自环组件就让它用不上），状态满足 `CInv0`，即每个装着的 Active 组件都完整提供（一个无关插件没有提供，F 就对其余插件什么也说不出）。所以 `FailAbsent.v` 只在"失败"这一种坏法上做了局部化。局部版本在 `theories/FailLoc.v`（2026-12-16）：照 `ClosureLoc`，只对一个对提供者封闭的组件集 U 要求 U 内的秩（不要上界，`predict_failed_loc` 的 `Rb` 只界住所问 fiber 的组件）、状态良构、U 的 fiber 落定（失败的也算落定，`URestF`）、U 的 fiber 提供它声明的键（`ProvideOn`，U 上 `TotalProv` 时在可达状态上自动成立，`failok_run`）。U 的 fiber 可以失败，U 外什么都不要求。结论与 `FailAbsent.v` 相同，对 U 的 fiber 陈述（`predict_failed_loc`、`fail_frame_loc`、`fail_absent_loc`、`fail_two_loc`、`fail_dependent_loc`），全局版本是 U 取全体的特例（`failok_global`）。`Examples/FailLocEx.v` 用审查 I1 的反例表：一个声明却不提供的组件、一个失败的组件、一个没有秩的自环组件，全局 F 用不上，取 U 为无辜组件时局部 F 成立（`innocent_agrees`）。
- **C-loc 的活跃部分**，`theories/ClosureLoc.v` 的 `closure_agree`。只对 U 作假设：U 对提供者封闭，U 内提供者的秩低于依赖者，状态满足 `LocalOK`：良构，U 的 fiber 落定、没有失败，U 中 Active 的 fiber 持有它的组件声明提供的每个键的 provision 项（`PIF`）。U 外什么都不假设：可以失败、卡在加载、无界、provision 不完全、没有秩。两个这样的状态，只要 U 的组件出现的相同，U 的每个 fiber 活跃与否就一致。绑定也一样（`closure_binds`、`closure_unbound`）：只可能由 U 的组件提供的键（`UKey`），在一边有绑定当且仅当在另一边有，拥有者是同一组件的 fiber。`LocalOK` 中的 `PIF` 不必假设：U 的组件满足 `TotalProv` 时，任何可达状态中 U 的 fiber 都满足 `PIF`（`provide_on_step`）。`PIF` 只读 fiber 自己的记录，只有它自己的步会改；`TotalProv` 只在它开始加载时用到。于是对可达状态，`closure_agree_run` 只要求 U 的 fiber 落定、没有失败（`URest`），以及 U 上的 `TotalProv` 与秩。
- **C-loc 的服务状态部分**，`theories/ClosureProj.v` 的 `closure_state`。U 对提供者与共同提供者封闭，对 spawn 双向封闭（U 的组件能创建的组件在 U 中，U 外的组件能创建的组件在 U 外），并且 `Foot(U) ⊆ U`。义务只对 U 要求：`TotalProv`、U 内的秩（同一节里的 `Bounded` 只给 `LiveLoc` 用，`closure_state` 不要），相遇检查只针对 U 的两个组件的操作对（`CoPairU`）；服务层的 `WellBehaved`、`UniformInv`、`TokIrr` 也只对 U 的组件体里出现的操作要求（`OpU`，审查 I5）。核心合流证明为此改成只对某个组件体里出现的操作（`Recovery.OpUsed`）要求这三条：重放引理带一个操作谓词（`ServiceSeq` 的 `_on` 版本），挂起列表与各 fiber 的块里的操作都来自组件体（`StateInv.pend_used`、`StateConf.blocks_used`），轨迹停在组件体内（`Episode.tr_sub`）。在 `progU` 下，组件体里出现的操作就是 U 的组件的操作（`usedU`）。两次执行从初始状态出发（`Dynamic.DRun`，不含 `O-React`），U 留下的根组件序列相同（`scomps (tr ins1) = scomps (tr ins2)`；U 外的插入、撤除、重启，U 内后来撤除的根，都可以不同，输入相同是特例），终态中 U 的 fiber 都落定、没有失败（`USettled`），那么两个终态在 U 上 `AgreeL`：U 的 fiber 按规范名一一对应，组件相同，活跃与否相同；U 的 fiber 拥有的绑定一致，绑定下的服务状态相等。U 外的组件同 `ClosureLoc.v` 一样不受约束。
  证法是投影（`proj`）：每个状态只保留 U 的 fiber、它们拥有的绑定、计数器与日志。U 的 fiber 走一步，在把 U 外组件换成空组件的程序（`progU`）里，从投影出发也能走，结果就是下一状态的投影（`sim_step`）：去掉外部依赖者后守卫只会更松，U 的 fiber 读写的键都只由 U 提供。U 外的 fiber 走一步，投影只是计数器变大、在新位置多出日志（`Ext`、`frame_step`），核心合流用到的不变式都不受影响。名字的问题这样处理：U 外的插入在投影里记作插入后立刻处置并移除，对 U 外根的输入丢掉（`tr`）。这样投影后的执行满足 `Dynamic` 的根账本，最后直接套用 `final_agree`。
  终态落定不必假设（`closure_quiet`）。只要终态在 U 及其上方（`Up`：U 的外部依赖者、它们能创建的组件，依次往上）的 fiber 上静止（`QuietOn`），并且这些组件有沿 `Above` 递增的秩（不存在上升的环；不要上界，`usettled_quiet`），U 的 fiber 就落定。原因是依赖 U 的外部 fiber 可以推迟 U 的卸载，推迟它的 fiber 也可以，所以秩要往上覆盖。证明把 `quiet_settled` 局部化（`quiet_settled_on`；`quiet_settled_on_in` 只要 `Above` 限于终态在场组件时可及）：它的归纳本来就只往上看。U 的 fiber 没有失败仍是假设，因为失败取决于操作的结果，不取决于调度。Up 之外的组件仍然什么都不要求，可以一直在运行。
  含反应的版本是 `closure_stateR`：两次执行可以在任何时刻、任何 fiber 上发生反应（`ReactConf.DRunR`），其余前提同上，再加上 U 中规范名相同的 fiber 留下相同的存活反应（`RxMatchU`；`ReactConf.react_agree` 的 `RxMatch` 对所有 fiber 都要求，这里 U 外不要求），结论仍是 U 上的 `AgreeL`。证明换掉一处：投影保持带反应的情节不变式（`ReactConf.PInvR`）而不是 `PInv`，终态用 `ReactConf.final_agreeR` 比较。U 的 fiber 的反应创建的组件在 U 中（处理器算作 `Spawns`，`Hkid`），是投影上的一步；U 外的反应只扩展投影。`RxMatchU` 对原执行陈述：U 的 fiber 在投影上的规范名、存活反应与原执行中相同（`cn_proj`、`rx_proj`、`rxmatch_proj`），因为它的记录、初始状态日志、子 fiber 在投影里都在，子 fiber 由 `Hkid` 在 U 中。对投影陈述的版本是 `closure_stateR_proj`。

C-loc 原陈述有一处要改。它让 U 外的 fiber 在 `Foot(U)` 上做操作，只要求这些操作被 `Covers` 覆盖。但 U 外的插件可以失败，并且不受义务约束时，一次执行中成功、另一次中失败都可能。成功时它在 U 的键上做的操作留在终态里，失败时这些操作随卸载被撤销，所以 U 提供的键的服务状态两边可以不同。所以 C-loc 的服务状态部分要求 `Foot(U) ⊆ U`：在 U 提供的键上可能做操作的组件（`OpAt`）都算进 U，再按提供者与父封闭。只读这些键、不做操作的外部依赖者不必进 U，它们只通过守卫推迟 U 的卸载，静止状态不受影响。证明里还用到另外两条封闭：与 U 的组件提供同一个键的组件也在 U 中，否则投影后冲突检查会变松；U 外的组件不能创建 U 的组件，否则 U 外的一步会改变投影。

- **Rec-loc**，`theories/RecoveryLoc.v`。取 fiber n，它的组件为 cn，再取一个可判定的键集 kn，包含 cn 可能做操作的每个键。对服务只要求两条：kn 中的键上，任何组件可能做的操作都 `WellBehaved`；cn 的操作，与提供的键和 cn 不相交的组件在同一个键上的操作，在不同令牌下 revert-independent，但 cn 声明依赖该键而对方提供该键的操作对除外（`CoversN`）。结论与 `summary_recovery` 相同（`summary_recovery_loc`：n 在执行中某一刻以 cn 出现过，终态里 n 未装着或已不存在），并且在 kn 之外，真实存储与影子存储逐字相等，不只是 ≃（`recovery_loc_from_init`）。原因是 n 从不在 kn 之外做操作，撤回它的贡献不会让两边在那里出现差别，那里的操作也就不必尊重 ≃。不变式 `RL` 是在 `Recovery.R` 上加这条相等。
  n 的组件作为执行上的不变式出现（`CI`）。只要 n 在执行中某一刻以 cn 出现过，`CI` 就由 `recovery_loc_seen` 推出，n 之后被移除也一样（`recovery_loc_present` 是 n 在终态仍存在的特例）。另有不从 init 出发的版本 `recovery_exact_loc` 与逐键的 `recovery_key_loc`，起点要 `Along CI`。Rec-loc "只在操作之后"的版本（`RecoveryAfter` 那一路，第四轮 RE7）12-21 已证，按键：`RecoveryAfterLoc.recovery_loc_after` 对 kn 内的键要求 `CoPairD` 对在操作之后的状态上撤销独立，失败的一半只对 cn 参与的操作对（同 `CoversN` 的例外）。那一路的不变式把每个绑定状态写成**所有** fiber 待撤项的重放，任一 fiber 撤一项都要越过其他 fiber 的操作，所以 kn 内两个他方 fiber 的操作对也要独立；新不变式 `StateInvLoc.OrdInv`（同一绑定上依赖方的项都排在提供方之后）把要求从 `CoPair` 收窄到 `CoPairD`。再收窄到 cn 参与的操作对不行：`RecoveryLocPair.loc_pairs_not_enough` 里含 cn 操作的对都满足，另两个 fiber 的一对不满足，卸载后真实存储与影子不等。`RecoveryDep` 那一路的"只在操作之后"版本是 `recovery_dep_after`（`HRI` 与失败的一半都只对 `CoPairD`）。原陈述说收窄到"该 fiber 的撤销项所在键上的操作"；撤销项随执行变化，这里取它的静态上界，即 cn 可能操作的键。`RecoveryDep.v` 是另一个方向的收窄：它去掉依赖者对提供者的那一类操作对。两者已经合并：上面 `CoversN` 里的例外就是这一类，证法同 `RecoveryDep`，执行上多带不变式 `LoadFree`；`RecoveryDep.CoversD` 推出每个 cn 的 `CoversN`（`coversd_coversn`）。

- **Live-loc**，`theories/LiveLoc.v`。U 对提供者、共同提供者封闭，对 spawn 双向封闭，与 `closure_state` 相同，但不要 `Foot(U) ⊆ U`。`Bounded` 与秩只对 U 要求。三层分别是：
  1. `finitely_many_U`：任何一条生命周期执行（允许停顿）中，U 的 fiber 只走有限步，不需要公平性，U 外的 fiber 可以一直走。度量是 `Termination.v` 的度量，取在投影 `proj` 上、程序换成 `progU`。U 的 fiber 走一步，投影跟着走一步（`sim_step`），度量按字典序下降；U 外的 fiber 走一步，投影只在绑定的值上变（`ExtV`），度量不读这些值，所以不变。C-loc 要 `Foot(U) ⊆ U` 是因为它比较值；这里只数步数，用不到。这一层仍要 U 有界：度量还是 `Termination.v` 的数值度量 `Phi`，没有换成 `TermWF` 的良基度量（那里的下降是单步关系，这里要外部步不增、U 的步严格降，用到传递性）。U 内秩有上界不能去（2026-12-20，`LiveLocBound.live_loc_needs_bound`）：每个组件 spawn 下一个，体有界、`Above` 良基，除秩的上界外 `finitely_many_U` 的前提都成立，U 却走无穷多步；`cprog_rank_unbounded` 说这张表的任何秩都没有上界。
  2. `local_progress`：对任何向上封闭的组件集 P（依赖 P 的键的组件、P 能创建的组件都在 P 中），P 要么落定，要么 P 中某个 fiber 有生命周期动作可走。证明直接用 `quiet_settled_on`，在 P 上判定"有没有可走的动作"，还要求 P 中的组件在 `Above` 下良基（`Pacc`）。这比原陈述窄：原陈述只要 U 向下封闭，阻塞 U 的外部依赖者只需走一步退出动作。但外部依赖者 o 进入 Unloading 后，它的撤销还可能等 o 自己的依赖者，这条链一直往上走，出了 U 的义务能管的范围，所以这里把整个上方算进 P。
  3. `eventually_settled`：U 两个方向都封闭（第 1 层的封闭再加向上封闭）时（这时任何依赖边或 spawn 边的两端要么都在 U 中、要么都不在，U 与外部只共享名字计数器），在对 U 公平的调度下（`FairU`：U 的某个 fiber 有动作可走时，U 的某个 fiber 之后会走一步），U 在某个时刻落定，不论 U 外怎么运行。度量与第 1 层相同：每次 U 走一步度量下降，度量是良基的。`FairU` 是对 U 整体的公平，可以由按动作的弱公平（`WFair`，TLA 的 WF）推出（`wfair_fairU`、`eventually_settled_wf`）。关键是 `out_persist`：U 外的一步不会关掉 U 中 fiber 已经可走的生命周期动作。U 的 fiber 的守卫只读它自己的记录、它的目标视图（只看 U 的键）、依赖它的 provision 的 fiber、它的子 fiber；向上封闭保证依赖它的 provision 的 fiber 都在 U 中，U 外的 fiber 不能开始依赖 U，从而推迟 U 的卸载。原陈述的后半句"保持落定，直到下一个输入到达"也已证（`stays_settled`，合起来是 `settles_for_good`）：落定的 fiber 没有可走的生命周期动作（`settled_no_step`），U 外的一步也不改变落定性（`out_settled`），因为落定性只读 U 的 fiber 记录与它们的目标视图，目标视图只读 U 的键。这一条只要第 1 层的封闭条件，不要向上封闭，也不要秩：落定的 fiber 都不在卸载中，不读 `relied`。这里的执行不含输入，所以"直到下一个输入"就是"此后一直"。

### 4.3 说明

- C-loc 里 `Foot(U)` 必须包括 U 外的 fiber：U 外的插件在 U 提供的键上做操作，会改变 U 中 fiber 读到的值，这部分相遇检查省不掉。按依赖闭包取 U，按状态取的范围要大一些。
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

**状态（2026-12-11）。** M0–M2 在 `predict` 上已证，见 `theories/Locality.v`，不用公理：

- M0 是 `act_mono`；
- 框架性质 `act_frame_in`：两个组件列表在 P 之外一致，则 P 的波及集之外预测相同。波及集可以只取列表内的组件（`ConeIn`），因为 `act` 只看它读的那个列表；
- M1 是 `add_keeps`（加入只打开预测）与 `add_frame`（波及集外不变）；
- M2 是 `remove_only_off`、`remove_frame`、`impact_in_cone`；
- `cone_off` 与 `impact_exact` 是 M2 的精确版本：每个键在列表中至多一个提供者时，移除 P 关掉的恰好是 P 在列表内的波及集中原本为开的部分，波及集不能再缩小。这是 L5（紧性）在静态组装上的形式；
- `settled_frame` 经 `predict_settled` 把框架性质搬到实际状态：两个落定、无失败的状态，组件在 P 之外一致，则波及集外每个 fiber 的活跃与否相同。

原先留下的两处（2026-12-14 补上，`theories/LocalityBinds.v`）：

- 绑定：`settled_frame_binds`。一个键若所有可能的提供者都在波及集外，两个落定、无失败、组件在 P 之外一致的状态，要么都绑定它，要么都不绑定，拥有者是同一组件的 fiber。这就是 C-loc 的 `ClosureLoc.closure_binds` 取 U 为波及集的补：补对提供者封闭，因为提供者在波及集内时依赖者也在。原先设想经状态层的静态组装（`Dynamic.static_assembly`），用不着。绑定下的服务状态不在这里，那是 C-loc 服务状态部分的事，要相遇检查。
- 按实例移除：`remove_one`、`remove_one_dup`。从列表中去掉 c 的一个实例，在 c 的波及集外预测不变；列表里还有 c 的别的实例时，预测处处不变。预测只读哪些组件出现，所以按值移除（`remove_all`）与按实例移除的差别只在这一点。

`impact_in_cone` 的结论带双重否定，因为对任意的 C，`Cone` 的成员关系不可判定；它的逆否命题 `remove_frame` 没有这个问题。这不是缺口。

**M3 的状态（2026-12-12）。** 已证，见 `theories/OpenWorld.v`，不用公理。义务改为对一个组件列表陈述（`CheckedIn L`）：`ProvOK`、L 内的秩及其上界，以及 L 内两个组件的操作对被 G 覆盖。

- 相对化：L 通过检查，并且对 spawn 与反应封闭，输入只插入 L 的组件，那么合流与静态组装成立，与表中其余组件无关（`open_confluence`、`open_static`）。证法是把 L 外的组件换成空组件，由 `CatalogExtension` 得到两张表下的执行相同。
- 链接：S 通过、P 通过、S ⇔ P，则 S ++ P 通过（`link_checked`、`link_confluence`）。⇔（`Compat`）只涉及 P：P 的新组件不在 S 的任何组件之下，即 S 的组件既不依赖它们提供的键，也不由它们创建；S 与 P 的组件在同一个键上的操作对被覆盖。后一条正是"只针对 P 涉及的键增量计算"。秩取 S 的秩，P 的新组件整体放在 S 之上。
- 与原陈述的差别：提供不相交不进 ⇔。根的冲突插入被 `O-Insert` 拒绝，不出现在 `DRun` 中；spawn 的冲突是失败（`EConflict`），合流定理排除；检查本身用不到这一条。
- 增量组装等于从头组装（`incremental`）：先插入 S、等它落定、再插入 P，与一次插入 S ++ P 再落定，是同一串输入的两个执行，差别只在生命周期步落在插入之间的哪里，所以直接由合流得到。
- "S ∪ P 的组装在 P 的波及集之外等于 S 的组装"就是 `Locality.settled_frame`，没有再包装成执行上的推论。

## 6. 不属于这个缺口的

- **装上再卸掉等于没装。** `scomps` 消去一对插入与退役，由 `static_assembly` 直接得到，只缺一个具名推论。
- **插件之间观察上的无干扰**（P 读到的值只取决于它的依赖闭包）。在共享可变服务上不成立：执行过程中别人对键 k 的操作会改变 P 读到的值。它只在冻结读取的贡献模型下成立（`Services/FrozenContrib.v`），适合作为贡献模型的性质，不放进核心。论文定理 80 之后也说明了它只讲状态，不讲沿途的 emission。

## 7. 次序与落点

| 步 | 内容 | 落点 | 依赖 |
|---|---|---|---|
| 1 | M0、M1、M2（无 spawn） | `theories/Locality.v`，建在 `Predict.v` 上：**已完成**（第 5 节末） | — |
| 2 | L1：落定起点、无 `O-React`，含 spawn | `theories/Reach.v`，建在 `Termination.v` 的 `lstep_effects` 上：**已完成**（第 3.2 节末）；中途的编排输入与不落定的起点在 `theories/ReachMulti.v`，**已完成** | 波及集的定义 |
| 3 | L2、L3、L5 | `theories/ReachState.v`（L2、L3）、`theories/ReachTight.v`（L5）：**已完成**（第 3.2 节末）；L3 有度量形式，数值界在 `theories/ReachCost.v`（按秩递归，较粗）与 `theories/ReachFiber.v`（按 fiber，定理 73 的形式），L5 针对实际波及集 | L1 |
| 3' | L4：先证单输入、静止起点、对所有调度的版本；再给多输入交错下加载两次的例子，以及存在形式或按秩调度的版本 | 前半 `theories/ReachOnce.v`：**已完成**（无 spawn，允许失败，第 3.2 节末）；后半：例子在 `theories/Counterexamples/ReachTwice.v`，存在形式在 `theories/ReachExists.v`（"先拆后建"，起点可以是任何可达状态），**已完成**；先拆后建的所有执行（`reach_L4_tfirst`）与按秩调度（`theories/ReachRank.v`，即 incremental 课题 D 第 2 条的原提法）也**已完成**；含 spawn 时单输入、按秩调度都有反例（`theories/Counterexamples/ReachSpawn.v`），耐心的调度下成立、存在形式也成立（`theories/ReachPatient.v`），安全的执行（没有持有子 fiber 的加载失败）里单输入对所有调度成立（`theories/ReachSafe.v`），**已完成** | L1 |
| 4 | 反应作为输入（spawn 已含在第 2 步） | `theories/ReachReact.v`：L1 **已完成**（第 3.2 节末），反应可在执行中任意时刻、任意 fiber 上发生；L2、L3 在 `theories/ReachStateR.v`，L5 在 `theories/ReachTight.v`，**已完成**（L3 只对没有发生反应的 fiber）；L4：单个反应作为输入时成立（`ReachOnce.reach_L4_react`），中途的反应算作多个输入 | L1 |
| 5 | C-loc、F | F：`theories/FailAbsent.v`，**已完成**（在核心，不需要 errors/）；C-loc：活跃部分 `theories/ClosureLoc.v`，服务状态部分 `theories/ClosureProj.v`，**已完成**；陈述改为 `Foot(U) ⊆ U`，U 对 spawn 双向封闭（第 4.2 节末）；终态落定由静止与 Up 上的秩推出（`closure_quiet`） | L1、M2 |
| 6 | Live-loc | `theories/LiveLoc.v`：**已完成**，第 2、3 层比原陈述窄（第 4.2 节末）：局部无死锁对向上封闭的集合陈述，落定要求 U 两个方向都封闭，在按动作的弱公平下成立 | C-loc |
| 7 | Rec-loc、M3 | Rec-loc：`theories/RecoveryLoc.v`；M3：`theories/OpenWorld.v`。**已完成**（第 4.2 节末、第 5 节末） | — |

其余事项：

- **笔记。** 按 ROUTES.md 第 2 条的约定，核心的结果进 `dsh0.rkt`。L1、L2、L5、F、M0–M2 已于 12-13 写入 dsh0 的"波及范围"一节；L3 的数值界、L4、C-loc、Live-loc、Rec-loc、局部的 F、M3 于 12-16 写入。
- **对照 Cordis。** 论文算法 3（`notify`）只对 `fiber.inject` 含变动键的 fiber 调用 `refresh`，形状与 L1 一致。checker 的检测见 `checker/reach/l1.mjs`（12-15）。结果如下：随机组件表在上游与 dsh 自带的 Cordis 上各跑 2000 轮，没有违反，波及集外的 fiber 连 `refresh` 都没有被调用过；28 个真实插件逐个重启宿主服务，共 1428 个输入，有 1 处违反，出在 dshmarket。它在 webServer 作用域的 effect 里通过外层插件的 `ctx` 建 fiber，又在这个 effect 清理时处置它，所以这个 fiber 挂在插件下面，却跟着 webServer 重启。这不是 Cordis 的调度违反 L1，而是 Cordis 允许 spawn 到别的作用域，演算的 spawn 只能建出自己的孩子。要把它纳入演算，波及集就得按建立者计算，而不是按父亲计算。详见 `checker/reach/README.md`。
- **对论文的建议。** 若 L1 与 F 证出，可以建议论文把 §5.3 的"reactivates only the dependents whose resolved dependency changed"落到一条定理上，并改正 §4.4 Failure 中"in nothing else"的说法。

## 8. 与已有调研的关系

这个缺口在 11-25 的调研里已经发现了一半，当时没有往下做。下面按报告列出对应关系，以及它们对本文陈述的影响。12-11 针对本文又做了一轮调研，结论与文献表见 [research/locality.md](../research/locality.md)，上文各节已按它修改：L1 的措辞与 L5、L4 超出先例的一点、L2 的证法、C-loc 的假设—保证形式、Live-loc 的三层与守卫带来的阻塞、M0 与影响集、M3 照 Cardelli、Kramer–Magee 的改正。

### 8.1 增量计算与构建系统（[research/incremental.md](../research/incremental.md)）

- **最小性。** 第 1 节引 Build Systems à la Carte 的定义 2.1：每次构建每个任务至多执行一次，而且只执行传递依赖于已改变输入的任务。第 3.3 节的结论是演算"无对应定理"。这条定义正好拆成本文的两条：后半句"只执行传递依赖者"是 L1，前半句"至多一次"是 L4。L1 可以看作最小性在一个有共享可变状态、有撤销的模型上的对应物。
- **纵向与横向。** 第 3.4 节把整体重载分成两层：纵向，一个 fiber 撤销整个累加器；横向，受影响的是提供者的整个上闭包。本文只讨论横向，L1 说横向最多到波及集为止。纵向对应"只重做后缀"，即课题 B 的局部回卷，现有 `tla/Rewind.tla` 的有界模型。它与 L1 互补，在 L1 证出之后接着做最自然：局部回卷能把一个波及集内 fiber 的重载缩短，但不改变波及集本身。
- **提前截断。** 第 3.3 节与课题 C 说明核心做不到按内容截断：依赖者在提供者绑定上的写入随 `UProv` 撤销一起消失。[research/recheck.md](../research/recheck.md) 第 1.1 节补充：在冻结读取的贡献服务上，依赖者的效应是一列贡献，可以改指到新 pid，所以截断的障碍只剩工程上的。对本文的影响是：第 3.1 节按"可能提供"传递的波及集，是核心的正确定义；带截断的扩展可以有更小的波及集（在内容未变的提供者处停下），那是一条扩展上的 L1，不放进核心。
- **课题 D。** 第 1 条（`view_coherent`，菱形依赖中不会出现新旧混搭）与本文无关；第 2 条就是 L4 的多输入部分，已在第 3' 步做完：按秩调度时至多一次（`ReachRank.v`）。

### 8.2 动态组件与 DSU（[research/components-dsu.md](../research/components-dsu.md)）

- **quiescence 与 tranquility 主要讲时机。** Kramer–Magee 要求被改的节点及所有可能向它发起事务的节点都被动化；Vandewoude 等批评这样"被动化的范围大，打扰正常运行"，tranquility 把条件缩到直接邻居，以降低扰动。两者都是"某一刻能否安全动手"的前提（报告问题 4）。
- **改正。** 读了原文才知道，Kramer–Magee 其实说了扰动到哪里：摘要要求"cause no disturbance to the unaffected part of the operational system"，§II.A 要求管理系统从变更说明确定"a minimal set of nodes which are affected by the change. The rest of the system should be able to continue its execution normally"，并按连接图静态构造出这个集合（CPS）。但这是设计目标加一个构造，没有关于执行的定理，"最小"也没有证明。上面"代价是被动化的范围大"一句，components-dsu.md 1.1 节把它写成了 Kramer–Magee 的自述，实际是 Vandewoude 等的批评。详见 [research/locality.md](../research/locality.md) 第 1.2 节。
- **对本文的意义。** DSU 文献把"低扰动"当作设计目标，却把它放在动手的前提里；L1 把它变成关于执行的定理。报告的对照表里 tranquility 一行记为"无对应，也不应该有"：把守卫放宽到只看局部，依赖者会看到被拆了一半的服务。L1 不需要那种放宽，波及集内照旧整体卸载，波及集外本来就不动。这是 L1 可以对外主张为新结果的依据之一。
- 报告同一问题还说明 BGP13、Aeolus 都按计划执行或只问可达性，不讨论任意执行的汇合，所以也没有范围性质。

### 8.3 结构化并发与监督（[research/concurrency.md](../research/concurrency.md)）

- **OTP 的监督策略是范围的选择。** `one_for_one`、`one_for_all`、`rest_for_one` 决定一个子进程终止后重启谁，由用户为每个监督者选定。演算里没有这个选择：范围由依赖边决定，就是波及集。`Ext/Supervisor.v` 的 `sup_rest_for_one` 是它在终点上的形式（第 4.3 节），L1 应用到 `IRestart` 上，就是同一件事在过程上的形式。
- **Neykova 与 Yoshida（CC 2017）。** 他们从多方协议抽取进程间的因果依赖，静态计算故障后需要恢复的最小范围，在部分协议上优于 Erlang 内建的静态策略。这和本文按组件表静态计算波及集是同一个思路，可以作为 F 与 L1 的对照文献。报告是转述，引用前要读原文。
- 报告指出没有检索到 OTP 监督树（含重启强度）的完整机械化语义，所以 F 和监督者升级（ROUTES 调研课题里未做的一项）放在一起，也有对外的价值。

### 8.4 小结

| 本文 | 已有调研 | 状态 |
|---|---|---|
| L1 | 最小性的后半句（incremental 3.3）；DSU 的低扰动目标（components-dsu 1.1） | 都只指出没有定理 |
| L4 | 最小性的前半句；incremental 课题 D 第 2 条 | 单输入、静止起点、无 spawn 的版本已证，对所有调度成立（第 3.2 节）；多输入下对所有调度不成立，有反例（`ReachTwice.v`）；存在形式已证，调度是先拆后建（`ReachExists.v`），先拆后建的所有执行也成立；按秩调度成立（`ReachRank.v`，课题 D 第 2 条）；单个反应作为输入时成立；含 spawn 时单输入与按秩调度都有反例（`ReachSpawn.v`；按秩调度只违反无 spawn 一条的反例 `ReachRankSpawn.v`），耐心的调度下成立，存在形式也成立（`ReachPatient.v`），安全的执行里单输入对所有调度成立（`ReachSafe.v`）；起点落定不能只要求波及集内（`ReachTwiceLocal.v`） |
| 波及集的定义 | 提前截断（incremental 课题 C，recheck 1.1） | 核心按 pid；更小的波及集留给冻结读取上的扩展 |
| 纵向（不在本文） | 局部回卷（incremental 课题 B，`tla/Rewind.tla`） | 只有 TLA+ 版；接在 L1 之后 |
| F | OTP 策略、`sup_rest_for_one`、Neykova–Yoshida（concurrency 1.3） | 终点上"该回来的都回来"已证（`sup_rest_for_one`）；"不该动的没动"在终点上是 `fail_two`，在过程上是 L1：`Reach.v` 的执行允许失败，波及集外的 fiber 一步不走，失败与随后的回卷都碰不到它们 |
