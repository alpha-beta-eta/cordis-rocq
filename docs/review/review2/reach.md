# 第二轮陈述审查：波及范围 L1–L5（Reach 系列）

针对 HEAD `dde98c0`。范围：`theories/Reach*.v` 共 17 个文件，以及 docs/LOCALITY.md（第 3.2、7 节）、docs/LEDGER.md、docs/ROUTES.md "PL 调研课题"、README.md、docs/DIGEST.md 里提到这些定理的句子。

方法同 docs/review/REVIEW.md：在临时目录 `checks/reach/` 下写 .v，在 `D:\cordis-rocq` 用 `coqc -Q theories Cordis` 编译。**[已验]**：用 coqc 检查过（证明或 `vm_compute` 计算）；**[推断]**：读代码得出，没有机械检查。

检查文件：

| 文件 | 内容 |
|---|---|
| `about.v` | 主定理的 `About` 与 `Print Assumptions`：21 条全部 "Closed under the global context" |
| `lb_hwf.v` | `ReachCost.Lb` 随 `Rb` 的增长；`ReachTight` 的 `Hwf` 由 `Hrank` 加秩上界推出 |
| `counter.v` | `twice_rank` 起点落定、`TInv h2`；两个 spawn 反例都不是耐心的执行 |
| `safe.v` | 一个含 spawn、没有加载失败的执行满足 `reach_L4_safe` 的全部前提 |
| `tight.v` | `reach_L5` 的前提在具体实例上同时成立（种子以外的 Active fiber、走到静止的执行） |
| `fiber.v` | `turns_pre_le` 的前提 `n < next γ` 不能去掉 |

## 总结

没有发现空真或前提矛盾。`SafeRun` 不排除 spawn，L5 的前提可以同时满足，两个 spawn 反例都只破坏它们声称破坏的前提，L3 的两个界都不含执行长度本身。问题都在文档措辞，以及一处数值界依赖全局量。

| 编号 | 位置 | 严重程度 | 一句话 | 建议 |
|---|---|---|---|---|
| R1 | DIGEST.md:45；LOCALITY.md:95、134 | 夸大 | "L1 的范围是紧的（L5）"：形式化只证了**实际**波及集 `ConeA` 中原本 Active 的 fiber 一定动，而且只对重启；L1 用的静态波及集不紧，LOCALITY 第 134 行自己也这么说 | DIGEST 改为"对重启，实际波及集中原本 Active 的 fiber 都必定动；静态波及集只是上近似"；第 95 行的原陈述加注；第 134 行"恰好"改为"包含于" |
| R2 | `ReachCost.reach_L3_bound`；README.md:245、LOCALITY.md:93/129 | 夸大 | 界 `Lb c0 (S Rb)` 里的 `Rb` 是**整张组件表**的秩上界。波及集只占秩 0 时，表每高一层，界就平方一次 **[已验]**。"whatever lies outside"、"与系统其余部分的大小无关"不成立 | 把 `Hbnd` 收窄到 Z 中组件经 spawn 可达的组件上，或在文档里写明界依赖全局秩高度 |
| R3 | `ReachFiber.turns_pre_le`/`fiber_pre`/`turns_lower`/`fiber_lower`；README.md:164、246 | 文档不一致 | 四条都要求 `n < next γ`（执行开始时已分配）。README 写成对所有 fiber 成立；对执行中 spawn 出的 fiber 不成立 **[已验]** | README 两处加"for a fiber allocated at the start of the run" |
| R4 | README.md:165、250 | 文档不一致 | `reach_L4_rank`、`reach_L4_lowest`、`reach_L4_tfirst` 都有前提 `Hns`（组件体不 spawn），README 只写了"no spawn item" | README 两处补上 "without spawn in component bodies" |
| R5 | LOCALITY.md:149 | 夸大 [推断] | "`ReachRank.v` 的两个前提（组件体不 spawn、起点没有 spawn 项）都用得上"：`twice_rank` 同时违反两条，只说明两条不能**一起**去掉，没有说明每一条单独必要 | 改为"`twice_rank` 同时违反两条前提"；若要说每条都必要，各给一个只违反一条的反例 |
| R6 | LOCALITY.md:155 | 无问题（建议补机械化） | "两个反例都不耐心"仓库里没有证明；我已用 `reach_L4_patient` 推出两者都不是 `Patient` **[已验]** | 照 `twice_unsafe` 的写法在 `ReachPatient.v` 里加 `twice_not_patient`、`twice_rank_not_patient` |

## R1. "L1 的范围是紧的"：夸大

**文档原话。**
- docs/DIGEST.md:45："一次改动之后，依赖链之外的 fiber 一步都不走（L1），而且这个范围是紧的（L5）。"
- docs/LOCALITY.md:95（原陈述）："L5（紧性）。在 `TotalProv` 下，对 `IRestart`，波及集中原本 Active 的 fiber 都至少走一步。所以 L1 的范围对重启是紧的，不能再缩小。"
- docs/LOCALITY.md:134（状态）："紧性对静态波及集不成立……所以 L5 针对**实际波及集** `ConeA`……`cone_actual_in` 说 `ConeA` 包含于 L1 的静态波及集，两者的差恰好是'被绑定'与'可能提供'的差。"

**实际陈述**（`ReachTight.v:403`）：

```
reach_L5 : TInv γ0 -> settled γ0 -> step γ0 (ORestart n0) = Some γ1 ->
  ConeA γ0 n0 n -> fibers γ0 n = Some f -> life f = Active acc w ->
  quiet γ -> ~ ConstRun n f γ1 γ
```

这条陈述是全称的：**每一段**走到静止的执行都会改变 n 的记录，不只是"存在一个例子"。所以对实际波及集，"紧"成立：任何合理的波及集都必须包含 `ConeA` 中原本 Active 的 fiber。限制有三条：

1. 只对 `ORestart`，不覆盖插入、撤除、复位；
2. 只对 `ConeA`（从 γ0 的绑定与父子关系读出），而 L1 的 `ConeN` 按"可能提供"、"可能 spawn"静态计算。`ConeN ∖ ConeA` 中的 fiber 可以一直不动，L1 的范围因此不紧。LOCALITY 第 134 行自己说明了这一点，DIGEST:45 和第 95 行的原陈述没有改；
3. `ConeA` 中原本 Inactive 的 fiber（例如在等待的依赖者）不在结论里。

另外，`cone_actual_in` 只证了 `ConeA ⊆ ConeN`。第 134 行的"两者的差**恰好**是'被绑定'与'可能提供'的差"没有形式内容：差集里还有原本 Inactive 的 fiber、经 `SpawnStar` 计入的依赖者等 **[推断]**。

**非空真的证据 [已验]。** `tight.v`：在 `ReachTwice` 的实例上，于落定的 `g0` 重启 E（fiber 0），A（fiber 1）属于 `ConeA g0 0`（`a_in_coneA`），在 g0 是 Active（`a_active`）；执行 `r` 走到静止状态（`hq`，用 `quietb_ok` 计算）。`reach_L5` 的全部前提同时成立，`l5_applies` 编译通过，`Print Assumptions` 为 "Closed under the global context"。

**建议。** DIGEST:45 改为"L1 的波及集是静态上近似；对重启，实际波及集（按绑定与父子关系）中原本 Active 的 fiber 在任何走到静止的执行里都必定动（L5）"。LOCALITY 第 95 行的原陈述加一句"见本节末，紧性只对实际波及集成立"。第 134 行"恰好"改为"包含于"，或补一条刻画差集的引理。

## R2. L3 数值界依赖全局秩高度：夸大

**文档原话。**
- LOCALITY.md:93（原陈述）："L3（代价）。执行的步数不超过 `Cone(i)` 上论文定理 73 的界之和，与系统其余部分的大小无关。"
- LOCALITY.md:129："界只依赖 Kb、Rb、A 与 c，与波及集外有多少 fiber 无关。"
- README.md:245："After one input, the length of every lifecycle run is bounded by the counts of reach fibers per rank, whatever lies outside"。
- README.md:163："every lifecycle run is bounded by the reach alone"。

**实际陈述**（`about.v` 中 `About reach_L3_bound` 的输出）：

```
forall Rb, (forall c : C, rank c <= Rb) -> ... ->
length ls <= Lb Kb A (c0 Σ rank γb Z) (S Rb)
```

`Rb` 由 `Hbnd : forall c, rank c <= Rb` 约束，对**所有**组件成立，包括与波及集毫无关系的组件。按定义 `Lb c (r+1) = Lb c r + M·c(r) + Lb c r · M · (c(r) + Lb c r)`，即使 `c(r) = 0`，每多一层也有 `Lb c (r+1) ≥ M · (Lb c r)²`。

**证据 [已验]**（`lb_hwf.v`）。取 Kb = A = 0（M = 24），波及集只在秩 0 有一个 fiber（`c1 r = if r =? 0 then 1 else 0`）：

```
lb_rb0 : ReachCost.Lb 0 0 c1 1 = 24        (Rb = 0)
lb_rb1 : ReachCost.Lb 0 0 c1 2 = 13848     (Rb = 1)
lb_step : Lb 0 0 c (S r) >= Lb 0 0 c r * 24 * Lb 0 0 c r
```

（Rb = 2 时约为 4.6·10⁹，unary nat 下直接计算会耗尽内存。）所以在表里另加一串与波及集无关、秩为 1, 2, … 的组件，界会按层平方增长。"与波及集外有多少 fiber 无关"字面上成立（`c0` 只数 Z 中的 fiber），"whatever lies outside"和"与系统其余部分的大小无关"不成立。

这不是证明的错误：执行中 spawn 出的 fiber 秩可以高于 Z 中所有 fiber，所以高层的步数确实要算。但能到达的秩只有 Z 中组件经 spawn 可达的那些组件的秩（spawn 边属于 `Above`，见 `ReachSpawn.hypR_rank` 的第二种情形）**[推断]**。

**建议。** 把 `Hbnd` 换成"Z 中 fiber 的组件经 `SpawnStar` 可达的组件，秩不超过 Rz"，界写成 `Lb c0 (S Rz)`；或者至少在 README:245/163 和 LOCALITY:129 写明界还依赖整张表的秩上界 Rb。

## R3. 按 ≺ 前驱的界只对执行开始时已分配的 fiber：文档不一致

**文档原话。**
- README.md:246："Per fiber, the steps a fiber takes are at most a constant times one plus the turns of its target, and its target turns only at steps of its ≺-predecessors or at its disposal"。
- README.md:164："every turn happens at a step of strictly lower rank, so `n` takes at most ..."，以及 "every turn happens at a step of a fiber whose component may provide a key `n` depends on, or at `n`'s disposal (at most once)"。
- LOCALITY.md:133 对 `turns_lower` 写明了"执行开始时已分配的 fiber"，后面"照论文只数 ≺ 前驱也成立（`turns_pre_le`、`fiber_pre`）"没有重复这个限制。

**实际陈述。** `turns_pre_le` 的前提是 `CInv n c γ`，其中含 `n < next γ`；`turns_lower` 的前提 `RInv n r γ` 同样含 `n < next γ`；`fiber_lower`、`fiber_pre` 都显式要求 `n < next γ`。

**这个前提不能去掉 [已验]**（`fiber.v`）。在 `ReachSpawn.twice` 里，fiber 4（第一个 P，组件 3）在 `g1` 时还没分配（`not_alloc : next g1 <= 4`）。它在 run1 中被 A 的一步 spawn 出来，之后被 A 退役：

```
turns4 : ReachFiber.turns ... 4 ReachSpawn.g1 ReachSpawn.run1 = 2
pre4   : ReachFiber.pre_steps ... 3 ReachSpawn.g1 ReachSpawn.run1 = 0
```

2 > 0 + 1，所以对执行中新建的 fiber，"target 只在 ≺ 前驱的步或自己被弃置时变化"不成立：创建它的那一步是父的步，而父不是 ≺ 前驱。

**建议。** README:164、246 加上 "for a fiber allocated at the start of the run"；LOCALITY:133 在 `turns_pre_le` 处重复这个限制。若要覆盖 spawn 出的 fiber，可以把父的步也计入 V(n) 的来源。

## R4. 按秩调度、先拆后建的版本漏写"组件体不 spawn"：文档不一致

**文档原话。**
- README.md:165："if a fiber begins only when no lower-rank fiber has another lifecycle step, every fiber begins at most once, from any state with no spawn item and with any inputs in flight"。
- README.md:250："Under rank-ordered scheduling at-most-once holds, from any state without spawn items and whatever inputs are in flight; also for every teardown-first run"。

**实际陈述**（`about.v` 中 `About reach_L4_rank`）：

```
reach_L4_rank : ... (forall c c', ~ SpawnIn Σ c' (body Σ (prog c))) -> ...
  TInv γ -> NoSpawnInv γ -> Lifecycle ls -> RankRun γ ls -> ... -> begins n ls <= 1
```

`Hns` 是节假设（`ReachRank.v:58`）。`reach_L4_tfirst` 所在的 `ReachExists.v` 同样有 `Hns`（第 46 行）。"无 spawn 项"与"组件体不 spawn"是两回事：`ReachSpawn.twice_rank` 正说明组件体 spawn 时按秩调度不成立。LOCALITY.md:147、LEDGER.md:58 写对了，README 两处漏了。

**建议。** README:165、250 补上 "without spawn in component bodies"。`ReachRank.v` 头注释第一段也只提了 `NoSpawnInv`，建议同样补上 `Hns`。

## R5. "两个前提都用得上"没有被反例单独支持：夸大 [推断]

**文档原话。** LOCALITY.md:149："缺口是被拦住的父……所以 `ReachRank.v` 的两个前提（组件体不 spawn、起点没有 spawn 项）都用得上。"

**实际情况。** `twice_rank` 的结论是 `LowRun h2 run2 /\ ... /\ begins 5 run2 = 2 /\ ~ NoSpawnInv h2`。实例的组件体 spawn（X spawn P），起点 h2 也有 spawn 项，**同时**违反两条前提。它只说明两条不能一起去掉，没有说明：

- 组件体不 spawn、起点有 spawn 项（来自反应）时，按秩调度会失败；
- 组件体 spawn、起点没有 spawn 项时，按秩调度会失败。

`twice`（单输入，起点没有 spawn 项）也不能补上第二种情形：D 开始时秩更低的 A 还在加载，不是 `RankRun`。两条前提是否各自必要，我没有找到证明或反例，所以标 [推断]。

我核对过反例的其余部分，都成立 **[已验]**（`counter.v`）：`settled_h0`（起点 h0 落定，与文档"落定的起点"一致）、`tinv_h2`（h2 满足 `reach_L4_rank` 的 `TInv` 前提）；`LowRun` 在仓库里已由 `lowrunb` 逐步计算验证。

**建议。** 改为"`twice_rank` 同时违反这两条前提，说明不能一起去掉"。若要说每一条都必要，各补一个只违反一条的反例。

## R6. "两个反例都不耐心"：成立，建议机械化

**文档原话。** LOCALITY.md:155："上面两个反例都不耐心：`twice` 里 D 开始时 A 还在加载；`twice_rank` 里 D 开始时 R 还能 `L-Leave`。"

仓库里没有对应引理（`twice_unsafe` 只覆盖了 `ReachSafe`）。我用 `reach_L4_patient` 推出了两者 **[已验]**（`counter.v`）：

```
twice_not_patient      : ~ ReachPatient.Patient ... ReachSpawn.g1 ReachSpawn.run1
twice_rank_not_patient : ~ ReachPatient.Patient ... ReachSpawn.h2 ReachSpawn.run2
```

（秩上界分别取 5 与 4；`Print Assumptions` 为 "Closed under the global context"。）

**建议。** 在 `ReachPatient.v` 末尾照 `ReachSafe.twice_unsafe` 的写法加这两条。

## 重点问题逐条的结论

- **L5 是否只给出一个例子？** 不是。`reach_L5` 对每一段走到静止的执行全称成立。限制见 R1。
- **L3 的界是否平凡？**
  - `cost_bound`/`reach_L3_bound` 的界只含 Kb、A、Rb 与 Z 中每个秩的 fiber 数，不含执行长度；问题只在 Rb 是全局量（R2）。
  - `fiber_bound` 的 V(n)（`turns`）是执行相关的量，与论文定理 73 同形；`fiber_pre` 再把 V(n) 换成 ≺ 前驱的步数。没有前驱的 fiber 得到常数界 3Cy + 2(A−Kb)，所以递归有基础，不平凡。`FInv` 只要求 `TInv` 与 n 的撤销列表不超过 A，可以满足。
- **`SafeRun` 是否排除了一切 spawn？** 没有 **[已验]**（`safe.v`）。从初始状态（落定）插入 `ReachSpawn.progR` 的 X，执行 `[LBegin 0; LStep 0; LStep 0; LStep 0; LBegin 2; LStep 2; LStep 2]`。其中 X spawn 出 fiber 2（组件 P，父为 0，终态 Active，`spawned`），没有加载失败（`nofail`，用布尔检查 `nfb` 及其正确性引理 `nfb_ok` 证明）。`reach_L4_nofail` 的全部前提成立（`applies`）。`SafeStep` 只排除"加载失败时持有 spawn 项"，spawn 后成功的加载不受影响。
- **耐心调度、按秩调度可以满足吗？** 耐心的执行总存在（`patient_exists`，仓库已证）；`LowRun` 蕴含 `RankRun`（`lowrun_rankrun`），秩最低者先走总可行。两者都不平凡：`twice`、`twice_rank` 都不满足（R6）。
- **反例是否只破坏所说的那一条？**
  - `twice`：`spawn_hyps` 给出 `reach_L4` 除 `Hns` 外的全部前提。
  - `two_inputs`：`twice_hyps` 给出 `reach_L4` 的全部前提，只多了第二个输入。
  - `twice_rank`：同时破坏 `Hns` 与 `NoSpawnInv`（R5），其余前提成立 **[已验]**。
- **`InputAt`、`settled`、`TInv` 能否同时成立？** 能。`twice_hyps`、`spawn_hyps`（仓库）给出非平凡的落定起点；`safe.v` 用初始状态加插入，`tight.v` 用重启。

## 逐条核对过、没有问题的

以下定理的陈述与 LOCALITY.md 第 3.2 节、README Layout/Metatheory map 的描述一致，`Print Assumptions` 无公理 **[已验]**，前提可同时满足（见上节）：

- `Reach.v`：`reach_L1`、`reach_changed`、`outside_frozen`。结论比 LOCALITY 第 91 行的不变式强（记录、target 都与 γ0 相同，且没有生命周期规则可走）。
- `ReachMulti.v`：`outside_frozen_multi`、`reach_L1_multi`、`reach_L1_unsettled`。`MRun` 中插入只允许 `SeedC` 的组件，撤除、重启、复位只允许 `~ ~ InZ` 的 fiber，与文档一致。
- `ReachReact.v`：`reach_L1_react`、`reach_react`。`Grown` 只允许 Active 的撤销列表上多出 spawn 项。
- `ReachMR.v`：`outside_frozen_mr`、`reach_L1_mr`、`reach_L1_mr_unsettled`。
- `ReachState.v`：`state_frame`、`measure_frame`、`run_steps_inside`、`reach_L2_L3`。L2 第一条只保 pid 与拥有者（`KeyAgree`），不保值，与 LOCALITY:127 的表述一致；`Decl` 由 `decl_init`、`decl_step` 在可达状态上成立。
- `ReachStateR.v`：`state_frame_react`、`measure_frame_react`、`reach_L2_L3_react`（L3 只对没有发生反应的 fiber，文档写明了）。
- `ReachTight.v`：`reach_L5`、`cone_actual_in`；`ReachTightR.v`：`reach_L5_react`。陈述本身没有问题，文档措辞见 R1。前提 `Hwf`（`fun c' c => Above c c'` 良基，即不存在无限上升链）不能单由 `Hrank` 推出，但加上秩上界就能推出，见 `lb_hwf.v` 的 `hwf_from_rank` **[已验]**。有限组件表总能满足它，LOCALITY:134"需要的是秩的良基性"是准确的。
- `ReachCost.v`：`cost_bound`。数学上没有问题，措辞见 R2。
- `ReachFiber.v`：`fiber_cost`、`fiber_bound`，对任意 n 成立，含执行中新建的 fiber（`psi` 对未分配的名字取 1 + Cy）。`turns_lower`、`fiber_lower`、`turns_pre_le`、`fiber_pre` 的陈述带 `n < next γ`，是对的，文档见 R3。
- `ReachOnce.v`：`reach_L4`、`reach_L4_react`。
- `ReachTwice.v`：`two_inputs`、`twice_hyps`。
- `ReachExists.v`：`reach_L4_exists`、`reach_L4_reachable`、`reach_L4_tfirst`（README 漏写 `Hns`，见 R4）。
- `ReachRank.v`：`reach_L4_rank`、`reach_L4_lowest`、`ns_reachable`（README 漏写 `Hns`，见 R4）。
- `ReachSpawn.v`：`twice`、`spawn_hyps`、`twice_rank`（措辞见 R5）。
- `ReachPatient.v`：`reach_L4_patient`、`patient_exists`、`reach_L4_exists_spawn`、`reach_L4_reachable_spawn`。
- `ReachSafe.v`：`reach_L4_safe`、`reach_L4_nofail`、`reach_L4_react_safe`、`twice_unsafe`。

两点只作说明，不算问题：

- **L4 按 fiber 名计数，没有按规范名。** LOCALITY:94 原陈述要求有 spawn 时按 `SpawnConf.CN` 计数，`ReachSafe`、`ReachPatient` 实际按名字计数（`begins`）。按名字计数可能漏掉"同一个逻辑子 fiber 以新名字重新开始"。在安全的单输入执行和耐心的执行里，上行段没有 fiber 离开或被撤除，父 fiber 至多开始一次，所以每个逻辑子 fiber 至多以一个新名字开始一次，两种计数在这里一致 **[推断]**。如果作者认为有必要，可以在 LOCALITY 里写一句。
- **L5 结论是"记录变了"，原陈述是"至少走一步"。** 子 fiber 的记录可能先被父的 `L-RetireChild` 改动。但走到静止时，Active 的 fiber 必须自己 `L-Leave`，被撤除的 fiber 必须自己 `L-Remove`，所以两种读法在这里等价 **[推断]**。
