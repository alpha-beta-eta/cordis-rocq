# 陈述审查第二轮：坏插件的隔离、单调性、开放世界、恢复的局部与成组形式

针对 HEAD `dde98c0`。范围：`FailAbsent.v`、`ClosureLoc.v`、`ClosureProj.v`、`LiveLoc.v`、`RecoveryLoc.v`、`RecoveryGroup.v`、`RecoveryDep.v`、`Locality.v`、`LocalityBinds.v`、`OpenWorld.v`、`NoReuse.v`，以及 `Summary.v`、`Termination.v`、`Progress.v`、`Recovery.v`、`Confluence.v`、`Dynamic.v` 自 `0847a9a` 以来的改动。对照 docs/LOCALITY.md、LEDGER.md、PROMISES.md、CONTRACT.md、DIGEST.md、ROUTES.md、README.md 与 checker/link/README.md。

**[已验]**：用 coqc 检查过（检查文件都在 `checks/iso/`，在 `D:\cordis-rocq` 下用 `coqc -Q theories Cordis` 编译通过）。**[读码]**：逐行读了 Rocq 或 JS 源码，没有写机械检查。**[推断]**：推理得出，未检查。

范围内所有主定理的 `Print Assumptions` 都是 `Closed under the global context`（`about.v`）**[已验]**。没有发现前提互相矛盾、导致定理空真的情形（N1 那一类）。最重要的是 I1 与 I3：F 的前提是全局的，而文档把它算作"坏插件的隔离"；Live-loc 第 3 层的封闭条件让 U 与外部之间没有任何依赖边，文档却说它处理了外部依赖者挡住 U 的情形。

## 总结

| 编号 | 位置 | 严重程度 | 一句话 | 建议 |
|---|---|---|---|---|
| I1 | `FailAbsent.v` 全部定理；LOCALITY.md:214、PROMISES.md:72–73、DIGEST.md 2.6 | **前提偏强** | 节假设 `Hrank` 要求**整张表**（含从未插入的组件）有秩；`CInv0` 要求**每个** Active fiber 完整提供。一个与坏插件无关、违反 `TotalProv` 的插件，或表里一个自环组件，就让 F 完全用不上。文档把 F 归入"不受组外插件失败或违规的影响" | 文档写明这两条全局前提；或照 `ClosureLoc` 把秩与 `PIF` 局部化到 F 的波及集之补 |
| I2 | PROMISES.md:72 | 夸大 | "其余插件的状态等于不装它的结果"：`fail_absent` 只比较未失败 fiber **是否 Active**，比较对象是任意一个组件相同、无失败的落定状态，不涉及绑定和服务状态；失败的是 spawn 出的子 fiber 时，"去掉失败的根"的静态组装里找不到这样的对象 | 改成"其余插件是否在运行，与不装它时相同"，限定里加上"只覆盖谁在运行；失败的是根" |
| I3 | `LiveLoc.eventually_settled`、`_wf`、`settles_for_good`；LOCALITY.md:229、235，LEDGER.md:62，DIGEST.md 2.6 | **夸大 / 文档不一致** | 第 3 层的封闭条件 `Hdep`、`Hkid`、`Hup` 合起来，使任何一条 `Above` 边都不跨越 U 的边界：U 是孤立的子系统，没有外部依赖者。文档却说"守卫让 U 外的依赖者能挡住 U"，所以需要弱公平，并说 `eventually_settled` 是在 o 能阻塞 U 的语义下证的 | 文档写明第 3 层的 U 与外部之间没有依赖边或 spawn 边；公平性的理由改成"外部可以一直占住调度"（Cateline）；4.3 那一条改为"未证" |
| I4 | LiveLoc 第 1、2 层；LOCALITY.md:202–208、227–228 | 文档不一致 | 文档只说第 2、3 层比原陈述窄。第 1 层也窄：原陈述是"步数有界"，证的是 `~ (forall i, exists j, i <= j /\ UStep j)`，即"不会无穷多次"，没有界。第 2 层还要求 P 上良基（`Pacc`，即 U 的整个上方有秩），文档没有提 | 第 1 层补一句"有限而非有界，界见 `ReachFiber`"；第 2 层补上 `Pacc` |
| I5 | `ClosureProj.closure_state`、`closure_stateR`、`closure_quiet`；PROMISES.md:74、DIGEST.md 2.6 | 前提偏强 | `Hwb`、`HUI`（UniformInv）、`HTI`（TokIrr）对 `Op Σ` 中**所有**操作量化。Σ 是全系统唯一的服务，所以只有 U 外插件使用的服务（例如变量存储，它不满足 UniformInv）也会让定理不适用。"服务层照旧"在 LOCALITY 有一句，PROMISES 和 DIGEST 没有说 | 把三条限制在 U 的组件可能执行的操作上（投影后的程序 `progU` 只含这些，`RecoveryLoc.HwbL` 已有先例）；或在 PROMISES 的限定里写明 |
| I6 | `RecoveryLoc.summary_recovery_loc`；LOCALITY.md:223 | 文档不一致 | 文档说"结论与 `summary_recovery` 相同"，但它要求 n 在终态**仍存在**（`fibers γ n = Some fn`）。卸载后被移除，这个最常见的终态不在其中，要改用 `recovery_loc_from_init` 并给出 `Along CI` | 汇总定理加上移除的情形（以"n 若被分配，组件为 cn"为前提）；或改正文档的说法 |
| I7 | `Summary.summary_clean`；PROMISES.md:29 | 前提偏强 + 夸大 | 结论（没有 fiber、没有绑定）只需要可达、静止和秩，而定理要求 `ConfHyps`、`Covers`、`TotalProv`、`Bounded`、`NoFailed`。PROMISES 拿它对照"正常卸载就残留路由"，但 `summary_clean` 说的是**全部**卸完，包括路由服务的提供者。部分卸载后残留的问题归 `summary_recovery` | 弱化前提（**[推断]** 只要 `Ledger` 加上 `quiet_settled`）；PROMISES 那一行的对照改挂 `summary_recovery` |
| I8 | checker/link/README.md:41 | 文档不一致 | "27 个走增量通过"：scan 来源的清单 `local = null`、没有 `ops`，所以只查了秩和冲突，`ProvOK`、`Bounded`、`Covers` 都没有查。这与 `link_checked` 的 `CheckedIn` 不是一回事（LEDGER.md:101 承认了前两项） | 结果里写明"秩与冲突通过；逐组件义务未证明，操作信息缺失，`Covers` 平凡通过" |
| I9 | `OpenWorld.v` 头注释:26–29；LOCALITY.md:273 | 文档不一致（轻） | "两个组件提供同一个键……出现这种情况的执行有失败的 fiber"：对根插入，`O-Insert` 直接拒绝，`DRun` 根本构造不出来，定理对这种输入空真，而不是被 `NoFailed` 排除。只有 spawn 冲突才会表现为失败 | 改成"根的插入被拒绝（`DRun` 不含它），spawn 的冲突是失败的 fiber" |
| I10 | `Locality.v` 头注释:24–27 | 文档不一致（轻） | 仍说"波及集外绑定一致要用 `Dynamic.static_assembly`"；该结果已由 `LocalityBinds.settled_frame_binds` 经 `closure_binds` 证出 | 更新头注释 |
| I11 | PROMISES.md:20 | 夸大（轻） | "加一个插件，不会让原本在运行的插件停下来"引用 `add_keeps`、`add_frame`，二者只讲静态预测 `predict`。搬到状态上要经 `predict_settled`（落定、无失败、全局秩）；"不停下来"这个过程上的说法是 `reach_L1` 的事 | 定理列加上 `Locality.settled_frame` 或 `reach_L1`，限定里加"落定状态" |
| I12 | Acc 读法（第一轮 1.1） | 无问题 | `summary_live`、`orch_live`、`emit_live`、`sup_live`、`esr` 都已改用 `NoInfiniteRun`；范围内的新定理没有一条以 `Acc` 作结论 | — |

## I1. F 的前提是全局的

**文档原话**
- LOCALITY.md:214："定理只讲落定状态，所以不论失败从何而来，有没有 errors/ 的义务都成立。"
- PROMISES.md:72–73 的限定只写"落定状态"。
- DIGEST.md 2.6 把 `FailAbsent.fail_absent`、`fail_two` 列在"一组依赖闭的插件……不受组外插件失败或违规的影响"之下。

**实际陈述** **[已验]**（`about2.v` 的 `About fail_absent`）
```
forall ... (Kb : nat) (rank : C -> nat),
(forall c c' : C, Progress.Above Σ prog c c' -> rank c < rank c') ->
forall (Rb : nat) ..., (forall c : C, rank c <= Rb) ->
Confluence.CInv0 K_eq_dec Σ prog Kb γ -> Progress.settled Σ prog γ -> ...
```
- `Hrank` 是对表中**所有**组件的秩，包括从未插入的。`fail_two`、`fail_frame`、`predict_failed` 共用这个节假设。
- `CInv0 = TInv ∧ ProvideInv`，`ProvideInv` 要求每个 Active fiber 为它声明提供的每个键都持有 provision（`Confluence.PIF`）。在可达状态上，这等于对所有装上的组件要求 `TotalProv`。

**证据** `F1.v` **[已验]**：
- 组件 0 声明提供 k0，组件体却是 `PDone`；组件 1 是 `PFail`；组件 2 完全无关；组件 3 自己提供自己依赖的键，在表里但从未插入。
- 执行 `LF` 之后的 `gF` 可达且落定（`gF_settled`）：fiber 1 失败（`Inactive (Some EUser)`），fiber 0 与 fiber 2 都是 Active。
- `gF_not_cinv0 : ~ CInv0 ... gF`：只因为组件 0 没有提供。于是 `fail_absent`、`fail_two` 对无辜的 fiber 2 什么也说不出。
- `no_rank : ~ exists rank, forall c c', Above c c' -> rank c < rank c'`：表里一个从未插入的自环组件，就让 `Hrank` 无法满足，F 的所有定理都用不上。

对照：同样的情形下，`ClosureLoc` 只对 U 提要求，可以用（见"没有问题的"一节中的 `C1.v`）。LOCALITY 1.3 批评的正是"一个插件违反任一前提……对与它毫无关系的插件也一样"，F 在秩与提供完整性上重犯了这一点，只是在"失败"这一种坏法上做了局部化。

`ProvideInv` 在 `predict` 的表述里确实需要（Active 却没有提供的组件会让 `predict` 预测错），但只需要对未失败的、与被问 fiber 有关的组件成立。

**建议**：在 LOCALITY 4.2 的 F 一条、PROMISES 第 72–73 行的限定里写明"整张表有秩；装着的组件完整提供"。DIGEST 2.6 不应把 F 算作对"违规"的隔离。若要真正局部化，可以照 `ClosureLoc`，对 U = 被问 fiber 的提供者闭包证 `predict_failed`，秩与 `PIF` 只对 U 要求。

## I2. "失败的插件就像没装"说得过多

**文档原话** PROMISES.md:72："失败的插件就像没装：其余插件的状态等于不装它的结果 | `FailAbsent.fail_absent` | 落定状态"。

**实际陈述** **[已验]**（`about2.v`）：结论是 `is_active (life f) = is_active (life f')`，只针对未失败的 fiber。比较对象 γ′ 是任意一个满足 `CInv0`、落定、`NoFailed`、组件集合恰为 γ 中未失败组件的状态，不是"不装它"的那次执行。绑定与服务状态都不在结论里。LOCALITY.md:214 自己也写了"只覆盖活跃集合"。

**另一点** **[推断]**：失败的若是根 P spawn 出的子组件 c，而 P 仍是 Active，那么 γ′ 中 P 也须是 Active 而 c 不出现。经 `Dynamic` 的根输入到达的状态做不到这一点：静态组装会重新 spawn c，而 c 不能被单独处置。只有用原始标签 `ODispose` 处置子 fiber，才能造出这样的 γ′。所以 LOCALITY.md:211 的"后者就是'去掉失败的根'的静态组装"，只对失败的是根时成立。

**建议**：改成"其余插件是否在运行，与不装它时相同"，限定写"落定状态；只覆盖谁在运行；见 I1 的全局前提"。

## I3. Live-loc 第 3 层：U 与外部之间没有任何边

**文档原话**
- LOCALITY.md:229："U 两个方向都封闭……U 在某个时刻落定，不论 U 外怎么运行。"
- LOCALITY.md:235："守卫让 U 外的依赖者能阻塞 U……所以按动作的弱公平就够了，不必要求 o 有界……`eventually_settled` 就是在这个语义下证的。"
- LEDGER.md:62：`FairU` 的原因一栏写"守卫让 U 外的依赖者能挡住 U"。
- DIGEST.md 2.6："局部活性需要按动作的弱公平，因为守卫让组外的依赖者能挡住组内。"

**实际陈述** **[已验]**（`about.v` 的 `About eventually_settled_wf`）：前提同时有
- `Hdep`：U 中组件依赖的键，其提供者在 U 中；
- `Hkid`：`Spawns c c' -> ub c = ub c'`；
- `Hup`：`ub c = true -> Above c c' -> ub c' = true`。

**证据** `L3.v` 的 `no_cross_edge : Above c c' -> ub c = ub c'` **[已验]**：在这三条之下，任何一条依赖边或 spawn 边的两端，要么都在 U 中，要么都不在。也就是说，第 3 层的 U 没有外部依赖者，与外部只共享名字计数器。"外部依赖者 o 挡住 U，靠 o 的退出动作的弱公平解开"这一情形被前提直接排除了。弱公平在证明中的作用，只是防止外部 fiber 无限占住调度（Cateline 的情形）。`out_persist` 的注释也承认需要向上封闭，否则外部 fiber 会开始依赖 U。

第 1 层与 `stays_settled` 不要 `Hup`，这两条确实允许外部依赖者存在（`stays_settled` 只用 `Hdep`、`Hcop`、`Hkid`、`HK`，**[已验]** `About stays_settled`）。

**建议**：LOCALITY 4.2 第 3 层写明"U 与 U 外之间没有依赖边或 spawn 边（`no_cross_edge`）"。4.3 那一条改为"原陈述里外部依赖者阻塞 U、需要对其退出动作作弱公平的情形，没有证"。LEDGER:62 与 DIGEST 2.6 的理由改成"U 外的 fiber 可以一直占住调度"。若要证原陈述，需要在 P = Up(U) 上用 `local_progress`，再加上 Up(U) 上的秩与对 Up(U) 的公平。

## I4. Live-loc 第 1、2 层也比原陈述窄

**文档原话** LOCALITY.md:202–204，原陈述第 1 层："任何执行中 U 的 fiber 走的步数**有界**"。LOCALITY.md:208："Live-loc 的第 2、3 层比原陈述窄"。

**实际陈述** **[已验]**（`about.v`）：
- `finitely_many_U : ... -> ~ (forall i, exists j, i <= j /\ UStep Σ ub e l j)`，对一条给定的执行说"U 的步不会无穷多次"，没有给出界，形式是双重否定的"有限"。执行 `LExec` 只含生命周期步，不含输入。
- `local_progress` 的节假设除了 `Pup`，还有 `Pacc : forall c, pb c = true -> Acc (fun c' c => Above c c') c`。取 P 为 U 的上方时，这要求上方的组件（U 外的依赖者）无环。LOCALITY.md:228 没有提。

**建议**：第 208 行改成"三层都比原陈述窄"；第 1 层写"有限（不会无穷多次），不给界；按 fiber 的界见 `ReachFiber.fiber_bound`"；第 2 层写明 P 上要良基。

## I5. C-loc 服务状态部分的服务前提是全局的

**文档原话**
- LOCALITY.md:219："义务只对 U 要求……服务层的 `WellBehaved` 等照旧。"
- PROMISES.md:74："一组守规矩、自成一体的插件，不受组外插件出错或违规的影响"，限定里没有服务层的前提。
- DIGEST.md 2.6 同样没有提。

**实际陈述** **[已验]**（`about2.v` 的 `About closure_state`）：
```
(forall (a : Op Σ) (t : nat), WellBehaved a t) ->
(forall (a : Op Σ) t s1 s2 ..., run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq g1 g2) ->
(forall (a : Op Σ) (t t' : nat) (s : St Σ), match run a t s, run a t' s with ...) ->
```
三条对 `Op Σ` 中所有操作成立。Σ 是全系统唯一的服务，所以只被 U 外插件使用的服务也须满足 UniformInv。核心自己的 `Services/Tiers.v` 说明变量存储不满足它（第一轮 README `Tiers` 一行）。`HRI`、`HCom` 已经局部化到 `CoPairU`，这三条没有。

**[推断]**：投影后的程序 `progU` 只含 U 组件的组件体，所以三条只需要对 U 的组件可能执行的操作成立，但 `final_agree` 要相应地按操作相对化。`RecoveryLoc.HwbL` 已经这样收窄过 `WellBehaved`。

**建议**：或者收窄三条前提，或者在 PROMISES、DIGEST 的限定里写明"系统中所有服务满足合流一档的服务规格"。

## I6. `summary_recovery_loc` 不含"已移除"的情形

**文档原话** LOCALITY.md:223："结论与 `summary_recovery` 相同（`summary_recovery_loc`）……n 已被移除时要作为前提给出（`Along CI`）。"PROMISES.md:74 和 DIGEST 2.6 只列 `summary_recovery_loc`。

**实际陈述** **[已验]**（`about2.v`）：`summary_recovery_loc` 要求 `fibers Σ γ n = Some fn -> comp fn = cn -> is_installed (life fn) = false`。`Summary.summary_recovery` 的对应前提是 `match fibers γ n with Some f => is_installed ... = false | None => True end`，含移除（第一轮已核对这一点无害）。所以按 fiber 收窄的汇总定理不覆盖"卸载并移除以后"这个最常见的终态。这种终态要用 `recovery_loc_from_init`，外加执行上的 `Along CI`。

**建议**：`summary_recovery_loc` 加上 `None` 的分支，以"n 若被分配，组件就是 cn"为前提（它推出 `Along CI`：名字不重用，`gone_stays`；组件不变，`comp_persists`）。或者把文档改成"n 仍存在时与 `summary_recovery` 相同"。

## I7. `summary_clean` 的前提偏强，PROMISES 的对照不对

**文档原话** PROMISES.md:29："全部卸完，一个插件、一个绑定都不剩 | `summary_clean` | 合流一档的前提 | 正常卸载就残留路由（A′ 类，2 个插件）"。

**实际陈述** **[已验]**（`about2.v`）：前提为 `ConfHyps`、`Covers`、`Obligations`、`TotalProv`、`DRun`、`scomps ins = []`、`quiet`、`NoFailed`。

- **`scomps ins = []` 的读法是对的** **[读码]**。`scomps ins = keepi (live_ix ins) (icomps ins) 0`，`live_ix ins i = negb (existsb (isdis i) ins)`；`DRun` 中的 `IDis i` 要 `nth_error rs i` 有定义，所以只在第 i 次插入之后出现。于是 `scomps ins = []` 恰好是"每次插入的根都被处置过"。重启、重置不影响它。
- **前提偏强** **[推断]**。静止且可达时，由 `quiet_settled`（只要秩）知道没有 fiber 带着处置标记。由 `Ledger.lg_root` 知道每个无父的 fiber 都是某次插入的根，而这些根都已被处置，所以没有根。子 fiber 的父存在（`wf_parent`），沿父链必到根，所以也没有子 fiber。绑定的拥有者都是存在的 fiber，所以也没有绑定。用不到 `ConfHyps`、`Covers`、`TotalProv`、`Bounded`、`NoFailed`。障碍只在于现有的 `ledger_life` 借用了合流的不变式 `PInv`。
- **对照不对**。"正常卸载就残留路由"说的是卸掉一部分插件后，留下的服务里残留它们的贡献，这是 `summary_recovery`（PROMISES.md:27）的事。`summary_clean` 要求连路由服务的提供者也卸掉，结论平凡地不含路由。

**建议**：把 A′ 类的对照移到第 27 行；`summary_clean` 只保留秩，或者在文档里注明其余前提只是证法借用的。

## I8. checker/link 的"通过"不是 `CheckedIn`

**文档原话** checker/link/README.md:41："27 个走增量通过"。第 3 行说"增量的那一步照 `theories/OpenWorld.v` 的 `link_checked`"。

**实际** **[读码]**（`checker/link/link.mjs`）：
- `fromScan` 生成的清单 `local: null`，也没有 `ops` 字段，`norm` 把它补成 `{}`。
- `checkIn` 对 `local !== true` 只发警告（第 118 行），不算错误；`uncovered` 在 `ops` 为空时什么也不报。
- 所以对真实插件，"通过"只说明秩（无环、`cp_below`）与提供冲突没有问题。`ck_prov`、`ck_bnd`、`ck_cov` 都没有检查，`link_checked` 的前提 `CheckedIn P` 并未建立。

LEDGER.md:101 承认了逐组件的两项只有 EDSL 插件才有结论，但 README 的结果段没有说，`Covers` 平凡通过这一点哪里都没有提。

其余部分与定理一致 **[读码]**：`uncovered` 只对 `Disj` 的组件对检查，含组件与自身（`c.name <= d.name`），对应 `ck_cov`；`link` 检查 `cp_below` 的方向（新组件 c、已有组件 d、`aboveWhy(c, d)`）和 `cp_cov`（S×fresh，`covered` 对称），与 `Compat` 一致；`link_rank = RS + 1 + rP` 与 `OpenWorld.link_rank` 一致；`rerank` 走整体的 `CheckedIn`，README 有说明。

**建议**：结果改成"27 个的秩与冲突检查通过；逐组件义务未证明，scan 不给操作，`Covers` 平凡通过"。

## I9. 提供冲突为什么不进 ⇔：理由写错了一半

**文档原话** `OpenWorld.v`:26–29："two components providing one key are never installed together ([EConflict]), and a run where that happens has a failed fiber, which the confluence theorem already excludes." LOCALITY.md:273 与此相同。

**实际** **[读码]**：`Calculus.step (OInsert c)` 在 `conflict γ c` 时返回 `None`；`Dynamic.DRun` 的 `dr_orch` 要求 `step γ ℓ = Some γ1`。所以根的冲突插入使 `DRun` 根本不成立，`link_confluence`、`incremental` 对这种 `ins` 空真；只有 spawn 冲突才产生 `EConflict` 失败。结论"检查用不到这一条"不受影响。

**建议**：措辞改为"根的冲突插入被 `O-Insert` 拒绝，不出现在 `DRun` 中；spawn 的冲突是失败，合流定理排除"。

## I10. `Locality.v` 头注释过时

**原话** `Locality.v`:24–27："Only the Active set is covered here: that bindings outside the cone agree needs the state-level static assembly ([Dynamic.static_assembly])."

**实际** **[读码]**：`LocalityBinds.settled_frame_binds` 已经经 `ClosureLoc.closure_binds` 证出，LOCALITY.md 第 5 节也写了"用不着"。**建议**：改成指向 `LocalityBinds.v`。

## I11. "加一个插件不会让原本在运行的插件停下来"

**原话** PROMISES.md:20，定理列 `Locality.add_keeps`、`add_frame`，限定"新插件与已有插件没有提供冲突"。

**实际** **[读码]**：两条都是关于 `predict (L ++ Ps)` 与 `predict L` 的等式或蕴涵，是静态组装的单调性。搬到状态上要经 `predict_settled` 或 `settled_frame`，前提有落定、无失败、`CInv0` 与全局秩。"停下来"读作过程时，对应的是 `reach_L1`（第 19 行已列）。

**建议**：定理列加 `Locality.settled_frame`，限定加"静态组装；落定、无失败的状态"。

## 逐条核对过、没有问题的

- **`FailAbsent.predict_failed`、`fail_frame`、`fail_two`、`fail_dependent`**：撇开 I1 的全局前提，陈述与头注释一致。`fail_two` 的结论含两边未失败，比较的是 `Locality.Cone`（只沿提供边）**[读码]**。
- **`ClosureLoc.closure_agree`、`closure_binds`、`closure_unbound`、`provide_on_step`、`closure_agree_run`**：封闭方向对（U 对它声明的键的提供者封闭，活跃只往下看）。`URest` 在可达状态上可满足而且不平凡：`C1.v` **[已验]** 构造了一个可达状态 `gC`，U = {4, 5}（4 提供 k1，5 依赖 k1）。U 外同时有一个失败的 fiber、一个违反 `TotalProv` 的 Active fiber，表里还有一个自环组件（没有全局秩）。`urest : URest ... gC` 成立，`closure_agree_run` 可以实例化（`Check` 通过）。`closure_agree_run` 甚至不要求两次执行输入相同，只要求 U 的组件出现得相同，比原陈述强。
- **`ClosureProj.closure_state`、`closure_stateR`、`closure_quiet`**（撇开 I5）：`Hdep`、`Hcop`、`Hkid`、`Hfoot` 的方向与 LOCALITY 4.2 的说明一致。`Hfoot` 与组件体中操作的解析规则相合：只有声明了某键、或自己提供该键的组件能在该键上操作。`USettled` 与 `closure_quiet` 的 `Up` 上的秩与文档一致。`RxMatchU` 只对 U 要求。
- **`LiveLoc.finitely_many_U`、`local_progress`、`stays_settled`**（撇开 I3、I4 的文档问题）：`LInv` 在 `init` 成立，并由每一步保持（`linv_init`、`linv_step`），所以 `Hinit` 对可达状态可满足，不是空真。`stays_settled` 确实不要 `Hup` 和秩 **[已验]**。
- **`RecoveryLoc.recovery_loc`、`recovery_loc_from_init`、`recovery_loc_present`、`RL_step`**：局部不变式 `RL = Recovery.R ∧ (kn k = false → σ k = store γ k)` 与头注释一致。`HwbL` 只对 kn 中的键，`HindL` 只对含 cn 操作的组件对，并排除"cn 依赖、对方提供"的一类（并入了 `RecoveryDep`）。`coversd_coversn`、`covers_coversn`、`revertible_loc` 说明全局前提推出局部前提 **[读码]**。
- **`RecoveryGroup.recoveryN`、`recoveryN_exact`、`recoveryN_from_init`、`summary_recovery_group`**：前提与 `summary_recovery` 相同，`inN` 是任意的可判定集合，可以在执行之后按名字选，所以"一个插件连同它的子 fiber"能够取到。`inN = fun _ => false` 时退化为影子等于真实，不平凡 **[读码]**。
- **`RecoveryDep`（12-02 以后）**：只把 `CoPairD` 中的豁免从"同一组件且不提供"改为"提供集合不相交"，与 `Recovery.CoPair` 一致（第一轮 O1 的落实），`copair_wf` 由 `wf_disjoint` 推出 **[读码]**。
- **`Recovery.v`（12-02 以后）**：`CoPair` 的新定义与 `copair_exempt`（新关系包含于旧关系）、`copair_noprov` **[读码]**。
- **`Locality.act_mono`、`predict_mono`、`act_frame_in`、`act_frame`、`predict_frame`、`add_keeps`、`add_frame`、`remove_only_off`、`remove_frame`、`impact_in_cone`、`cone_off`、`impact_exact`、`settled_frame`**：M0 确实无条件（`incl L L'` 即可）。`impact_exact` 的唯一提供者前提与文档一致 **[读码]**。
- **`LocalityBinds.settled_frame_binds`、`remove_one`、`remove_one_dup`** **[读码]**。
- **`OpenWorld.link_checked`、`link_closed`、`open_confluence`、`open_static`、`link_confluence`、`incremental`**：`Compat` 的两条与 LOCALITY 第 5 节一致；`link_rank` 的四种情形都核对过。`incremental` 只是同一串输入的两次执行由合流得到，文档也是这么说的（撇开 I9）**[读码]**。
- **`NoReuse.no_use_after_withdraw`、`disposed_stays`**：结论来自 `wf_view`（视图只指向现存的绑定）加 pid 不重用，不是平凡的 **[读码]**。
- **`Summary.summary_live`**：已改为 `NoInfiniteRun γ ∧ (quiet → settled)`；`no_infinite_run_reachable` 在任何状态上都说它字面上的意思，第一轮 1.1 的提议已落实 **[读码]**。`orch_live`、`emit_live`、`sup_live`、`esr` 同样改了。
- **`Termination.NoInfiniteRun`、`tinv_reachable`、`no_infinite_run_reachable`**；**`Progress.down_stuck`、`quiet_settled`**（重构，陈述不变）；**`Confluence.ns_step`** **[读码]**。
- **`Dynamic.restart_invisible`、`back_to_old`、`scomps_erase`、`scomps_undo`**：`erase` 只保留 `IIns`、`IDis`，`IDis i` 按插入序号计，不受重启影响，与 PROMISES.md:41 的说法一致 **[读码]**。
- **Acc 读法**：范围内没有新定理以 `Acc` 作结论。`LiveLoc` 直接用度量与 `lexR_wf`，`FailAbsent` 与 `Locality` 把 `CInv0` 当作前提（在可达状态上成立），没有重犯 **[读码]**。

## 检查文件

- `about.v`、`about2.v`：`Print Assumptions` 与 `About`。
- `F1.v`：I1 的反例（`gF_settled`、`gF_not_cinv0`、`no_rank`）。
- `L3.v`：I3 的 `no_cross_edge`。
- `C1.v`：`URest` 可满足、`closure_agree_run` 可实例化。
