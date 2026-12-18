# 第三轮审查：对用户的三条承诺（不静默失败、原因消失后自动恢复、撞名时赢家离开另一方接手）

2026-12-18，针对 HEAD `8d17326`。范围：`theories/Explain.v`、`theories/Examples/ExplainEx.v`、`keys/theories/Takeover.v`
（含 `TakeoverEx`），对照 `Structured.blame_chain`、`Glitch.inactive_missing`、`FailAbsent.active_iff_nf`/`predict_failed`、
`Dynamic.Ledger`、`keys/ScopedProgress`。文档：两个文件的头注释；PROMISES.md"撞名"第 65 行、"出错"第 77–79 行；ROUTES.md
末尾"用户期望三条"（第 351 行）；博客 `dsh0.rkt` 的 `thm-explain`（第 1394 行起）、`thm-recover`（第 2069 行起），`dsh2.rkt` 的
`sec-ktakeover`（第 365 行起）。

方法与 REVIEW2 相同：不问能不能编译，问陈述是不是文档说的那样。**[已验]** 表示用 coqc 检查过，**[推断]** 表示读代码得出。
检查文件在 `checks/promises/`：

| 文件 | 内容 | 复现 |
|---|---|---|
| `About.v` | Explain 各定理的 `About`、`Print Assumptions` | 仓库根目录 `coqc -Q theories Cordis <文件>` |
| `RecoverNeedsTotal.v` | 去掉 `CInv0` 后 `recover_auto` 为假（D1） | 同上 |
| `RecoverVisible.v` | 只要落定、以"可见"为前提的恢复定理（DS2） | 同上 |
| `ExplainCycle.v` | 没有秩时 WF、落定的状态上有无原因的 fiber（D5、DS1） | 同上 |
| `ExplainBlame.v` | `Explains` 在 `ActiveBinds` 下推出 `Blame`（D4） | 同上 |
| `ExplainInst.v` | 在 ExplainEx 的执行上真正应用 `no_silent_failure_root`、`recover_auto`（D3） | 同上 |
| `TakeoverAbout.v` | Takeover 各定理的 `About`、`Print Assumptions`，`kquiet`/`candidate`/`select` 的定义 | `cd keys && coqc -Q ../theories Cordis -Q theories CordisKeys -Q ../errors/theories CordisErr ../docs/review/review3/checks/promises/<文件>` |
| `TakeoverSel.v` | 把"严格最高候选"换成 `select <> None` 的接手定理（DS7） | 同上 |

所有主定理与检查文件里的引理，`Print Assumptions` 都是 Closed。

## 总结

**没有空真，也没有错误。** 三条承诺的主定理前提都能满足：`ExplainInst.v` 在 ExplainEx 的执行上应用了 `no_silent_failure_root`
和 `recover_auto`，全部前提（秩、`Bounded`、`TotalProv` 推出的 `CInv0`、`DRun`、落定）都由实例给出；`TakeoverEx.ex_takeover`
确实调用了 `takeover`。`Explains` 的四种终点都对照状态检查过，没有能"解释"任意 fiber 的平凡终点；它确实推广了 `Blame`
（`ExplainBlame.v` 证明了推出关系）。

问题集中在两处：

1. **自动恢复的前提没写全。** `recover_auto` 要 `CInv0`，其中的 `ProvideInv` 就是完整提供；去掉它定理为假（D1）。PROMISES 与博客都没把它写进限定。
   改用"声明的键都可见"作前提，`CInv0`、有界、完整提供都可以去掉，还能得到当且仅当（DS2，已证）。
2. **接手一条的动态部分在前提里。** "剩下的一方在终点是候选"、"依赖者在终点没有失败"都是关于终点的前提；`takeover` 自己的新内容是
   `root_persists`（依赖者还是原来那个）。"败者不用重新加载"没有定理，一般也不成立（D8、D9）。限定一栏漏了根、秩、kSub 等（D10）。

| 编号 | 位置 | 严重程度 | 一句话 |
|---|---|---|---|
| D1 | `Explain.recover_auto`；PROMISES:78、dsh0 `thm-recover` 第 2 条、ROUTES:351 | **前提偏强（未写明）** | `CInv0` 带着完整提供与有界，限定里没写；去掉它定理为假 [已验] |
| D2 | `root_predict`；PROMISES:78、dsh0 第 2081 行、Explain.v 头注释 | 夸大（轻微） | "只取决于现在装着哪些插件"其实是"没有失败的插件"，而哪些失败取决于历史 [推断] |
| D3 | ExplainEx；PROMISES:77–78 | 文档不一致（轻微） | `why_b`、`b_recovers` 只是计算，不应用主定理；前提其实可满足 [已验] |
| D4 | `Explains`、`explain_sound`、推广 `Blame` | 无问题（附说明） | 终点与状态相符，没有平凡终点；推广属实 [已验] |
| D5 | `no_silent_failure` 的秩 | 无问题 | 对这个归纳形式，秩（或别的无环条件）是必要的 [已验] |
| D6 | `failed_stays` | 无问题 | 陈述与文档一致；只覆盖根 [已验] |
| D7 | `ExplainEx.vo` | 构建状态 | 早于 `Explain.vo`，加载报 inconsistent assumptions；本轮在工作区重编 [已验] |
| D8 | `takeover`；PROMISES:65、Takeover.v 头注释、dsh2 第 375–381 行 | 夸大（轻微） | 剩下的一方在终点是候选、依赖者没失败都是前提；例子里"没失败"由算出的 Active 推出 [已验] |
| D9 | "败者不用重新加载"；PROMISES:65、头注释、dsh2:380 | 夸大 | 没有定理；败者若还依赖赢家导出的别的名字就会重载 [推断] |
| D10 | PROMISES:65 的限定 | 文档不一致 | 漏了：依赖者是用户插入、没处置的根；秩（按原始名字，REVIEW2 X3）、有界、kSub；私有依赖可见 [已验] |
| D11 | dsh2 `thm-takeover` 第 1 条 | 文档不一致 | "唯一候选"应为"唯一最高候选"；"依赖没有唯一候选的名字的 fiber 不是 Active"是错的 [已验] |
| D12 | Takeover.v 头注释第 4 行 | 文档不一致（轻微） | 引 PROMISES 的"not promised"，已过时 |
| D13 | `select_top`、`quiet_*`、`root_persists`、`winner_gone`、`SpawnParent` | 无问题 | 陈述与注释一致，Closed [已验] |

可加强之处见文末第 3 节（DS1–DS9）。

## 1. Explain.v

### D1. `recover_auto` 的 `CInv0` 带着完整提供，没写进限定。前提偏强（未写明）。[已验]

- 文档：
  - PROMISES:78，限定一栏是"落定状态；用户插入、没有处置过的插件；它自己没有失败；`root_predict` 要整张表有秩"。读者会以为
    `recover_auto` 对组件表没有要求。
  - dsh0 `thm-recover` 第 2 条："设组件表有界, 有秩, γ稳定, n没有失败……特别地, 若n声明的每个键都由某个Active的fiber提供, 则n处于Active"。
    没写完整提供。
  - Explain.v 头注释第 35–44 行，ROUTES:351，都没提。
- 实际：`recover_auto` 的前提是 `CInv0 K_eq_dec Σ prog Kb γ`（`About.v`）。`CInv0` 等于 `TInv`（含 `LoadBound`）加 `ProvideInv`；
  `ProvideInv` 就是"Active 的 fiber 已提供它列出的每个键"（Confluence.v:89–97），在可达状态上只能由 `Bounded` 加 `TotalProv`
  得到（`Structured.cinv0_reachable`）。证明用的 `active_iff_nf` 经 `active_binds` 用到它。
- 证据：`RecoverNeedsTotal.v`。A 不声明键、提供列表里有键 0、体是 `PDone`（不提供）；B 声明键 0。插入 A、B，A 加载两步。
  这个状态由 `DRun` 从初态到达且落定，A 是 Active 并列出键 0，B 没有失败也不是 Active。`recover_auto_needs_cinv0`：把 `CInv0`
  从 `recover_auto` 的前提里删掉，得到的命题为假。`no_cinv0`：这个状态上对任何 `Kb`，`CInv0` 都不成立。`why_b_unprovided`：
  `Explain` 给 B 的原因正是第三种终点 `RUnprovided 1 0 0`。
- 后果："依赖回来以后自己运行"在提供者不完整提供时不成立，而这正是 `no_silent_failure` 刻意不要求的前提。两条承诺对完整提供的要求不同，
  表里看不出来。另外反过来，`recover_auto` 不要秩，博客第 2 条前一半（与 `predict` 等价）才要。
- 提议：首选 DS2，改用"声明的键都可见"作前提，`CInv0` 整个去掉（已证）。保留现有形式的话，PROMISES:78 的限定加上"装着的组件完整提供、
  有界（`CInv0`）"，博客 `thm-recover` 第 2 条补"完整提供"。

### D2. "是否运行只取决于现在装着哪些插件"。夸大（轻微）。[推断]

- 文档：PROMISES:78"是否运行只取决于现在装着哪些插件，与之前发生过什么无关"；dsh0 第 2081 行同义。Explain.v 头注释写的是
  "the components that are live there"，这个是准确的。
- 实际：`root_predict` 的结论是 `predict (live_comps γ) Rb (fcomp f)`，`live_comps` 只收**没有失败**的 fiber 的组件
  （FailAbsent.v:71）。哪些 fiber 失败取决于历史：读取被拒取决于服务状态，`EConflict` 取决于先后。所以"与之前发生过什么无关"
  只对"现在没失败的插件集合"成立。
- 提议：PROMISES 与博客改成"只取决于现在装着、没有失败的插件"。

### D3. 实例不应用主定理。文档不一致（轻微）。[已验]

- 文档：PROMISES:77 写"实例 `Examples/ExplainEx.why_b`"，第 78 行写"实例 `Examples/ExplainEx.b_recovers`"。
- 实际：`why_b` 直接构造了一个 `Explains` 证明，`b_recovers` 用 `vm_compute` 算出 B 在 `γ2` 是 Active。两者都没有调用
  `no_silent_failure`、`recover_auto` 或 `root_predict`；仓库里也没有别处调用它们（grep 过）。不过它们确实说明了 `Explains` 非空，
  执行上的现象也是真的。
- 证据：`ExplainInst.v` 在同一执行上补齐了前提：秩 `CP↦0, CA↦1, CB↦2`、`Bounded 2`、`TotalProv`，用 `cinv0_reachable` 得到
  `CInv0`，构造 `DRun init [] [IIns CA; IIns CB; IIns CP] γ2 [0;1;2]`。`b_explained` 应用 `no_silent_failure_root`，
  `b_recovers_thm` 应用 `recover_auto`。所以前提不是空的。
- 提议：把 `ExplainInst.v` 的两条并进 `ExplainEx.v`，或者在 PROMISES 里把"实例"改成"例子"。

### D4. `Explains` 说出原因、终点与状态相符、推广 `Blame`。无问题（附说明）。[已验]

- 四种终点各自在构造子里对照状态：`ex_fail` 要求 fiber 真的停在 `Inactive (Some e)`；`ex_none` 要求键没有绑定、**没有任何**
  在场 fiber 的组件列出它；`ex_unprov` 要求提供者 Active、列出键、键没有绑定；`ex_via` 要求提供者不是 Active，并且递归地有原因。
  每一环都要求 `n` 停在 `Inactive None`、声明 `k`、`binds γ k = None`。没有能对任意 fiber 成立的终点：Active 的 fiber 不可能有原因
  （`explains_inactive`），`RFail` 只给失败的 fiber 本身。落定状态上没有已处置的 fiber（`settled_fiber` 要求 `disposed = false`），
  所以链不会经过正在移除的提供者。
- 推广属实：`ExplainBlame.v` 的 `explains_blame` 证明，落定状态上在 `ActiveBinds` 下，停在 `Inactive None` 的 fiber 的任何
  `Explains` 都给出 `Blame`（`RUnprovided` 与 `ActiveBinds` 矛盾，`RVia … (RFail …)` 对应 `bl_failed`，`ex_via` 所需的
  `target = None` 由落定给出）。头注释说的三点（不要完整提供，覆盖失败的 fiber，原因是值）都对。
- 说明：
  1. 给出的是**一个**原因，不是全部。`explain_rank` 取 `find` 找到的第一个提供者；有几个候选提供者时（一个失败、一个缺依赖），
     链只讲其中一个。
  2. 失败的 fiber 得到的原因是它自己的 `RFail n e`，只带错误种类。`EConflict` 除了提供时撞名，还包括提供未声明的键
     （Calculus.v:276–277）和 spawn 冲突（第 279 行）；原因里没有冲突的对方，用户"重置失败的插件"在对方还在时会再失败。
     PROMISES:77 的"撞名记为 `EConflict`"可以补一句"也包括提供了没声明的键"。
  3. 头注释第 20 行"every link climbs the ranks"：沿链秩是下降的（提供者秩低于依赖者）；链有限是归纳定义本身保证的，秩保证的是链**存在**
     （见 D5）。措辞可改为"每一环秩下降，所以链总能构造出来"。

### D5. 不静默失败需要秩。无问题。[已验]

`ExplainCycle.v`：A 声明键 0、提供键 1，B 声明键 1、提供键 0。插入两者后状态 WF、落定，两个 fiber 都不是 Active，而
`no_reason` 证明对任何 `r` 都没有 `Explains γ 0 r`（`cycle_silent`）。所以秩不是多余的前提，文档"整张表有秩"如实。
但它只需要在**在场的** fiber 之间成立，见 DS1。

### D6. `failed_stays`。无问题。[已验]

陈述与 PROMISES:79、dsh0 `thm-recover` 第 3 条一致：从满足 `Ledger`、`Inv0` 的状态出发（从初态的 `DRun` 都满足，`drun_inv0`），
只要没有 `IDis i` 也没有 `IReset i`，失败的根停在同一个错误、同一个组件上。逐规则看（`failed_step`），`IRestart` 对失败的 fiber
被拒绝（`ORestart` 要求不是 `Inactive (Some _)`），所以唯一出路确实是重置或处置。只覆盖根（`nth_error rs i = Some n`），与"插件"的说法相符。

### D7. `ExplainEx.vo` 过期。构建状态。[已验]

`theories/Explain.v`（12-17 20:19）晚于 `theories/Examples/ExplainEx.vo`（19:29），加载时报 "makes inconsistent assumptions over
library Cordis.Explain"。本轮在工作区重编了 `ExplainEx.vo`，可以通过，源文件没改。提议：重跑构建。

## 2. keys/Takeover.v

### D8. 接手的动态部分在前提里。夸大（轻微）。[已验]

- 文档：PROMISES:65"赢家离开，另一个自动接手……依赖者还是原来那个、绑到剩下优先级严格最高的一方"；头注释第 31–35 行；dsh2 第 375–378 行。
- 实际（`TakeoverAbout.v`）：`takeover` 对任何不处置 `d`、停在 `kquiet` 的执行成立，陈述里不出现赢家。结论分两部分：
  1. 无条件的：`d` 仍在场，基组件、作用域不变。这部分来自 `root_persists`，是这条定理真正新的内容（新不变式 `SpawnParent`）。
  2. 有条件的：如果**在终点** `d` 没有失败、私有依赖可见、每个导出依赖有一个优先级严格最高的候选，那么 `d` 是 Active 并绑在它的作用域上。
     这部分就是 `quiet_takeover` 加 `select_top`。`candidate` 要求键 `(scope, y)` 可见，即候选在终点 Active 且已提供。所以
     "剩下的那一方确实成了候选"是前提，不是结论；"严格最高候选"在 WF 下与 `select γ1 y <> None` 是一回事（候选来自不同的名字）。
- 例子：`ex_takeover` 的"没有失败"前提由算出的 `is_active (life fdB) = true` 推出；严格最高候选与 Active 也都是 `vm_compute` 算的。
  这在逻辑上没问题，但说明这些前提只有看了终点才知道，例子展示不了定理的预测力。
- 提议：PROMISES 改为"依赖者还是原来那个；若剩下的最高优先级者在终点在运行并提供了这个名字，依赖者没有失败，它就绑到那一方"。
  动态形式见 DS4、DS7。

### D9. "败者不用重新加载"没有定理。夸大。[推断]

- 文档：PROMISES:65"败者不用重新加载"；头注释第 43–44 行"The loser does not reload: it was Active all along"；dsh2:380。
- 实际：`takeover` 的结论只讲 `d`。败者在终点是候选，是前提（D8）。`root_persists` 用到败者身上，只能说明它没被移除、没被重新插入，
  说明不了它没重启。一般情形下也不成立：如果败者还依赖赢家导出的另一个名字（赢家在那个名字上没有对手），赢家离开时败者
  也要离开、重新加载。成立的只是例子里的情形（`l1` 里没有 fiber 1 的标签，`tags` 两次都是 `Some 2`），以及较弱的说法"撞名本身不让败者失败，
  也不让它重新加载"（`Scoped.conflict_scope`）。
- 提议：改成"败者不因撞名失败，也不因撞名重新加载（作用域不同）；例子里它全程 Active"。要把它变成定理，见 DS7。

### D10. PROMISES:65 的限定不全。文档不一致。[已验]

限定一栏只写"扩展（键卫生）；结论在静止的终点上"。`About takeover` 显示还要：

- 依赖者是用户插入的根（`parent = None`），执行开始时没有被处置，执行中也不处置它。spawn 出的依赖者不在内，因为父亲重载时它会被退役（DS5）；
- 秩 `Hrank`（`KAbove`，按原始名字算，REVIEW2 X3 说的 K3 限制在这里同样存在）、有界 `Hbnd`、`kSub`（子 fiber 的导出依赖是父亲导出依赖的子集）；
- 起点由扩展规则可达（`KReachable`）；
- 依赖者在终点没有失败、私有依赖可见。

提议：补进限定一栏，至少写"依赖者是用户插入的；表有秩（按原始名字）；依赖者没有失败"。

### D11. 博客"唯一候选"的说法不对。文档不一致。[已验]

- 文档：dsh2:372"导出依赖都有唯一候选"；dsh2:373"依赖一个没有唯一候选的名字的fiber不是Active的"。
- 实际：`select` 取优先级唯一最高的候选（`Print Scoped.select`；`def-select` 本身写的也是"候选中优先级唯一最高者"）。两个候选、优先级
  不同时，名字是解析了的，依赖者可以是 Active，`TakeoverEx` 就是这种情形（20 与 10，`gA` 上依赖者 Active）。所以第 373 行按字面是错的。
  `quiet_unresolved` 的前提是 `select γ y = None`，即没有候选或最高优先级并列。
- 提议：两处改为"唯一的最高优先级候选"，第 373 行改为"依赖一个没有被选出的名字（没有候选，或最高优先级并列）的 fiber 不是 Active 的"。

### D12. Takeover.v 头注释引用过时。文档不一致（轻微）。[已验]

头注释第 3–4 行写这条期望在 PROMISES 的 "not promised" 里。现在它已经在 PROMISES 的"撞名"表（第 65 行），"没有承诺的"一节里没有它。提议：删掉括号里的引用，或改成"docs/PROMISES.md, 撞名"。

### D13. 其余定理。无问题。[已验]

`select_top`、`quiet_sel`、`quiet_unresolved`、`quiet_takeover`、`root_persists`、`winner_gone`、`spp_step`、`step_fwd` 的陈述与头注释、
dsh2 第 1–2 条一致（D11 的措辞除外）。`kquiet` 是"任何 fiber 都没有可走的生命周期步"，`winner_gone` 用它排除"已处置却还在"的 fiber，
用法正确。`takeover_tied` 的前提 `tied γ1 y` 与结论"不是 Active"相符。`TakeoverEx` 的 `HrankT`、`HbndT`、`kSubT`、`quietB` 都是真实证明，
`ex_takeover`、`ex_winner_gone` 都 Closed，并且直接调用了 `takeover`、`winner_gone`。

## 3. 可加强之处

### DS1. 不静默失败：秩可以局部化或去掉；原因可以由函数算出。能加强，工作量小到中。

- **局部秩**（小，约 10 行改动）：`explain_rank` 只在"`p` 在场、`n` 在场、`p` 列出 `n` 声明的键"时用 `Hrank`。把前提换成
  `forall n p fn fp, fibers γ n = Some fn -> fibers γ p = Some fp -> Above (fcomp fp) (fcomp fn) -> rank (fcomp fp) < rank (fcomp fn)`，
  证明不变。这样一个从未插入的自环组件就不再让定理失效（博客对 `thm-fail` 自己说过这个问题）。
- **去掉秩**（中，约 80 行）：加第五种终点 `RCycle m k p`（"`m` 等 `k`，`p` 会提供它，而 `p` 已在链上"），用访问过的名字列表加燃料
  `length (names γ)` 递归。这样结论只要 WF 与落定。`ExplainCycle.v` 说明，不加新终点就去不掉秩。
- **可计算的原因**（中，约 60 行）：`explain_rank` 已经是构造性的（`find`、`is_active` 都可判定），可以写成
  `explain : State -> nat -> nat -> option Reason`（燃料取 `S Rb` 或名字个数）。**健全性不要秩**：`explain γ fuel n = Some r -> Explains γ n r`；
  完备性在秩下成立。这正是"EDSL 运行时回答为什么没运行"需要的形式。

### DS2. 自动恢复：以"可见"为前提，去掉 `CInv0`，并得到当且仅当。能加强，已证。

`RecoverVisible.v`：

- `active_iff_visible`：`settled γ`、`fibers γ n = Some f`、`failedb f = false` 时，`is_active (life f) = true` 当且仅当 `f` 声明的每个键
  都可见（`visible γ k = Some _`）。不要 `CInv0`（有界、完整提供），不要秩，连 WF 也不要。证明只用 `settled_shape_nf` 与两个 `resolve_some`。
- `recover_visible`：加上 `root_stays`，得到与 `recover_auto` 同样的"同一个名字、同一个组件"，而且是当且仅当。

在 `CInv0` 下"可见"与"有 Active 的提供者"等价（`active_binds`），所以 `recover_auto` 是它的推论；没有完整提供时只有"可见"形式成立（D1 的反例）。
建议用它替换或补充 `recover_auto`，PROMISES:78 的限定就只剩"落定；用户插入、没处置；没失败"。

### DS3. `root_predict`：去掉 `Hbnd`，并有现成的局部版本。能加强，工作量小。

- `Hbnd` 只用来把燃料 `S Rb` 换成 `S (rank c)`（`act_stable`）。`predict_failed` 证明里的 `G` 已经给出
  `is_active ↔ act L (S (rank (fcomp f))) (fcomp f)`，不要上界。把结论写成这个形式就不需要 `Hbnd`（但 `predict` 的定义要带燃料参数）。
- 全局秩可以换成局部的：`FailLoc.predict_failed_loc` 已经只对一个对提供者封闭的集合 U 要求秩与完整提供，`root_predict_loc` 只是把它与
  `root_stays` 拼起来，约 15 行。

### DS4. 动态形式："之后会到达 Active"。核心能加强，工作量中；keys 同样。

现在的结论都在落定或静止的终点上，"下一个落定状态"要另外引终止定理。可以组合成：从 `DRun` 到达的状态出发，之后任何只走生命周期步的极大执行都有限
（`Termination`，要 `Bounded` 加秩），终点静止，静止推出落定（`Summary.summary_live`，要 `Obligations`），在那里 DS2 给出"n 是 Active 当且仅当声明的键都可见"。
需要补的是 `DRun` 与 `run_labels`/`Reachable` 之间的衔接引理。keys 下用 `ScopedTerm.ktermination_reachable` 加 `kquiet` 得到同样形式的接手定理。
"终点上依赖者可见"仍然是条件，取决于提供者自己能否加载，这部分只能由 `predict` 给出，所以动态形式不会比"终点满足 predict 则 Active"更强。

### DS5. 覆盖子 fiber。部分能，部分不能。

- 能（不用改）：`no_silent_failure`、`active_iff_visible`（DS2）、`quiet_takeover` 对任何在场 fiber 成立，包括子 fiber。
- 不能："同一个 fiber、同一个名字"（`root_stays`、`root_persists`）对子 fiber 不成立：父亲重载时会退役子 fiber、再 spawn 出一个新名字的。
  `SpawnParent` 正是用来说明退役只碰子 fiber。

### DS6. `failed_stays`。不需要加强。

它是边界，现在的形式已经是最强的"失败不消失"。可以推广到子 fiber（"除非父亲退役它"），价值不大。

### DS7. 接手：放宽"严格最高候选"；让"剩下的一方是候选"成为结论。前者能（已证），后者不确定。

- `TakeoverSel.v` 的 `takeover_sel`：前提换成 `select γ1 y <> None`，结论是 `assoc y (sel …) = select γ1 y`。由 `select_top`，原前提推出新前提，
  所以新形式至少一样强，陈述也更短（就是 `root_persists` 加 `quiet_takeover`）。反方向（`select = Some s` 推出严格最高）在 WF 下也成立
  （候选按名字各出一项，名字不重复），没有机械检查 [推断]。
- 把"剩下的一方在终点是候选"变成结论：要败者自己的条件（没失败、它自己的依赖都解析、它的组件完整提供，使 Active 推出可见），再对败者用
  `quiet_takeover`，然后用 Active 推出已提供。keys 下有没有现成的 `active_binds` 对应物，没有查清，**不确定**，估计中等（100–200 行）。
  "败者全程不重启"（D9）一般不成立，只能在"败者不依赖被移除的 fiber 提供的任何东西"这类框架条件下陈述，要一条 keys 的局部性引理，工作量大。

### DS8. keys 下的原因链。能，工作量中到大。

现在只有一层：`ScopedProgress.bt_none_reason`、`quiet_unresolved` 说出"某个导出名没有候选或并列，或某个键不可见"。把 Explain 搬过来，
终点要加"没有候选"、"并列（`tied`）"两种，私有依赖沿 `env` 找提供者，导出依赖沿候选找；秩用 `KAbove`。估计 200–300 行，结构可以照抄 `explain_rank`。
dsh2 第 383–385 行已经如实说明没有搬。

### DS9. `RFail` 说出 `EConflict` 的对方。不确定。

失败发生时 `binds γ k = Some b` 给出了对方，但落定时对方可能已经离开；要在原因里留下对方，就要在 `Err` 或 fiber 上记下它，要改核心演算。
只在 `Explain` 层面做不到。
