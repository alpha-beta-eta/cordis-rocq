# 第三轮审查：恢复精确性的两个新版本

2026-12-18，针对提交 `8d17326`。范围：

- `theories/RecoveryAfter.v`（新，提交 `d62dc98`），以及同一提交对 `theories/Recovery.v` 的改动；
- `theories/RecoveryLPU.v`（新，提交 `098b2d8`），与 `theories/Reversible.v`、`Recovery.recovery_from_init` 对照。

对照的文档：两个文件的头注释；README.md 第 70、129、275 行；docs/ROUTES.md 第 17、62、309、314、316、338 行；
research/README.md 第 118 行（第 8 项）、第 134 行（"LPU 公理框架"）；博客笔记 `dsh0.rkt` 第 1217–1260 行（`thm-recafter`）、
`dsh4.rkt` 第 189–198 行（`thm-frozen` 及其后一段）、`dsh5.rkt` 第 60–80 行（`thm-lpu`）。
research/README 第 7 项（监督者的升级，`Ext/Escalate.v`）不属于本组的文件，没有审。

方法同第二轮：不问能不能编译，而问陈述是否就是文档说的那样、前提是否让它变弱、是否空真、结论是否平凡、实例是否真的满足前提。
**[已验]** 表示用 coqc 检查过，**[推断]** 表示读代码得出。检查文件在 [checks/recovery/](checks/recovery/) 下，在仓库根目录运行：

```
coqc -Q theories Cordis docs/review/review3/checks/recovery/Main.v          # About / Print Assumptions，Hind ⇒ HRA，变量存储没有 HUI
coqc -Q theories Cordis docs/review/review3/checks/recovery/ExRun.v         # ex_prog 上的具体执行
coqc -Q theories Cordis docs/review/review3/checks/recovery/Strengthen.v    # 从一般可达状态出发的 recovery_exact_after
coqc -Q theories Cordis docs/review/review3/checks/recovery/FailHalf.v      # HRA 的失败那一半不能去掉
coqc -Q theories Cordis -R docs/review/review3/checks/recovery Rv docs/review/review3/checks/recovery/StateInvW.v
coqc -Q theories Cordis -R docs/review/review3/checks/recovery Rv docs/review/review3/checks/recovery/RecoveryAfterW.v   # 去掉 HK、Total
coqc -Q theories Cordis -R docs/review/review3/checks/recovery/old Old docs/review/review3/checks/recovery/old/Recovery.v
coqc -Q theories Cordis -R docs/review/review3/checks/recovery/old Old docs/review/review3/checks/recovery/Sig.v       # Recovery.v 签名新旧对照
```

本轮没有改动任何 `.v` 文件和文档。

## 总结

两个文件的主定理都不空真，`Print Assumptions` 全部 Closed。`Recovery.v` 的原有定理签名确实没变。
`ex_recovery` 有一次真实执行作见证：两个插件各放一个 7，撤掉其中一个后，真实存储与影子存储都是 `(0, [7])`，
而在这个程序上 `Hind`、`HindD` 都不成立。`recovery_lpu` 的前提确实就是 `recovery_from_init` 的两条。

最重要的一条是 A1：`RecoveryAfter` 的两条程序前提 `HK`（组件体有界）、`Total`（完整提供）是多余的。证明只用到
`SInv` 里的 `WF` 与 `Prov`，而这两条每一步都无条件保持。我在副本里把它们删掉，`recovery_from_init_after` 照样通过（AS2）。
于是"与 `recovery_from_init` 互不蕴含"的理由只剩下 `HUI`；同时 `Hind` 推得出 `HRA`，文档却没有说（A2）。
其余是 LPU 一侧的措辞："再证 `recovery_from_init`"不准确，因为 `recovery_lpu` 的结论讲的是删去 n 以后的轨迹，
和影子存储的联系 `shadows_agree` 本身要用 `recovery_from_init`（A7）。

| 编号 | 位置 | 严重程度 | 一句话 |
|---|---|---|---|
| A1 | `RecoveryAfter` 的 `HK`、`Total` | **前提偏强** [已验] | 两条都不需要：`SInv` 只用到 `WF`、`Prov`；删去后 `recovery_from_init_after` 照样成立 |
| A2 | "互不蕴含"（头注释第 59 行、ROUTES:314、dsh0:1255） | 文档不一致（轻）[已验] | 属实，但漏了 `Hind ⇒ HRA`：在逆一致的服务上新定理包含旧定理；按 A1，差别只剩 `HUI` |
| A3 | `Recovery.v` 的改动 | 无问题 [已验] | 十条原有定理的类型逐字不变；新增 `ShiftAt`、`CommAt`、`R_step_at` 只要 `Hwb` |
| A4 | `ex_prog`、`ex_recovery` | 无问题 [已验] | 前提由实例给出；一次具体执行到达 n 放过条目又被移除的状态，结论有内容 |
| A5 | `frozen_recovery`、`listeners_recovery`、"对一切相遇关系" | 无问题 [已验]；dsh4 措辞轻微不全 | `G` 取全关系，服务前提全部由服务给出；dsh4:195 没写程序前提（按 A1 本来就可以不要） |
| A6 | dsh0:1254 证明梗概 | 文档不一致（轻）[推断] | "挪过别的 fiber 的撤销……不需要任何假设"：`comm_at_sinv` 用了 `HRA` 与 `HUI`（经删除引理），只是不要交换 |
| A7 | ROUTES:316、research:134、dsh5:67 | 夸大（轻）[已验] | `recovery_lpu` 的结论是"真实状态 ≃ 删去 n 以后轨迹的终点"，不是 `recovery_from_init` 的陈述；连到影子要靠 `shadows_agree`，而它用了 `recovery_from_init` |
| A8 | `recovery_lpu` 的前提与独立性 | 无问题 [已验] | 前提恰是 `Hwb`、`Hind`；证明不经过 `R`、`R_step`、`recovery_from_init` |
| A9 | `proj_e` 的投影 | 说明 [推断] | 真实执行里失败的操作不进轨迹；把删去 n 的轨迹读成"n 从未运行的执行"，要用 `Hind` 的失败那一半，结论本身没有写出这一点 |

可加强之处（第 3 节）：

| 编号 | 判断 | 一句话 |
|---|---|---|
| AS1 | 能 [已验] | 起点从 `init` 推广到任意可达且 n 无待撤项的状态（`recovery_exact_after`），十几行 |
| AS2 | 能 [已验] | 去掉 `HK`、`Total`（及 `Kb`）；`StateInv` 要拆出一个只带 `WF ∧ Prov` 的不变式 |
| AS3 | 很可能能 [推断] | `Hwb`、`HUI` 只对 `OpUsed` 要求（`StateInv` 本来如此），`Recovery.v` 的 `Hwb` 也要相应收窄 |
| AS4 | 不能 [已验] | `HRA` 的失败那一半（`shifted` 而不是 `shifted_ok`）必需：登记表上撞名的反例 |
| AS5 | 不确定 | 去掉 `HUI`：整个证法（把绑定状态写成重放）需要它；没有找到反例 |
| AS6 | 不确定，中到大 | 不经 `recovery_from_init` 直接证 `shadows_agree`，`recovery_lpu` 才真正"再证"影子的陈述 |
| AS7 | 不确定，中到大 | LPU 的按状态版本（`After` 上的 Square Property）：外来撤销的交换没有现成来源 |
| AS8 | 部分能 / 不能 | LPU 对可达起点已经够用；一般 `WF ∧ Prov` 起点做不到（栈上缺操作，作者已写明）；≃ 不能换成 `=` |

## 1. `RecoveryAfter.v` 与 `Recovery.v` 的改动

### A1. `HK`、`Total` 是多余的前提：前提偏强 [已验]

- 文档：头注释第 57–58 行，"program: bounded bodies ([HK]) and complete provision ([Total]), which [StateInv.sinv_step] needs to keep [SInv]"；
  ROUTES:314"前提是良态、逆一致、组件体有界、提供完整，不要秩"；dsh0:1244"设服务的操作都良好, 逆与状态无关, 组件表有界, 组件完整提供"。
- 实际：`StateInv.SInv` 的第一个字段是 `s_c : CInv0 γ`，`CInv0` 由 `TInv`（含 `LoadBound`）与 `ProvideInv` 组成。
  `HK` 只用来保持 `LoadBound`（`Termination.tinv_step` 第 290 行），`Total` 只用来保持 `ProvideInv`（`cinv0_step`）。
  而 `StateInv.v` 全文从 `CInv0` 里只取 `t_wf`、`t_prov` 两次（第 149、152 行，即 `sinv_prov`、`sinv_wf`），`c0_pi`、`t_lb` 一次都没用到。
  `WF` 与 `Prov` 由 `preservation`、`prov_step` 无条件保持。所以 `sinv_step` 根本不需要 `HK`、`Total`。
- 证据：`checks/recovery/StateInvW.v` 是 `StateInv.v` 的副本，只改了五处：删去 `Kb`、`HK`、`Total`；`CInv0` 换成只含 `WF ∧ Prov` 的记录；
  `sinv_init`、`sinv_prov`、`sinv_wf` 相应改写；`sinv_step` 第一行由 `preservation`、`prov_step` 构造。整个文件通过。
  `checks/recovery/RecoveryAfterW.v` 是 `RecoveryAfter.v` 前两节的副本，改用 `StateInvW`，删去 `HK`、`Total`，
  `recovery_from_init_after` 的类型里只剩 `Hwb`、`HUI`、`HRA`，`Closed under the global context`。
- 后果：`frozen_recovery`、`listeners_recovery`、`summary_recovery_after` 都可以不要程序前提，对**任何**组件表成立。
  "互不蕴含"的论证里"`recovery_from_init` 没有程序义务"一条随之失效（见 A2）。
  另外 `StateConf.v` 第 495 行从 `SInv` 里取了 `c0_pi`（`LocalityBinds.v` 也用 `CInv0` 的 `c0_pi`），所以不能直接改 `SInv`，要另立一个弱一些的不变式（AS2）。
- 提议：按 AS2 改；改之前，至少把头注释第 57–58 行改成"`StateInv` 的打包带进来的，证明并不需要"。

### A2. "互不蕴含"属实，但漏了 `Hind ⇒ HRA`：文档不一致（轻）[已验]

- 文档：头注释第 59–64 行"Neither theorem implies the other. [HRA] does not give [Hind] ([ex_not_hind]); [Hind] does not give [HUI] … and
  [Recovery.recovery_from_init] has no program obligations"；ROUTES:314"与 `recovery_from_init` 互不蕴含"；dsh0:1255 同。
- 实际：两条理由都对。`ex_not_hind` 已证；变量存储上 `UniformInv` 不成立，我单独证了一遍（`Main.v` 的 `store_not_uniform`，
  `store_not_confluent` 的证明里本来就是这一步）。但反方向的一条文档没写：`Hind` 推出 `HRA`（`RevertIndep` 在**每个**状态上给出完整的 `shifted`，
  `After` 状态只是其中一部分；`Main.v` 的 `hind_hra`，三行）。所以在逆一致的服务上，新定理严格包含旧定理。
  再加上 A1，两条定理的差别只剩 `HUI`：旧定理不要 `HUI`，新定理不要 `Hind` 里 `After` 以外的部分和逆的交换。
- 提议：把"互不蕴含"改为"`Hind` 推出 `HRA`；所以两者的差别只在 `HUI`：对逆一致的服务，本定理包含 `recovery_from_init`；变量存储这类逆依赖状态的服务只有旧定理能用"。
  dsh0:1255 的"但要求逆与状态无关, 组件表有界, 组件完整提供"按 A1 删去后两项。

### A3. `Recovery.v` 的原有定理签名不变：无问题 [已验]

`checks/recovery/old/Recovery.v` 是 `git show 09e32da~6:theories/Recovery.v`，以逻辑名 `Old` 编译。`Sig.v` 对
`recovery_from_init`、`recovery_exact`、`recovery`、`R_step`、`R_step_ok`、`R_load`、`R_undo`、`shift_ok_hind`、`comm_ok_hind`、
`no_pending_inactive` 各打印新旧两个类型；去掉模块前缀、合并空白以后十对逐字相同。
（不能用 `Check (new : old_type)` 来比，因为两份 `OpAt` 是不同的归纳类型。）新增的 `R_step_at` 只带 `Hwb` 与 `ShiftAt`、`CommAt` 两个按状态的前提，
`R_load`、`R_undo`、`R_step_ok` 改成由 `_at` 版加 `shift_at_ok`、`comm_at_ok` 得到。research:118 的"原有定理签名不变"属实。

### A4. `ex_prog` 的实例非空，结论有内容：无问题 [已验]

`ex_recovery` 对 `frozen_recovery` 的两个程序前提给了证明，没有遗留前提，`Closed`。为了确认它不只在平凡的执行上成立，`ExRun.v` 取
`F = Cc = nat`、`f0 = 0`、`c = 7`，以 0 号组件（提供者）和 1、2 号组件（两个插件）跑：

```
插入 0,1,2；三者依次 Begin/Step 到 Active          → 真实 (0,[7;7])，影子(n=1) (0,[7])
ODispose 1; LLeave 1; LUndo 1; LUnloaded 1; LRemove 1 → 真实 (0,[7])，  影子 (0,[7])，fiber 1 已不存在
```

`ex_run_covered` 把 `frozen_recovery` 用到这次执行上（键的判定用可计算的 `ud`；`ex_recovery` 里的 `unit_eq_dec` 以 `Qed` 结束，
`vm_compute` 算不动，所以改用同一程序、另一个判定）。这正是 `Hind` 不成立的情形：撤销 fiber 1 的逆删掉"一个 7"，
在空袋上会删错，而这个状态在它的条目待撤时从不出现。

### A5. `frozen_recovery`、`listeners_recovery`、"对一切相遇关系"：无问题 [已验]

两条定理用 `summary_recovery_after`，`G := fun _ _ => True`，服务前提 `Hwb`、`UniformInv`、`RevAfterFull`、`Covers` 全部由服务自己的引理给出
（`frozen_revert_after` 加 `revafter_full_total`，因为两种操作都不失败；`listeners_revert_after`），没有对程序的服务方面的要求。
dsh0:1259"本定理却对一切相遇关系都成立"和 dsh4:195"这个库对一切相遇关系都满足"的意思是 `G` 取全关系，所以不论程序怎样相遇都覆盖，属实。
dsh4:195 只写了"恢复精确性成立"，没写组件表有界、完整提供；按 A1 这两条本来就不需要，所以不用补，改 A1 以后正好一致。

### A6. 证明梗概说外来撤销"不需要任何假设"：文档不一致（轻）[推断]

- 文档：dsh0:1253–1254"把它挪过别的fiber的撤销, 两种次序都从同一段重放里删去同样的项, 不需要任何假设"；头注释第 32–34 行意思相同。
- 实际：`comm_at_sinv` 不要求逆的交换，这一点对。但"从重放里删去一项"本身（`replay_remove_on`）用了 `HRA_ok`（后面的项要挪过被删的那项）和 `HUI`
  （后面的项在新状态上重算出的逆与原来的一致），`comm_at_sinv` 调了两次 `replay_remove_on`、两次 `remove_owned`。
- 提议：改成"不需要额外的假设（不要求逆的交换）：两种次序都是删除，删除用的仍是上面的挪动条件与逆一致"。

## 2. `RecoveryLPU.v`

### A7. "再证 `recovery_from_init`"：夸大（轻）[已验]

- 文档：ROUTES:316"`recovery_lpu` 由此再证 `recovery_from_init`，前提不变"；research:134"第 4 步（……得到 `recovery_exact` 的第二个证明）……已做"；
  dsh5:67"由此给出恢复精确性的第二个证明"。头注释第 7 行"proves recovery exactness a second time, as causal consistency"，第 57 行又写明
  `shadows_agree` "which the proof here does not need"，头注释本身是准确的。
- 实际：`recovery_lpu` 的结论是"绑定状态 ≃ `erase n τ` 从 `(s0, 空栈)` 跑出的终点"，讲的是存储 LTS 上的轨迹，不提 `Recovery.v` 的影子 `σ`。
  把它连到 `recovery_from_init` 的陈述（`bst b ≃ σ k`）的是 `shadows_agree`，而 `shadows_agree` 的证明第 1009 行直接调用了
  `recovery_from_init`。所以仓库里没有一条不经 `recovery_from_init` 推出 `recovery_from_init` 结论的证明。
  "恢复精确性的第二个证明"可以说，前提是把"恢复精确性"理解为删去 n 以后的轨迹这一种表述；"再证 `recovery_from_init`"不对。
- 提议：ROUTES:316 改为"`recovery_lpu` 以因果一致的形式再证恢复精确性（结论是删去 n 以后的轨迹，不是影子存储），前提不变；与影子的一致（`shadows_agree`）借用了 `recovery_from_init`"。
  research:134 同样改。要让原话成立，见 AS6。

### A8. 前提与独立性：无问题 [已验]

`About recovery_lpu`：前提恰是 `Hwb`（对一切操作）与 `Hind`（对一切 `CoPair`），与 `recovery_from_init` 逐字相同，`Closed`；
`Track_step`、`erase_rews`、`shadows_agree` 也 `Closed`。`recovery_lpu` 的证明链（`trun_inv`、`Track_step`、`erase_cofinal`）
不引用 `R`、`R_step`、`shift_ok_hind`、`recovery_exact`、`recovery_from_init`（grep，第 974 行以前只在注释里出现）。
`Track` 要求轨迹终点与绑定状态**相等**，栈逐项**相等**（`map tg (st m) = uops p (pacc γ m)`），所以投影不可能偷懒丢掉改变状态的步；
`trun_total` 说明每次执行都有轨迹，结论不空。dsh5:70–74 的三条与代码一致；"只证了从初始状态出发"属实。

### A9. 投影不记失败的操作：说明 [推断]

`proj_e` 对 `EvOp` 只在 `run a t (bst b)` 成功时产生 `Fw m a t`。所以 `erase n τ` 是"真实执行里成功的外来步"。头注释与 dsh5 把它读成
"n 从未运行的那条因果等价的执行"。这要求：真实执行里失败的外来操作，在没有 n 的状态上也失败。这一点由 `Hind` 的失败那一半保证
（`Recovery.v` 的影子在 `EvOp` 上照样执行 `a`），但结论里没有写出。不是错误；如果要把结论直接读成"n 从未运行"，可以在头注释里补一句。

## 3. 可加强之处

### AS1. `RecoveryAfter` 的起点推广到一般可达状态：能 [已验]

`recovery_after` 本来就是对任意满足 `SInv γ ∧ R γ σ` 的起点陈述的；可达状态都满足 `SInv`（从 `sinv_init` 起逐步 `sinv_step_after`），
`R γ0 (store γ0)` 由 `R_store` 加 `no_pending γ0` 得到。`checks/recovery/Strengthen.v` 证了

```coq
Theorem recovery_exact_after n ls0 γ0 ls γ σ :
  run_labels K_eq_dec Σ prog init ls0 = Some γ0 -> no_pending n γ0 ->
  shadow_run K_eq_dec Σ prog n γ0 ls (store γ0) = Some (γ, σ) -> no_pending n γ ->
  forall k, (bst b ≃ σ k 的那个 match)
```

（前提同 `recovery_from_init_after`），`Closed`，约 25 行。它是 `Recovery.recovery_exact` 的对应物，只是起点要可达，而不只是 `WF ∧ Prov`。
对一般的 `WF ∧ Prov` 起点，`SInv` 不一定成立，绑定状态不一定是重放，`HRA` 用不上，所以那一档做不到，除非把 `SInv` 改成从 γ0 的状态起算的重放（不确定）。

### AS2. 去掉 `HK`、`Total`：能 [已验]

见 A1。建议做法：在 `StateInv.v` 里把 `SInv` 拆成 `SInvW`（`WF ∧ Prov`、`s_gf`、`s_inv`）与 `SInv := SInvW ∧ CInv0`，
`sinv_*` 这一族引理（第 427、482、507、590、658、723 行的参数 `CInv0 γ'`）改成取 `WF γ' ∧ Prov γ'`；
`sinv_step` 拆成 `sinvw_step`（无程序前提）与原来的 `sinv_step`（多保持 `CInv0`）。`StateConf.v` 等继续用 `SInv`。
`RecoveryAfter.v` 改用 `SInvW`。工作量：小到中，`StateInvW.v` 已经验证所有证明不需改动，只是签名要调整。

### AS3. `Hwb`、`HUI` 只对 `OpUsed` 要求：很可能能 [推断]

`StateInv` 的 `Hwb`、`HUI` 本来只对 `OpUsed`（某个组件体会执行的操作）要求，`RecoveryAfter` 传进去时写成 `fun a t _ => Hwb a t`，
而在 `Remove` 节里调用 `replay_remove_on` 时取谓词 `fun _ => True`。重放里的项都是 `OpUsed`（`StateInv.pend_used`），所以把谓词换成
`OpUsed` 应当可行。`Recovery.R_step_at` 的 `Hwb` 是对一切操作的节假设，用处是正在执行的操作和 `undo_inv_respects`，也都是组件体里的操作，
可以一并收窄。好处有限（真实的服务一般对所有操作都良态），工作量小到中。

### AS4. `HRA` 的失败那一半不能去掉：不能 [已验]

`RevAfterFull` 比合流层的 `RevAfter` 多一半：在 `a` 之后 `b` 失败的地方，撤销 `a` 以后 `b` 仍然失败。这一半是必需的。
`checks/recovery/FailHalf.v`：登记表（`Registry nat nat`），0 号组件以空表提供键 `tt`，`i > 0` 号组件依赖 `tt` 并 `Register 7 i`。

- 除失败那一半以外的前提全部成立：`HK`、`Total`、`HUI`（`P_HUI`），`Hwb` 由 `registry_well_behaved` 给出，`HRA` 换成 `shifted_ok` 的形式成立（`P_HRA_ok`：
  `After` 状态里 7 已被占，`Register 7 w` 在那里必然失败，`shifted_ok` 空成立）；完整的 `HRA` 不成立（`P_not_HRA`）。
- 结论不成立（`recovery_fails`）：插件 1 先登记 7；插件 2 登记 7 在真实执行里失败，但影子跳过了插件 1，在影子上成功；然后移除插件 1。
  终态真实存储 `7 ↦ None`，影子 `7 ↦ Some 2`，fiber 1 已不存在。

三条都是 `Closed`。所以"恢复与合流对服务的要求合到一起"（dsh0:1257）确实要"再补上 b 失败的情形"，文档这样写是对的；只有 `RevAfter` 是不够的。

### AS5. 去掉 `HUI`：不确定

整个证法把绑定状态写成待撤操作的重放，删去一项后，后面各项在新状态上重算的逆必须与累加器里记下的一致，这正是 `HUI`。旧定理不用 `HUI`，
但它要的是每个状态上的 `Hind`。只在 `After` 上要求挪动、又不要 `HUI` 的版本，需要另一种不变式；我没有找到反例，也看不出现成的证法。

### AS6. 不经 `recovery_from_init` 证 `shadows_agree`：不确定，中到大

要直接证"影子 `σ k` ≃ `erase n τ` 的终点"，就要沿执行同时跟踪两者：影子在外来撤销时用真实执行算出的逆，删去 n 的轨迹用自己重算出的逆，
两者只在 `fun_eq` 意义下相同，要用 `Hind` 的 `shifted` 一半。这基本是把 `R` 的论证换个形式再做一遍。做了以后 A7 的原话才成立；
否则改文档更省事。

### AS7. LPU 的按状态版本：不确定，中到大

`Reversible.v` 的独立关系本来就依赖状态（`sind c x y`），框架允许只在部分状态上要求 Square Property。把被冒泡的 `Bw n` 挪过外来的 `Fw b`
时，所在状态确实在 n 的那个 `a` 之后，`HRA` 够用；但挪过外来的 `Bw m` 要两个逆交换，`RecoveryAfter` 是靠重放加 `HUI` 得到的，
在 LPU 里没有现成的来源。

### AS8. LPU 的起点、≃ 换成 `=`：部分能 / 不能

- 可达起点：`recovery_lpu` 对任意可达终态成立，轨迹从绑定创建时算起，`erase n` 删去 n 在整个历史上的步，所以对可达的起点已经够用。
  若要以 γ0 为界陈述（只删 γ0 之后的步），把轨迹在 γ0 处切开即可，工作量小。
- 一般 `WF ∧ Prov` 起点：不能直接做，原因作者已写明（ROUTES:338、dsh5:80）：中途状态的待撤项只记逆，不记操作，造不出带操作的初始栈。
- `≃` 换成 `=`：不能。≃ 是服务自己的等价；即使对登记表，撤销后的状态 `upd (upd s 7 (Some 1)) 7 None` 与 `s` 不是同一个项，
  没有函数外延就证不出相等。`RecoveryAfter`、`recovery_from_init` 同理。
