# 形式化审查，第三轮

2026-12-18，针对提交 `8d17326`。范围是第二轮（[REVIEW2.md](REVIEW2.md)）以后、12-17 新增的八项：
课题线五项（`RecoveryAfter.v`、`Ext/Escalate.v`、`RecoveryLPU.v`、`Ext/Rewind.v`、`Ext/Persist.v`，连同 `Recovery.v`、
`Confluence.v`、`StateConf.v` 的重构和各自的例子），以及三条用户期望（`Explain.v`、`keys/theories/Takeover.v` 和例子）。

方法和严重程度四档（**错误**（含空真）、**夸大**、**前提偏强**、**文档不一致**）沿用前两轮。这一轮按用户要求多问一件事：
**每条结论能不能加强**，即前提能否去掉或减弱、结论能否推广。判断分"能 / 不能 / 不确定"，能的尽量给出机械检查过的证明，
不能的给出反例。

分四组审查，详细报告在 [review3/](review3/) 下：[recovery.md](review3/recovery.md)（A）、[orch.md](review3/orch.md)（B）、
[rewind.md](review3/rewind.md)（C）、[promises.md](review3/promises.md)（D）；可加强之处编号为 AS、BS、CS、DS。
检查文件在 [review3/checks/](review3/checks/) 下，复现命令写在各组报告开头。汇总者把 29 个检查文件全部重新编译过，
都通过，没有公理；关键的几条（B1、A1、D1、DS2、C4）另外读过陈述。本轮没有改动任何 `.v` 文件和文档。

## 总结

**没有一条主定理空真，没有错误，所有 `Print Assumptions` 都是 Closed。** `Recovery.v`、`Confluence.v`、`StateConf.v`
重构后原有定理的类型逐字不变（A3、C1）。各例子的前提都由实例真正给出（A4、B12、C2；D3 另补了应用主定理的实例）。

问题分三类：

1. **一个未决问题其实已有答案（B1）。** 文档说"合流一档下放弃集合是否确定没有证明"，并把调度依赖归因于操作不交换。
   实际上答案是否定的，而且与操作无关：服务没有任何操作、`esc_agree` 的前提全部成立时，两个根各 spawn 一个提供同一个键的子 fiber，
   先到者留下，另一个根反复因冲突失败被放弃，两种调度放弃的分别是 `[1]` 和 `[0]`（`checks/orch/O6_gives_conf.v`）。
2. **规则或陈述比文档说的窄。**
   - 回卷规则允许原地打转（C4）：`es_give` 后接空键集的 `es_deeper` 回到逐字段相同的状态，所以"回卷最终回到 run"照现规则是假的，
     要先像 TLA 的 `Deeper` 那样要求有键变化。
   - `upgrade_decompose` 只在升级是最后一个输入时成立，不是同余（B3）。
   - `recover_auto` 的 `CInv0` 里含完整提供和有界，文档的限定没写，去掉它定理为假（D1）。
   - Rocq 的回卷合流不是 TLA `Canonical` 的同一陈述，是相对于另一次核心执行的（C3）。
   - `recovery_lpu` 不是恢复精确性的独立第二证明：连到影子存储的 `shadows_agree` 调用了 `recovery_from_init`（A7）。
   - "败者不用重新加载"没有定理，一般也不成立（D9）；接手一条里"剩下的一方是候选"是前提而不是结论（D8）。
3. **前提可以去掉，而且已经证出来了。** 这是本轮"可加强"一问的主要收获：
   - `RecoveryAfter` 去掉 `HK`、`Total`，只剩 `Hwb`、`HUI`、`HRA`（A1/AS2，`RecoveryAfterW.v`）。于是 `frozen_recovery`、
     `listeners_recovery` 对任何组件表成立；又因 `Hind ⇒ HRA`，在逆与状态无关的服务上新定理包含旧定理，两者只差 `HUI`（A2）。
   - 恢复精确性的起点从 `init` 推广到任意可达、且 n 没有待撤项的状态（AS1，`Strengthen.v`）。
   - 自动恢复改成"落定时，未失败的 fiber 是 Active 当且仅当它声明的键都可见"，不要 `CInv0`、秩、WF（DS2，`RecoverVisible.v`）。
     `recover_auto` 是它的推论，D1 随之消失。
   - 接手定理的"严格最高候选"放宽为 `select ≠ None`（DS7 前一半，`TakeoverSel.v`）。
   - `otp_no_fail` 的全局无失败前提换成局部形式，对任何程序成立（B2/BS1，`O2_nofail.v`）。
   - `persist_agree` 只需幸存者相同，不要 `Fresh`、表相同（B7/BS7，`O5_persist_agree.v`）。
   - 回卷安全去掉秩（C5/CS1，关键引理 `R6_frame_norank.v`）。

另有一条构建状态：`theories/Examples/ExplainEx.vo` 早于 `Explain.vo`，加载报 inconsistent assumptions（D7），已在工作区重编。

## 1. 全部发现

只列有问题的；"无问题"的条目见各组报告。

| 编号 | 位置 | 严重程度 | 一句话 |
|---|---|---|---|
| B1 | Escalate 头注释、EXTENSIONS 2.7、ROUTES、dsh1 `thm-escalate` | **文档不一致**（未决问题有答案）[已验] | 合流一档下放弃集合仍取决于调度，原因是 spawn 冲突的先到先得，与操作交换无关 |
| C4 | `es_give` + `es_deeper`；ROUTES、EXTENSIONS 第 7 节 | **文档不一致** [已验] | 规则允许无进展的循环，"最终回到 run"照现规则为假 |
| D1 | `recover_auto`；PROMISES、dsh0 `thm-recover`、ROUTES | **前提偏强（未写明）** [已验] | `CInv0` 含完整提供与有界；去掉它定理为假 |
| A1 | `RecoveryAfter` 的 `HK`、`Total` | **前提偏强** [已验] | 两条都多余 |
| B2 | `otp_no_fail` | **前提偏强**（结论平凡）[已验] | 要求每个可达状态都无失败；`Schedule` 上前提为假 |
| B3 | `upgrade_decompose` | **夸大** [已验] | 只对"升级是最后一个输入"成立；插件序号不同，后续输入指称它时两边不同 |
| D9 | "败者不用重新加载"；PROMISES、Takeover 头注释、dsh2 | **夸大** [推断] | 没有定理；败者若还依赖赢家导出的别的名字就要重载 |
| B7 | `persist_agree` | 前提偏强 [已验] | 只需幸存者相同（即 `update_agree`） |
| C5 | `ext_tinv_run`、`ext_wf` | 前提偏强 [已验] | 安全不需要秩，`ext_wf` 也可不要 `HK` |
| C6 | `rewind_no_trace` | 前提偏强（轻） | 只需 `PInv γ0`，可覆盖除 `OReact` 外的编排 |
| C3 | Rewind 头注释、EXTENSIONS 第 7 节 | 夸大（轻）[已验] | "即 TLA 的 `Canonical`"：Rocq 版是相对陈述，`AllRun` 是前提，起点阶段须全为 `PRun` |
| A7 | ROUTES、research/README、dsh5 | 夸大（轻）[已验] | `recovery_lpu` 不是 `recovery_from_init` 的第二证明；`shadows_agree` 用了后者 |
| B4 | `otp_fix` | 夸大（轻）[推断] | 付账节点与被重启的层级没有挂钩，比 OTP 宽 |
| B5 | Persist 头注释、EXTENSIONS 第 8 节、dsh1 | 夸大（轻）[推断] | "插入时读等于首次 provide 时读"是论证，中间可以有写入 |
| D2 | `root_predict`；PROMISES、dsh0、Explain 头注释 | 夸大（轻）[推断] | 只看没失败的插件，而哪些失败取决于历史 |
| D8 | `takeover`；PROMISES、头注释、dsh2 | 夸大（轻）[已验] | "剩下的一方是候选"、"依赖者没失败"都是终点前提，新内容是 `root_persists` |
| A2 | RecoveryAfter 头注释、ROUTES、dsh0 | 文档不一致（轻）[已验] | "互不蕴含"漏了 `Hind ⇒ HRA` |
| A6 | dsh0 证明梗概 | 文档不一致（轻）[推断] | "不需要任何假设"：仍用 `HRA`、`HUI`，只是不要交换 |
| B6 | `pupgrade_valid` 头注释 | 文档不一致（轻）[已验] | "写入守 schema"未形式化，写入能破坏它 |
| B8 | research/components-dsu.md、research/README | 文档不一致（轻）[已验] | Persist 只有第 0 层，没有活性，却写"第 2–4 步已做" |
| B9 | "原子升级" | 说明 | 原子指决定全有或全无；演算里同样有新旧都不在的窗口 |
| B10 | `gives_depend_on_schedule` 头注释 | 说明 [已验] | "HCom 不成立"可以写成定理（`schedule_not_HCom`） |
| C9 | README:70 | 文档不一致（轻） | 回卷按栈序撤销，不是"只撤销变化键上的操作" |
| C10 | research/README:125、:135 | 文档不一致 [已验] | 同一格里"未做"与"已做"并存；"合流只是推测"已过时 |
| D3 | ExplainEx；PROMISES | 文档不一致（轻）[已验] | `why_b`、`b_recovers` 只是计算，没有应用主定理 |
| D10 | PROMISES 撞名一行的限定 | 文档不一致 [已验] | 漏了根、未处置、秩、有界、kSub、私有依赖可见、未失败 |
| D11 | dsh2 `thm-takeover` | 文档不一致 [已验] | "唯一候选"应为"唯一最高候选"；第 373 行一句按字面是错的 |
| D12 | Takeover.v 头注释 | 文档不一致（轻） | 还引用 PROMISES 的 "not promised" |
| D4 | Explain 头注释 | 说明 | "climbs the ranks" 方向反了，沿链秩下降 |
| D7 | `ExplainEx.vo` | 构建状态 | 过期，已重编 |

## 2. 可加强之处

| 编号 | 判断 | 内容 |
|---|---|---|
| AS1 | 能 [已证] | 恢复精确性起点推广到任意可达、n 无待撤项的状态（约 25 行） |
| AS2 | 能 [已证] | `RecoveryAfter` 去掉 `HK`、`Total`；建议在 `StateInv.v` 拆出只带 `WF ∧ Prov` 的 `SInvW`（原 `SInv` 保留，`StateConf.v` 要用） |
| AS3 / BS3 | 很可能能，小 | `Hwb`、`HUI`（及编排扩展的 `HTI`）只对 `OpUsed` 要求 |
| AS4 | 不能 [已验] | `HRA` 的失败那一半必需（`FailHalf.v`，登记表撞名反例） |
| AS5 | 不确定 | 去掉 `HUI`：整个证法依赖它，无反例 |
| AS6 | 不确定，中到大 | 不借 `recovery_from_init` 证 `shadows_agree`，A7 的原话才成立 |
| AS7 / AS8 | 不确定 / 部分 | LPU 的按状态版本；≃ 换不成 `=` |
| BS1 | 能 [已证] | `otp_no_fail` 的局部形式 `otp_acts_only_on_failure` |
| BS2 | 合流一档下不能 [已验] | 放弃集合确定性，反例同 B1；再排除 spawn 冲突后是否确定不清楚 |
| BS5 | 能，轻 | `esc_same_gives` 只比较用户没处置的放弃序号 |
| BS6 | 能，中 | `upgrade_decompose` 加强成带插件序号改名的同余 |
| BS7 | 能 [已证] | `persist_agree` 以幸存者置换为前提 |
| BS8 / BS11 | 不能 | `persist_cold` 的 `Fresh` 去不掉；终态一致换不成相等 |
| BS9 | 能，中 | 由写入义务推出旧版本接受当前表（需"别的迁移没动这些键"） |
| BS10 | 能，很小 | 用 `orch_live` 补出 Persist 的第 1 层 |
| CS1 | 能，小 [关键引理已证] | 回卷安全去掉秩；`ext_wf` 用 `WF ∧ PhI` 去掉 `HK` |
| CS2 | 能，小 | `rewind_no_trace` 只要 `PInv γ0`，覆盖除 `OReact` 外的编排 |
| CS3 | 能，中（约 150 行） | 恢复点总存在（`Kept` 时 `es_done` 可用） |
| CS4 | 公平终止照现规则不能；存在性活性能，中（约 200 行） | 先收紧 `es_deeper`；存在性：退回整体卸载再用 `exists_quiet` |
| CS6 | 能，小 | 直接在终态上陈述 `Canonical` 的对应，不要对照执行 |
| CS5 / CS7 / CS8 | 不确定 / 不确定 / 照现编码不能 | 去掉 `AllRun`；任意起点阶段与带编排的合流；非根、提供键的 fiber |
| DS1 | 能，小到中 | 秩只对在场 fiber 要求（约 10 行）；加 `RCycle` 终点完全不要秩（约 80 行）；可计算的 `explain` 函数（约 60 行） |
| DS2 | 能 [已证] | 落定时未失败的 fiber Active ⇔ 声明的键都可见；替换 `recover_auto` |
| DS3 | 能，小 | `root_predict` 去掉 `Hbnd`，局部版由 `predict_failed_loc` 拼出 |
| DS4 | 能，中 | "之后会到达 Active"的动态形式：Termination + `summary_live` + DS2，缺 `DRun` 与 `run_labels` 的衔接 |
| DS5 | 部分能 | 原因链与 DS2 已覆盖子 fiber；"同一个 fiber"对子 fiber 不成立 |
| DS7 | 前一半能 [已证]，后一半不确定 | 放宽为 `select ≠ None`；"剩下的一方是候选"作结论约 100–200 行；"败者全程不重启"要局部性引理 |
| DS8 | 能，中到大 | keys 下的完整原因链（约 200–300 行） |
| DS9 | 不确定 | `EConflict` 说出冲突对方要改核心演算 |

## 3. 建议的处理顺序

1. **改文档（不动证明）**：B1（未决问题改成已答，引反例）、C4（活性前要先收紧规则）、D1（补限定，或直接做 DS2）、
   B3、D9、C3、A7、A2，以及其余轻微的措辞。博客 dsh0、dsh1、dsh2、dsh4、dsh5 尚未推送，先把对应改动并进去再推。
2. **把已证的加强并进主线**：AS2/A1（拆 `SInvW`）、DS2（替换 `recover_auto`）、AS1、BS1、BS7、DS7 前一半、CS1。
   检查文件已有证明，主要是搬运和接线。
3. **小的新证明**：CS2、CS6、DS3、BS10、AS3/BS3，把 B1 反例写进 `EscalateEx.v`，把 `schedule_not_HCom` 写进头注释所说的位置。
4. **收紧回卷规则**：给 `es_deeper` 加"键有变化"，再做 CS4 的存在性活性与 CS3。
5. 中到大的（AS6、DS4、DS8、BS6 等）按需。

## 4. 已改（2026-12-18）

第 3 节的第 1、2 步做完，第 3 步做了一部分。

- **并进主线的加强。**
  - A1/AS2：`StateInv.v` 加 `SInvW`（WF ∧ Prov 加重放不变式），保持性只要 `Hwb`、`HUI`、`HRI`；原 `SInv` 的引理改由它推出，名字与签名不变。
    `RecoveryAfter` 的定理去掉 `HK`、`Total`：`recovery_from_init_after` 只要 `Hwb`、`HUI`、`HRA`，`frozen_recovery`、`listeners_recovery` 不要程序前提。
  - A2：`hind_hra`。AS1：`recovery_exact_after`（任意可达、n 无待撤项的起点）。
  - DS2：`Explain.active_iff_visible`、`recover_visible`；`recover_auto` 改由它推出，签名不变。DS3：`root_predict_rank`（不要 `Hbnd`）。
    D4 的推广关系写成 `explains_blame`。D3：`ExplainEx.b_explained`、`b_recovers_vis`、`b_recovers_auto` 真正应用主定理。
  - DS7 前一半：`keys/Takeover.takeover_sel`。
  - BS1：`otp_acts_only_on_failure`；B2：`otp_no_fail_premise_false`。B1：`EscalateEx.Race.gives_depend_on_schedule_conf`（比 O6 多陈述了两次 `ERun`）。
    B10：`schedule_not_HCom`。BS7：`persist_agree_surv`，`persist_agree` 改由它推出。BS10：`persist_live`。
    B3、B6、B7 的例子：`PersistEx.upg_not_congruence`、`upg_renamed`、`write_breaks_old_ok`、`stale_but_same`。
  - CS1：`ext_wf` 只要 `Hdeps`、`Hprovs`；`ext_tinv_run` 不要秩。CS2：`rewind_no_trace` 从 `SInv` 出发，覆盖任何扩展执行（含编排与反应），
    不要秩与 `NoSpawn`，比提议的更宽。C4 的循环先写成 `RewindEx.rewind_loop`；同日收紧 `es_deeper` 以后改为 `rewind_loop_gone`（见下）。
- **头注释。** B1、B3–B6、B9（Escalate、Persist），C3、C4、C9（Rewind），A2、A7（RecoveryAfter、RecoveryLPU），D2、D4、D8、D9、D12（Explain、Takeover）。
- **文档。** EXTENSIONS 2.7、第 7、8 节，PROMISES（自动恢复、不静默失败、撞名三行），ROUTES，README，research/README；
  博客 dsh0、dsh1、dsh2、dsh4、dsh5 的对应段落与 Rocq 对应表。
- **第 4 步（同日稍后）。** `es_deeper` 要求新去掉的键非空、都是还没去掉的依赖（C4 的循环不再是一步，`rewind_loop_gone`；`deeper_progress`、
  `deeper_bound`）。CS4 的存在形式：`rewind_settles`、`rewind_settles_run`。公平终止仍未做。`checks/rewind/R4_loop.v` 因此不再能编译，这是预期的。
- **没做。** AS3/BS3（只对 `OpUsed` 要求，要连 `Recovery.v` 一起改），BS5、BS6、BS9，CS3、CS4 的公平终止，CS6，DS1、DS4、DS8，
  以及各条"不确定"。
- **检查文件。** `review3/checks/` 是针对 `8d17326` 写的。主线改了签名以后，`recovery/Strengthen.v`、`RecoveryAfterW.v` 与
  `rewind/` 下调用旧签名的几个文件不再能对当前主线编译；它们记录的是审查时的状态，不再维护。
