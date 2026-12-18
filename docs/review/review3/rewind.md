# 第三轮陈述审查：局部回卷

2026-12-18，针对 HEAD `8d17326`。范围：`theories/Ext/Rewind.v`、`theories/Examples/RewindEx.v`（新），
`theories/Confluence.v`、`theories/StateConf.v` 的改动（`git diff 09e32da~6 -- theories/Confluence.v theories/StateConf.v`），
有界模型 `tla/Rewind.tla`（及 `Rewind.cfg`）。对照文件头注释、README.md（第 70、81 行）、docs/EXTENSIONS.md 第 7 节、
docs/ROUTES.md（第 17、310、317、339 行）、research/README.md（第 125、135 行）、博客笔记 `dsh1.rkt` 的 `sec-rewind`、`thm-rewind` 一段。

方法同 [REVIEW2.md](../REVIEW2.md)：不问能不能编译，而问陈述是不是文档说的那样。**[已验]** 表示用 coqc 检查过，
**[推断]** 表示读代码得出。检查文件在 `checks/rewind/`，在仓库根目录用 `coqc -Q theories Cordis <文件>` 复现
（`R2_signatures.sh` 用 `sh` 运行）。没有改动任何 `.v` 文件和文档。

## 总结

| 编号 | 位置 | 严重程度 | 一句话 |
|---|---|---|---|
| C1 | 全部主定理；`Confluence.v`、`StateConf.v` 的重构 | 无问题 [已验] | 全部 `Closed`；`control_confluence`、`state_confluence` 的类型与重构前逐字相同 |
| C2 | `RewindEx.rewind_instance` | 无问题 [已验] | 实例真满足全部前提；回卷真的保留了键 0 上的操作（令牌 5 原样留到终态，整体重载重做成令牌 8） |
| C3 | 头注释、EXTENSIONS 第 7 节"即 TLA 的 `Canonical`" | 夸大（轻）[已验] | Rocq 版是相对陈述：要另一次静止、无失败的核心执行作对照，`RSettled` 作前提，起点阶段必须全是 `PRun`；TLA 的 `Canonical` 在带编排的每个落定状态上无条件检查 |
| C4 | `es_give` 加 `es_deeper`；ROUTES:339、EXTENSIONS 第 7 节"没做：活性" | 文档不一致 [已验] | 规则允许无进展的循环：`es_give`（`ORestart`）后接 `ks' = []` 的 `es_deeper`，回到逐字段相同的状态。照现在的规则，"每次回卷执行最终回到 run"是假的，不只是还没证 |
| C5 | `ext_tinv_run`、`ext_wf`；博客定理第 1 条、EXTENSIONS"安全" | 前提偏强 [已验] | 安全要整张（对 `drop` 封闭的）表有秩、每个程序体深度有界；核心的 WF（`wf_reachable`）什么都不要。秩可以去掉（`R6` 证了关键引理） |
| C6 | `rewind_no_trace` | 前提偏强（轻）[已验 签名，推断 证明] | 要 `CInv γ0`（多出 `NoSpawnInv`）与表的 `NoSpawn`，只对 `orch = false`；`pinv_step` 不要 `NoSpawn`，对除 `OReact` 外的一切标签成立 |
| C7 | `es_done`、`es_deeper` 的 `Tr`/`Corr` 前提 | 无问题（说明）[已验] | 恢复点由前提给出，但不是自由选择：在 `Hwb` 下它由保留的项唯一确定（`R3`）。规则不过宽；只是"何时能用"没有保证 |
| C8 | `rewind_confluence` 的前提与结论 | 无问题（说明）[推断] | 不平凡：新内容是扩展步保持 `CInv`、`PInv` 与按 `orig` 读的 `Static`；`ERun false` 里含 `es_give` 的 `ORestart`，与"只有生命周期步"的说法稍有出入 |
| C9 | README:70 | 文档不一致（轻）[推断] | "undoes only its operations on changed keys"不对：按栈序撤销，变化键上的操作之后的其他操作也撤掉重做；`ks` 在 Rocq 里也不必是变化的键 |
| C10 | research/README:125、:135 | 文档不一致 [已验 grep] | 第 135 行同时写着"Rocq 里的扩展与合流证明未做"和"Rocq 版已做"；第 125 行"合流能否保住目前只是推测"已过时 |
| C11 | `Hdeps`、`Hprovs`、`Hbody` | 无问题（说明）[推断] | 三条可以对任何表满足（把 `C` 扩成对 `drop` 封闭）；但秩、`HK`、`NoSpawn`、`Total`、`HG` 都要对扩大后的表成立 |
| C12 | `orch_ok`；"安全覆盖带编排的执行" | 无问题 [推断] | `ext_tinv_run` 对 `orch = true` 成立；`orch_ok` 把重置、反应、重启限于 `PRun`，但对回卷中的 fiber 这三步本来就不能发生（重启由 `es_give` 覆盖），没有实际损失 |

可加强之处（第 3 节）：CS1 去掉安全的秩（能，小，关键引理已验）；CS2 `rewind_no_trace` 去掉 `NoSpawn` 并覆盖编排（能，小）；
CS3 证明恢复点总存在（能，中）；CS4 存在性活性（能，中），公平终止（照现规则不能，`R4`）；CS5 去掉 `AllRun`（不确定）；
CS6 直接陈述 `Canonical` 的对应（能，小）；CS7 起点阶段任意、带编排的合流（不确定，中到大）；CS8 非根、提供键的 fiber（照现编码不能）。

## 1. 与 TLA 模型的对照

| TLA 动作 | Rocq 规则 | 差别 |
|---|---|---|
| `Rewind(c)`：`Changed(c) # {}`，`rw := Changed(c)`，life 留在 `Loading` | `es_rewind`：核心 `LDivert`/`LLeave`（守卫是 `target_is` 为假），进入 `PRew ks` | `ks` 任意，不必是变化的键；回卷阶段是核心的 `Unloading` |
| `RewUndo(c)`：只在 `rw` 上还有操作时撤 | `es_undo`：`PRew`、`PGive` 中任意撤 | Rocq 可以多撤，直到撤空再 `es_rew_unloaded` |
| `RewDone(c)`：`rw` 上无操作时，`pc := Len(acc)+1` | `es_done`：`Kept ks acc`，续延由 `Tr`/`Corr` 给出 | 续延是前提，见 C7、CS3 |
| `Resume(c)` | `es_resume`：`resolve (deps c) = Some t`，`wdrop ks t = w`，且未被处置 | 一致 |
| `Deeper(c)`：`Changed(c) # {}` | `es_give; es_undo*; es_deeper` | Rocq 没有"有键又变了"的条件，`es_undo*` 可以是零步，`ks'` 任意，见 C4 |
| `Give(c)`：等待中，或回卷中且已不在场 | `es_give`（`ORestart` 或 `LDivert`），`es_rew_unloaded`，`es_unloaded` | 一致 |
| `Orch(c)`：`Insert`、`Dispose`，任何阶段 | `es_orch`：`orch_ok` | Rocq 另允许重置、反应、重启（限 `PRun`），见 C12 |

| TLA 性质 | Rocq |
|---|---|
| `TypeOK`、`ViewBound`、`ProviderOutlives` | `ext_tinv_run`、`ext_wf`（WF 含 `wf_view`） |
| `Recovery` | `rewind_no_trace`（`INV`，比 TLA 的"未安装者的写为 0"强） |
| `Canonical` | `rewind_confluence`，相对形式，见 C3 |
| `RQuietSettled`、`RConverges` | 无；照现规则公平版不成立，见 C4 |
| `NeverKeeps`（非空性，TLC 应找到反例） | `kept_nonempty`，加上本轮的 `R5` |

总的来说，Rocq 规则在安全、合流方向上比 TLA 宽（更多执行，定理更强），在活性方向上也更宽（多出无进展循环），
所以 TLA 里检查过的收敛不能直接搬过来。

## 2. 发现

### C1. 主定理全部 Closed，重构没有改签名：无问题 [已验]

- 证据：`checks/rewind/R1_about.v`：`ext_tinv_run`、`ext_wf`、`rewind_no_trace`、`rewind_confluence`、`rewind_confluence_hyps`、
  `rewind_instance`、`kept_nonempty` 的 `Print Assumptions` 都是 `Closed under the global context`。
- `checks/rewind/R2_signatures.sh`：把 `09e32da~6` 的 `Confluence.v`、`StateConf.v` 以逻辑名 `Old` 编译，打印两版
  `control_confluence`、`state_confluence` 的类型，去掉模块前缀后 `diff` 为空（输出 `SAME`）。另外旧的 `StateConf.v` 对新的
  `Cordis.Confluence` 编译通过，即旧的调用方式照样类型检查。
- `_st` 形式的前提确实只是两个终态的不变式：`control_confluence_st` 要 `CInv γi`、`Static γ0 γi`；`state_confluence_st` 要
  `PInv γi` 与控制状态一致。它们需要的服务、表前提比原定理少（`control_confluence_st` 只要秩与秩上界；`state_confluence_st` 不要
  `HUI`、`HRI`、`HK`、`NoSpawn`、`Total`），因为这些只用于"沿执行保持不变式"那一半。

### C2. 实例满足全部前提，回卷真的保留了操作：无问题 [已验]

- 文档：EXTENSIONS 第 7 节"D 只撤到键 1 的操作之下，保留键 0 的那一项……`rewind_instance` 给出全部前提"；博客"全部前提由计算给出"。
- 实际：`rewind_instance` 直接调用 `rewind_confluence_hyps`，十三个前提逐个由引理或 `vm_compute` 给出，`Closed`。回卷执行 `rew_run`
  真的用了 `es_rewind`、`es_undo`、`es_done`、`es_resume`（`st1`、`st2`、`st3`、`st9`），不是一次核心执行。`r3`、`r9` 用
  `set_fiber` 写出，这正是 `es_done`、`es_resume` 的目标状态，不是绕过规则。g0 由编排（`ORestart 1`）得到，作为起点没有问题。
- 证据：`checks/rewind/R5_kept_token.v`：D 在 g0 持有的项是 `(键 1, pid 4, 令牌 6)`、`(键 0, pid 3, 令牌 5)`；回卷终态 `r11`
  持有 `(1, 7, 8)`、`(0, 3, 5)`；整体重载终态 `s1` 持有 `(1, 7, 9)`、`(0, 3, 8)`。键 0 上的操作在回卷执行里原样保留（同一个令牌），
  在整体重载里重做了。

### C3. "即 TLA 的 `Canonical`"：夸大（轻）[已验]

- 文档：`Rewind.v` 头注释"Confluence / canonical end state (TLA [Canonical])"；EXTENSIONS 第 7 节"……都一致，即 TLA 的 `Canonical`"。
- 实际：TLA 的 `Canonical` 是单个状态的性质（`RSettled` 时每个 Active fiber 在每个声明的键的当前绑定上持有它的最后一次写），
  在带 `Insert`/`Dispose` 的全部执行上由 TLC 检查。Rocq 的 `rewind_confluence` 是相对陈述，并且：
  1. 要另一条从同一 `γ0` 出发、静止且无失败的核心 `LRun` 作对照（前提，不是结论）；
  2. `AllRun ph1`，即 TLA 的 `RSettled` 的阶段部分，是前提；
  3. 起点阶段必须全是 `PRun`（`ERun false γ0 (fun _ => PRun) γ1 ph1`），执行里不能有编排步。所以"最后一次编排之后的那一段"
     这种常见的串接用法，在最后一次编排发生时如有 fiber 正在回卷，就套不上。
- 提议：改成"相对形式的 `Canonical`：与从同一状态出发的整体重载核心执行终态一致"，并写明上面三点；或者补 CS6 的直接陈述。

### C4. 规则允许无进展的循环，活性照现规则不成立：文档不一致 [已验]

- 文档：头注释"Liveness … is not proved"；EXTENSIONS 第 7 节"没做：活性（回卷执行最终都回到 `PRun`……）"；ROUTES:339 列为待做；
  EXTENSIONS"`Deeper` 写成 `es_give; es_undo*; es_deeper`"。
- 实际：`es_give` 对任何未被处置的等待中 fiber 都可以用 `ORestart`（重启没有 target 条件），`es_deeper` 不要求中间有撤销，也不要求
  `ks'` 含变化的键。所以 `es_give; es_deeper []` 回到原状态；用 `ks' = [1]` 等重复的键也一样，只是阶段里的列表变长。TLA 的 `Deeper`
  要 `Changed(c) # {}`，没有这个循环；TLC 查过的 `RConverges` 在 Rocq 规则下不成立（弱公平也挡不住，因为这个 fiber 一直在走）。
- 证据：`checks/rewind/R4_loop.v`：从 `RewindEx.r3`（阶段 `PWait (D true true) [1]`），`give_restart`、`deeper_empty` 两步构成
  `ERun … false r3 ph3 rb phb`；`cycle_back` 证明 `rb` 与 `r3` 的 `next`、`fibers`、`binds`、`oplog`、`inilog` 逐点相同，`phb` 与
  `ph3` 逐点相同。两条都 `Closed`。
- 提议：文档写明"照现在的规则，不是每次执行都回到 run（有 `es_give`/`es_deeper` 循环）；要证收敛须先收紧 `es_deeper`（例如要求
  `ks'` 含当前 view 里已变化的键，对应 TLA 的 `Changed(c) # {}`）"；或者把活性目标改成存在性的（CS4）。

### C5. 安全要秩与有界体：前提偏强 [已验]

- 文档：博客定理第 1 条"安全：沿带回卷的执行，良构与阶段的不变式保持"（无前提）；EXTENSIONS"`ext_tinv_run`、`ext_wf`：TInv 与阶段
  不变式沿扩展执行保持，可达状态 WF"；头注释"Safety (tier 0)"。博客汇总表里其他扩展的第 0 层都是"无假设"。
- 实际：`ext_tinv_run`、`ext_wf` 要 `Hrank`（整张表上 `Above` 的秩，含全部 `drop` 出来的组件）和 `HK`（每个程序体深度不超过 `Kb`），
  外加三条 `drop` 前提（`R1_about.v`）。核心的 `wf_reachable` 不要任何前提，`tinv_step` 只要 `HK`（`R7_core_sigs.v`）。
  依赖成环的表没有秩，于是 `ext_wf` 对它什么也不说，而核心 WF 照样成立。
- 秩只经 `frame_lc` → `Termination.lstep_effects` 用到，后者需要秩来排除"fiber 持有自己的 spawn 项"；`Frame` 只谈别的 fiber，
  用不到这一点。
- 证据：`checks/rewind/R6_frame_norank.v` 只用 `WF` 证明了 `frame_lc_norank`（`frame_lc` 的无秩版本），`Closed`。
- 提议：见 CS1；至少在 EXTENSIONS、博客写明安全的前提。

### C6. `rewind_no_trace` 的前提多于需要：前提偏强（轻）[已验 签名，推断 证明]

- 文档：EXTENSIONS"`rewind_no_trace`：`INV` 保持"；博客定理第 2 条。
- 实际：结论就是 `StateInv.INV`，取自 `PInv` 的一个分量；新内容在 `ext_run`（新步保持 `PInv`，经 `sw_main`、`tr_widen`）。
  前提里的 `CInv γ0` 比 `PInv γ0` 多出 `NoSpawnInv`，表前提多出 `NoSpawn`；两者只在 `ext_cp` 证 `Static` 时用到，`INV` 用不到。
  `pinv_step` 不要 `NoSpawn`，对除 `OReact` 外的一切标签成立（`R7_core_sigs.v`），所以带编排（除反应）的执行也应保持 `INV`。
- 提议：见 CS2。

### C7. 恢复点由前提给出：无问题（说明）[已验]

- 文档：头注释"The program it resumes is given by a premise … here only their correctness is stated"；EXTENSIONS、博客"规则只要求这个
  恢复点是对的，不负责算出它，实现要记检查点"。说法准确。
- 规则是否因此过宽：不。`Corr` 把每个保留项对到日志里的操作（`oplog`、`inilog` 是函数），`Tr` 按 `run a 0` 与 `Replay` 走，
  在 `Hwb`（恢复档已经要求）下是确定的。`checks/rewind/R3_unique_point.v` 的 `resume_point_unique`：同一个 `acc` 的两组见证给出
  相同的事件列表与相同的续延 `P`，`Closed`。所以 `es_done` 的唯一自由度是选 `ks` 和撤到哪里，续延没有自由。
- 另一面：前提恰好就是 `PInv` 里新 fiber 需要的 `epl`，`done_post` 直接用它。规则没有保证这样的 `P` 一定存在：`PhF` 对 `PRew`
  只记形状，不记回卷前的轨迹，而 `epl` 对 `Unloading` 是 `True`。实际上它总存在（见 CS3），但仓库没有证，因此"Kept 成立时 `es_done`
  可用"不是定理。

### C8. `rewind_confluence` 不平凡；`ERun false` 里有重启：无问题（说明）[推断]

- 结论四项与 `control_confluence`、`state_confluence` 的结论完全相同，证明是 `ext_run` 加两个 `_st` 定理。新内容是 `ext_cp`：每个扩展步
  保持 `CInv`、`PInv`、`PhI`，并按 `orig`（等待、退回中的 fiber 读阶段里记的原组件）保持 `Static`；`AllRun` 把 `orig` 还原成 `fcomp`。
  前提 `quiet` 是核心的静止（不看扩展步），在 `AllRun` 下与"扩展步也都不可用"一致，因为 `PRun` 阶段能用的扩展步只有 `es_rewind`，
  它要核心的 `LDivert`/`LLeave` 可用。
- `orch = false` 的执行里，`es_give` 可以用 `ORestart`，这是编排标签。证明照样成立（`core_cp` 对除反应外的标签都成立，重启只改该
  fiber 的生命期），只是头注释"Confluence is stated for lifecycle runs"的"生命周期执行"应理解为"无外部编排、内部可重启"。

### C9. README 对回卷范围的描述：文档不一致（轻）[推断]

- 文档：README:70"local rewind (`Ext/Rewind.v`: a fiber undoes only its operations on changed keys and ends where a full reload ends)"。
- 实际：撤销按栈序，撤到变化键上最早一次操作之下，其间对未变的键的操作也撤掉、恢复后重做（TLA 注释、EXTENSIONS、博客说的"撤到……之下，
  保留其余"是对的）。另外 Rocq 的 `ks` 是任意的，"变化的键"不在规则里（合流对任何选法都成立，这是更强的结论，但不能说规则只撤变化的键）。
- 提议：改成"undoes back past its operations on changed keys, keeping the earlier ones"。

### C10. research/README 的两处：文档不一致 [已验 grep]

- 第 135 行（"局部回卷"一行）同一格里先说"Rocq 里的扩展与合流证明未做。"紧接着"Rocq 版已做（2026-12-17……）"。前一句应删去。
- 第 125 行（第三梯队）"要放宽 `unload_waits`，合流能否保住目前只是推测"已过时：对不提供键的根，合流已证（且没有放宽 `unload_waits`）。

### C11. `drop` 表的三条前提：无问题（说明）[推断]

- `Hdeps`（声明的键去掉 `ks`，保序）、`Hprovs`、`Hbody` 对任何表都能满足：把组件类型扩成"组件加已去掉的键"，`drop (c, ks) ks' :=
  (c, ks ++ ks')`，`kdrop_app` 给出 `Hdeps` 的复合。代价是 `C` 必须对 `drop` 封闭，而 `Hrank`、`HK`、`NoSpawn`、`Total`、`HG` 都对扩大后的
  表量化。这些都能从原表搬过来（`drop` 不改体与提供，只缩小依赖，所以 `Above` 只会变少，取 `rank (drop c ks) := rank c`）；
  `RewindEx` 就是这样做的（`D b0 b1`，`rankR (D _ _) = 1`）。没有在仓库里写成通用构造，文档也没说，建议在 EXTENSIONS 一句话写明。
- `Hbody` 意味着等待中的 fiber 的续延可以含对已去掉键的操作；它在 `PWait` 中不能走核心步（`es_run` 要 `PRun`），所以无害。

### C12. 带编排的执行的安全：无问题 [推断]

- `ext_tinv_run` 对任意 `b` 成立，`ext_wf` 用的就是 `orch = true`。`orch_ok` 允许任何阶段的插入、处置，重置、反应、重启只在 `PRun`。
  对回卷中的 fiber，这三步本来不能发生：`PRew` 是 `Unloading`，`PGive` 是 `Unloading`（`es_unloaded` 取代了核心的 `LUnloaded`，
  所以不会出现 `Inactive (Some _)` 的 `PGive` fiber），重置要失败的 `Inactive`，反应要 `Active`；只有 `PWait` 的 `Loading` 能被重启，
  而 `es_give` 正是这一步。所以限制没有排除实际的编排。TLA 的 `Orch` 只有插入、处置，Rocq 的编排更宽。

## 3. 可加强之处

### CS1. 安全去掉秩，WF 去掉 `HK`：能，小

- `frame_lc` 换成 `R6_frame_norank.v` 的 `frame_lc_norank`（已验，`Closed`），`phi_step` 只要 `WF`，`ext_tinv`、`ext_tinv_run` 就不再要
  `Hrank`（`tinv_step` 本来只要 `HK`）。
- 进一步，`ext_wf` 可以只用 `WF ∧ PhI` 做不变式：`sw_wf` 只用 `WF` 与各新步的副条件（`Hview` 来自 `wf_view`，`Hkeys` 来自
  `wf_view_keys`，`Hnosp` 来自 `PhF`），核心步用 `Preservation.preservation`。这样 `ext_wf` 只剩三条 `drop` 前提，与核心 WF 同档。
  工作量：约 60 行，[推断]。

### CS2. `rewind_no_trace` 只要 `PInv γ0`，并覆盖除反应外的编排：能，小

- 单独对 `PInv`（加 `PhI`、`TInv`）做归纳：核心步用 `pinv_step`（只排除 `OReact`），新步用 `done_post`、`resume_post`、`deeper_post`、
  `unloaded_post` 的 `PInv` 分量（它们只要 `TInv`、`PhI`）。可去掉 `CInv γ0`（只多出 `NoSpawnInv`）与表的 `NoSpawn`，并允许 `orch = true`
  只要执行里没有 `OReact`（或像核心那样另行处理反应）。工作量约 40 行，[推断，依据 `R7_core_sigs.v` 的签名]。

### CS3. 恢复点总存在：能，中

- 证法：给 `PhF (PRew ks)` 加一项"存在 `evs`、`P` 使 `Tr (fcomp f) (rho γ w) evs P ∧ Corr γ (fcomp f) w acc evs`"。`es_rewind` 时由
  `PInv` 里回卷前 fiber 的 `epl`（`Loading` 或 `Active`）给出；`es_undo` 去掉头一项，用 `tr_drop` 与 `Corr` 的反演得到后缀的见证
  （日志只增不改，`corr_frame` 已有）；`es_done` 时再证 `tr_widen` 的反方向（只含未去掉键上操作的轨迹是 `drop c ks` 在 `wdrop ks w`
  下的轨迹）。于是 `es_done` 的 `Tr`/`Corr` 前提可以由 `Kept ks acc` 推出，加上 C7 的唯一性，续延就是保留项的函数，规则可以改写成
  计算出 `P` 的形式。工作量约 150 行，[推断]。`es_deeper` 同理，要对 `PGive` 也记这一项。

### CS4. 活性：存在性的能，中；公平终止照现规则不能

- 不能：`R4_loop.v` 的循环是一个永不回到 `AllRun` 的执行，所以"每个（公平的）扩展执行最终 `AllRun`"在现规则下是假的。
  要成立须先收紧 `es_deeper`（例如要求 `ks'` 与当前 view 中已变的键相交，或要求自 `es_give` 起至少撤过一项），再找度量。
- 能：存在性版本"从任何扩展可达状态，有一段扩展执行到达 `AllRun` 且静止"。证法：对每个 `PWait` fiber 用 `es_give`，对 `PRew`、`PGive`
  fiber 撤到空再 `es_rew_unloaded`/`es_unloaded`（不提供键的 fiber 的撤销不会被 `held` 挡住，需核对），之后阶段全是 `PRun`，用
  `Confluence.exists_quiet` 得到核心执行，再按 `lrun_erun` 的方式提升。这对应 TLA 的 `RQuietSettled` 的弱形式。工作量约 200 行，[推断]。

### CS5. 去掉 `AllRun`：不确定

- 结论第二项比较 `fcomp`，而等待中 fiber 的 `fcomp` 是 `drop c ks`，所以至少要改成按 `orig` 比较。另一方面，`quiet` 是核心的静止，
  它对 `PWait` fiber 也要求核心步都不可用，而续延里对已去掉键的操作通常让 `LStep` 可用（以 `EUnresolved` 失败），再加 `NoFailed`，
  `PWait` 也许与 `quiet ∧ NoFailed` 不相容；`PRew`、`PGive` 是 `Unloading`，通常有撤销可走。若能证"`quiet ∧ NoFailed ∧ PhI` 推出
  `AllRun`"，前提就可去掉。没有核对 `may_step` 与 `held` 的所有情形，所以不确定。

### CS6. 直接陈述 `Canonical` 的对应：能，小

- 在 `γ1` 上：`ext_run` 已给出 `PInv γ1`，其中 `EPInv` 对每个 Active fiber 给出完整轨迹（`Tr … PDone`）与保留项的对应；`quiet` 加
  `PInv` 经 `quiet_settled` 给出 view 就是当前绑定的 pid。合起来就是"每个 Active fiber 在当前绑定上持有它程序的全部操作"，即 TLA
  `Canonical` 的 Rocq 版，不需要对照的核心执行。约 30 行，[推断]。
- 若想把 `rewind_confluence` 的 `LRun` 前提换成存在量词，可用 `exists_quiet` 给出核心终态，但它的 `NoFailed` 推不出来（要失败合流的
  `_st` 形式），不确定。

### CS7. 起点阶段任意、带编排的合流：不确定，中到大

- 起点阶段任意：`ext_run` 从 `phi_init` 出发，`EStatic` 用 `orig` 对照 `γ0`；若 `γ0` 里已有等待中的 fiber，`γ0` 自身的 `PInv` 是对
  `drop c ks` 说的，而对照的核心执行把它当作普通组件跑。要么证明"把 `γ0` 中的回卷 fiber 先退回整体卸载"的核心执行与之一致，要么推广
  `Static`。这是 C3 第 3 点的修补，也是与编排串接的前提。
- 带编排的合流：核心的编排合流走 `Dynamic.v` 的账本，要把阶段带进账本。工作量大，不确定。

### CS8. 非根、提供键的 fiber：照现编码不能

- 非根：编码把等待中 fiber 的组件换成 `drop c ks`，而父 fiber 的 `Corr` 对 spawn 项要求子 fiber 的组件等于 spawn 的组件（`co_spawn`），
  `SpawnOwn`、`sw_nochild` 也依赖"没人持有 n 的 spawn 项"。要放宽须让 `Corr` 按原组件读子 fiber，牵动 `Episode.v`。
- 提供键：`noprov_acc`（保留项里没有 `UProv`）用于 `tr_widen`，`noprov_owner` 用于恢复时的 view。更根本的是设计理由（研究笔记差异 g：
  依赖者会看到半拆的提供者），放宽要以 `ConfHyps` 为前提并重新论证，不只是证明工作。

## 4. 检查文件

| 文件 | 内容 |
|---|---|
| `checks/rewind/R1_about.v` | 主定理的 `About`、`Print Assumptions`（全部 `Closed`） |
| `checks/rewind/R2_signatures.sh` | 重构前后 `control_confluence`、`state_confluence` 类型比较（`SAME`） |
| `checks/rewind/R3_unique_point.v` | 续延由保留项唯一确定（`resume_point_unique`） |
| `checks/rewind/R4_loop.v` | `es_give; es_deeper []` 回到逐字段相同的状态 |
| `checks/rewind/R5_kept_token.v` | 回卷保留键 0 的操作（令牌 5），整体重载重做（令牌 8） |
| `checks/rewind/R6_frame_norank.v` | 不用秩的 `Frame` 引理 |
| `checks/rewind/R7_core_sigs.v` | 核心引理的签名（`pinv_step`、`cinv_step`、`tinv_step`、`wf_reachable`、`exists_quiet`、`lstep_effects`） |
