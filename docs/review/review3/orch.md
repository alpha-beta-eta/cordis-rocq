# 第三轮陈述审查：编排类扩展（`Ext/Escalate.v`、`Ext/EscalateEx.v`、`Ext/Persist.v`）

2026-12-18，针对 HEAD `8d17326`。方法同 [REVIEW2.md](../REVIEW2.md)：不问能不能编译，而问陈述是不是文档说的那样、前提有没有让它变弱、
有没有空真、结论是否平凡、实例是否真的满足前提。**[已验]** 表示用 coqc 检查过，**[推断]** 表示读代码得出。
检查文件在 [checks/orch/](checks/orch/)，在仓库根目录用 `coqc -Q theories Cordis <文件>` 复现（核心的 `.vo` 要先编好）。

对照的文档：三个文件的头注释；README.md 第 70 行；docs/EXTENSIONS.md 2.7 节与第 8 节；docs/PROPERTIES.md 末段；docs/PROPERTIES.md 4.2 节；
docs/ROUTES.md"课题线五项"及其后"还要做什么"；research/README.md 第 7 项与"持久状态与迁移"一行；
博客 `dsh1.rkt` 的 `thm-escalate`、`thm-persist` 两段。

## 总结

| 编号 | 位置 | 严重程度 | 一句话 |
|---|---|---|---|
| B1 | Escalate 头注释、EXTENSIONS 2.7、ROUTES、博客 | **文档不一致**（未决问题其实有答案） | 合流一档（`esc_agree` 的全部前提）下放弃集合仍取决于调度：失败来自 spawn 冲突的先到先得，与操作是否交换无关 [已验] |
| B2 | `otp_no_fail` | **前提偏强**（结论平凡） | 前提要求程序的**每个**可达状态都无失败；`Schedule` 的表上它为假，而 `runa` 一次失败都没遇到 [已验] |
| B3 | `upgrade_decompose`、`upgrade_same_runs` | **夸大** | 只对"升级是最后一个输入"成立；不是同余：后续输入指称插件 p 时两边不同 [已验] |
| B4 | `otp_fix` | 夸大（轻） | 策略比文档说的宽：付账的节点与被重启的层级没有挂钩 [推断] |
| B5 | Persist 头注释、EXTENSIONS 第 8 节、博客 | 夸大（轻） | "插入时读等于首次 provide 时读"是论证；模型允许在插入与首次 provide 之间写入 [推断] |
| B6 | `pupgrade_valid` | 文档不一致（轻） | "写入守 schema"没有形式化，是对当前表的裸前提；写入确实能破坏它 [已验] |
| B7 | `persist_agree` | 前提偏强 | 两边 `Fresh` 加表相同，只是为了推出幸存者相同；直接以幸存者的置换为前提（即 `update_agree`）严格更强 [已验] |
| B8 | research/components-dsu.md C2 第 4 步、research/README | 文档不一致（轻） | 计划里有"第 0、1 层保守"，Persist 只有第 0 层（`persist_wf`），没有活性定理，research/README 却写"第 2–4 步已做" [已验，grep] |
| B9 | "原子升级"的说法 | 文档不一致（轻，说明） | 原子指决定全有或全无；在演算里与拆开的做法同样有一段新旧都不在的窗口 [推断] |
| B10 | `gives_depend_on_schedule` 头注释 | 说明 | "该表的 HCom 不成立"原来没写成定理；它成立（`schedule_not_HCom`）[已验] |
| B11 | `esc_agree`、`esc_static`、`esc_same_gives` | 无问题 | 前提非空，"被放弃的根"定义清楚，结论不平凡；文档如实说明问题被转嫁到放弃集合 [已验] |
| B12 | `gives_depend_on_schedule` | 无问题 | 用户输入、策略、预算确实相同，两个终态都静止、无失败 [已验] |
| B13 | `retries_invisible`、`child_escalates` | 无问题（说明） | 主定理的全部前提由实例给出；服务没有操作，合流前提平凡地成立 [已验] |
| B14 | `upgrade_atomic_noop`、`decompose_rejected`、`PValid` | 无问题 | 陈述与文档一致；`PValid` 可满足但并非对所有 τ 都成立 [已验] |
| B15 | `persist_static`、`persist_cold`、`persist_wf`、`persist_recovery` | 无问题（说明） | 都是 Reload 定理的直接转写；`Fresh` 对 `persist_cold` 必需；合流定理没有演算层的实例 [已验/推断] |
| B16 | 全部主定理 | 无问题 | 18 条 `Print Assumptions` 都是 Closed [已验] |

可加强之处见第 3 节（BS1–BS11）。

## 1. Escalate

### B1. 合流一档下放弃集合仍取决于调度：文档不一致 [已验]

- 文档：
  - `Escalate.v` 头注释："The failure there comes from operations that do not commute, so the confluence tier's [HCom] fails for that table;
    whether failures are schedule-independent under the confluence tier is the question errors/ studies … and is not proved for the core here."
  - EXTENSIONS 2.7："反例 `gives_depend_on_schedule`：操作不交换的表上……合流一档下放弃集合是否确定没有证明（失败的合流在 errors/ 的演算里）。"
  - ROUTES"还要做什么"："升级：合流一档下放弃集合是否与调度无关（要先把 errors/ 的失败合流搬过来）"。
  - 博客 thm-escalate 后一段："这两个操作不交换，合流假设本来就不成立。合流假设之下被放弃的集合是否确定……没有证。"
- 实际：在核心里这个问题有否定的答案，而且与操作交换无关。spawn 冲突（`load_step` 的 `PSpawn` 分支在 `conflict γ c` 时 `fail EConflict`）
  按先到先得决定，失败本身就取决于调度。
- 证据：`checks/orch/O6_gives_conf.v`，模块 `Race`。服务是 `ReachTwice.ΣT`（没有操作），根 P（组件 0）spawn 提供键 0 的组件 2，
  根 Q（组件 1）spawn 同样提供键 0 的组件 3。用户输入 `[IIns 0; IIns 1]`，OTP 策略，预算 `fun _ => 1`，与 `EscalateEx.Schedule` 一样。
  P 先 spawn 的调度里 Q 失败、重置、再失败，被放弃（`gives = [1]`）；Q 先 spawn 的调度里放弃的是 P（`gives = [0]`）。两个终态都静止、
  无失败，键 0 分别由组件 2、组件 3 的 Active fiber 提供。同一文件证明了这张表满足 `esc_agree` 的合流前提：`HK`（`Kb = 1`）、
  `Hrank`、`Total`、`Hwb`、`HCom`（`HUI`、`HTI`、`HRI` 同样因为 `Op ΣT` 是空类型而成立）。`gives_depend_on_schedule_conf` 是 Closed。
- 后果：ROUTES 里留下的那一项不是"要先搬 errors/ 的失败合流"才能回答的问题；在核心的合流一档下答案是否定的。要得到肯定的结论，
  至少得排除 spawn 冲突（例如 spawn 出的组件与任何可能同时在场的组件提供集合不相交），而那已经超出合流一档。
- 提议：把 `Race` 补进 `EscalateEx.v`（检查文件可以直接搬）；头注释、EXTENSIONS 2.7、博客改为"放弃集合在合流一档下也取决于调度：
  `gives_depend_on_schedule` 的失败来自不交换的操作，`Race` 的来自 spawn 冲突"；ROUTES 的未决项改为"排除 spawn 冲突以后，放弃集合是否
  与调度无关"，见 BS2。

### B2. `otp_no_fail`：前提覆盖整个程序，结论平凡。前提偏强 [已验]

- 文档：头注释"under the OTP policy, from a reachable state, if no reachable state has a failed fiber the supervisor takes no action"；
  EXTENSIONS 2.7"没有失败时不动作（`otp_no_fail`）"；ROUTES、博客"没有失败时这个监督者不动作"。
- 实际：前提是 `forall γ0, Reachable γ0 -> NoFailed γ0`，量化的是程序在**任何**输入、任何调度下的全部可达状态，不是这次执行经过的状态。
  只要程序有一个能失败的执行，定理就用不上，哪怕这次执行一次失败都没遇到。满足前提的程序根本不会失败，这时监督者不动作是平凡的。
  证明只用到执行经过的状态上 `NoFailed`：`otp_fix`、`otp_give` 都直接要求当前状态有失败的 fiber。
- 证据：`checks/orch/O2_nofail.v`。`otp_no_fail_premise_false`：在 `EscalateEx.Schedule` 的表上，`Lb` 的前缀（B 第一次失败为止）可达且有失败的 fiber，
  所以 `otp_no_fail` 的前提为假；而 `runa` 从头到尾没有失败，`otp_no_fail` 对它什么也说不出。同一文件给出局部形式
  `otp_acts_only_on_failure`（见 BS1），对任何程序成立。两者都是 Closed。
- 提议：用局部形式替换，或者把它补成主陈述，`otp_no_fail` 留作推论；文档改为"监督者只在它所处的状态有失败的 fiber 时动作"。

### B4. OTP 策略比文档说的宽：夸大（轻）[推断，读 `otp_fix`]

- 文档：头注释"a fix on a fiber is paid by the first node of its supervision chain that still has budget, and may restart an ancestor fiber
  instead of the failed one (the upper node restarting the whole subtree…)"；EXTENSIONS 2.7"上层节点可以重启祖先 fiber（整棵子树重来）"。
- 实际：`otp_fix` 的三个条件互相独立：动作是重置失败的 n，或者重启 n 的任意祖先（含 n 自己）；付账的是 n 的链上第一个还有预算的节点。
  付账节点和被重启的层级没有挂钩：子节点还有预算时就可以重启根（由子节点付账），上层节点付账时也可以只重置子 fiber。
  OTP 的升级是"子监督者终止，父监督者重启以子监督者为根的子树"，层级与付账节点一一对应。
- 后果：定理（`erun_*`、`esc_*`）对任意策略成立，不受影响；只是"OTP 式"这个名字比定义窄。`child_escalates` 用的恰好是对应的一种。
- 提议：在注释里写明策略允许的组合比 OTP 宽；如果要对应 OTP，可要求被重启的 fiber 的组件由付账节点监督（`sv (comp g) = j`）。

### B10. "该表的 HCom 不成立"：说明 [已验]

头注释和博客说 `Schedule` 那张表不满足 `HCom`，仓库里没有对应的引理。`checks/orch/O3_hcom.v` 的 `schedule_not_HCom` 证明了它：
`CoPair ΣC prog 0 CSet CCheck`（组件 1 与组件 2，提供集合都为空），在状态 0 上先 `Set` 后 `Check` 得 `None`，反过来得 `Some`。Closed。
可以把它搬进 `EscalateEx.v`。

### B11. `esc_agree`、`esc_static`、`esc_same_gives`：无问题 [已验]

- "被放弃的根"是 `gives log`，即 `EGive i` 里的插入序号 i。`er_give` 要求 `nth_error rs i = Some n`，而 `rs` 只由用户输入扩展（`radd`），
  所以同样的用户输入下，同一个 i 在两次执行里指同一个插入的组件。`esc_scomps` 把幸存者算成"用户的幸存者去掉被放弃的序号"，
  `esc_same_gives` 的前提（同样的用户输入、`gives` 作为集合相同）因此是合理的，不会让结论平凡。
- 结论的内容在于：子 fiber 上的修复不动根台账（`ledger_keep`、`ledger_act`），所以任意层级的重试都看不见。这比 `Supervisor.sup_agree` 多。
  文档（头注释"What decides the set of given-up roots: the failures"、EXTENSIONS、博客）如实说明了问题被转嫁到放弃集合。
- 小注：`ODispose` 不检查是否已处置，所以监督者也可以"放弃"一个用户已经处置的根，这个序号照样进 `gives`。对结论无害（重复处置不改变幸存者），
  只是让 `esc_same_gives` 的前提略严。
- 前提与 `Supervisor.v`、`Orchestrator.v` 相同（合流一档，对全部操作要求 `Hwb`、`HUI`、`HTI`），见 BS3。

### B12. `gives_depend_on_schedule`：无问题 [已验]

两个 `ERun` 的用户输入都是 `user`，策略都是 `otp_fix ΣC sv chain`、`otp_give ΣC sv chain`，预算都是 `fun _ => 1`；两个终态都静止、无失败；
放弃集合分别为 `[]` 与 `[2]`，幸存者 `[0;1;2]` 与 `[0;1]`，一边组件 2 的 fiber 是 Active，另一边没有组件 2 的 fiber。陈述与文档一致。

### B13. 实例 `retries_invisible`、`child_escalates`：无问题（说明）[已验]

两者都直接调用 `esc_same_gives`、`esc_static`，全部前提由实例给出，Closed，所以主定理不空真。服务是 `ΣT`（`Op` 为空类型），合流一档的前提
（`Hwb`、`HUI`、`HTI`、`HRI`、`HCom`）都是平凡成立的；没有带操作的服务上的实例。这不影响"不空真"，只是说明实例不检验合流前提本身。

## 2. Persist

### B3. `upgrade_decompose` 只对最后一个输入成立：夸大 [已验]

- 文档：头注释"an accepted [PUpg p c' τ] has the same executions as [PDis p; PMig (pkeys c') τ; PIns c']"；EXTENSIONS 第 8 节"执行完全相同
  （Hayden 定理 1 的对应物；在这种编码下按定义成立）"；ROUTES 同；博客"被接受的原子升级与'移除，迁移，插入'三步编译出同样的输入，执行完全相同"。
- 实际：定理只比较 `ins ++ [PUpg …]` 与 `ins ++ [PDis p; PMig …; PIns c']`，升级必须是最后一个输入。原子升级把 c' 放在原插件序号 p 上
  （`upd tab p …`），拆开的做法让 p 变成 `None`、c' 拿到一个新序号。所以两者后面接同样的输入时，凡是指称 p 的输入（`PDis p`、`PRestart p`、
  `PReload p`、再一次 `PUpg p …`）行为不同。"按定义成立"的说明是对的，但"执行完全相同"容易读成可以在上下文中替换。
- 证据：`checks/orch/O4_upg_context.v`。`upg_not_congruence`：`[PIns 0; PUpg 0 2 τ; PDis 0]` 编译成 `[IIns …; IDis 0; IIns (2,…); IDis 1]`，
  幸存者为空；`[PIns 0; PDis 0; PMig [0] τ; PIns 2; PDis 0]` 编译成 `[IIns …; IDis 0; IIns (2,…)]`，幸存者 `[(2, …)]`。`upg_renamed`：后续的
  `PDis 0` 改名为 `PDis 1` 以后两边一致。
- 提议：文档写明"作为最后一个输入"，或补一条带插件序号改名的同余引理（BS6）。Hayden 的定理 1 本来也是对整次执行陈述的，有改名才算真正的对应物。

### B5. "插入时读等于首次 provide 时读"：夸大（轻）[推断]

- 文档：头注释"Reading at insertion is reading at the first provide: … no write can come between the insertion and the version's first provide
  but one entered as an input there"；EXTENSIONS 第 8 节"所以插入时读等于首次 provide 时读"；博客"所以插入时读等于首次提供时读"。
- 实际：快照在 `PIns` 时固定（`reads_table`），`PWrite` 可以出现在输入序列的任何位置，没有写者身份，模型不禁止在 `PIns c` 之后、c 的首次 provide
  之前写 c 的键。这种写入以后，"插入时读"和"首次 provide 时读"就不同了。头注释的后半句实际承认了这一点，EXTENSIONS 和博客则写成了无条件的等式。
  ROUTES 引的 C2 原设计（components-dsu.md 第 303–304 行）是"首次 provide 时取 τ(表 k)"。
- 提议：改为"在插入与首次 provide 之间没有对这些键的写入时，两者相同；写入只来自提供者自己的反应时（C2 的约定），这一点自动成立，但模型没有表达写者"。

### B6. `pupgrade_valid` 的写入义务：文档不一致（轻）[已验]

- 文档：头注释"With a valid τ, and entries the old version accepts (writes that keep to its schema), an upgrade takes effect"；博客"若 τ 有效，
  并且当前的条目旧版本接受，升级一定生效"。
- 实际：前提 `ok c (snap (ptab ins) (pkeys c)) = true` 是对**当前**表的裸前提。"写入守 schema"没有定义，也没有引理从写入的性质推出它。
  旧版本插入时接受过它的快照，这一点不蕴含这个前提：`checks/orch/O4_upg_context.v` 的 `write_breaks_old_ok` 里版本 1 接受了 0，一次写入把条目改成 200，
  版本 1 就不再接受。博客的说法是准确的；头注释括号里的"writes that keep to its schema"像是暗示有这样一个义务。
- 提议：头注释去掉括号，或者补上写入义务及其推论（BS9）。

### B7. `persist_agree` 的前提比需要的强：前提偏强 [已验]

- 文档：头注释"two histories whose survivors read the same table and agree on the versions agree"；EXTENSIONS"每个幸存者都读到终态的表时等于按终态的表冷启动"。
- 实际：证明只用 `Fresh ins1`、`Fresh ins2`、表逐点相同、版本置换这几条推出 `Permutation (psurvivors ins1) (psurvivors ins2)`，然后套 `Reload.update_agree`。
  `psurvivors ins` 按定义就是 `survivors ok (pcomp ins)`（`psurvivors_def`），所以以幸存者置换为前提的版本就是 `update_agree` 本身，严格更强：
  两边都可以有过时的快照，表也可以不同，只要幸存者读到的快照相同。
- 证据：`checks/orch/O5_persist_agree.v` 的 `stale_but_same`：`[PIns 0; PWrite 0 S]` 与 `[PIns 0; PWrite 0 (+2)]` 幸存者相同，终态的表不同（1 与 2），两边都不 `Fresh`。
  强版本适用，`persist_agree` 不适用。
- 提议：加一条 `persist_agree_snap`（前提是幸存者置换），`persist_agree` 改为它的推论；文档写明"合流以幸存者读到的快照为输入，表本身不必相同"。

### B8. 第 1 层没有陈述：文档不一致（轻）[已验，grep]

research/components-dsu.md C2 第 4 步写"第 0、1 层保守（迁移不碰累加器）"。Persist 有第 0 层（`persist_wf`）和第 2 层（`persist_recovery`），没有活性；
Reload 也没有（只有 `reload_wf`、`reload_recovery`）。research/README 的"持久状态与迁移"一行写"第 2–4 步已做"。EXTENSIONS、ROUTES 只说第 0 层，
本身没有说错。提议：补 `persist_live`（BS10），或在 research/README 注明第 1 层没写。

### B9. "原子"指决定，不指执行：说明 [推断]

`PUpg` 被接受时编译成 `IDis j; IIns (c', …)`，与拆开的做法完全一样（这正是 `upgrade_decompose`）。演算里 `IIns` 在旧 fiber 还在时会因 `conflict` 被拒，
要等旧 fiber 移除，所以与拆开的做法一样，有一段新旧版本都不提供这些键的窗口。"原子"指的是拒收时全不发生（`upgrade_atomic_noop`），这在 EXTENSIONS、
博客的上下文里能读出来，但"原子升级"这个名字容易被读成执行上没有窗口。提议：EXTENSIONS 第 8 节加一句"原子指决定全有或全无，执行与拆开的三步相同"。

### B14. `upgrade_atomic_noop`、`decompose_rejected`、`PValid`：无问题 [已验]

陈述与文档一致。`PValid` 非空也非平凡（`checks/orch/O4_upg_context.v`）：`pvalid_reset`（τ 把条目清零，版本 0 到版本 1 有效），
`not_pvalid_times10`（乘 10 无效，取条目 10 即可）。

### B15. `persist_static`、`persist_cold`、`persist_wf`、`persist_recovery`：无问题（说明）[已验/推断]

- 四条都是 `Reload` 的 `update_static`、`reload_wf`、`reload_recovery` 在 `pcomp ins` 上的直接转写，`persist_cold` 只多一步 `fresh_cold`。文档写的就是这样。
- `persist_cold` 的 `Fresh` 是必需的：结论里冷启动的组件名是 `(c, snap (ptab ins) (pkeys c))`，`AgreeL` 精确比较组件名，只要终态里有过时快照的幸存 fiber，
  名字就对不上 [推断]。博客"第 4 条后一半的条件不能去掉"靠的是这个论证加 `WriteNoRestart.v` 的类比（后者在另一种编码里），Persist 里没有对应的定理。
- 合流三条在仓库里没有演算层的实例：`PersistEx` 只算编译出的输入和表（grep 过，`persist_static`、`persist_cold`、`persist_agree` 不在别处出现）。
  前提就是 Reload 的合流一档，可以满足，所以不空真；`Fresh` 本身可满足（`ex_stale` 第四项）。

### B16. 公理：无问题 [已验]

`checks/orch/O1_about.v` 对 `esc_agree`、`esc_static`、`esc_same_gives`、`otp_no_fail`、`erun_budget`、三个 EscalateEx 定理、`upgrade_decompose`、
`upgrade_atomic_noop`、`decompose_rejected`、`pupgrade_valid`、`persist_static`、`persist_cold`、`persist_agree`、`persist_recovery`、`ex_rollback`、`ex_stale`
做 `Print Assumptions`，18 条都是 Closed。

## 3. 可加强之处

| 编号 | 定理 | 判断 | 工作量 |
|---|---|---|---|
| BS1 | `otp_no_fail` | 能 [已验] | 已写好 |
| BS2 | 放弃集合是否确定 | 合流一档下不能 [已验]；排除 spawn 冲突后不确定 | 大 |
| BS3 | `esc_*`（以及 Reload、Persist、Supervisor、Orchestrator） | 能：服务前提只对组件体里出现的操作要求 [推断] | 小 |
| BS4 | `esc_agree` 去掉终态无失败 | 不确定 | 大 |
| BS5 | `esc_same_gives` | 能（轻）：只比较用户没处置的那些放弃序号 [推断] | 小 |
| BS6 | `upgrade_decompose` | 能：带序号改名的同余 [已验，具体例子] | 中 |
| BS7 | `persist_agree` | 能：以幸存者置换为前提 [已验] | 很小 |
| BS8 | `persist_cold` 去掉 `Fresh` | 不能（组件名精确比较）[推断] | — |
| BS9 | `pupgrade_valid` | 能：由写入义务推出旧版本接受当前表 [推断] | 中 |
| BS10 | Persist 第 1 层 | 能：`orch_live` 直接给出 [推断] | 很小 |
| BS11 | 终态"一致"换成"相等" | 不能 [推断] | — |

### BS1. `otp_no_fail` 的局部形式：能 [已验]

`checks/orch/O2_nofail.v` 的 `otp_acts_only_on_failure`：对任何 OTP 执行 `ERun γ … log`，若 `log ≠ []`，则从 γ 出发有一串标签走到一个有失败 fiber 的状态
（就是执行经过的某个状态）。不要求 γ 从 `init` 可达，也不要求任何全局前提；它的逆否命题蕴含 `otp_no_fail`。证明 15 行，Closed。
还可以再细一步：每个 `EFix`、`EGive` 发生的那个状态都有失败的 fiber，并且 `EFix (AReset n)` 的 n 就是失败的那个，这需要把状态记进 log，没写。

### BS2. 合流一档下放弃集合确定：不能 [已验]；更强前提下：不确定

反例见 B1（`O6_gives_conf.v`）。如果要一个肯定的结论，可能的前提是"失败与调度无关"，两个来源都要排除：不交换的操作（合流一档已排除），以及 spawn 冲突
（需要新的组件表义务，例如 spawn 出的组件与任何可能同时在场的组件提供集合不相交）。即使失败确定，还有两处要处理：`ERun` 不要求监督者动作（执行可以在
失败未处理时停下，被终态 `NoFailed` 排除），预算按节点共享时谁先耗尽取决于付账次序（两个根共用一个节点、一个只失败一次时，先失败的那个消耗预算）。
后一处在核心演算里可能另有反例，没有构造。估计要几天，而且很可能需要 errors/ 的失败视图。

### BS3. 服务前提只对用到的操作：能 [推断]

`Escalate.v` 的 `Agree` 节对**全部**操作要求 `Hwb`、`HUI`、`HTI`，再用 `wb_all`、`ui_all`、`ti_all` 转成核心的形式；而它调用的核心引理
（`SpawnConf.pinv_step`、`quiet_final`、`final_agree`，`Dynamic.drun_inv`）在审查 I5 以后都只对 `Recovery.OpUsed` 要求（`O1_about.v` 里 `About final_agree`、
`About drun_inv` 可见）。把三条前提改成带 `OpUsed a ->` 的形式，删去 `wb_all` 等转换即可，证明不变。`Reload.v`、`Supervisor.v`、`Orchestrator.v` 同样，
`Persist.v` 经 Reload 随之加强。估计一两小时。

### BS4. 去掉终态的 `NoFailed`：不确定

`esc_agree` 继承核心 `final_agree` 的 `NoFailed`。允许失败要换到 errors/ 的 `DynamicF.vdynamic_agree`（那里失败是视图的一部分），并把 `ledger_keep`、
`ledger_act` 搬过去；errors/ 的演算有没有 `OReset`、`ORestart` 作用于子 fiber 的对应步骤没有核对。

### BS5. `esc_same_gives` 的前提可略放宽：能（轻）[推断]

只需"用户自己没有处置的序号中，被放弃的相同"，因为已被用户处置的序号再放弃一次不改变 `esc_scomps`。改动在 `esc_same_gives` 的证明里加一个
`live_ix user i` 的分情况讨论，几行。价值不大。

### BS6. `upgrade_decompose` 的同余形式：能 [已验，具体例子]

陈述：对任意后续输入 `rest`，`pcompile (ins ++ PUpg p c' τ :: rest) = pcompile (ins ++ [PDis p; PMig …; PIns c'] ++ ren rest)`，其中 `ren` 把指称 p 的输入改指新序号
`length (utab (pcomp ins))`，并相应地把后来插入的序号顺移。要对 `cstep` 的表做一次模拟（两张表在改名下相等），比现在的证明长，估计半天到一天。
`O4_upg_context.v` 的 `upg_renamed` 是一个改名后两边相等的具体例子。

### BS7. `persist_agree` 以幸存者置换为前提：能 [已验]

就是 `Reload.update_agree K_eq_dec Σ prog ok … (pcomp ins1) (pcomp ins2)`，`psurvivors` 按定义展开（`O5_persist_agree.v` 的 `psurvivors_def`）。
`stale_but_same` 说明它覆盖了 `persist_agree` 覆盖不了的历史。现在的 `persist_agree` 由它加 `fresh_cold` 推出。几行。

### BS8. `persist_cold` 去掉 `Fresh`：不能 [推断]

结论比较的是 `slab` 与组件名 `(c, d)`，不去掉 `Fresh` 就不能把 d 换成终态的表的快照。无 `Fresh` 的版本已经存在，就是 `persist_static`（按各自读到的快照）。
要更进一步，只能把"相等"放宽成 `prog` 分不出的等价（头注释说的 V 的商），那是另一种陈述。

### BS9. 由写入义务推出 `pupgrade_valid` 的前提：能 [推断]

定义 `WriteOK c k f := forall pt, ok c (snap pt (pkeys c)) = true -> ok c (snap (write k f pt) (pkeys c)) = true`。若插件 p 最后一次插入、重载或升级之后，
所有 `PWrite` 对其版本 c 满足 `WriteOK`，且其间没有别的 `PMig`/`PUpg` 迁移 c 的键，则 `ok c (snap (ptab ins) (pkeys c)) = true`。起点是编译器接受时的
`ok c d = true` 加上 d 就是当时的快照（需要一条不变式：表项 `(j, c, d)` 的 d 等于最后一次读表时的 `snap`）。"没有别的迁移"这一条必需，因为表模型里两个插件可以
共用键（只有演算的 `conflict` 阻止它们同时运行）。估计半天到一天。

### BS10. Persist 的第 1 层：能 [推断]

`pcompile ins` 是 Dynamic 输入，`Orchestrator.orch_live`（编排执行在最后一个输入以后生命周期步终止）直接适用，与 `persist_wf` 经 `reload_wf` 用 `orch_wf` 的方式相同。
先在 Reload 加 `reload_live`，再转写。估计半小时。

### BS11. 终态"一致"换成"相等"：不能 [推断]

`AgreeL` 带 fiber 名字的改名与 ≃；两次执行分配的 fiber 名字、计数器 `next`、幽灵日志一般不同（插入次序或 spawn 次序不同，名字就不同），服务状态也只在
≃ 下相同。能做到的最强形式就是现在的"改名下一致"。
