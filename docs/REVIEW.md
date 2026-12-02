# 形式化审查:定理说的是不是文档说的

2026-12-02,针对提交 `0847a9a`。问题不是"能不能编译"(能,核心无公理、无 `Admitted`),而是:每条定理的陈述是否就是
文档描述的那样,前提有没有让它比文档说的弱,甚至空真。

方法:用 `coqc -Q theories Cordis` 在临时文件里 `About`/`Print`/`Print Assumptions` 每条主定理,对照 README、RULES、
DESIGN、EXTENSIONS、ROUTES 中每一处描述;对可疑的前提写小证明或算一次执行。下文 **[已验]** 表示用 coqc 检查过(证明或
计算),**[推断]** 表示读代码得出、没有机械检查。

严重程度:**错误**(定理或定义没有表达文档所说的东西,或前提矛盾使之空真);**夸大**(文档比陈述说得多);
**前提偏强**(前提比需要的强,或排除了文档声称覆盖的情形);**文档不一致**(文档之间、文档与代码之间对不上)。

纯文档错误已经在本次提交中直接改了(标"已改");涉及定理陈述或证明的只列为提议,由作者决定。

## 总结

| 编号 | 位置 | 严重程度 | 一句话 | 处理 |
|---|---|---|---|---|
| N1 | `Ext/Nested.v` | **错误(空真)** | `HG` 与 `Hrank` 在 `Kb >= 1` 时矛盾,E2d 的端到端定理全部空真 | 已改:`HG` 只对可容许列表 `Adm` 成立,具体实例 `Ext/NestedEx.v` |
| N2 | `Ext/Nested.v` `greconcile` | **错误** | 嵌套 group 的多步对账,第二步的 `Up` 必然走不通 | 已改:每步带着 retag 后的路径,实例中两步执行到底 |
| E1 | `dynamic_agree_perm` 等 4 条 | 夸大 | 结论 `exists π` 没写 π 单射,`AgreeL` 本身不排除把两个根粘成一个 | 已改:结论加上 π 单射 |
| M1 | `NoMigration.v` | 夸大 | "没有可迁移的状态"需要 `UniformInv`、`RevAfter`;没有它们时有反例 | 已改 |
| E2 | `Ext/Emit.v` | 夸大 | "O1、O4、O5 按构造成立"没有形式内容;O2 无定义;O3 只比较历史 | 已改 |
| O1 | 可选依赖的服务假设 | 前提偏强 | 同一提供者的两个变体被当作两个可能相遇的组件 | 已改(文档注明);定义待议 |
| O2 | 可选依赖 E1f | 夸大 | "处理器也可以有可选依赖"对合流是空的(合流不含 `O-React`) | 已改 |
| 其他 | 见下 | 夸大 / 文档不一致 | 二十余处较小的问题 | 多数已改 |

最重要的是 N1:E2d(`Ext/Nested.v`)的三条端到端定理原先什么也没说。不变式部分(`detach_inv`、
`adopt_inv`、`retag_inv`)和 `Reconcile.v` 全部不受影响。N1、N2、E1 已改,见各节末尾的"修正"。

## 1. 核心

### 1.1 主线:没有发现问题

逐条核对过,陈述与 RULES/README/DESIGN/`Summary.v` 头注释一致:

- `Calculus.v`:`step` 的每条规则与 RULES 第 4 节的表一致(`O-Insert` 的冲突检查、`L-Step` 只在 `Done` 时要求
  target 一致、`held` 守卫作用于整个卸载、`L-RetireChild` 要求子 fiber 未退役、`L-Remove` 要求无子 fiber)。
- `Preservation.WF`:10 个字段,RULES 6.1 分 8 条列出,内容对得上。
- `Progress`:`settled`、`Above`(含处理器)、`quiet_settled`、`progress`、`progress_reachable`。
- `Termination`:`termination`、`no_infinite_run`、`termination_reachable`(从任意含编排与 `O-React` 的执行出发)。
- `Recovery`:影子存储 `shadow_apply` 照常执行别的 fiber 的操作与撤销(用记录下的同一操作、同一令牌;在影子上失败就
  跳过),只跳过 `n` 自己的。它不是"别的 fiber 的结果可能不同"的反事实执行,RULES 6.4 的描述是准确的。
  `recovery_from_init` 的 `None => True` 涵盖已移除和从未存在的 fiber,无害。
- `Confluence.control_confluence`、`StateConf.state_confluence`、`SpawnConf.spawn_confluence`、`final_agree`
  (`CN`、`RootInj`、`RootsMatch`、`AgreeL` 的九个分句都核对过)。
- `Dynamic`:`Input`、`DRun`(最后一个输入之后仍可走生命周期步)、`scomps`、`slab`、`dynamic_agree`、
  `dynamic_confluence`、`static_assembly`。
- `Summary.v` 的五条定理与头注释一致;`Obligations` 的三个分量都被用到。

两点只作说明,不算问题:

- 所有合流结论都以两端 `NoFailed` 为前提(spawn 与插入时的冲突与调度有关);静态组装能否无失败地到达 quiet
  是前提,不另证。RULES 6.4 第 4 层与 DESIGN 3.1 都写明了。
- **`Acc LStepRel` 的读法。** `LStepRel γ' γ := TInv γ /\ ...`,所以在 `TInv` 不成立的状态上 `Acc` 平凡成立
  **[已验]**。`summary_live`、`orch_live`、`emit_live`、`sup_live`、`esr` 的"终止"结论,只有和 `tinv_init`/
  `tinv_step`(可达状态满足 `TInv`)放在一起读才是"没有无限的生命周期执行"。它们都只用于可达状态,所以结论是对的;
  `no_infinite_run` 是不依赖这层读法的形式。**提议**:在汇总定理里改用 `no_infinite_run` 的形式,或在结论里带上
  `TInv γ`。

### 1.2 RULES.md 的漂移(已改)

| 位置 | 原文 | 实际 | 处理 |
|---|---|---|---|
| RULES.md 第 1 节 | `Fail (ξ : Ξ)`、`Op k a x κ` | `PFail` 不带参数(失败记为 `EUser`);`POp` 没有 `Arg`,参数在操作里 | 已改 |
| RULES.md 第 3 节 | `quiet` 定义成逐个 fiber 的条件,且允许失败的 fiber 已退役 | Rocq 的 `quiet` 是"没有生命周期规则可走";逐个 fiber 的条件是 `settled`,它要求 Inactive 的 fiber 未退役 | 已改:分列 `quiet` 与 `settled`,注明 `quiet_settled` |
| RULES.md 第 7 节注册表一行 | "以全部注册操作为 `G`……查询不在 `G` 内" | `reg_meet` 允许任意两个注册、任意两个查询、注册与不同名字的查询;只排除注册与同名查询。与同文件第 6′ 节矛盾 **[已验]** | 已改 |
| RULES.md 第 7 节监听器一行 | "全部服务假设成立;每个键上的回调多重集相同" | 只有合流档成立,恢复档只对不同回调成立(`listeners_not_revertible`);`listeners_confluence` 只比较两边都有绑定的键 | 已改 |
| RULES.md 6″.3 | "§4 的定理在论文自己的假设下成立" | `paper_confhyps` 还要良好性、`UniformInv`、`TokIrr`(下一句自己也这么说) | 已改 |
| RULES.md 6.6 第 3 层 | `perm_bij` | 引理名是 `perm_bij_blocks` | 已改 |

### 1.3 次要文件

**M1. `NoMigration.v`:夸大(已改)。**
- 文档:README Layout 与 Metatheory map("unloading leaves nothing to migrate")、EXTENSIONS.md:9、DESIGN.md 第 4 节、
  `NoMigration.v` 头注释,都说核心演算撤回 provision 时状态回到初始值,没有前提。
- 实际:`withdraw_initial_reachable` 要求 `Bounded`、完整提供、`WellBehaved`、**`UniformInv`**(逆与状态无关)、
  **`RevAfter`**(合流档的撤销独立)**[已验]**。
- 没有这些前提时结论是假的 **[已验]**:变量存储不满足 `UniformInv`。提供者提供 x=0,两个依赖者分别设 x:=1、x:=2,
  按插入顺序卸载;提供者走到 `UProv` 且 `held = false` 时,绑定里是 x=1,而 `inilog` 里是 0。
- 另外,节变量 `rank`、`Rb`、`Hrank`、`Hbnd`、`HTI`、`HCom` 没有用到,Rocq 已丢掉。
- 处理:README、EXTENSIONS、DESIGN 已加上前提。**提议**:头注释同样补上;考虑改在恢复档(`Revertible`、`Covers`)下证,
  `UniformInv` 可能强于需要(只看不同变量的变量存储大概也满足结论,**[推断]**)。

**其余次要文件的发现:**

| 位置 | 严重程度 | 文档说 | 实际 | 处理 |
|---|---|---|---|---|
| README `Tiers` 一行 | 夸大 | 变量存储"对任何关系都不合流" | `store_not_confluent` 只是 `~ ConfHyps VStore G`,原因是与 `G` 无关的 `UniformInv`;没有说执行不合流 | 已改 |
| README `Structured` 一行 | 夸大 | settled 状态下每个停在 Inactive 的 fiber 都有责任链 | `blame_chain` 只对 `Inactive None`(无失败),且要求 `ActiveBinds` | 已改 |
| README `Predict` 一行 | 夸大 | 由组件表在运行前预测最终 Active 集合 | `predict_static` 要求不 spawn、只含生命周期步、终态无失败,且读的是起始状态的组件 | 已改 |
| README `Derived` 一行 | 夸大 | 隔离保持所有组件级假设 | `scoped_ind` 要求基表上更强的 `CoPairAny`;`ProvCheck` 的判断不在 `scoped_*` 中 | 已改 |
| README 第 27 行 | 夸大 | 层"不能阻止基础函数运行" | 唯一的 claimer 可以(`comb_claim_unique`);同文件 Service coverage 一行说对了 | 已改 |
| `Bridge.v`:19–20,RULES 6″.2 | 轻微夸大 | `denote_witnessed`:单独运行再撤销一个组件,存储回到原样 | 这是抽象效应函数 `denote` 的性质;没有定理把 `lone_denote` 与 `L-Undo` 串成演算层面的"单独加载再单独卸载" | 提议:措辞改为"⟦P⟧ 带见证",或补 `lone_undo` |
| `Layer.v`:411–413 注释 | 文档不一致 | 未声明的层保持 `chain` 中的相对次序 | LAYERS.md:437 说这条未证,只做了随机测试 | 提议:注释标注"未证" |
| README Layer 一行 | 轻微夸大 | `cchain_respects`:不打破环时保留每条声明 | 还要求目标上的层无重复(`NoDup`) | 未改(LAYERS.md 已写明) |
| OPLIB.md 第 7 节 | 文档不一致 | 按值撤回的恢复待完成 | `TokenRefine.contrib_meet_recovery` 已给出(要求 provision 初始为空) | 已改 |
| `Registry.v`:136 注释 | 文档不一致 | "读别人的条目不撤销独立" | 注释下面的定理证的是 `x <> y` 时的独立性,否定结论在下一条 | 提议:移动注释 |
| `Listeners.v`:183 注释 | 轻微夸大 | "spawn_confluence 的其余部分同样成立" | `listeners_confluence` 只在两边都有绑定的键上给出排列 | 提议:改注释 |
| README Layout | 文档缺口 | — | 缺 `Services/Contrib.v`、`ContribConf.v`、`ContribOrder.v`、`TokenContrib.v`、`TokenRefine.v`、`Layer.v`、`Examples/CatalogSwitch.v` 的行;`Ext/Hygiene.v` 已补 | 部分已改 |

`TwoPhase.v` 正确,文档也准确,但值得知道它大体按构造成立:运行时就是演算加一个标记,commit 字面上就是 `L-Step` 或
`L-Divert`;运行时自身(prepare/drop 交错)的终止没有陈述。

次要文件里查过并认为没问题的:`Structured`(除 README 那一行)、`Predict` 头注释、`ProvCheck`(`provok_total`、
`checked_no_self_fail`、`summary_*_checked`)、`RecoveryDep`(`CoPairD` 去掉的恰是头注释说的那一对)、
`CatalogExtension`(`same_row`、`closed_row` 都用到,`CatalogSwitch` 给了具体实例)、`Runtime`、`Derived` 其余引理、
`Bridge` 其余定理、`Reversible`、`Observe`(`bus_no_commute` 不空真,且比文档说的还强)、`Waits`、`Compose`、
`Services/` 全部、`Examples/` 全部。文档中出现的每个 Rocq 名字都存在;文档没有引用 Rocq 行号,所以没有过期行号。

满足性:合流档服务假设在 `Registry`、`Listeners`、`FrozenContrib`、`Contrib` 上有具体实例;恢复档的 `Covers` 在
`TokenContrib` 的例子里有;组件义务显然可满足(空程序)。`Examples/Composed.v` 对 `prog` 是参数化的,不是全部前提的
具体实例;仓库里没有一对具体的、到达 quiet 且无失败的执行来实例化 `summary_confluence`。

## 2. 扩展

### 2.1 E2d:`Ext/Nested.v`

**N1. 前提矛盾,端到端定理空真。严重程度:错误。[已验]**

- 位置:`Nested.v:228–230`(`G`、`HG`)与 `Nested.v:1450`(`Hrank`)。
  ```
  Variable G : list C -> C.
  Hypothesis HG : forall l, length l <= Kb -> prog (G l) = mkComponent gdeps gprovs (gbody l) greacts.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  ```
- `G` 是 `list C` 上的全函数,所以 `C` 里有链 `G []`、`G [G []]`、`G [G [G []]]`……由 `HG`,`G [x]` 的 body 是
  `PSpawn x PDone`,所以 `Above (G [x]) x`,`Hrank` 要求 `rank (G [x]) < rank x`:秩沿这条链无限下降。
- 在临时文件中由 `HG`、`Hrank`、`1 <= Kb` 推出了 `False`,不用公理(`nested_hyps_inconsistent`)。`About` 显示
  `HG` 与 `Hrank` 都在 `nested_agree`、`nested_static`、`nested_complete`、`quiet_no_orphan`、`nested_reachable`
  的前提里。
- `Kb = 0` 时前提相容,但没有 group 步能走 **[推断]**:Adopt 要求 `length (l ++ [c]) <= 0`;Active 的 `G []` 累加器为空,
  没有可 Detach 的成员。此时这些定理只是复述 `dynamic_agree`/`static_assembly`。
- 不受影响:`detach_inv`、`adopt_inv`、`detach_invH`、`adopt_invH`、`retag_inv`、`pinvh_root`(只用 `HG`,而 `HG`
  单独可满足,例如让 `C` 有构造子 `G : list C -> C`)、`reconcile_perm`、`kept_sub`,以及 `Reconcile.v` 全部。
- 受影响的文档:README Layout 的 `Ext/Nested.v` 一行与 Metatheory map 最后一行、EXTENSIONS 2.6("任意深度"、合流、
  静态组装、对账发出即完成)、EXTENSIONS 第 6 节 E2d、ROUTES 第 3 节("深度不限")。EXTENSIONS 原文说 `HG` 只对
  `length l <= Kb` 要求"这样每个 body 都有界",只顾到了 `Bounded`,没有顾到秩的良基性,出问题的正是后者。
- 处理:上述文档都已加注"目前空真,见 N1"。
- **提议**(改定理):让 group 族成为部分的或分层的,使 spawn 图保持良基。例如
  - `HG : forall l, Adm l -> prog (G l) = ...`,`Adm` 在 `remn` 和追加可容许成员下封闭,Detach/Adopt/Up 要求新列表
    满足 `Adm`;
  - 或按深度索引 `G : nat -> list C -> C`,`G (S d) l` 的成员深度不超过 `d`,并给出深度上界。

  这样"任意深度"就变成"分层允许的深度",这是诚实的说法。然后在 `Ext/Examples.v` 中加一个 `Kb >= 1`、深度为 2 的
  具体实例,同时满足 `Hrank`、`Hbnd`。现在 `Nested.v` 在任何地方都没有实例,有一个就会发现这个问题。
- **修正 (2026-12-02)**:`HG : forall l, Adm l -> prog (G l) = ...`,可容许列表 `Adm` 由使用者给出;Detach、Adopt、`Up`
  都要求新列表可容许。`Ext/NestedEx.v` 给出一个 `Kb = 2`、深度 2 的实例 (`Adm l`:至多两个成员、深度至多 2;秩取
  `2 - depth`),所有假设都满足,并把一次真实执行代入 `nested_complete` (`ex_complete`)。文档里"任意深度"改为
  "深度由 `Adm` 限定"。
**N2. `greconcile` 每一步都用同一条 `anc`。严重程度:错误(定义)。[推断]**

- 位置:`Nested.v:1708–1723`(`rdets`、`radds`、`greconcile`),`Nested.v:1080–1086`(`up_step`)。
- `up_step` 要求父 fiber 的组件是 `G lp`(`lp` 取自 `anc`),然后把它改成 `G (upd_nth k (fcomp fx) lp)`。第一步之后
  父 fiber 已经是新组件;`G` 在长度不超过 `Kb` 的列表上是单射(`gbody` 单射),所以下一步的 `fcomp fp = G lp`
  不成立。生命周期步不改组件,中间也修不回来。
- 后果:即使修好 N1,嵌套 group(`anc <> []`)的对账只要发出两个以上的 group 输入,`nested_complete` 的 `GDRun`
  前提就不可能成立;它只对根 group 或一步的对账有意义。与 EXTENSIONS 2.6 表中"它上面的各层 group 的列表里也换成
  这个组件"、`Nested.v:1781` 的注释相矛盾。账本算术(`gupd`、`upd_nth_twice`)没问题,问题只是执行不存在。
- **提议**:每一步之后更新路径,`retag ((lp,k)::a) c = (upd_nth k c lp, k) :: retag a (G (upd_nth k c lp))`,对更新后的
  路径证明 `gcomps_greconcile`;在例子中加一个深度 2、两步的执行。
- **修正 (2026-12-02)**:`rdets`、`radds` 每发出一个 group 输入,就把路径换成 `retag anc (G 新列表)`;`lift_retag`
  说明根组件的算术不变,`gcomps_greconcile` 照旧成立。实例中内层 group 的对账发出 Detach、Adopt 两个输入,第二个带着
  第一个 retag 之后的路径,由计算执行到底 (`ex_script`、`ex_run`)。
**其余 E2d 发现:**

- `nested_reachable` 带着 `HK`、`Hrank`、`Total` 和全部服务假设,所以也落在 N1 的空真里;EXTENSIONS 把它和
  `detach_inv` 放在"不变式"一行,仿佛同样无条件。**提议**:移到假设块之前或 `Clear` 多余前提(前提偏强)。
- 查过没问题:Detach 确实从累加器中间删去成员的 `USpawn` 项,成员变成父指针 `None`、`disposed = true`、生命期不变
  的孤儿根,group 的组件变成 `G (remn j l)`;Adopt 像 `O-React` 一样在栈顶 spawn,要求 group 未退役、新组件无冲突;
  `Up` 确实爬到根,定义本身不限深度;`GDRun`/`GLedger` 一致;`nested_agree`、`nested_static`、`nested_complete`
  的措辞与文档一致,从头加载的一边是全称量化的 `DRun`(真实执行),不是"存在一个执行"的假设;终点是 `G (kept ++ N)`
  而不是 `G L`,文档明说了。

### 2.2 group 的对账:`Ext/Reconcile.v`

| 位置 | 严重程度 | 文档说 | 实际 | 处理 |
|---|---|---|---|---|
| `reconcile_fix`,EXTENSIONS 2.6、README | 文档遗漏 | 对同一个 `L` 再对账一次什么也不写(无条件) | 还要求 `L` 只含成员 **[已验]**;非成员不会被保留,每次都会重新插入 | 已改 |
| `group_scope`,EXTENSIONS 2.6 | 轻微夸大 | 随 group 停、随 group 回 | 只刻画终态(quiet、无失败)下谁 Active,没有时间上的"停""回";"group"实为"某个提供 `gk` 的 Active fiber",没有前提说只有 group 提供 `gk` | 已改(注明读法) |
| `member_within_group` | 轻微夸大 | 所有者是 group | 是"持有 `UProv gk` 的已安装所有者",同上 | 在 `group_scope` 的注里一并说明 |

查过没问题:`reconcile_outcome`(Rocq 丢掉了"只含成员"的节前提,所以"只要求 `L` 没有重复"是准确的)、
`reconcile_perm`、`kept_sub`、`reconcile_complete`(对任何以 `reconcile R L` 结尾的发出执行成立,不要求是 group
发出的;从头加载的一边是全称量化的真实执行;要求队列清空)。

### 2.3 编排者、Emit、监督者、ESR

**E1. 置换版合流的 π 不保证单射。严重程度:夸大(陈述弱于证明)。[已验]**

- 位置:`Orchestrator.v:145–149`(`dynamic_agree_perm`)、`:188–192`(`install_order`),`Emit.v:157–161`
  (`emit_agree`),`ExtSummary.v:111–116`(`osum_confluence`)。
- 结论都是 `exists π : nat -> nat, AgreeL Σ (slab rs1 ins1) (fun n => π (slab rs2 ins2 n)) γ1 γ2`,对 π 不作任何约束。
- `AgreeL` 要求每个 fiber 有唯一的规范名、两个方向都有对应,但**不**要求不同的 fiber 名字不同。用一个非单射的标号,
  `AgreeL` 可以把"一个组件 c 的根"与"两个组件 c 的根"关联起来(临时文件 `agreel_glues`)。所以单看陈述,它保证不了
  同一插件的副本数相同,而这正是 O3 与 `install_order` 要说的。
- 证明里已经有单射:`Permutation_nth_error_bis` 给出的 π 是单射(`Orchestrator.v:152`),只是没有导出。
  EXTENSIONS 2.3 正文也说"给出一个单射 π"。
- 处理:EXTENSIONS 2.3 与 4.3 已注明。**提议**:在结论里加上 `(forall x y, π x = π y -> x = y)`,或更好地加上
  `bInjective (length (scomps ins1)) π` 与 `forall p, nth_error (scomps ins2) p = nth_error (scomps ins1) (π p)`,
  再传到 `install_order`、`emit_agree`、`osum_confluence`。以 `slab` 标号的定理(`dynamic_agree`、`sup_agree`、
  `esr`、`esr_unique`)不受影响:它们的标号来自无重复列表上的 `pos`。
- **修正 (2026-12-02)**:`dynamic_agree_perm`、`install_order`、`emit_agree`、`osum_confluence` 以及
  `reconcile_complete` 的结论都改为 `exists π, (forall x y, π x = π y -> x = y) /\ AgreeL ...`;单射取自
  `Permutation_nth_error_bis`。

**E2. Emit:"O1、O4、O5 按构造成立"没有形式内容。严重程度:夸大。[已验](已改)**

- 文档:README `Ext/Emit.v` 一行、EXTENSIONS 2.5 与第 6 节 E2a、ROUTES 第 3 节。
- 实际:没有定理提到 O4 或 O5。唯一的内容是 `er_emit` 的旁条件(Active 且未退役);但 `er_write` 允许用户随时追加
  任意输入(`Emit.v:73–74`),任何 `er_emit` 步都可以换成若干 `er_write`(临时文件 `writes`)。所以去掉 Active 条件,
  可达的 `(γ, rs, h, p)` 不变,Emit 的全部定理照样成立。
- O4 的本意也没有得到:Active 的 fiber 每次激活都可以发出重启自己根的输入,形成循环;只有 O2 能排除它。
- 处理:文档已改为"语法性的,没有定理依赖它们"。

**E3. Emit 的 O2、O3。严重程度:夸大 / 文档不一致。(已改)**
- EXTENSIONS 原文说 O2 "现在是对 `emit` 的陈述",但 `Emit.v` 没有 O2 的定义,也没有 `ERun` 终止的定理;`emit_live`
  只说生命周期步终止,而且在队列非空的状态上也成立。
- O3:文档说"最终记录留下的存活组件"(记录 = 历史 + 队列),`emit_agree` 只假设历史 `SameOutcome h1 h2`,不约束队列;
  比较的两个"终态"可能还有能执行的输入待执行。对照:`reconcile_complete` 要求队列清空。
- **提议**:`emit_agree` 加上 `p1 = []`、`p2 = []`,或定义 `EmitFinite` 并证明 `ERun` 在去掉 `er_write` 后终止。

**E4. Emit:永远执行不了的输入永远堵住队列。严重程度:文档遗漏。[已验](已改)**
FIFO 没有跳过规则:dispose 已移除的根(`dis_gone`)、序号越界、`IRestart` 失败的根,都会永远停在队首,挡住后面
包括用户写入的所有输入。EXTENSIONS 原来只说"暂时执行不了的输入停在队首等待"。**提议**(可选):对 `olabel` 为
`None` 或目标已不存在的输入加一条丢弃规则。

**E5. 监督者。(已改)**
- EXTENSIONS 2.4 与 `Supervisor.v:3–5`:"看到根失败就发 `IReset` 或 `IRestart`"。核心的 `O-Restart` 只作用于
  Loading 或 Active 的 fiber,失败的根上永远不适用(`restart_failed` **[已验]**);失败只能用 `IReset` 重试。策略
  `pol` 是任意的,与失败无关。已改 EXTENSIONS 与 README。**提议**:同样改 `Supervisor.v` 头注释。
- README:"重试不改变结果"。`sup_agree` 比较的是两次都以无失败的 quiet 结束的执行,说的是"无失败的终态与重试次数、
  时机无关",不涉及没有重试而失败的执行;EXTENSIONS 的措辞是准确的。`sup_agree` 要求存活组件顺序相同,而编排者
  和 Emit 的结论允许任意顺序。`sup_rest_for_one` 是终态上的静态性质(`active_iff`),陈述中没有重启、`pol` 或预算。
  README 已改。

**E6. ESR。(已改)**
README:"最后一个输入之后,每种调度都终止,quiet 的终点 settled 并与静态组装一致"。实际上"一致"只在终点与静态组装
都无失败时成立,静态组装的存在是全称前提;`ESR.v` 头注释说清楚了,README 没有。终止的读法见 1.1 节。已改 README。
"不需要公平性"是对的。

**其余:**
- EXTENSIONS 2.2 表把 O4 列为"用于活性",但没有定理用到它;模型里自我重启循环是违反 O2 的一种。已改。
- `orch_recovery`、`emit_recovery` 的结论是"存在某个标签序列给出影子存储",没有说它就是这次执行自己的标签;而
  `summary_recovery` 对**每个**到达 γ 的 `shadow_run` 都成立。EXTENSIONS 说"影子存储由执行给出"。**提议**:陈述全称
  形式,另附存在性(前提偏弱的结论)。
- EXTENSIONS 3.2 说 agent 的编码"未单独写成 Rocq 例子",其实 `Ext/Examples.v` 的 `AgentEx` 就是。已改。
- EXTENSIONS 4.1、4.3 与 `ExtSummary.v:17` 说例子"说明这些假设能同时满足,定理不是空真"、汇总文件"检查它们拼得起来"。
  例子分别证明了有界与秩,仓库里没有把它们拼成 `IObligations`/`XObligations`/`XTotal` 的引理(审查时检查过能拼起来
  **[已验]**);恢复档与合流档的服务假设在这些例子上没有检查;编排者、Emit、监督者、ESR、`Nested.v` 都没有非平凡的例子。
  已改 EXTENSIONS。**提议**:把三条拼接引理加进 `Ext/Examples.v`。
- `Hygiene.v` 的 `hyg_confluence`、`hyg_static` 只给出"两边都有绑定的键上 `resolve` 相同",丢掉了 `AgreeL` 中
  "同一组键有绑定、所有者对应"。**提议**:把 `AgreeL` 也合取进结论。README Layout 原先缺 `Ext/Hygiene.v`,已补。

查过没问题:`erun_drun`;`emit_wf`/`emit_live`/`emit_recovery` 恰是 `orch_*` 复合 `erun_init`;`emit_agree` 的前提
列表;`orch_*` 与 `summary_*` 同形;`SameOutcome` 不是平凡的;`srun_drun`(预算按根计)、`install_order`、
`self_update`、`sup_static`、`esr_unique`、`drun_lrun`;交集生命期(`CoPair progN` 已覆盖所有处理器实例,
`ieffect_exact` 的前提只有 `Hwb`、`Hind`,`itermination`/`iquiet_settled` 由 `IInv` 守着,不空真);
`xvalue_moves`、`ivalue_moves`;`Hygiene` 的覆盖与服务假设证明;`Ext/Examples.v` 中计算出的执行。

### 2.4 可选依赖(E1a–E1f)

没有发现错误的定理。

**O1. 同一提供者的两个变体被当作两个组件。严重程度:前提偏强。[已验](文档已注明)**
- 位置:所有对 `Recovery.CoPair Σ prog'` 陈述服务假设的定理:`xstate_confluence`、`xspawn_confluence`、
  `xdynamic_*`、`xrecovery_*`,以及经 `Covers Σ prog' G` 的 `xsum_confluence`、`xsum_recovery`。
- `CoPair` 的豁免是 `c = c' -> provs (prog c) = []`。`prog'` 的组件是 `(c, S)`,所以同一个提供键的 `c` 的两个变体
  `(c, S1)`、`(c, S2)` 算两个组件,失去豁免。在 `Examples.OptEx` 上验证了 `CoPair ... tools (Register 7 1) (Register 7 0)`
  成立(取 B 的两个变体)。而两个变体永远不会同时存在(`provs` 与 `S` 无关,两个已安装 fiber 不提供同一个键)。
- 代价:变体之一登记自己的名字、另一个查询它,就不满足 `Covers prog' reg_meet`;核心在单个组件内接受这种写法。
- EXTENSIONS 1.5 原文说服务假设"对两个可能相遇的组件的任意变体"陈述,不准确。已注明。
- **提议**:扩展用一个豁免按基组件判断的 `CoPair`(`fst x = fst y -> xprovs (fst x) = []`),并检查核心引理只经
  提供者唯一性用到豁免。

**O2. "处理器也可以有可选依赖"对合流是空的。严重程度:夸大。(已改)**
`XLRun`、`XDRun` 都没有 `O-React` 步,`xp_core`、`pinv_stepB` 都假设 `ℓ <> OReact`,所以在这些合流定理覆盖的执行里
处理器从不运行。这与核心一致(合流不含 `O-React`)。真实的含义是:组件表可以给处理器可选依赖,秩的义务覆盖它,第
0–2 层与终止覆盖反应。被 spawn 的子组件带可选依赖确实被覆盖,没有前提排除它们。README、EXTENSIONS 1.5、ROUTES 已改。

**其余:**
- `xstep_conservative` 是逐状态的,要求 `Plain γ`,比较的是 `prog'` 下的核心步,而不是一张独立的核心表;没有引理说
  `NoOpt` 下可达状态都 `Plain`(大概成立,**[推断]**)。另外 `XDRun` 的插入是 `Input C'`,即使 `NoOpt` 也可以插入
  `(c, S)`、`S <> []`。README 与 `Optional.v` 头注释说得略多;EXTENSIONS 1.3 是准确的。**提议**:补 `plain_xreachable`
  与执行层面的推论。
- `ExtSummary` 与 `Summary` 不完全对称:`xsum_confluence` 假设存活基组件相同(推广了"输入相同");没有 `summary_static`
  的对应;第 3 层结论在 `norm γ` 上。已在 EXTENSIONS 4.3 注明。
- `xHK`、`xTotal` 对所有 `T : K -> bool` 量化,实际只出现 `S ⊆ xopt c` 的在场测试(前提偏强,很轻微)。
- `ProjEpisode.v:16`"`bse` 取恒等时就是核心"没有引理支持(非形式的说法,大概对)。
- `OptEx` 没有 spawn 和处理器,所以没有例子用到 E1f;它也没有检查服务假设或实例化合流定理。

查过没问题:`xstep_core`、`xstep_fresh`、`xwf_reachable`、`xquiet_settled(_reachable)`(`xquiet` 可满足,
`a_first_stuck`)、`XAbove`、`xtermination` 一族、`xrecovery_exact/from_init`(覆盖全部标签,含 `O-React`)、
`xcontrol_confluence`、`xstate_confluence`;E1f 的机制:`xp_rf` 确实允许未安装 fiber 在基组件不变时换组件,
`FillAt` 在 `OptSpawn` 内部由 `fill` 解除而不是由最终定理假设,TG 表的秩由基层的 `XSpawnProv` 重新证明(`above_TG`),
`final_agreeB` 丢掉的前提确实没用;`xspawn_confluence`、`xdynamic_*` 与核心对应定理同形、同前提(`prog'` 换 `prog`、
`xscomps` 换 `scomps`、结论在 `norm` 上,`norm` 只动未安装 fiber 的在场集);`reluctant_not_confluent` 与 README、
EXTENSIONS 一致;`xsum_*` 的打包与节前提一致。`xspawn_confluence`、`xstatic_assembly`、`nested_complete`、
`osum_confluence` 都 `Closed under the global context`,"合流定理不再用到函数外延性"属实。

## 3. 本次提交改了哪些文档

- `docs/RULES.md`:第 1 节 `Fail`/`Op` 的语法;第 3 节分列 `quiet` 与 `settled`;6″.3 补上额外的服务假设;
  第 3 层 `perm_bij_blocks`;第 7 节注册表与监听器两行。
- `README.md`:OptSpawn、Supervisor、Emit、Reconcile、Nested、ESR、Structured、NoMigration 各行;Metatheory map 中
  Derived、Predict、NoMigration、Supervisor、Reconcile、Nested 各行;Tiers 一行;第 27 行;补 `Ext/Hygiene.v` 一行与
  本文的链接。
- `docs/EXTENSIONS.md`:第 0 节 NoMigration 的前提;1.5 的 `CoPair` 与处理器;2.2 O4;2.3 π;2.4 监督者;2.5 队列、
  "按构造"、O2/O3;2.6 `reconcile_fix`、`group_scope`、E2d 的审查发现;3.2 `AgentEx`;4.1、4.3;第 6 节 E2a、E2d。
- `docs/ROUTES.md`:第 3 节 E2a、E1f、E2d 三条。
- `docs/DESIGN.md`:第 4 节 NoMigration 的前提。
- `docs/OPLIB.md`:按值撤回的恢复已有。

没有改 `theories/` 中的任何文件,包括头注释(`Nested.v`、`NoMigration.v`、`Supervisor.v`、`Layer.v`、`Registry.v`、
`Listeners.v`、`Bridge.v` 中的注释问题都列为提议)。

## 4. 没有审查的部分

`keys/theories`、`errors/theories`、`iris/`、`difftest/Extract*.v` 不在本次范围内,没有看。`docs/` 中其余文档
(PLUGIN-AUDIT、EMIT-AUDIT、PRIMITIVES、LAYERS 除个别交叉核对外、CONTRIB、EDSL、RESOURCE-EXACTNESS)只在交叉引用
处核对,没有通读。证明体本身没有逐行读;判断依据是陈述、定义与 `About` 给出的前提。
