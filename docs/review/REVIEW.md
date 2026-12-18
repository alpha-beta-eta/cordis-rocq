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
| O1 | 可选依赖的服务假设 | 前提偏强 | 同一提供者的两个变体被当作两个可能相遇的组件 | 已改:`CoPair` 豁免提供集合相交的一对(第 6 节) |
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

**O1. 同一提供者的两个变体被当作两个组件。严重程度:前提偏强。[已验](已改,见第 6 节)**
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

`keys/theories`、`errors/theories` 在第二轮审查了,见第 5 节。`iris/`、`difftest/Extract*.v` 不在范围内,没有看。`docs/` 中其余文档
(PLUGIN-AUDIT、EMIT-AUDIT、PRIMITIVES、LAYERS 除个别交叉核对外、CONTRIB、EDSL、RESOURCE-EXACTNESS)只在交叉引用
处核对,没有通读。证明体本身没有逐行读;判断依据是陈述、定义与 `About` 给出的前提。

## 5. 第二轮:`errors/` 与 `keys/`

2026-12-02,针对提交 `5c64341`,方法同上。两个目录都先对当前核心重新构建(本地的 `.vo` 已经过期,`build.sh` 重跑后全部通过)。
下文的临时证明都不在仓库里;本节只记录发现,**没有改任何文档或定理**,处理都列为提议。

### 5.1 总结

| 编号 | 位置 | 严重程度 | 一句话 |
|---|---|---|---|
| — | errors 的失败合流 | 无问题 | 前提不矛盾、不空真:构造了 fiber 确实失败、全部前提成立的实例 **[已验]** |
| — | keys 的 `kdynamic_confluence` | 无问题 | 对 `Examples.v` 的表证明了全部前提,代入一对调度不同、有并列与优先级、有私有键的真实执行 **[已验]** |
| K1 | keys `HRI`、`HCom` | 前提偏强(已改,见第 6 节);DESIGN 2.3/2.4 夸大 | 相遇关系按名字、对全部 `XC` 记录计,私有键上的操作也算相遇,有程序满足核心版却不满足 keys 版 **[已验]** |
| K2 | keys `kSub` + `Hrank` | 前提偏强(未写明) | 导出者与它的 Global 消费者不能有公共祖先:插件包内部不能用子插件导出的服务 **[已验]** |
| K3 | keys `KAbove` | 前提偏强(已改,见第 10 节);README 夸大 | 秩按原始名字算,两个分支各有同名私有提供者的程序被进展与合流排除;词法证书只救了改名表的终止 **[已验]** |
| F1 | errors 失败合流 | 夸大(已改,见第 9 节) | DESIGN 说一致"包括失败的标记与视图",定理只比较是否失败 |
| F5 | `Queue.v`、ROUTES、errors/README | 文档不一致 | "#358 排队后只有一种结局"只有一条执行;穷举确认在该前缀后确实只有一种结局 **[已验]** |
| F6 | errors 合流定理 | 文档不一致 | "从可达状态出发"要求前缀无 `O-React`,`vspawn_confluence` 还要 `SLInv vs0`(与核心相同,不可卸下) |
| 其他 | 见下 | 夸大 / 文档不一致 | 十余处较小的问题 |

两个目录的主定理都 `Closed under the global context`(errors 38 条;keys 除下面 K4 所列外)。文档中出现的 Rocq 名字都存在。

### 5.2 `errors/`

**失败合流不空真 [已验]。** 这是最要紧的检查:`HNoRej`(相遇的操作不互相拒绝)与 spawn 的义务 B 会不会逼出"没有失败"。不会。

- 实例 A(`vconfluence_failures`):服务状态是 bool,唯一的操作只读;提供者 `PProvide 0 true PDone`,依赖者
  `POp 0 tt (fun o => if o then PFail else PDone)`。十四条前提逐条证明,结论推出依赖者在**每一个**到达 quiet 的调度中失败。
- 实例 B(`vspawn_confluence`):父组件提供键后 spawn 一个 body 为 `PFail`、也提供键的子组件;义务 B 的五条和 `SLInv` 都证明了,
  子 fiber 停在 `Inactive (Some EUser)`。`DynamicF` 的前提与 `SpawnConfF` 相同,因此同样不空真 **[推断]**。
- 说明:仓库现有的服务里,登记表违反 `HNoRej`,贡献模型从不拒绝。所以失败合流实际覆盖的是"程序按读到的值失败"与 Async 的外部拒绝;
  仓库里原先没有失败合流的具体实例。**处理**:两个实例已加进 `errors/theories/FailExamples.v`(见第 7 节)。

**F1. 失败的标记与视图没有比较。夸大。**
DESIGN 第 3 节的目标定理说一致"包括哪些 fiber 失败、带什么标记、在什么视图下失败";`Classify.Failed`(`Classify.v:114`)只是
`exists f e, ... Inactive (Some e)`,`SpawnConfF.failedb` 只是 bool,结论里没有 ξ 和 `fview`。标记大概能由 `load_fail_ideal`
与 AsyncKind 推出 **[推断]**,但没有陈述。**提议**:改文档为"失败与否相同",或在 `AgreeL` 里加"错误标记相同"。

**F5. #358 "只有一种结局"。文档不一致。[已验]**
errors/README:32、DESIGN:291、ROUTES:83 说 `Queue.v` 证明了排队后只有一种结局(`q358_queued`)。`q358_queued` 只说队列长度为 1,
`q358_obs` 是一条手写调度的结果,Queue 没有关于全部调度的定理。从 `q_requested` 出发穷举全部 `QAdmit` 与生命周期标签(深度 20),
只有一个叶子,就是 `q358_obs` 的观察值,所以结论对这个前缀成立;前缀本身是固定的一种交错。ROUTES 打算把这个结论附到上游 issue,
措辞应准确。**提议**:改引 `q358_blocked`、`q358_obs`,写明"在给定前缀之后穷举只有一条路径",并把穷举作为 `Example` 放进 `Queue.v`。

**F6. "从可达状态出发"的未写明限制。前提偏强。**
`FailConf.v:396`、`StateConfF.v:469`、`SpawnConfF.v:1197` 的前缀都要求 `NoReact ls0`;这与核心一致(见 O2),但 errors 的文档写的是
"从可达状态出发"。`vspawn_confluence` 还要 `SLInv (vcore vs0)`。(更正:审查时以为它沿执行保持、可以卸下;实际上
`O-Dispose` 不限于根,处置一个 spawn 出的子 fiber 就破坏它,`DynamicF.drunv_inv` 能保持它是因为编排只处置根。它与核心
`spawn_confluence` 的前提相同,不是多余的。)**处理**:见第 6 节。

**其余:**

| 编号 | 位置 | 严重程度 | 文档说 | 实际 | 提议 |
|---|---|---|---|---|---|
| F2 | `Async.v:9–19`、DESIGN 5.2 | 轻微夸大 | 每条定理对扩展程序原样成立,唯一的工作是把义务写在扩展程序上 | 只提升了有界、Total、秩;失败合流的 `HProv`、`HKidOnce`、`HNoRej`、`HRI`、`HCom` 没有提升,后三条随世界变化 | 改措辞,或补 `HProv` 的提升 |
| F3 | `AsyncKind.v:20`、DESIGN 5.2 | 轻微夸大 | 失败种类在相同输入的每次运行中相同 | 只有 `kind_ext`(种类只看 ρ 在依赖上的取值);两次运行 ρ 相同只在 `failed_same` 的证明内部 | 导出该引理,或改措辞 |
| F4 | `Resource.v:16`、DESIGN 5.3 | 文档不一致 | 安全、进展、终止、恢复精确性照核心成立 | 只陈述了安全(`rrun_core`、`rwf_reachable`) | 补 `rtermination`、`rprogress` 两行,或改为"可经 `rrun_core` 套用" |
| F7 | DESIGN:222 | 文档不一致(无害) | 相遇的操作"不返回 None" | `HNoRej`(`FailCrux.v:181`)更弱;DESIGN 第 1 节的说法是对的 | 照第 1 节改 |
| F8 | DESIGN 第 6、9 节 | 文档不一致 | — | `CoreLiveTokenFrame.v`、`ResourceExactness.v` 在构建里且能编译,表里没列;说明在 `errors/RESOURCE-EXACTNESS.md`,与 DESIGN 0.3"文档只放在本目录"冲突 | 补表;移动文档或改 0.3 |

查过没问题:`Superseded` 的精化方向(每个 `sstep` 是同标签或以 `LDivert` 代 `LStep` 的核心步,quiet 相同);`ViewFail`
(`VClear` 就是 `O-Reset`);`VTermination` 的 `TInv` 守卫读法同 1.1;`Classify`;`FailConf`、`StateConfF`;`SpawnConfF`、
`DynamicF` 的 `AgreeL`(标号来自 `pos`,E1 不适用);`Admit`;`Queue` 的 `qrun_core`、`qquiet_empty`;`Resource` 的
`rinv_reachable`、`all_unloaded`;`ResourceExactness`;`AsyncKind` 的"恰好一种";`OptionalViewFail`(README 明说组合的终止与
合流需要独立证明;Examples 的"可达"其实是 `xrun` 可达的核心状态配上手给的 `fview`,轻微)。

### 5.3 `keys/`

**全部前提可同时成立 [已验]。** 对 `Examples.v` 的 `xprogEx` 与登记表证明了 `kdynamic_confluence` 的全部前提(`Kb = 2`,秩取 0–2,
`Rb = 2`),输入 `[IIns 0; IIns 1; IIns 3; IIns 2; IIns 4]` 用两种交错执行:一边先加载两个优先级 10 并列的导出者,消费者在并列期间
等待,再插入优先级 20 的导出者;另一边先加载优先级 20 的导出者和消费者。两边 quiet、无失败,fiber 名字不同,终态都选中同一导出者,
插件的私有键上有子 fiber 的注册。HRI/HCom 能成立,是因为表里的操作都是同一个 `Register`(见 K1)。

**K1. HRI/HCom 的相遇关系不认卫生。前提偏强;DESIGN 夸大。[已验]**
- 位置:`ScopedSpawn.v:103–107`、`ScopedDynamic.v:77–81`,都以核心的 `CoPair Σ prog' k a b` 为前提。
- 文档:DESIGN:152"两个 fiber 的私有键上的操作不会相遇",DESIGN:160"相遇缩小到解析到同一个导出键的依赖者之间"。
- 实际:`CoPair` 的 `c`、`c'` 取遍全部 `XC` 记录,`env`、`sel`、`tick` 都任意,所以两个只差 `tick` 的记录就是"两个组件",核心
  "同一提供者自身不相遇"的豁免失效;任意 `env`/`sel` 又能把依赖指到任意作用域。这与 O1 同源,但更强:任何名字上任何两个操作
  (包括一个操作和它自己)都要满足 HRI/HCom,尽管 `provide_self` 已经证明私有键只有自己碰得到。
- 证据:一个组件私有地提供名字 1,先 `Register 7 42` 再 `Lookup 7`。keys 的 HRI 不成立(`hri_fails`);同一程序作为一个组件的
  核心表,`CoPair` 为空,核心的 HRI 平凡成立。
- **提议**:在 keys 自己的相遇关系上陈述 HRI/HCom,例如豁免改为 `scope c = scope c' -> provs (prog' c) = []`(由 `si_uniq`),
  并且只让经 Local 依赖指向某提供者作用域的记录与它相遇;或改为对可达状态中的记录量化。在此之前 DESIGN 2.3/2.4 应写"假设仍按
  名字计相遇"。

**K2. `kSub` 加 `Hrank`:同一棵树里不能共享导出的服务。前提偏强(未写明)。[已验]**
- 位置:`kSub`(`ScopedDynamic.v:67` 等四处)与 `Hrank`,`KAbove` 定义在 `ScopedTerm.v:315`。
- 设 p spawn e 与 u,e 导出 y,u 以 Global 依赖 y。由 `kSub`,y 也在 p 的 `globals` 里,于是 `KAbove e p`;又 `KSpawns p e`,得
  `rank p < rank e < rank p`(`no_sibling_export`)。沿 `kSub` 往上推:导出者与它这个名字的 Global 消费者不能有公共祖先,子 fiber
  导出的服务只能给别的根树用。原因是子 fiber 继承父 fiber 的选择,父 fiber 必须在导出者出现之前就选好。
- 文档:README:52"unless exported"读作"导出后谁都能用";DESIGN:297"导出者可以是子 fiber"。
- **提议**:DESIGN 第 6 节写明这条限制;它与 Cordis 中"一个插件包加载服务插件和使用它的插件"的写法不同,应列为已知差异。

**K3. 按名字的秩。前提偏强;README 夸大。[已验]**
`ScopedLexicalExamples.unqualified_rank_is_impossible` 已经证明:两个分支各有同名私有提供者时,不存在满足 `KAbove` 的秩。所以对
这样的程序,`kquiet_settled`、`kcontrol_confluence`、`kspawn_confluence`、`kdynamic_*` 都不适用;DESIGN:94 只就终止承认了这个近似。
`contextual_clones_terminate` 的结论讲的是改名后那张克隆表的执行,没有回到源表的模拟,而 keys/README:15 说词法证书"导出既有的
`KAbove` 和终止结论"。另外,同一组件既依赖 `Local y` 又私有地提供 y("包装后再遮蔽")会得到 `KAbove c c`,`Hrank` 不可满足
**[推断]**;纯遮蔽不受影响。**提议**:README 的 ScopedTerm、ScopedProgress、ScopedConf/Spawn/Dynamic 几行注明秩按名字算;词法
证书一行改为"改名表的终止"。

**其余:**

| 编号 | 位置 | 严重程度 | 文档说 | 实际 | 提议 |
|---|---|---|---|---|---|
| K4 | README:55 | 文档不一致 | 函数外延性只被保守性用到 | 还有 `ka_tables`、`ka_stable`(两张表相等,不是保守性) **[已验]** | 改为"保守性与组合时的表相等" |
| K5 | keys/DESIGN:161 | 文档不一致 | 新增的静态义务只有"私有依赖有祖先提供" | 没有这条假设(缺祖先时 Local 依赖永远不可见,安全地等待);实际新增的是 `kSub` 与按名字的 `KAbove` | 改写 |
| K6 | `Scoped.v:370` `kstep_core` | 轻微夸大 | 选择变了即核心的 `O-Restart` | 第三个析取项是 `exists n, step γ (ORestart n) = Some γ'`,没把 n 与 `ℓ = LDivert n \/ LLeave n` 联系起来 | 结论加上这条 |
| K7 | `kostep_conservative`、`kistep_conservative`;DESIGN:414 | 轻微夸大 | `Resolved` 即 `kSub` | 两条都是单步、带状态前提 `Unchosen γ`/`Resolved γ`,没有保持引理 | 补保持引理,或删"即 kSub" |
| K8 | README:58 | 文档遗漏 | 保守性前提是全部导出、无私有依赖 | `sim`、`sim_fwd`、`back_run`、`fwd_run` 还要求 `kSub` **[已验]** | 补上 |

查过没问题:`select` 取唯一最高优先级、并列与无候选都是 `None`;Local 依赖只看到祖先的 `xprivs`,Global 只选到导出者;
`select_perm`;"冲突是值"由 `tied` 的一致性陈述;`insert_enabled`、`spawn_ok`、`react_enabled`、`provide_self`;
`ktermination_reachable` 从可达状态出发;`ksettled` 的四种情形;`kcontrol_confluence`;`kspawn_confluence` 用恒等标号,
`kdynamic_agree` 的从头加载一边是全称量化的真实执行,没有 E1 那种弱化;保守性的 `excluded` 恰是三处例外;`ka_tables`、`ka_step`。

### 5.4 对 cordis-lint 的影响

cordis-lint 的证明引用 `CordisErr` 的 `ViewFail`、`Superseded`、`Resource`、`Queue`、`Async`、`SpawnConfF`、`DynamicF` 等与
`CordisKeys`。上面没有让这些定理空真或错误的发现;K1–K3 是前提偏强,lint 用到这些定理时继承同样的限制。

## 6. 修正前提偏强的几处(2026-12-02)

本节处理第 2、5 节中严重程度为"前提偏强"的发现。

### 6.1 `CoPair`:豁免提供集合相交的一对(修正 K1、O1)

- **改动**(`Recovery.v`):原先 `CoPair k a b := exists c c', OpAt k a (cbody c) /\ OpAt k b (cbody c') /\ (c = c' -> provs c = [])`,
  只豁免"同一个组件"。现在第三个合取项是 `forall k', In k' (provs c) -> ~ In k' (provs c')`:提供集合不相交。
- **为什么是对的**:核心证明里 `CoPair` 都由状态良好时两个不同 fiber 的操作引入(`copair_wf`,`RecoveryDep` 的
  `not_both_copaird` 同理);那里由 `wf_disjoint` 得到的恰好是两者的提供集合不相交,原先的定义只用了它的一个特例。新关系是旧关系的子集(`copair_exempt`),所以每条以服务假设为前提
  的定理(合流档的 `HRI`、`HCom`、`HNoRej`,恢复档的 `Covers`、`Hind`)前提都变弱,结论不变。
- **效果**:
  - O1:可选依赖的表 `prog'` 中,同一提供者的两个变体 `(c, S1)`、`(c, S2)` 提供同样的键,不再算相遇。
  - K1:keys 的 `prog'` 中,两条作用域相同、都提供名字的记录(同一 fiber 先后的两条)不再相遇;私有键上提供者不与自己相遇。
    第 5 节 K1 的反例(私有地提供名字 1,先注册再查询)现在一对相遇的操作也没有,`HRI`、`HCom` 平凡成立 **[已验]**。
  - 仍然按名字计的部分:keys 中任何以 `Local y` 依赖的组件都算可能读到任何作用域上的私有键 `y`(记录的 `env` 任意),见
    keys/DESIGN.md 2.5。要去掉它,需要只对可实现的记录量化,见 6.3。
- **改到的证明**:`Recovery.v`(定义、`CoPair_sym`、`copair_wf`,新增 `disjoint_overlaps`、`copair_exempt`、`copair_noprov`)、
  `RecoveryDep.v`(`CoPairD` 同样改,`not_both_copaird`)、`Ext/Hygiene.v`(两处经 `copair_exempt` 取旧形式)。核心、
  `errors/`、`keys/` 全部重新构建通过。
- **对 cordis-lint**:它钉住的旧版本不受影响;升级 submodule 后,它的证明中按旧形式拆 `CoPair` 的地方要改用 `copair_exempt`,
  构造 `CoPair` 的地方要给出不相交。陈述只会变弱。

### 6.2 只需写明的几处

- **F6**(errors):`NoReact` 与核心一致(合流不含 `O-React`);`SLInv` 与核心 `spawn_confluence` 的前提相同,处置子 fiber 会破坏它。
  两者都不是多余的。errors/DESIGN.md 第 2 层与 `vspawn_confluence` 一条已写明。
- **K2**(keys):"导出者与它的 Global 消费者不能有公共祖先"大概不是证明上的限制:若 p 以 `Global y` 依赖、又 spawn 一个导出 y
  且优先级更高的 e,e 一旦 Active,p 的选择就过时,p 重新加载撤掉 e,选择又回到原来的导出者,如此往复;秩排除的正是这种
  执行 **[推断]**。keys/DESIGN.md 2.5 与 README 已写明这条限制及其对 Cordis 写法的影响。

### 6.3 没有修的

- **K3**(keys,按名字的秩)。`KAbove` 来自核心对 `prog'` 的秩义务,而核心的义务对全部组件量化;`prog'` 的组件包括 `env`、`sel`
  任意的记录,所以秩只能按名字算:两个分支的同名私有提供者,在任意 `env` 下都可能互为提供者与依赖者。要改成按作用域的秩,
  需要核心的秩义务只对可实现的组件成立(或者让 `prog'` 把不可实现的记录变成空组件,而"可实现"要能判定,`env` 由祖先组件
  决定,作用域里没有记下祖先的组件),再沿可达状态带着这个性质。这是 keys 的设计改动,不是局部修正;词法证书
  (`ScopedLexicalRank.v`)是另一条路,还差回到源表的模拟。已在 keys/README 与 DESIGN 2.5 写明。后来走了词法证书这条路,
  补上了模拟,见第 10 节。
- 第 2 节的几处较小的前提偏强(`nested_reachable` 带着多余的前提、`xHK`/`xTotal` 对所有 `T` 量化、`NoMigration` 的
  `UniformInv` 可能强于需要)本次没有动。

## 7. 第二轮提议的落实(2026-12-03)

### 7.1 实例进了仓库

审查中构造的实例原先只在临时目录,现在随构建检查,都 `Closed under the global context`:

- `errors/theories/FailExamples.v`:`ReadFail.read_fails_every_schedule`(依赖者在每个到达 quiet 的调度中失败,
  经 `vconfluence_failures`)、`SpawnFail.spawn_fail_agree`(spawn 出的子组件失败,每个 quiet 调度都与算出的一致,
  经 `vspawn_confluence`)。
- `errors/theories/Queue.v`:`q358_one_outcome`,即 F5 的穷举。
- `keys/theories/ExamplesConf.v`:`kdynamic_confluence` 在 `Examples.v` 的表上的全部前提与两次真实执行(`e2e`);
  `PrivateSelf.no_copair`(第 6 节 K1 修正之后,私有地提供名字的组件不与自己相遇)。

### 7.2 文档与注释

| 编号 | 处理 |
|---|---|
| F1 | errors/DESIGN 第 3 节目标定理后加注:证出来的只比较哪些 fiber 失败;第 6 节表同样注明。定理后来补上,见第 9 节 |
| F2 | `Async.v` 头注释、errors/DESIGN 5.2:列出已提升的义务,注明失败合流的 `HProv`、`HKidOnce`、`HNoRej`、`HRI`、`HCom` 要对展开后的表逐个世界验证 |
| F3 | `AsyncKind.v` 头注释、errors/DESIGN 5.2:"每次运行中相同"改为注明它没有导出成定理 |
| F4 | `Resource.v` 头注释、errors/DESIGN 5.3 与第 6 节表:只陈述了安全性,其余可经 `rrun_core` 套用 |
| F5 | 有了 `q358_one_outcome`;errors/README、DESIGN 5.1、ROUTES 改引它,并写明之前的步骤是固定的一种交错 |
| F6 | 第 6 节已处理 |
| F7 | errors/DESIGN 第 3 节的义务改为 `HNoRej` 的实际形式 |
| F8 | errors/DESIGN 第 9 节表补 `CoreLiveTokenFrame.v`、`ResourceExactness.v`、`FailExamples.v`;0.3 注明 `errors/RESOURCE-EXACTNESS.md` 是例外 |
| K4、K8 | 第 6 节时已改 README |
| K5 | keys/DESIGN 2.4 注明那是计划,实际见 2.5 |
| K6 | keys/DESIGN 定理表注明 `O-Restart` 一支没有写出是哪个 fiber。定理未改(改它要动六处 `destruct`,收益小) |
| K7 | keys/DESIGN 定理表注明 `kistep_conservative`、`kostep_conservative` 是单步结论,状态前提 `Resolved γ`、`Unchosen γ` 没有保持引理 |

仍未处理:K3(第 6.3 节;后来见第 10 节)、F1 的定理形式(把错误标记加进 `AgreeL`;后来见第 9 节)、第 1、2 节中列为提议而未改的几处(`Acc LStepRel`
的读法、`emit_agree` 不要求队列清空、`orch_recovery` 的存在形式、`Hygiene` 丢掉 `AgreeL` 等;后来见第 8 节)。

## 8. 第一轮偏弱的陈述(2026-12-03)

- **`Acc LStepRel` 的读法(1.1、E6)。** 新增 `Termination.NoInfiniteRun γ`:不存在从 γ 出发的无限生命周期步序列,不带
  不变式,在任何状态上都是字面意思;`tinv_reachable`、`no_infinite_run_reachable` 从可达性得到它。可选依赖与交集生命期
  各有对应的 `XNoInfiniteRun`(`xtinv_reachable`、`xno_infinite_run_reachable`)与 `INoInfiniteRun`(`ino_infinite_run`、
  `ino_infinite_run_reachable`)。汇总定理的终止部分都改用它:`summary_live`、`orch_live`、`emit_live`、`sup_live`、`esr`、
  `rt_live`、`xsum_live`、`isum_live`。`Acc` 形式的 `termination`、`termination_reachable` 等保留,供证明使用。
- **恢复的存在形式(2.3)。** `orch_recovery`、`emit_recovery`,以及同样形式的 `TwoPhase.rt_recovery`,结论改为两部分:
  影子执行存在;**每个**到达 γ 的影子执行都与 γ 一致(与 `summary_recovery` 同形)。
- **`Hygiene` 丢掉 `AgreeL`(2.3)。** `hyg_confluence`、`hyg_static` 的结论加上 `AgreeL`(同一组键有绑定、所有者对应),
  再加原来的 `resolve` 相同。
- **`emit_agree` 不要求队列清空(E3):没有改,它并不偏弱。** 定理只假设两边历史 `SameOutcome`,对队列不加约束,得出
  两个 quiet 终态一致;加上 `p1 = []`、`p2 = []` 只会让它更窄。原来的问题在文档把它读成"最终记录(历史加队列)相同",
  那已在 E3 改过。

全部无公理;核心、`errors/`、`keys/` 重新构建通过。

## 9. F1:失败的标记与视图(2026-12-03)

**标记由理想轨迹决定。** `IdealFail.FailMark` 给每个理想失败点一个标记:`PFail` 是 `EUser`,键解析不到是 `EUnresolved`,
操作被拒是 `EOp`;`EConflict` 不是理想失败点,由 `HProv` 与义务 B 排除。`IdealFailsAs c ρ e` 是带标记的理想失败。
一条理想轨迹只有一个失败点(`fail_unique`,与 AsyncKind 的 `efail_unique` 同法),所以标记只取决于组件与 ρ
(`ideal_mark_det`),也只取决于 ρ 在依赖上的取值(`ideal_fails_as_ext`)。

**实际的标记就是理想的标记。** `op_fail_ideal`、`load_fail_ideal` 的结论改为带标记:加载一步以标记 z 失败,则以 z
理想失败。`FailInv` 的两项随之带上标记,`finv_step` 的证明只改了保持引理的形式。新增 `quiet_failed_mark`:quiet 时
失败 fiber 的 `fview` 就是当前 target,它在下面以所带的标记理想失败;`quiet_failed_ideal` 保留,由它推出。

**结论。**

- 不含 spawn:`FailConf.failed_agree` 给出失败的 fiber 相同,两边都失败的 fiber 标记相同,且两个 `fview` 在依赖上解析到
  相同的初始状态(`rho γ1 w1 k = rho γ2 w2 k`)。视图里的 pid 随调度不同,字面相等不成立,这是"相同视图"在重命名意义下
  的形式。`failed_same` 改为它的推论;`vconfluence_failures` 的第一项改为这两部分的合取。
- 含 spawn 与编排交错:`SpawnConfF.failmark`(失败时为 `Some e`,否则 `None`)取代 `AgreeL`、`Corresp`、`corr_pair` 中的
  `failedb`;`failmark_failedb` 推回原来的形式。`vspawn_confluence`、`vdynamic_agree`、`vdynamic_confluence`、
  `vstatic_assembly` 的结论因此包含标记相同。`AgreeL` 不比较视图:spawn 出的 fiber 的视图要沿规范名对应,
  没有做。

**顺带:F3。** `failed_agree` 导出了两次运行中失败 fiber 的 ρ 在依赖上相同(不含 spawn),配合 `kind_ext` 即得失败种类
相同;`AsyncKind.v` 头注释与 errors/DESIGN 5.2 已改。这一步没有单独陈述成定理。

**对 cordis-lint 的影响。** `AgreeL` 仍是九项,只是第五、六项里 `failedb` 换成 `failmark`;lint 的
`managed_host_observation` 只取第九项,按原样解构仍能通过。lint 没有用到 `failedb`、`FailInv`、`FailChar`、
`vconfluence_failures`、`failed_same`。lint 钉住的子模块不变,更新时无需改动(未在 lint 中实际构建验证)。

全部无公理;`errors/` 重新构建通过(核心、`keys/` 未改)。

## 10. K3:词法秩回到源表(2026-12-03)

**走的路。** 第 6.3 节列了两条路:让核心的秩义务只对可实现的组件成立,或者补词法克隆表到源表的模拟。这里补的是模拟,
核心与已有的 keys 定理都没有改。

**模拟(`keys/theories/ScopedLexicalSim.v`)。** 源表的状态 γ 与克隆表(`rekey_table`)的状态 δ 之间的关系 `R`:

- fiber 在同样的名字下一一对应;源记录是克隆记录的像 `psi x`(基组件取 `source`,名字取 `original_name`);生命周期对应,
  `Loading` 的程序是源子程序与它的改名各自的提升。
- 克隆表的键 `(s, n')` 是规范的(`KeyOK`),指作用域为 s 的 fiber(若有)给 `original_name n'` 起的名字就是 n'。绑定对应
  只在规范键上要求,与 fiber 无关(`r_bind1`、`r_bind2`)。

扩展规则比较的键在可达状态中都是规范的:视图里的键有绑定(`wf_view`),自己作用域上的键由作用域唯一得到,新选的依赖指向在场
的导出者。`sim_kstep`:从 `R` 相关、两边都满足 `WF` 与 `SI` 的状态出发,两边的扩展步同时失败或同时成功,并到达同样相关的状态。
由此有 `sim_reachable`、`sim_kdrun`(带编排的执行),quiet、settled、无失败、终态的 `norm` 与 `AgreeL` 都沿 `R` 对应。

**回到源表的结论。** 前提:秩在 `LexicalAbove` 上递增且有界,每个克隆的祖先是合法上下文(`ContextOf`),`kSub`;合流另要
程序长度有界、提供完备与服务假设,其中 `HRI`、`HCom` 对克隆表的 `prog'` 陈述(同名的私有提供在那里是不同的键)。

| 定理 | 结论 |
|---|---|
| `lexical_quiet_settled` | 源表可达且 quiet 的状态 settled |
| `lexical_termination`、`lexical_no_infinite_run` | 从源表的可达状态出发,生命周期步单独不能无限进行(源表的 `KLStepRel` 上 `Acc`;不存在无限序列) |
| `lexical_dynamic_agree` | 源表上两次编排交错的执行,存活组件次序相同、都 quiet 且无失败,则终态 `norm` 上 `AgreeL`,`select`、`tied` 相同 |
| `lexical_dynamic_confluence`、`lexical_static_assembly` | 同一输入的两次执行;与从头加载的执行比较 |

**实例(`keys/theories/ScopedLexicalSimExamples.v`)。** `ScopedLexicalExamples` 中两个分支的表:组件 2 私有地提供 1、读祖先 0
的 0;组件 3 私有地提供 0、读祖先 1 的 1。按名秩不存在(`unqualified_rank_is_impossible`)。克隆取 `Root c`(顶层插入的每个组件)、
`Left`(0 之下的 2)、`Right`(1 之下的 3),`roots` 取全体,秩取 `branch_rank`。全部前提都证了:没有导出名,`LexicalAbove` 只沿
spawn;没有全局依赖,`kSub` 平凡;表里没有操作,`HRI`、`HCom` 空真。`two_branch_progress`、`two_branch_termination`、`two_branch_confluence` 是
`Closed under the global context`。

**终止。** 源表的一个生命周期步对应克隆表的一个生命周期步(`lifecycle_map`),克隆表的 `Acc` 沿 `R` 回到源表(`acc_back`),
不需要 `kSub`。

**没有做的。** 不含编排的
`kcontrol_confluence`、`kspawn_confluence` 没有单独转回源表(后来补上,见第 12 节)。实例的表没有操作,`HRI`、`HCom` 在有操作的表上要另证。

**对 cordis-lint 的影响。** 只新增了两个文件,已有定理的陈述都没变,lint 引用的 `ScopedLexicalRank` 等不受影响。lint 的
`RealmRankBoundary.v` 用一张手工拆名的表 `lexical_split` 恢复秩;现在可以改为直接对源表引用 `lexical_quiet_settled`、
`lexical_dynamic_agree`(未在 lint 中实际改动或构建)。

全部无公理;核心、`errors/`、`keys/` 重新构建通过。

## 11. 词法模拟的易用性与陈述(2026-12-03)

第 10 节的模拟要使用者自己写出克隆结构(`Clone`、`source`、`ancestry`、`child`、`slot`、`root`、五个等式、每个克隆的合法上下文),
`ScopedLexicalSimExamples` 是对两个分支逐个分情况写的。核对 cordis-lint 的 Realm 秩证明能否接上这些定理时,看到三处可以在上游做的事。

**`roots` 只能取全体。前提偏强(陈述看似更一般)。[已验]** `ScopedLexicalSim` 的节前提里,`root c` 对每个 `c` 存在、
`ancestry (root c) = []`,`valid_contexts` 又对每个克隆成立,合起来推出 `roots c` 对每个 `c` 成立(`roots_total`)。
所以 `lexical_*` 看上去对任意 `roots` 成立,实际只能取全体。处理:加 `roots_total` 把这一点写成引理,头注释与 keys/DESIGN 2.5
写明;`ScopedLexicalRank` 里的 `roots` 不受影响(那里没有根克隆的前提,它是真参数)。

**通用的路径克隆(`keys/theories/ScopedLexicalPaths.v`)。** 克隆是"组件加祖先列表";祖先列表不是真实的 spawn 路径时
`pancestry` 取空,所以每个克隆都有合法上下文;`pchild a b` 把 `psource a` 放到祖先最前,只在 `psource a` 确实创建 `b` 时
是真实路径,而模拟只在这种情况下问。使用者只给出每个组件的子组件列表(`In b (children a) <-> KSpawns a b`)。定理
`path_quiet_settled`、`path_termination`、`path_no_infinite_run`、`path_dynamic_agree`、`path_dynamic_confluence`、
`path_static_assembly` 只剩秩、有界、`kSub`、程序长度与服务义务(`HRI`、`HCom` 对路径克隆表 `ptab` 的 `prog'` 陈述)。

**提供与导出不相交时的秩(`ScopedLexicalRank.lexical_above_disjoint`)。** 若没有组件对同一个名字既私有提供又导出,
`Local` 依赖不会解析到导出者,`LexicalAbove` 就是 `GlobalAbove`:spawn 边加"导出者到 `Global` 消费者"的边,与 `roots` 无关
(反方向 `global_above_lexical` 无条件成立)。`path_rank` 把它接到路径克隆上。

**实例。** `ScopedLexicalSimExamples.TwoBranchPaths`:同一张两分支的表,只给子组件列表 `0 ↦ [2]`、`1 ↦ [3]`,秩由
`GlobalAbove` 经 `path_rank` 得到,`paths_progress`、`paths_no_infinite_run`、`paths_confluence` 都 `Closed under the global context`。

**对 cordis-lint 的影响。** 只新增定义与定理,已有陈述不变。lint 的 Realm 要接上源表的定理,剩下的是 Realm 自己的部分:
从声明构造源表(含程序体)、子组件列表、编译出的克隆体与 `rekey_program` 的对应;秩可以直接从 admission 的可行次序沿
`GlobalAbove` 得到(`cordis-safe` 已要求提供与导出不相交)。

全部无公理;`keys/` 重新构建通过(核心、`errors/` 未改)。

## 12. 不含编排的合流回到源表(2026-12-03)

第 10 节没有做的两条:`kspawn_confluence`(带 spawn 与服务状态)与 `kcontrol_confluence`(不 spawn,控制层)。它们比较从同一个
起点出发、只走生命周期步的两次执行,起点要满足不变式(前者 `PInv`、`SLInv`、`SI`,后者 `KCInv`)。

**起点。** 源表上的不变式不容易直接搬到克隆表,所以起点取源表一次编排执行(`KDRun`,从 `init` 出发)的终点,例如只插入根的前缀。
模拟把它搬到克隆表(`sim_kdrun`),克隆表一侧的不变式由编排执行给出:`kdrun_inv` 给 `PInv`、`SLInv`、`SI`;`KCInv` 由新的
`kdrun_kcinv` 给出(生命周期步用 `kstep_cinv`,编排输入是不带反应的核心步,用核心的 `cinv_step`)。之后的生命周期执行由
`klrun_sim` 逐步搬到克隆表。

**结论。** `lexical_spawn_confluence`:两边 quiet、无失败,则终态 `norm` 上 `Agree`,`select`、`tied` 相同(经 `agree_R`、
`select_R`)。`lexical_control_confluence`:源表不 spawn 时,同样的 fiber;对应 fiber 的 base、scope、env、活跃性相同,Active
时选择相同;每个源键的所有者相同;每个名字的候选相同。fiber 记录经 `psi` 对应,所有者经 `r_bind1`/`r_bind2`(不需要规范键),
候选经 `rekey_candidates_keep_selection`。控制层这一条不需要服务义务。路径克隆的版本是 `path_spawn_confluence`、
`path_control_confluence`。

**实例。** `TwoBranchPaths.paths_spawn_confluence`(第 10 节的两分支表)。`TwoRoots`:两个不 spawn 的根,0 私有地提供 0、读
`Local 1`,1 私有地提供 1、读 `Local 0`;按名 `KAbove` 有环,秩不存在(`name_rank_impossible`);根没有祖先,两个 `Local` 读都
落空,`LexicalAbove` 为空,`two_roots_control` 以秩 0 成立。全部 `Closed under the global context`。

**范围。** 起点限于编排执行的终点,不是任意可达状态(核心与 keys 原定理的起点同样要求不变式,`O-React` 之后的状态不在内)。

**对 cordis-lint 的影响。** 只新增定义与定理。lint 在 scoped 表上用 `kspawn_confluence`、`kcontrol_confluence` 时,起点由
"只插入根的前缀"给出,与这里的形式一致;Realm 表接上源表后可以直接用 `path_spawn_confluence`、`path_control_confluence`。

全部无公理;`keys/` 重新构建通过(核心、`errors/` 未改)。
