# 第二轮陈述审查:可替换性 P1、数据迁移、重载保留状态 P4

针对 `dde98c0`。范围:`Subst.v`、`SubstSkip.v`、`SubstSummary.v`、`SubstConclude.v`、`Migrate.v`、`Ext/Reload.v`、
`Ext/SubstOptional.v`、`Examples/SubstCounter.v`、`SubstHandle.v`、`SubstOn.v`、`MigrateHandle.v`、`WriteNoRestart.v`;
对照 PROPERTIES(P1、P4)、RELOAD、LEDGER、DIGEST、PROMISES、CONTRACT、ROUTES、README。

方法同第一轮:`coqc -Q theories Cordis` 在临时目录里 `About`/`Print Assumptions`,对可疑处写小证明或算一次执行。
检查文件都在 `checks/subst/`(下文简称 `subst/`)。
**[已验]** 表示用 coqc 检查过,**[推断]** 表示只读了代码。没有修改仓库。

所有主定理 `Print Assumptions` 都是 `Closed under the global context`(`checks/subst/A_about.v`)**[已验]**。

## 总结

| 编号 | 位置 | 严重程度 | 一句话 | 建议 |
|---|---|---|---|---|
| S1 | `Examples/SubstCounter.bare_conclusions`(第二个合取支);PROPERTIES.md:159;SubstCounter.v:27-31 | **错误(空真)** | 前提 `ConfHyps Counters Gs` 对任何 `Gs` 都不成立(`Put n` 的逆依赖状态,`UniformInv` 失败),"公共键上的合流"这一半什么也没说;仓库里 `confluence_back` 没有别的实例 | 换一个满足 `ConfHyps` 的服务做实例(如去掉 `Put` 的计数器,或监听器服务),或把这一半删掉;同时补一条 `~ ConfHyps Counters Gs` 说明 |
| S2 | `Subst.subst_midrun`;PROMISES.md:53、CONTRACT.md:26、PROPERTIES.md:97 | 夸大 | 定理对 `R`、`O` 没有任何观察性条件(`subst_one` 有 `OnKeys Pub`,`subst_midrun` 没有);取全关系时,在公共键上分配与释放的两行也"逐行相关",结论只剩生命周期形状相同。"每个操作在两边的输出相等"在 S0 以后已不成立 | 加一条推论:未换的行 `OnKeys Pub` 时,配上 `rel_indist`;文档写明"看不出区别"要靠 `R` 在被观察的键上是 `Pub` |
| S3 | `SubstSkip.TraceR` / `Internal`;PROPERTIES.md:126-127;SubstSkip.v:19-24 | 夸大 | `Internal` 是**所有** `LStep`/`LUndo`,不只是被跳过的;`TraceR` 两侧都可任意丢掉它们,所以"标签逐个对应"对 `LStep`、`LUndo` 什么也不说 | 文档改成"去掉全部 `L-Step`、`L-Undo` 以后";或在 `run_sim` 里把 `IRun` 的信息带到结论 |
| S4 | `Ext/Reload.upgrade_rollback`、`upgrade_static` 第一合取支;PROMISES.md:52、README:62、PROPERTIES.md:3 | 夸大(轻) | 被拒绝的升级在编译时就被丢掉,定理比较的是**同一个**编译输入列表的两次执行;"退回旧版本"没有尝试-回滚的过程。`survivors_ok` 对任何输入无条件成立,是编译器过滤的直接结果 | 措辞改为"被拒绝的升级不生效,如同没有发出";README "leaves the old version running" 可保留,但注明是编译期拒绝 |
| S5 | LEDGER.md:64、94;PROMISES.md:51;DIGEST.md:107 | 文档不一致 | "数据只经更新写入"被列为"执行条件"(LEDGER 第 4 节:定理只对一部分执行成立),实际是建模选择:模型里根本没有不重启的写入,每个执行都满足它;`WriteNoRestart` 也不是 Reload 模型里的执行,而是两张核心表的拼接 | 从"执行条件"表移到"模型边界"或"建模假设",说明 R3 的反例在模型之外 |
| S6 | `Migrate` 的 `HμA`;RELOAD.md:144、PROMISES.md:54 | 前提偏强(轻) | `HμA : forall k a, OpR … k a (μa k a)` 对服务的**每个**操作、**每个**键都要求,而不只是旧代码在途段落里用到的操作;文档说"旧代码的每个操作" | 可改为对 `OnKeys`/出现在 `prog` 中的操作要求;至少文档写成"服务的每个操作" **[推断]** |
| — | `subst_midrun` 的 `Hself`、`CompR` 的强度;`migrate_midrun` 前提可满足性;`SubstSkip` 两个方向;`WriteNoRestart` 可达性;`SubstConclude` "不检查新行" | 无问题 | 见文末 | — |

## S1. `bare_conclusions` 的合流一半空真 —— 错误(空真)

**文档原话。**
- PROPERTIES.md:159:"实例 `bare_conclusions`:旧表满足汇总定理的前提时,不 provide 私有键的版本的表也有静止即稳定与公共键上的合流。"
- `Examples/SubstCounter.v:27-31`:"The conclusions do ([SubstConclude.v]): a quiet state of its catalog is settled, and quiet executions agree on the public key ([bare_conclusions])."

**实际陈述。** `bare_conclusions` 的前提有 `Compose.ConfHyps Counters Gs`。`ConfHyps` 含 `ch_ui : UniformInv Σ`(逆与状态无关)。计数器服务的 `Put n` 在状态 `s` 上返回逆 `fun _ => s`,依赖 `s`,所以 `UniformInv Counters` 为假,`ConfHyps Counters Gs` 对任何 `Gs` 为假。于是第二个合取支(合流)空真。第一个合取支(`settled_back`,只要 `Obligations`)不受影响。

**证据。** `checks/subst/B_counter_confhyps.v` **[已验]**:

```coq
Lemma counters_no_confhyps Gs : ~ ConfHyps Counters Gs.
(* 取 Put 0,在状态 0 与 1 上运行,逆分别是 fun _ => 0 与 fun _ => 1,fun_eq 在 0 处给出 0 = 1 *)
```

输出 `Closed under the global context`。

另外 `grep` 全仓 **[已验]**:`SubstConclude.confluence_back` 只在 `SubstCounter.v:262` 被实例化,`SubstSummary.summary_confluence_subst` 没有实例。所以"换行以后合流仍成立"这条 P1 结论在仓库里没有一个非空真的实例。定理本身不空:监听器服务有 `listeners_hyps : ConfHyps Listeners (fun _ _ => True)`,只是还没有在它上面构造 `CompS` 相关的两张表 **[推断]**。

**建议。** 在满足 `ConfHyps` 的服务上重做实例。例如把计数器的 `Put` 去掉(`Incr` 的逆 `pred`、`Peek` 的逆 `id` 都与状态无关),`traced`/`bare` 只用 `Incr`/`Peek`;或在监听器服务上做。实例还需满足 `Covers prog Gs`。若暂不重做,就在 PROPERTIES.md:159 与 SubstCounter.v 头注释删去"合流"一半,并把 `counters_no_confhyps` 放进实例文件,说明为什么不做。

## S2. `subst_midrun` 对 R、O 没有观察性条件 —— 夸大

**文档原话。**
- PROMISES.md:53:"运行中途把一个插件换成外界看不出区别的实现,其余插件观察到的一切都不变 | `Subst.subst_midrun` | 新旧两行逐行相关;……"
- CONTRACT.md:26:"你可以把插件换成外界看不出区别的实现,依赖你的插件察觉不到 | `Subst.step_rel`、`subst_midrun`"
- PROPERTIES.md:97:"'其余插件观察到的一切不变'体现在两处:一是所有 fiber 的生命周期形状与视图逐步相同;二是每个操作在两边的输出相等,所以未改动的插件在两边沿同一条分支继续。"
- Subst.v:5-6:"bodies of the same shape whose operations no observer tells apart ([ProgR])"

**实际陈述。**

```
subst_midrun R O prog prog' :
  (forall c, CompR R O (prog c) (prog c)) -> (forall c, CompR R O (prog c) (prog' c)) ->
  run prog init ls1 = Some γ ->
  optR (Rel R O) (run prog init (ls1 ++ ls2)) (run prog' γ ls2)
```

`R`、`O` 是任意关系。`rel_indist`("对任何观察者不可区分")只对 `Pub k` 成立(`R k` 自反、`O k` 相关的输出相等、每个操作与自身相关)。`subst_one` 要求未换的行 `OnKeys Pub`,这保证别的行碰到的键都是 `Pub`,于是 `rel_indist` 适用。`subst_midrun` 没有这一条。

取 `R = O = 全关系`,在操作从不失败的服务上(`Handles`),任意两个操作 `OpR` 相关。于是一行在公共键 `true` 上 `Alloc 0`,另一行在那里 `Free 5`,两者"逐行相关",旧表也与自身相关。`subst_midrun` 适用,两次执行接受相同的标签,但公共键上的状态一边是 `[2]`,一边是 `[]`。

**证据。** `checks/subst/C_midrun_trivialR.v` **[已验]**:

```
Check subst_midrun Bool.bool_dec Handles RT OT p1 p2 self swap [] ls2 (init Handles) eq_refl.
     : optR (Rel Handles RT OT) (run … p1 … ([] ++ ls2)) (run … p2 … ls2)
Compute pub (run … p1 …).   = Some (Some [2])
Compute pub (run … p2 …).   = Some (Some [])
Lemma differ : … <> … .                     (* vm_compute; discriminate *)
Lemma not_pub : ~ Pub Handles RT OT true.
```

这不推翻定理:`Rel` 仍要求同样的 fiber、生命周期形状、视图、绑定有无与 pid,而且在 `O` 很粗时,`Hself` 迫使未换的行不能按输出分支(续延要在所有 `O` 相关的输出上相关),所以别的行的**控制流**确实不变。但"外界看不出区别"不是这条定理自身给的,要由使用者选一个在被观察的键上是 `Pub` 的 `R`。PROPERTIES.md:97 的第二点"每个操作在两边的输出相等"是第一版(`O` 取相等)的说法,S0 改成 `O k` 以后,对 `subst_midrun`、`step_rel` 都不再成立,只剩"`O k` 相关"。

**建议。**
- 加一条推论 `subst_midrun_pub`:未换的行 `OnKeys Pub`、换的那行 `CompR`,则相关,并且在所有 `Pub` 键上 `Indist`(把 `subst_one` 与 `rel_indist` 的模式搬过来)。PROMISES/CONTRACT 改引这条。
- PROPERTIES.md:97 第二点改成:"未改动的行只碰公共键时,它们拿到的输出在两边相等",或者"输出在 `O k` 下相关"。
- Subst.v:5-6 的 "no observer tells apart" 改为 "related by [OpR]",观察者的说法留给 `rel_indist`。

**正面核对**(用户问到的"是否存在真正不同的两张表满足 `subst_midrun`"):存在。`checks/subst/D_midrun_on.v` **[已验]**:对监听器服务上**任意**一张旧表,把某一行的 `LOn` 全部换成 `LPrepend`(`SubstOn.prepend_all`),在 `R = st_eq`(置换)、`O = eq` 下 `Hself` 与 `Hc` 都成立,`subst_midrun` 适用(`midrun_prepend`,`Closed under the global context`)。这里每个键都是 `Pub`,所以 `rel_indist` 也适用,"看不出区别"名副其实。反过来,`SubstHandle` 的平移关系在 `d ≠ 0` 时旧表不与自身相关(`checks/subst/E_handle_noself.v`,`handle_not_self` **[已验]**),与文档"表示改变的键不能中途直接切换"一致。

## S3. `TraceR` 丢掉所有 `L-Step`、`L-Undo` —— 夸大

**文档原话。**
- PROPERTIES.md:126-127:"`step_sim`:左侧走一步,右侧先补走若干内部步(被跳过的操作或它的撤销)……`run_sim`、`subst_skip`:……去掉内部标签以后,两边的标签逐个对应(`TraceR`)。"
- SubstSkip.v:19-24:"some internal steps of the right ([Internal]: [LStep] or [LUndo] of a skipped operation, to catch up) … label lists that correspond once internal labels are dropped ([TraceR])."

**实际陈述。** `Internal ℓ := exists n, ℓ = LStep n \/ ℓ = LUndo n`,不区分是否为跳过的操作。`TraceR` 有 `TR_L`、`TR_R`,两侧都可以随意丢掉 `Internal` 标签。所以 `TraceR β ls1 ls2` 只约束 `O-*`、`L-Begin`、`L-Divert`、`L-Leave`、`L-RetireChild`、`L-Unloaded`、`L-Remove`、`O-React` 的顺序对应;`L-Step`、`L-Undo` 的数目、顺序、对应 fiber 全不约束。`step_sim` 里的 `IRun`/`ISOK` 确实限制了右侧内部步(只在对应 fiber 上、为了对上左侧某步),但 `run_sim` 把它丢掉了(`… & Hc & _`)。

**证据。** `checks/subst/F_trace.v` **[已验]**:

```coq
TraceR emptyβ [LStep 0; LUndo 0; LStep 0; LStep 0] [] /\
TraceR emptyβ [OInsert c; LStep 0] [OInsert c; LUndo 5; LUndo 6; LStep 9].
```

结论的实质内容主要在终态的 `Rel` 上(很强:β 覆盖两侧全部 fiber,生命周期、视图、撤销表、绑定逐个对应),所以这不是错误,只是"标签逐个对应"读起来比实际多。

**建议。** 文档写成"去掉全部 `L-Step` 与 `L-Undo` 以后,其余标签逐个对应";头注释的 "of a skipped operation" 移到 `IRun` 的说明里。若要更强,可把 `TraceR` 细化为:非跳过的 `L-Step`/`L-Undo` 用 `TR_ext` 配对,只有 `IRun` 产生的才可丢。

## S4. `upgrade_rollback` 与 `upgrade_static` 的附加内容来自编译器 —— 夸大(轻)

**文档原话。**
- PROMISES.md:52:"新版本不接受旧数据时,退回旧版本继续运行 | `Ext/Reload.upgrade_rollback`"
- README.md:62:"that a rejected upgrade leaves the old version running"
- RELOAD.md:119:"没有它,变换后的数据被拒绝时这次升级不发生,旧版本照常运行,终态与没尝试过升级一样(`upgrade_rollback`)。"(这一句是准确的)
- PROPERTIES.md:3、ROUTES.md:76:"被拒绝的升级退回旧版本"

**实际陈述。** `cstep` 遇到 `UUpg p c' τ` 且 `ok c' (τ d) = false` 时原样返回状态,不发出任何输入。所以 `compile ok (ins ++ [UUpg p c' τ]) = compile ok ins`,`upgrade_rollback` 比较的是同一个输入列表的两次 `DRun`,内容就是动态合流本身。演算里没有"尝试新版本再回到旧版本"的过程。`upgrade_static` 的第一个合取支 `survivors_ok` 对任何 `ins` 无条件成立,也是编译器过滤的直接结果。

**证据。** `checks/subst/G_rollback.v` **[已验]**:

```coq
Lemma rejected_same_inputs ins p j c d c' τ :
  nth_error (utab ok ins) p = Some (Some (j, c, d)) -> ok c' (τ d) = false ->
  compile ok (ins ++ [UUpg p c' τ]) = compile ok ins.          (* 三行证完 *)
About survivors_ok.   (* forall ok ins, Forall (fun x => ok (fst x) (snd x) = true) (survivors ok ins) *)
```

RELOAD.md:120 自己已说明这是"静态形式",Cordis 实际是 apply 时失败、留在 FAILED。

**建议。** PROMISES、PROPERTIES、ROUTES 的"退回旧版本"改成"被拒绝的升级不生效(在编译时丢弃),旧版本照常运行";README 补一句 "rejected before it is applied"。`upgrade_static` 的头注释可注明第一合取支是由校验过滤保证的。

## S5. "数据只经更新写入"不是执行条件 —— 文档不一致

**文档原话。**
- LEDGER.md:52:"这些不是谁的义务,而是某些定理只对一部分执行成立。"
- LEDGER.md:64:"| 数据只经更新写入 | 持久数据只在重载时改变 | 重载保留状态(`update_static`、`upgrade_static`) | 写了不重启,终态取决于重启时机(`Examples/WriteNoRestart.write_no_restart`) |"
- LEDGER.md:94 把它放在"执行条件"列;PROMISES.md:51 列为限定;DIGEST.md:107:"重载定理要求数据只经更新写入"。

**实际陈述。** `Ext/Reload.v` 把数据并进组件名 `C0 * D`,`UInput` 里改数据的只有 `UUpd`/`UUpg`,都编译成处置加插入。模型里没有不重启的写入,所以每个执行都满足这一条。它不是定理的前提,也不筛选执行,而是模型能表达什么的边界 **[推断,读 `UInput`、`cstep`]**。`WriteNoRestart` 也不是这个模型里的执行:它是先在 `prog 0` 下、再在 `prog 1` 下运行的两段核心执行的拼接(文件头 "The world changes outside the calculus"),不涉及 `UInput`/`compile` **[已读代码]**。"去掉以后"那一列描述的是另一个模型。

**建议。** 从 LEDGER 第 4 节"执行条件"表移出,放进"模型边界/建模假设"一类;DIGEST.md:107 改为"重载模型里数据只能经更新改变,写了不重启不在模型内,反例见……"。

## S6. `HμA` 对服务的每个操作都要求 —— 前提偏强(轻)

**文档原话。** RELOAD.md:144:"旧代码的每个操作都要在新表示上有对应的操作(`μa`),否则在途段落无法继续";PROMISES.md:54:"旧代码的每个操作在新表示上有对应(`HμA`)"。

**实际陈述。** `HμA : forall (k : K) (a : Op Σ), OpR Σ RM OM k a (μa k a)`,量词跑遍服务的全部操作、全部键,包括旧代码从不用、在途段落不可能出现的操作 **[已验:`About migrate_midrun`,`checks/subst/A_about.v`]**。`MigrateHandle` 中句柄服务只有 `Alloc`、`Free`,两者都能平移,所以实例里没有区别。证明只在 `mprog` 上用 `HμA`,而 `mprog` 只碰在途续延里出现的操作,所以前提可以缩到"`prog` 中出现的操作" **[推断]**。

**建议。** 文档写成"服务的每个操作在每个键上都要有对应";或者把 `HμA` 缩成对 `OnKeys`/出现在 `prog` 中的操作要求(需要 `mprog` 带上"P 是某个 body 的后缀"的不变式)。

## 逐条核对过、没有问题的

**`Subst.v`。** `step_rel`、`run_rel`、`run_init`、`run_same_labels`、`rel_quiet`、`rel_settled`、`rel_nofailed`、`subst_one`、`subst_one_uniform`、`subst_one_wb`、`rel_reachable`、`opr_admissible`、`rel_indist`。
- 问题一(`CompR` 是否强到只有几乎相同的表才满足):不是。`CompR` 要求依赖、提供、反应相同,body 形状相同(同样的键、同样的 spawn 目标),对应操作在 `R`/`O` 下 `OpR`;操作本身可以不同。`SubstOn`(追加/前插)、`SubstHandle`(偏移 0/d)都是真正不同的表 **[已读]**,`D_midrun_on.v` 说明 `subst_midrun` 对前者适用 **[已验]**。
- 问题二(`Rel` 是否有实际内容):有。`Rel` 约束名字计数器、每个 fiber 的组件、父亲、撤除标记、生命周期形状(`LifeR` 不同形状为 `False`)、视图相等、程序 `ProgR`、撤销项逐个 `UndoR`;每个键的绑定有无相同、pid 与拥有者相同、状态 `R k`。只有服务状态与输出的比较依赖 `R`、`O`(见 S2)。`inilog` 只要求"某个键"的 `R`(`IniR`),是幽灵记录,无害。
- `subst_midrun` 的 `Hself` 前提与文档一致:旧表要与自身相关,表示改变的键不能直接切换(`E_handle_noself.v` **[已验]**)。

**`SubstSkip.v`。** `step_sim`、`run_sim`、`subst_skip`、`subst_skip_back`、`subst_one_skip`、`catch_up_undo`、`catch_up`、`subst_skip_quiet`、`rel_settled`、`rel_nofailed`、`rel_indist`。两个方向都证了:`subst_skip`(左到右)与 `subst_skip_back`(经 `comps_flip` 把关系读反,右到左),`subst_one_skip` 把两者合成一个合取 **[已验:`About`]**。两个方向是两个模拟,不是一个双模拟,文档也只说"双向对应"。`subst_skip` 只有 `Hcat` 一个前提,`WF` 由初始状态给出 **[已验]**。标签对应的弱点见 S3。

**`SubstSummary.v`。** `spawnin_back`、`adp_forth`、`above_back`、`obligations_subst`、`totalprov_subst`、`covers_subst`、`summary_live_subst`、`summary_recovery_subst`、`summary_confluence_subst`。与头注释一致(`OSurj` 与 `o0` 的用途属实)。

**`SubstConclude.v`。** `drun_sim`、`drun_back`、`agree_back`、`settled_back`、`confluence_back`。"新行什么都不用检查"(PROPERTIES.md:154、CONTRACT.md:27)对它搬回的两条结论成立:`settled_back` 与 `confluence_back` 的前提只涉及旧表 `prog1` 与 `CompS`,没有 `Bounded`、`TotalProv`、`NewPairs`、`OSurj` **[已验:`About confluence_back`]**。它只搬回"静止即落定"(活性的后一半)与共享键上的合流,不搬终止与恢复,头注释与 CONTRACT 都这么说。`CompS` 本身仍是对新行的要求,不算"检查"只是措辞问题。实例空真见 S1。

**`Migrate.v` 与 `Examples/MigrateHandle.v`。** `rel_migrate`、`migrate_midrun`、`kept_pub`、`migrate_one`、`migrate_observe`、`migrate_indist`、`handles_migrate`、`handles_migrate_keys`。
- 前提可满足且不平凡:`MigrateHandle` 给出 `hνμ`(`map (· - d) ∘ map (d + ·) = id`)、`hνμo`、`hμa_opr`(`Alloc off ↦ Alloc (d+off)`、`Free h ↦ Free (d+h)`,对全部操作),都无公理 **[已验:`Print Assumptions handles_migrate`]**。私有键的存储、输出、操作都平移 `d`,新行是 `comp_user d`,所以确实是表示改变,`d` 任意。
- 结论比较的是"迁移后在 `prog'` 下继续"与"不切换在 `prog` 下继续",不要求旧表与自身相关,与 RELOAD.md 第 8 节 R6 一致。迁移后的状态不一定是 `prog'` 的可达状态(在途续延是 `mprog` 包装的旧代码),文档也是这么说的。

**`Ext/Reload.v`。** `update_static`、`update_agree`、`update_revert`、`upgrade_static`(第二合取支)、`upgrade_valid`、`restart_keeps`、`reload_wf`、`reload_recovery`。`update_static` 是 `dynamic_agree_perm` 加上 `scomps_compile`(编译后的幸存组件是 `survivors` 的排列),前提与合流一档相同,与 RELOAD.md:112 一致。前提对所有 `(c, d)` 量化,包括通不过 `ok` 的数据,略强但无害 **[推断]**。

**`Examples/WriteNoRestart.v`。** `write_no_restart`。反例在它声明的模型里可达:每一段都是固定表下的核心执行,用 `vm_compute` 核对;`γ2` 全程在 `prog 0` 下,写入发生在最后,再按 `prog 1` 检查静止,符合"写入之前重启"的读法。"冷启动与第一次相同"只比较了键 0 上提供的状态(`provided`);两者的 `next` 与 pid 不同(3 对 2),这在改名下比较时是正常的(`checks/subst/H_wnr.v` **[已验]**)。

**`Ext/SubstOptional.v`。** `xstep_sim`、`xrun_sim`、`xsubst`、`xsubst_back`、`xsubst_quiet`、`xsubst_quiet_back`。只有 `XCompS` 一个前提,与头注释一致 **[已验:`About xsubst_quiet`]**;标签对应同 S3。

**`Examples/SubstHandle.v`、`SubstOn.v`、`SubstCounter.v`(除 S1)。** `subst_handles`、`handles_public`、`subst_prepend`、`subst_counter`、`subst_polled`、`subst_bare`、`counter_public`、`plain_checks`、`bare_not_total`、`bare_conclusions` 的第一合取支(`settled_back`,前提 `Obligations` 可满足)。
