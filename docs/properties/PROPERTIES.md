# 大性质：现有四条之外还缺什么

"大性质"指能用一句话向不读证明的人讲清楚的保证。汇总定理 `Summary.v` 已经有四条：安全、活性、恢复精确性、合流（第 0 节）。本文给出另外四条，每条写明主张、为什么现有四条推不出、已证的定理与边界、对 Cordis 的建议，以及还没做的。另一个缺口"一次改动、一个坏插件最多影响到哪里"在 [LOCALITY.md](LOCALITY.md) 里，本文不重复。

本文原是动 Rocq 之前的设计文档。四条的主要定理现在都已证明，正文按结果改写过，草案阶段的推演与逐日的进度见提交历史。节号沿用原来的，别处按节号的引用仍然有效。状态截至 2026-12-22。

| # | 性质 | 一句话 | 主要定理 | 还没做的 |
|---|---|---|---|---|
| P1 | 可替换性 | 外界看不出区别的两个插件，可以互相替换 | `Subst.v`、`SubstSkip.v`；汇总定理经 `SubstSummary.v`、`SubstConclude.v` 搬到新表；errors/ 的各演算与可选依赖各有一版 | 失败视图所指的初始状态没有搬；EDSL 改写的对照只是方向 |
| P2 | 无毛刺 | 插件运行时看到的依赖，构成一个一致、当前的组合 | `Glitch.v`（P2a–P2c）、`GlitchTVC.v`、`GlitchFresh.v` 及两种调度类、`GlitchSerial.v`、`GlitchCut.v` | 输入粒度的状态形式 |
| P3 | 事件投递 | 事件不漏、不重，也不会送给已经卸载的插件 | `Events.v`、`EventsSurv.v`、`EventsOrder.v`；反例 `Examples/EmitUnload.v`、`Examples/EmitInFlight.v` | 两段式分发（E5）；含发出的合流 |
| P4 | 重载保留状态 | 重载或升级之后，应当保留的状态还在 | `Ext/Reload.v`、`Migrate.v`、`Ext/Persist.v`；反例 `Examples/WriteNoRestart.v` | 读写不重启的数据（R5） |

第 5 节列出几条由现有定理直接得到的说法，第 6 节汇总还没做的事。

## 0. 现有的四条

| 层 | 一句话 | 定理 | 前提 |
|---|---|---|---|
| 安全 | 用到的东西都还活着；提供者比依赖者活得久 | `summary_wf`；`provider_outlives`、`begin_requires_deps`（`Ordering.v`） | 无 |
| 活性 | 输入停下来以后，系统会静止，并且静止时已经落定 | `summary_live` | 组件义务（有上界的秩；不要 `Bounded`，`TermWF.termination_wf`）；"静止即落定"只要 `Above` 无环（`summary_settled_a`） |
| 恢复精确性 | 一个插件卸载以后，服务状态等价于它从来没装过 | `summary_recovery`（`recovery_exact`）；运行期效应 `effect_exact` | `RevertibleU G`（良态只对组件体里出现的操作）、`Covers G` |
| 合流 | 终点只由插件集合决定，与调度、安装顺序无关，并且等于静态组装 | `summary_confluence`、`summary_static`（`dynamic_agree`）；含反应 `react_agree` | `ConfHypsU G`、`Covers G`、秩（不要 `Bounded`，也不要秩有上界），终态无失败；12-21 起不要 `TotalProv`（只看控制层时才必需，`ConfNoTotal.control_confluence_needs_total`） |

这四条都在回答"整个系统的状态对不对"。它们没有回答的问题有两类：

- **单个插件**这一级的问题，比如插件可不可以替换（P1）；
- **过程中**的问题，比如过程中看到的东西是否一致（P2），过程中的事件发给了谁（P3）。

P4 则是模型本身还不包含的东西。

## 1. P1 可替换性

### 1.1 主张

两个插件对外声明的提供与依赖相同，行为也等价时，在任何组装里把其中一个换成另一个，其余插件观察到的一切都不变：它们的生命周期一样，它们所在键上的服务状态等价。

这就是 PL 里的上下文等价是同余关系。它正是插件作者可以只看自己的代码做推理的依据，也是对 PL 读者最先需要回答的一条。

### 1.2 为什么四条推不出它

- **合流**说终点只由插件**集合**决定。它比较的是同一张组件表上的两次执行，回答不了"插件 A 换成插件 A′"。
- 整个演算以一张固定的组件表 `prog : C -> Component` 为参数，所以现有定理都只谈一张表。可替换性必须同时谈两张表。
- `Observe.v` 的观察等价（论文定义 31、引理 32）只针对**服务状态**，没有组件这一级的等价。

### 1.3 现有零件

动手之前可用的零件有三样：`CatalogExtension.v` 已经是"跨两张表"的陈述，但要求两张表在一个闭合切片上逐行**相同**；`Bridge.denote` 与 `Episode.v` 的理想轨迹 `Tr` 是定义组件等价的两个候选；`Observe.v` 的 `Indist` 可以作为结论里"状态等价"的取法。实际的证明没有走 `denote` 或 `Tr`，而是在操作、程序、组件上逐层定义关系（1.7 节）；`Indist` 用作结论，`CatalogExtension` 在可选依赖的一版里用来搬运规范化以后的表。

### 1.4 陈述草案

草案是：两张表只有组件 c 那一行不同，并且两行等价，那么同一串编排输入在两张表上的执行互相对应，c 以外的 fiber 记录相同，每个键上服务状态 `Indist`；由此安全、活性、合流的前提与结论在两张表上同时成立。实际分两步做到：先是形状相同、一步对一步的版本，再放宽为一侧可以多走私有的步（1.7 节）。

### 1.5 难点

草案阶段列出的四个难点，以及它们的结局：

- **≈ 怎么定义。** 程序可能 spawn、可能声明反应处理器，子组件也是表里的行，所以 ≈ 应当是组件表上的关系。结局：两张表逐行相关（`CompR`、`CompS`），spawn 与反应的目标按名字对应，因为两张表用同一套名字。
- **秩与界。** 等价的两个组件步数可以不同，对应只能是"若干步对若干步"。结局：同形状的版本里不出现；跳过私有操作的版本里秩能搬过去（`above_back`），`Bounded` 搬不过去，但终止已经不要它（`TermWF.termination_wf`）。
- **名字。** spawn 出的子 fiber 按父亲命名（`SpawnConf.CN`），两边要对得上。结局：同形状时两边取到同一个名字；一侧多走步以后名字错开，关系里带一个部分双射 β。
- **失败。** 先只考虑两边在同样条件下同时失败或同时不失败的情形。结局：errors/ 的各演算分别有一版（1.7 节）。

### 1.6 收益

- **升级到行为等价的版本，别人感觉不到。** 这是 P1 的直接实例。
- **EDSL 改写的对照可以成为定理的实例。** 15 个改写过的插件现在靠在真实宿主上对照来确认等价；有了 P1，只需对每个插件证明（或检查）组件一级的等价。
- **局部推理。** 与 LOCALITY 的 C-loc 一起，构成"插件作者只需关心自己"的完整说法：C-loc 管坏插件影响不到我，P1 管我换了写法别人看不出来。

### 1.7 状态

以下都不用公理。

**同形状的版本**（[theories/Subst.v](../../theories/Subst.v)，实例 `Examples/SubstOn.v`）。观察者比较服务状态所用的关系是参数，不要求是等价关系。在它上面逐层定义：

- 两个操作相关（`OpR`）：在相关的状态上同时失败，或者同时成功，后继状态相关，逆相关，输出相关；
- 两个程序相关（`ProgR`）：形状相同，对应的操作相关，provide 的初始状态相关，spawn 的组件名相同；
- 两个组件相关（`CompR`）：依赖、提供、处理器列表相同，程序体相关。

两张组件表逐行 `CompR` 相关就是定理的前提。

- `step_rel`、`run_rel`、`run_same_labels`：从相关的状态出发，两张表接受的执行完全相同，一步对一步，后继状态相关（`Rel`）。所有规则都在内，含 spawn、反应与编排输入。
- `rel_quiet`、`rel_settled`、`rel_nofailed`：相关的两个状态同时静止、同时落定、同时无失败。`rel_indist`：公共键上的两个服务状态对任何观察者都不可区分。
- `subst_one`、`subst_one_wb`：只换一行时，只需检查换上去的那一行与原来的相关。
- `subst_midrun`：在一张表下走过任意一段历史以后，换到逐行相关的表继续走，到达相关的状态。在途的段落走完旧的续延，新的段落用新的 body，这就是 kGraft 的惰性切换（它推广了要求两行相同的 `catalog_switch`）。它要求旧表与自身相关，表示改变的键要先迁移，见 4.8 节 R6。
- **按键索引（S0）。** `R k`、`O k` 分别比较键 k 上的服务状态与操作的输出。公共键（`Pub`）上 `R k` 自反、相关的输出相等；公共键以外，两边可以用不同的表示，只要别的行不碰它，或者碰它的方式与自身相关。实例 `Examples/SubstHandle.v`：两个版本从不同的偏移分配句柄，私有键上状态与输出差一个平移，公共键上相同（`subst_handles`、`handles_public`），这是 Mitchell 的表示无关性。
- 实例 `subst_prepend`：一个插件把所有追加回调改成前插，任何执行都与原来一步对一步地对应。

"其余插件观察到的一切不变"落在两处：所有 fiber 的生命周期形状与视图逐步相同；未改动的插件拿到的输出相关，只碰公共键时相等，于是它们在两边沿同一条分支继续。`subst_midrun` 本身对任意关系成立，取全关系时它不说明外界看不出区别（第二轮审查 S2）。

**跳过私有操作**（[theories/SubstSkip.v](../../theories/SubstSkip.v)，S1、S2）。程序关系 `ProgS` 允许一侧多走三种另一侧没有的步：

- 在本次加载里自己提供过、又不在依赖里的键上的操作（S1）。要求它不失败，并且它和它的逆都不破坏与另一侧状态的关系（`SkipL`、`SkipR`）。所有权由 `WF` 给出，别的 fiber 碰不到这个键。
- 纯读取（S2，`PS_ReadL`、`PS_ReadR`）。键不限，依赖的键也可以，条件是另一侧下一步是同一个键上的操作，于是两边同时解析成功或同时失败。
- 单侧键上的 provide 与操作（S2，`PS_ProvL`、`PS_ProvR`）。一侧可以 provide 一个另一侧从不 provide 的私有键，任何组件都不依赖它。

一侧多走了步以后，两边取名的顺序就错开了。关系里因此带一个只增不减的部分双射 β，关联两侧在对应步骤上取得的 fiber 名与 pid；token 不进 β，代价是公共键上的操作必须与 token 无关。

- `step_sim`、`run_sim`、`subst_skip`：左表的每个执行都有右表的一个执行与之对应（Leroy 的 star 图：右侧先补走若干内部步，再走对应的一步），终态相关；去掉 `L-Step` 与 `L-Undo` 以后，其余标签逐个对应（`TraceR`）。`subst_skip_back` 是反方向，把关系读反再用同一条定理。`subst_one_skip` 是只换一行的形式。
- `rel_nofailed`、`rel_settled`，以及只对非单侧键的 `rel_indist`：同上。
- `catch_up`、`subst_skip_quiet`：静止不再同时成立，右侧正在卸载的 fiber 可能还压着被跳过操作的撤销项。左边以静止结束时，右边只走内部步就能也静止，两边同时落定或同时不落定。
- 实例：`subst_counter`（在私有键上维护计数器的版本，与提供这个键但从不碰它的版本）、`subst_polled`（多一次读依赖键）、`subst_bare`（根本不 provide 这个私有键）。

**汇总定理搬到新表。** 有两条路，都已证。

- **搬前提**（`SubstSummary.v`）。秩能搬过去（`above_back`：新表的 `Above` 含在旧表的里面）；`Covers` 只需重查涉及新行的操作对（`NewPairs`、`covers_subst`）；非单侧键的 `TotalProv` 能搬（`adp_forth`），单侧键由新行自己检查（`totalprov_subst`）；新行还要满足输出关系上的 `OSurj`。由此得到 `summary_live_subst`、`summary_recovery_subst`、`summary_confluence_subst`。`Bounded` 搬不过去，但终止不要它（`obligations_subst`），合流也不要 `TotalProv`。实例 `plain_checks`；不 provide 私有键的版本通不过 `TotalProv`（`bare_not_total`），这只挡要 `TotalProv` 的结论。
- **搬结论**（`SubstConclude.v`）。把新表的执行追回旧表（`drun_back`，由输入驱动的执行的模拟 `drun_sim`，插入一步对一步 `insert_sim`，再加上追平），在旧表上用汇总定理，再经关系带回来。新行什么都不用检查，也不要 `OSurj`。`settled_back_wf`：旧表的 `Above` 良基时，新表可达的静止状态是稳定的。`confluence_back`：新表从同样输入出发、以静止且无失败结束的两次执行，在共享键上一致（`AgreeOn`）。这里的状态比较是观察下不可区分，不是 ≃，因为两边之间隔着 `R`；单侧键的绑定两边本来不必对应。实例 `bare_conclusions`、`bare_instance`、`bare_runs`。计数器服务原先因为 `Put` 的逆依赖状态而不满足 `ConfHyps`，合流这一半是空真的（第二轮审查 S1），现在去掉了 `Put`（`counters_confhyps`）。

**errors/ 与可选依赖的演算。** 关系都是 `SubstSkip.Rel` 加上该演算多出的部分。

- **失败按视图记录**（`errors/theories/SubstVF.v`）：加上对应 fiber 记下的视图在改名下对应（`FR`）。`vsubst_skip`、`vsubst_skip_back`：执行双向对应。`vrel_failed`：对应的 fiber 上同时失败，标记相同。`vsubst_skip_quiet`：以静止结束的执行对应，右边还能清的失败左边也能清（`clear_back`）。
- **接纳队列**（`errors/theories/SubstQueue.v`）：加上两边的队列与票号相同（`QRel`）。`qsubst_skip`、`qsubst_skip_back`、`qsubst_skip_quiet`。
- **含失败的合流**（`errors/theories/SubstFailConf.v`）：`vconfluence_failures_subst` 把 `FailConf.vconfluence_failures` 经模拟搬到新表，做法同 `SubstConclude.v`，新行不用检查。没搬的是失败视图所指的初始状态（`rho`），它读的是幽灵记录。
- **外部读取**（`errors/theories/SubstAsync.v`）：`EProgS` 多一种两边读同一个请求的情形（`ES_Ext`）；只在一侧读不行（`one_sided_read`）。`ecomps_comps` 把扩展表在每个世界下展开成逐行 `CompS` 相关的核心表，于是有 `asubst_skip`、`asubst_skip_back`、`asubst_skip_quiet`。
- **可选依赖**（`theories/Ext/SubstOptional.v`）：逐行 `XCompS` 相关，可选键不能是单侧键。在场集与 `fresh` 两边一致（`present_S`、`fresh_S`），重选在场集保持关系（`recomp_S`）。`xsubst`、`xsubst_back`、`xsubst_quiet`、`xsubst_quiet_back`。只对 `S ⊆ xopt` 检查两边的变体相关也够（`Ext/SubstOptSub.v` 的 `xsubst_sub` 等，不要 `XLocal`）。
- **可选依赖下的失败视图**（`errors/theories/SubstOptionalVF.v`）：`ovsubst`、`ovsubst_back`。

**与 A 组精读方案的出入。** 同形状时不引入 β（两边按同样的顺序取名，β 总是恒等），β 到 S1 才出现；inilog 不记键，`Rel` 只要求初始状态在某个键的 `R` 下相关（`IniR`）；不用度量，只转移有限执行，Leroy 已经指出 star 图对此够用；`TraceR` 允许去掉任何 `L-Step`、`L-Undo`，没有记下去掉的只是跳过步，单步模拟 `Sim` 记下了一部分（`IRun`）。

**还没做的。**

- 活性与恢复精确性只走搬前提的路。经模拟直接搬活性，要给跳过步一个良基的度量；新表的终止已由 `TermWF` 直接给出，不打算做。恢复精确性讲的是执行与它自己的影子状态，换到新表要另一种陈述。
- 失败视图所指的初始状态（`rho`）。要搬它，`Rel` 得让幽灵记录 `inilog` 在 pid 改名下按 R 对应；即使做了，结论也只能是"两边的 `rho` 都与旧表上同一个值按 R 对应"。暂不做。
- 1.6 节说的 EDSL 改写对照：要对每个改写过的插件给出与原插件的关系，但原插件是 TS 代码，不在模型里，暂时只是方向。

## 2. P2 无毛刺

### 2.1 主张

插件运行时，它看到的依赖构成某个时刻真实存在的组合，并且是当前的，不会出现"新的 a 配旧的 b"。FRP 文献把这叫 glitch freedom（[docs/research/incremental.md](../research/incremental.md) 1.4 节）。

### 2.2 现状

动手之前，[docs/research/incremental.md](../research/incremental.md) 的对照表把这一条标为**近似**：

- 每个键只有一个绑定，所以已安装的 fiber 在同一个键上都解析到同一个 pid（`Preservation.v` 的 `WF`；`Ordering.v` 的 `provider_outlives`、`begin_requires_deps`、`step_coherent`）。不会有两个插件分别看到新旧两份 a。
- 但 target 转向之后，在途的 `L-Step` 还可以落地。这是有界的、不能收尾的"旧视图上的执行"。
- `ReachTwice.v` 说明，两个输入同时在途时，依赖者可能先对着一部分新实例、一部分还没离开的旧实例开始加载，随后 divert 重来。

同一份报告的课题 D 提议把 glitch freedom 写成显式定理，2.5 节做了；课题 D 第 2 条（按秩调度时至多一次）见 [LOCALITY.md](LOCALITY.md) 第 3.2 节的 `ReachRank.v`。

### 2.3 陈述草案

安全已经说了"用到的东西都活着"，P2 要补的是"用到的东西彼此一致，而且是当前的"。分成以下几档，证明见 2.5 节：

- **P2c（闭包一致）。** 每个 fiber 上游闭包里的每个键都解析到唯一的、仍然绑定着的 pid。这是 FRP 意义下的 glitch freedom，对任何调度与输入成立。它的内容就是 `WF.wf_view`，由 `held` 守卫维持（第二轮审查 G5）。
- **P2b（落定时一致）。** 系统落定时，每个 Active fiber 的视图恰好由当前绑定组成，并且每个提供者本身也是 Active 的。
- **P2a（激活时一致）。** fiber 变为 Active 时，它依据的就是当前视图。这才是用户关心的那条："插件跑完一遍启动代码、开始对外服务的时候，它所依据的就是现在的世界。"
- **更强的档次。** A 组精读（[综合](../research/close-reading-a/README.md) 第 2 节）加了三档：P2-tvc（每段生命只读一个版本），Fresh（整个上游都是当前的），P2s（读到的是某个串行历史上的一个点）。

### 2.4 难点

- "当前视图"要在 `L-Done` 那一步和 target 比较。target 转向而累加器还没撤销的状态是可达的，所以 P2a 只能对 `L-Done` 那一刻陈述，不能写成每个状态上的不变式。
- 有反应时，累加器上还压着反应的 spawn 项（`ReactConf.v` 的 `eplR`）。结局：`activation_current` 不谈累加器，所以对有反应的组件也成立；累加器与理想轨迹的对应仍由 `Episode.v` 的 `EPInv` 给出。

### 2.5 状态

以下都不用公理。

- **P2c、P2b、P2a**（[theories/Glitch.v](../../theories/Glitch.v)）。上游闭包 `Up γ n k p`：n 的视图里有 (k, p)，或者 n 视图里某个键的提供者的上游里有。
  - `closure_bound`、`closure_coherent`、`glitch_free`：在所有可达状态里，闭包中的每个 (k, p) 都是 k 当前的绑定，拥有者已安装；闭包是函数，跨所有 fiber 都是。对任意调度、任意多个在途输入、含反应都成立。它不说当前性：整个闭包可能都是旧的。`view_coherent`：解析了同一个键的两个 fiber，解析到同一个 pid。
  - `settled_current`（P2b）：落定时从一个 Active fiber 出发，闭包里每个键都可见，沿途每个提供者都是 Active，target 等于视图。
  - `activation_current`（P2a）：`L-Done` 那一步发生时，target 恰好等于视图，视图里每个键都可见。
  - 附带的 `inactive_missing`：落定时，一个没被处置、也没开始的 fiber，一定有某个依赖键根本没有绑定，而不只是提供者没就绪。顺着这个键的提供者往上找，就是"为什么没激活"的缺失键链。
- **P2-tvc，每段生命只读一个版本**（[theories/GlitchTVC.v](../../theories/GlitchTVC.v)）。一段生命是一个事务，视图是它读的版本，累加器是迹。`tvc_reachable`：在任何可达状态里，累加器中依赖键上的每个操作读的都是视图给这个键记下的 pid。Loading、Active 成立，Unloading 也成立，也就是被中止的事务同样一致，这是 opacity 要求而 `EPInv` 没有覆盖的部分。不变式 `TVC` 每一步都保持（`tvc_step`），对服务没有任何假设。`single_version`：同一段生命对一个依赖键的两次操作读同一个 pid；`tvc_bound`：这个 pid 此刻仍是该键的绑定，拥有者是别的 fiber。
- **Fresh，整个上游都是当前的**（[theories/GlitchFresh.v](../../theories/GlitchFresh.v)）。`Fresh`：上游闭包里每个键都在记下的 pid 下可见，沿途每个 fiber 都是 Active，目标等于视图。`fresh_of`、`fresh_begin_of`、`fresh_done_of`：在每个 Active fiber 的目标都等于视图的状态上（`ActCur`），开始加载或激活的 fiber 所依据的视图都是 fresh 的。各种调度类只需证明开始与激活处 `ActCur` 成立：
  - **安全的执行**（[theories/GlitchSafe.v](../../theories/GlitchSafe.v)）：从落定的状态施加一个输入，此后任何一段安全的生命周期执行中（加载失败的 fiber 不持有 spawn 项，`ReachSafe.SafeRun`），不论怎样调度，组件体可以 spawn，都有 `fresh_begin_safe`、`fresh_done_safe`。反应作为单个输入时同样成立（`fresh_begin_react_safe`、`fresh_done_react_safe`）；没有加载失败时有推论 `fresh_begin_nofail`、`fresh_done_nofail`；无 spawn 时是推论 `fresh_begin`、`fresh_done`。
  - **耐心的调度**（[theories/GlitchPatient.v](../../theories/GlitchPatient.v)）：只在没有别的生命周期步可走时才 `L-Begin`（`ReachPatient.Patient`）。起点不必落定，输入可以多个，可以 spawn。`fresh_begin_patient`：开始一个 fiber 时依据的视图是 fresh 的，调度器只需在这一次开始之前等别的生命周期步走完（`fresh_begin_stuck`）。`fresh_done_patient`：执行中开始过的 fiber 激活时也是；"开始过"去不掉，起点上已经在加载的 fiber 可能在上游变了以后才走完加载。
  - **多输入、任意调度时不成立**：`twice_not_fresh`，就是 `ReachTwice.v` 的调度（A 组精读 p2_consistency.md 第 6 节，第二轮审查 G6）。
  - **在真实 Cordis 上测过**（[checker/reach/](../../checker/reach/README.md)）。Cordis 在提供者离开 ACTIVE 时同步通知依赖者（上游 8dece7f `fiber.ts:711-727`、`reflect.ts:383-391`，dsh 9e7a095 `fiber.ts:609-622`、`reflect.ts:368-380`；测于 2026-12-23），目标已失去的 Active fiber 当场转入卸载，所以 `ReachTwice.v` 的反例在 Cordis 上走不出来，含 spawn 的两个 L4 反例里上游也都是当前的。唯一测到的违反在上游的 UPDATING（dsh 的 Cordis 没有这个状态）：更新处理器还没返回时，fiber 的上游重启了它仍然可用，这时插入的依赖者对着它开始并激活。要有更新输入在途才会这样，单输入、落定起点的 Fresh 不受影响。
- **P2s 事务粒度，每段生命在开始加载处串行化**（[theories/GlitchSerial.v](../../theories/GlitchSerial.v)）。一段生命是一个事务，到 Active 算提交，卸载算中止，串行化点是它的 `L-Begin`。`episode_serial`：开始那一步的视图就是目标，读到的每个 provide 都已提交且没有撤回；只要 fiber 一直装着（`Live`），视图就不变（`view_const`），读过的 provide 一个都没被撤回，累加器里依赖键上的每个操作读的都是视图记下的 pid。Loading、Active 与中止后的 Unloading 都成立。
  - 这里的"读到"指视图里的版本（pid），不是存储的值。同一键上别的 fiber 的操作可以穿插进来，包括后来失败并撤销的，所以值层面会读到未提交的写（第二轮审查 G2 的反例用计数器服务）。值层面的 opacity 要靠服务假设，例如同一键上的操作两两可交换，没有证。
  - 这一档一步就能说完，是因为演算里的读是可见的：视图存在 fiber 里，`held` 会查它，撤回要等所有读者先卸载。
- **P2s 输入粒度的历史形式，每个输入在一个切换点生效**（[theories/GlitchCut.v](../../theories/GlitchCut.v)）。把一个输入连同它的传播看成一个事务，在一次执行内部给出切换点，比较的是历史而不是状态。设输入作用在 fiber o 上，输入时的计数器是 t。
  - `restart_cut`：强制重启以后，o 卸载旧生命期间它绑定的每个键的 pid 都小于 t，这期间没有落定的状态，o 也不能再被重启；从卸载结束的那一刻起都不小于 t，以后一直如此。
  - `fresh_cut`：重置、插入、反应 spawn 立刻切换。
  - `restart_uniform`：在每个状态里，任何闭包对 o 的读要么全是旧的，要么全是新的。`restart_settled`：重启以后经过一个落定状态，此后的读都是新生命的。
  - 由此可以**论证**串行次序：输入按切换点排，episode 按开始加载的时刻排，切换只发生一次而且不回退，所以 episode 恰好看到在它开始之前切换了的输入。这一步没有形式化：没有定义输入的次序与"看到一个前缀"，也没有把四条引理拼成一条定理；`restart_cut` 只管 o 自己绑定的键，被连带重载的下游何时切换没有陈述。dispose 不在内。

还没做的是输入粒度的状态形式：把每个 episode 的视图和真实串行执行到达的状态比较。这要跨执行对应 fiber 名与 pid，还要求 episode 在视图相同时行为相同；存储的值经过交错的操作与撤销以后未必相同，大概要假设撤销精确复原。顺序见 [A 组精读综合](../research/close-reading-a/README.md) 第 2 节。

## 3. P3 事件投递

本节原是单独的建模文档 EVENTS.md。E0–E4、E6 已证（3.8 节），E5（两段式分发）没做。结论是：每条有效登记恰好收到一次，只送给 Active；定理 B 对事件总线成立，定理 A 用不上；投递先进先出，处理不保序；在途的事件由反应者的卸载丢弃，但退役之前仍可能被处理。

### 3.1 主张

一个事件发出时，当时 Active、登记了这个事件的每个插件，每登记一次就恰好收到一次；正在卸载或已经卸载的插件收不到。拆成三条：

- **不漏：** 发出时每一条有效的登记都触发一次反应。
- **不重：** 每一条登记至多触发一次，撤销一条登记不会误删别的登记。
- **不送给离开的人：** 已经离开 Active 的 fiber，它的登记不再被分发。

P3 是关于单次执行的性质，不要求合流。两种调度下发出时 Active 的 fiber 本来就可以不同，送达的反应自然也不同。

### 3.2 Cordis 现在怎么做

依据是上游 `8dece7f` 的 `packages/core/src/events.ts` 与 `fiber.ts`（本节最初按 `97234d8` 写，此后改了的名字见括注）。dsh 的 Cordis（`9e7a095`）下面各条的行为相同（按 hook 身份撤销是 U4 搬进来的上游 #242），差别只有三处：登记只要求 fiber 未处置、不在 UNLOADING（dsh `events.ts:357` 的 `assertActive`，`fiber.ts:447-450`）；包装监听器的是 `reflect.bind`（dsh `reflect.ts:459`）；没有 `fiber.signal`。

- **登记。** `ctx.on` 先要求 fiber 在运行（`assertRunning`：LOADING、ACTIVE 或 UPDATING；`8dece7f` 改名为 `assertLive`，上游 `events.ts:356`、`fiber.ts:516-519`），再作为一个效应把 hook 对象放进该事件的 hook 列表（`push`，或 `prepend` 时 `unshift`），返回的撤销函数是 `unregister(name, hook)`。（#478 起 `Context` 上的事件方法 `ctx.on`、`ctx.emit` 等已弃用，仍转发到 `ctx[Context.events]`；新写法是在具体的类上用 `EventEmitter` 与 `EventEmitter.mixin()` 定义事件，登记与分发的逻辑相同。）
- **撤销按 hook 本身。** `unregister` 先把 `hook.removed` 置真，再用 `hooks.indexOf(hook)` 找到它删掉。这是按身份删，不是按回调删。[EventBus.v](../../theories/Services/EventBus.v) 的 `OnByCallback` 与 `on_by_callback_not_witnessed` 对应的是旧版本的 `findIndex(hook => hook.callback === callback)`；在新版本里这个缺陷已经没有了，`EventBus.v` 里按令牌删的 `On` 正好是新版本的模型。
- **分发先取快照，逐个再查。** `_resolve` 用 `filter` 复制出当时的 hook 列表；`emit`、`serial`、`bail`、`waterfall` 依次走这个副本，每个 hook 走到时若已 `removed` 就跳过，`parallel` 也在调用前查（#450 起 `parallel`、`serial`、`waterfall` 弃用，改名为 `emitAsync`、`bailAsync`、`cascade`）。所以分发期间新登记的 hook 收不到这一次，分发期间被撤销的 hook 也不会再被调用。文档注释的说法是 "every matching listener still registered when reached runs"。
- **一个监听器出错不影响其他的。** `emit` 收集异常，最后合成一个 `AggregateError` 抛出；`parallel` 同样。`serial`、`bail` 遇到非空返回值就停，`waterfall` 由监听器自己决定是否调 `next()`。
- **卸载期间仍然收事件。** `_unload` 先等所有依赖它的 fiber 卸载完（注释："the effects of this fiber are only disposed after every dependent has unloaded"），然后才倒序执行效应的撤销函数。监听器的 hook 只在它自己的撤销函数执行时才置 `removed`。中间这段时间，fiber 已经离开 ACTIVE，它的监听器却照常被调用。`reflect.bind` 包装监听器时也不查 fiber 的状态（`8dece7f` 为 `_bind`，上游 `reflect.ts:489-498`）。上游的 `fiber.signal` 在卸载一开始就 abort（上游 `fiber.ts:770-775`），插件可以自己在监听器里查它，但框架不替它挡。
- **加载期间也收事件。** 登记只要求 LOADING 及以后，所以 fiber 在激活函数里登记以后、激活完成以前，发出的事件就会送到它。

结论：Cordis 满足"不重"（按身份撤销），在快照与 `removed` 的意义下满足"不漏"，但不满足"不送给离开的人"，卸载中的 fiber 会收到事件，时间可以很长：它要等全部依赖者卸载完。

### 3.3 演算现在有什么

- **反应。** `O-React n i` 由环境挑一个 Active 的 fiber n，在它下面 spawn 一个运行第 i 个处理器（`reacts (prog c)` 的第 i 项）的子 fiber，并把 `USpawn` 压到 n 的累加器上。`ReactConf.v`（定理 A）、`ReactSurv.v`（定理 B）都把"发生了哪些反应"当作已知。
- **登记。** 登记是对事件键 e 的一次操作：fiber n 在加载时执行 `POp e (On cb)`，服务的 `run` 拿到令牌 `next γ`，结果在 n 的累加器上记成 `UOp e p t g`，其中 t 就是这个令牌，g 是逆（`EventBus.reg_yields`：逆就是删掉自己令牌的那个 hook）。所以每个 hook 的令牌指向唯一一条 `UOp`，也就指向唯一一个持有它的 fiber。
- **登记与反应之间没有联系。** 现在哪条 hook 对应哪个处理器、该触发哪个 `O-React`，都不在模型里。
- **分发在启动期被排除。** `Listeners.v` 只建模登记，`Observe.bus_no_commute` 证明分发一旦进入启动模型，任何可容许的等价都不能让两次登记交换。这只约束启动期（插件在激活时读分发结果）；[EMIT-AUDIT.md](../audit/EMIT-AUDIT.md) 查过 dsh，读结果的分发都在运行期。P3 讲的正是运行期的分发，这一条不构成障碍。

### 3.4 模型

#### 3.4.1 不改核心：发出是一串反应

不给核心演算加新标签。`step` 不变，所有已有定理原样成立。发出写成一个由状态算出来的标签序列：

```
emit_labels γ e : list Label
  = 对 binds γ e 的 hook 列表依次取 (t, i)：
      设 n = holder γ e t（累加器里有 UOp e _ t _ 的那个 fiber），
      若 n 是 Active，产生 OReact n i，否则什么都不产生。
```

`EmitStep γ e γ'` 就是 `run_labels γ (emit_labels γ e) = Some γ'`。理由：

- `O-React` 只在 n 下面加一个 Inactive 的子 fiber、在 n 的累加器上压一个 `USpawn`，不改任何绑定，也不改别的 fiber 的生命，所以按快照逐个执行与一次性执行结果相同。这对应 Cordis 同步 `emit` 的快照语义：分发期间别人走不动（上游 8dece7f `events.ts:171-178`、`:189-193`，dsh 9e7a095 `events.ts:184-193`、`:242-247`）。
- 发出既然只是若干 `O-React`，`ReactConf.react_agree` 与 `ReactSurv.react_survival` 对含发出的执行直接适用，不用重证。
- 回调就是处理器下标：`Cb := nat`，`On i` 登记的是登记者自己组件的第 i 个处理器。fiber 由令牌确定，不必放进回调。

**服务。** 第一版取 `Σ := EventBus nat`，所有键都是事件总线。以后要和别的服务并存，再借 `Services/Layer.v` 一类的组合，或者给 `St Σ` 加一个读出 hook 列表的投影并假设它对 `On`、`Prepend`、逆的行为。

**只送给 Active。** 这一条是模型的选择，与 Cordis 不同（第 3.2 节最后两条）。理由：

- 主张本身要求离开的人收不到。
- 给 Loading 或 Unloading 的 fiber spawn 反应子 fiber，会把 `USpawn` 压在启动轨迹中间或卸载途中，`ReactConf` 的不变式（`eplR`：反应 spawn 只在 Active 累加器的轨迹之上）不再成立。只送给 Active，`O-React` 原有的前提正好够用。

另写一个忠于 Cordis 的变体 `emit_targets_c`（得到的是 (fiber, 处理器) 表，不是标签）：不查 Active，只查 hook 还在。它不能直接用 `O-React` 表示（`O-React` 要求 Active），只用来陈述反例。

#### 3.4.2 两段式分发（以后）

同步 `emit` 里监听器可以再发事件、登记、撤销登记、处置 fiber。要表达这些，得把分发拆开：`O-Emit e` 把快照放进状态里的一个待投递队列，`L-Deliver` 每次取队首，走到时再查 hook 还在、持有者还是 Active，满足就触发反应。这要给 `State` 加字段，所有 `mkState` 都要改，代价大，放到第一版之后，只在需要表达重入时再做。

### 3.5 陈述

下面四条是动 Rocq 之前定下的陈述，每条后面注明实际证成的形式。

#### 3.5.1 登记精确（不变式）

`HookExact γ e`：事件键 e 上的 hook 列表与"仍然有效的登记"一一对应。列表里每个 hook 恰由一个装着的 fiber 累加器里的一条登记持有，那条登记的逆就是删掉这个令牌；反过来，每个装着的 fiber 对 e 的每条有效登记，令牌都在列表里；列表里令牌互不相同。

已证为 `hook_exact`（3.8 节 E1）。按回调撤销的 `OnByCallback` 不保持这一条（`on_by_callback_not_witnessed`），它对应的 Cordis 旧行为已经修掉（上游 2bca227，#242，2026-11-02，首见于 v4.0.0-rc.13；dsh 87fda08，PR #9807，2026-12-04），模型里不提供这个操作。

#### 3.5.2 恰好一次（不漏、不重）

在 `HookExact` 下，发出的反应与 Active fiber 的有效登记一一对应，顺序就是 hook 列表的顺序，`Prepend` 的在前。"不重"由令牌互不相同给出，"不漏"由反方向的包含给出。

已证为 `emit_exact`（3.8 节 E2）。原设想按标签的出现次数陈述，但标签的相等要求组件类型可判定，于是改成"存在一张 (令牌, fiber, 处理器) 表"的形式，它同时给出了顺序。

#### 3.5.3 不送给离开的人

- 对 `emit_labels`：产生的每个 `OReact n i`，n 在发出时是 Active（`emit_only_active`）。由定义直接得到，但下一条说明它不是平凡的。
- 对 `emit_targets_c`（Cordis 的行为）：fiber B 提供事件总线，fiber A 依赖它并登记了监听器，A 还提供一个键给 fiber E。强制重启 A 以后 A 进入卸载，但只要 E 还装着、还依赖 A 的那个键，守卫 `held` 就不让 A 撤销任何一项，包括它的登记；这时发出事件，`emit_targets_c` 送给 A。已证为反例定理 `cordis_delivers_unloading`（3.8 节 E3），它在演算里重现了第 3.2 节说的 Cordis 行为。

#### 3.5.4 与已有定理的连接

原设想：含发出的执行就是含 `O-React` 的执行，定理 A 给出含发出的合流，定理 B 给出哪些发出触发的反应能留到终点，再把"存活反应"换成"发出时有效的登记"来陈述。

结局（3.8 节 E4）：定理 B 成立（`bus_react_survival`、`emit_survival`、`emit_survival_quiet`）。定理 A 的两条服务前提对事件总线都不成立：令牌可见（`bus_not_token_irrelevant`），登记的顺序可见（`regbus_not_commute`）。这不是证法的缺口：hook 列表的顺序本来就是分发的顺序，两次执行登记的顺序不同，终态就真的不同。含发出的合流要另起炉灶，按 hook 的多重集陈述（忘掉顺序与令牌），或者只比较分发的结果，没有做。

### 3.6 对 Cordis 的建议

可以在 Cordis 上直接检验的一条：**卸载先停止接收事件，再撤销登记。** 具体做法是 fiber 离开 ACTIVE 时就把它全部 hook 置 `removed`（或者 `emit` 走到 hook 时检查 `hook.ctx.fiber` 是否仍是 ACTIVE），而不是等全部依赖者卸载完、执行到该效应的撤销函数时才置。（两个 Cordis 都还是旧行为。）

- 现在的行为下，正在卸载的插件仍会处理事件，而上游 fiber 的实例 `_instance` 在卸载一开始就已清掉（上游 `fiber.ts:766`），处理器面对的是拆了一半的插件。
- 加载期间收事件是另一个问题：激活函数里先登记、后完成初始化的插件，可能在初始化完成前就收到事件。是否也要挡住，取决于 Cordis 是否把"登记即生效"当作有意的语义，需要问作者。

### 3.7 步骤

| 步 | 内容 | 结果 |
|---|---|---|
| E0 | `theories/Events.v`：`holder`、`deliver`、`emit_labels`、`EmitStep` | 已做 |
| E1 | 登记精确（3.5.1 节） | 已做：`hook_exact` |
| E2 | 恰好一次、只送给 Active（3.5.2 节、3.5.3 节前半），发出能走完 | 已做：`emit_exact`、`emit_only_active`、`emit_runs` |
| E3 | Cordis 行为的反例（3.5.3 节后半） | 已做：`cordis_delivers_unloading` |
| E4 | 与定理 A、B 的连接（3.5.4 节） | 定理 B 成立，定理 A 用不上 |
| E5 | 两段式分发（3.4.2 节） | 没做：要给 `State` 加字段 |
| E6 | 顺序与订阅区间的边界 | 已做：`emit_order`、`emit_fifo`、`retired_never_runs`、`late_processing` |

### 3.8 进展

**E0–E2**（[theories/Events.v](../../theories/Events.v)）。服务是只有登记的总线 `RegBus`（见 E4）。对组件体的前提只有一条：每次 provide 的初始 hook 列表为空。

- **不变式** `EInv` 是 `WF`、`Recovery.Prov` 加上 `Parts`：操作项的令牌与 pid 小于计数器，令牌在一个累加器内、在不同 fiber 之间都互不相同，每个操作项都是它令牌下记录的操作做出来的（`OpLog`），以及 `HookExact`。不要任何服务假设。
- `hook_exact`：每个可达状态里，每个事件键上的 hook 列表恰是它的有效登记，令牌互不相同。`reg_holder_unique`：一条登记只由一个 fiber 持有。
- `emit_exact`：对绑定着的事件键，`emit_labels` 背后有一张 (令牌, fiber, 处理器) 表，发出的反应就是这张表依次映成的 `O-React`；令牌不重复；三元组在表里，当且仅当那个 fiber 是 Active、没有被处置，并且在当前 pid 下持有这个令牌的一条处理器登记。`emit_only_active` 是它的推论。
- **发出能走完**（第二轮审查 G1）。`deliver` 与 `Active` 都要求反应者没有被处置，与 `O-React` 的守卫一致。`emit_runs`：这次发出的每个处理器编号都有对应的处理器、处理器组件不提供键时，整串反应都能走完。编号有效可以从组件推出（`emit_runs_reachable`）：不变式 `OpSrc` 说累加器里的每个操作项都是所在 fiber 的组件体里的一个操作做出来的，于是只要组件体里的登记都指向本组件的处理器（`HandlersNamed`）即可。不提供键只需对被某个登记点名的处理器要求（`EventsReg.RegQuiet`、`emit_runs_reg`）。`Examples/EmitInFlight.v` 的 `emit_always_runs` 把它用在 3.5.3 节的组件表上。

**E3**（[theories/Examples/EmitUnload.v](../../theories/Examples/EmitUnload.v)）。`emit_targets_c` 照 Cordis 的分发：凡是还登记着的 hook 都调用，不看 fiber 的状态。`cordis_delivers_unloading` 走 3.5.3 节的实例：强制重启 A 以后，E 还装着，A 撤销不了任何一项，它的 hook 还在；这时 `emit_targets_c` 送给 A，`emit_labels` 什么都不送。整条执行用 `vm_compute` 核对。

**E4**（[theories/EventsSurv.v](../../theories/EventsSurv.v)；登记总线 `RegBus` 在 [EventBus.v](../../theories/Services/EventBus.v)）。

- **换服务。** 完整的 `EventBus` 含 `OnByCallback`，它的逆不是逆，服务前提无论程序怎么写都不成立。发出本来就不是组件体的操作（3.4.1 节），所以只留登记：`RegBus` 的 hook 与登记都一样，操作只有 `ROn`、`RPrepend`。
- **定理 B 成立。** `RegBus` 的服务前提都无条件成立：`regbus_well_behaved`；`regbus_inv_uniform`，逆总是去掉自己的令牌；`regbus_shifted`，令牌不同的两次登记可撤销独立。于是 `bus_sinv_run`、`bus_react_survival`：`react_survival` 对总线不要求服务的任何东西，只要 `Above` 良基、起点满足 `TInvW` 与上游落定 `Up`。
- **定理 A 用不上。** 见 3.5.4 节。
- `emit_survival`：从可达状态发出，若某个反应送达时它的上游已落定（`Up`），它的子 fiber 留到静止终点，当且仅当此后没有标签击中它（`Hit`：处置或重启它的上游，或处置子 fiber 本身）；发出的其余部分永远不会击中它。
- `emit_survival_quiet`：从可达的静止状态发出时，不再要 `Up`。不能直接用 `ReactTwo.up_quiet`，因为一次发出是一串反应，第二个反应走的时候状态已经不静止了；改用不变式 `ReactTwo.AU`（每个装着的 fiber 都是 Active，视图等于目标）：静止状态满足它（`au_quiet`），一次反应保持它（`au_react`），由它与 `WF` 得到 `Up`（`up_au`）。前提只多了 `Above` 良基。

**E6，顺序与订阅区间的边界**（[theories/EventsOrder.v](../../theories/EventsOrder.v)、[theories/Examples/EmitInFlight.v](../../theories/Examples/EmitInFlight.v)）。回答[调研报告](../research/literature-properties.md) 2.9 节的两问。

- **投递先进先出。** 一串反应的子 fiber 按反应的顺序取连续的名字（`reacts_run`），所以一次发出的投递按 hook 顺序命名（`emit_order`），先发出的事件的每个投递，名字都小于后发出的事件的每个投递（`emit_fifo`）。`emit_fifo` 只是把模型的构造记下来，它的证明只用计数器单调（第二轮审查 G4）；有内容的是 `emit_order` 与下一条。
- **处理不保序。** 两个已投递、还没开始的处理器子 fiber 可以按任意顺序开始（`begin_other`、`begin_any_order`），后到的事件可能先被处理。同步分发的 Cordis 里监听器在 `emit` 内依次跑完，相当于多了一条调度条件，演算的异步处理器没有它。
- **订阅区间的边界在两处。** 投递在反应者离开 Active 时停止（`emit_only_active`）。在此之前投递、处理器还没开始的事件是在途的，它的去留由反应者的卸载决定：反应者卸载完之前要退役每个处理器子 fiber（`no_child_uninstalled`、`unloaded_no_child`），退役时还没开始的子 fiber 永远不会运行，名字也不会被重用（`retired_never_runs`）。所以在途事件被丢弃，而不是交给已撤销的处理器，也就是报告建议的"以处理时在场为准"。
- **但退役不在离开 Active 的那一刻。** 依赖者还装着时，守卫 `held` 让反应者什么都撤不了，这段时间里处理器子 fiber 照样可以开始。`late_processing` 走 E3 的实例：A 在 Active 时发出事件，两个处理器子 fiber 按 hook 顺序到达；强制重启 A 以后，不读 A 的那个处理器开始并进入 Active，读 A 所提供的键的那个开始不了，因为键的拥有者离开 Active 以后键不可见（`owner_down_no_begin`）。
- **对 Cordis 的意义。** 第 3.6 节的建议在演算里只管到投递。要让卸载开始时在途事件也作废，可以在离开 Active 时就处置反应子 fiber，不等 `held` 放行。

**EDSL 的落实。** EDSL 的程序有了 `emit`（[EDSL.md](../../edsl/EDSL.md) 第 18 节），含义就是 3.4.1 节。EDSL 的运行时（rt.js 与在 Cordis 上的适配层）按第 3.6 节的建议只投递给 Active，并且在反应者离开 Active 时就处置还没开始的处理器子 fiber；处置是输入 `O-Dispose`，所以演算照样覆盖。`late_processing` 那种情形在 EDSL 的运行时里不再出现。

下一步可以是 3.5.4 节含发出的合流的多重集版本，或者 E5。

## 4. P4 重载保留状态

本节原是单独的建模文档 RELOAD.md。R1–R4 与 R6 已证（4.8 节），持久表另见 `Ext/Persist.v`；R5（读写不重启的数据）没做。

### 4.1 主张

重载、更新配置或升级一个插件以后，应当保留的状态还在，并且已经变换成新版本的格式；不该保留的状态（它运行时登记的效应）和从没装过一样。拆成四条：

- **重启不丢数据：** 只重启、不改数据时，新的一段生命读到的持久数据和上一段相同。
- **更新的终态确定：** 数据改了若干次、与生命周期步任意交错，静止以后的状态只取决于每个插件最后一次的数据，与改的时机、中间重启了几次无关。
- **升级按变换走：** 换成新版本时，新版本读到的是旧数据经变换函数 τ 得到的数据；τ 的义务单独陈述。
- **易失部分精确：** 卸载以后，演算跟踪的效应状态和从没装过一样（这就是现有的恢复精确性），持久数据不受卸载影响。

与 P3 一样，P4 不要求在一切写法下合流。第 4.5.3 节给出一种常见写法，两种调度下终态确实不同。

### 4.2 Cordis 现在怎么做

依据是上游 `8dece7f` 的 `packages/core/src/fiber.ts`、`component.ts`（#461 前叫 `registry.ts`）、`reflect.ts` 与 `packages/hmr/src/index.ts`，下面的行号都是上游的（本节最初按 `97234d8` 写）。dsh 的 Cordis（`9e7a095`）结论相同，只保留配置，细节不同：`update` 同步校验，失败时抛 `ValidationError`，没有并发更新，也没有 UPDATING，默认的重启经 `internal/update` 的 waterfall（dsh `fiber.ts:805-829`、`:80-88`）；没有 `registry.replace`，dsh 的 hmr 删掉旧插件、按原配置用新模块重新 `registry.plugin`（dsh `vendor/hmr/src/index.ts:353-375`），fiber 对象不跨热重载保留。

- **更新配置默认就是重启。** `fiber.update(config)` 先用组件的 schema 校验（校验失败则拒绝更新，fiber 不动；#474 起校验可以异步，并发提交的更新里最后一个通过校验的胜出，较早的以 `UpdateSupersededError` 拒绝，fiber.ts:588-599、840-853），记下新配置，再在 UPDATING 状态下走 `update` 事件的 cascade（原 `internal/update` 的 waterfall，已弃用），末尾默认是 `_bump()`：版本号加一，旧的一段生命卸载，按新配置重新执行 apply（fiber.ts:816-821，注释 "the default tail restarts the execution"）。FAILED 的 fiber 接受更新时直接重新加载（fiber.ts:691-693）。
- **就地更新是例外。** 如果当前这段生命登记了 `ctx.fiber.on('update', ...)`（旧写法 `ctx.on('internal/update', ...)`，#478 起弃用，仍转发）并且没有调用 `next()`，实例就留下来，自己处理新配置；这期间它提供的服务照常可用，依赖者不动（config.spec.ts:87-138、service.spec.ts:214-241）。
- **fiber 的身份跨重启保留。** Fiber 对象、`id`（原 `uid`，#470 起与处置状态分开）、`ctx`、`config`、`parent` 都不变（fiber.ts:265、346-347）。效应、子 fiber、实例、它提供的服务都不保留：每次 provide 都新建一个 `Impl` 对象（reflect.ts:354），依赖者提交的视图里记的就是这个对象（fiber.ts:966-974），所以提供者重启，依赖者也重启。
- **替换实现保留配置。** `registry.replace(old, new)` 让每个登记着的 fiber 换成新组件、用原来的配置重新校验并重启（component.ts:315-339、fiber.ts:618-635）；新组件抛错时 fiber 留在 FAILED，不回滚（replace.spec.ts:291-300）。
- **热重载只换模块，不带运行时状态。** hmr 先把新模块全部导入并校验，失败就只恢复模块缓存，这是它唯一的回滚，此时还没碰任何 fiber；然后同步地对每个变了的组件调 `registry.replace`，等各 fiber 落定（index.ts:536-764）。注释："No rollback: a component that fails to apply is left FAILED ... It keeps its parent and config, so the next change to the file retries it."（index.ts:756-758）。hmr 里没有 `dispose(data)`、`accept` 一类把运行时状态交给新模块的机制。
- **核心没有持久化。** core 里没有文件、存储或数据库；持久化完全交给插件。审计里见到的做法有：写配置条目（经 loader，见 EXTENSIONS 2.5 节）、写自己的文件（dsh-agent-compare 启动时读写文件系统）、把状态挂在模块级变量或 `globalThis` 上使它跨插件重载存活（dsh-windows-mcp 的按会话 Map，见 [PLUGIN-AUDIT.md](../audit/PLUGIN-AUDIT.md)）。

结论：Cordis 保留的只有配置，重启、替换、热重载都按"配置不变，其余重来"处理；运行时数据要么写到外部，要么挂在模块外的全局变量上，后者不受框架管理。

### 4.3 演算现在有什么

- **卸载时没有可迁移的东西。** `NoMigration.v` 的 `withdraw_initial`：在组件体里出现的操作良态、逆与状态无关，服务满足 `RevAfter` 时（不要完整提供，也不要有界），提供者撤回 provision 的那一刻，绑定状态 ≃ provide 时的初始状态。演算跟踪的状态全是效应状态，重载以后会原样重建。所以要保留的东西只能放在演算跟踪的状态之外。
- **重启与重置不留痕迹。** `Dynamic.restart_invisible`：插入与处置相同的两段历史，不论中间有哪些重启与重置，静止时终态一致。`back_to_old`：插入再处置，如同没插入。
- **终态等于静态组装。** `Dynamic.static_assembly`（合流一档的前提下）：任意交错的插入、处置、重启以后，终态与只按顺序插入幸存组件的执行一致。`Ext/Orchestrator.v` 的 `self_update` 就是它：自更新（处置旧版本、插入新版本）的终态与直接安装幸存组件一致。
- **持久配置已有一种模型。** EXTENSIONS 2.5 节（`Ext/Emit.v`）把持久配置建成一份输入记录，fiber 可以往里写编排输入。那里的"配置"决定装哪些组件，不是组件读到的数据。

### 4.4 模型

#### 4.4.1 不改核心：数据是组件名的一部分

把一个插件的持久数据并进它的组件名：组件表取 `prog : C × D → Component`，`(c, d)` 是"读到数据 d 的组件 c"。数据通常只影响组件体（启动程序与处理器的程序），但 R1 不要求这一点：`(c, d)` 与 `(c, d')` 可以有不同的依赖与提供，定理照样成立。

于是：

- **重启不丢数据**按构造成立。`O-Restart` 不改组件名，新的一段生命读到的还是 d。这正是 Cordis 的"配置跨重启保留"。
- **更新数据**是一条编排输入 `IUpd i d'`：根 i 的组件名从 `(c, d)` 换成 `(c, d')` 并重启。它编译成 `IDis i; IIns (c, d')`，不改核心。这对应 Cordis 默认的更新路径（重启），差别是 Cordis 保留 fiber 的身份（上游叫 `id`，#470 起与处置状态分开，8dece7f `fiber.ts:262-265`；dsh 叫 `uid`，9e7a095 `fiber.ts:216`、`:269`），这里新插入的根换了名字；终态的比较本来就在改名下（`AgreeL`），不影响陈述。
- **升级**是 `IUpg i c' τ`：根 i 是 `(c, d)`，换成 `(c', τ d)`。同样编译成一次处置加一次插入。新组件可以有不同的依赖与提供，所以升级不能只是重启。
- **不需要新的状态字段。** 数据跟着输入走，演算的状态、规则、四条元定理都不动。

为什么不把数据建成一个服务：服务的状态由效应构成，卸载要撤销；持久数据恰好不能撤销，逆为恒等的写操作不满足 `Witnessed`，第 2 层就失效了。为什么不给 `State` 加一张持久表：那要改 `Prog`（加"读持久表"的原语）、改 `L-Begin`，所有不变式都要重看，代价与 P3 的两段式分发相当，先不做（4.4.3 节）。

#### 4.4.2 运行时写入：写即更新

插件在运行时（反应里）改自己的持久数据，在 4.1 的模型里只能表达为发出一次 `IUpd`，也就是**写即重启**。这与 Cordis 默认的 `fiber.update` 一致（上游 8dece7f `fiber.ts:808-822`，dsh 9e7a095 `fiber.ts:805-841`），也与 EXTENSIONS 2.5 节"fiber 往持久配置写输入"的形状一致：可以直接复用 `Ext/Emit.v`，让 Active 的 fiber 写 `IUpd self d'`。

#### 4.4.3 以后：读写不重启的数据

缓存、会话这类数据，插件在启动时读、运行时写，写了并不重启。要建模它，得给状态加一张持久表 W，给程序加一个读 W 的原语，并记下每段生命读到的版本（类似视图）。4.5.3 节说明这种写法下终态一般不唯一，所以即使建了模，能证的也只是"对固定的 W 合流"和"重启以后读到最新的 W"。

### 4.5 陈述

下面四条是动 Rocq 之前定下的陈述，每条后面注明实际证成的形式。

#### 4.5.1 更新的终态确定（R1）

一串插入、处置、重启、重置、更新与生命周期步任意交错，以静止、无失败结束；把每个幸存的插件换成它最后一次的数据，直接安装这些组件得到的静止状态，与之在改名下一致。推论：改回原值如同没改；两段历史若每个幸存者最后的数据相同，终态一致，与更新的次数、时机、中间重启了几次无关。

已证为 `update_static`、`update_agree`、`update_revert`（`Ext/Reload.v`）。与草案的出入：原设想与按顺序插入幸存者比较，实际只能相差一个排列（更新过的插件，它的根被重新插到了最后），所以借的是编排者扩展的 `dynamic_agree_perm`，而不是核心的 `static_assembly`。

#### 4.5.2 升级（R2）

再允许升级 `IUpg i c' τ`：根 i 从 `(c, d)` 换成 `(c', τ d)`。终态是按 τ 变换过数据的幸存组件的静态组装。τ 的义务按 GJB96 的"有效性"写：τ 把旧版本会读到的数据映成新版本可以从冷启动开始就读到的数据。

已证为 `upgrade_static`、`upgrade_valid`、`upgrade_rollback`。与草案的出入：原设想把有效性当作定理的前提；实际让编译器带上各版本对数据的校验以后（对应 Cordis 用 schema 校验配置），"幸存者的数据都通过所属版本的校验"无条件成立（`survivors_ok`），有效性 `Valid c c' τ` 只用来保证升级生效；没有它时，变换后的数据被拒绝，这次升级不发生，旧版本照常运行。

#### 4.5.3 不重启的写入：反例（R3）

插件 A 启动时读数据 d，按 d 提供一个键；A 的一个反应把 d 改成 d'，但不重启。第一种调度：写入之后有人重启了 A，A 按 d' 重新提供。第二种调度：写入之前重启，之后不再重启，A 仍按 d 提供。两种调度的输入相同，终态不同。这说明"启动时读、运行时写、写了不重启"的数据，其终态取决于重启发生在写入之前还是之后。对插件的要求是二选一：写即重启（4.4.2 节），或者只在反应里读，不在启动时读。

已证为反例定理 `write_no_restart`（`Examples/WriteNoRestart.v`）。

#### 4.5.4 易失部分精确（R4）

现有的恢复精确性直接适用于编译后的执行，持久数据跟着输入走，卸载碰不到它。已证为 `reload_wf`、`reload_recovery` 与 `restart_keeps`（4.8 节）。

### 4.6 对 Cordis 的建议

- **把会被重载读到的运行时数据交给配置或显式的存储服务。** 挂在模块级变量或 `globalThis` 上的状态（审计里的按会话 Map、闸门标志）不受框架管理，热重载、停用再启用以后是否还在、是否一致，取决于模块缓存是否被换掉。
- **区分配置与数据。** 写了要生效的数据（配置）走 `fiber.update`，即写即重启；写了不必立刻生效的数据（缓存），不要在 apply 里读来决定提供什么，否则落入 4.5.3 节的反例。
- **就地更新是另一种语义。** `update` 事件（原 `internal/update`）里不调 `next()` 的监听器让实例带着旧的效应接受新配置，对应 OSGi DS 的 dynamic 策略（[docs/research/components-dsu.md](../research/components-dsu.md) 课题 C5）。它不在本模型里；用它的插件自己负责新配置下效应的正确性。
- **升级失败时保留旧版本可用。** hmr 在新组件 apply 失败时让 fiber 留在 FAILED。若在新版本到达 ACTIVE 之前保留旧版本的配置并能退回（全有或全无的升级），用户不会因为一次坏的升级失去这个插件。演算里对应 `back_to_old` 加 errors/ 的失败。

### 4.7 步骤

| 步 | 内容 | 结果 |
|---|---|---|
| R1 | `prog : C × D → Component`、更新的编译、`update_static` 及两条推论 | 已做 |
| R2 | 升级、校验与有效性 | 已做 |
| R3 | 不重启写入的反例 | 已做 |
| R4 | 易失部分精确的具名推论 | 已做 |
| R5 | 持久表 W 与读原语（4.4.3 节），覆盖读写不重启的数据 | 没做：要改 `State` 与 `Prog`；R3 说明那种写法下终态一般不唯一。按键的持久表与原子升级另由 `Ext/Persist.v` 做了（4.8 节末），运行中的读仍不在内 |
| R6 | 状态表示改变的键：中途换行时迁移状态 | 已做 |

### 4.8 进展

**R1、R2、R4**（[theories/Ext/Reload.v](../../theories/Ext/Reload.v)，放在 `Ext/` 下，因为它用到编排者扩展的 `dynamic_agree_perm`；核心没有改动）。

- **用户输入** `UInput`：`UIns c d`、`UDis p`、`URestart p`、`UReset p`、`UUpd p d`、`UUpg p c' τ`，插件按插入的先后编号 p。指不到活插件的输入丢掉不执行，Cordis 对已处置的插件再处置也是什么都不做。数据通不过所属版本的检查（参数 `ok`）的插入、更新、升级也丢掉，插件保持原样，与 Cordis 拒绝校验失败的更新一致（`8dece7f` 的 config.spec.ts:1043-1072）。
- **编译。** `compile` 把用户输入编译成 `Dynamic` 的输入：更新与升级是处置加插入；重启、重置不改组件名，所以新的一段生命读到的还是原来的数据。执行的含义就是编译结果的 `DRun`，生命周期步可以任意插在中间。
- **幸存者。** `survivors`：还在的插件各带最后一次的数据。`scomps_compile`：编译结果留下的幸存组件是它的一个排列（由表上的不变式 `TInv` 得到）。
- **定理。** R1、R2 的定理见 4.5.1、4.5.2 节，前提是合流一档的那些，与 `Dynamic.static_assembly` 相同。R4 的 `reload_wf`、`reload_recovery` 由编排者扩展的 `orch_wf`、`orch_recovery` 直接得到：可达状态良构，没有安装的 fiber 在效应状态里不留痕迹，前提只是 `RevertibleU`、`Covers`。`restart_keeps`：重启、重置以后插件表不变，也就是数据不变。
- 被拒绝的升级退回旧版本，是第 4.6 节最后一条建议（升级失败时保留旧版本）的静态形式。上游 Cordis（8dece7f）的热重载在新组件 apply 失败时让 fiber 留在 FAILED，不回滚（`packages/hmr/src/index.ts:755-758`）；dsh 自己的 hmr 则回滚并重新登记旧插件（dsh 9e7a095 `packages/boot/hmr/src/index.ts:727-740`）。两者都属于 apply 时的失败，不是数据校验的失败，要到 errors/ 里才能谈。

**R3**（[theories/Examples/WriteNoRestart.v](../../theories/Examples/WriteNoRestart.v)）。只有一个插件 A，用 `RegBus` 当服务：A 加载时读数据 w，按它 provide 键 0，w = 0 时不带 hook，w = 1 时带一个。运行时把 w 从 0 改成 1，不重启 A。持久数据在演算之外，所以一次执行写成两段核心执行的拼接：写入之前按 `prog 0`，之后按 `prog 1`。`write_no_restart`：两次执行的输入相同（插入 A、重启 A、写入），第一次在写入之后重启，第二次在写入之前重启；两次都静止，第一次 A 按新数据提供，第二次仍按旧数据提供，按当前数据冷启动的结果与第一次相同、与第二次不同。执行用 `vm_compute` 核对；执行跨了两张表，所以静止没有经过 `WF`，直接验证。

**R6，数据迁移**（[theories/Migrate.v](../../theories/Migrate.v)，实例 [theories/Examples/MigrateHandle.v](../../theories/Examples/MigrateHandle.v)；核心没有改动）。

- **问题。** R1–R4 的升级都经过重启，效应状态卸掉、按新版本重建，所以从不需要迁移。不重启的换版本是 `Subst.subst_midrun`（1.7 节），它要求旧表与自身相关，也就是表示改变的键不能在已有状态时切换：存储里是旧表示的状态，在途段落的续延和累加器里的逆都按旧表示写。
- **迁移按键给出。** `μ k` 把旧表示的服务状态映成新表示，`μo k` 映输出，`μa k` 把旧代码的操作映成在新表示上做同样事情的操作；`ν k`、`νo k` 是 `μ k`、`μo k` 的左逆。关系取它们的图。对服务的义务只有一条（`HμA`）：`μa k a` 与 `a` 在这两个关系下相关。`migrate γ` 改写状态里所有旧表示的东西：绑定的服务状态、在途段落的续延（`mprog`）、累加器里的逆（换成共轭 `μ ∘ g ∘ ν`）。
- **定理。** `rel_migrate`：任何状态都与它的迁移相关。`migrate_midrun`：在 `prog` 下走过任意一段历史以后迁移，再在与 `prog` 逐行相关的 `prog'` 下继续，与不切换的执行一步对一步地对应，不再要求旧表与自身相关。`migrate_one`：常见情形，换掉一行，其余各行只碰迁移不动的键（`Kept`）。`migrate_observe`：两边接受相同的标签，同时静止、同时落定、同时有失败；迁移不动的键上观察者分不出（`migrate_indist`），迁移过的键上新的一边恰好是 `μ k` 作用于旧的一边。
- **实例。** `SubstHandle.v` 的句柄插件运行到任意一处时切换，存储里已有旧句柄，某段生命可能正握着一个句柄。迁移把私有键整体平移 d（`handles_migrate`、`handles_migrate_keys`）。
- **与第 4.4 节的关系。** 第 4.4 节把持久数据放在演算之外，跟着输入走；这里迁移的是演算之内的效应状态，用在不重启的换版本上。两者互补。
- **没有做的。** 迁移函数要有左逆，所以不能丢信息；服务的每个操作在每个键上都要在新表示上有对应的操作，否则在途段落无法继续，不满足时的退路（只在该插件没有在途段落时切换）没有陈述；形状不同的新版本（一个操作拆成两个）没有和迁移合起来。

**持久表与原子升级。** [theories/Ext/Persist.v](../../theories/Ext/Persist.v)，见 [EXTENSIONS.md](../extensions/EXTENSIONS.md) 第 8 节。持久数据从"跟着输入走的组件名"推进到按键索引的持久表：写入不重启，版本在插入时读表，原子的 `PUpg` 先迁移条目再换版本，拒收时连表都不动（`upgrade_atomic_noop`）。终态与按所读快照冷启动一致（`persist_static`）；最后一次读取之后的写入仍然破坏这一点，与 R3 一致（`ex_stale`）。R5 仍未做。

## 5. 可以由现有定理直接得到的说法

这几条都不是新性质，只是值得写成具名推论或在对外介绍中单独点出，因为它们是最容易向人解释的形式。都已写成定理。

- **能卸干净。** 依次卸载全部插件，落定以后的状态等于什么都没装过的初始状态。
  - `summary_clean`（[theories/Summary.v](../../theories/Summary.v)）：在合流一档的前提下（`ConfHypsU`、`Covers`、`RankInc`，不要 `TotalProv`），插入过的组件都又处置掉了（`scomps ins = []`），以静止、无失败结束的执行里一个 fiber、一个绑定都不剩。只要 `Above` 良基的版本是 `summary_clean0`：不要服务规格、`Covers`、`Bounded`、`TotalProv`，也不要求无失败（审查 I7）；只要无上界的秩的是 `summary_clean0_r`。
  - 证法是 `summary_static` 在 `scomps ins = []` 时的实例：另一侧的执行留在 `init`，而 `AgreeL` 要求每个 fiber 在 `init` 里有对应的 fiber，所以一个 fiber 也不剩；绑定的拥有者都是装着的 fiber（`wf_bind`），所以也不剩绑定。"等于初始状态"指 fiber 与绑定，计数器与两份幽灵日志不回到初值，它们不影响任何规则能否走。
  - 另一种读法从恢复精确性出发（[theories/RecoveryGroup.v](../../theories/RecoveryGroup.v) 的 `recoveryN_exact`、`summary_recovery_group`）：可判定的一组 fiber 都不再装着时，真实存储在 ≃ 下等于一个只跳过这组 fiber 的操作与撤销、其余照做的影子存储。前提与单 fiber 的 `summary_recovery` 相同（`RevertibleU` 与 `Covers`），组里的 fiber 可以按任意顺序卸载。组取全体插件时就是"卸干净"在恢复一档的说法，组取一个插件和它的子 fiber 时是"连同子 fiber 一起卸掉"。合流档的版本是 `RecoveryAfterGroup.recoveryN_from_init_after`、`summary_recovery_group_after`（服务满足 `RevAfterFull G`，不要 `Hind`）；逐键的结论是 `recoveryN_key`、`recoveryN_key_after`。
  - 这一种不能由单 fiber 的定理对插件个数归纳得到：单 fiber 定理的影子执行只是存储上的函数，不是演算的执行。所以不变式改成：每个键上，组内各 fiber 待撤销的逆按某种交错作用于真实值得到影子值（`Tagged`），撤销时用已有的 `pend_commute` 把逆移到表头，不需要新的前提。
- **安装顺序无关。** 已经证明，但不是 `summary_static`（它要求两边 `scomps` 相同，而 `scomps` 是有序表）：排列版本是 `Ext/Orchestrator.v` 的 `install_order` 与 `dynamic_agree_perm`，只对被接受的插入成立，因为冲突的插入先到先得。对外介绍时要带上这个限定。（B/C/D 组精读更正，见 [综合](../research/close-reading-bcd/README.md) 第 2 节。）
- **重启不留痕迹，装了再卸等于没装。** 在 [theories/Dynamic.v](../../theories/Dynamic.v)：
  - `restart_invisible`：两段历史的插入与处置相同，不论中间有哪些重启与重置，静止时的终态都一致。
  - `back_to_old`：插入一个组件再处置它，终态如同从未插入。多个这样的插入、处置成对出现时，就是"全有或全无批次"的终态版本：有成员失败，就把整批处置掉。
  - `errors/` 下允许失败的版本在 [errors/theories/DynamicF.v](../../errors/theories/DynamicF.v)：`vrestart_invisible`、`vback_to_old`。终态里可以有失败的 fiber，两边连失败在内都在改名下一致；前提与 `vdynamic_agree` 相同，其中包括插入的组件都是可插入的（`RootIns`）。
- **撤回之后不再使用。** [theories/NoReuse.v](../../theories/NoReuse.v) 的 `no_use_after_withdraw` 说：一个键的绑定一旦不再带 pid p，此后任何绑定都不会再带 p，任何 fiber 的视图里也不会再出现 (k, p)。依据是 pid 取自计数器、永不复用（`binds_step`）。同一文件还有 `disposed_stays`：disposed 标志不复位。
- **插件只能改它声明的键。** [theories/Integrity.v](../../theories/Integrity.v) 的 `integrity_reachable`，以及任意执行中的归因 `key_blame`。再往细处分，按键规定别人可用的操作，在 [theories/KeyPolicy.v](../../theories/KeyPolicy.v)。两者见 [INTEGRITY.md](INTEGRITY.md)。

## 6. 还没做的

四条的主要定理都已证明。剩下的按建议的先后：

1. **含发出的合流**（3.5.4 节）。定理 A 对事件总线用不上，要按 hook 的多重集或只按分发的结果重新陈述。
2. **P2 输入粒度的状态形式**（2.5 节末）。要跨执行对应 fiber 名与 pid。
3. **两段式分发 E5 与读写不重启的数据 R5**（3.4.2 节、4.4.3 节）。都要给 `State` 加字段，代价大，只在要表达重入或运行中的读写时再做。
4. **P1 的 `rho` 与经模拟直接搬活性**（1.7 节末）。暂不做，理由见那里。
