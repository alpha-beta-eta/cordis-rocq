# 大性质：现有四条之外还缺什么

本文是设计文档。状态截至 2026-12-14：P1 的同形状版本（含按键索引的关系，S0）与跳过私有操作的版本（S1，含 S2 的纯读取与私有 provide）已证，汇总定理的前提能搬到换行以后的表，静止即稳定与合流两条结论也能经模拟直接搬回，errors/ 的失败按视图记录、接纳队列与外部读取三个演算里也成立，含失败的合流也能经模拟搬回，可选依赖的演算里执行也双向对应，加上失败视图也是，见 1.7 节；P2 的五档已证（P2c、P2a、P2b、P2-tvc、单输入下的 Fresh），P2s 已证事务粒度（版本层面）（每段生命在开始加载处串行化）与输入粒度的历史形式（每个输入在一个切换点生效），见 2.5 节；P3 有了建模（第 3 节），其中登记精确（E1）、每条有效登记恰好收到一次且只送给 Active（E2）已证，Cordis 送给卸载中 fiber 的反例（E3）也已写成定理，定理 B 对事件总线成立、定理 A 因令牌与顺序可见而用不上（E4），在静止状态发出时不再要求上游落定；P4 有了建模（第 4 节），其中更新的终态确定（R1：任意交错的更新以后，终态等于幸存插件各带最后的数据直接安装）与升级（R2：幸存者的数据都通过所属版本的校验，变换有效时升级一定生效，被拒绝的升级不生效（编译时丢弃），旧版本照常运行）已证，启动时读、运行时写而不重启的数据会让终态取决于重启时机（R3）也已写成反例，卸载后效应状态精确、重启不改数据（R4）已证。第 5 节"能卸干净"的恢复读法也已证：一组 fiber 按任意顺序卸载以后，存储等于只有组外 fiber 运行的结果（`RecoveryGroup.v`）。

"大性质"指能用一句话向不读证明的人讲清楚的保证。汇总定理 `Summary.v` 已经有四条：安全、活性、恢复精确性、合流。另一个缺口"一次改动、一个坏插件最多影响到哪里"在 [LOCALITY.md](LOCALITY.md) 里，本文不重复。

本文提出四条新的大性质，按建议的先后排列：

| # | 性质 | 一句话 | 要不要先扩模型 | 现有零件 |
|---|---|---|---|---|
| P1 | 可替换性 | 外界看不出区别的两个插件，可以互相替换 | 不用，只是陈述要跨两张组件表 | 同形状版与跳过私有操作版已证：`Subst.v`、`SubstSkip.v` |
| P2 | 无毛刺 | 插件运行时看到的依赖，构成一个一致、当前的组合 | 不用 | `Episode.v`、`Ordering.v` |
| P3 | 事件投递 | 事件不漏、不重，也不会送给已经卸载的插件 | 要：给分发建模 | `Services/EventBus.v`、`ReactConf.v`、`ReactSurv.v` |
| P4 | 重载保留状态 | 重载或升级之后，应当保留的状态还在 | 要：引入持久状态 | `NoMigration.v` |

第 5 节列出两条可以由现有定理直接得到的说法，第 6 节给出建议。

## 0. 现有的四条

| 层 | 一句话 | 定理 | 前提 |
|---|---|---|---|
| 安全 | 用到的东西都还活着；提供者比依赖者活得久 | `summary_wf`；`provider_outlives`、`begin_requires_deps`（`Ordering.v`） | 无 |
| 活性 | 输入停下来以后，系统会静止，并且静止时已经落定 | `summary_live` | 组件义务（有上界的秩；不要 `Bounded`，`TermWF.termination_wf`）；"静止即落定"只要 `Above` 良基（`summary_settled`） |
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

- `CatalogExtension.v`：两张组件表在一个闭合切片上逐行**相同**时，只插入切片内组件的执行，在两张表上结果完全一样。这已经是"跨两张表"的陈述，只是要求逐行相等。P1 要把"相等"放宽为"等价"。
- `Bridge.denote`：把程序解释为 §3 的效应函数，可以作为定义组件等价的一个候选。
- `Episode.v` 的理想轨迹 `Tr`：一个组件单独运行的轨迹只由程序和它解析到的初始状态决定（`tr_done_eq`）。这是第二个候选："对每组初始状态，两组件的理想轨迹逐步等价"。
- `Observe.v`：服务状态上的 `Indist` 是最粗的可容许等价，可以作为结论里"状态等价"的取法。

### 1.4 陈述草案

设 `prog₁`、`prog₂` 两张表只有组件 c 那一行不同，并且 `prog₁ c ≈ prog₂ c`（≈ 待定，见 1.5）。那么：

> 同一串编排输入在两张表上的执行可以一步对一步地对应（互模拟），对应的状态在 c 以外的 fiber 上记录相同，在每个键上服务状态 `Indist`。

由此可以得到推论：在两张表上，安全、活性、合流的前提与结论同时成立或同时不成立；静止终态彼此对应。

### 1.5 难点

- **≈ 怎么定义。** 程序可能 spawn、可能声明反应处理器，子组件也是表里的行。所以 ≈ 应当是组件表上的关系（每一行等价，spawn 与反应的目标也对应），而不是单个组件上的关系。
- **秩与界。** 活性要求的秩（以及步数的数值界要的 `Bounded`）是按行给的。等价的两个组件步数可以不同，所以对应只能是"若干步对若干步"，而不是逐步对应。
- **名字。** spawn 出的子 fiber 按父亲命名（`SpawnConf.CN`）。两边的子 fiber 名字要对得上，否则对应关系要带改名。
- **失败。** 先只考虑等价的两个组件在同样条件下都失败或都不失败的情形，与 errors/ 的扩展分开处理。

### 1.6 收益

- **升级到行为等价的版本，别人感觉不到。** 这是 P1 的直接实例。
- **EDSL 改写的对照可以成为定理的实例。** 15 个改写过的插件现在靠在真实宿主上对照来确认等价；有了 P1，只需对每个插件证明（或检查）组件一级的等价。
- **局部推理。** 与 LOCALITY 的 C-loc 一起，构成"插件作者只需关心自己"的完整说法：C-loc 管坏插件影响不到我，P1 管我换了写法别人看不出来。

### 1.7 状态（2026-12-12）

第一版已证，见 `theories/Subst.v`，实例在 `theories/Examples/SubstOn.v`，不用公理。

**等价怎么取。** 观察者比较服务状态所用的关系 R 是参数，不要求是等价关系。在 R 之上逐层定义：

- 两个操作相关（`OpR`）：在 R 相关的状态上，两者同时失败，或者同时成功，后继状态相关，逆相关（把相关的状态映到相关的状态），输出相等；
- 两个程序相关（`ProgR`）：形状相同，对应的操作相关，提供的初始状态相关，spawn 的组件名相同；
- 两个组件相关（`CompR`）：依赖、提供、处理器列表相同，程序体相关。

两张组件表逐行相关（`forall c, CompR (prog1 c) (prog2 c)`）就是定理的前提。这回答了 1.5 节的第一个难点：≈ 是组件表上的关系，spawn 与反应的目标按名字对应，因为两张表用同一套名字。

**证明了什么。**

- `step_rel`：从相关的状态出发，同一个标签在两张表上同时可用或同时不可用，后继状态仍然相关（`Rel`）。`Rel` 要求名字计数器相同；每个 fiber 的组件、父亲、撤除标记、生命周期形状、视图都相同，程序相关，撤销项相关；每个键的绑定 pid 与拥有者相同，服务状态相关；初始状态记录相关。所有规则都包括在内，含 spawn、反应与编排输入。
- `run_rel`、`run_init`、`run_same_labels`：上面一条推广到任意标签序列。从初态出发，两张表接受的执行完全相同，一步对一步。
- `rel_quiet`、`rel_settled`、`rel_nofailed`：相关的两个状态同时静止、同时落定、同时无失败。
- `opr_admissible`、`rel_indist`：R 自反并且每个操作与自身相关时，R 是 `Observe.v` 意义下可容许的等价，所以对应键上的两个服务状态对任何观察者都不可区分（`Indist`）。
- `subst_one`：只换一行时的形式，未改动的行由自反性与自身相关（`compr_refl`）。`subst_one_wb`：R 取服务的 ≃、未改动的行用到的操作良态时，这些操作都与自身相关（`wb_opr`、`progr_wb_used`），于是只需检查换上去的那一行与原来的相关。
- 实例 `subst_prepend`：监听器服务按置换比较状态（启动模型里分发不在内，见 3.2 节），于是追加回调（`LOn`，Cordis 的 `push`）与前插回调（`LPrepend`，`unshift`）是相关操作。一个插件的程序把所有追加都改成前插以后，任何执行都与原来一步对一步地对应。

"其余插件观察到的一切不变"体现在两处：一是所有 fiber 的生命周期形状与视图逐步相同；二是每个操作在两边的输出在 `O k` 下相关，所以未改动的插件在两边沿同一条分支继续；未改动的行只碰公共键（`Pub`，`subst_one` 的前提）时，这些输出相等，状态对任何观察者不可区分（`rel_indist`）。`subst_midrun` 本身对任意 R、O 成立，取全关系时它不说明外界看不出区别（第二轮审查 S2）。

**与 1.4 节草案的出入。** 草案设想"若干步对若干步"。第一版要求形状相同，于是对应是一步对一步，1.5 节的"秩与界"和"名字"两个难点都不出现：步数相同，spawn 的子 fiber 在两边得到同一个名字。代价是覆盖面：同一件事用不同步数完成的两种写法（一个操作拆成两个、多一次无效读取）不在第一版内。

**中途换行（2026-12-13）。** `subst_midrun` 说：在 `prog` 下走过任意一段历史之后，后面的执行无论接着在 `prog` 下走，还是换到逐行 `CompR` 相关的 `prog'` 下走，都到达相关的状态。在途的段落走完旧的续延，新的段落用新的 body，这就是 kGraft 的惰性切换。它推广了 `catalog_switch`，后者要求两行相同。证明先用 `rel_reachable`（可达状态与自身相关），再用 `run_rel`。

**按键索引（S0，2026-12-13）。** `Subst.v` 已改写为按键索引的版本，第一版成为它的实例。

- 关系变成两族：`R k` 比较键 k 上的服务状态，`O k` 比较键 k 上操作的输出。`OpR k` 只要求输出 `O k` 相关，不要求相等；`ProgR` 里两个续延在 `O k` 相关的输出上相关即可。
- 公共键（`Pub k`）：`R k` 自反，`O k` 相关的输出相等，每个操作与自身相关。只碰公共键的程序与自身相关（`progr_refl`，条件写成语法上的 `OnKeys Pub`），不论它怎样使用输出。
- `subst_one` 的前提相应变成：被换的那一行相关，其余各行与自身相关（`CompR`）；只碰公共键是一个充分条件（`compr_refl`）。公共键以外的键上，两边可以用不同的表示，只要别的行不碰它，或者碰它的方式与自身相关。`rel_indist` 只对公共键陈述。
- `subst_midrun` 多了一个前提：旧表与自身相关。表示改变的键不能在运行中途直接切换，已有的状态要先迁移，这属于 P4。迁移已证（`Migrate.migrate_midrun`，12-15，见 4.8 节 R6）：按键给出状态、输出与操作的迁移，切换时改写存储、在途续延与累加器里的逆，此后与不切换的执行逐步对应，不再要求旧表与自身相关。
- 第一版是 `R k` 取同一个 R、`O k` 取相等的实例：`subst_one_uniform`、`subst_one_wb`，`SubstOn.v` 改用这一形式，内容不变。
- 新实例 `theories/Examples/SubstHandle.v`：一个插件在私有键上分配句柄，两个版本分别从偏移 0 与 d 取号。任何对所有键一样、要求输出相等的关系都不能把两者联系起来，因为句柄不同；按键索引就很直接：私有键上状态与输出都差一个平移 d，公共键上取相等。于是 `subst_handles` 说两张表的执行一步对一步地对应，`handles_public` 说公共键上的状态两边相同、私有键上差一个平移。这是 Mitchell 的表示无关性，落在插件的私有状态上。

与 A 组精读的 S0 方案相比有两处出入：

- **没有引入 β。** 同形状时两边按同样的顺序取名，β 总是恒等，引入它只是空架子。β 留到 S1，私有操作跳过以后两边取名的顺序才开始不同。
- **inilog 不记键。** inilog 按 pid 索引，不知道 pid 属于哪个键。`Rel` 里只要求初始状态在某个键的 `R` 下相关（`IniR`）。inilog 是幽灵记录，没有规则读它，这样陈述够用。

**跳过私有操作（S1，2026-12-13）。** 见 `theories/SubstSkip.v`，实例在 `theories/Examples/SubstCounter.v`，不用公理。

- **程序关系。** `ProgS` 在 `ProgR` 之外多两个构造子：一侧多做一次操作，另一侧不动。被跳过的操作要满足三条：
  - 键是这个 fiber 在本次加载里自己提供过的，并且不在它的依赖里。`ProgS` 的下标 H 记录已经提供过的键。这样 fiber 以拥有者的身份碰这个键，别的 fiber 碰不到；所有权由 `WF` 的 `wf_uprov` 给出（`owned`）。
  - 操作不失败。
  - 操作和它的逆都不破坏与另一侧状态的关系（`SkipL`、`SkipR`）。

  撤销表的关系 `AccS` 相应允许一侧多出这些操作的撤销项。
- **改名。** 跳过的一步只在一侧取 token，此后两侧的名字全部错开。关系里因此带一个部分双射 β，关联两侧在对应步骤上取得的 fiber 名与 pid。token 不进 β，代价是相关的操作对任意两个 token 都要相关（`OpR`），公共键上的操作必须与 token 无关。遍历全部名字的派生量（`relied`、`has_child`、`conflict`）经 β 搬到另一侧（`names_S`），为此 `Rel` 要求 β 覆盖两侧所有现存的 fiber。
- **单步。** `step_sim`：左侧走一步，右侧先补走若干内部步（被跳过的操作或它的撤销），然后要么不再走（左侧这一步本身就是跳过），要么走一个在 β 下对应的标签。β 只增不减。这是 Leroy 的 star 图。
- **执行。** `run_sim`、`subst_skip`：左表的每个执行都有右表的一个执行与之对应，终态相关；去掉全部 `L-Step` 与 `L-Undo` 以后（不只是被跳过的那些），其余标签逐个对应（`TraceR`）；实质内容主要在终态的 `Rel` 上。
- **反方向。** `subst_skip_back`：把关系读反（`comps_flip`），再用同一条定理。不需要状态上的翻转引理。
- **只换一行。** `subst_one_skip`：被换的那一行与新行 `CompS` 相关，其余各行与自身 `CompS` 相关，则两个方向都成立。
- **对应的状态同意什么。** `rel_nofailed`：同时有失败或同时没有。`rel_indist`：公共键上的状态对任何观察者都不可区分。`rel_settled`：同时落定或同时不落定。`settled` 只允许 Inactive 与 Active 的 fiber，它们不欠内部步，所以不用追平。
- **追平（2026-12-13）。** `quiet` 不再同时成立：右侧一个正在卸载的 fiber，可能还压着被跳过操作的撤销项。`catch_up` 说，左侧静止时，右侧只走内部步就能到达静止状态，并且仍然相关。证明分三步：
  - 静止状态里没有 Loading 的 fiber：`LStep` 与 `LDivert` 总有一个可用（`loading_not_quiet`）。
  - 对每个正在卸载、左侧没有被 `held` 挡住的 fiber，把右侧表头的跳过项逐个撤销（`fiber_catch`），再对全部名字依次做（`all_catch`）。
  - 表头不再有跳过项时，右侧每条生命周期规则可用，左侧对应的规则也可用（`quiet_transfer`）。

  `subst_skip_quiet` 把它们合起来：左表的一个执行停在静止状态，右表就有一个对应的执行也停在静止状态，两者同时落定或同时不落定。
- **纯读取（S2，2026-12-13）。** `PS_ReadL`、`PS_ReadR`：一侧可以多做一次纯读取，键不限，依赖的键也可以，条件是另一侧下一步是同一个键上的操作。纯读取指这次操作及其撤销都让关系保持在原处（仍是 `SkipL`、`SkipR`），公共键上就是不改状态。它和 S1 的跳过不同，可能失败：键解析不到时就失败。但这时另一侧同一个键上的操作也解析不到，两侧同时失败。两侧对同一个键的解析在 β 下对应（`resolve_op_S`），键解析得到时跳过一定成功。跳过的读取和 S1 的跳过一样，只在一侧留下撤销项（`AccS`），追平与其余定理原样成立。
  - 实例 `subst_polled`：插件先读依赖的计数器、再改写它，与只改写的版本可以互换。读的是依赖键，S1 管不到。
- **私有 provide（S2，2026-12-13）。** 关系多一个参数 `G`，指出哪些键是**单侧键**：每一侧的绑定各自成立，不与另一侧配对。单侧键的 provide 一律跳过（`PS_ProvL`、`PS_ProvR`），单侧键上的操作也一律跳过，任何组件都不依赖单侧键（写进 `CompS`）。于是一侧可以 provide 一个另一侧从不 provide 的私有键。
  - **单侧绑定。** `r_bind` 对单侧键只要求一元的条件：状态与另一侧的某个状态相关，pid 不在 β 里（`BindR`）。这就是一元不变式，不用另立参数：被跳过的操作和它的撤销本来就保持这一条。pid 不在 β 里由 `r_glt1`、`r_glt2` 维持：单侧绑定的 pid 小于计数器，β 往后加入的名字都更大。
  - **撤销项与卸载。** 单侧 provide 的撤销项只在一侧（`AS_provL`、`AS_provR`）。视图里的 pid 都在 β 里，所以没有人解析单侧的 pid（`relied_free1`），这一项不会挡住卸载（`held_S`）。这需要撤销表里单侧键的 pid 不在 β 里（`FreeL`、`FreeR`），由 `WF` 推出（`free_of1`）。它与 β 反单调，不能放进 `AccS`，所以作为前提传给撤销与追平的引理。
  - **回合里 provide 过的键分两侧记。** `ProgS` 的索引从一个集合变成两个，每侧各一个，`HOK` 把它们和撤销表对上。单侧键还要反方向的一条：撤销表里有它的 provide 项，就一定记在集合里。单侧 provide 的前提是这一侧还没 provide 过，于是撤销表里没有这一项，而 `WF` 说只有本 fiber 可能绑定这个键，所以它没有绑定，provide 一定成功（`unbound`）。
  - **代价。** 其余各行要与自身 `CompS` 相关；只碰共享键（`Shared`：公共且不是单侧键）、也不依赖单侧键是一个充分条件（`comps_self`）。`rel_indist` 多一个前提：键不是单侧键。追平与静止的定理要两侧的 `WF`，从初始状态出发的执行自动满足。
  - 实例 `subst_bare`：带计数器的版本 provide 私有键并维护它，另一个版本根本不 provide 这个键。原来的 `subst_counter` 也改用单侧键：两边各自 provide，互不配对。
- **汇总定理的前提（2026-12-14）。** `SubstSummary.v`：换掉一行以后，汇总定理的哪些前提能从旧表搬到新表，新行还要自己检查什么。
  - **秩。** 新表的 `Above` 含在旧表的里面（`above_back`）：依赖与提供逐行相等，`ProgS` 从不跳过 spawn，新体里的 spawn 在旧体里也有（`spawnin_back`）。秩和它的界原样搬过去。
  - **`Bounded`。** 搬不过去。一侧可以多走被跳过的步，`ProgS` 对多走几步没有上界：操作下面的跳过可以随输出不同而不同。不过新表也用不着它：12-21 起终止不要有界（`TermWF.termination_wf`），`Obligations` 只是秩加上界，`obligations_subst` 只要旧表的秩与上界，新行什么都不用查。静止即落定只要旧表 `Above` 良基（`summary_settled_subst`），合流只要旧表的秩（`rankinc_subst`）。
  - **`TotalProv`。** 非单侧键搬得过去（`adp_forth`）：配对的 provide 两侧都有。单侧键可能只有一侧 provide，新行自己检查（`totalprov_subst`）。12-21 起合流不要 `TotalProv`，`summary_confluence_subst` 也就不要这一项。
  - **`Covers`。** 两个旧行之间的操作对已经覆盖；涉及新行操作的对要重新检查（`NewPairs`、`covers_subst`）。新行的操作是别的操作，没有什么把它们和服务上的关系 `G` 联系起来。
  - **服务的两档**（`Revertible`、`ConfHyps`）只讲服务，不用搬。
  - **输出关系上的两个条件。** 新侧的每个输出都与旧侧的某个输出相关（`OSurj`），且输出类型非空。有了它们，新体的每条路径都能追回旧体的一条路径。
  - `summary_live_subst`、`summary_recovery_subst`、`summary_confluence_subst` 把它们合起来：旧表满足汇总定理的前提，新行通过上面几项检查，新表就有活性、恢复精确性与合流。被换掉的旧行不必满足它自己的配对（`Covers` 只要求两行都不是它的配对，`OldPairs`），新行也不必有界；秩（以及需要时的 `TotalProv`）仍包括旧行，新行的边与 provide 要经它搬回（`above_back`、`adp_forth`）。
  - 实例：只改写的版本通过新行的检查（`plain_checks`）。完全不 provide 私有键的版本通不过：它声明了这个键却从不 provide，`TotalProv` 不成立（`bare_not_total`）。12-21 起合流不要 `TotalProv`，这已不挡合流；它的结论也能经模拟搬过去，见下一条。
- **汇总定理的结论（2026-12-14）。** `SubstConclude.v`：不搬前提，把新表的执行追回旧表（`subst_skip_back`），在旧表上用汇总定理，再把结论经关系带回来。新行什么都不用检查：不要界，不要 `TotalProv`，也不要新的操作对。也不要 `OSurj`。
  - **由输入驱动的执行。** 合流讲的是 `Dynamic.DRun`：生命周期步随处可走，输入按顺序。`drun_sim` 是这种执行的模拟：同样的输入，插入取到的根名单在 β 下逐个相关。插入要一步对一步（`insert_sim`，补在 `SubstSkip.v`），这样新取的两个名字恰好被 β 连起来。再加上追平（`catch_up`），新表一次以静止结束的执行，对应旧表一次以静止结束的执行（`drun_back`）。
  - **静止即稳定**（`settled_back_wf`）：旧表的 `Above` 良基（有上界的秩给出它；`settled_back` 是活性义务下的推论），新表可达的静止状态就是稳定的。由 `rel_settled` 带回来。
  - **合流**（`confluence_back`）：旧表满足合流的前提（`ConfHyps`、`Covers`、秩；不要 `Bounded`、秩的上界与 `TotalProv`），新表从同样输入出发、以静止且无失败结束的两次执行，在共享键上一致（`AgreeOn`）。`AgreeOn` 就是 `SpawnConf.AgreeL`，只是后三条只对共享键要求，状态的比较换成观察下不可区分（`Observe.Indist`）。根的标签由 `slab_F2` 带过 β；子名要求 spawn 的顺序被 β 保持（`accs_spawns`：`AccS` 从不跳过 spawn 项）。
  - **为什么只在共享键上。** 单侧键的绑定两边不必对应，bare 版的表里根本没有这个绑定。共享键上两边的状态之间隔着 `R`，所以得到的是不可区分而不是 `≃`：旧表的两个终态之间是 `≃`，再由 `ConfHyps` 里的良态（`wb_indist`）化成不可区分，两头各接一段 `R`（`Pub` 推出 `R k` 蕴含不可区分）。
  - 实例 `bare_conclusions`：旧表满足汇总定理的前提时，不 provide 私有键的版本的表也有静止即稳定与公共键上的合流。第二轮审查（S1）发现原先的计数器服务因为 `Put` 的逆依赖状态而对任何关系都不满足 `ConfHyps`，合流这一半是空真的。现在去掉了从未用过的 `Put`，`Incr` 的输出改为常量，两次增量连同输出都可交换（`counters_confhyps`）；`bare_instance` 给出一张满足全部前提的具体表（公共键的提供者、带计数的插件、另一个写者，都做增量），`bare_runs` 算出换行以后的表确实运行，公共键上两次增量都落下。
- **失败按视图记录（2026-12-14）。** `errors/theories/SubstVF.v`：errors/ 的 `ViewFail` 演算里每个 fiber 还记着上次卸载时的视图（`fview`），目标变了以后运行时清掉旧的失败（`VClear`）。可替换性在这里同样成立，关系是 `SubstSkip.Rel` 加上一条：对应 fiber 记下的视图在改名下对应（`FR`）。
  - **三种步。** 卸载：右边先撤销被跳过的项，视图不变，再从相关的视图卸载（`unloaded_stepV`，补在 `SubstSkip.v`）。清除：两边的失败、记下的视图和目标都对应（`target_is_S`），所以两边都能清，重置一步对一步（`reset_sim`）。其余的步用 `step_sim`，两边都不记视图；一侧新出现的 fiber 另一侧也是新的，还没有记下的视图（`fr_step`，用 `Ordering.new_fiber`）。
  - **结论。** `vsubst_skip`、`vsubst_skip_back`：两张表的执行双向对应。`vrel_failed`：对应的状态在对应的 fiber 上失败，错误标记相同，记下的视图在改名下对应。`vsubst_skip_quiet`：左边以静止结束的执行对应右边一次也以静止结束的执行；右边还能清掉的失败，左边也能清（`clear_back`），所以追平以后右边也没有可清的失败。和 `vquiet_current` 合起来：两边静止时失败一一对应，并且都在当前目标之下。
- **接纳队列（2026-12-14）。** `errors/theories/SubstQueue.v`：errors/ 的 `Queue` 演算里，与已退役 fiber 冲突的组件排队等候，而不是被拒绝。可替换性在这里同样成立，关系是 `SubstSkip.Rel` 加上两边的队列与票号相同（`QRel`）。
  - **队列的判断两边一致。** 入队看的是提供的键（两张表逐行相同）和哪些 fiber 已退役（`Rel` 的 `FibS` 让对应 fiber 的 `disposed` 相同），所以 `live_conflict_S`、`qconflict_S`。
  - **三种步。** 入队与撤回：一步对一步，标签相同。接纳：就是核心的 `O-Insert`，由 `insert_sim` 一步对一步，两个新名字被 β 连起来。其余的核心步用 `step_sim`。
  - **结论。** `qsubst_skip`、`qsubst_skip_back`：两张表的执行双向对应，终态的队列相同。`qsubst_skip_quiet`：左边以静止结束（没有生命周期步，也不能接纳）的执行，对应右边一次也以静止结束的执行；追平用核心的 `catch_up`，接纳与否由 `conflict_S` 带过来。
- **含失败的合流（2026-12-14）。** `errors/theories/SubstFailConf.v`：`FailConf.vconfluence_failures` 经模拟搬到换行以后的表，做法同 `SubstConclude.v`，新行什么都不用检查。
  - **结论**（`vconfluence_failures_subst`）：新表从同一个可达状态出发的两次以静止结束的生命周期执行，在同样的 fiber 上失败，标记相同；fiber、组件与活性相同；两边都绑定的键（非单侧键）拥有者相同。
  - **证法。** 把两次执行都追回旧表（`vsubst_skip_back`，再反向用 `vrun_sim`，最后 `vcatch_up` 让旧表的执行也静止结束），在旧表上用 `vconfluence_failures`，再经两份改名带回来（`confluence_failures_back`，对旧表的要求写成 `OldConf`）。两次执行的改名可能在起点以后新取的名字上不同；旧表的生命周期执行不取新名字（`Classify.vlrun_static` 的 `Static`），所以有关的 fiber 上两份改名都等于起点的改名（`link`）。
  - **没搬的。** 原定理还说失败时的视图指向同样的初始状态（`rho`），它读的是幽灵记录 `inilog`，关系不管幽灵记录，所以没有带过来。
- **外部读取（2026-12-14）。** `errors/theories/SubstAsync.v`：errors/ 的 `Async` 里程序可以读外部世界（`EExt e κ`），外部世界固定时扩展表展开成普通的核心表。所以问题落在扩展程序上：两个扩展程序什么时候在每个世界下都展开成 `ProgS` 相关的程序。
  - `EProgS` 是扩展程序上的 `ProgS`，多一种情形：两边读同一个请求，对每个回答都继续相关（`ES_Ext`）。同一个世界给两边同样的回答，或者两边都被拒绝、一起失败（`eprogs_unfold`）。
  - 只在一侧读不行（`one_sided_read`）：世界拒绝时这一侧失败，另一侧照常结束。
  - `ecomps_comps`：逐行 `ECompS` 相关的两张扩展表，在每个世界下展开成逐行 `CompS` 相关的核心表，`SubstSkip.v` 及建在它上面的结论都直接适用，例如 `asubst_skip`、`asubst_skip_back`、`asubst_skip_quiet`。世界按组件给，两边相同：替换改变的是组件怎么写，不是外部怎么回答。
- **可选依赖（2026-12-14）。** `theories/Ext/SubstOptional.v`：两张带可选依赖的组件表（`Ext/Optional.v`），逐行 `XCompS` 相关：必需、可选、提供的键与反应相同，对每个在场集 `S`，两边的变体 `xbody _ (∈ S)` 按 `SubstSkip.v` 相关；可选键不能是单侧键。
  - **扩展规则读的比核心多。** `X-Begin` 按哪些可选键可见来选在场集，`X-Step`、`X-Divert`、`X-Leave` 要问在场集是否仍是当前的（`fresh`）。非单侧键的可见性在相关状态上两边一致（`SubstSkip.visible_S`），所以在场集与 `fresh` 两边一致（`present_S`、`fresh_S`），重选在场集保持关系（`recomp_S`）。
  - **右边的内部步也要是扩展步。** 内部 `L-Step` 只在 fiber 的在场集仍是当前时才是扩展步。为此 `SubstSkip.Sim` 现在记下每个内部步做了什么（`IRun`）：内部 `L-Step` 只为对上左边的 `L-Step` 而走，在对应的 fiber 上，不改任何键的可见性与任何 fiber 的组件（`Frame`）；内部 `L-Undo` 只为对上 `L-Undo`、`L-RetireChild`、`L-Unloaded` 而走。于是对应的 fiber 一路保持当前（`irun_x`）。改动只加在 `Sim` 的末尾，下游四处取用 `step_sim` 的地方各多一个下划线。
  - **变体只读可选键时**（`XLocal`），只需对 `S ⊆ xopt` 的在场集检查两边的变体相关（`Ext/SubstOptSub.xcomps_sub` 由此推出 `XCompS`）。不加 `XLocal` 也行（12-21，`Ext/SubstOptSub.v`）：只要两边变体对 `S ⊆ xopt` 相关（`XCompSub`），从 init 出发的结论都成立（`xsubst_sub`、`xsubst_quiet_sub`、`xsubst_back_sub`、`xsubst_quiet_back_sub`）。证法不动模拟，改表：把每行规范化（`xnorm`，在 T 处的变体取原变体在 `filter T xopt` 处的值，`xcomps_norm`），从 init 出发的执行只经过规范行，两张表在这些行上相同，经 `CatalogExtension` 搬运。`xstep_sim` 本身仍对全部 `S`：它从任意相关状态出发，那里 fiber 的在场集可以任意。
  - **结论。** `xstep_sim`、`xrun_sim`、`xsubst`：左表的每次扩展执行都对应右表的一次扩展执行，终态相关，标签对应；`xsubst_back` 是反方向（`xcomps_flip`）。在场集变了的 `X-Divert`、`X-Leave` 两边同时走（两边的 `fresh` 相同），其余标签按核心的 `step_sim`。
  - **以静止结束**（`xsubst_quiet`、`xsubst_quiet_back`）：左边以扩展的静止（`xquiet`）结束的执行，对应右边一次也以扩展的静止结束的执行。三步：扩展的静止推出核心读法下的静止（`xquiet_core`；核心能开始的 fiber，重选在场集以后扩展也能开始，`OptProgress.begin_recomp`；在场集过时的 Loading 或 Active fiber 可以走扩展的 divert 或 leave）；追平只走 `L-Undo`（`SubstSkip.catch_up_undo`，原来的 `catch_up` 由它推出），扩展照核心的规则读这一步；右边追平到核心静止以后，扩展的静止由左边带过来（`xquiet_transfer`：`X-Begin` 经 `recomp_S` 与 `target_S`，过时的 divert、leave 经 `fresh_S`）。
- **可选依赖下的失败视图（2026-12-14）。** `errors/theories/SubstOptionalVF.v`：`OptionalViewFail.v` 原先只给了几种单独的转移，现在合成一个演算（`ovstep`）：核心标签走可选演算的步，`L-Unloaded` 另记下卸载时的视图，`VClear` 是 `clear_failure`。逐行 `XCompS` 相关的两张表，执行双向对应（`ovsubst`、`ovsubst_back`），关系是 `Rel` 加上记下的视图在改名下对应（`SubstVF.FR`）。
  - 卸载：用核心的 `unloaded_stepV`。右边追平的步都是 `L-Undo`（`SimU` 现在记下了这一点），可选演算照核心的样子走。
  - 清除：判断用的是下一次启动时会选的视图，它等于重选在场集以后的核心目标（`OptTermination.bt_recomp`），所以两边对应（`clear_S`，由 `recomp_S` 与 `target_is_S` 得到），两边一起清除。
  - 其余的步用 `SubstOptional.xstep_sim`；一侧新出现的 fiber 另一侧也是新的，还没有记下的视图（`fr_x`）。
- **实例。** 插件在私有键上维护一个计数器，工作前后各加一次；另一个版本提供同一个键，但从不碰它。两者形状不同，后者少走两步，也少取两个 token。`subst_counter` 说两张表的执行双向对应，`counter_public` 说公共键上的状态两边相同，失败同时发生。插桩对外不可见。

与 A 组精读方案的出入：

- **没有度量。** 只转移有限执行，Leroy 已经指出 star 图对此够用。
- **内部标签只按形状认。** `TraceR` 允许去掉任何 `LStep`、`LUndo` 标签。证明里只有跳过步会被这样去掉，但 `TraceR` 的陈述没有记下这一点；单步模拟 `Sim` 现在记下了一部分（`IRun`，见上面"可选依赖"一条）。终态之间的 `Rel` 是精确的。
- **规模。** 含追平共 1634 行，加上纯读取 1770 行，再加上私有 provide 2283 行，在估计的 1900–2750 行之内。

**还没做的。**

- 活性与恢复精确性只走前提的搬运（`summary_live_subst`、`summary_recovery_subst`），结论本身在新表上已经成立，所以不算缺口，只是证法不同。经模拟直接搬的路不打算走：活性的前一半（没有无穷执行），新侧被跳过的步对应旧侧的零步，模拟不排除新侧只走跳过步的无穷执行，要给跳过步一个良基的度量；现在新表的终止由 `TermWF` 直接给出（程序本身良基，不要 `Bounded`），也就用不着这条路；恢复精确性讲的是执行与它自己的影子状态，换到新表要另一种陈述。
- errors/ 的各演算都有了可替换性（失败按视图记录、接纳队列、外部读取、可选依赖下的失败视图，见上面各条）；含失败的合流已经搬过去，但不含失败视图所指的初始状态（`rho`，读幽灵记录）。要搬它，`Rel` 得加一条幽灵记录 `inilog` 在 pid 改名下按 R 对应，并在 `step_sim` 的每种情形里证它保持；单侧的私有 provide 在一侧记下初始状态、另一侧没有，要另外处理。即使做了，结论也只能是"两边的 `rho` 都与旧表上同一个值按 R 对应"，R 不是函数时推不出新表上相等。所以暂不做。
- 1.6 节说的 EDSL 改写对照：要对每个改写过的插件给出与原插件的 `ProgR`，但原插件是 TS 代码，不在模型里，这一条暂时只能是方向。

## 2. P2 无毛刺

### 2.1 主张

插件运行时，它看到的依赖构成某个时刻真实存在的组合，并且是当前的，不会出现"新的 a 配旧的 b"。FRP 文献把这叫 glitch freedom（[research/incremental.md](../research/incremental.md) 1.4 节）。

### 2.2 现状

[research/incremental.md](../research/incremental.md) 的对照表把这一条标为**近似**：

- 每个键只有一个绑定，所以已安装的 fiber 在同一个键上都解析到同一个 pid（`Preservation.v` 的 `WF`；`Ordering.v` 的 `provider_outlives`、`begin_requires_deps`、`step_coherent`）。不会有两个插件分别看到新旧两份 a。
- 但 target 转向之后，在途的 `L-Step` 还可以落地。这是有界的、不能收尾的"旧视图上的执行"。
- `ReachTwice.v` 说明，两个输入同时在途时，依赖者可能先对着一部分新实例、一部分还没离开的旧实例开始加载，随后 divert 重来。

同一份报告的课题 D 提议把 glitch freedom 写成显式定理，下面 2.3 节已经做了（`GlitchSerial.v`、`GlitchCut.v`）；课题 D 第 2 条（按秩调度时至多一次）见 [LOCALITY.md](LOCALITY.md) 第 3.2 节的 `ReachRank.v`。

### 2.3 陈述草案

安全已经说了"用到的东西都活着"，P2 要补的是"用到的东西彼此一致，而且是当前的"。按强度分两档：

- **P2a（激活时一致）。** 一个 fiber 变为 Active 时，它整次加载的累加器等于对着它**当前**视图从头运行的理想轨迹。换句话说，旧视图上的执行永远不会留在一个 Active 的 fiber 里。`Episode.v` 的不变式 `EPInv` 说每个 Loading 或 Active 的 fiber 都对应一条理想轨迹，P2a 是把"对应的是当前视图"讲明白。
- **P2b（落定时一致）。** 系统落定时，每个 Active fiber 的视图恰好由当前绑定组成，并且每个提供者本身也是 Active 的。这条很可能已经由 `settled` 的定义与 `WF` 推出，只需写成具名推论。

- **P2c（闭包一致）。** 每个 fiber 上游闭包里的每个键都解析到唯一的、仍然绑定着的 pid。这是 FRP 意义下的 glitch freedom，对任何调度与输入成立。它的内容就是 `WF.wf_view`：任何 fiber 视图里的每个 pid 都是该键此刻的绑定，由 `held` 守卫维持；闭包上的形式与唯一性是它的直接推论（第二轮审查 G5）。A 组精读建议先证它（[综合](../research/research_notes/A组精读/README.md) 第 2 节，含 P2-tvc、Fresh、P2s 等更强档次）。

P2a 才是用户关心的那条："插件跑完一遍启动代码、开始对外服务的时候，它所依据的就是现在的世界。"

### 2.4 难点

- "当前视图"在 `L-Done` 那一步要和 target 比较。target 转向而累加器还没撤销的状态是可达的，所以 P2a 只能对 `L-Done` 那一刻陈述，不能写成每个状态上的不变式。
- 有反应时，累加器上还压着反应的 spawn 项（`ReactConf.v` 的 `eplR`）。P2a 先对启动部分陈述。

### 2.5 状态（2026-12-13）

[theories/Glitch.v](../theories/Glitch.v) 证了三档，都没有公理。

- **P2c 闭包一致。** 定义上游闭包 `Up γ n k p`：n 的视图里有 (k, p)，或者 n 视图里某个键的提供者的上游里有 (k, p)。
  - `closure_bound`：在任何 `WF` 状态里，闭包中的每个 (k, p) 都是 k 当前的绑定，并且绑定的拥有者已安装。
  - `closure_coherent`：闭包是函数，而且跨所有 fiber 都是。
  - `glitch_free`：把上面两条推到所有可达状态。

  P2c 对任意调度、任意多个在途输入、含反应都成立。证明对 `Up` 归纳，只在基本情形用 `provider_outlives`；实质内容是 `wf_view`，闭包不起作用。它不说当前性：整个闭包可能都是旧的。
- **`view_coherent`。** 解析了同一个键的两个 fiber，解析到的是同一个 pid。
- **P2b 落定时一致。** `settled_current` 说，落定时从一个 Active fiber 出发，闭包里每个键都可见，并且沿途每个提供者都是 Active，它的 target 等于它的视图。
- **P2a 激活时一致。** `activation_current` 说，`L-Done` 那一步发生时，target 恰好等于视图，视图里每个键都可见。这里不谈累加器，所以对有反应的组件也成立。累加器与理想轨迹的对应仍由 `EPInv` 给出，没有并进来。
- **附带的 `inactive_missing`。** 落定时，一个没被处置、也没开始的 fiber，一定有某个依赖键根本没有绑定，而不只是提供者没就绪。顺着这个键的提供者往上找，就是"为什么没激活"的缺失键链。

- **P2-tvc 每段生命只读一个版本（2026-12-14）。** [theories/GlitchTVC.v](../theories/GlitchTVC.v)，对应事务版本一致性（TVC）：一段生命是一个事务，视图是它读的版本，累加器是迹。
  - `tvc_reachable`：在任何可达状态里，fiber 累加器中依赖键上的每个操作，读的都是视图给这个键记下的 pid。Loading、Active 成立，Unloading 也成立，也就是被中止的事务同样一致，这是 opacity 要求而 `EPInv` 没有覆盖的部分。
  - 不变式 `TVC` 每一步都保持（`tvc_step`），对服务没有任何假设：依赖键上压入的操作是经视图解析的（`load_step`），其余变化或者保持视图并保持、缩短累加器，或者从空累加器重新开始。所以没有沿 `EPInv` 去扩，直接立了一个更弱也更通用的不变式。
  - `single_version`：同一段生命对一个依赖键的两次操作读同一个 pid。`tvc_bound`：这个 pid 此刻仍是该键的绑定，拥有者是别的 fiber（由 `WF` 的 `wf_view`），卸载中的生命也一样。

- **Fresh 单输入时的严格当前性（2026-12-14）。** [theories/GlitchFresh.v](../theories/GlitchFresh.v)。P2a 只说 fiber 激活时自己的视图等于目标；Fresh 说它的整个上游都是当前的：上游闭包里每个键都在记下的 pid 下可见，沿途每个 fiber 都是 Active，目标等于视图（`Fresh`）。
  - `fresh_of`：在每个 Active fiber 的目标都等于视图的状态里（`ActCur`），键都可见的视图就是 fresh 的。这是 `Glitch.settled_current` 把"落定"放宽成 `ActCur`。
  - `fresh_begin_of`、`fresh_done_of`（12-21）：在 `ActCur` 状态上开始加载或激活的 fiber，所依据的视图都是 fresh 的。各种调度类只需证明开始与激活处 `ActCur` 成立，Fresh 都从这里得出：单输入（`GlitchSafe.v`，见下下条）、耐心调度（`GlitchPatient.v`，见下一条）。
  - 单输入、没有 spawn（`GlitchSafe.v` 的 `fresh_begin`、`fresh_done`；此前在 `GlitchFresh.v` 里单独证明，12-21 起是推论）：在落定状态上施加一个输入以后，在 `ReachOnce.v` 的假设下（有秩、没有 spawn；不要体有界），每段生命周期执行都是安全的（`GlitchSafe.dinv_safe`：下行段里没有 fiber 在加载，上行段由 `ReachSafe.uinv_safe`），于是由安全执行的版本得出：fiber 开始加载与激活时，所依据的视图都是 fresh 的。
  - 多输入时不成立，`ReachTwice.v` 的调度就是反例（A 组精读 p2_consistency.md 第 6 节；`GlitchFresh.v` 的 `twice_not_fresh`，12-16，第二轮审查 G6）。有 spawn 时 L4 在耐心的调度下成立（LOCALITY 第 3.2 节的 `ReachPatient.v`），Fresh 也一样，见下一条；单输入、执行安全（加载失败的 fiber 不持有子 fiber）时 L4 对所有调度成立（`ReachSafe.v`），Fresh 也一样，见再下一条。

- **Fresh 在耐心的调度下，含 spawn（2026-12-14）。** [theories/GlitchPatient.v](../theories/GlitchPatient.v)。耐心的调度只在没有别的生命周期步可走时才 `L-Begin`（`ReachPatient.Patient`）。从任何满足 `TInv` 的状态出发，不论有多少输入在途，组件体可以 spawn：
  - `fresh_begin_patient`：耐心的执行开始一个 fiber 时，所依据的视图是 fresh 的。定理只看这一次开始：调度器只需在开始一个 fiber 之前等别的生命周期步都走完（`DownStuck`），此前怎么调度、来过几个输入都无所谓（`patient_begin_stuck` 说耐心的执行满足它；`fresh_begin_stuck` 是那一刻的陈述）。那一刻没有 fiber 在加载或卸载，Active 的都与 target 一致（`ReachPatient.stuck_pinv`），这正是 `ActCur`，再用 `fresh_of`。
  - `fresh_done_patient`：执行中开始过的 fiber 激活时，所依据的视图是 fresh 的。耐心的执行一旦开始过任何 fiber，此后每个状态都满足 `ReachPatient.PInv`（`pinv_after_begin`），其中一条就是 `ActCur`。"开始过"这个前提去不掉：起点上已经在加载的 fiber，可能在上游变了以后才走完加载。
  - 与单输入版本相比，起点不必落定，输入可以多个，可以 spawn；代价是限制了调度。多输入时 `ReachTwice.v` 的坏调度不耐心：D 开始时 A 还能 `L-Leave`。

- **Fresh 在安全的执行里，含 spawn（2026-12-15）。** [theories/GlitchSafe.v](../theories/GlitchSafe.v)。安全的执行里加载失败的 fiber 不持有 spawn 项（`ReachSafe.SafeRun`；没有加载失败即可）。从落定的 γ₀ 出发施加一个输入，此后任何一段安全的生命周期执行中，不论怎样调度，组件体可以 spawn：
  - `fresh_begin_safe`：开始一个 fiber 时，所依据的视图是 fresh 的；`fresh_done_safe`：激活一个 fiber 时也是。
  - 证法：执行中每个状态在下行段（`DInv`）或上行段（`UInvS`）（`phase_run`）；开始时 `ActCur` 成立，上行段由 `UInvS`，下行段只有 n₀ 能开始，那时别的都不在动（`actcur_begin`），再用 `GlitchFresh.fresh_begin_of`。
  - 与耐心版本相比，激活的 fiber 不必在执行中开始过：单输入、落定起点时，起点上没有 fiber 在加载。反应作为单个输入时同样成立（`fresh_begin_react_safe`、`fresh_done_react_safe`）；没有加载失败的执行有推论 `fresh_begin_nofail`、`fresh_done_nofail`。
  - 在真实 Cordis 上测过（2026-12-15，[checker/reach/](../checker/reach/README.md)）：Cordis 在提供者离开 ACTIVE 时同步通知依赖者，目标已失去的 Active fiber 当场转入卸载，所以多输入的反例 `ReachTwice.v` 在 Cordis 上走不出来，含 spawn 的两个 L4 反例里上游也都是当前的。唯一测到的违反在 UPDATING：更新处理器还没返回时，fiber 的上游重启了它仍然可用，这时插入的依赖者对着它开始并激活。要有更新输入在途才会这样，单输入、落定起点的 Fresh 不受影响。

- **P2s 事务粒度：每段生命在开始加载处串行化（2026-12-14）。** [theories/GlitchSerial.v](../theories/GlitchSerial.v)。把一段生命看成事务：它读的是视图和依赖键上的操作，到 Active 算提交，卸载算中止。opacity 要求每个事务，不论提交、中止还是仍在进行，读到的都是某个串行历史上的同一个点。这里的串行化点是这段生命的 `L-Begin`。注意这里的"读到"指视图里的版本（pid），不是存储的值：操作作用于此刻的存储，同一键上别的 fiber 的操作可以穿插进来，包括后来失败并撤销的，所以值层面会读到未提交的写（第二轮审查 G2 的反例用计数器服务）。值层面的 opacity 要靠服务假设（例如同一键上的操作两两可交换），没有证。
  - `episode_serial` 的前一半：`L-Begin n` 那一步的视图就是目标，其中每个键都在记下的 pid 下可见，也就是读到的每个 provide 都已提交（拥有者 Active）且没有撤回。
  - 后一半：只要 n 一直装着（`Live`，逐步要求 fiber 存在且已安装），视图就一直是那一份；其中每个 pid 仍是该键的绑定，拥有者是别的 fiber，所以读过的 provide 一个都没被撤回；累加器里依赖键上的每个操作读的都是视图记下的 pid。这对 Loading、Active 和中止后的 Unloading 都成立。
  - `view_const`：一步之前和之后都装着的 fiber，视图不变（由 `ReactTwo.life_trans` 的转移分类）。
  - 这一档之所以一步就能说完，是因为演算里的读是可见的：视图存在 fiber 里，`held` 会查它，撤回要等所有读者先卸载。别处让 opacity 变难的"读到一个点并一直保持"在这里由守卫直接给出。

- **P2s 输入粒度，历史形式：每个输入在一个切换点生效（2026-12-14）。** [theories/GlitchCut.v](../theories/GlitchCut.v)。输入粒度把一个输入连同它的传播看成一个事务，要求有一个输入的次序，使每个 episode 恰好看到它的一个前缀（限于自己上游够得着的 fiber），传播已经结束的输入保持实时次序。这里在一次执行内部给出这个次序，比较的是历史而不是状态，所以用不着跨执行对应 fiber 名与 pid。作用在 fiber o 上的输入，从输入时的计数器 t 起抽 pid。
  - `restart_cut`：强制重启以后，只要 o 还在卸载旧的那段生命，它绑定的每个键的 pid 都小于 t，这期间没有落定的状态，o 也不能再被重启；从这段卸载结束的那一刻起，o 绑定的每个键的 pid 都不小于 t，以后一直如此。
  - `fresh_cut`：重置、插入、反应 spawn 立刻切换（新的 fiber 或重置后的 fiber 什么都没有提供）。
  - `restart_uniform`：闭包里的读都是此刻的绑定（P2c），所以在每个状态里，任何 fiber、任何闭包对 o 的读，要么全是旧的，要么全是新的，没有 episode 只看到一个输入的一半。
  - `restart_settled`：重启以后只要经过一个落定的状态，此后闭包里对 o 的读都是新生命的。
  - 由此可以论证串行次序（论证，没有形式化：没有定义输入的次序、episode 看到某个输入与前缀，也没有把四条引理拼起来的定理；`restart_cut` 只管 o 自己绑定的键，被连带重载的下游 fiber 何时切换没有陈述；`fresh_cut` 的切换点对新 fiber 是空的）：输入按切换点排，episode 按开始加载的时刻排。切换只发生一次而且不会回退，所以在某一刻开始的 episode 恰好看到在这之前切换了的输入（限于它闭包够得着的 fiber），整段生命里读到的都不变（`GlitchSerial.episode_serial`）。实时次序：重启在其后任何落定状态之前切换，所以中间隔着落定状态的两个输入保持先后，同一个 fiber 的两次重启也保持先后（第二次只能在第一次切换之后）。
  - 没覆盖的：dispose（它改变的是 o 不在了，而不是读到哪个 pid）；把每个 episode 的视图和真实串行执行到达的状态比较。后者要跨执行对应 fiber 名与 pid，还要求 episode 在视图相同时行为相同；存储的值经过交错的操作与撤销以后未必相同，大概要假设撤销精确复原。

还没做的是输入粒度的状态形式，即上一条最后说的比较。顺序见 [A 组精读综合](../research/research_notes/A组精读/README.md) 第 2 节。

## 3. P3 事件投递

本节原是单独的建模文档 EVENTS.md，在动 Rocq 之前定下模型与陈述。状态截至 2026-12-15：E0–E4、E6 已证（[theories/Events.v](../theories/Events.v)、[theories/Examples/EmitUnload.v](../theories/Examples/EmitUnload.v)、[theories/EventsSurv.v](../theories/EventsSurv.v)、[theories/EventsOrder.v](../theories/EventsOrder.v)、[theories/Examples/EmitInFlight.v](../theories/Examples/EmitInFlight.v)，见第 3.8 节）：定理 B 对总线成立而定理 A 用不上，在静止状态发出时定理 B 不需要上游落定的前提；投递先进先出，处理不保序；在途事件由反应者的卸载丢弃，退役前仍可能被处理；E5（两段式分发）还没做。

### 3.1 主张

一个事件发出时，当时 Active、登记了这个事件的每个插件，每登记一次就恰好收到一次；正在卸载或已经卸载的插件收不到。拆成三条：

- **不漏：** 发出时每一条有效的登记都触发一次反应。
- **不重：** 每一条登记至多触发一次，撤销一条登记不会误删别的登记。
- **不送给离开的人：** 已经离开 Active 的 fiber，它的登记不再被分发。

P3 是关于单次执行的性质，不要求合流。两种调度下发出时 Active 的 fiber 本来就可以不同，送达的反应自然也不同。

### 3.2 Cordis 现在怎么做

依据是 `cordis-latest`（提交 97234d8）的 `packages/core/src/events.ts` 与 `fiber.ts`；2026-12-22 按 `8dece7f`（2026-12-21）重核，下面各条的行为不变，只有名字变了（见括注）。

- **登记。** `ctx.on` 先要求 fiber 在运行（`assertRunning`：LOADING、ACTIVE 或 UPDATING；`8dece7f` 改名为 `assertLive`，`events.ts:376`），再作为一个效应把 hook 对象放进该事件的 hook 列表（`push`，或 `prepend` 时 `unshift`），返回的撤销函数是 `unregister(name, hook)`。（#478 起 `Context` 上的事件方法 `ctx.on`、`ctx.emit` 等已弃用，仍转发到 `ctx[Context.events]`；新写法是在具体的类上用 `EventEmitter` 与 `EventEmitter.mixin()` 定义事件，登记与分发的逻辑相同。）
- **撤销按 hook 本身。** `unregister` 先把 `hook.removed` 置真，再用 `hooks.indexOf(hook)` 找到它删掉。这是按身份删，不是按回调删。[EventBus.v](../theories/Services/EventBus.v) 的 `OnByCallback` 与 `on_by_callback_not_witnessed` 对应的是旧版本的 `findIndex(hook => hook.callback === callback)`；在新版本里这个缺陷已经没有了，`EventBus.v` 里按令牌删的 `On` 正好是新版本的模型。
- **分发先取快照，逐个再查。** `_resolve` 用 `filter` 复制出当时的 hook 列表；`emit`、`serial`、`bail`、`waterfall` 依次走这个副本，每个 hook 走到时若已 `removed` 就跳过，`parallel` 也在调用前查（#450 起 `parallel`、`serial`、`waterfall` 弃用，改名为 `emitAsync`、`bailAsync`、`cascade`）。所以分发期间新登记的 hook 收不到这一次，分发期间被撤销的 hook 也不会再被调用。文档注释的说法是 "every matching listener still registered when reached runs"。
- **一个监听器出错不影响其他的。** `emit` 收集异常，最后合成一个 `AggregateError` 抛出；`parallel` 同样。`serial`、`bail` 遇到非空返回值就停，`waterfall` 由监听器自己决定是否调 `next()`。
- **卸载期间仍然收事件。** `_unload` 先等所有依赖它的 fiber 卸载完（注释："the effects of this fiber are only disposed after every dependent has unloaded"），然后才倒序执行效应的撤销函数。监听器的 hook 只在它自己的撤销函数执行时才置 `removed`。中间这段时间，fiber 已经离开 ACTIVE，它的监听器却照常被调用。`reflect.bind` 包装监听器时也不查 fiber 的状态（`8dece7f` 为 `_bind`，`reflect.ts:489-498`）。`8dece7f` 的 `fiber.signal` 在卸载一开始就 abort（`fiber.ts:770-775`），插件可以自己在监听器里查它，但框架不替它挡。
- **加载期间也收事件。** 登记只要求 LOADING 及以后，所以 fiber 在激活函数里登记以后、激活完成以前，发出的事件就会送到它。

结论：Cordis 满足"不重"（按身份撤销），在快照与 `removed` 的意义下满足"不漏"，但不满足"不送给离开的人"，卸载中的 fiber 会收到事件，时间可以很长：它要等全部依赖者卸载完。

### 3.3 演算现在有什么

- **反应。** `O-React n i` 由环境挑一个 Active 的 fiber n，在它下面 spawn 一个运行第 i 个处理器（`reacts (prog c)` 的第 i 项）的子 fiber，并把 `USpawn` 压到 n 的累加器上。`ReactConf.v`（定理 A）、`ReactSurv.v`（定理 B）都把"发生了哪些反应"当作已知。
- **登记。** 登记是对事件键 e 的一次操作：fiber n 在加载时执行 `POp e (On cb)`，服务的 `run` 拿到令牌 `next γ`，结果在 n 的累加器上记成 `UOp e p t g`，其中 t 就是这个令牌，g 是逆（`EventBus.reg_yields`：逆就是删掉自己令牌的那个 hook）。所以每个 hook 的令牌指向唯一一条 `UOp`，也就指向唯一一个持有它的 fiber。
- **登记与反应之间没有联系。** 现在哪条 hook 对应哪个处理器、该触发哪个 `O-React`，都不在模型里。
- **分发在启动期被排除。** `Listeners.v` 只建模登记，`Observe.bus_no_commute` 证明分发一旦进入启动模型，任何可容许的等价都不能让两次登记交换。这只约束启动期（插件在激活时读分发结果）；[EMIT-AUDIT.md](audit/EMIT-AUDIT.md) 查过 dsh，读结果的分发都在运行期。P3 讲的正是运行期的分发，这一条不构成障碍。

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

- `O-React` 只在 n 下面加一个 Inactive 的子 fiber、在 n 的累加器上压一个 `USpawn`，不改任何绑定，也不改别的 fiber 的生命，所以按快照逐个执行与一次性执行结果相同。这对应 Cordis 同步 `emit` 的快照语义：分发期间别人走不动。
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

#### 3.5.1 登记精确（不变式）

`HookExact γ e`：事件键 e 上的 hook 列表与"仍然有效的登记"一一对应。

- 列表里每个 hook `(t, i)` 恰有一个 fiber n 的累加器里有 `UOp e _ t g`，n 是装着的，g 是"删掉令牌 t"；
- 反过来，每个装着的 fiber 累加器里对 e 的每条 `On`/`Prepend` 登记，令牌都在列表里；
- 列表里令牌互不相同。

每一步都保持它：登记追加或前插一个新令牌（令牌 `next γ` 是新的），卸载弹出 `UOp` 时执行逆，恰好删掉那个令牌，`Emit` 不改状态。要用到的零件：`EventBus.reg_yields`（逆是删令牌）、`remove_tok_fresh`、`mem_remove_other`，以及"累加器里的令牌都小于计数器"。`Preservation.WF` 现在只对 fiber 名与 pid 有这一条（`wf_names`、`wf_pids`），令牌的这一条要补进 `HookExact` 或单独证。`OnByCallback` 不保持它，这正是 `on_by_callback_not_witnessed` 的内容；它对应的 Cordis 旧行为已经修掉，模型里不提供这个操作即可。

#### 3.5.2 恰好一次（不漏、不重）

在 `HookExact γ e` 下：

- `emit_labels γ e` 里 `OReact n i` 出现的次数，等于 Active 的 fiber n 在 e 上登记处理器 i 的有效登记条数。
- 顺序就是 hook 列表的顺序，`Prepend` 的在前。

"不重"由令牌互不相同给出；"不漏"由反方向的包含给出。

#### 3.5.3 不送给离开的人

- 对 `emit_labels`：产生的每个 `OReact n i`，n 在发出时是 Active。由定义直接得到，值得写出来，因为下一条说明它不是平凡的。
- 对 `emit_targets_c`（Cordis 的行为）：给一个具体实例。fiber B 提供事件总线，fiber A 依赖它并登记了监听器，A 还提供一个键给 fiber E。强制重启 A（`O-Restart A`）以后，A 进入卸载，但只要 E 还装着、还依赖 A 的那个键，守卫 `held` 就不让 A 撤销任何一项，包括它的登记；在这之间发出事件，`emit_targets_c` 送给 A。这是一个反例定理，不是不变式。它在演算里重现了第 3.2 节说的 Cordis 行为：撤销要等全部依赖者先卸载。

#### 3.5.4 与已有定理的连接

- 含发出的执行就是含 `O-React` 的执行，定理 A 给出：两次以静止、无失败结束的执行，若留下相同的根和每个规范名下相同的存活反应，就在改名下一致。
- 定理 B 给出：哪些发出触发的反应能留到终点。
- 加上 5.2，可以把"存活反应"换成"发出时有效的登记"来陈述：同样的发出序列，若每次发出时各 fiber 的有效登记与 Active 状态在两次执行里对应，终态一致。这一条要先证 5.1、5.2，再看定理 A 的 `RxMatch` 能否由它推出。
- 实际结果（第 3.8 节 E4）：定理 A 的两条服务前提对事件总线都不成立，上面第一、三条都推不出来；定理 B 成立。

### 3.6 对 Cordis 的建议

可以在 Cordis 上直接检验的一条：**卸载先停止接收事件，再撤销登记。** 具体做法是 fiber 离开 ACTIVE 时就把它全部 hook 置 `removed`（或者 `emit` 走到 hook 时检查 `hook.ctx.fiber` 是否仍是 ACTIVE），而不是等全部依赖者卸载完、执行到该效应的撤销函数时才置。（`8dece7f` 仍是旧行为，未采纳。）

- 现在的行为下，正在卸载的插件仍会处理事件，而 fiber 的实例 `_instance` 在卸载一开始就已清掉，处理器面对的是拆了一半的插件。
- 加载期间收事件是另一个问题：激活函数里先登记、后完成初始化的插件，可能在初始化完成前就收到事件。是否也要挡住，取决于 Cordis 是否把"登记即生效"当作有意的语义，需要问作者。

### 3.7 步骤与估计

| 步 | 内容 | 依赖 | 估计 |
|---|---|---|---|
| E0 | `theories/Events.v`：`Σ := EventBus nat`，`holder`、`emit_labels`、`EmitStep` | 无 | 100 行 |
| E1 | `HookExact` 及每步保持，含令牌小于计数器 | E0、`EventBus.v`、`Preservation` | 400–600 行 |
| E2 | 恰好一次（5.2）、只送给 Active（5.3 前半） | E1 | 200 行 |
| E3 | Cordis 行为的反例（5.3 后半），实例用 `vm_compute` 核对 | E0 | 150 行 |
| E4 | 与定理 A、B 的连接（5.4） | E2、`ReactConf`、`ReactSurv` | 实际约 200 行（含 `RegBus`） |
| E5 | 两段式分发（4.2） | 改 `State` | 大，暂不做 |
| E6 | 顺序与订阅区间的边界（第 3.8 节末） | E2 | 实际约 400 行（含例子） |

难点集中在 E1：服务是一般的 `Service`，登记的逆要从 `reg_yields` 一路带到卸载时的 `undo_step`，令牌的新鲜性要从计数器的不变式读出来。E0、E2、E3 都不大。

### 3.8 进展

**E0、E1（2026-12-14）。** [theories/Events.v](../theories/Events.v)，555 行。下面记的是当时的样子；E4 把总线换成了只有登记的服务，见 E4 一段。

- **E0。** `holder`、`deliver`、`emit_labels`、`EmitStep` 按 3.4.1 节定义，`Σ := EventBus nat`。
- **E1。** `hook_exact`：每个可达状态里，每个事件键上的 hook 列表恰是它的有效登记，令牌互不相同，每个 hook 都是某个累加器上、在当前绑定的 pid 下的一条登记，反过来每条这样的登记都是一个 hook。`reg_holder_unique`：一条登记只由一个 fiber 持有。
- **两条前提**，都是对组件体的：不用 `OnByCallback`；每次 provide 的初始 hook 列表为空。以 `Recovery.Sub` 陈述（组件体的子程序里没有这样的操作或 provide），处理器也是组件，同样受约束。
- **不变式** `EInv` 是 `WF`、`Recovery.Prov` 加上 `Parts`：操作项的令牌与 pid 小于计数器，令牌在一个累加器内、在不同 fiber 之间都互不相同，每个操作项都是它令牌下记录的操作做出来的（`OpLog`，借幽灵记录 `oplog` 知道一个 `UOp` 是登记还是 `Emit`），以及 `HookExact`。
- **证法。** 每一步归到五种情形之一：不碰绑定、记录与操作项（`parts_frame`），一次操作（`parts_op`），一次 provide（`parts_prov`），撤销一次操作（`parts_undo_op`），撤销一次 provide（`parts_undo_prov`）。每种情形一条引理，`parts_step` 只负责把演算的每一步分到对应情形。与 3.5.1 节的预想不同，没有另证"令牌小于计数器"，`Recovery.Prov` 已经有，而且不要求任何服务假设；`StateInv.SInv` 有更强的描述，但要求同一键上的操作两两可交换，事件总线上的两次登记不可交换（`on_not_commute`），所以没有用它。（这条理由不对：`SInv` 要的是可撤销独立，不要求可交换，见 E4。）

**E2、E3（2026-12-14）。**

- **E2，恰好一次。** `emit_exact`：在不变式 `EInv` 下（可达状态都满足，见 `einv_run`），对绑定着的事件键，`emit_labels` 背后有一张 (令牌, fiber, 处理器) 表 `L`，发出的反应就是 `L` 依次映成的 `O-React`；`L` 里令牌不重复；三元组在 `L` 里，当且仅当那个 fiber 是 Active、没有被处置，并且在当前 pid 下持有这个令牌的一条处理器登记。不漏是"当"的方向，不重是令牌不重复加上一条登记只由一个 fiber 持有。顺序就是 hook 列表的顺序。
- **只送给 Active。** `emit_only_active` 是 E2 的推论。
- **发出能走完（2026-12-16，第二轮审查 G1）。** 原先 `deliver` 只查 Active，而 `O-React` 还拒绝已处置的反应者：反应者被处置以后仍是 Active，它的 `O-React` 走不了，整次发出在可达状态卡住，"恰好一次"只是对标签列表说的。现在 `deliver` 与 `Active` 都要求没有被处置，与 `O-React` 的守卫一致；`emit_runs` 证明，当这次发出的每个处理器编号都有对应的处理器、处理器组件不提供键时，整串反应都能走完（`EmitStep` 存在）：每次反应只 spawn 一个新的子 fiber、给反应者加一个撤销项，后面的反应者仍是 Active、未处置。处理器编号有效可以从组件推出（`emit_runs_reachable`）：不变式 `OpSrc` 说累加器里的每个操作项都是它所在 fiber 的组件体里的一个操作做出来的，记录 `oplog` 记下了是哪一个；初始成立，每一步保持（`osrc_step`：操作项只由 `L-Step` 从正在加载的程序取出，那是组件体的残余；令牌的记录只在取出时写一次；没有一步改 fiber 的组件）。于是只要每个组件体里的登记都指向本组件的处理器（`HandlersNamed`），处理器组件不提供键，provide 时登记表为空，可达状态上的每次发出都能走完。不提供键只需对被某个组件体里的登记点名的处理器要求（`EventsReg.RegQuiet`、`emit_runs_reg`；原陈述由它推出，`emit_runs_reachable_of`），表里没被登记的处理器可以提供键。`Examples/EmitInFlight.v` 的 `emit_always_runs` 把它用在 3.5.3 节的组件表上。
- **E3，Cordis 的行为。** `emit_targets_c` 照 Cordis 的分发：凡是还登记着的 hook 都调用，不看 fiber 的状态。`Examples/EmitUnload.v` 的 `cordis_delivers_unloading` 走 3.5.3 节的实例：B 提供总线键，A 依赖它、登记处理器、提供另一个键给 E；强制重启 A 以后 A 在卸载，但 E 还装着，守卫 `held` 不让 A 撤销任何一项（`LUndo` 走不了），它的 hook 还在。这时 `emit_targets_c` 送给 A，`emit_labels` 什么都不送。整条执行用 `vm_compute` 核对。
- **与 3.5.2 节的出入。** 原设想按"出现次数"陈述，但标签的相等要求组件类型可判定，于是改成上面"存在一张表"的形式，它同时给出了顺序。

**E4（2026-12-14）。** [theories/EventsSurv.v](../theories/EventsSurv.v)，129 行；另在 [EventBus.v](../theories/Services/EventBus.v) 加了登记总线 `RegBus`。

- **换服务。** 定理 A、B 对服务的前提（良好行为、逆与状态无关）当时都是对服务的*每个*操作陈述的，不只是组件体里出现的（第四轮以后，定理 A 与 `ReactTwo` 只对组件体里出现的操作要求，单次执行的 `react_survival` 不再要求服务的任何东西）。`OnByCallback` 的逆不是逆（`on_by_callback_not_witnessed`），所以完整的 `EventBus` 上这两条前提就不成立，无论程序怎么写。发出本来就不是组件体的操作（3.4.1 节），于是 `Events.v` 改用 `RegBus`：hook 与登记都一样，操作只有 `ROn`、`RPrepend`。E1 的第一条前提（不用 `OnByCallback`）因此并进了服务的类型，`OpLog` 也不再需要区分登记与 `Emit`；E1–E3 的结论不变。
- **定理 B 成立。** 对 `RegBus`，三条服务前提都无条件成立：`regbus_well_behaved`；`regbus_inv_uniform`，逆总是去掉自己的令牌；`regbus_shifted`，任意两次令牌不同的登记可撤销独立，所以不必看是不是共同提供者对。于是 `bus_sinv_run`：状态不变式 `SInv` 沿任何执行成立；`bus_react_survival`：`react_survival` 对总线不再要求服务的任何东西，剩下的只是对组件表的前提（有界、秩、provide 都会完成）与上游落定 `Up`。（第四轮 SG7 以后，`bus_react_survival` 只要 `Above` 良基、起点满足 `TInvW` 与 `Up`；`bus_sinv_run` 仍要 provide 都会完成。）
- **定理 A 用不上。** 它要求令牌不可见（HTI），而 `bus_not_token_irrelevant`：用令牌 0 和 1 各登记一次，得到两个不同的状态；它要求共同提供者对的操作可交换，而 `regbus_not_commute`：两次 `ROn` 的顺序看得见。这不是证法的缺口：hook 列表的顺序本来就是分发的顺序，两次执行登记的顺序不同，终态就真的不同。所以 3.5.4 节的第一、三条要另起炉灶，要么按 hook 的多重集陈述（忘掉顺序与令牌），要么只比较分发的结果；这里没有做。
- **发出的反应能否留下。** `emit_survival`：从可达状态在键 `k` 上发出，`emit_labels` 依次是 `pre`、`O-React n i`、`post`。若 `n` 反应时上游已落定（`Up`），那么此后经 `post` 再接 `ls` 到达静止，子 fiber 留下当且仅当 `ls` 里没有标签击中它（`Hit`：处置或重启它的上游，或处置子 fiber 本身）。发出的其余部分永远不会击中它，因为 `emit_labels` 只有反应（`emit_labels_react`）。
- **没做的。** `Up` 仍是前提：在静止状态下，Active 的反应者的上游是否都 Active 且视图等于目标，需要一条"静止即落定"的引理，`ClosureProj` 有一个按组件集合的版本（`USettled`），还没有接上。（已补上，见下一段。）

**在静止状态发出（2026-12-14）。** `EventsSurv.v` 的 `emit_survival_quiet` 去掉了 `Up`：从一个可达的静止状态发出时，发出里的每个反应都在上游落定时送达，排在它前面的反应不碍事；它的子 fiber 留到静止终点，当且仅当发出以后没有标签击中它。

- **为什么不能直接用 `ReactTwo.up_quiet`。** 它只管在静止状态下走的那一个反应。一次发出是一串反应，第二个反应走的时候，第一个反应刚 spawn 的子 fiber 还是 Inactive，目标却可能不空，可以 `L-Begin`，所以状态已经不静止了。
- **换一个不变式。** `ReactTwo.AU`：每个装着的 fiber 都是 Active，视图等于目标。静止状态满足它（`au_quiet`，经 `quiet_settled`，只要 `Above` 良基）。一次反应保持它（`au_react`）：反应只改反应者的累加器、加一个 Inactive 的子 fiber，绑定不变，可见性不变，所以除了子 fiber 以外目标都不变；子 fiber 没装着，不受约束。由 `AU` 与 `WF` 得到 `Up`（`up_au`）：锥里的成员都装着，父亲由 `wf_parent` 给出，提供者由 `wf_bind` 给出。
- 前提只多了 `Above` 良基（`emit_survival`、`emit_survival_quiet` 不要秩的数值界、`Bounded` 或 `TotalProv`），总线本身仍然什么都不用满足。

**E6，顺序与订阅区间的边界（2026-12-15）。** [theories/EventsOrder.v](../theories/EventsOrder.v)、[theories/Examples/EmitInFlight.v](../theories/Examples/EmitInFlight.v)。回答[调研报告](../research/reports/相关研究保证的大性质.md) 2.9 节的两问。

- **投递先进先出。** 一次投递就是一个 `O-React`，在反应者下面 spawn 一个处理器子 fiber。一串反应的子 fiber 按反应的顺序取连续的名字，第 j 个是 `next γ + j`，父亲是第 j 个反应者，组件是它点名的处理器（`reacts_run`）。所以一次发出的投递按 hook 顺序命名（`emit_order`，接在 `emit_exact` 上），先发出的事件的每个投递，名字都小于后发出的事件的每个投递（`emit_fifo`）。名字记下的就是到达的先后。这是模型的构造（同步分发、投递时原子地 spawn 子 fiber），`emit_fifo` 只是把它记下来：它的证明只用计数器单调，换成任意两段执行也成立（第二轮审查 G4）。有内容的是 `emit_order` 与下一条的"处理不保序"。
- **处理不保序。** 两个已投递、还没开始的处理器子 fiber，target 都有时，可以按任意顺序开始（`begin_other`、`begin_any_order`：开始一个 fiber 不碰别的 fiber，也不改它们的 target）。所以后到的事件可能先被处理。要处理也先进先出，得像 L4 那样加调度条件；同步分发的 Cordis 里监听器在 `emit` 内依次跑完，相当于这样一条调度条件，演算的异步处理器没有它。
- **订阅区间的边界在两处。** 投递在反应者离开 Active 时停止（`emit_only_active`，E2）。在此之前投递、处理器还没开始的事件是在途的，它的去留由反应者的卸载决定：
  - 反应者卸载时要退役（`L-RetireChild`，处置）每个处理器子 fiber，并且子 fiber 还在时卸载完不了：不在装着的 fiber 没有子 fiber（`no_child_uninstalled`），走完 `L-Unloaded` 的反应者一个子 fiber 都不剩（`unloaded_no_child`）。
  - 退役时还没开始的子 fiber 永远不会运行：被处置又不在装着的 fiber，沿任何执行（含输入）都保持如此，直到被移除，名字也不会被重用（`retired_never_runs`）。所以在途事件被丢弃，而不是交给已撤销的处理器。这就是报告建议的"以处理时在场为准"，在场指处理器子 fiber 还没被退役。
  - 但退役不在离开 Active 的那一刻。依赖者还装着时守卫 `held` 让反应者什么都撤不了，这段时间里处理器子 fiber 照样可以开始。`EmitInFlight.late_processing` 走 E3 的实例：A 在 Active 时发出事件，两个处理器子 fiber 7、8 按 hook 顺序到达；强制重启 A 以后，E 还装着，A 既不能撤销也不能退役；读不到 A 的处理器 7 开始并进入 Active，A 一直在卸载。读 A 所提供的键的处理器 8 开始不了：键的拥有者离开 Active 以后键不可见，处理器没有 target（`owner_down_no_begin`）。
- **对 Cordis 的意义。** 第 3.6 节的建议"卸载先停止接收事件"在演算里只管到投递；处理器若不读本插件提供的东西，已投递的事件在插件卸载期间仍会被处理。要让卸载开始时在途事件也作废，可以在离开 Active 时就处置反应子 fiber，不等 `held` 放行。

**EDSL 的落实（2026-12-17）。** EDSL 的程序有了 `emit`（[EDSL.md](../edsl/EDSL.md) 第 18 节），含义就是 3.4.1 节：运行时在发出的那一刻给出 `emit_labels`。EDSL 的运行时（rt.js 与在 Cordis 上的适配层）按第 3.6 节的建议只投递给 Active，并且在反应者离开 Active 时就处置还没开始的处理器子 fiber，不等 `held` 放行；处置是输入 `O-Dispose`，所以演算照样覆盖，对拍把它记成离开之后的一串处置。E6 的 `late_processing` 那种情形在 EDSL 的运行时里不再出现。

下一步可以是 3.5.4 节第一条的多重集版本，或者 E5。

## 4. P4 重载保留状态

本节原是单独的建模文档 RELOAD.md，在动 Rocq 之前定下模型与陈述。状态截至 2026-12-14：R1、R2、R4 已证（[theories/Ext/Reload.v](../theories/Ext/Reload.v)），R3 的反例已写成定理（[theories/Examples/WriteNoRestart.v](../theories/Examples/WriteNoRestart.v)），见第 4.8 节；R5（读写不重启的数据）暂不做。R6（状态表示改变时的数据迁移，2026-12-15）已证（[theories/Migrate.v](../theories/Migrate.v)），见第 4.8 节末。

### 4.1 主张

重载、更新配置或升级一个插件以后，应当保留的状态还在，并且已经变换成新版本的格式；不该保留的状态（它运行时登记的效应）和从没装过一样。拆成四条：

- **重启不丢数据：** 只重启、不改数据时，新的一段生命读到的持久数据和上一段相同。
- **更新的终态确定：** 数据改了若干次、与生命周期步任意交错，静止以后的状态只取决于每个插件最后一次的数据，与改的时机、中间重启了几次无关。
- **升级按变换走：** 换成新版本时，新版本读到的是旧数据经变换函数 τ 得到的数据；τ 的义务单独陈述。
- **易失部分精确：** 卸载以后，演算跟踪的效应状态和从没装过一样（这就是现有的恢复精确性），持久数据不受卸载影响。

与 P3 一样，P4 不要求在一切写法下合流。第 4.5.3 节给出一种常见写法，两种调度下终态确实不同。

### 4.2 Cordis 现在怎么做

依据是 `cordis-latest`（提交 97234d8）的 `packages/core/src/fiber.ts`、`registry.ts`、`reflect.ts` 与 `packages/hmr/src/index.ts`；2026-12-22 按 `8dece7f`（2026-12-21）重核，行号已改成 `8dece7f` 的（`registry.ts` 在 #461 改名为 `component.ts`）。

- **更新配置默认就是重启。** `fiber.update(config)` 先用组件的 schema 校验（校验失败则拒绝更新，fiber 不动；#474 起校验可以异步，并发提交的更新里最后一个通过校验的胜出，较早的以 `UpdateSupersededError` 拒绝，fiber.ts:588-599、840-853），记下新配置，再在 UPDATING 状态下走 `update` 事件的 cascade（原 `internal/update` 的 waterfall，已弃用），末尾默认是 `_bump()`：版本号加一，旧的一段生命卸载，按新配置重新执行 apply（fiber.ts:816-821，注释 "the default tail restarts the execution"）。FAILED 的 fiber 接受更新时直接重新加载（fiber.ts:691-693）。
- **就地更新是例外。** 如果当前这段生命登记了 `ctx.fiber.on('update', ...)`（旧写法 `ctx.on('internal/update', ...)`，#478 起弃用，仍转发）并且没有调用 `next()`，实例就留下来，自己处理新配置；这期间它提供的服务照常可用，依赖者不动（config.spec.ts:87-138、service.spec.ts:214-241）。
- **fiber 的身份跨重启保留。** Fiber 对象、`id`（原 `uid`，#470 起与处置状态分开）、`ctx`、`config`、`parent` 都不变（fiber.ts:265、346-347）。效应、子 fiber、实例、它提供的服务都不保留：每次 provide 都新建一个 `Impl` 对象（reflect.ts:354），依赖者提交的视图里记的就是这个对象（fiber.ts:966-974），所以提供者重启，依赖者也重启。
- **替换实现保留配置。** `registry.replace(old, new)` 让每个登记着的 fiber 换成新组件、用原来的配置重新校验并重启（component.ts:315-339、fiber.ts:618-635）；新组件抛错时 fiber 留在 FAILED，不回滚（replace.spec.ts:291-300）。
- **热重载只换模块，不带运行时状态。** hmr 先把新模块全部导入并校验，失败就只恢复模块缓存，这是它唯一的回滚，此时还没碰任何 fiber；然后同步地对每个变了的组件调 `registry.replace`，等各 fiber 落定（index.ts:536-764）。注释："No rollback: a component that fails to apply is left FAILED ... It keeps its parent and config, so the next change to the file retries it."（index.ts:756-758）。hmr 里没有 `dispose(data)`、`accept` 一类把运行时状态交给新模块的机制。
- **核心没有持久化。** core 里没有文件、存储或数据库；持久化完全交给插件。审计里见到的做法有：写配置条目（经 loader，见 EXTENSIONS 2.5 节）、写自己的文件（dsh-agent-compare 启动时读写文件系统）、把状态挂在模块级变量或 `globalThis` 上使它跨插件重载存活（dsh-windows-mcp 的按会话 Map，见 [PLUGIN-AUDIT.md](audit/PLUGIN-AUDIT.md)）。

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
- **更新数据**是一条编排输入 `IUpd i d'`：根 i 的组件名从 `(c, d)` 换成 `(c, d')` 并重启。它编译成 `IDis i; IIns (c, d')`，不改核心。这对应 Cordis 默认的更新路径（重启），差别是 Cordis 保留 fiber 的 `uid`，这里新插入的根换了名字；终态的比较本来就在改名下（`AgreeL`），不影响陈述。
- **升级**是 `IUpg i c' τ`：根 i 是 `(c, d)`，换成 `(c', τ d)`。同样编译成一次处置加一次插入。新组件可以有不同的依赖与提供，所以升级不能只是重启。
- **不需要新的状态字段。** 数据跟着输入走，演算的状态、规则、四条元定理都不动。

为什么不把数据建成一个服务：服务的状态由效应构成，卸载要撤销；持久数据恰好不能撤销，逆为恒等的写操作不满足 `Witnessed`，第 2 层就失效了。为什么不给 `State` 加一张持久表：那要改 `Prog`（加"读持久表"的原语）、改 `L-Begin`，所有不变式都要重看，代价与 P3 的两段式分发相当，先不做（4.4.3 节）。

#### 4.4.2 运行时写入：写即更新

插件在运行时（反应里）改自己的持久数据，在 4.1 的模型里只能表达为发出一次 `IUpd`，也就是**写即重启**。这与 Cordis 默认的 `fiber.update` 一致，也与 EXTENSIONS 2.5 节"fiber 往持久配置写输入"的形状一致：可以直接复用 `Ext/Emit.v`，让 Active 的 fiber 写 `IUpd self d'`。

#### 4.4.3 以后：读写不重启的数据

缓存、会话这类数据，插件在启动时读、运行时写，写了并不重启。要建模它，得给状态加一张持久表 W，给程序加一个读 W 的原语，并记下每段生命读到的版本（类似视图）。4.5.3 节说明这种写法下终态一般不唯一，所以即使建了模，能证的也只是"对固定的 W 合流"和"重启以后读到最新的 W"。

### 4.5 陈述

#### 4.5.1 更新的终态确定（R1）

`update_static`：一串插入、处置、重启、重置、`IUpd` 与生命周期步任意交错，以静止、无失败结束；把每个幸存的根换成它最后一次的数据 `(c, d_last)`，只按顺序插入这些组件得到的静止状态，与之在改名下一致。证法：`IUpd` 编译成处置加插入以后，就是 `Dynamic.static_assembly`，要核对的只是编译后的 `scomps` 正好是"幸存的根各带最后的数据"。

推论：

- **改回原值如同没改。** `IUpd i d'` 之后再 `IUpd i d`，终态与没改过一样。
- **更新的次数与时机无关。** 两段历史若每个幸存的根最后的数据相同，终态一致。

#### 4.5.2 升级（R2）

`upgrade_static`：同上，再允许 `IUpg i c' τ`；终态是按 τ 变换过数据的幸存组件的静态组装。τ 的义务按 GJB96 的"有效性"写：τ 把旧版本会读到的数据映成新版本可以从冷启动开始就读到的数据。在 4.1 的模型里这一条是数据集合之间的条件，与执行无关，可以写成组件表上的前提；有了它，升级后的终态是新版本某次冷启动的终态。

#### 4.5.3 不重启的写入：反例（R3）

插件 A 启动时读数据 d，按 d 提供一个键；A 的一个反应把 d 改成 d'，但不重启。第一种调度：写入之后有人重启了 A，A 按 d' 重新提供。第二种调度：写入之前重启，之后不再重启，A 仍按 d 提供。两种调度的输入相同，终态不同。这说明"启动时读、运行时写、写了不重启"的数据，其终态取决于重启发生在写入之前还是之后。对插件的要求是二选一：写即重启（4.4.2 节），或者只在反应里读，不在启动时读。

实例按 EVENTS 的 E3 那样用 `vm_compute` 核对。模型用两段核心执行拼接：写入之前按 `prog d`，之后按 `prog d'`，每段都是核心演算的执行。

#### 4.5.4 易失部分精确（R4）

现有的恢复精确性直接适用于编译后的执行（`summary_recovery`），持久数据跟着输入走，卸载碰不到它。这一条只需要写成具名推论。

### 4.6 对 Cordis 的建议

- **把会被重载读到的运行时数据交给配置或显式的存储服务。** 挂在模块级变量或 `globalThis` 上的状态（审计里的按会话 Map、闸门标志）不受框架管理，热重载、停用再启用以后是否还在、是否一致，取决于模块缓存是否被换掉。
- **区分配置与数据。** 写了要生效的数据（配置）走 `fiber.update`，即写即重启；写了不必立刻生效的数据（缓存），不要在 apply 里读来决定提供什么，否则落入 4.5.3 节的反例。
- **就地更新是另一种语义。** `update` 事件（原 `internal/update`）里不调 `next()` 的监听器让实例带着旧的效应接受新配置，对应 OSGi DS 的 dynamic 策略（[research/components-dsu.md](../research/components-dsu.md) 课题 C5）。它不在本模型里；用它的插件自己负责新配置下效应的正确性。
- **升级失败时保留旧版本可用。** hmr 在新组件 apply 失败时让 fiber 留在 FAILED。若在新版本到达 ACTIVE 之前保留旧版本的配置并能退回（全有或全无的升级），用户不会因为一次坏的升级失去这个插件。演算里对应 `back_to_old` 加 errors/ 的失败。

### 4.7 步骤与估计

| 步 | 内容 | 依赖 | 估计 |
|---|---|---|---|
| R0 | 本文 | 无 | |
| R1 | `prog : C × D → Component`、`IUpd` 的编译、`update_static` 及两条推论 | `Dynamic.static_assembly` | 150–250 行 |
| R2 | `IUpg`、`upgrade_static`，τ 的有效性作为前提 | R1 | 100 行 |
| R3 | 不重启写入的反例，`vm_compute` 核对 | 无 | 150 行 |
| R4 | 易失部分精确的具名推论 | R1 | 50 行 |
| R5 | 持久表 W 与读原语（4.3） | 改 `State`、`Prog` | 大，暂不做 |
| R6 | 状态表示改变的键：中途换行时迁移状态 | `Subst.run_rel` | 已做，见第 4.8 节 |

R1 的难点在编译：`IUpd i` 按插入序号指称根，编译成 `IDis i; IIns` 以后，新根的序号是插入次数，后续输入里对这个根的引用要改指新序号。`Dynamic.Input` 本来就按插入序号指称，编译时维护一张"根 i 现在的序号"表即可。

### 4.8 进展

**R1（2026-12-14）。** [theories/Ext/Reload.v](../theories/Ext/Reload.v)，414 行，放在 `Ext/` 下，因为它用到编排者扩展的 `dynamic_agree_perm`；核心没有改动。

- **用户输入。** `UInput`：`UIns c d`、`UDis p`、`URestart p`、`UReset p`、`UUpd p d`，插件按插入的先后编号 p。指不到活插件的输入（编号越界、已处置）丢掉不执行，Cordis 对已处置的插件再处置也是什么都不做。
- **编译。** `compile` 是对输入的一次折叠，状态是一张插件表（每个插件现在的根序号、组件与数据，处置以后为空）、已插入的根数和已发出的 `Dynamic` 输入。`UUpd p d'` 发出 `IDis j; IIns (c, d')`，把表里 p 的根序号改成新插入的那个；`URestart`、`UReset` 发出对现在那个根的 `IRestart`、`IReset`，组件名不变，所以新的一段生命读到的还是原来的数据。执行的含义就是编译结果的 `DRun`，生命周期步可以任意插在中间，包括 `IDis` 与 `IIns` 之间。
- **幸存者。** `survivors ins`：表里还在的插件各带最后一次的数据，按插件编号排。`scomps_compile`：编译结果留下的幸存组件是它的一个排列。顺序不同是因为更新过的插件，它的根被重新插到了最后。证法是表上的不变式 `TInv`（每一步保持，`tinv_step`）：表里的根序号指向带这个组件的插入、没有被处置、两两不同，没被处置的根都在表里；再把两边都写成（根序号，组件）对的无重复列表，成员相同即为排列。
- **定理。** `update_static`：静止、无失败的终态与按幸存者直接安装的执行在改名下一致（存在单射 π）。`update_agree`：两段历史的幸存者相差一个排列，终态就一致，与更新的次数、时机、中间的重启无关。`update_revert`：更新一个插件再改回原值，终态如同没改过。前提是合流一档的那些（与 `Dynamic.static_assembly` 相同），对 `prog` 不再有别的要求。
- **与第 4.5.1 节的出入。** 原设想与按顺序插入幸存者比较，实际只能相差一个排列，因此借的是编排者扩展的 `dynamic_agree_perm`，而不是核心的 `static_assembly`。

**R2（2026-12-14）。** 同一文件，现在共 592 行。

- **校验。** 编译器多了一个参数 `ok : C0 → D → bool`，即各版本对数据的检查，对应 Cordis 用组件的 schema 校验配置。插入、更新、升级的数据通不过检查就丢掉这条输入，插件保持原样，与 Cordis 拒绝校验失败的更新一致（update.spec.ts:556-584；`8dece7f` 为 config.spec.ts:1043-1072）。R1 的三条定理对任何 `ok` 都成立，取恒真就是原来不校验的版本。
- **升级。** `UUpg p c' τ` 把插件 p 的 `(c, d)` 换成 `(c', τ d)`，编译成与更新相同的处置加插入；表上不变式的这一步与更新共用一条引理（`tinv_replace`）。
- **定理。** `upgrade_static`：在 R1 的结论之外，每个幸存插件的数据都通过它所属版本的检查（`survivors_ok`），所以终态是新版本可以接受的一次冷启动的终态。`Valid c c' τ`：凡 c 接受的数据，τ 变换以后 c' 都接受，这是 GJB96 的有效性在数据上的形式；有了它，升级一定生效（`upgrade_valid`）。没有它，变换后的数据被拒绝时这次升级不发生，旧版本照常运行，终态与没尝试过升级一样（`upgrade_rollback`）。
- **与 4.5.2 节的出入。** 原设想把有效性当作定理的前提；实际让编译器带上校验以后，"幸存者都有效"无条件成立，有效性只用来保证升级生效。被拒绝的升级退回旧版本，是第 4.6 节最后一条建议（升级失败时保留旧版本）的静态形式；Cordis 现在的做法是让 fiber 留在 FAILED，那属于 apply 时的失败，不是数据校验的失败，要到 errors/ 里才能谈。
- **R1 的修订。** `update_revert` 的证明改为比较表在忘掉根序号以后的样子（`vw`），因为加了校验以后，改成的中间值可能被拒绝。

**R3（2026-12-14）。** [theories/Examples/WriteNoRestart.v](../theories/Examples/WriteNoRestart.v)，78 行。

- **实例。** 只有一个插件 A，用 `RegBus` 当服务：A 加载时读数据 w，按它 provide 键 0，w = 0 时不带 hook，w = 1 时带一个。运行时把 w 从 0 改成 1，不重启 A。持久数据在演算之外，所以一次执行写成两段核心执行的拼接：写入之前按 `prog 0`，之后按 `prog 1`。
- **定理** `write_no_restart`：两次执行的输入相同（插入 A、重启 A、写入），第一次在写入之后重启，第二次在写入之前重启。两次都在当前的表 `prog 1` 下静止；第一次 A 按新数据提供，第二次 A 仍按旧数据提供；按当前数据冷启动的结果与第一次相同，与第二次不同。执行用 `vm_compute` 核对。
- **静止的证明。** 没有经过 `WF`（它是对一张固定的表陈述的，而这里的执行跨了两张表），直接验证：唯一的 fiber 是 0，逐个试它的生命周期标签；别的名字上没有 fiber，用 `ReactRace.step_absent`。
- **结论。** 与 4.5.3 节的设想一致：启动时读、运行时写、写了不重启的数据，终态取决于重启发生在写入之前还是之后，而且可能与按当前数据冷启动不同。R1 的模型把写入当成更新、即写即重启，就没有这种情况（`update_static`）。

**R4（2026-12-14）。** 加在 `Ext/Reload.v`，现在共 632 行。

- `reload_wf`、`reload_recovery`：带更新与升级的执行编译以后就是编排执行，所以编排者扩展的 `orch_wf`、`orch_recovery` 直接适用：可达状态良构；没有安装的 fiber 在效应状态里不留痕迹（影子存储存在，到达该状态的每个影子执行都与它一致）。前提与 `orch_recovery` 相同（`RevertibleU`、`Covers`），不需要合流一档的前提。
- `restart_keeps`：重启、重置以后插件表不变，也就是数据不变。数据跟着输入走，卸载只是生命周期步，碰不到它。
- 至此 R1–R4 都已完成。剩下的是 R5：给状态加持久表与读原语，覆盖读写不重启的数据；R3 说明那种写法下终态一般不唯一，所以暂不做。

**R6 数据迁移（2026-12-15）。** [theories/Migrate.v](../theories/Migrate.v)，203 行；实例 [theories/Examples/MigrateHandle.v](../theories/Examples/MigrateHandle.v)，122 行。核心没有改动。

- **问题。** R1–R4 的升级都经过重启：效应状态卸掉、按新版本重建，所以从不需要迁移。不重启的换版本是 `Subst.subst_midrun`（kGraft 式的惰性切换），它要求旧表与自身相关，也就是表示改变的键不能在已有状态时切换：存储里是旧表示的状态，在途段落的续延和累加器里的逆都按旧表示写。
- **迁移按键给出。** `μ k` 把旧表示的服务状态映成新表示，`μo k` 映输出，`μa k` 把旧代码的操作映成在新表示上做同样事情的操作；`ν k`、`νo k` 是 `μ k`、`μo k` 的左逆。关系取它们的图：`RM k s1 s2` 即 `s2 = μ k s1`，`OM k o1 o2` 即 `o2 = μo k o1`。对服务的义务只有一条（`HμA`）：`μa k a` 与 `a` 在这两个关系下相关（`Subst.OpR`）。
- **`migrate γ` 改写状态里所有旧表示的东西。** 每个绑定的服务状态过 `μ`；每个在途段落的续延过 `mprog`：操作过 `μa`，输出先经 `νo` 换回旧表示再交给旧续延，provide 的初始状态过 `μ`；累加器里每个操作的逆换成共轭 `μ ∘ g ∘ ν`。影子记录 `inilog` 由调用者给出每个 pid 属于哪个键（`ik`），没有规则读它。
- **定理。** `rel_migrate`：任何状态都与它的迁移相关，不要求可达，也不要求旧表与自身相关。`migrate_midrun`：在 `prog` 下走过任意一段历史以后迁移，再在与 `prog` 逐行相关的 `prog'` 下继续，与不切换、继续在 `prog` 下走的执行一步对一步地对应。在途的段落走完旧的续延（经迁移包装），新的段落用新的 body。`migrate_one`：常见情形，换掉一行，其余各行只碰迁移不动的键（`Kept`）。`migrate_observe`：两边接受相同的标签，同时静止、同时落定、同时有失败；迁移不动的键上状态相等（`migrate_indist`：观察者分不出），迁移过的键上新的一边恰好是 `μ k` 作用于旧的一边。
- **实例。** `SubstHandle.v` 的句柄插件：旧版本从偏移 0 取句柄，新版本从偏移 d 取。运行到任意一处时切换，存储里已有旧句柄，某段生命可能正握着一个句柄、稍后才释放。迁移把私有键整体平移 d：存储、输出，以及旧代码的操作（`Alloc off` 变 `Alloc (d + off)`，`Free h` 变 `Free (d + h)`）；公共键不动。`handles_migrate`：切换后的执行与不切换的执行逐步对应；`handles_migrate_keys`：公共键上两边状态相同，私有键上差一个平移。
- **与第 4.4 节的关系。** 第 4.4 节把持久数据放在演算之外，跟着输入走；这里迁移的是演算之内的效应状态，用在不重启的换版本上。两者互补：重启的升级不需要迁移效应状态（R2），不重启的升级需要，而且有了迁移就和从没切换过一样。
- **没有做的。** 迁移函数要有左逆（`ν ∘ μ = id`），关系是它的图，所以不能丢信息；新表示比旧表示多出的信息只能是 `μ` 算出来的。服务的每个操作在每个键上都要在新表示上有对应的操作（`μa`；陈述要求全部操作，不只旧代码用到的），否则在途段落无法继续；不满足时的退路是只在该插件没有在途段落时切换，这一版没有陈述。形状不同的新版本（一个操作拆成两个）沿用 `SubstSkip.v` 的限制，没有和迁移合起来。

**持久表与原子升级（2026-12-17）。** [theories/Ext/Persist.v](../theories/Ext/Persist.v)，见 [EXTENSIONS.md](EXTENSIONS.md) 第 8 节。持久数据从"跟着输入走的组件名"推进到按键索引的持久表：写入不重启，版本在插入时读表，原子的 `PUpg` 先迁移条目再换版本，拒收时连表都不动（`upgrade_atomic_noop`）。终态与按所读快照冷启动一致（`persist_static`）；最后一次读取之后的写入仍然破坏这一点，与 R3 一致（`ex_stale`）。R5 仍未做。

## 5. 可以由现有定理直接得到的说法

这两条都不是新性质，只是值得写成具名推论或在对外介绍中单独点出，因为它们是最容易向人解释的形式。

- **能卸干净。** 依次卸载全部插件，落定以后的状态等于什么都没装过的初始状态。
  - 已写成具名推论 `summary_clean`（[theories/Summary.v](../theories/Summary.v)，2026-12-14）：在汇总定理合流一档的前提下，插入过的组件都又处置掉了（`scomps ins = []`），以静止、无失败结束的执行里一个 fiber、一个绑定都不剩。12-16 起有只要秩的版本 `summary_clean0`：不要服务规格、`Covers`、`Bounded`、`TotalProv`，也不要求无失败（审查 I7）；现在它只要 `Above` 良基，只要无上界的秩的是 `summary_clean0_r`。`summary_clean` 本身也只要合流档（`ConfHypsU`、`Covers`、`RankInc`），不要 `TotalProv`。证明换了不变式：根账本只靠良构与 spawn 所有权保持（`Dynamic.ledger_life_w`、`ledger_orch_w`），父的名字小于子（`ParLt`）由每一步保持。
  - 证法正是 `summary_static` 在 `scomps ins = []` 时的实例：另一侧的 `DRun` 留在 `init`。原先要核对的一点这样解决：`AgreeL` 的第一条给每个 fiber 一个规范名，第五条要求 `init` 里有对应的 fiber，而 `init` 里没有，所以一个 fiber 也不剩；绑定的拥有者都是装着的 fiber（`wf_bind`），所以也不剩绑定。
  - "等于初始状态"指 fiber 与绑定。计数器 `next` 与两份幽灵日志不回到初值，它们不影响任何规则能否走。
  - 另一种读法从恢复精确性出发，已写成（2026-12-14）[theories/RecoveryGroup.v](../theories/RecoveryGroup.v) 的 `recoveryN_exact`、`summary_recovery_group`：可判定的一组 fiber 都不再装着时，真实存储在 ≃ 下等于一个只跳过这组 fiber 的操作与撤销、其余照做的影子存储。前提与单 fiber 的 `summary_recovery` 完全相同（`RevertibleU` 与 `Covers`），不要求活性义务、`TotalProv`、静止或无失败；组里的 fiber 可以按任意顺序卸载，与组外的步骤任意交错。组取全体插件时就是"卸干净"在恢复一档的说法；组取一个插件和它的子 fiber 时是"连同子 fiber 一起卸掉"。12-20 起也有合流档的版本（`RecoveryAfterGroup.recoveryN_from_init_after`、`summary_recovery_group_after`：服务满足 `RevAfterFull G`、`Covers G`，组件体里出现的操作良态、逆与状态无关，不要 `Hind`），以及两种版本的逐键结论（`recoveryN_key`、`recoveryN_key_after`：组内 fiber 在某键上都没有待撤项时，这个键的状态就 ≃ 影子）。
  - 这一种不能由单 fiber 的定理对插件个数归纳得到：单 fiber 定理的影子执行只是存储上的函数，不是演算的执行，不能再对它用一次定理。所以改写了不变式：每个键上，组内各 fiber 待撤销的逆按某种交错（保持每个 fiber 自己的后进先出）作用于真实值，得到影子值。交错记成带 fiber 标签的表，每个 fiber 的顺序是按标签过滤出来的子表（`Tagged`）。组内 fiber 撤销时，它最近的逆不一定在表头，要越过别的 fiber 的逆移到表头；用的是单 fiber 证明里已有的 `pend_commute`（同一键上不同 fiber 的逆可交换），所以不需要新的前提。
- **安装顺序无关。** 已经证明，但不是 `summary_static`（它要求两边 `scomps` 相同，而 `scomps` 是有序表）：排列版本是 `Ext/Orchestrator.v` 的 `install_order` 与 `dynamic_agree_perm`，只对被接受的插入成立，因为冲突的插入先到先得。对外介绍时要带上这个限定。（2026-12-13 B/C/D 组精读更正，见 [综合](../research/research_notes/BCD组精读/README.md) 第 2 节。）

- **重启不留痕迹，装了再卸等于没装。** 已写成具名推论，在 [theories/Dynamic.v](../theories/Dynamic.v)：
  - `restart_invisible`：两段历史的插入与处置相同，不论中间有哪些重启与重置，静止时的终态都一致。
  - `back_to_old`：插入一个组件再处置它，终态如同从未插入。多个这样的插入、处置成对出现时，就是"全有或全无批次"的终态版本：有成员失败，就把整批处置掉。
  - `errors/` 下允许失败的版本已写成具名推论（2026-12-14），在 [errors/theories/DynamicF.v](../errors/theories/DynamicF.v)：`vrestart_invisible`、`vback_to_old`。终态里可以有失败的 fiber，两边连失败在内都在改名下一致；前提与 `vdynamic_agree` 相同，其中包括插入的组件都是可插入的（`RootIns`）。
- **撤回之后不再使用。** [theories/NoReuse.v](../theories/NoReuse.v) 的 `no_use_after_withdraw` 说：一个键的绑定一旦不再带 pid p，此后任何绑定都不会再带 p，任何 fiber 的视图里也不会再出现 (k, p)。依据是 pid 取自计数器、永不复用（`binds_step`）。同一文件还有 `disposed_stays`：disposed 标志不复位。

## 6. 建议

1. **先做 P1。** 它和现有四条正交，是 PL 读者最先会问的一条，又能把 EDSL 改写的对照纳入理论。同形状版与跳过私有操作的版本已证（1.7 节），后者含纯读取与私有 provide，直接覆盖了 spawn 与反应。汇总定理的前提也已经能搬到新表，静止即稳定与合流还能经模拟直接搬回，不要求新行做任何检查（1.7 节）；剩下的见 1.7 节末尾。
2. **P2 作为第二个、规模较小的课题。** 零件最齐，P2a 的证明大概是在 `Episode.v` 的不变式上多带一个"对应的是当前视图"。
3. **P3、P4 先写建模文档，再动 Rocq。** 两条都要先扩模型，P3 还会给 Cordis 带出一条可检验的建议（3.4 节第三条）。
4. **第 5 节的推论顺手补上。** 工作量小，对科普和预印本的叙述有用。
