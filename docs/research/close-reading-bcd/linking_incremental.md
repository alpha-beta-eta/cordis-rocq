# 链接、增量与生产级响应式库：精读笔记

目的：回答三个问题。

1. 从头一致性（from-scratch consistency）在演算里是什么：落定的状态是否等于对当前目录（catalog）做一次全新加载得到的状态。
2. 链接集合的可靠性（linkset soundness）与一致性（coherence，每个键唯一的提供者）和演算的 `WF`、`resolve` 是什么关系。
3. 生产级响应式库实际承诺了什么：派生值无毛刺、批次原子、先清理再重跑。逐条对到 P2c、P2a、P2b 或撤销顺序上的性质，并定级。

本笔记接着 [A 组精读](../close-reading-a/README.md) 写。P2c（闭包一致）已在那里定为 FRP 意义下的 glitch freedom，这里直接沿用，不再重新论证。

定级用四档：

- **已蕴含**：仓库里已有定理，陈述覆盖这条承诺；
- **具名推论**：由已有定理或规则直接得到，工作量小，但仓库里还没有这条陈述；
- **模型扩展**：要改规则、加规则或加调度策略才能陈述；
- **不适用**：演算的设计与之不同，这条承诺在演算里没有对应物。

所有"已有 / 没有"的判断都在 `theories/`（以及 `errors/theories/`）里用 grep 核对过，给出文件与行号。

## 0. 读了什么、读到多深

PDF 用 pymupdf 抽文字，HTML 用 python 去标签，mdx 与 ml 直接读源文件。页码约定：C14、C15、D13c 正文印的页码都与 PDF 页码一致，下文统一写"第 N 页"；D13c 的印刷页码形如 `15:N`。

| 编号 | 文献 | 精读 | 略读 / 未读 |
|---|---|---|---|
| C14 | Hammer, Neis, Chen, Acar, *Self-Adjusting Stack Machines*, OOPSLA 2011（arXiv 1108.3265 版，含附录） | 摘要与 §1（第 1–2 页）；§2.3–2.4（第 5–7 页）；§3 的三种迁移模式说明（第 10 页）；§4 全部（第 12–14 页）；§5 的两条定理陈述（第 14 页）；附录 A 的定义 A.1–A.4 与定理 A.22 的陈述（第 23、35 页） | §3 的逐条迁移规则只看了图；附录 A 的引理 A.5–A.21 只看了陈述，证明**未逐行核对**；§6 代价语义、§7–9 实现与评测只扫了与一致性有关的段落 |
| C15 | Cardelli, *Program Fragments, Linking, and Modularization*, POPL 1997（作者 A4 版） | §3 的引理 3-2、3-3（第 5 页）；§5 全部（第 6–7 页）；§6 全部（第 7–9 页）；§7 的定理陈述（第 9–10 页）；§8 的推理系统小结（第 10 页） | §1–2 引言只扫读；附录（第 11 页起）的证明**未读** |
| D02 | Jane Street Incremental：博客 *Introducing Incremental*（Minsky 2015）与 `incremental_intf.ml` | 博客全文；`incremental_intf.ml` 开头的文档注释（第 1–340 行，含 Stabilization、Bind/invalidation、实现不变式）；`Var.set` 的注释（第 1423–1431 行）；`Cutoff` 签名（第 852–869 行） | 其余 API 只按关键词 grep |
| D03 | Svelte 5 文档 `$effect`、`$derived`、*What are runes?*；SolidJS 文档 `batch`、`onCleanup`、*Effects*、*Fine-grained reactivity* | Svelte 三页的正文全部；Solid 的 `batch`、`onCleanup`、*Effects* 全文 | Solid *Fine-grained reactivity* 只读了开头（第 18–60 行）和"同步追踪"一节（第 255–305 行）；代码示例里的类型提示没有读 |
| D13 | chalk book *Coherence*；rustc-dev-guide *Coherence*；Racordon, Flesselle, Pham, *On the State of Coherence in the Land of Type Classes*, Programming 10(1), 2025 | chalk 页全文；rustc-dev-guide 页全文；Racordon 的摘要、§1（15:3）、§2.6–2.8（15:9–15:11）、§3.1 的开头（15:11–15:12）、§3.2 与 §3.2.1、§3.2.2（15:14–15:17）、§5 结论（15:20） | Racordon §2.1–2.5 只扫读；§4（Scala 的非唯一性方案）**未读** |

需要说明的两点：

- C14 的一致性定理是**纸面证明**，在附录 A，文中没有提机械化。[docs/research/incremental.md](../incremental.md) 1.1 节说的 Twelf 机械化指的是另一篇 [AcarBD07]，不是 C14。
- D13 的三份材料都**没有定理**。chalk 页自注"has not been vetted for accuracy of the current implementation"；Racordon 是比较性的综述，只给了 coherence 的定义和例子。

## 1. C14：自调整栈机的从头一致性

### 1.1 模型

- 中间语言 IL 有两种特殊形式（§2.3，第 5 页）。`update e` 是更新点："during change propagation, the computation of e can be recovered from the program's original computation and reevaluated. This reevaluation is necessary exactly when the original computation of e contains reads from the store that are no longer consistent within the context of new computation." `memo e` 是记忆点："during reevaluation, a previous computation of e can be reused in place the present one, provided that they match."
- 执行记成迹 T，迹记录记忆点、更新点、存储操作与栈操作（§2.4，第 6 页）。追踪机有三种迁移模式（第 10 页）：求值（evaluation）生成新迹，撤销（undoing）"removes actions from the reuse trace"，传播（propagation）"replays the actions of the reuse trace"。
- 撤销一次分配时把位置标为垃圾 ℓ ↦ ⋄（第 13 页，规则 U.1）。

### 1.2 一致性的定义与定理

§4 开头（第 12 页）原文："we show that when run from scratch (without a reuse trace), the results of the tracing machine are consistent with the reference machine, i.e., the final machine values and stores coincide. To extend this property beyond from-scratch runs, it is necessary to make an additional assumption: we require each IL program run in the tracing machine to be compositionally store agnostic (CSA)."

- **Definition 4.1 (SA)**（第 12 页）："If σ, ϵ, ρ, e →r* _, _, ρ′, update e′, then there exists ν such that w = ν whenever _, ϵ, ρ′, e′ →r* _, ϵ, ϵ, w." 直观的说法在同页："whenever an update instruction is performed during its execution, then the value sequence that will eventually be popped is already determined at this point and, moreover, independent of the current store."
- **Definition 4.2 (CSA)**："If σ, ε, ρ, e →r* σ′, κ, ρ′, e′, then SA(σ′, ρ′, e′)."（即 SA 在执行中处处成立。）
- **Theorem 4.2 (Consistency of from-scratch runs)**（第 12 页）："If ⟨ε, ε⟩, σ, ε, ρ, αr →t* ⟨_, _⟩, σ′, ε, ε, ν then σ, ε, ρ, αr →r* σ′, ε, ε, ν."
- **Theorem 4.3 (Consistency)**（第 13 页）："Suppose ε, σ1, ρ1, αr1 ⇓ T1, σ′1, ν1 and CSA(σ1, ρ1, αr1).
  1. If T1, σ2, ρ2, αr2 ⇓ T′1, σ′2, ν2 then ε, σ2|gc, ρ2, αr2 ⇓ T′1, σ′2|gc, ν2
  2. If T1, σ2 ↷ T′1, σ′2, ν2 then ε, σ2|gc, ρ1, αr1 ⇓ T′1, σ′2|gc, ν2"

  作者的解读（同页）："when run over an arbitrary from-scratch generated trace T1, the machine produces a result consistent with a from-scratch run of the program that generated T1. Note that in each case the initial store may be totally different from the one used to generate T1." 其中 σ|gc 去掉标为垃圾的位置。
- **证明**：对生成 T1 的从头执行的长度归纳（§4.3，第 13 页），需要把定理加强。加强用到两个迹上的谓词：`T fsc`（from-scratch consistent，附录定义 A.4）与较弱的 `T ok`，后者是因为求值模式下的撤销会把重用迹变成"no longer from-scratch generated"。附录里的完整版是 Theorem A.22（第 35 页）。
- **CSA 怎么满足**：§5 的目的地传递风格（DPS）变换。Theorem 5.1 "DPS programs are CSA"，Theorem 5.2 "DPS preserves extensional semantics"（第 14 页）。

### 1.3 与演算对照

| C14 | 演算 |
|---|---|
| 从头执行（无重用迹） | 只插入幸存组件的执行 `DRun init [] (map IIns (scomps ins))` |
| 带重用迹的变化传播 | 任意编排历史下的执行 `DRun init [] ins`：插入、dispose、restart、reset 与生命周期步任意交错 |
| 结论：迹、存储（去垃圾）、返回值与从头执行一致 | 结论：`AgreeL`，即 fiber 在规范名下一一对应，组件与是否 Active 相同，每个键在对应的拥有者下都有绑定，服务状态按 ≃ 相等（`SpawnConf.v:904`） |
| σ\|gc：撤销分配留下的垃圾不计 | `AgreeL` 只比较还在的 fiber 与还在的绑定；撤回的 provision 已从 `binds` 删除，`L-Remove` 删掉的 fiber 不在表里 |
| 位置相同 | 名字不同，按规范名 `CN` 对应（调度不同，`next` 分到的名字不同） |
| 侧条件 CSA：更新点之后要弹出的值与存储无关 | 侧条件 `ConfHyps`、`Covers`、`TotalProv`、`Obligations`。作用相同：`Episode.v` 的理想轨迹只依赖所解析 provision 的**初始**状态与本 fiber 自己的操作（`tr_done_eq`，`Episode.v:272`），别的 fiber 在同一键上的操作可以挪开而不改变结果（`HCom`、`HRI`） |
| 撤销模式 | `L-Undo`：逆序执行撤销项 |

两者有一处根本差别：C14 的增量执行会**重用**旧迹，演算的 divert 与 leave **整段撤销**再从 `body` 重跑。所以 C14 的定理是"重用不改变结果"，演算的定理是"调度与历史不改变结果"。演算没有重用，从头一致性在演算里退化为合流加静态组装。

## 2. C15：链接集合的可靠性

### 2.1 定义

- **Definition 5-1 (Linkset structure)**（第 6 页）："Consider the structure L ≡ E0 | xi ↦ Ei ⊢ ℑi (i∈1..n), where each ℑi has the shape ai : Ai. Let imp(L) ≜ dom(E0) be the imported names of L. Let exp(L) ≜ {x1, ..., xn} be the exported names of L."
- **Definition 5-2 (Linksets)**（第 6 页）："linkset(L) ⇔ • env(imports(L)), and env(exports(L)) • for all i∈1..n, we have env(E0, Ei) and dom(Ei) ⊆ exp(L) • imp(L) ∩ exp(L) = ∅." 其中 env(E) 表示 E 中的变量两两不同（Definition 3-1）。作者随后说明："This completeness condition, however, does not guarantee the absence of cyclic dependencies."
- **Definition 5-3 (Intra-checked linksets)**："intra-checked(L) ⇔ • linkset(L) • E0 ⊢ ◇ and, for all i∈1..n, we have E0, Ei ⊢ ℑi." 对应分别编译。
- **Definition 5-4 (Inter-checked linksets)**："inter-checked(L) ⇔ • intra-checked(L) • for all j,k∈1..n, x, A, E′, E″, if Ek has the form E′, x:A, E″ and x≡xj then A≡Aj." 对应模块间的类型检查。
- **Definition 5-10 (Linkset compatibility)**（第 7 页）："L ÷ L′ ⇔ imports(L) ÷ imports(L′), imports(L) ÷ exports(L′), imports(L′) ÷ exports(L), and exp(L) ∩ exp(L′) = ∅."

### 2.2 定理

- **Lemma 3-3 (Linking)**（第 5 页）："If E1, x:A, E3 ⊢ ℑ and E1, E2 ⊢ a : A and dom(∅, x:A, E3) ∩ dom(E2) = ∅, then E1, E2, E3 ⊢ ℑ{x←a}."
- **Lemma 5-11 (Inter-checked merge)**（第 7 页）："If inter-checked(L), inter-checked(L′), and L ÷ L′, then inter-checked(L+L′)."
- **Definition 6-1 (Linking steps)**（第 7 页）：在 L 中找到 x ↦ ∅ ⊢ a:A 与 y ↦ x:A′, E ⊢ ℑ，把后者换成 y ↦ E ⊢ ℑ{x←a}。
- **Proposition 6-3 (Subject reduction for linking)**（第 8 页）："If inter-checked(L) and L ⟶⟶ L′, then inter-checked(L′)."
- **Proposition 6-4 (Linking is confluent)**："Assume linkset(L). If L ⟶⟶ L1 and L ⟶⟶ L2 then there exists an L3 such that L1 ⟶⟶ L3 and L2 ⟶⟶ L3." 证明的关键是 linkset 保证片段名两两不同，所以两个链接步要么相同，要么作用在不同片段上。
- **Proposition 6-6 (Link properties)**（第 8–9 页），五条：Termination、Compatibility、Reduction Soundness、Reduction Completeness，以及 "Linking Soundness. If inter-checked(L) then Link(L) = ⟨L′, r⟩ for some L′ and r, and inter-checked(L′)."
- **Theorem 7-6 (Separate compilation and merge)**（第 9–10 页）：两个绑定判断相容时，"inter-checked(⟦E ⊢ d ⦂ S⟧+⟦E′ ⊢ d′ ⦂ S′⟧)"。

注意 Linking Soundness 的结论里 r 可以是 failure：inter-checked 只保证链接不破坏类型，不保证链接成功。链接失败的情形就是 linkset 不完全或有环（Algorithm 6-5："if linked(L) then exit with ⟨L, success⟩, else exit with ⟨L, failure⟩"）。

## 3. D02：Jane Street Incremental

### 3.1 stabilize 与"必要"

`incremental_intf.ml` 第 96–99 行原文："Say that a node is "observed" if there is an observer for it (created via [observe]). Say that a node is "necessary" if there is a path from that node to an observed node. [stabilize] ensures that all necessary nodes have correct values; it will not compute unnecessary nodes."

stabilize 的过程（第 111–122 行）："[stabilize] traverses the DAG in topological order starting at variables that changed since the last stabilization and recomputing their dependents. This is done by using a "recompute heap" to visit the nodes in non-decreasing order of "height" ... To ensure that each node is computed at most once and that its children are stabilized before it is computed, nodes satisfy the property that if there is an edge from n1 to n2, then the height of n1 is less than the height of n2."

实现的目标与不变式（第 250–284 行）：

- 陈旧："Say that a node is "stale" if it has never been computed or if its recompute id is less than the change id of one of its children. A node should be recomputed if it is both necessary and stale."
- 目标："compute all necessary nodes that need to be recomputed. / only compute necessary nodes. / compute each node at most once. / only compute a node after ensuring its children are up to date."
- 不变式之二："[p] is in the recompute heap iff [p] is necessary and stale."
- 结尾："at the end of stabilization, the recompute heap is empty, so the invariant implies that there are no necessary nodes that are stale, i.e. stabilization has computed all necessary nodes that need to be recomputed."

这些是注释里的设计说明，不是定理，也没有证明。

### 3.2 截断（cutoff）

第 123–128 行："The definition of "changes" in step (3) is configurable by user code. By default, a node is considered to change if its new value is not [phys_equal] to the previous value. One can use [set_cutoff] on a node to change its cutoff function"。签名里有 `Cutoff.phys_equal`、`poly_equal`、`of_equal`、`always`、`never`（第 852–869 行）。

### 3.3 bind 与失效

第 191–192 行："When the left-hand side of a bind node changes, stabilization "invalidates" all the nodes that depend on it (because they may use an old value of the left-hand side)." 第 205–206 行："in a stabilization in which [t2] changes, we are guaranteed to not recompute the old [t3], but we have no such guarantee about [t1]."（t3 由 bind 的右侧创建，t1 在外面创建。）

### 3.4 stabilize 期间的输入

`Var.set` 的注释（第 1423–1431 行）："During a stabilization, calling [set] will behave as if [set] was called after stabilization finished: the new value will not be seen (by [value v] or [watch v]) until after the stabilization finishes." 所以一次 stabilize 读到的是开始时的输入快照，在途的输入不会插进来。

### 3.5 失败

第 131–132 行："If [stabilize] ever raises due to an error, then the incremental system becomes unusable, and all future calls to [stabilize] will immediately raise."

## 4. D03：Svelte 5 与 SolidJS

两家文档都没有出现 "glitch" 一词（与 [reading-list.md](../reading-list.md) D 节第 3 条的说明一致）。

### 4.1 Svelte 5

- **派生值**（`$derived`，"Update propagation" 一节）："Svelte uses something called push-pull reactivity — when state is updated, everything that depends on the state (whether directly or indirectly) is immediately notified of the change (the 'push'), but derived values are not re-evaluated until they are actually read (the 'pull')." 接着是截断："If the new value of a derived is referentially identical to its previous value, downstream updates will be skipped." "Understanding dependencies" 一节："When the state changes, the derived will be marked as dirty and recalculated when it is next read."
- **批次**（`$effect`，"Understanding lifecycle"）："Your effects run after the component has been mounted to the DOM, and in a microtask after state changes. Re-runs are batched (i.e. changing color and size in the same moment won't cause two separate runs), and happen after any DOM updates have been applied."
- **清理**（同页）："An effect can return a teardown function which will run immediately before the effect re-runs"；示例注释："a) immediately before the effect re-runs / b) when the component is destroyed"。父子："Teardown functions also run when the effect is destroyed, which happens when its parent is destroyed (for example, a component is unmounted) or the parent effect re-runs."
- **清理看到的值**（同页）："When the teardown function runs, the state change that caused the effect to re-run is momentarily reverted, so that the value is consistent between the effect and the teardown."
- **动态依赖**："An effect only depends on the values that it read the last time it ran."

### 4.2 SolidJS

- **batch**（`batch.mdx`，Behavior 一节）："Downstream computations are deferred until the batch completes. / Nested `batch` calls behave like a single larger batch. / If you read a stale memo or signal inside the batch, Solid updates it on demand before returning the value. / If `fn` is asynchronous, batching applies only to updates before the first `await` or other async suspension point." 示例：批外 `setCount(1); setTotal(5)` 打出 "1 / 0" 与 "1 / 5" 两行，批内只打出 "1 / 5"。
- **onCleanup**（`on-cleanup.mdx`）："The cleanup runs when that scope is disposed or refreshed." Behavior："In a tracking scope such as `createEffect`, `createMemo`, or `createRoot`, the cleanup runs when that scope is disposed or re-executes. / Multiple cleanup functions run when the owning scope is cleaned up." 文档没有说多个 cleanup 的先后顺序。
- **effect 的顺序**（`effects.mdx`）："When a signal updates, it notifies all of its subscribers sequentially but the _order can vary_. ... This means that the order of execution of effects is _not guaranteed_ and should not be relied upon."
- **同步追踪**（`fine-grained-reactivity.mdx` 第 275–277 行）："the system registers the subscriber, runs the effect function, and then unregisters the subscriber — all in a linear, synchronous sequence."

## 5. D13：Rust coherence 与类型类的一致性

- **定义**。Racordon 摘要："coherence, the property that valid programs have exactly one meaning"；15:3 同样的话，引 [20]。chalk 页："given a trait and some set of types for its type parameters, there should be exactly one impl that applies."
- **全局唯一性**（Racordon 15:10）："a radical way to get coherence is to ensure the uniqueness of any model witnessing the conformance of particular type to particular concept, a strategy also known as global uniqueness of type class instances [35]. Stability follows since no amount of inlining can modify the result of implicit resolution"。15:11："The minimum necessary condition to uphold coherence is that implicit resolution be unambiguous."
- **在哪里检查重叠**（15:9）：定义处检查"guarantee that a pair of instances may never overlap"，或使用处检查"verify at each use site that only one model can be resolved"。15:12："Swift and Rust adopt the first option, checking for overlaps at definition sites."
- **模块化的问题**（§3.2，15:14–15:15）：B 和 C 各自给 N 定义了对 P 的实现，"D cannot depend on both B and C, otherwise the program as a whole would violate model uniqueness"；"unless the compiler can see the entire program at once, it cannot possibly tell whether a new definition may cause overlapping elsewhere downstream."
- **孤儿规则**（rustc-dev-guide）："Coherence also results in an error if any other impls could exist, even if they are currently unknown. This affects impls which may get added to upstream crates in a backwards compatible way, and impls from downstream crates. This is called the Orphan check." chalk 页："A consequence of the orphan rules: for every impl that could exist, it only exists in one place — this is key to having a coherent system"；重叠检查要"ensures that no two impls overlap in your program or in any compatible world"。
- **不一致导致不可靠**（Racordon §3.2.2，15:16–15:17）：Swift 6.0 接受 B、C 两个模块各自给 `Int` 定义 `P` 的程序，"Due to this incoherence, the compiler cannot possibly determine the correct memory layout"。作者的分析："Incoherence alone is not responsible for the unsoundness"，还需要两个实现给出不同的关联类型，并且值的布局依赖创建时用的那个实现。

## 6. 问题 1：落定状态是否等于全新加载

### 6.1 已经证明的

结论：**是，已经证明，而且有多个版本。** 先列出 grep 到的定理：

| 定理 | 位置 | 内容 |
|---|---|---|
| `dynamic_agree` | `Dynamic.v:561` | 从初态出发的两次执行，幸存组件序列相同（`scomps ins1 = scomps ins2`），都静止、都无失败，则 `AgreeL` |
| `static_assembly` | `Dynamic.v:602` | 上一条取另一方为"只按原顺序插入幸存组件"，即全新加载 |
| `summary_static` | `Summary.v:120` | 同上，前提换成 `ConfHyps`、`Covers`、`Obligations`、`TotalProv`（第四轮审查后为 `ConfHypsU`、`Covers`、`RankInc`） |
| `esr` | `Ext/ESR.v:62` | 最后一个输入之后：任意调度都终止；停下的 quiet 状态是 settled；无失败时与静态组装 `AgreeL` |
| `self_update` | `Ext/Orchestrator.v:205` | 先 dispose 旧版本、再插入新版本，任意交错，终点与只装幸存者一致 |
| `install_order` | `Ext/Orchestrator.v:192` | 安装顺序是排列时，终点在置换下一致 |
| `incremental` | `OpenWorld.v:305` | 先装 S、落定或不落定，再装 P，与一次装 S ++ P 一致 |
| `open_static` | `OpenWorld.v:267` | 只插入清单 L 内组件的执行，静态组装对整张表之外的部分不敏感 |
| `react_static` | `ReactConf.v:1201` | 含反应的执行，没有反应存活时，与静态组装一致 |
| `reconcile_complete` | `Ext/Reconcile.v:451` | 分组按键做差异更新后，与"从头加载非成员幸存者再加 L"一致（置换下） |
| `nested_complete` | `Ext/Nested.v:1821` | 嵌套分组的同一结论 |
| `vstatic_assembly` | `errors/theories/DynamicF.v:279` | 失败按视图记录的版本：不要求无失败 |

所以 C14 的 Theorem 4.3 在演算里的对应是 `static_assembly` 一族。这与 [incremental.md](../incremental.md) 对照表"变化传播的从头一致性"一行的判断相同（那里标为"近似"）。本节说清楚近似在哪里。

### 6.2 前提与差别

1. **比较的是 quiet 终态，不是任意时刻。** 两边都要 quiet。C14 也只比较跑完的执行，这一点两者一样。演算另有 `quiet_settled`（`Progress.v:541`）：在秩假设下 quiet 推出 settled，所以"落定状态"与"quiet 状态"在这里是同一个东西（`summary_live` 第二部分）。

2. **全新加载的那一侧也要假设 quiet。** 所有定理都把 `DRun init [] (map IIns (scomps ins)) γs rss` 与 `quiet γs` 当作前提，没有一条定理给出"存在这样的 γs"。存在性可以由已有结果拼出：`ReachExists.run_until`（`ReachExists.v:65`）在 `TInv` 下给出一段走到 quiet 的生命周期执行。我用 `Check` 核对过它的签名，只要求 `Bounded`、秩与界，不要求 `Hns`（不 spawn）。再用 `Ext/ESR.v` 的 `drun_lrun` 接到 `DRun` 上即可。这是一条**具名推论**，还没写。

3. **无失败。** 核心版要求两边都无失败 fiber。按视图记录失败的版本 `vstatic_assembly` 去掉了这条前提，但它在 `errors/` 的独立构建里，没有和 `esr` 打包（`Ext/ESR.v` 开头的注释已经说明）。

4. **按重命名与 ≃ 相等，不是逐位相等。** C14 的存储在去垃圾之后逐位相等，位置名也相同；演算按规范名对应，服务状态按 ≃。`AgreeL` 也不比较累加器。证明内部其实得到了更强的东西：`SpawnConf.corr_pair`（`SpawnConf.v:585`；后改为 `corr_pair_w`）说两个对应的 Active fiber 的理想轨迹 evs 相等，这相当于 C14 结论里"迹 T′1 相同"那一半，只是没有导出到 `AgreeL`。

5. **反应。** 有反应存活时，终态不等于全新加载：全新加载没有反应，而存活的反应留下了 spawn 的子 fiber。这是设计如此。`react_agree`（`ReactConf.v:1156`）在"存活的反应相同"（`RxMatch`）的前提下给出一致；`react_static` 只覆盖没有反应存活的情形。C14 没有对应物，因为它的输入只有存储的变化。

6. **"当前目录"若指组件表本身改了。** 演算以一张固定的组件表 `prog` 为参数。在 `prog` 内部，升级写成"dispose 旧组件、插入另一个组件名"，`self_update` 覆盖这一情形；`Ext/Reconcile.v` 开头也说 "A member component carries its spec, so a changed config is another component"。`CatalogExtension.v` 覆盖"给表加行而不改切片内的行"（`catalog_run`，`CatalogExtension.v:233`）。**原地改一行再与新表的全新加载比较**，没有定理。最接近的是 P1 的 `Subst.v`，但那是两张表上的逐步对应，不是"一张表上的历史等于另一张表上的全新加载"。要陈述这一条，需要把 `Subst` 的跨表对应与 `static_assembly` 拼起来，属于**模型扩展**一档的陈述工作（规则不用改，要新的跨表陈述）。

7. **侧条件的对应。** C14 的 CSA 说"更新点之后要弹出的值已经确定，并且与存储无关"。演算的对应物是理想轨迹只依赖所解析 provision 的初始状态与本 fiber 自己的操作，靠 `HCom`、`HRI` 把别的 fiber 的操作挪开。两者都是"子计算的结果不受环境里其他写入的影响"。C14 用 DPS 变换让任意程序满足 CSA；演算没有这样的变换，侧条件要服务自己满足（`ConfHyps`）。

### 6.3 与"每个节点至多算一次"的关系

Incremental 的"compute each node at most once"与 C14 无关，但常与从头一致性一起被提起，这里一并说明。

- 单个输入、起点落定、组件不 spawn 时，**已蕴含**：`reach_L4`（`ReachOnce.v:917`），任何调度下每个 fiber 至多 `L-Begin` 一次。
- 多个输入在途时**不成立**：`ReachTwice.two_inputs`（`ReachTwice.v:187`）。
- 存在一个调度使每个 fiber 至多开始一次，**已蕴含**：`reach_L4_exists`（`ReachExists.v:139`），"先拆后建"，要求不 spawn。

## 7. 问题 2：链接可靠性、一致性与 `WF`、`resolve`

### 7.1 对应关系

| C15 / D13 | 演算 | 状态 |
|---|---|---|
| 片段 xi ↦ Ei ⊢ ai : Ai | 组件：`deps`（Ei）、`provs`（导出名）、`body` | — |
| 导出名两两不同，env(exports(L)) | 在场的 fiber 声明的提供键两两不交：`WF.wf_disjoint`（`Preservation.v:55`）；每个键至多一个绑定：`binds : K -> option Binding` 在类型上就是函数 | 已蕴含（`summary_wf`） |
| 合并要求 exp(L) ∩ exp(L′) = ∅ | 不作为检查的一部分。`OpenWorld.v` 开头的注释说明理由："two components providing one key are never installed together ([EConflict])" | 已有设计说明 |
| intra-checked：每个片段在自己声明的环境下良类型 | `ProvCheck.ProvOK`（`ProvCheck.v:65`）：操作只落在声明的依赖或已经 provide 的键上，provide 的是声明过且未 provide 的键 | 已蕴含 |
| inter-checked：导入的类型与导出的类型一致 | 所有键共用一个服务 Σ，"类型"一致是平凡的；语义上的对应是两边可能在同一键上相遇的操作对被 G 覆盖：`CheckedIn.ck_cov`、`Compat.cp_cov`（`OpenWorld.v`） | 已蕴含 |
| L ÷ L′ | `Compat S P G`：`cp_below`（P 的新组件不在 S 的下方，S 不依赖 P 提供的键，也不被 P 创建）与 `cp_cov` | — |
| Lemma 5-11（Inter-checked merge） | `link_checked`（`OpenWorld.v:78`），文件注释明说"in the shape of Cardelli's lemma 5-11" | 已蕴含 |
| Proposition 6-3（Subject reduction） | `wf_reachable`（`Preservation.v:1108`），即 `summary_wf`：每一步都保持 `WF` | 已蕴含 |
| Proposition 6-4（Linking is confluent） | 单步：`resolve` 是状态的函数，没有选择；整体：`summary_confluence` | 已蕴含 |
| Proposition 6-6 Termination | `Termination.v`，要求秩（`Obligations`） | 已蕴含 |
| Proposition 6-6 Linking Soundness | `begin_requires_deps`（`Ordering.v:327`）：开始时每个依赖都由 Active 的提供者绑定；`checked_no_self_fail`（`ProvCheck.v:365`）：检查通过时，加载步永不以 `EUnresolved` 失败 | 已蕴含 |
| Theorem 7-6（Separate compilation and merge） | `link_confluence`（`OpenWorld.v:285`）与 `incremental`（`OpenWorld.v:305`） | 已蕴含 |
| Link 的 failure（没链完） | 依赖键没人提供时 `target = None`，fiber 停在 `Inactive None`，`settled` 允许这种状态。不报错，等提供者出现（level-triggered） | 设计不同 |
| 循环依赖（Def. 5-2 之后的说明） | 环上的 fiber 都看不到对方 Active，全部停在 `Inactive None`；活性定理的秩假设 `Hrank` 把环排除在前提之外 | 设计不同 |
| coherence："exactly one impl that applies" | 见 7.2 | 具名推论 |
| 孤儿规则："for every impl that could exist, it only exists in one place" | 没有静态的孤儿规则。冲突在三处拦下：`O-Insert` 与 `PSpawn`、`O-React` 按**声明的** `provs` 查 `conflict`（与在场 fiber 的声明重叠就拒绝），`PProvide` 在键已绑定时以 `EConflict` 失败 | 设计不同 |
| 在任何相容世界里都不重叠（chalk 的 `compatible`） | `open_confluence`、`open_static`：清单 L 通过检查并对 spawn 封闭时，结论不依赖表的其余部分；`CatalogExtension.catalog_run`：在闭合切片之外加行不改变执行 | 已蕴含 |

### 7.2 一致性在演算里是哪一条

D13 的 coherence 是"解析只有一个结果"。演算里解析是 `resolve`，它是状态的函数，每个状态下对每个键至多返回一个 pid，所以**单次解析**的唯一性是平凡的。

不平凡的是**不同使用者之间**的唯一性：在同一时刻，所有已安装、在键 k 上有解析的 fiber 是否解析到同一个 pid。这正是 Racordon §3.2.2 的 Swift 不可靠例子要的东西：D 里两个值分别"捕获"了 B 和 C 的实现，于是同一个类型表达式 `S<Int>` 有两种布局。演算的对应陈述是：

> 任何可达状态 γ 中，两个已安装的 fiber 视图里若分别有 (k, p1)、(k, p2)，则 p1 = p2，并且等于 `binds γ k` 当前的 pid。

这条由 `WF.wf_view`（视图中的每一项都有绑定，pid 一致）和 `binds` 是函数直接得到。它就是 [incremental.md](../incremental.md) 课题 D 第 1 条提议的 `view_coherent`。grep 确认仓库里**没有**这个名字，也没有同义的陈述（搜了 `view_coherent`、`same_pid`、`resolve_unique`、`unique_provider`）。定级：**具名推论**。它也是 P2c 的深度 1 情形：P2c 把这条从直接依赖推广到整个上游闭包。

### 7.3 演算与全局唯一性的取舍

- **唯一性的范围。** Rust、Swift、Haskell 要求整个程序里唯一（全局唯一性）。演算只要求**同时在场**的 fiber 之间唯一（`wf_disjoint` 只约束在场的 fiber）。组件表里可以有两个组件都声明提供键 k，它们只是不能同时在场。所以 Racordon §3.2 那种"D 不能同时依赖 B 和 C"在演算里表现为：第二个插入被拒绝（`step` 返回 `None`，这个输入不出现在任何 `DRun` 里），而不是程序被接受后出错。
- **检查的时机。** 演算的检查既不在定义处，也不在使用处，而在**安装时**：`conflict` 在 `O-Insert`、`PSpawn`、`O-React` 时按声明的 `provs` 检查，是保守的过近似（像定义处的重叠检查，两个可能永远不会同时 provide 的组件也会冲突）；`PProvide` 的 `EConflict` 是运行时的兜底。
- **代价。** Racordon 的结论（15:20）认为全局唯一性"works against modular software design"。演算把唯一性限定在在场的 fiber 上，换来的是：两个提供同一个键的插件可以都在目录里，部署时二选一。代价在升级上：新旧两个提供者不能并存，只能 `Recreate`（[incremental.md](../incremental.md) 课题 E）。

## 8. 问题 3：生产级响应式库的承诺，逐条定级

"现有零件"一列只列 grep 确认存在的定理。P2a、P2b、P2c、Fresh、P2s 都**还没有**陈述，见 [A 组精读](../close-reading-a/README.md) 第 2 节；grep `glitch`、`P2c`、`closure_consistent` 在 `theories/` 中没有命中相应的定理。

### 8.1 派生值无毛刺

| 承诺 | 出处 | 演算中的对应 | 现有零件 | 定级 |
|---|---|---|---|---|
| 读到的依赖不会一半新一半旧 | Svelte `$derived` 的 push-pull；Solid `batch`："If you read a stale memo or signal inside the batch, Solid updates it on demand"；Incremental："only compute a node after ensuring its children are up to date" | **P2c**：已安装 fiber 的上游闭包里每个键只解析到一个仍绑定着的 pid | `provider_outlives`（`Ordering.v:352`）、`wf_view`、`binds` 是函数 | 具名推论（A 组定为低难度：对深度归纳） |
| 同一时刻所有使用者看到同一个提供者 | coherence（D13）；FRP 的菱形依赖 | P2c 的深度 1 情形，即 7.2 节的 `view_coherent` | 同上 | 具名推论 |
| 读的时候值是当前的（pull 时先更新） | Svelte："recalculated when it is next read"；Solid 的按需更新 | **Fresh**：上游闭包每个 fiber 都 Active 且 target 等于视图 | 单输入时应能从 `ReachOnce` 的 `UInv` 读出（A 组推测，未写）；多输入时被 `ReachTwice` 否定 | 单输入：具名推论；多输入、任意调度：不成立。要成立须加调度策略或守卫，属模型扩展 |
| 子节点稳定后才计算父节点 | Incremental 第 113–116 行（靠 height 排序的堆） | `L-Begin` 时依赖可见（提供者 Active），但 Active 不等于当前 | `begin_requires_deps` | 弱形式已蕴含；"当前"那一半同上一行 |
| 开始对外服务时依据的是当前世界 | Svelte 的 effect 总在 DOM 更新后、对最新状态运行 | **P2a**：`L-Done` 时视图等于 target | `step_coherent`（`Ordering.v:457`）、`pinv_step` | 具名推论 |
| 一次 stabilize 结束时没有陈旧的必要节点 | Incremental 第 282–284 行 | **P2b**：settled 时每个 Active fiber 的 target 等于视图。演算的"陈旧"就是 target ≠ 视图，"堆非空"就是有生命周期步可走 | `quiet_settled`（`Progress.v:541`）、`summary_live`、`settled_fiber` 的定义、`divert_when_changed`、`leave_when_changed`（`Ordering.v:475`、`487`） | P2b 本身：具名推论；"结束时没有陈旧节点"：已蕴含（quiet ⇒ settled） |
| 结束时的值等于从头算 | Incremental 的 "all necessary nodes have correct values" | 第 6 节 | `static_assembly`、`esr` | 已蕴含 |

另有一处值得记下的差别。`O-React` 只要求 fiber Active，不检查 target（`Calculus.v` 中 `step` 的 `OReact` 分支）。所以一个 target 已经变成 ⊥、还没 `L-Leave` 的 fiber 仍可以被触发反应，反应在旧视图上运行。P2c 对它仍然成立（旧视图仍然一致、仍然绑定），但它不是当前的。Svelte 与 Solid 的 effect 不会在陈旧的 memo 上运行。要排除这种情形，需要给 `O-React` 加 `target_is` 守卫，属**模型扩展**；也可以认为反应由环境触发，环境自己负责，那就**不适用**。

### 8.2 批次原子

| 承诺 | 出处 | 演算中的对应 | 现有零件 | 定级 |
|---|---|---|---|---|
| 批内的多个输入一起生效，中间没有计算 | Solid："Downstream computations are deferred until the batch completes"；Svelte："Re-runs are batched" | 若干编排输入紧挨着施加、中间不插生命周期步。`DRun` 允许这样排，但不强制 | `DRun`（`Dynamic.v:93`） | 可表达；"强制"属模型扩展（把一组输入打成一个原子标签） |
| 批后每个下游只重跑一次 | Svelte："changing color and size in the same moment won't cause two separate runs"；Solid 批内只打出一行 | 一批输入之后每个 fiber 至多 `L-Begin` 一次 | `ReachTwice.two_inputs`：g0 落定后**紧挨着**施加 `OInsert` 与 `ORestart`（g1、g2，`ReachTwice.v:121–122`），`bad` 调度下 D 开始两次。即使输入成批，任意调度下也不成立。`reach_L4_exists`：存在一种调度使之成立（不 spawn） | 存在形式：已蕴含。任意调度：不成立。要像 Svelte、Solid 那样由运行时保证，须加调度策略（先拆后建，或按秩），属模型扩展 |
| 直接依赖同时变化只重跑一次 | Svelte 的 color、size 例子是一个 effect 直接读两个 state | 一个 fiber 的两个直接提供者在同一批里被重启 | 无定理。粗略论证：两个提供者都 Unloading 时 target 为 ⊥，守卫 `held` 让它们等依赖者先离开，依赖者在两者都重新 Active 前不能开始。`ReachTwice` 的反例需要一个中间层仍以旧视图 Active，深度 1 不出现 | 具名推论（待证，需要限定深度 1 或无中间层） |
| 批内读不到中间状态 | Solid 示例：批外先打出 "1 / 0"，批内只打出 "1 / 5" | 一批输入之后开始的每个 episode 读到的闭包都是"整批生效后"的世界 | `ReachTwice` 的 `bad`：D 在 A 仍以旧视图 Active 时开始，读到的是批前的 A | 即多输入下的 Fresh，任意调度下不成立；opacity 式的弱形式是 **P2s**（A 组定为高难度，未做） |
| stabilize 期间的输入推迟到下一轮 | Incremental `Var.set` 的注释 | 演算的输入可以在任何时候到达，与生命周期步交错 | 每个 episode 在 `L-Begin` 一步取定视图，之后只读钉住的 pid，这是逐个 fiber 的快照，不是全局快照 | 全局快照：模型扩展；逐 fiber 快照：已蕴含（`fiber_step` 的视图条款，`Ordering.v:163`） |
| 嵌套的 batch 等于一个更大的 batch | Solid | 无对应 | — | 不适用 |

### 8.3 先清理再重跑，以及撤销的顺序

| 承诺 | 出处 | 演算中的对应 | 现有零件 | 定级 |
|---|---|---|---|---|
| 重跑之前先跑完清理 | Svelte："immediately before the effect re-runs"；Solid："the cleanup runs when that scope is disposed or re-executes" | `L-Begin` 只接受 `Inactive None`；Unloading 只经 `L-Unloaded` 回到 Inactive，而 `L-Unloaded` 只接受空累加器。所以同一 fiber 的两次 `L-Begin` 之间，上一段的每个撤销项都已执行 | `Calculus.v` 的 `step`（`LBegin`、`LUnloaded` 分支）；`fiber_step` 给出生命周期自动机（`Ordering.v:163`），但它的 `Same` 不含"累加器为空"这一条 | 具名推论（直接由规则得到，没有陈述） |
| 销毁时也跑清理 | Svelte 的 b)；Solid 的 disposed | `O-Dispose` 之后 target 为 ⊥，fiber 经 `L-Leave` 或 `L-Divert` 进入 Unloading 并撤销全部累加器 | `recovery_exact`、`summary_recovery`（`Summary.v:87`）：卸载后服务状态等于影子执行 | 已蕴含 |
| 清理看到的是旧值 | Svelte："the state change that caused the effect to re-run is momentarily reverted, so that the value is consistent between the effect and the teardown" | Unloading 保留旧视图；撤销项按旧 pid 作用；提供者在依赖者离开之前一项都不撤销，所以依赖者撤销时面对的是提供者的全部效应 | `fiber_step` 的视图条款；`provider_outlives`；`unload_waits`（`Ordering.v:405`）；`withdraw_waits`（`Ordering.v:365`） | 已蕴含，而且比 Svelte 强：Svelte 只临时还原触发重跑的那个值，演算让整个上游都停在旧状态，直到依赖者撤销完 |
| 父节点销毁或重跑时，子节点先清理 | Svelte："which happens when its parent is destroyed ... or the parent effect re-runs"；Solid 的所有权树 | 父 fiber 撤到 `USpawn m` 时先让子 fiber 退出（`L-RetireChild`），子 fiber 不在了才越过这一项 | `parent_waits_child`（`Ordering.v:391`） | 已蕴含 |
| 一个作用域里多个清理函数的顺序 | Solid："Multiple cleanup functions run when the owning scope is cleaned up"，**没有说顺序** | 累加器是 LIFO，后做的先撤 | 规则本身；`recovery_exact` 在效应层面依赖它 | 已蕴含（演算比 Solid 的文档多给了顺序） |
| 多个 effect 之间的顺序 | Solid："the order of execution of effects is _not guaranteed_" | 生命周期步的调度任意 | `summary_confluence`：终态与调度无关 | 已蕴含（演算证明了顺序不影响终态，Solid 只是声明不保证顺序） |
| bind 左侧变了，右侧创建的旧节点不再重算 | Incremental 第 205–206 行 | 父 fiber 离开时退役它 spawn 的子 fiber；被退役的子 fiber `disposed` 为真，target 为 ⊥，`may_step` 不让它走 `PDone` | `parent_waits_child`；`may_step` 的定义 | 部分成立：子 fiber 在途的 `L-Step` 仍可落地（惯性），只是不能收尾。"一步都不再走"属模型扩展，并且与 Cordis 的惯性语义相悖 |

### 8.4 截断与"必要节点"

| 承诺 | 出处 | 演算中的对应 | 现有零件 | 定级 |
|---|---|---|---|---|
| 默认按物理相等截断 | Incremental 的 `phys_equal`；Svelte 的 "referentially identical" | 视图按 pid（provision 的身份）比较。提供者没有重新 provide，pid 不变，依赖者不动 | `reach_L1`（`Reach.v:395`）：输入波及范围之外的 fiber 记录不变、target 不变、没有可走的规则 | 已蕴含（身份截断） |
| 自定义截断（值相等就不往上传） | Incremental `set_cutoff` | 提供者重启后重新 provide ≃ 的初始状态时，依赖者不重载 | 无。[incremental.md](../incremental.md) 3.3 节说明一般情形做不到：服务状态共享且可变，依赖者的写入住在提供者的绑定里 | 模型扩展（课题 C，只读依赖者的正面结论） |
| 只计算必要节点 | Incremental 的 "necessary" | 演算是急切的：能加载的 fiber 都加载 | — | 不适用 |
| 出错后整个系统不可用 | Incremental 第 131–132 行 | 失败停在单个 fiber 的 `Inactive (Some ξ)`，别的 fiber 继续 | `errors/` 的局部失败 | 不适用（演算的选择相反） |
| 动态依赖：只依赖上次读到的 | Svelte："An effect only depends on the values that it read the last time it ran" | 依赖在组件里静态声明（`deps`） | — | 不适用 |

## 9. 结论

1. **从头一致性已经证明。** `static_assembly`、`summary_static`、`esr` 以及 `OpenWorld.incremental`、`self_update`、`reconcile_complete`、`nested_complete`、`vstatic_assembly` 都是它的实例。与 C14 相比，差别在于按重命名与 ≃ 比较、要求两边 quiet、核心版要求无失败、有反应存活时不比较。演算没有"重用"，所以从头一致性在这里就是合流加静态组装。缺的只有两条陈述：
   - 全新加载那一侧 quiet 状态的存在性（由 `run_until` 加 `drun_lrun` 拼出）；
   - 原地改组件表的一行之后与新表的全新加载比较（要把 `Subst` 与 `static_assembly` 拼起来）。
2. **链接可靠性已经证明。** Cardelli 的 Lemma 5-11 就是 `link_checked`，Proposition 6-3 就是 `wf_reachable`，Theorem 7-6 就是 `link_confluence` 与 `incremental`。演算与 Cardelli 有两处不同：
   - 缺导入不算失败，而是等待；
   - 导出不交不作为静态检查，而是在安装时拒绝。

   coherence 对应"同一时刻所有使用者解析到同一个 pid"，即 `view_coherent`。它由 `wf_view` 直接得到，还没有写成定理。演算的唯一性只限于在场的 fiber，避开了 Racordon 所说的全局唯一性对模块化的伤害，代价是新旧提供者不能并存。
3. **生产库的三类承诺。**
   - **派生值无毛刺**：一致性那一半就是 P2c（具名推论）；当前性那一半是 Fresh，单输入时是具名推论，多输入时不成立。
   - **批次原子**：在演算里**不成立**。`ReachTwice` 正好是一个两输入的批，任意调度下 D 开始两次。只有存在形式 `reach_L4_exists` 成立。要像 Svelte、Solid 那样由运行时保证，需要调度策略，属模型扩展。
   - **先清理再重跑**：已经蕴含或只差一条具名推论，并且演算给得比两家文档更强：清理时整个上游停在旧状态，作用域内按 LIFO，终态与 effect 的顺序无关。

可以顺手补上的具名推论，按工作量从小到大：

- `view_coherent`（7.2 节）；
- 两次 `L-Begin` 之间上一段的撤销项全部执行（8.3 节第一行）；
- 全新加载一侧 quiet 状态的存在性（6.2 节第 2 条）；
- P2b、P2a、P2c（A 组的顺序）。

需要扩模型的有三项：

- 批次的"每个下游只重跑一次"在任意调度下成立，需要调度策略；
- `O-React` 加 `target_is` 守卫，排除在陈旧视图上运行反应；
- 原地改组件表后的从头一致性。
