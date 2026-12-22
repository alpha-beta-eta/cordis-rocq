# P2 无毛刺：三篇论文精读笔记

目的：为演算陈述 P2（`docs/properties/PROPERTIES.md` 第 2 节）准备定义与证法。三篇是：

- **A01** Drechsler, Mogk, Salvaneschi, Mezini, *Thread-Safe Reactive Programming*, PACMPL 2(OOPSLA), Article 107, 2018（REScala 的 MV-RP 调度器）。
- **A02** Neamtiu, Hicks, Foster, Pratikakis, *Contextual Effects for Version-Consistent Dynamic Software Updating and Safe Concurrent Programming*, POPL 2008；以及扩展版 UMD CS-TR-4920（含证明）。
- **A03** Guerraoui, Kapałka, *On the Correctness of Transactional Memory*, PPoPP 2008（opacity）。

## 0. 读了什么、怎么读的

用 pymupdf 抽全文后逐段读。页码约定：A01 用正文印的页码 `107:N`（与 PDF 第 N 页一致）；A02 POPL 版与 A03 抽出的文本里没有印刷页码，写"PDF 第 N 页"；A02 TR 的印刷页码与 PDF 页码一致。

| 文献 | 全文精读 | 略读 / 未读 |
|---|---|---|
| A01 | §1–§4 全部（107:1–107:17），§6 相关工作，§7 结论 | §5 评测（107:17–107:25）只扫了结论段；定理 1 的证明不在本文，在作者的扩展技术报告 [Drechsler et al. 2018]，本地没有，**未读** |
| A02 POPL | §1–§3 全部（PDF 第 1–10 页），§5.2 DSU 相关工作，§6 结论 | §4 线程共享分析（PDF 第 10–11 页）略读 |
| A02 TR | 定理与引理的陈述：附录 A（核心效应系统）、附录 B（Proteus-tx）全部陈述；Lemma B.11、B.14、B.16、Theorem B.18 的原文 | 各引理的逐案证明**未逐行核对** |
| A03 | 全文（PDF 第 1–10 页） | 定理 2、定理 3 的证明在其完整版 [10]，本地没有，**未读** |

## 1. A01：REScala 的线程安全响应式编程（MV-RP）

### 1.1 模型

- 依赖图 DG：输入 Var / Event，派生 Signal / Event，边是数据流依赖。动态依赖：重新求值时可以发现或丢弃边。
- 操作分三类（§3.1，107:6–107:7）：读节点值（`now`、`before`、`after`、`depend`）；传播（`update`、`reev`、`invoke`）；动态改边（`discover`、`drop`）。
- 静止状态（§2.2，107:5）原文："While the RP system is quiescent and all Signals' values are up-to-date in terms of the input values of their computations, we say the DG is in a consistent resting state." 每次输入引起一次传播，"which takes the DG from one consistent resting state to the next."
- 事务（§3.3，107:10）："every s.now call thus is a transaction containing a single read, and every update(...) call is a transaction that contains all the reads and writes of all reevaluations executed by the corresponding change propagation." 也就是说，**一次输入的整次传播是一个事务**。历史是所有事务的操作序列，正确性按历史的置换来定义。

### 1.2 一致性的定义

**无毛刺**（§2.2，107:5）原文：

> Glitch freedom means, that every reevaluation is executed such that all values it reads correspond to the updated consistent resting state of the DG. Under glitch freedom, computations can not observe a set of values that some of which have been updated by the in-progress change propagation, but some will still be updated later.

注意这是单线程下的定义，参照点是"本次传播之后的静止状态"。图 2(d) 是单线程毛刺，图 5（107:8）是两个并发传播交错出来的毛刺：每个线程各自按拓扑序走，仍然会让 `sights(1)` 读到一半新一半旧。

**并发下的正确性**（§3.3，107:10–107:11）：先取可串行化（按 view-equivalence：读出关系相同的置换），再加实时性成为严格可串行化（strict serializability："Transactions must execute their operations in a serializable fashion, and at the same time must have a linearization point within the actual real-time window of their execution."）。然后做四点调整：(1) 以单个节点上的复合操作为调度单位；(2) 只对用户可见的操作要求严格可串行化，`drop`、`discover` 不要求；(3) 任何无毛刺的重新求值顺序都算对，不限于某个传播算法能产生的顺序；(4) 明确加上"无中止"。最后的定义原文（107:11）：

> Correctness property: Summarizing, we therefore define correctness for the execution of concurrent RP transaction as abort-free strict serializability for user-visible operations (now, update, reev, after, before, depend) with reevaluations of every update being executing in any glitch-free order.

所以 A01 里的"无毛刺"在并发下被吸收进"每个事务内部无毛刺 + 事务之间严格可串行化"。

### 1.3 定理

**Theorem 1 (Abort-Free Strict Serializability)**（§4.3，107:15）原文：

> If all mutable state, used by any reactive's user computation to compute its result, is implemented as other reactives and always accessed through before, after and depend calls, then MV-RP produces only abort-free strict serializable histories.

- 前提：用户计算用到的一切可变状态都是反应式节点，并且只经 `before`、`after`、`depend` 访问。
- 证明状态：**纸面证明，在扩展技术报告里**，本文只给直觉（107:15–107:16）。证明基于调度例程的伪代码和多版本理论：多版本可串行化图（MVSG）无环则历史可串行化（Bernstein et al. 1986 的 multiversion theorem）；论证调度器维护的"stored serialization graph"包含 MVSG 的全部路径（过近似），而前者按构造永不成环。严格性来自"读时取尽可能晚的版本"。无中止"is trivial"：调度器没有任何引入中止的例程。文中没有提机械化。
- 重求值顺序改动之后仍无毛刺（retrofitting 部分，107:15）也说"which we prove"，给的是一段非形式论证：改边总发生在汇点重新求值期间，该事务在汇点及其下游都持有第一个占位，所以没有别的事务能在这些节点上已经求值过。

### 1.4 机制（与我们的对照有用）

- **framing 阶段 = 保守两阶段锁（C2PL）**（107:12–107:14）：事务开始前从变化的输入出发遍历 DG，在所有可能重新求值的节点上放占位（placeholder）。只有占位排第一的事务能求值该节点。事务要等它在序列化图中的所有前驱都完成 framing 才进入执行，否则可能漏掉前驱计划中的写，被迫中止。
- **MVCC**：每个节点保留版本历史，读可以"在过去"执行，返回旧版本。
- **retrofitting**：动态加边的写在实时上晚于其串行化位置时，改写其他节点的版本历史（补占位、补入队），而不是中止。
- **完成与回收**（§4.5，107:17）：事务要等所有前驱完成才算完成；旧版本保留到没有后续事务可能读它为止。

### 1.5 明确不保证的

- 活性、公平、吞吐没有定理；死锁的避免靠 C2PL 的非形式论证。
- 定理 1 的前提排除了经由反应式之外的可变状态读取。
- 显式事务（§4.4）要求用户声明可能变化的输入集合。
- 论文的出发点是不允许中止（§1，107:2："the common practice of aborting and redoing transactions is inapplicable due to side-effects in reactive computations"；§3.2，107:9 同理）。用 ScalaSTM 的 STM-RP 被明确判为不满足正确性（107:18："it provides strict serializability, but is not abort-free"）。

## 2. A02：上下文效应与事务版本一致性（TVC）

### 2.1 上下文效应（§2）

判断形如 Φ; Γ ⊢ e : τ，Φ = [α; ε; ω]：ε 是 e 自身的效应，α 是先前效应（e 开始求值之前整个程序已做的），ω 是将来效应（e 求值完之后还要做的）。顺序组合子 `XFLOW-CTXT`（PDF 第 3 页图 2）：Φ1 的将来 = ε2 ∪ ω2，Φ2 的先前 = ε1 ∪ α1。子类型在先前与将来效应上逆变。

定理（POPL PDF 第 4 页；TR 附录 A）：

- **Theorem 2.2 (Standard Effect Soundness)**：若 Φ; Γ ⊢ e : τ、Γ ⊢ H 且 ⟨1, 1, H, e⟩ −→ε ⟨1, 1, H′, R⟩，则 R 是值 v，存在 Γ′ ⊇ Γ 使 v : τ、Γ′ ⊢ H′，并且 ε ⊆ Φε。
- **Lemma 2.3 (Adequacy of Semantics)**：⟨α, ω, H, e⟩ −→ε ⟨α′, ω′, H′, v⟩ 蕴含 α′ = α ∪ ε 且 ω = ω′ ∪ ε。（语义把效应从"将来"搬到"过去"。）
- **Theorem 2.4 (Prior and Future Effect Soundness)**：在带类型的操作语义推导中，若根满足 α ⊆ Φα、ω′ ⊆ Φω，则每个子推导都有 αi ⊆ Φαi、ω′i ⊆ Φωi。TR 中对应 Theorem A.17，以及作为推论的 Theorem A.18 (Contextual Effect Soundness)（TR 第 35 页，证明只写了 "Sketch"）。
- POPL 版首页脚注说明，该版"differs slightly from the version appearing in the official proceedings in its formulation of the proof of contextual effect soundness"。

### 2.2 TVC 的定义

非形式（摘要，PDF 第 1 页）："TVC ensures that programmer-designated transactional code blocks appear to execute entirely at the same code version, even if a dynamic update occurs in the middle of the block." §3.1（PDF 第 5 页）："transactions execute as if they were entirely the old version or entirely the new version, no matter where an update actually occurs."

判据（§3.1，PDF 第 6 页图 5 之后）：更新点上先前效应为 α、将来效应为 ω、更新的效应为 ε（更新增改的函数与全局变量），可以施加更新当且仅当 α ∩ ε = ∅（如同在事务开头施加，整段算新版本）或 ω ∩ ε = ∅（如同在事务末尾施加，整段算旧版本）。两者都非空则拒绝。

形式（Proteus-tx，PDF 第 8 页图 8）：

- 堆里每个全局符号带一个版本集 ν："all the program versions up to, and including, the current version since the corresponding variable was last updated"。更新时被改的绑定版本集重置为 {n}，其余绑定加入 n。
- 事务栈 Σ 是 (n, σ) 的列表：n 是事务开始时的版本，σ 是迹，记录每次全局符号访问 (z, ν)。
- `traceOK(n, σ) = (∀(z, ν) ∈ σ. n ∈ ν)`。**[TX-END] 只在 traceOK 成立时才能走**，否则卡住。所以"版本一致"被编码为"事务结束不卡住"。
- `updateOK(upd, H, (α, ω), dir)`：dir = bck ⇒ α ∩ dom(upd_chg) = ∅；dir = fwd ⇒ ω ∩ dom(upd_chg) = ∅；外加类型条件。bck 时把事务版本改为新版本，并给迹里未被修改的项补上新版本号；fwd 时事务栈不变。
- 嵌套是开放嵌套：[TX-CONG-2] 中内层事务的效应在外层记为 ∅（PDF 第 7–8 页的讨论）。

### 2.3 定理

- **Theorem 3.1 (Single-step Soundness)**（POPL PDF 第 9 页；TR Theorem B.18，第 59 页）原文要点：若 Φ; Γ ⊢ e : τ，⟦Φ; Γ ⊢ e : τ⟧ = R，n; Γ ⊢ H，Φ, R; H ⊢ Σ，且 traceOK(Σ)，则 e 是值，或者存在一步 ⟨n; Σ; H; e⟩ −→η ⟨n′; Σ′; H′; e′⟩，并且新配置仍满足同样四条（含 traceOK(Σ′)）。
- **Corollary 3.2 (Soundness)**：良类型程序从 ⟨0; (0, ∅); H; e⟩ 出发，或归约到值，或无限运行。
- 证明：TR 附录 B，进展（Lemma B.16，第 55 页）加保持（Lemma B.15 非更新步；Lemma B.13 更新步）。关键不变式是栈良构 Φ, R; H ⊢ Σ（PDF 第 9 页图 9）两条：迹中的符号都在先前效应里（f ∈ σ ⇒ f ∈ α），以及当前效应（尚未执行的部分）中的符号都带着该事务的版本（f ∈ ε ⇒ n ∈ ver(H, f)）。辅助引理：Lemma B.11 (Stack Shapes)，非更新步栈顶版本不变、迹只增；Lemma B.14，非更新步不改任何版本集。
- 证明状态：**纸面证明**（TR），未见机械化。这回答了调研笔记 `dsu.md`（已删去，最后见于提交 b3e4d09）末尾"定理原文（编号、是否机械化）本轮未读到"的问题。

### 2.4 模型与观察对象

事件 η 是一步的效应 ε 或一次更新 µ = (upd, dir)。观察对象是事务迹：事务内每次全局符号访问，连同访问时的版本集。版本是全局程序版本号 n，整个程序一个。

### 2.5 明确不保证的

- 更新的及时性：[NO-UPDATE] 让更新无限推迟也合法；只是统计了 vsftpd 上有多少更新点安全（PDF 第 10 页图 10）。
- 形式模型不含类型改变的更新、状态转换函数、匿名 λ（PDF 第 6 页："Proteus-tx disallows type-altering updates"；"for simplicity we do not model them"）；这些只在实现里处理。
- 不保证更新语义正确，只保证"可归于单一版本"。**不保证当前性**：dir = fwd 时整个事务按旧版本完成。
- 外层事务不对内层事务的效应负责（开放嵌套），所以外层可以前半用旧版哈希表、后半用新版。

## 3. A03：opacity

### 3.1 模型（§4，PDF 第 4–6 页）

- 事件：操作调用 inv_i(ob, op, args) 与响应 ret_i(ob, op, val)，tryC_i、tryA_i，C_i、A_i。中止事件也可以代替操作响应出现（TM 判断事务注定失败时）。
- 历史 H：所有事务事件的全序；H|Ti 是 Ti 的子序列。良构：每个事务形如若干操作执行之后接 ⟨inv, A⟩、⟨tryA, A⟩、⟨tryC, C⟩ 或 ⟨tryC, A⟩ 的前缀。
- 等价：对每个 Ti，H|Ti = H′|Ti。
- 状态：已提交、已中止（统称已完成）、活跃；发出 tryC 而未完成的是 commit-pending。重试是新事务。
- 实时序 ≺H：Ti 已完成，且 Tj 的第一个事件在 Ti 的最后一个事件之后，则 Ti ≺H Tj。
- Complete(H)：把 commit-pending 的事务提交或中止，其余活跃事务中止，得到的完全历史集合。
- 顺序规约 Seq(ob)：对象上操作执行序列的前缀封闭集合；对象语义是 opacity 的参数，不限于读写寄存器。
- 合法（legal）：顺序历史 S 中，Ti 合法当且仅当由 Ti 本身与 S 中排在 Ti 前面的**已提交**事务组成的子历史满足所有对象的顺序规约。

### 3.2 定义

三条要求（§5，PDF 第 6 页）原文："(1) all operations performed by every committed transaction appear as if they happened at some single, indivisible point during the transaction lifetime, (2) no operation performed by any aborted transaction is ever visible to other transactions (including live ones), and (3) every transaction always observes a consistent state of the system."

**Definition 1**（§5.2，PDF 第 7 页）原文：

> A history H is opaque if there exists a sequential history S equivalent to some history in set Complete(H), such that (1) S preserves the real-time order of H, and (2) every transaction Ti ∈ S is legal in S.

两点说明（同页）：commit-pending 事务的提交点对用户不可见，可以对一部分事务已可见、对另一部分尚不可见（例 H4）；opaque 历史的集合不要求前缀封闭，因为历史是逐步产生的，每一时刻的历史都要 opaque。

与既有准则的区别（§3）：可串行化及其变体只约束已提交事务；图 1 的历史满足全局原子性与可恢复性，但被中止的 T2 读到了 x = 1、y = 2，这个组合不属于任何串行时刻，所以不 opaque。动机（§2，PDF 第 2–3 页）：活跃事务读到不一致状态即使之后中止，也可能除零、越界写内存、做不可撤销的 IO。

### 3.3 定理

- **Theorem 2**（§5.4，PDF 第 8 页，图刻画）原文："A history H is opaque if, and only if, (1) H is consistent, and (2) there exists a total order ≪ on the set of transactions in H and a subset V of the set of commit-pending transactions in H, such that OPG(nonlocal(H), ≪, V) is well-formed and acyclic." 前提：只含读写寄存器；同一对象不会两次写入同一值；有一个初始化事务 T0。图的边有四种：实时（Lrt）、读自（Lrf）、读后写（Lrw）、写后写（Lww）。
- **Theorem 3**（§6.2，PDF 第 9 页）：每个 progressive、单版本、保证 opacity 并使用不可见读的 TM，时间复杂度 Ω(k)，k = |Obj|。
- 证明状态：两个定理的证明都在完整版 [10] 中，本文只给定理 3 的直觉；纸面证明，未提机械化。

### 3.4 明确不保证的

- 进展：§7（PDF 第 10 页）原文："opacity, by itself, does not say when transactions should commit." 中止随时允许，只要求被中止的事务也看到一致状态。
- 非事务代码、嵌套事务只在结论里勾勒。
- 定义本身不前缀封闭（见上）。

## 4. 对照：三篇各自的"事务 / 更新 / 版本"在演算里是什么

先说演算里与此相关的事实（`theories/Calculus.v`、`Ordering.v`、`Episode.v`）：

- 一个 fiber 的一段生命（episode）从 `L-Begin` 开始：视图 w 在此刻由 `resolve` 一次算出（每个依赖键的可见 pid，可见即拥有者为 Active），此后整段生命里 w 不变。`L-Step` 中对依赖键的操作一律经 `lookup_view k w` 找 pid（`load_step`），不读当前 target。
- 只有收尾那一步（`PDone`，即 L-Done）要求 `target_is γ n w`（`may_step`；`Ordering.step_coherent`）。其余迭代在 target 转向后也能落地（"惯性"）。
- 供给者活得比消费者长（`Ordering.provider_outlives`）：已安装 fiber 视图里的每个 pid 都仍然绑定着，拥有者仍已安装。撤回一个 provision 要等所有别的已安装 fiber 都不再解析它（`Ordering.withdraw_waits`，守卫 `held`）。每个键至多一个绑定。
- `Episode.EPInv`：每个 Loading / Active fiber 的累加器对应它的程序在视图 w 所指 provision 的初始状态下的一条理想轨迹（`Tr`、`Corr`）。它依赖 `Episode` 节的假设，其中包括同键操作对的交换性 `HCom`、`HRI` 等；`pinv_step` 排除 `O-React`。

对应表：

| 概念 | A01 REScala | A02 TVC | A03 opacity | 演算 |
|---|---|---|---|---|
| 版本 | 节点版本历史中的一项 | 全局程序版本号 n，绑定带版本集 ν | 对象状态（多版本 TM 可有多份） | provision 的 pid；"世界的版本"是键到可见 pid 的映射 |
| 读 | `before` / `after` / `depend` | 全局符号访问，记入迹 σ | 操作执行 | `L-Begin` 时一次性解析视图 w；之后依赖键上的 `POp` 都经 w |
| 事务 | 一次 `update` 的整次传播 | 程序员标的 tx 块 | 事务 | 两种读法：(a) 一个 fiber 的一段生命（episode）；(b) 一个输入（`InputAt`）及其引起的生命周期步 |
| 提交 / 中止 | 无中止 | [TX-END]（traceOK） | C_i / A_i | episode 的 L-Done 进入 Active / `L-Divert`；但 Active **不是终局**，之后还可能 `L-Leave` |
| 一致性检查 | framing + MVCC | traceOK | 合法性 | 视图固定 + L-Done 的 `target_is` |
| 旧版本保留 | 版本保留到无人可读（§4.5） | — | 多版本 TM | 守卫 `held`：pid 保留到无已安装 fiber 解析它 |

两个要点：

1. **episode 天然是"快照读"**。视图在一步之内取定，之后只读被钉住的 pid，所以 opacity 所担心的"活跃事务一半读旧一半读新"（A03 图 1）在单个 episode 内结构上不会出现，连注定要 divert 的僵尸 episode（target 已转向、仍在 `L-Step`）读到的也是一个一致的旧快照。这对应多版本 TM 的"在过去读"，而守卫 `held` 相当于 A01 §4.5 的版本回收规则。
2. **演算选的是"中止 + 撤销"，不是 A01 的"无中止"**。A01 拒绝中止的理由是副作用无法撤销；演算的回答是累加器把副作用都记成可撤销项（`Undo`），divert 时逆序撤销。所以演算更像乐观 TM，正确性要用 opacity 式的"被中止者也看到一致状态"来表述，而不是 A01 的"abort-free"。

## 5. 问题 1：各条性质在演算中的候选陈述

下面 "Fresh γ n" 是一个需要新定义的谓词：n 的**提供者闭包**（视图中各 pid 的拥有者，再递归取它们的视图）里，每个 fiber 都是 Active 且 `target γ m = Some (view_of (life m))`。直观上就是"n 依据的整个上游都是当前的"。

"Cl γ n" 是 n 的视图闭包：n 视图中的 (k, p)，以及闭包中每个 pid 的拥有者的视图中的 (k′, p′)，递归。秩假设保证有限。

### 5.1 P2-tvc：每段生命可归于单一视图（TVC 的直接对应）

TVC 的"事务"对应 episode，"版本"对应视图 w，traceOK 对应 `Corr` 中依赖键那一条：`UOp k p t g` 在 k ∈ deps 时要求 `lookup_view k w = Some p`。

陈述（文字）：对可达状态 γ 中的任何 fiber n，若 `life` 是 `Loading _ acc w`、`Active acc w` 或 `Unloading acc w _`，则 acc 中每个依赖键上的 `UOp k p _ _` 都满足 `lookup_view k w = Some p`。

- 与 `EPInv` 的差别：`epl` 对 `Unloading` 为 `True`。opacity 的要求（2）（3）恰恰包括被中止的事务，所以要把不变式扩到 `Unloading`。因为 w 在一段生命中不变，这一扩展应当只需逐步检查。
- 与 TVC 的差别：TVC 允许 fwd 方向，即事务整段按旧版本完成；演算的 L-Done 还要求视图等于当前 target，比 TVC 强（见 5.2）。

### 5.2 P2a：激活时一致（`PROPERTIES.md` 的原意）

陈述（文字）：在 `Episode` 节的假设下，设 `PInv γ`，`fibers γ n = Some f`，`life f = Loading PDone acc w`，`step γ (LStep n) = Some γ'`。则

- `target γ n = Some w`（`step_coherent` 已给）；
- 对每个 (k, p) ∈ w，`visible γ k = Some p`（由 `resolve` 的规范引理）；
- 存在 evs，`Tr (comp f) (rho γ' w) evs PDone` 且 `Corr γ' (comp f) w acc evs`（`pinv_step` 后取 n 的 `epl`）。

这基本是已有引理的具名推论。限制照 `PROPERTIES.md` 2.4：只对启动部分（无 `O-React`）。

### 5.3 P2a⁺：激活时上游也是当前的（严格当前性）

陈述（文字）：同 5.2 的前提，另加结论 `Fresh γ n`。

- **多输入在途时不成立**，见第 6 节的变体调度。
- **单输入、落定起点、无 spawn 时应当成立**：`ReachOnce.reach_L4` 的证明中，任何 fiber 的第一次 `L-Begin` 发生时下行段已结束，此后上行段不变式 `UInv` 说每个 Active 或 Loading 的 fiber 的 target 都等于视图。由此对每次 `L-Begin` 和 L-Done 都得 `Fresh`。这是推测，应能从 `UInv` 直接读出，尚未写。
- **存在形式**：`ReachExists` 的"先拆后建"调度在下行段结束后同样落入 `UInv`，所以在这种调度下多输入也有 `Fresh`。

### 5.4 P2b：落定时一致

陈述（文字）：`settled γ` 且 `WF γ`，则对每个 Active fiber n（视图 w），`target γ n = Some w`，并且 `Fresh γ n`；进一步，对每个 (k, p) ∈ Cl γ n，`binds γ k` 的 pid 为 p。

由 `settled_fiber` 的 Active 分支、`resolve` 的规范引理、对秩归纳即得。这是 A01"consistent resting state"的直接对应：落定 = 静止且每个值对其输入是最新的。

### 5.5 P2c：闭包一致（FRP 意义下的无毛刺）

陈述（文字）：对任何可达状态 γ（任意调度、任意多个输入在途、含反应），对任何已安装 fiber n，Cl γ n 中每个 (k, p) 都有 `binds γ k = Some b` 且 `pid b = p`。推论：Cl γ n 是函数（同一键只有一个 pid）。

- 这正是"不会出现新的 a 配旧的 b"：若上游某个 fiber Y 依赖 X，已安装的 Y 钉住 X 的旧 pid（`provider_outlives`），每键一个绑定，于是 X 的新 pid 不可能同时绑定；一个 fiber 的整个上游里每个键只有一个版本。A01 图 5 的那种并发毛刺在演算中由此排除。
- 证法：对闭包深度（或秩）归纳，每层用 `provider_outlives`。应当不难。
- 它不说当前性：闭包可能整体是"旧的"（见第 6 节）。

### 5.6 P2s：多输入在途时的可串行化视图（opacity 式）

两种粒度：

**(i) episode 粒度（opacity 的直接对应）。** 历史 = 标签序列；事务 = episode；读 = 视图（及依赖键上的操作）；"已提交" = 到达 Active；"中止" = divert。陈述（文字）：对任何执行，存在 episode 与 provision 撤回事件的一个全序，它扩展实时序，并且每个 episode（包括 divert 的与仍在 Loading 的）的视图 w 恰是此全序中排在它前面、已到达 Active 而尚未撤回的 provision 在其依赖键上给出的 pid。

- 在交错语义里，取 episode 的串行化点为其 `L-Begin` 即可：视图是该步当时的可见绑定，读是原子的。opacity 的困难（读分散在一段时间里）在这里被"一步取视图 + 钉住"消掉了，所以 (i) 应当几乎平凡。它的价值在于把 5.1 的"中止者也一致"讲清楚。

**(ii) 输入粒度（A01 的对应）。** 事务 = 一个输入及其传播。陈述（文字）：从落定的 γ₀ 出发，在执行中施加输入 i₁ … i_m（`ReachMulti.MRun` 的形状）。对每个 episode e（fiber n，视图 w），存在 i₁ … i_m 的某个前缀子集的一个排列 π，它与实时序相容（已全部落定的输入必须排在 e 之前），使得从 γ₀ 依 π 逐个施加输入、每次都走到落定所得的状态 σ 中，n 的对应 fiber 的 target 与 w 对应。

- "对应"是难点：不同调度下 fiber 名与 pid 由计数器 `next` 分配，未必相同（`ReachTwice.two_inputs` 中两条调度恰好相同，是巧合）。要么按规范名（`SpawnConf.CN`）与"哪个 fiber 的哪次 provide"来标识 pid，要么学 opacity 只比较历史而不比较状态。
- 建议的形式化路线：比较历史，即在一条执行内部定义 episode 之间的边（读自：提供者 episode → 读它的 episode；反依赖：读 pid p 的 episode → 撤回 p 的那次撤销；实时），证明图无环，再由无环得出 (i)；(ii) 另需把 episode 归属到输入上，这一步还没有想清楚。

## 6. 问题 2：ReachTwice 与各性质

`theories/Counterexamples/ReachTwice.v` 的实例：E 提供 k0，A 依赖 k0 并提供 k1，D 依赖 k1。g0 落定，E（fiber 0）、A（fiber 1）为 Active。输入 1 插入 D（fiber 4），输入 2 强制重启 E。`bad = [LBegin 4; LLeave 1; LDivert 4; …]`，`good = [LLeave 1; …]`。定理 `two_inputs`：两条调度都走到静止，`bad` 中 fiber 4 开始两次，`good` 中一次，终态 fiber 与绑定相同。

另外在 scratch 文件里用 `vm_compute` 核对了 g2 的状态和一个变体调度（**未入库，只是检查**）：

- g2：E 为 Unloading，视图 []；A 为 Active，视图 [(k0, 2)]，**target 为 ⊥**；D 为 Inactive，target 为 [(k1, 3)]。k0 仍绑定 pid 2（拥有者 0），k1 绑定 pid 3（拥有者 1）。
- 变体 `[LBegin 4; LStep 4]`：D 走到 Active，视图 [(k1, 3)]，此时 `target γ 4 = Some [(k1, 3)]`，而 A 的 target 仍是 ⊥。接 `[LLeave 1; LLeave 4; LUnloaded 4; LUndo 1; LUnloaded 1; LUndo 0; LUnloaded 0; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1; LBegin 4; LStep 4]` 可走到 E、A、D 全部 Active 且 target 等于视图。

逐条判断：

| 性质 | ReachTwice 的关系 | 理由 |
|---|---|---|
| P2-tvc（5.1） | 满足 | 无操作的实例，累加器里没有 `UOp`；一般地 w 在一段生命里不变 |
| P2a（5.2） | 满足；`bad` 中 D 的第一段生命从未激活，对它是空真 | 变体里 D 激活时 `target = Some w`，正是 `step_coherent` 的结论 |
| P2a⁺ / Fresh（5.3） | **被否定**（多输入） | `bad` 本身：D 的 `L-Begin` 发生在 A 的 target 已为 ⊥ 时，所以"开始时上游当前"已不成立；变体：D 在 A 的 target 为 ⊥ 时激活，"激活时上游当前"也不成立 |
| P2b（5.4） | 满足，但只涉及终点 | 两条调度终点静止，静止推出落定（`quiet_settled`，在其假设下）；中间过程与 P2b 无关 |
| P2c（5.5） | 满足 | D 第一段生命的闭包是 {(k1, 3), (k0, 2)}；在 D 仍安装的每个状态里两者都仍绑定：D 钉住 A 的 pid 3，A 钉住 E 的 pid 2（守卫 `held`），E 虽已 Unloading 也撤不回 k0 |
| P2s (i) | 满足 | D 的视图是它 `L-Begin` 那一步的可见绑定 |
| P2s (ii) | 满足，而且给出两种串行序 | `bad` 相当于串行序"输入 1；输入 2"：输入 1（插入 D）落定时 D 对着旧 A 激活，输入 2（重启 E）再让 A、D 各重做一次，D 自然开始两次。`good` 相当于"输入 2；输入 1"：E、A 先重建，D 只开始一次。两个输入在这里可交换，所以终态相同（`two_inputs` 的后半）。D 第一次读到的 {k1 ↦ 旧 A} 正是"只施加输入 1 并落定"的状态里 D 的视图（相对 pid 的对应而言） |

结论：ReachTwice **不是毛刺**。它否定的是 L4（至多一次 `L-Begin`）对所有调度成立，以及严格当前性 Fresh；它与闭包一致、episode 粒度和输入粒度的可串行化都相容，`bad` 只是选了一个"每个输入各自完整传播"的串行序。A01 的模型里同样如此：串行执行 t1、t2，同一节点在两个事务里各重新求值一次。A01 的"至多一次"只在单个事务内成立。

## 7. 问题 3：哪些证法可以搬过来

1. **TVC 的鬼影版本与迹（A02 §3.4–3.5）。** 堆上每个绑定带版本集 ν，事务栈记迹 σ，不变式"迹 ⊆ 先前效应、当前效应的符号都带本事务版本"，而 [TX-END] 卡在 traceOK 上。演算已有同样的结构：`oplog`、`inilog` 是鬼影记录，`Corr` 是迹与累加器的对应，pid 就是版本。直接可用的是两点：
   - 把"一致"编码成"关键步可走 / 不卡住"。在演算里，L-Done 的 `target_is` 就是 traceOK 的位置；P2a 是"L-Done 一旦走了，结论就成立"，形状与 Theorem 3.1 相同。
   - **bck / fwd 二分**可作为 P2s (ii) 的证明骨架：对每个在途输入 i 与每个 episode e，证明要么 i 的波及集与 Cl(e) 的键不相交（可交换），要么 i 对 Cl(e) 的作用全部发生在 e 的 `L-Begin` 之前（bck，e 归于 i 之后），要么全部在 e 的所有读之后（fwd，e 归于 i 之前）。"不会一半"由守卫 `held` 与 `provider_outlives` 提供：旧上游被钉住时，新版本不可能出现在闭包里。这对应 `updateOK` 的两个合取支。
   - 静态的上下文效应本身用处有限：演算是动态检查（target 比较），ω 可以取组件的静态 deps（`Cone` 已经是这种上近似）。

2. **opacity 的历史定义与图刻画（A03 §5）。** 两点可搬：
   - 定义以历史为对象，Complete(H) 处理活跃事务，被中止的事务也必须合法。这给 5.1 把 `Unloading` 纳入、给 5.6 (i) 把 Loading 中的 episode 纳入提供了现成的表述。比较历史而不比较状态，可以绕开 pid 与 fiber 名在不同调度下不一致的问题。
   - Theorem 2 的图刻画（rf / rw / ww / rt 边，无环 ⇔ opaque）适合在 Rocq 中证 5.6：把 episode 与撤回事件作顶点，证明每条边都与某个实际事件的时间先后一致（读自：提供者先到达 Active，读者才能 `L-Begin`；反依赖：`withdraw_waits` 保证撤回发生在所有读者卸载之后），于是图无环。
   - 定理 3 的下界与演算的关系值得一提：其前提之一是"不可见读"。演算的读是可见的：视图记录在 fiber 里，`relied` 与 `held` 读它们，所以不需要逐次验证读集。

3. **REScala 的传播协议不变式（A01 §4.2、§4.3）。**
   - framing 阶段（先在全部可能重算的节点上放占位，前驱都 framing 完才执行）对应 `ReachOnce` 的"下行段先完成"与 `ReachExists` 的"先拆后建"：target 为 ⊥ 与 Unloading 起占位的作用，守卫 `held` 保证"上游先拆完、再有东西开始"。按秩调度版本（incremental 课题 D 第 2 条）可以照 framing 的"等前驱"规则写调度条件。
   - 证明策略：维护一个显式的鬼影串行化图，证明它过近似真实的依赖图并且永不成环（107:15–107:16）。用到 Rocq 里，可以给每个 episode 记一个鬼影的"所属输入 / 时间戳"，作为不变式的一部分逐步保持，而不是在定理里存在量化一个串行序。这比 5.6 (ii) 中直接存在量化排列更容易证。
   - retrofitting（实时上晚到的改边改写历史，而不是中止）对应演算的 divert：两者都是"发现读集过期就补做"，只是 REScala 在版本历史里补，演算撤销后整段重来。

建议顺序：P2c（不变式，最容易，也是"无毛刺"本义）→ P2a、P2b（具名推论）→ 5.1 扩到 `Unloading` → P2a⁺ 的单输入版（从 `ReachOnce.UInv` 读出）→ P2s (i) 的图无环证明 → P2s (ii)，先做带鬼影输入标签的版本。
