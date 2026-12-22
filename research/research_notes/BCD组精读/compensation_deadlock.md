# BCD 组精读：补偿、撤销与死锁

本笔记读五篇文献，回答两个问题：

- 恢复精确性（`recovery_exact`）与补偿事务的 soundness、CRDT 的撤销是什么关系；
- Kobayashi、Padovani 的无死锁与无锁，与活性层及其义务（`Bounded`、秩）是什么关系，类型方法能不能静态地卸掉这些义务。

| 编号 | 文献 | 阅读深度 |
|---|---|---|
| C03 | Korth, Levy, Silberschatz. A Formal Approach to Recovery by Compensating Transactions. VLDB 1990, pp. 95–106 | 全文精读。第 3–6 节的定义与定理逐条读过；证明在技术报告 [10] 里，正文没有，没有读到 |
| C04 | Garcia-Molina. Using Semantic Knowledge for Transaction Processing in a Distributed Database. TODS 8(2), 1983, pp. 186–213 | 第 1–3 节精读（语义一致、步、相容集、反步、语义原子性）；第 4 节的加锁机制与附录 A、B、C 只是略读 |
| C06 | Kobayashi. A New Type System for Deadlock-Free Processes. CONCUR 2006, LNCS 4137, pp. 233–247 | 正文全读。usage 的约化关系与证明在完整版 [8]，没有读到 |
| C07 | Padovani. Deadlock and Lock Freedom in the Linear π-Calculus. CSL-LICS 2014, 10 pp. | 第 1–5 节全读。证明在技术报告 [31]，没有读到；例 3.8、3.9 只看了结论 |
| D10 | Yu, Elvinger, Ignat. A Generic Undo Support for State-Based CRDTs. OPODIS 2019, LIPIcs 153, 14:1–14:17 | 第 4–8 节全读 |

页码：C03 用会议录页码（PDF 第 n 页是第 94+n 页）；C04 用期刊页码（PDF 第 n 页是第 185+n 页）；C06 用 LNCS 页码（PDF 第 n 页是第 232+n 页）；C07 用 PDF 页码；D10 用 LIPIcs 页码 14:n。

文中凡说"已有""没有"某条定理的地方，都在 `theories/` 里用 grep 核对过。

## 0. 结论

1. **恢复精确性与 KLS soundness 不可比，但在两者都适用的地方，我们的结论更强。**
   - 我们的结论是 KLS 定义 1 的一个特例，只差在 = 换成 ≃，并且只覆盖服务状态，不覆盖插件的私有状态。陈述里的比较执行也是固定的：同一段历史删去 n 的操作与撤销，不像 KLS 那样允许任意一段"只含依赖者的历史"。
   - 我们的定理相当于 KLS 定理 1 的推广：去掉了 Constraint 2（补偿事务原子），允许任意多个 fiber 同时撤销，也允许嵌套撤销（spawn）。代价是前提更强：`RevertIndep` 要对程序可能相遇的每一对操作、在每个状态上成立，而 KLS 只要求实际出现的那段历史里两两可交换。
   - KLS 第 6 节的近似 soundness（R-sound），在 R 是等价关系时，取一个更粗的 ≃ 就已蕴含；R 不对称时（"Y 满足 Q 则 X 也满足 Q"）没有对应，需要推广陈述。
2. **Garcia-Molina 的语义原子性就是我们的 Unloading。**
   - 一段执行或者走完所有步，或者在第 j 步停下，然后按逆序执行 c_j … c_1。这正是累加器的 LIFO 撤销。
   - 他的相容集对应我们的 G 与 `Covers`。
   - 他的正确性只要求"一致"（一个谓词成立）。我们要求"等价于没有发生"，更强。
3. **Yu 等的 CRDT 撤销与我们是两种做法，各自的"精确"范围不同。**
   - Yu 不改状态，只记撤销长度，读时把失效的增量滤掉（ν_u）。只有当各增量互相独立（反链）时，结果才是"像从没做过"；增量之间有依赖时会级联失效。
   - 他们把相同的匿名操作视为同一意图，撤销一处，等于把各处一起撤销。我们按出现逐个撤销，要求条目可区分（`ContribConf`：相同条目不满足 `RevertIndep`）。
   - Yu 有 redo、有任意时刻的选择性撤销，我们都没有；我们有交错下的精确定理，他们没有。`Services/Layer.v` 是我们这边最接近 ν_u 的做法。
4. **活性层与 Padovani 的两条性质一一对应。**
   - `summary_live` 的第二个合取项（静止则落定）就是 Padovani 定义 2.1(1) 的无死锁。
   - 第一个合取项（`NoInfiniteRun`）加上第二项，是 Padovani 在相关工作里引用的刻画"lock freedom = deadlock freedom ∧ termination"的强形式：所有调度都终止，而不是存在一条完成的路径。
   - 分工也对得上：无死锁只要 `Above` 良基（Padovani 的无死锁允许负 level）；终止还要 `Bounded` 和有界的秩（Padovani 的无锁要求 level 是自然数，还要 tickets）（第四轮审查后：终止不要 `Bounded`，只要有上界的秩，`TermWF.termination_wf`；`Bounded` 只给步数的数值界）。
5. **秩就是 level，但我们的义务已经是静态的，类型系统里难的部分（通道传递、递归、多态）在演算里不出现。**
   - 秩的推断就是在 `Above` 图上找最长路，EDSL 的 OCaml 分析器已经这样做（`edsl/ocaml/interp.ml` 的 `rank`），Rocq 里还没有验证过的版本。
   - Kobayashi 的规则 A′ 与 Padovani 的多态，指向一个真实的缺口：组件 spawn 自己（递归插件）时，`Above c c` 要求 `rank c < rank c`，现在的义务排除了这种表。放宽它需要按 fiber 定秩，并且另找终止的度量，这是模型扩展。

## 1. 我们这边的陈述

### 1.1 恢复

- **操作与逆**（`Service.v`）。`run a t s = Some (s', g, o)`：操作 a 在 s 上成功，得到后继 s'、逆 g 与输出 o。逆是运行时算出来的，依赖于操作执行时的状态。
- **`WellBehaved a t`**（论文定义 29）：`Witnessed`（`g s' ≃ s`，只在 a 执行的那一点成立）、`Respects`（a 尊重 ≃）、`InvRespects`（g 尊重 ≃）。
- **`RevertIndep a ta b tb`**：对 a 可能给出的每个逆 g，
  1. `shifted g (run b tb x) (run b tb (g x))`：b 在 g x 上失败当且仅当在 x 上失败；成功时后继是 g 作用于原来的后继，逆逐点相等，**输出相同**；
  2. g 与 b 可能给出的每个逆可交换。
- **影子存储**（`Recovery.shadow_apply`）。固定 fiber n。每个事件照真实执行施加，但跳过 n 自己的 `EvOp` 与 `EvInv`；绑定的创建与删除照旧（包括 n 的 provision）。别的 fiber 的操作在影子上失败时保持原状态。
- **`recovery_exact`**（`Recovery.v:1321`）：从 `WF`、`Prov` 且 n 没有挂起项的状态出发，执行任意标签序列，到 n 再次没有挂起项时，每个键上真实状态 ≃ 影子状态（两边同时有绑定或同时没有）。
- **`summary_recovery`**（`Summary.v`）：从初态出发、n 未安装时的版本。前提是 `Revertible G`（所有操作良态，G 中的对在不同 token 下撤销独立）与 `Covers G`（程序可能在同一键上相遇的对 `CoPair` 都在 G 里）。（第四轮审查后改为 `RevertibleU G`：良态只对组件体里出现的操作要求。）
- **运行期效应**：`Runtime.effect_exact`，把 `recovery_exact` 用到反应产生的子 fiber 上。
- **单服务的删除定理**：`Service.omission`。一个操作执行后跟着一串外来步，最后执行它的逆，结果 ≃ 同一串外来步从起点执行的结果，**并且外来操作看到的输出逐个相同**（`snd (exec ts s1) = snd (exec ts s0)`）。
- **因果一致性的读法**：`Reversible.omission_lpu`。

撤销的调度：`LUndo n` 每步撤一个条目，可以与别的 fiber 的任何步交错。整个卸载在 `held` 为真时不能开始，也就是说，只要还有别的已安装 fiber 解析它的某个 provision，它什么都不撤（`Calculus.v:186`）。`UOp` 条目的撤销本身从不失败。

### 1.2 活性

- **`Obligations Kb rank Rb`**：每个组件的程序 `Bounded Kb`（每条路径至多 Kb 步，`Termination.v:55`）；`Above c c' → rank c < rank c'`；`rank c ≤ Rb`（第四轮审查后 `Obligations rank Rb` 只剩后两条）。
  - `Above c c'`（`Progress.v:356`）：c 提供 c' 声明的某个键，或者 c 可能 spawn c'（含反应处理器）。
- **`summary_live`**：从可达状态出发，`NoInfiniteRun`（不存在无穷的生命周期步序列，`Termination.v:1067`），并且 `quiet → settled`。
- **`Waits.v`**：把无死锁拆成三条引理。
  - `waits_above`：Unloading 的 n 等待的 fiber 在 `Above` 上高于 n；
  - `blocked_waits`：静止状态下有东西要撤的 Unloading fiber 一定在等某个 fiber；
  - `rank_progress`：每个元素都等一个更高元素的集合是空集。
  - 文件头已经写明这是 Kobayashi、Padovani 的按优先级无死锁论证。
- **只要良基的那一半**：`Progress.progress_reachable` 只要求 `Above` 的反关系良基，不要求 `Bounded`。它给出：可达状态或者已落定，或者有生命周期步可走。
- **局部版本**（`LiveLoc.v`）：`finitely_many_U`、`local_progress`，以及公平性下的 `eventually_settled`。

## 2. C03 Korth–Levy–Silberschatz 1990

### 2.1 模型

- **事务是程序。** "A transaction is a sequence of operations that are generated as a result of the execution of some program. The exact sequence that the program generates depends on the database state 'seen' by the program."（§3.1，p. 97）
- **比较的对象是假想执行。** "The only formal way to examine a compensated execution is by comparing it to a hypothetical execution of only the dependent transactions, without the compensated-for transaction."（p. 97）
- **状态与操作。** 状态是增广状态（数据库加各程序的私有变量）。操作是增广状态上的函数，至多更新一个实体，至多读一个数据库实体（p. 97）。
- **历史。** 历史既是操作序列，也是这些函数的复合；X ≡ Y 指两者作为函数相等（§3.2，p. 98）。
- **可交换。** "two sequences of operations, X and Y, commute, if (X ∘ Y) ≡ (Y ∘ X)"（p. 99）。因为读也是更新私有实体的操作，"可交换"自动包含"读到的值相同"。

### 2.2 补偿事务的约束（§4.1，p. 100）

- **Constraint 1.** "For all histories X, if X_{T,e} ∘ X_{CT,e} is a contiguous subsequence of X_e, then (X_{T,e} ∘ X_{CT,e}) ≡ I, where I is the identity mapping."
- **Constraint 2.** "Given a history X involving T and CT, there must exist X′ and X″ subsequences of X, such that no transaction has operations both in X′ and in X″, and X ≡ X′ ∘ X_{CT} ∘ X″." 原文的解释是："This constraint represents the atomicity of compensation."
- **Constraint 3.** "Let Q be a predicate defined over the database state, if (O_{dep(T)} ⇒ Q) ∧ (I_T ⇒ Q) then O_{CT} ⇒ Q."
- 原文："Constraints 1 and 2 will be assumed to hold for all compensating transactions, hereafter."

### 2.3 Soundness 与定理 1

- **Definition 1**（p. 100）："Let X be the history of T, CT, and dep(T) whose initial state is S. Let Y be some history of only the transactions in dep(T) whose initial state is also S. The history X is sound, if X(S) = Y(S)."
  - 紧接着的说明："The history Y can be any history of dep(T). As far as the definition goes, different sets of (sub)transactions of dep(T) may commit in X and in Y, and conflicting operations may be ordered differently."
  - p. 101："All direct and indirect effects of the compensated-for transaction, T, have been erased by the compensation."
- **Theorem 1**（p. 101）："Let X be a history involving T, dep(T) and CT. If each of the operations in X_{dep(T)} commutes with each of the operations in X_{CT}, then X is sound."
  - 例 3 给出的见证就是投影 Y = X_{Tj}，并且说明"no condition statements appear in Tj is important"。
- **Definition 2**（通用补偿，pp. 101–102）。按实体分三种情况：T 没有更新、只有依赖者更新的实体保持 X 的值；只有 T 更新的实体恢复成 S(e)；两者都更新的实体取 X_{dep(T),e}(S)。
- **航班例**（p. 102）。T 订座使依赖者的订座被拒；补偿取消 T 的订座，但 reject 计数保留。原文："this example demonstrates a history that is not sound but is nevertheless intuitively acceptable."

### 2.4 近似 soundness（§6，pp. 103–104）

- **Definition 3**：X 与 Y R-commute，若对所有 S，(X ∘ Y)(S) R (Y ∘ X)(S)。
- **Definition 4**："the history X is sound with respect to R (in short R-sound), if there exists a history Y of dep(T) whose initial state is S such that Y(S) R X(S)"，其中 R 是自反关系。典型的 R 是"Q(Y(S)) ⇒ Q(X(S))"。
- **Definition 6**：partially R-sound，只要求每个数据库实体上的值相关。
- **Definition 7**：fixed 程序，即不用私有实体作参数的操作序列。**Definition 9**：linear 程序，即操作序列。
- **Theorem 2**："If the histories X_{dep(T)} and X_{CT} R-commute, X is EWSR, and all programs of transactions in dep(T) are fixed, then X is partially R-sound."
- **Theorem 3**：T 是 serialization point，并且 CT 先于 dep(T) 执行与后于 dep(T) 执行的结果 R 相关时，X 是 R-sound 的。
- **Theorem 4**：R-commute、EWSR、dep(T) 的程序都是 linear、R 传递、dep(T) 的操作保持 R 时，X 是 partially R-sound 的。
- **作者对前提的评价**（pp. 104–105）："The requirements from the dependent transactions in Theorems 2, 3, and 4 are quite severe." 他们由此得出结论：未提交的数据只应外露给满足前提的事务。
- **实现**（§7，p. 105）："a compensating transaction would be driven by a scan of the log starting from the first record of the compensated-for transaction"。

### 2.5 与恢复精确性的对应

| KLS | 本演算 | 关系 |
|---|---|---|
| 被补偿的事务 T | 被卸载的 fiber n | 一致 |
| CT | n 的 `LUndo` 序列，逐条施加存下的逆 | 我们的 CT 是从日志自动得到的，是 KLS §7 设想的实现方式；KLS 允许任意语义补偿（候补名单转正），比我们宽 |
| dep(T) | 其余 fiber | 见下文"依赖的两种形式" |
| Constraint 1 | `Witnessed`：`g s' ≃ s`，只在 a 执行的那一点成立 | 一致，只是 = 换成 ≃ |
| Constraint 2（CT 原子） | 无。`LUndo` 每步撤一条，可以与任何步交错 | 我们不需要它 |
| Theorem 1 的前提：X_{dep(T)} 与 X_{CT} 两两可交换 | `RevertIndep` 的第一半：b 与 g 可交换，并且输出相同 | 同一个条件。我们按操作对静态地要求，并且在所有状态上要求；KLS 只要求实际出现的那段历史 |
| — | `RevertIndep` 的第二半：g 与别人的逆可交换 | KLS 只考虑单个 T 的补偿；我们允许别的 fiber 同时撤销，所以多出这一条 |
| Definition 1 的 Y | 影子存储 | Y 固定为投影；=换成 ≃；只比较服务状态 |
| Definition 2 第三种情况 X_{dep(T),e}(S) | 每个键上的影子值 | 定义 2 是规格，我们是定理 |
| R-sound，R 是等价关系 | 取更粗的 ≃ 实例化 Σ | 已蕴含（前提要对新的 ≃ 重新检查） |
| R-sound，R 不对称 | 无 | 要推广陈述 |

**依赖的两种形式。** KLS 的 dep(T) 是读了 T 写入的事务。本演算里有两种：

- **经由声明的依赖。** 依赖者解析 n 的 provision。这种依赖走级联：`held` 保证 n 在依赖者卸载之前什么都不撤。这正是 KLS 想避免的 cascading abort，演算有意保留了它。依赖者以后可以在别的提供者上重新加载。
- **经由共享键。** 别的 fiber 在同一绑定上操作，例如向注册表贡献条目。这种依赖走补偿，不级联，前提是 `RevertIndep`。`RecoveryDep.v` 进一步证明：依赖者对提供者 provision 的操作，不需要对提供者自己的操作撤销独立，因为两者不会相遇。

**间接效应。** `shifted` 要求外来操作在 g x 上与在 x 上输出相同。所以在共享键上，别的 fiber 的分支不可能受 n 的影响。KLS 担心的"依赖者看到了 T 的写入、据此走了别的分支"，在 `RevertIndep` 下根本不会出现。

- **航班例的位置。** 航班例里，reserve(3) 在 T 的订座撤掉后会成功，撤掉前失败。`shifted` 要求两边同时失败或同时成功，所以这一对不是 `RevertIndep`，我们的定理不适用；KLS 的定义 2 仍给出一个可以接受的规格。这是 KLS 比我们宽的典型情形。
- **单服务层的输出。** 在单服务层，`Service.omission` 已经陈述外来操作的输出逐个相同，于是投影确实是其余程序会产生的历史（操作确定时）。
- **演算层的输出。** 在演算层，`recovery_exact` 只陈述存储。输出相同藏在不变式 R 的 `shifted` 里，没有导出成定理。

### 2.6 强弱判断

**结论的强弱。**

- **≃ 取 = 时。** 由上一节，投影是其余程序在同一调度下会产生的历史，于是 `recovery_exact` 在服务状态上蕴含 KLS 定义 1。前提是服务状态就是 KLS 的数据库状态。
- **反方向不成立。** 定义 1 的 Y 是任意的，可以换序、换分支、换提交集合；我们固定 Y 为投影，并且与真实执行同调度。
- **≃ 比 = 粗时。** 我们的结论弱于定义 1，强于 R 取"保持 ≃-封闭谓词"的 R-sound。
- **没有覆盖的部分。** 私有状态（fiber 的程序位置）不在我们的结论里。KLS 的定义 1 比较整个增广状态（定义 6 才限于数据库实体）。

**比较执行不同。**

- **KLS 的比较对象。** KLS 拿"没有 T 的程序重新执行"作比较。
- **我们的比较对象。** 我们拿"同一历史删去 n 的服务操作与撤销"作比较。n 的 provision 在影子里照样创建、照样删除；依赖者在影子里照样加载在 n 的 provision 上。
- **两种读法。** 前者是程序级的，后者是迹级的，与 Goguen–Meseguer 的 purge 同构（已有调研的说法）。
- **缺的定理。** 要得到程序级的版本，需要一条定理：影子 ≃ 某个执行的存储，在那个执行里 n 的组件换成一个不做服务操作的组件。这是跨两张组件表的陈述，形状与 `Subst.v` 的 `Rel` 相同。**推测**：可以在 `Rel` 之上做，但 n 自己的程序分支依赖操作输出，替换组件要处理这一点。

**前提的强弱。**

- **我们更强的地方。** 我们对所有 `CoPair` 对、所有状态要求 `RevertIndep`，是静态的、按对的条件。
- **KLS 更强的地方。** KLS 的定理 1 要求 Constraint 2（CT 原子），并且只处理一个 T。
- **KLS 定理 2–4 的情形。** 我们没有对应：程序形状受限（fixed、linear）、R 不对称、EWSR。

**总评。**

- 作为定理，`recovery_exact` 是 KLS 定理 1 的推广：去掉 Constraint 2，加上 ≃，允许多个 fiber 同时撤销与嵌套撤销，代价是静态的、更强的交换前提。
- 作为正确性概念，两者不可比：我们在服务状态上更强（固定见证、对任意交错），KLS 在比较执行上更宽（程序级、任意 Y），还有近似版本。
- 已有调研写过"`recovery_exact` 是 KLS 意义下补偿正确性的充分条件（**推测**）"。现在可以改为：在 ≃ 为 =、只看数据库状态时成立；一般情形下是 R-sound（R = ≃）的充分条件。

## 3. C04 Garcia-Molina 1983

- **Definition 3.1**（语义一致调度，p. 190）："(1) the execution of S transforms the database in state D0 into a consistent database; (2) all sensitive transactions obtain a consistent view of the database"。
- **Definition 3.1′**（p. 191）："For each RS object o_i, the final value of o_i produced by S can be produced by some serial execution of the transactions whose actions appear in S."
- **Definition 3.3–3.9**（p. 194）：步（steps）、逐步串行调度、语义类型、相容集 cs(Y)、交错描述集。
  - 交错描述集 h ∈ cs(Y) 的条件：只要 S 逐步串行、一个事务属于 Y、其余都属于 h 中的类型，S 对所有初态都语义一致。
- **Definition 3.10**（反步，p. 195）："For each step s_i (1 ≤ i ≤ n − 1), the users may provide a counterstep or compensating step c_i. (Counterstep c_i contains actions which undo, from a semantic point of view, the actions of s_i.) Rolling back a transaction with its countersteps should not violate consistency. That is, all (stepwise serial) schedules S = (s1, s2, …, sj, cj, cj−1, …, c1) … must be semantically consistent for all initial database states."
- **Definition 3.11**（语义原子性，p. 196）："either s1, s2, …, sn is executed, or one of the sequences s1, s2, …, sj, cj, cj−1, …, c1 (1 ≤ j ≤ k) is executed."
- **Definition 3.14**（p. 196）：正确的机制允许同一事务多次重提交，最后一次走成功序列，之前各次都走某个不成功序列。
- **作者自己的说明**（p. 196）："running the countersteps of a partially executed transaction does not necessarily return the database to its initial state."
- **Assumption 4.3**（p. 198）："countersteps cannot be made to wait and cannot be aborted. If we allow countersteps to be delayed because of resources they need, we could have a situation in which transactions participating in a deadlock could neither be completed nor undone."
- **p. 201**："to back out a transaction we might need to run some countersteps. To run these countersteps, we may need local locks held by another transaction in the cycle."

对应关系：

| Garcia-Molina | 本演算 | 关系 |
|---|---|---|
| 步 s_i、反步 c_i | 一次 `LStep`、它的 `UOp` 条目 | 我们每一步都有反步（每个操作都给出逆），所以每一步都可撤（定义 3.12 的 revocable） |
| 语义原子性（定义 3.11） | `Loading` 中途失败或转向后进入 `Unloading`，按 LIFO 撤销 | 一致 |
| 反步的正确性：撤销后"一致" | `recovery_exact`：撤销后 ≃"没有发生" | 我们更强。只要谓词对 ≃ 封闭并在影子上成立，就在真实状态上成立；反之不然 |
| 相容集 cs(Y)，由用户给出 | G 由服务给出，`Covers G` 检查程序只在 G 内相遇 | 同一个思路：用户声明哪些可以交错，系统据此放行。GM 的单位是事务类型，我们的是操作对 |
| 重提交（定义 3.14） | 卸载到 Inactive 之后，target 仍在时重新 `LBegin` | 每次失败的尝试不留痕迹，是 `recovery_exact` 在尝试边界上的实例（见第 9 节） |
| 反步不能等待（Assumption 4.3） | 卸载要等依赖者（`held`），等子 fiber（`USpawn`） | GM 用"不许等"避免撤销时的死锁；我们允许等，但 `waits_above` 证明等待只向上，`rank_progress` 排除了环。GM p. 201 担心的情形在演算里不会出现 |

## 4. D10 Yu–Elvinger–Ignat 2019

- **撤销长度**（§5.2，p. 14:9）：ulen(o) = 0 若 o 是普通操作，否则 ulen(o′) + 1，其中 o = undo(o′)。
- **Lemma 5**："Let o1 =orig o2. ulen(o1) = ulen(o2) iff o1 ∼ o2; ulen(o1) > ulen(o2) iff o1 ≻u o2."
- **Lemma 6**：合并取最大撤销长度。
- **Theorem 7**（p. 14:10）："Given orig(o) ∼ op, o undoes op iff ulen(o) is a positive odd number; o redoes op iff ulen(o) is a positive even number." 作者说这一节的证明"trivial"，略去。
- **tie 关系**（p. 14:8）："o1 and o2 are the same normal (anonymous) operations" 时 o1 ∼ o2。并发地在两处做的同一个 add(a) 被视为同一意图。
- **UState 与 ν_u**（§6.2–6.3，图 5、图 6，pp. 14:11–14:13）。
  - 撤销不改原 CRDT 的状态，只登记撤销长度："an undo does not alter the state of the original CRDT"。
  - 查询在变换后的状态上做：ν_u(s) = ⊔{x ∈ J(S_T) | x ⊑ s ∧ valid⁺_u(x)}。
  - valid⁺ 让依赖于失效增量的增量一并失效："When a join-irreducible state becomes invalid due to undo …, all states depending on it also become invalid"（p. 14:12）。例子是 GCounter 的 3A 依赖 2A。
  - 只有当增量构成反链（GSet）时，valid⁺ 才等于 valid。
- **"像没做过"只出现在例子里**，没有定理。2PBSet 的例子说"as if a had never been added"（p. 14:13）。协同编辑的例子说（p. 14:14）："The final effect should be as if site A had done nothing and site B performed a deletion." 为此，删除操作按站点命名（C ↪ P(I)），而不用匿名的布尔标记。p. 14:15 说明：改用匿名标记时，撤销一个删除就会让字符重新可见。
- **假设**（§6.1，p. 14:10）："we assume that the state delta of a normal operation op consists of a single join-irreducible state"。复合操作不处理。

对应关系：

- **两种撤销方式。** Yu 的撤销是"读时过滤"，我们的撤销是"写回逆"。演算里最接近 ν_u 的是 `Services/Layer.v`：插件加一层，目标值由活着的层在读时导出，撤销只删层。文件头说明这是为了避开覆盖写的逆依赖状态。`layer_recovery` 把恢复定理读到 ν 一样的导出值上。
- **"精确"的范围。**
  - Yu：增量互相独立时精确；增量有依赖时级联失效，撤掉 2A 也撤掉了 3A，后者可能是别人做的。所以一般情形不是"像没做过"。
  - 我们：`RevertIndep` 保证逐个出现地精确，不级联。级联只沿声明的依赖发生（`held`）。
- **匿名操作。** Yu 把并发的相同操作合成一个意图，撤销一处等于撤销所有处。我们按出现计：`ContribConf` 明确说相同的两个贡献不满足 `RevertIndep`，要靠按组件打标签（E6d）区分。Yu 在 §7 也承认，要得到"像 A 没做过"，必须按站点命名。这与我们的结论一致：精确撤销需要可区分的出现。
- **Yu 有、我们没有的。**
  - redo：重新加载是程序重跑，拿新 token、做新操作，不是 redo；
  - 任意时刻、任意一个操作的选择性撤销：我们只撤整个 fiber，并且 LIFO；
  - 多副本收敛：演算只有一个存储，不适用。
- **我们有、Yu 没有的。** 交错下的精确性定理。Theorem 7 只讲撤销长度的奇偶。

## 5. 问题一的回答

| 对照 | 我们更强 | 对方更强 | 前提 |
|---|---|---|---|
| KLS 定义 1、定理 1 | 结论对任意交错成立，不要 CT 原子；多个 fiber 同时撤销；见证固定为投影，并且同调度 | 比较执行是程序级的，Y 任意；比较整个增广状态；CT 可以是任意语义补偿；有近似版本 | 我们：`Revertible G`、`Covers G`，静态，所有状态。KLS：Constraint 1、2，加上该段历史里两两可交换 |
| KLS 定义 4（R-sound） | R 为等价时，取 ≃ 即得 | R 可以不对称 | 我们要对新的 ≃ 重验 `WellBehaved` 与 `RevertIndep` |
| Garcia-Molina 定义 3.10 | "等价于没发生"强于"一致" | 反步可以是任意语义动作；不要求交换性 | GM：用户担保；我们：`RevertIndep` |
| Yu 的 CRDT 撤销 | 逐出现精确，不级联；交错下有定理 | redo、选择性撤销、多副本 | Yu：增量为单个不可约元；精确只在反链时成立 |

一句话：在两者都适用的服务状态上，恢复精确性是补偿 soundness 的强形式，即"补偿后的状态 ≃ 同一历史删去被补偿者"；它的前提是操作级的、静态的交换条件。补偿文献更宽的部分（程序级比较、不可交换时的近似正确性）本演算没有，属于陈述的推广。

## 6. C06 Kobayashi 2006

- **能力与义务**（§3.1，p. 237）：
  - "A. An obligation of level n (≠ ∞) must be fulfilled by using only capabilities of level less than n."
  - "B. For an action of capability level n (≠ ∞), there must exist a co-action of obligation level less than or equal to n (so as to guarantee that the capability can be eventually exercised)."
  - "The two rules above ensure that there is no cyclic dependency between capabilities and obligations of finite levels; thus, deadlock-freedom is ensured for any action of a finite capability level."
- **弱点**（p. 237）：递归进程（阶乘服务）不可类型化，因为 r 与 r′ 同型，从而同 level。
- **规则 A′**（p. 238）："An obligation of level n on a channel x must be fulfilled by using only capabilities of level less than or equal to n, and if the capability level is n, the capability must be on a channel which has been created more recently than x." "更新"由语法近似：(νx) P 里的 x 比 P 的其他自由通道新。
- **Theorem 2**（p. 244）："If ∅ ⊢≺ P and either P ⪯ (νx)(x!ⁿv. Q1 | Q2) or P ⪯ (νx)(x?ⁿy. Q1 | Q2) with n ∈ Nat, then P −→ R for some R." Corollary 1 把它推广到可达的 Q。
- **保证的强弱**（§2.1，p. 235）："if it is ever executed, v will eventually be received by some process or the whole process diverges"。这是带"除非发散"的弱形式。
- **类型推断**（§3.7，p. 244）："there is a complete algorithm to decide whether there exists P′ such that ∅ ⊢∅ P′ holds and P and P′ coincide except for capability annotations." 算法先抽取约束，再化成 rel(U)，最后归约到 Petri 网可达性。
- **相关工作**（§6，p. 246）："Some type systems [6, 7] can guarantee a stronger property that certain communications will eventually succeed no matter whether the process diverges. … Unfortunately, the idea proposed in the present paper does not work for guaranteeing those stronger properties."

## 7. C07 Padovani 2014

- **Definition 2.1**（p. 3）：
  1. "We say that P is deadlock free if, for every Q such that P →* (ν ã)Q ↛, we have ¬wait(a, Q) for every a."
  2. "We say that P is lock free if, for every Q such that P →* (ν ã)Q and wait(a, Q), there exists R such that Q →* R and sync(a, R)."
  - 原文："lock freedom implies deadlock freedom, but not viceversa"。
- **level 的直观**：§1（p. 1）说"channels with lower level must be used before channels with higher level"；§3（p. 3）说"an input on a channel with level 4 can block an input on a channel with level 5, but not viceversa."
- **[T-IN]**（表 1，p. 5）：Γ, x : $ⁿt ⊢ₖ P 且 n < |Γ| 时，Γ + u : ?[t]ⁿₘ ⊢ₖ u?(x).P。原文："The condition n < |Γ| verifies that the input on u does not block operations on other channels with equal or lower level."
- **Notation 3.2**（p. 5）："⊢DF P if ∅ ⊢0 P, and ⊢LF P if ∅ ⊢1 P and all levels in the derivation are nonnegative."
  - 原文："The type system for lock freedom requires a well-founded order on levels … and posing k = 1 means establishing an upper bound on delegations (hence the relevance of tickets)."
- **Theorem 3.5**（p. 6）："1. If ⊢DF P, then P is deadlock free. 2. If ⊢LF P, then P is lock free."
  - 证明梗概：1 用反证。良类型、稳定而有挂起操作的进程，会给出一条 level 各不相同的无穷通道链，与通道有限矛盾。2 对一个含 level 与 tickets 的度量做归纳，"The induction is well founded if so is the domain of levels"。
- **相关工作**（§4，p. 8）："lock freedom can be characterized as the conjunction of deadlock freedom and termination"（引自 [26]）。
  - 同页对 Deng–Sangiorgi 终止类型的比较：那里的 level "work 'the other way round'"，只看主语位置的通道。
- **结论**（§5，p. 9）：
  - 无死锁、无锁不可判定，所以类型系统都是折中。
  - 类型重建分两段：先用变量表示未知的 level 与 tickets 并生成约束，再求解。
  - "it is unrealistic to assume that the programmer is capable of guessing the correct values of levels and tickets"。

## 8. 问题二的回答

### 8.1 性质的对应

| Padovani / Kobayashi | 本演算 | 判断 |
|---|---|---|
| 无死锁（定义 2.1(1)）：稳定状态没有挂起的通信 | `quiet → settled`：没有生命周期步可走时，每个 fiber 都与 target 一致（没有 Loading、Unloading，Active 的视图就是 target，Inactive 的没有 target） | 同一性质。"挂起"在这里指 fiber 与 target 不一致 |
| Kobayashi 定理 2：就绪的有限能力动作使整个进程可约 | `progress_reachable`：可达状态或者已落定，或者有生命周期步 | 同构，粒度不同：他按动作标注，我们按整个状态 |
| 无锁（定义 2.1(2)）：每个挂起的通信存在一条完成它的路径 | `NoInfiniteRun` ∧ `quiet → settled`：任何生命周期步序列都有限，并且停下时已落定 | 我们更强：是"所有路径都在有限步内完成"，不是"存在一条路径"。这正是 Padovani 引用的 DF ∧ termination 刻画；并且不需要公平性 |
| Kobayashi 的"除非整个进程发散" | 不需要这个附带条件，因为终止已证 | 我们更强 |
| 环境持续给输入 | 无全局保证；`LiveLoc.eventually_settled` 在对 U 公平时给出局部落定 | π 演算里没有"外部输入"的区分，不可直接比 |

已有调研说"Padovani 的 lock freedom 要求公平调度"，这句话不准确：定义 2.1(2) 是"存在一条路径"的可能性性质，本身不提公平。要把它变成"实际会完成"才需要公平调度。我们的 `NoInfiniteRun` 对所有调度成立，所以两种读法下都不需要公平。

### 8.2 义务与 level 的对应

- **秩就是 level。**
  - Padovani：低 level 先用，阻塞只能由低向高。
  - 我们：等待只能由低秩指向高秩（`waits_above`），Unloading 的提供者等依赖者，父亲等子 fiber。
  - Padovani 定理 3.5(1) 的证明（无穷的 level 链与通道有限矛盾）就是 `rank_progress`（良基序上不存在每个元素都等更高元素的非空集合）。
- **分工也一样。**
  - 无死锁那一半，我们只要求 `Above` 的反关系良基（`Progress.progress_reachable`），不要求 `Bounded`，也不要求秩有界。Padovani 的无死锁允许整数 level（例 3.7 用负 level）。
  - 无锁（终止）那一半，我们还要 `Bounded` 与有界的秩（`Termination.v` 的度量是按秩索引的向量，按字典序下降）。Padovani 的无锁要求 level 为自然数，还要 tickets 限制委托次数。tickets 与 `Bounded` 都是在给"一个东西还能走多少步"设上界。第四轮审查后终止不要 `Bounded`（`TermWF.termination_wf`：程序是归纳定义的，度量改为按程序结构的良基序），只要有界的秩。
- **秩一身二用。** 在 π 演算里，无死锁用 Kobayashi/Padovani 的 level，终止用 Deng–Sangiorgi 的 level，两套方向相反（Padovani p. 8）。我们的秩同时承担两件事：`Waits.v` 里用于无死锁，`Termination.v` 里用于终止。能合一的原因是演算里没有通道传递，阻塞关系与 spawn 关系都沿同一张静态的 `Above` 图。

### 8.3 能不能静态地卸掉义务

我们的义务本来就是静态的，只看组件表，不看执行，这一点与类型系统一样。区别在于谁去找秩、谁去检查 `Bounded`。

- **秩的推断。**
  - 约束是"每条 `Above` 边 c → c′ 上 rank c < rank c′"。它可解当且仅当 `Above` 在有限的组件表上无环，最小解是最长路长度。这就是 Kobayashi §3.7、Padovani §5 说的"先生成约束、再求解"，只是这里的约束是差分约束，求解是拓扑排序，比 Petri 网可达性简单得多。
  - EDSL 的 OCaml 分析器已经这样做：`edsl/ocaml/interp.ml` 用 DFS 求最长路，有环就报 `cycle:`，没环就输出各组件的秩。
  - Rocq 里没有对应的判定过程：grep 不到在有限表上由无环推出秩存在的引理。`OpenWorld.v` 的 `link_checked` 给出了组合方式（P 的新组件放在 S 之上），但秩仍是输入。
- **`Bounded` 的检查。**
  - `Bounded` 对续延 `κ : Out → Prog` 的所有输出一致地设界。`Out` 无穷时一般不可判定。
  - 对 EDSL 的语法程序，界就是语法深度。`ProvCheck.v` 的文件头说 EDSL 分析器在程序的有限展开上做同样的检查。
  - Rocq 里没有 `Bounded` 的判定过程。
- **类型方法真正能带来的东西：递归组件。**
  - 现在一个会 spawn 自己的组件（或者 spawn 环）使 `Above c c` 成立，秩无解，整张表不满足义务。
  - Kobayashi 的 A′ 允许"同 level 但更新"的通道阻塞旧通道；Padovani 用 level 平移的多态处理递归。两者都在说：level 可以按实例而不是按类型给。
  - 对应到演算，就是按 fiber 定秩：子 fiber 的秩是父亲加一，而不按组件定秩。无死锁那一半应当仍然成立，因为等待仍沿 spawn 树向上，而 spawn 树是良基的。终止那一半会失效，因为无界递归 spawn 就是不终止，要另加 Padovani 的 tickets 或 Deng–Sangiorgi 那样的度量。**推测**：无死锁那一半在 `Waits.v` 的抽象引理上换一个 `comp` 映射就能得到；终止那一半是真正的模型扩展。
- **不适用的部分。** 通道作为消息传递（mobility）、usage 的行为类型、tickets 的委托计数、cyclic network topology，都依赖通道可以传来传去。键在演算里是静态名字，不作为值传递，所以这些机制没有对象。

## 9. 分级

分级标准：**已蕴含**指现有定理直接就是或者实例化即得；**具名推论**指不改模型，只需写一条新引理（可能要几十到几百行）；**模型扩展**指要改演算或者改陈述的形状；**不适用**指演算里没有对应的对象。

| 来源 | 保证 | 分级 | 依据 |
|---|---|---|---|
| KLS Constraint 1 | 紧接着补偿则恒等 | 已蕴含 | `Witnessed`（`WellBehaved` 的一部分） |
| KLS Constraint 2 | 补偿原子 | 不适用（我们不需要它） | `LUndo` 可以交错，`recovery_exact` 对任意交错成立 |
| KLS Constraint 3 | 补偿保持依赖者建立的谓词 | 已蕴含于 ≃-封闭的谓词，并且要求谓词在影子上成立 | `recovery_exact` 加上谓词对 ≃ 封闭 |
| KLS 定理 1 | 交换则 sound | 已蕴含（推广形式） | `recovery_exact`、`summary_recovery`；服务层输出相同见 `Service.omission` |
| KLS 定义 1（程序级） | 补偿后等于其余程序单独运行的结果 | 模型扩展（陈述跨两张表） | 现有的影子只是迹级投影；需要"影子 ≃ 把 n 换成不做操作的组件后某个执行的存储"，形状同 `Subst.Rel` |
| — | 演算层"其余 fiber 看到的输出与影子中相同" | 具名推论 | 已在不变式 R 的 `shifted` 里，`recovery_exact` 没有导出 |
| KLS 定义 4，R 为等价 | R-sound | 已蕴含 | 用更粗的 ≃ 实例化 Σ（例如 `Listeners` 按置换比较） |
| KLS 定义 4，R 不对称；定理 2–4 | 近似 soundness | 模型扩展（陈述推广） | 需要把 `RevertIndep` 的 `shifted` 换成 R 版本，把结论换成 R |
| KLS 定义 2 | 通用补偿规格 | 已蕴含（作为结论，不作为规格） | 影子在每个键上就是 X_{dep(T),e}(S) |
| KLS §5.1 航班例 | 不 sound 但可接受的补偿 | 不适用 | 不满足 `RevertIndep`，演算不给这类服务任何恢复保证 |
| GM 定义 3.11 | 语义原子性 | 已蕴含 | `Unloading` 的 LIFO 撤销；`recovery_exact` |
| GM 定义 3.10 | 回滚后一致 | 已蕴含（更强） | `recovery_exact` 加 ≃-封闭谓词 |
| GM 定义 3.14 | 重提交时之前各次不留痕迹 | 已蕴含 | n 处于 Inactive 时 `summary_recovery` 覆盖它此前所有失败的尝试 |
| — | 单次尝试的版本：从某次尝试开始时的可达状态出发 | 具名推论 | 直接用 `recovery_exact`，起点取可达状态；`WF` 由 `wf_reachable` 给出，`Prov` 由 `prov_init`、`prov_step` 归纳给出（没有具名的 `prov_reachable`） |
| GM Assumption 4.3 | 反步不等待，以免撤销死锁 | 已蕴含（换了一种方式） | 撤销会等，但 `waits_above`、`rank_progress` 证明无环 |
| GM 相容集 | 用户声明可交错的类型 | 已蕴含（对应物） | G 与 `Covers G` |
| Yu 定理 7 | 撤销长度奇偶决定撤销与重做 | 不适用 | 演算没有 redo |
| Yu ν_u | 读时过滤失效增量 | 已蕴含（对应实例） | `Services/Layer.v`、`layer_recovery` |
| Yu"像 A 没做过"（命名删除） | 逐出现撤销 | 已蕴含 | `recovery_exact`；`ContribConf` 要求条目可区分 |
| Yu valid⁺ 级联失效 | 依赖增量一并撤销 | 不适用（我们刻意不级联） | 级联只沿声明的依赖（`held`） |
| Yu 多副本收敛 | 强最终一致 | 不适用 | 只有一个存储 |
| Padovani 定义 2.1(1)、Kobayashi 定理 2 | 无死锁 | 已蕴含 | `summary_live` 第二项、`progress_reachable`、`quiet_settled_by_waits` |
| Padovani 定义 2.1(2) | 无锁 | 已蕴含（更强的形式） | `summary_live`：`NoInfiniteRun` ∧ `quiet → settled` |
| — | "存在一条到落定状态的生命周期执行" | 具名推论 | 由 `termination`（后改为 `TermWF.v` 的 `termination_wf`） 的可达性归纳与 `quiet` 可判定得到；现在只有 `LiveLoc` 里公平性下的 `eventually_settled` |
| Kobayashi §3.7、Padovani §5 | 推断 level | 具名推论（Rocq 侧）；EDSL 已实现 | 有限表上"`Above` 无环 → 存在秩"，以及最长路算法的正确性；`OpenWorld.link_checked` 可复用 |
| — | 推断 `Bounded` | 具名推论（只对 `Out` 有限或语法程序） | 一般的 `Bounded` 不可判定 |
| Kobayashi A′、Padovani 多态 | 递归进程无死锁 | 模型扩展 | 自 spawn 的组件现在违反秩义务；无死锁那一半按 fiber 定秩应可得（推测），终止那一半要新度量 |
| Padovani tickets、usage、通道传递 | 委托有界等 | 不适用 | 键不作为值传递 |

## 10. 对已有调研的更正

- [相关研究保证的大性质.md](../../reports/相关研究保证的大性质.md) 1.4 节"补偿正确"一行的"是 KLS 意义下的充分条件（**推测**）"。读过正文以后，这句话应改为：
  - 在服务状态上、≃ 取 = 时，是 KLS 定义 1 的充分条件；
  - 一般情形下，是 R = ≃ 的 R-sound 的充分条件；
  - 比较执行是迹级投影，不是程序级重跑。
- 同一报告"逐请求完成（lock freedom）"一行写"已蕴含未陈述"。这一判断成立，而且可以更强：`summary_live` 本身就是 DF ∧ termination，正是 Padovani 引用的无锁刻画，不需要另外陈述。
  - 真正没陈述的是"存在一条到落定的执行"这种弱形式，它是 Padovani 定义 2.1(2) 的字面形状。
  - 该行与 2.x 节"Padovani 的 lock freedom 要求公平调度"的说法要改：定义本身是存在路径，不提公平。
- 同一报告"无死锁"一行说"由运行时守卫而不是类型强制"。更准确的说法是：
  - 守卫（`held`）定义了等待关系；
  - 静态义务（秩）保证等待关系无环；
  - 秩的推断在 EDSL 里是一个静态分析，与类型推断同形。
