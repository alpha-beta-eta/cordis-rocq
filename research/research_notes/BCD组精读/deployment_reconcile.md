# BCD 组精读：部署与协调

本笔记精读 reading-list C、D 两组里讲部署与协调的文献，回答三个问题：每篇文献给出的确切保证是什么，在本演算里对应什么；这个对应属于哪一级；哪些术语与我们的用法冲突。

它接在 [reconciliation_deployment.md](../相关研究保证的大性质/reconciliation_deployment.md) 与 [相关研究保证的大性质.md](../../reports/相关研究保证的大性质.md) 之后。那两份把 Rehearsal、Nix、CUDF 等标为"摘要"或"记忆"，本笔记把它们换成原文引文，并修正几处映射；已经写过的结论（GC 安全对 `unload_waits`、无抖动对 `termination` 等）只在需要时点名，不重复展开。

分级用四档：

- **已蕴含**：现有定理直接给出，或者已有具名定理；
- **具名推论**：由现有定理几步得到，还没有写成定理；
- **模型扩展**：要先给演算加东西；
- **不适用**：保证所针对的东西在演算里没有对应物，或者与设计取舍相反。

## 0. 先核对 theories/

下面每个名字都在 `theories/`（或单独构建的 `errors/theories/`）中用 grep 核对过。

| 名字 | 位置 | 内容 |
|---|---|---|
| `summary_confluence`、`summary_static` | `Summary.v` | 同一串输入、任意交错，静止且无失败时按改名一致，并等于静态组装 |
| `dynamic_agree`、`dynamic_confluence`、`static_assembly` | `Dynamic.v` | 前提 `scomps ins1 = scomps ins2`：幸存组件**连同顺序**相同 |
| `dynamic_agree_perm`、`install_order`、`self_update` | `Ext/Orchestrator.v` | 幸存组件只需是同一多重集；安装顺序任意 |
| `esr`、`esr_unique` | `Ext/ESR.v` | Anvil 的 ESR 在演算上的读法 |
| `reconcile_outcome`、`reconcile_fix`、`reconcile_complete` | `Ext/Reconcile.v` | 组的按键 diff：结果、再协调不产生输入、与从头加载一致 |
| `sup_agree`、`sup_static` | `Ext/Supervisor.v` | 监督者的重置、重启次数与时机不影响终态 |
| `vdynamic_agree`、`vstatic_assembly` | `errors/theories/DynamicF.v` | 去掉无失败前提的合流与静态组装 |
| `fix_unique`、`active_iff` | `Confluence.v` | 落定时 Active 集合是唯一不动点 |
| `predict_settled`、`predict_static` | `Predict.v` | 静态算出哪些 fiber 终将 Active，且算得对（iff） |
| `fail_absent`、`fail_two`、`fail_dependent` | `FailAbsent.v` | 失败即缺席；依赖只由失败者提供的键的 fiber 不 Active |
| `begin_requires_deps`、`provider_outlives`、`unload_waits`、`withdraw_waits` | `Ordering.v` | 依赖先就位，提供者后离开 |
| `provok_total`、`summary_confluence_checked` | `ProvCheck.v` | 程序的静态检查代替 `TotalProv` |

grep 没有找到的：任何以 batch、atomic、rollback 命名的定理；"全部卸载后回到初态"的具名定理；"未激活时给出缺失键链条"的定理。

核对中发现两处需要修正的旧说法：

- [PROPERTIES.md](../../../docs/PROPERTIES.md) 第 5 节说"安装顺序无关已经由 `summary_static` 覆盖"。这不确切。`summary_static` 与 `dynamic_agree` 都要求 `scomps` 相同，而 `scomps` 是按插入顺序排列的列表；静态组装也是"按插入顺序"的。安装顺序任意的版本是 `Ext/Orchestrator.v` 的 `dynamic_agree_perm` 与 `install_order`，它们已证，代价是根的编号要经过一个置换 π 对应。
- 报告 1.3 节把"回到旧集合"标为"已蕴含未陈述"。核心里确实没有以它为名的定理，但 `Ext/Reconcile.v` 的 `reconcile_complete` 与 `Ext/Orchestrator.v` 的 `self_update` 已经是它的具名近亲，见 1.3 节。

## 1. 逐篇

### 1.1 Rehearsal（C05，Shambaugh、Weiss、Guha，PLDI 2016）

**模型。** 清单编译成资源图 G（有向无环，边是依赖），每个资源编译成文件系统语言 FS 的程序。图的语义是所有拓扑序的结果的并（§3.4，图 6，第 6 页）：

> ⟦G⟧σ ≜ {⟦C(L(v1)); ···; C(L(vn))⟧σ | ⟨v1 ··· vn⟩ ∈ perms(G)}

其中 ⟦e⟧ ∈ σ → σ + err，所以错误也是一种结果。

**确定性**（§4，第 7 页）：

> Definition 1 (Determinism). A resource graph G is deterministic, if for all filesystems σ, |⟦G⟧σ| = 1.

原文紧接着说明它不排除出错："This property does not preclude a manifest from always producing an error on some or even all inputs. … Determinism simply guarantees that successes and failures will be predictable."

主定理（§4.2，第 8 页）把确定性化为 SMT 公式不可满足，"sound and complete"：

> Theorem 1. (Determinism) G is deterministic, if and only if … Σ2 ∈ ΦG(G)Σ1 ∧ Σ3 ∈ ΦG(G)Σ1 ∧ Σ2 ≠ Σ3 is unsatisfiable, where dom(Σ1) = dom(Σ2) = dom(Σ3) = dom(G).

可扩展性靠交换性剪枝（§4.3，图 9a，第 8–9 页）：只要 e 与每个非祖先 e′ 交换（∀e′ ∈ G. ¬ancestor(e′, e) ⇒ e′; e ≡ e; e′），就不必展开以 e′ 开头的排列。Lemma 4 给出语法上的交换判据，按读、写、"保证是目录"（D）三种抽象值区分，让两个都"确保 /usr 存在"的包可以交换。

**幂等**（§5，第 11 页）："To test if a manifest is idempotent, we simply check if e ≡ e; e holds." 这里的 e 是确定性成立以后任取一个合法顺序串成的单个表达式，原文强调"these simple checks would be unsound if applied to non-deterministic manifests"。动机在 §1（第 2 页）：Puppet 守护进程周期性重新应用清单以纠正人工改动，"if the machine state has not changed, reapplying the manifest should have no effect"。

**确定性的对应。** 资源图的拓扑序对应生命周期步的交错，FS 程序对应服务操作，非祖先对的交换对应 `Covers` 列出的可相遇操作对上的 `HCom`。对应定理是 `dynamic_confluence`（`summary_confluence`），带失败的版本是 `errors/` 的 `vdynamic_confluence`。后者与 Rehearsal 把 err 算作一种结果的做法一致：失败的 fiber 也落在确定的位置。**分级：已蕴含。** 差别有四：

1. Rehearsal 对所有初始文件系统 σ 量化。我们从 `init` 出发，但任何可达状态都是某个输入前缀的结果，所以对可达状态也成立；对不可达的任意状态不成立，这是 Anvil 的 `any_state()` 与自稳定那一类，模型外。
2. 我们的结论是按改名一致（`AgreeL`，`SpawnConf.v`）并且服务状态只到 ≃，不是相等。
3. Rehearsal 的检查是判定程序（iff）。我们的 `ConfHyps`、`Covers` 是充分条件，没有反方向：一张组件表可以合流而不满足 `HCom`。
4. Rehearsal 的确定性不含终止与"最终到达"，FS 无循环所以平凡。我们把终止算在活性里。

**幂等的对应。** "再应用一次"在演算里有三种读法，结论各不相同：

- **再发同样的插入。** 不成立，而且是设计如此。`O-Insert c` 是事件，不是声明。若 c 提供键，第二次插入在第一份 fiber 被 `LRemove` 之前因 `conflict` 被拒（`Calculus.v` 的 `step`，返回 `None`，这个输入不能出现在 `DRun` 里）；若 c 不提供键，就多出第二个根。两种情况 `scomps (ins ++ ins)` 都不等于 `scomps ins`。**分级：不适用。**
- **按声明重新协调。** `Ext/Reconcile.v` 的 `reconcile_fix`：`reconcile (R ++ reconcile R L) L = []`，即记录已经实现 L 时，再对 L 协调一次不写出任何输入。这正是 Rehearsal 的 e ≡ e; e 放在 diff 这一层。**分级：已蕴含（具名，在 Ext 里）。**
- **重跑启动代码。** `IRestart i` 不改变 `scomps`（`icomps` 只看插入，`live_ix` 只看撤除），所以 `dynamic_agree` 直接给出终态一致；监督者发出的重启由 `sup_agree` 覆盖。轨迹上不幂等：重启是 Recreate，会先完整卸载再加载。**分级：终态意义已蕴含，可写成具名推论；轨迹意义不适用。**

顺带一处细读：§4.4（第 9 页）为删去资源 c 写道 "In general, e1; e ≡ e2; e, if and only if e1 ≡ e2"。"仅当"一侧需要 e 在状态上单射，原文没有给这个条件（e 为 err 时显然不成立）。我们的服务操作带逆（`Witnessed`），对应的消去在成功执行上成立，这是撤销给出的一个副产品，不必写成性质。

### 1.2 Anvil（C16，Sun 等，OSDI 2024）

**ESR**（§3，第 5 页）：

> ∀d. □(□desire(d) ⇒ ◇□match(d)).  (1)

> model ⊨ ∀d. □desire(d) ⇝ □match(d).  (2)

原文的拆解：◇□match(d) 的 ◇ 是进展，□ 是稳定（"if the controller successfully brought the cluster to the desired state, it must keep the cluster in that state (unless the desired state changes)"）；外层 □ 表示"regardless of its past execution"；期望永不停变时 ESR 空真（图 5(d)）。第 6 页"The power of ESR"一段承认它严格说只保证期望永久不变以后的那一次协调。

**假设**（§4.3.3，第 8–9 页）：控制器动作与环境动作弱公平（□enabled(A) ⇝ A）；故障可任意多次但最终停止，"in the spirit of partial synchrony"，实现方法是给每类故障加一个弱公平的 disable-fault 动作；内置 StatefulSet、DaemonSet 控制器最终停止与目标控制器冲突。故障模型（§4.3.2）是控制器崩溃后"loses its internal (in-memory) state and has to start over from the beginning of its reconciliation procedure"，以及任何请求可能失败。

**证明结构**（§5.1，第 10 页）：(1) 环境最终稳定（无冲突、无故障、期望不变）；(2) 控制器"starting from any state (any_state()) resulted from arbitrary previous executions and faults"在稳定环境中最终达到期望。

**对应。** `Ext/ESR.v` 的 `esr`：最后一个输入之后，生命周期步对任何调度都有限（`NoInfiniteRun`）；任何走到静止的生命周期延续都落定，并且无失败时与幸存者的静态组装按改名一致。`esr_unique` 说期望状态是输入的函数。**分级：已蕴含（具名）。** 差别：

- 我们不需要公平。`termination`（后改为 `TermWF.v` 的 `termination_wf`） 是对所有调度的强正规化，Anvil 需要弱公平是因为它的环境会一直扰动。
- "期望最终不变"在我们这里是"输入有限"（Orchestrator 的义务 O2）。外层 □ 对应于 `esr` 对任意有限输入前缀成立。
- "稳定"在我们这里平凡：静止状态没有生命周期规则可用，下一个输入之前什么都不变。Anvil 的稳定性违反来自第二个写者，我们以 `wf_disjoint`（每键一个提供者）静态排除了它，见旧笔记 Q1。
- `match` 在核心里以无失败为条件；`errors/` 的 `vstatic_assembly` 去掉了这一条，但 `Ext/ESR.v` 没有把两者打包成一条（文件头注释已说明）。
- Anvil 的 `any_state()` 包括崩溃丢失内存后的状态，这些状态在它的模型里可达。我们的重启是规则内的，走完整撤销（`sup_agree`），不丢撤销日志。崩溃丢失 `acc` 的情形模型外。

### 1.3 Acto（C09，Gu 等，SOSP 2023）

**三条操作正确性要求**（§2，第 4 页）：

> the operator (1) always reconciles the managed system to valid, reachable desired states, regardless of its current or previous states; (2) can recover the managed system from implicit or explicit error states by rolling back to a previous good state; and (3) should prevent misoperations from driving the managed system into error states.

**操作模型**（§4.1，第 5 页）：操作是对 (S_c, D)，成功时 S_c →D→ S_D 且 S_D ⊨ D；失败进入 S_e ⊭ D，此时运营者应能经 S_e →D_{i−1}→ S_c 回滚，"where D_{i−1} is the desired-state declaration that previously triggered a transition to S_c"。也就是说，Acto 的回滚是**重新声明上一个期望**，不是撤销操作。

**差分预言**（§5.3，第 8 页；§5.3.2，第 9 页）：依据 level-triggering 原则，"the same desired state should be reached from different start states. So, for each transition pair, S_{i−1} →D_i→ S_i and S_0 →D_i→ S′_i, Acto checks whether S_i and S′_i match after state reconciliation based on D_i"；同时检查回滚后的状态是否等于出错前的 S_{i−1}。比较时排除时间戳、IP 等每次运行不同的字段（§5.3.2）。Acto 只在系统"收敛"后施加预言，收敛用一个重置计时器判定（§6，第 10 页）。

**对应。**

- 要求 (1) 与差分预言：`dynamic_agree` 的前提只看幸存者，与中间经过什么无关，这就是"无论当前和以前的状态"。差分预言的形状（从 S_{i−1} 协调到 D_i，与从 S_0 直接协调到 D_i，结果一致）恰好是 `Ext/Reconcile.v` 的 `reconcile_complete`：一个以协调结尾的执行，与从头加载协调后的配置，按改名一致（借 `dynamic_agree_perm`）。Acto 排除"执行特有字段"，对应我们的"按改名"。**分级：已蕴含（具名）。**
- 要求 (2)：插入 c 再撤除 c，`scomps` 与不插入相同，`dynamic_agree` 给出终态一致；c 失败时用 `errors/` 的 `vdynamic_agree`，失败者被撤除后同样回到不插入时的终态。**分级：已蕴含，宜写成具名推论**（核心一条、`errors/` 一条）。注意它与我们的"撤销"不是一回事，见第 3 节。
- 要求 (3)：准入控制。`O-Insert` 只拒绝提供冲突；`ProvCheck.v` 的静态检查（`provok_total`、`checked_no_self_fail`）能在插入前排除"自己会以 `EConflict`、`EUnresolved` 失败"的程序，这是一种静态准入，覆盖面只到这两类失败。**分级：部分已蕴含，其余是模型扩展。**

### 1.4 Kivi（C10，Liu 等，USENIX ATC 2024）

Kivi 把 Kubernetes 控制器与事件建模为进程，用模型检查穷举交错。性质分四类（§3.2，表 3，第 5 页）：意外拓扑、意外对象数量、意外对象生命周期、振荡。原文："Among these properties, oscillation is a liveness property while the rest are safety properties." 振荡的定义是"The state of the cluster becomes unstable and changes back and forth in an unending cycle"。

两条限定值得记下：

- **小规模假设**（§1，第 3 页；§4.2）："if a cluster setup can violate an intent, then it can do so at relatively small scale"，并明说"it does not guarantee zero false negatives; confidence in the no-violation response is empirical"。
- **建模限制**（附录，第 20 页）："We put one control loop into an atomic step"；振荡只检查少数关键变量上是否出现环，"it is possible the loop we found does not cause permanent oscillation"。

**对应。** 无振荡是 `termination` 与 `summary_live` 的通俗说法，对所有规模、所有调度成立，旧笔记已写。"意外对象生命周期"里与我们相关的一种是"无关对象被意外驱逐"，对应 `reach_L1` 与 `state_frame`（后拆为 `owner_frame`、`free_frame`；锥外记录与绑定不变）。拓扑与数量两类是集群领域的性质。**分级：振荡、无关生命周期已蕴含；拓扑与数量不适用。** Kivi 把一个控制循环当作原子步，与我们一步一个标签的粒度相同；`TwoPhase.v` 处理了实现不能原子执行一步的情形，Kivi 没有对应的讨论。

### 1.5 Boyer、Gruber、Pous（C16，ICSE 2013）

这是与本演算最接近的 Coq 前例，读得最细。

**组件模型**（§II，第 2 页）：组件有导出与导入，导入分必需与可选；生命周期 STOPPED、STARTED、FAILED；重配置操作 construct/destruct、wire/unwire、start/stop。

**架构不变式**（Definition 1，第 2 页）：

> (I1) All started components have all their mandatory imports wired.
> (I2) All started components are wired only to started components.
> (I3) There are no wires to/from failed or destructed components
> (I4) There are no cycles through mandatory imports.

**增量一致序列**（Definition 2，第 3 页）：操作序列 o1, …, on 使每个前缀作用后的架构 Ai 都一致，并且每个 oi 在 Ai 中为重配置文法所允许。原文给的动机例子是：只做 unwire(w) 再 wire(c, c2)，前后一致，中间违反 (I1)。

**协议**（§IV）：先算"下行"目标集（unwired、stopped），按传播规则饱和后排成 ICS，再算"上行"集合。**鲁棒版**（§V，第 5 页）：某个操作失败时，假设"a reconfiguration operation that fails when invoked on a component c only impacted that component c"，把 c 标记 FAILED 并按规则 failed(c) ⇒ unwired(所有相连的线) 传播；传播中再失败就加入失败集重来，"This fixpoint always terminates since the number of components that may fail is finite"。

**已证的四条**（§VI-A，第 6 页；约 2000 行 Coq，14 条定理、153 条引理）：

> 1) the commit algorithm always produces ICS …;
> 2) without failures, the commit algorithm always evolves the source architecture to the target architecture;
> 3) the robust-commit algorithm properly acknowledges failed components, whatever the number of failures;
> 4) all algorithms terminate.

**回滚**（§VI-B，第 6–7 页）：两种策略都是"换目标"。前滚（RFP）保留原目标，按失败修订后继续推进；后滚（RBP）"toss away the original target architecture and replace it with the initial architecture A_I"，同样按失败修订，并且在第一次失败后转为前滚。§I 明确拒绝基于逆操作的回滚："this approach only tolerates a single failure since the rollback only succeeds if all inverse operations succeed. Given that inverse operations are regular reconfiguration operations, there is no guarantee that they will succeed."

**对应。**

| Boyer | 本演算 | 分级 |
|---|---|---|
| (I1) 启动者的必需导入都已接线 | `begin_requires_deps`：`LBegin` 时视图恰好覆盖依赖 | 已蕴含 |
| (I2) 启动者只接到启动者 | `provider_outlives`：视图里的 pid 绑定在一个已安装的拥有者上 | 已蕴含 |
| (I3) 失败者无连线 | 失败 fiber 经 `Unloading … (Some z)` 撤销，`unload_waits` 保证依赖者先离开；落定时 `fail_dependent` | 已蕴含 |
| (I4) 必需导入无环 | 活性义务中秩沿 `Above` 严格增 | 已蕴含（作为义务） |
| 定理 1：只产生 ICS | `summary_wf`：每个可达状态都 `WF` | 已蕴含，且对所有调度 |
| 定理 2：无失败时到达目标 | `static_assembly`、`reconcile_complete` | 已蕴含 |
| 定理 3：任意多次失败都被正确记录 | `fail_absent`、`fail_two`、`fail_dependent`；`errors/` | 已蕴含 |
| 定理 4：终止 | `termination` | 已蕴含 |
| 可选导入 | `Ext/Optional.v`（可选键集合变化时重载） | 已蕴含（Ext） |
| RBP：换回初始目标 | 撤除新插入的根，`dynamic_agree` | 已蕴含，同 1.3 节 |

两者的差别在于：

- Boyer 证的是**一个**集中式算法产生的计划；我们证的是由守卫约束的**任意**调度。Boyer 的"下行、再上行"两阶段在我们这里是按秩卸载锥、再加载，它是守卫的结果，不是协调者排出来的。
- Boyer 的状态只有组件状态与连线，没有组件内部状态，所以没有恢复精确性那一层。我们的 `recovery_exact` 讲的正是它没有的部分。
- Boyer 不接受"逆操作总能成功"。我们的服务操作返回的逆是全函数 `St -> St`（`Service.v` 的 `run`），所以 `LUndo` 不会失败。这条假设在我们的设定里是合理的，因为逆作用在内存里的服务状态上，不是对外部组件的调用；但在对外讲时要说明，它恰好是 Boyer 拒绝的那条假设。

### 1.6 Dolstra 博士论文（C11，Utrecht 2006）

只读了与本题有关的章节（见第 5 节）。

**纯函数式模型**（§2.1，第 21 页）："In Nix, the contents of a component depend exclusively on the build inputs. … We never perform a destructive upgrade. Components never change after they have been built." 后文明说这依赖"Assuming that the build process for a component is deterministic"。

**原子升级**（§2.3，第 37 页）：

> Upgrades are atomic. This means that a user can never observe that an upgrade is "half-way through"; the user either sees all the components of the old user environment, or all the components of the new user environment. … The last step in the upgrade—switching the current generation symlink—can be performed in an atomic action on Unix.

§1.5（第 15 页）的贡献列表写作"Upgrades are atomic; there is no time window in which the system is in an inconsistent state"与"Nix supports O(1)-time rollbacks to previous configurations"。回滚的前提是旧代未被回收（第 38 页："if the component were removed, it would no longer be possible to perform a rollback"）。

**闭包不变式**（§5.2.3，第 96 页）：

> Invariant 3 (Closure invariant). The set of valid paths is closed under the references relation: ∀p ∈ Path : valid[p] ≠ ε → ∀p′ ∈ references[p] : valid[p′] ≠ ε

与 Invariant 1（有效路径存在）合起来给出"complete deployment"。**GC 的删除顺序**（§5.6.3，图 5.21，第 130 页）："if p refers to q, then p must be deleted before q"，原因是收集器中途被打断时不能留下违反闭包不变式的仓库。

**服务的升级**（§9.1.4，图 9.5，第 225 页）：`upgrade-server` 脚本是"build the new service, stop the old service, and start the new one"，回滚是"through a similar command sequence"。

**对应。**

- 闭包不变式对应 `WF` 与 `begin_requires_deps`；GC 的删除顺序对应 `unload_waits`、`withdraw_waits`。我们的守卫在**每一步**维持不变式，与 Nix 要求的"中途打断也不坏"同一用意。**分级：已蕴含**（旧报告已列，这里补上原文出处）。
- 纯函数式模型对应合流：终态只由幸存组件决定。**分级：已蕴含。**
- 原子升级。Nix 的原子性属于**用户环境这一视图**：新旧两套组件同时存在于存储中，切换一个符号链接。对**运行中的服务**，论文自己的做法是先停旧、再启新（图 9.5），并不原子。我们的演算只讲运行中的系统，每键一个提供者（`wf_disjoint`），不存在可以整体切换的第二份。**分级：不适用**；运行期最接近的保证是 `reach_L1`、`state_frame`（锥外服务途中不中断）与计划中的 P2。
- O(1) 回滚：**不适用**。我们回到旧集合靠重新计算，终态由 `dynamic_agree` 保证相同。还要注意 Nix 的回滚只回滚"装了什么"，不回滚 `/data/...` 一类可变数据（图 9.6 把 data 与 software、configuration 分开）；我们的 `recovery_exact` 回滚的恰好是服务状态，但只限易失部分（`NoMigration.v`）。

### 1.7 OSTree、transactional-update、SLES 文档（D06）

**OSTree**（Atomic Upgrades 页）："OSTree is designed to implement fully atomic and safe upgrades; more generally, atomic transitions between lists of bootable deployments. If the system crashes or you pull the power, you will have either the old system, or the new one." 新部署组装完以后"the running system is untouched, and the bootloader configuration is untouched"；切换靠 `/boot` 的"swapped directory pattern"，即原子地交换一个符号链接。`/etc` 做三方合并：本地改过的文件保留，未改过的随新默认升级。

**transactional-update README**："Either fully applied, or not applied at all"；"Update does not influence the running system"；"A failed or incompatible update can be quickly discarded to restore the previous system condition"。README 用数据库作类比："Only if all the single changes to the database tables could be applied successfully, then a final COMMIT will activate them, otherwise a ROLLBACK will just discard everything again." 限制一节写明"Data in /var must not be available during the update, as changes in there would necessarily modify the state of the currently running system"。

**SLES 15 SP5 管理指南 §13**："Transactional updates are atomic (all updates are applied only if all updates succeed) and support rollbacks. It does not affect a running system as no changes are activated until after the system is rebooted. As reboots are disruptive, the administrator must decide if a reboot is more expensive than disturbing running services."

这三份讲的原子性有三层，彼此不同：

1. **崩溃原子**（OSTree）：断电后只有新旧两种状态。
2. **失败全无**（transactional-update、SLES）：任一包失败就整批丢弃。
3. **不影响运行中的系统**：改动重启后才生效。

三者都靠离线准备一份完整副本、再原子切换得到，代价是重启。SLES 文档直接把这一点摆成取舍。

**对应。**

- 崩溃原子：**不适用**。演算没有崩溃，也没有持久状态。若将来做 P4（持久状态），持久部分的崩溃一致性是 P4 要回答的问题，而 OSTree 的 `/etc` 三方合并是 P4 迁移函数的一个现成实例。
- 不影响运行中的系统：**不适用**。演算的对象就是运行中的系统。它的离线部分只有"计划"一半：`predict_static` 在运行前算出哪些 fiber 终将 Active，相当于先看清新部署的样子，但没有"切换"一步。
- 失败全无的一批插入：**模型扩展，有一个便宜的弱形式**。弱形式是把它写成编排策略：插入一批，静止时若其中有失败者，就撤除整批。由 `errors/` 的 `vdynamic_agree`，撤除后 `scomps` 回到插入前，终态与从未插入一致。它保证的是**终态**全有或全无，不保证过程中别的插件看不到这批的一部分。过程中的版本要求一批插入在接受与可见两方面都原子，这需要新规则，并与 P2 相关。

### 1.8 Abate 等，模块化包管理器（D07，IST 2013）与 opam 外部求解器页

**问题**（§3.1.2，第 11–12 页；附录 B，第 28–31 页）：CUDF 文档由全集、已装状态与请求组成。全集的子集 S 是解，当且仅当它

- abundant："every disjunction in the dependency of every package in S contains a package constraint that is satisfied by dom(S) ∪ pro(S)"；
- peaceful："no atomic package constraint in the conflicts of any package p ∈ S is satisfied by dom(S − {p}) ∪ pro(S − {p})"；
- 满足请求（install 的约束被满足，remove 的约束都不被满足）。

正文把第二条也写作"healthy"，与附录 Definition 13 的 Peace 同义，是原文用词不一致。附录 Definition 15 把请求语义定义为描述之间的关系 φ1 ↷ φ2：φ2 是 φ1 的后继（只改安装状态，尊重 keep），φ2 一致，并满足请求。在解之上，用户以字典序或加权和组合 removed、new、changed、notuptodate 等准则（§3.2，表 1）选最优解。

**复杂度与完备性**：第 3 页："determining whether a component can be installed is an NP-complete problem"，归约到布尔可满足性。第 21 页（§6）说 apt-get、urpmi 的启发式"at the price of giving up completeness. These tools may fail to find an installation candidate when it is located too far from the solution suggested by the heuristics"，并说 apt-get、cupt、aptitude 不完备由第 5 节的实验显示，smart 的完备性是开问题。这里的"完备"就是：有解时一定找到。论文本身没有给出任何求解器的完备性定理，它给的是问题的形式语义，以及把求解交给外部求解器的架构。

**opam 页**：opam 是该架构的实例，"communicate with the package manager front-end via the CUDF format"；2.0 起内置一个由 mccs 派生的求解器；默认准则为升级 `-removed,-count[version-lag,solution],-new`，安装 `-removed,-count[version-lag,request],-count[version-lag,changed],-changed`。页面同样只说"NP-complete"，不说完备性。

**对应。** NP 完全的来源是析取依赖、冲突与多版本。本演算三者都没有：

- 依赖是合取的键列表；
- 冲突只有一种，即提供同一个键，并且在插入时就被拒绝；
- 版本不是一个概念，不同版本就是组件表里不同的 C。

所以没有选择可做。落定且无失败时，Active 集合是 `active_iff` 方程的唯一解（`fix_unique`），`predict` 按秩递归算出它，`predict_settled` 说算得对（iff）。用 CUDF 的话讲，本演算的"求解器"是多项式的，并且可靠且完备，因为问题已经没有选择。**分级：已蕴含（具名）。**

版本求解本身属于 CUDF 架构里的前端：决定插入哪些 C。本演算对应的是架构图里"按正确顺序增删组件、出问题就中止"的部署后端，而且顺序不由前端排，由守卫保证。**分级：版本求解是模型扩展，并且应当放在演算之外（编排者一侧）；最优化准则不适用。**

有一处需要写明：冲突的处理是先到先得。两个提供同一键的组件，谁被接受取决于插入顺序，以及旧 fiber 是否已经 `LRemove`。合流定理不受影响，因为 `DRun` 只含被接受的输入；但 `install_order` 的"顺序无关"是在"每个插入都被接受"的前提下说的，不能读成"冲突的组件以任意顺序插入，结果都一样"。

### 1.9 PubGrub（D08）

**dart-pub 的 solver.md**（Overview 节）把版本求解定义为在全集中找一组包版本，使得

> each version's dependencies are satisfied; only one version of each package is selected; and no extra packages are selected–that is, all selected packages are transitively reachable from the root package.

它是"an NP-hard problem"，算法基于 CDCL。失败时，冲突消解推出只含根包正项的不相容 `{root any}`，其推导图"represents a proof that the terms in its root incompatibility are in fact incompatible"，据此生成人能读的解释（Derivation Graph 节、Error Reporting 节）。决策节说明选择是启发式的："Pub chooses the latest matching version of the package with the fewest versions that match the outstanding constraint"，并承认"there's likely room for improvement in these heuristics"。

文档没有陈述完备性定理，也没有陈述终止性定理；"有解必找到"只能由 CDCL 的一般性质推出，文档没有写。pubgrub-rs 指南的下载件只有引言页"Version solving"，讲语义化版本，不含任何保证。

**对应。**

- "每个包只选一个版本"对应 `wf_disjoint` 与插入时的 `conflict` 检查。**已蕴含。**
- "不多选，所选都从根可达"在演算里没有对应：每个被插入的组件都是根，依赖缺失时它停在 Inactive，不会被剔除。**不适用。**
- **失败解释是一条值得做的具名推论。** `predict` 判定某个 fiber 不会 Active 时，按秩归纳应能给出一条键链，终于一个当前没有提供者、或者只有失败提供者的键（后一种由 `fail_dependent` 处理）。这是 PubGrub 推导图在无选择情形下的退化形式：一条链，不是一张图。grep 确认 `theories/` 里还没有这条定理。**分级：具名推论。**

## 2. 分级总表

| 保证 | 出处 | 本演算的对应 | 分级 |
|---|---|---|---|
| 确定性 \|⟦G⟧σ\| = 1 | Rehearsal Def. 1 | `dynamic_confluence`；带失败 `vdynamic_confluence` | 已蕴含 |
| 确定性的判定是 iff | Rehearsal Thm. 1 | 只有充分条件 `ConfHyps`、`Covers` | 不适用（我们不判定） |
| 幂等：再发同样插入 | Rehearsal §5 | 被拒或重复 | 不适用（刻意） |
| 幂等：按声明再协调 | Rehearsal §5 | `reconcile_fix` | 已蕴含（Ext） |
| 幂等：重跑（终态） | Rehearsal §1 | `dynamic_agree`、`sup_agree` | 具名推论 |
| ESR | Anvil (1)(2) | `esr`、`esr_unique` | 已蕴含（Ext） |
| 无论历史，协调到期望 | Acto 要求 (1)，差分预言 | `dynamic_agree`、`reconcile_complete` | 已蕴含 |
| 回滚到上一好状态 | Acto 要求 (2) | 撤除新插入者：`dynamic_agree`、`vdynamic_agree` | 具名推论 |
| 拒绝误操作 | Acto 要求 (3) | 冲突拒绝；`ProvCheck` | 部分已蕴含，其余模型扩展 |
| 无振荡 | Kivi 表 3 | `termination` | 已蕴含 |
| 增量一致序列 | Boyer Def. 2、定理 1 | `summary_wf`、`Ordering.v` | 已蕴含 |
| 无失败时到达目标；失败被记录；终止 | Boyer 定理 2–4 | `static_assembly`、`fail_*`、`termination` | 已蕴含 |
| 闭包不变式；GC 删除顺序 | Nix Inv. 3、图 5.21 | `WF`、`unload_waits`、`withdraw_waits` | 已蕴含 |
| 原子升级（视图切换） | Nix §2.3；OSTree | 每键一个提供者 | 不适用（刻意） |
| O(1) 回滚 | Nix §1.5 | 重算，终态相同 | 不适用 |
| 崩溃原子 | OSTree | 无崩溃模型 | 不适用（与 P4 一起考虑） |
| 失败全无的一批 | transactional-update、SLES | 编排策略加 `vdynamic_agree` 给终态版 | 具名推论（终态）；模型扩展（过程） |
| 求解可靠且完备 | CUDF、opam、PubGrub | `fix_unique`、`predict_settled` | 已蕴含（无选择） |
| 版本求解、最优化 | CUDF §3.2、PubGrub | 编排者一侧 | 模型扩展（演算外）；最优化不适用 |
| 无解时的解释 | PubGrub 推导图 | 未激活的键链 | 具名推论 |
| 安装顺序无关 | 部署系统的普遍期望 | `install_order`（只对被接受的插入） | 已蕴含（Ext） |

## 3. 术语冲突

**原子（atomic）。** 至少五种用法：

- 本演算：一步是一个标签的原子迁移；`TwoPhase.v` 说明实现不能原子执行一步时如何模拟。
- Nix：用户环境的一次符号链接切换，用户看到的是整套旧组件或整套新组件。
- OSTree：崩溃原子。
- transactional-update、SLES：失败全无，并且不影响运行中的系统。
- Kivi：建模粒度，一个控制循环算一步。

Boyer 刻意不用原子性，换成"增量一致"：每个中间状态都满足不变式。我们与 Boyer 同类：重载不原子，但每一步都 `WF`。对外宜说"重载不是原子的，但过程中每一步都满足依赖不变式"，不要说"原子地重载"。

**回滚（rollback）。** 至少五种用法：

- Nix：指针退回上一代，不重算，不动可变数据；
- OSTree、transactional-update：启动旧快照，或丢弃新快照；
- Acto：重新声明上一个期望，再协调；
- Boyer RBP：把目标换回初始架构，按失败修订后前滚；
- 数据库（transactional-update README 的类比）：丢弃未提交的改动。

本演算有两件不同的事，都不该叫回滚：

- **撤销**（`LUndo`，恢复精确性）：一个 fiber 卸载时，把它自己的操作按 LIFO 用逆函数撤掉，作用在服务状态上。它更接近 Korth 等的补偿事务，而不是数据库回滚：被撤销的效应在撤销前对别人是可见的，撤销靠逆函数而不是丢弃副本。逆函数是全函数这一假设正是 Boyer 拒绝的那一条（1.5 节）。
- **回到旧集合**：撤除新插入的根，重新计算到的终态与从未插入相同（`dynamic_agree`）。它与 Acto 和 Boyer RBP 同类，都是换目标、重新协调，不是 Nix 式切换。

建议在文档里把前者固定叫"撤销"，把后者叫"回到旧集合"，"回滚"只在引用别人时使用。

**事务（transaction）。** transactional-update 借用数据库事务的提交与回滚。本演算的 fiber 累加器像一份日志，但没有隔离：加载中的 fiber 在依赖键上的操作立即对其他依赖者可见。所以不宜把一次加载称为事务。

**幂等（idempotent）。** Rehearsal、Hanappi 的幂等是"同一份声明再应用一次不变"。本演算的输入是事件，不是声明，插入天然不幂等；幂等出现在声明这一层（`reconcile_fix`）。

**确定性与合流。** Rehearsal 的确定性是结果集合为单元素，比较的是文件系统的相等；我们的合流是按改名、服务状态按 ≃ 一致，前提是充分条件。Nix 的"deterministic"是对构建过程的假设，不是结论。

**完备（complete）。** 本题文献里有四种意思：

- Nix 的 complete deployment：闭包不缺依赖；
- CUDF、opam：求解器有解必找到；
- Rehearsal 的 sound and complete：分析恰好判定确定性；
- Boyer 的"diff algorithms are complete"：差分不漏操作。

我们的 `predict_settled` 是 iff 意义上的"可靠且完备"，对外讲时要说明是哪一种。

**一致（consistent）。** Boyer 的架构一致（不变式 I1–I4，对应 `WF`）；CUDF 的一致（abundance 加 peace，对应落定时的 `active_iff` 加 `wf_disjoint`）；Acto 的一致性预言（运营者视图与平台视图一致，模型外）。

**稳定（stable）。** Anvil 的稳定是达到以后一直匹配；Kivi 的反面是振荡；我们的对应词是"静止"（quiet）。

## 4. 建议

1. **修正 PROPERTIES.md 第 5 节。** 安装顺序无关应引 `install_order`、`dynamic_agree_perm`，并注明"只对被接受的插入"。
2. **便宜的具名推论**，都不需要新不变式：
   - 回到旧集合：`ins ++ [IIns c] ++ ... ++ [IDis i]` 与 `ins` 终态一致，核心版与 `errors/` 版各一条；
   - 重启的终态幂等：`ins ++ [IRestart i]` 与 `ins` 终态一致；
   - 失败全无的一批（终态版）：编排策略加 `vdynamic_agree`；
   - 未激活的解释：`predict` 为假时给出缺失键链。
3. **写明刻意不保证的几条**：插入不幂等；重载不原子；没有 O(1) 回滚；冲突的插入先到先得，接受与否依赖顺序。
4. **模型扩展暂不做**：版本求解放在编排者一侧；过程原子的批量插入与 P2 一起考虑；崩溃原子与 OSTree 式的配置合并放到 P4。

## 5. 阅读深度

| 文献 | 读了什么 | 没读什么 |
|---|---|---|
| C05 Rehearsal | §1–§5 全文（第 1–11 页）：语义、Def. 1、Lemma 1–4、Thm. 1、§5 幂等 | §6 评测只扫读；论文不含证明 |
| C16 Anvil | §3 全文；§4.3.2–4.3.3 故障与公平假设；§5.1 证明策略 | §4.1–4.2 的 Verus 嵌入、§6–7 评测只扫读 |
| C09 Acto | §2 操作正确性定义；§4.1 操作模型；§5.1、§5.3–5.4 预言与复现；§6 收敛判定 | 状态声明生成（§5.2）、评测表只扫读 |
| C10 Kivi | 摘要与 §1；§3.2 表 3；§4.2 小规模假设；附录的建模限制 | §5 模型细节与评测未读 |
| C16 Boyer | §I–§VI 全文 | §VII 相关工作扫读；在线 Coq 开发未打开 |
| C11 Dolstra | §1.5；§2.1 纯函数式一段；§2.3（第 35–38 页）；§5.2.3 不变式；§5.6.3 GC；§7.2；§9.1.3–9.2 | 第 3–4、6、8 章及第 5 章其余部分未读 |
| D06 | OSTree Atomic Upgrades 页全文；transactional-update README 全文；SLES §13 引言、§13.1、§13.4 | SLES 其余小节扫读 |
| D07 | Abate 等 §1–§3.2 与附录 B.2–B.4 全文；§6 关于完备性的段落；opam 页全文 | §4–§5（MPM 实现与评测）扫读；附录 C、D 未读 |
| D08 | solver.md 的 Overview、Definitions、Algorithm、Decision Making 全文 | 例子与错误报告的细节扫读；pubgrub-rs 指南下载件只有引言页；Weizenbaum 的 Medium 原文未取得 |

PDF 用 pymupdf 抽取文字，HTML 用 python 去标签。Dolstra 论文的页码是论文印刷页码（比 PDF 页序小 8）；其余文献的页码是 PDF 页序。
