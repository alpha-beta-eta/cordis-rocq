# 波及范围：LOCALITY.md 的文献定位

日期：2026-12-11。对照对象：[docs/properties/LOCALITY.md](../properties/LOCALITY.md) 提出的陈述，包括：

- L1：一次输入后只有波及集里的 fiber 走步；
- L2：波及集外的状态不变；
- L3：代价以波及集为界；
- L4：每个 fiber 至多加载一次；
- C-loc、F、Live-loc、Rec-loc：按闭包局部化合流、活性与恢复，失败等同于缺席；
- M1–M3：插件集合上的单调性与开放世界检查。

11-25 的报告已经覆盖的内容（[incremental.md](incremental.md) 的最小性与提前截断，[components-dsu.md](components-dsu.md) 的 quiescence 与 tranquility，[concurrency.md](concurrency.md) 的 OTP 监督，[failures.md](failures.md)）这里不重复，只补与波及范围有关的部分，并改正其中一处转述。

调研分四个方向并行做，每条文献都读了原文（PDF 转成文本），读不到原文的标为"未核实"。关键引文另经抽查。

简短的回答：

1. **没有找到 L1 式的定理。** 最接近的三处：
   - Kramer 与 Magee 把"不打扰系统中未受影响的部分"写成设计目标，并按图静态构造出受影响的节点集，但没有关于执行的定理；
   - Hammer 的博士论文证明了"不在计划内的组件观察不到重配置"，但范围由计划给出，结论是原子性，不是"范围外从不停下"；
   - Boyer、Gruber、Pous 的 Coq 开发有 104 条引理，没有一条限定哪些组件会被停下。

   其余（DR-BIP、DPO 图重写、OSGi DS、论文的引理 59）都是单步的框架性质。L1 的新意在三点：范围由依赖**推出**而不是给定；对局部规则的**任意交错**成立；与合流配对，一个管过程、一个管终点。
2. **"至多一次"在所有先例里都依赖某个确定的调度器。** pluto（OOPSLA 2015）有纸面证明的"只重建可达单元、每个至多一次"（定理 5.7），但只对它的一个算法成立。Build Systems à la Carte 只给定义、不证明，并明说重启式调度器不是最小的。L4 的单输入版本对所有调度成立，这一点超出了全部先例。
3. **"失败即缺席"只有非形式的先例。** make `-k`、Bazel `--keep_going`、Nix `--keep-going` 的文档几乎逐字就是 F："失败的目标及依赖它的目标不做，其余照做"，但都没有定理。Neykova 与 Yoshida 的恢复范围是按语义定义的，他们只证明了透明性与安全性，没有定义或证明最小性。
4. **局部活性需要公平性，原因是调度，不是阻塞。** 这里检查出 LOCALITY.md 的一个遗漏：U 中的提供者卸载时，要等 U 外依赖它的 fiber 先离开。在我们的规则下，这些依赖者的退路（`L-Divert`、撤销、卸载）都有界，并且一直可走，所以按动作的弱公平就够了。但在只落地、不放弃的惯性宿主上，一个无界加载的外部依赖者能永远挡住 U。
5. **单调性比预想的更干净。** `Predict.v` 的 `act` 是一个正的 Datalog 程序，对组件列表无条件单调，冲突也不影响。冲突破坏的是实际执行里的组装：后提供者以 `EConflict` 失败，而谁先谁后取决于调度。这正是 CALM 所说"需要知道全体"的那一类非单调。

## 1. 领域概览

### 1.1 增量计算与构建系统：最小性与代价

- **Build Systems à la Carte**（ICFP 2018，定义 2.1；JFP 2020 版不再编号，措辞只多一个逗号）："A build system is minimal if it executes tasks at most once per build and only if they transitively depend on inputs that changed since the previous build."
  - 全文没有定理，表 1 的"Minimal"一栏是断言。
  - "至多一次"依赖调度器："The only way to achieve the 'at most once' requirement while producing a correct build result is to build all keys in an order that respects their dependencies"。拓扑调度器与挂起调度器是最小的；重启调度器（Excel、Bazel）"not minimal"。
  - 受影响集合按依赖定义，提前截断另作优化。
- **pluto**（Erdweg、Lichter、Weiel，OOPSLA 2015）给出纸面证明：
  - 引理 5.4：每个单元至多执行一次，靠缓存 `P_consistent`；
  - 引理 5.5：只构建传递依赖的单元；
  - 定理 5.7："The number of builders executed by build is minimal"。

  结论只对一个确定的算法成立，以"上一次的依赖图"为参照，依赖稳定性假设 4.2，并且按文件戳（可以是内容哈希）判断，所以是按内容的。
- **PIE**（Konat、Erdweg、Visser，ASE 2018）承认朴素的自底向上构建会让任务"executed multiple times"，修法是按拓扑排序的优先队列；性质一节只有文字，自称"only partially optimal"。Salsa 的 backdating、Jane Street Incremental 的高度堆（目标"compute each node at most once"）都只有文档。
- **自调整计算**把终点定理与代价定理分开陈述：
  - Acar 博士论文（2005）定理 79 是正确性，定理 7 是变化传播的时间界 O(W_D + W_F + N_A·p(m))，定理 20、34 把时间界写成迹距离与稳定性；
  - 引理 5 的"每个活跃顶点进出优先队列各一次"依赖按时间排序的队列；
  - Ley-Wild、Acar、Fluet（POPL 2009）在 Twelf 中证明定理 4（变化传播与从头计算结果、迹都相同）与定理 5（代价等于迹距离）。

  没有"未受影响的部分不重算"的独立定理，复用直接计入度量：共享的工作代价为 0。
- **Adapton**（PLDI 2014，技术报告定理 4.3）与 **nominal Adapton**（OOPSLA 2015，扩展版定理 B.13）只证明与从头计算一致。后者的规则是不确定的（"the timing of dirtying and cleaning is left open"），一致性对每种选择成立。这是对不确定增量语义证明终点性质的先例，与我们的合流同类，但没有 L1、L3、L4 的对应物。
- **机械化**：没有找到构建系统最小性的 Coq、Agda、Isabelle 证明。Spall、Mitchell、Tobin-Hochstadt（CPP 2022，Agda）只证明优化保持正确性，并提到 BSalC 的 Coq 化"not yet achieved"。

### 1.2 动态重配置与 DSU：低扰动

- **Kramer 与 Magee**（IEEE TSE 1990），读了全文：
  - 摘要要求变更"cause no disturbance to the unaffected part of the operational system"；§II.A："The management system should, from the change specification, be able to determine a minimal set of nodes which are affected by the change. The rest of the system should be able to continue its execution normally."
  - 范围按图静态构造：PS(Q) 是 Q 加上所有连向 Q 的节点，CPS 是各发起者 PS 的并，LockSet 是 CPS 加接收者。
  - 被动节点仍然服务事务，扰动是部分的。
  - 扰动只论证、不度量、不证明：结论说完全的节点 quiescence"may not be minimal in terms of the disruption"，但足够且简单。
- **改正 components-dsu.md 1.1 节。** "代价是被动化的范围大，打扰正常运行"是 Vandewoude 等对 Kramer–Magee 的批评，不是后者的自述。Kramer–Magee 其实说了打扰哪些节点：以设计目标加静态构造的形式，只是没有关于执行的定理。LOCALITY.md 8.2 节的说法据此修改。
- **Vandewoude 等**（IEEE TSE 2007）只读到摘要：tranquility"easier to reach, less disruptive"，扰动由案例研究的数据经验地比较。components-dsu.md 转述的具体条件（只看直接邻居、黑盒、不嵌套重入）只与二手讲义一致，仍未核实。
- **Boyer、Gruber、Pous**（ICSE 2013，Coq）：高层定理是一致性、无失败时到达目标、鲁棒提交、终止。Coq 开发里与范围最近的 `down_diff_stops` 是完备性方向（源中启动、目标中停止的组件，其 `Stop` 在差异里），没有反方向"只停依赖闭包里的组件"。可扩展性只按整个系统计数（2C+W）。
- **Hammer**（博士论文，LMU 2009；会议版 Hammer 与 Knapp，ENTCS 2010，只见摘要）：
  - "An important property of our approach is to ensure that the reconfiguration remains local; i.e., only a part of the component system is concerned"；
  - 定理 6.1：单射的浅计划交错执行，可以模拟成重配置动作合成一个原子步。

  范围 A ∪ R 由计划给出。"其余组件继续执行"是语义允许的，不是证明了它们从不停下。结论是不可观察，即原子性，更接近 L2。
- **DR-BIP**（FACS 2018）："The states of components that do not participate in the interaction remain unchanged"，单步的框架性质，与论文引理 59 同级。Concerto-D（ICE 2024，Maude）没有局部性质。
- **DSU**：Stoyle 等（POPL 2005）的 con-freeness 是时机前提，更新是整个进程的。Hayden 等（VSTTE 2012）的向后兼容规格描述"behaviors that are unaffected by an update"，自称"capture the spirit of Kramer and Magee's condition, but apply to individual, not all, behaviors"，是逐次更新的验证义务。
- **Anvil**（OSDI 2024）只证 ESR，干扰写成环境假设。仓库中 Welder 的 rely/guarantee 条件（例如 RabbitMQ 控制器"should not touch objects owned by rabbitmq"）是按所有权的写框架，未见发表。
- **OSGi DS**（Compendium R8.1 第 112 章）只给触发规则：static 引用在服务不可用前停用组件，dynamic 引用可以换绑而不停用，变为不满足的组件必须停用。没有"只有这些组件"的条款，停用原因码里还有 `DEACTIVATION_REASON_UNSPECIFIED`。

### 1.3 故障隔离与局部保证

- **进展层级。** Herlihy（TOPLAS 1991）对 wait-free 的定义是"any process can complete any operation in a finite number of steps, regardless of the execution speeds of the other processes"。Herlihy 与 Shavit（OPODIS 2011）原文读不到，按 Alistarh、Censor-Hillel、Shavit（STOC 2014）的转述：
  - lock-free 是每个执行都有最小进展（总有某个调用完成），wait-free 是每个执行都有最大进展（每个调用都完成）；
  - deadlock-free 与 starvation-free 分别是在不崩溃（即每个进程无穷多步）的执行上要求最小、最大进展。

  对照见第 3.2 节。
- **公平性。** Lamport 的 TLA（TOPLAS 1994）：WF_f(A) = □◇⟨A⟩_f ∨ □◇¬Enabled⟨A⟩_f，SF_f(A) = □◇⟨A⟩_f ∨ ◇□¬Enabled⟨A⟩_f。van Glabbeek 与 Höfner（ACM CSUR 2019）的 justness："Once a transition is enabled that stems from a set of parallel components, one (or more) of these components will eventually partake in a transition"。他们的例子 21 是 Cateline 在巴黎吃可颂，Alice 与 Bob 在伦敦无休止地互相打电话，只有 progress 保证不了她吃上，justness 能。这正是 Live-loc 的情景。
- **组合。** Abadi 与 Lamport（TOPLAS 1995）的组合定理说："compositional reasoning is possible only when the environment conditions are safety properties"。
- **seL4。** Sewell 等（ITP 2011）的完整性定理是一条单步 Hoare 三元组，结论是 `integrity pas st`，再加两条引理：完整性关系自反、传递。作者称之为"a general framing property"，并且它是主观的：只对策略良构的主体成立。Murray 等（S&P 2013）的 nonleakage 形如"在 p 所依赖的部分上一致，则在 p 上一致"，按初始状态变化，"termination insensitive"。Rushby（SOSP 1981）的分离核要求环境"indistinguishable from that provided by a physically distributed system"。
- **恢复范围。** Neykova 与 Yoshida（CC 2017，读的是技术报告 DTRS16-10）从全局类型的依赖图静态计算受影响的参与者。他们证明的只有定理 1（透明性）、定理 2（安全）与命题 1（算法终止）。全文没有"minimal"一词，摘要只说"only affected processes are notified … only required states are repeated"。未受影响者不变是语义的定义（定义 4(2b)）。Castro 等（ENTCS 2011）与 Cassar 等（PrePost 2017）都没有关于重启范围的性质。
- **失败即缺席。**
  - GNU make `-k`："While the target that failed, and those that depend on it, cannot be remade, the other prerequisites of these targets can be processed all the same."
  - Bazel `--keep_going`、Nix `--keep-going` 的文档措辞几乎相同。
  - Candea 与 Fox 的 crash-only software（HotOS 2003）讲的是停止等于崩溃、要有强故障隔离的边界，没有"崩溃等于缺席"的陈述。
  - LVars 的 `error` 吸收整次执行，失败是全局的，是反例式的对照。

### 1.4 单调性与开放世界检查

- **CALM。** Hellerstein 与 Alvaro（arXiv 1901.01930）：
  - 定义 1，单调指 S ⊆ T ⇒ P(S) ⊆ P(T)；
  - 定理 1，有一致且免协调的分布式实现当且仅当单调；
  - 非单调的构造是集合差，以及逻辑中的全称量词，即"需要知道全体"。

  Ameloot、Ketsman、Neven、Zinn（ICDT 2015）陈述了对受限的一类增量单调（Mdistinct、Mdisjoint），以及"按连通分量分开计算"的查询类 D（定理 9：Datalog¬ ∩ D = con-Datalog¬）。
- **Datalog。** Abiteboul、Hull、Vianu 的教材第 12 章：T_P 单调，"datalog expresses only monotonic queries"（习题 12.10）；第 15 章："negation destroys monotonicity"。
- **软件仓库。** Abate、Boender、Di Cosmo、Zacchiroli（ESEM 2009）：
  - 定义 2.1：p 强依赖 q，当且仅当存在含 p 的健康安装，并且每个含 p 的健康安装都含 q；
  - 定义 2.5：影响集 Is(p,R) = {q | q ⇒ p}；
  - 他们指出强依赖图与直接依赖的闭包不同，只因为析取与冲突。

  Abate、Di Cosmo、Treinen、Zacchiroli（CBSE 2012）用"focused"性质与代表性的未来，检查一个仓库在所有可能扩展下的性质。
- **Nix。** Dolstra 的博士论文（2006）把干扰定义为"an operation on one component can 'break' an essentially unrelated component"，安装与卸载"will not interfere with any other configuration"，理由是哈希路径让地址冲突不可能发生。这是论证，不是定理。
- **OSGi Resolver。** Core R8 第 58 章：解析是 NP 完全的；Resolver 返回现有连线状态上的增量，不能为已有需求新建连线。已有结果按构造保留：在位者胜出，新来者解析失败。没有"增量解析等于从头解析"的陈述。
- **Cardelli**（POPL 1997）：
  - 引理 5-11："If inter-checked(L), inter-checked(L'), and L ⇔ L', then inter-checked(L+L')"，其中兼容关系 ⇔ 要求导入与对方的导出一致，并且"exp(L) ∩ exp(L') = ∅"；
  - 命题 6-4："Linking is confluent"。

## 2. 对照表

精确 = 定义层面一一对应；近似 = 对应但有本质条件差异；形似 = 只是类比。

| 文献概念 | LOCALITY.md | 程度 | 说明 |
|---|---|---|---|
| BSalC 最小性的后半句"只执行传递依赖者" | L1 | 精确 | 都按依赖定义；BSalC 只有定义，没有证明 |
| BSalC 最小性的前半句"每次构建至多一次" | L4 | 近似 | 他们指一次确定的构建，我们对所有交错量化 |
| BSalC 的重启调度器 | `L-Divert` 后重来 | 近似 | 他们称之为不最小；我们单输入时守卫使它不发生（LOCALITY 3.2） |
| pluto 引理 5.4、5.5，定理 5.7 | L1 + L4 | 形状精确，设定近似 | 一个算法、按内容、相对上次依赖图 |
| 自调整计算：终点定理与代价定理分开 | 合流与 L3 分开 | 精确 | Ley-Wild 等的定理 4 与定理 5 |
| 变化传播的时间界、迹距离 | L3 | 近似 | 他们按实际重算的工作计，我们按波及集静态求和，更粗 |
| Adapton 在不确定规则上的一致性 | 合流 | 精确 | 无 L1、L4 的对应 |
| Kramer–Magee 的 CPS 与"不打扰未受影响的部分" | 波及集与 L1 | 近似 | 静态构造的范围；是设计目标，不是定理；只一跳，被动节点仍服务 |
| Hammer 定理 6.1（范围外观察不到） | L2 | 近似 | 范围由计划给出；结论是原子性 |
| Boyer–Gruber–Pous `down_diff_stops` | L1 的反方向 | 形似 | 他们有"该停的都在计划里"，没有"只停这些" |
| DR-BIP、DPO、论文引理 59 | L2 | 近似 | 单步框架性质 |
| OSGi DS 的 static 与 dynamic 策略 | L1 | 近似 | 局部触发规则，无执行上的保证 |
| Welder 的 rely/guarantee 写框架 | L2、C-loc | 近似 | 按所有权；未发表 |
| seL4 完整性（单步加传递性） | L2 及其证法 | 精确 | 同一证明结构：单步框架关系，自反、传递，提升到整段执行 |
| seL4 nonleakage | C-loc | 近似 | 同样的关系形状，但变的是初始状态，不是调度 |
| Abadi–Lamport 只有安全性的环境假设可组合 | C-loc 的假设 | 近似 | 我们对外部的假设（`Foot(U)` 上的操作被覆盖）正好是安全性质 |
| wait-free 与 lock-free | 全局终止与 Live-loc | 近似 | 见第 3.2 节；不应把全局终止称为 lock-free |
| justness，以及 Cateline 的例子 | Live-loc | 精确 | 无界的外部与独立的 U 并存 |
| make `-k`、Bazel、Nix 的 keep-going | F | 精确（非形式） | 只有文档 |
| Neykova–Yoshida 的恢复集合 | 波及集、F | 近似 | 静态计算；局部性按定义成立，未定义最小性 |
| 正 Datalog 的单调性 | M1 中 Active 的部分 | 精确 | `act` 无条件单调（第 3.3 节） |
| CALM 的"需要知道全体" | M1 的冲突例外 | 近似 | 冲突检查需要知道全部提供者 |
| Ameloot 等的 Mdisjoint 与查询类 D | M1 的形式 | 近似 | 对一类增量单调；但他们按值域，我们按键；他们的分量无向，我们的波及集有向 |
| Abate 等的强依赖与影响集 | 波及集与 M2 | 精确（推导） | 唯一提供者、无冲突时二者相等（第 3.3 节） |
| Abate 等的 focused 性质与未来 | M3 | 近似 | 安装是选出来的，我们的组装是强制的 |
| Nix 的无干扰 | M1、M2 | 近似 | 让冲突不可能发生，而不是排除它；无定理 |
| OSGi Resolver 保留已有连线 | M1 | 近似 | 按构造；增量解析 ≠ 从头解析 |
| Cardelli 引理 5-11 | M3 的检查部分 | 精确 | 导出不相交就是无提供冲突 |
| Cardelli 命题 6-4（链接合流） | 增量组装等于从头组装 | 近似 | 我们这边由合流与静态组装给出 |

## 3. 差异

### 3.1 LOCALITY.md 的陈述有而文献没有的

- **范围由依赖推出，并且对任意交错成立。** Kramer–Magee 有推出的范围，但没有定理；Hammer 有定理，但范围是给定的；pluto 有定理，但只对一个算法。三者都不同时具备。
- **单输入时"至多一次"对所有调度成立。** 每个先例的"至多一次"都靠调度器的排序：pluto 的缓存，PIE、Incremental 的拓扑或高度队列，Acar 的时间序队列。我们靠的是守卫：它让波及集先自上而下卸载完，提供者才重新加载，起到拓扑屏障的作用。
- **过程定理与终点定理成对。** 自调整计算有终点与代价的配对，但没有范围；重配置文献有范围的目标，但没有终点唯一性（components-dsu.md 问题 4）。
- **机械化。** 没有找到任何最小性或"只动依赖者"的机械化证明；唯一机械化的代价结果是 Ley-Wild 等在 Twelf 里的。

### 3.2 文献有而 LOCALITY.md 原先没有考虑到的

- **"至多一次"按什么计数。** pluto 按构建请求计数。我们应当按规范名（`SpawnConf.CN`）计数，因为 spawn 的子 fiber 每次是新名字。
- **代价的度量。** 自调整计算按实际重算的工作计，与系统总大小无关。L3 按波及集静态求和，是更粗的上界，应当说明这一点，并说明波及集是实际走步集合的上近似。
- **不要叫"最优"。** pluto 的 optimality 相对上一次的依赖图，依赖稳定性假设，并且按内容判断。L1 应称为"相对静态依赖关系的最小性"。
- **紧性。** Kramer–Magee 声称最小而未证明。可以加一条 L1 的反方向：在 `TotalProv` 下，`IRestart` 的波及集中每个原本 Active 的 fiber 都会走步，所以波及集对重启是紧的。
- **全局终止不是 lock-free。** 定理 73 说每个执行都有限，比 lock-free 强（后者允许无穷执行，只要总有某个调用完成），更接近整个系统的有界 wait-freedom。所以 `Ext/ESR.v`"不需要公平性"的确切含义是"所有执行都终止"。
- **局部活性要分三层。** 参照进展层级：
  1. 不需要公平性：任何执行中 U 的 fiber 的步数有界；
  2. 局部无死锁：U 中还有未落定的 fiber 时，某个 U 的步可走；
  3. 按动作的弱公平：把 1、2 变成"最终落定"。

  这里 wait-free 能不要公平性，是因为它只数进程**自己的**步；starvation-free 需要公平性，是因为要等别的进程。Live-loc 属于后者，原因见下一条。
- **守卫让 U 外的依赖者能阻塞 U。** U 对提供者与父封闭，但 U 中的提供者 u 卸载时，要等 U 外依赖 u 的 fiber o 先离开（`relied`）。我们对照 `Calculus.v` 检查了 o 的退路：
  - o 若在加载，u 进入 Unloading 后它的 target 变了，`L-Divert o` 便一直可走（`step` 中 `LDivert` 只要求 target ≠ 视图）；
  - 撤销项有限，`L-Undo`、`L-Unloaded` 都有界；
  - u 不可见期间 o 不能重新 `L-Begin`。

  所以对每个 fiber 的每个生命周期动作加弱公平，就能保证 o 最终离开，Live-loc 不必要求外部依赖者有界。在惯性宿主上，`L-Divert` 只能在当前迭代落地之后发生，一个无界加载的 o 可以一直落地、永不离开。这时 Live-loc 要么要求 U 外依赖 U 的 fiber 满足 `Bounded`，要么只陈述 U 不必卸载的输入。这是推理所得，未证。
- **C-loc 写成假设—保证的形式。** 对外部的假设只取安全性质：外部在 `Foot(U)` 上的操作被 `Covers` 覆盖，并且只通过声明的操作改动 U 的绑定。参照 Abadi–Lamport（只有安全性的环境假设可组合）与 seL4 的主观形式（定理只对良构主体成立，其余主体任意）。终点合流只比较静止状态，所以不受上一条阻塞问题的影响。

### 3.3 单调性：比 LOCALITY.md 原先说的干净

- **`act` 无条件单调。** `Predict.v` 的 `act L j c` 是 `forallb (fun k => existsb (fun c' => kmem k (cprovs c') && act L j' c') L) (cdeps c)`。读成 Datalog 就是 `active(c) :- ⋀_{k∈deps c} ∃c'. provides(c',k) ∧ active(c')`，全称量词只跑过规则自己声明的键，所以仍是 Horn 子句。按教材第 12 章，它对 L 单调，**有冲突时也单调**。
- **非单调在实际组装里。** 核心里两个组件提供同一个键时，后提供者以 `EConflict` 失败，谁后提供取决于调度。M1 的冲突例外因此属于实际执行的组装，不属于 `predict`。M1 的陈述要分两层：`act` 的单调性（无条件），以及在无冲突时实际组装等于 `predict`（`predict_settled` 已有）。
- **影响集。** Abate 等的影响集对"每个含 p 的健康安装"量化，因为仓库里的安装有许多个。我们的组装是唯一的（`predict`），量化退化，影响集可以直接定义成差：Is(P,S) = {c | c 在 `A(S)` 中 Active，在 `A(S ∖ {P})` 中不 Active}。这样 M2 的内容就是 `Is(P,S) ⊆ Cone(P)`，并且 `A(S ∖ {P})` 在 Is 之外与 `A(S)` 相同。按 Abate 等的观察，强依赖图与直接依赖的闭包不同只因为析取与冲突。所以在唯一提供者、无冲突时，Is 应当等于波及集中原本 Active 的部分（`TotalProv` 下）；在 keys/ 的多候选下，波及集是 Is 的上近似，与 LOCALITY 3.1 节一致。
- **强制的组装与选出的安装。** 软件仓库里安装是选出来的（NP 完全的搜索），有冲突就不一起装；我们的组装是强制的最小不动点，冲突只能拒绝（核心）或按优先级解析（keys/）。所以 keys/ 的情形是 CALM 意义上真正的"改主意"，应当单独写成一条撤回引理，其波及范围是被取代的提供者的波及集，而不是削弱 M1。
- **M3 照 Cardelli 引理 5-11 的形状写。** "S 检查通过，P 检查通过，S ⇔ P，则 S ∪ P 检查通过"，其中 ⇔ 是 P 声明的键与 S 的提供一致、二者的提供不相交。再单独加上 Cardelli 没有的部分：S ∪ P 的组装在 P 的波及集之外等于 S 的组装，以及增量组装等于从头组装。OSGi 的例子说明，一个系统可以按构造保留已有结果，却仍然失去后一条。

## 4. 对 LOCALITY.md 的修改

| 处 | 修改 |
|---|---|
| 3.2 L1 | 写成不变式：对 γ' 起的每个生命周期执行，□(n ∉ Cone(i) ∧ Active_γ(n) → Active(n))；称为"相对静态依赖关系的最小性"，不称"最优" |
| 3.2 L2 | 证法照 seL4：定义自反、传递的框架关系 `Frame_Cone`，证每一步满足它，再提升到整段执行 |
| 3.2 L3 | 注明比自调整计算的度量粗：按波及集静态求和，而不是按实际走步 |
| 3.2 L4 | 注明所有先例都靠调度器，单输入对所有调度的版本是新的；按规范名计数 |
| 3.2 新增 | 紧性：`TotalProv` 下 `IRestart` 的波及集中原本 Active 的 fiber 都走步 |
| 4.2 C-loc | 写成假设—保证；对外部只假设安全性质 |
| 4.2 Live-loc | 分三层；按动作的弱公平；守卫带来的阻塞与惯性宿主的例外 |
| 4.2 F | 引 keep-going 作为非形式先例 |
| 4.3 | 全局终止不是 lock-free |
| 5 M1–M3 | `act` 无条件单调；冲突例外在实际组装；影响集与 M2；keys/ 的撤回引理；M3 照 Cardelli |
| 8.2 | 改正 Kramer–Magee 的转述 |

## 5. 参考文献

已读原文（PDF 转文本或网页）：

- [MMP18] A. Mokhov, N. Mitchell, S. Peyton Jones. Build Systems à la Carte. PACMPL 2(ICFP), Art. 79, 2018. https://www.microsoft.com/en-us/research/uploads/prod/2018/03/build-systems.pdf
- [MMP20] A. Mokhov, N. Mitchell, S. Peyton Jones. Build Systems à la Carte: Theory and Practice. JFP 30, e11, 2020. https://ndmitchell.com/downloads/paper-build_systems_a_la_carte_theory_and_practice-21_apr_2020.pdf
- [ELW15] S. Erdweg, M. Lichter, M. Weiel. A Sound and Optimal Incremental Build System with Dynamic Dependencies. OOPSLA 2015, 89–106. https://www.pl.informatik.uni-mainz.de/files/2019/04/pluto-incremental-build.pdf
- [KEV18] G. Konat, S. Erdweg, E. Visser. Scalable Incremental Building with Dynamic Task Dependencies. ASE 2018, 76–86. https://publikationen.bibliothek.kit.edu/1000188589/172910614
- [SMT22] S. Spall, N. Mitchell, S. Tobin-Hochstadt. Forward Build Systems, Formally. CPP 2022. https://arxiv.org/abs/2202.05328
- [Acar05] U. A. Acar. Self-Adjusting Computation. PhD thesis, CMU-CS-05-129, 2005. https://www.csd.cmu.edu/sites/default/files/phd-thesis/CMU-CS-05-129.pdf
- [LAF09] R. Ley-Wild, U. A. Acar, M. Fluet. A Cost Semantics for Self-Adjusting Computation. POPL 2009, 186–199. https://software.imdea.org/~rleywild/publications/popl09/popl09.pdf
- [HKHF13] M. A. Hammer, Khoo Y. P., M. Hicks, J. S. Foster. Adapton: Composable, Demand-Driven Incremental Computation. 技术报告 CS-TR-5027, 2013（PLDI 2014 的扩展版）。https://drum.lib.umd.edu/bitstreams/5db45b52-a674-4b75-aa6f-889d306def81/download
- [Ham15] M. A. Hammer et al. Incremental Computation with Names. OOPSLA 2015；扩展版 arXiv:1503.07792v6。
- [KM90] J. Kramer, J. Magee. The Evolving Philosophers Problem: Dynamic Change Management. IEEE TSE 16(11):1293–1306, 1990. https://spiral.imperial.ac.uk/bitstreams/bfc13db8-4d0e-46aa-9ffc-d42e66a8506f/download
- [BGP13] F. Boyer, O. Gruber, D. Pous. Robust Reconfigurations of Component Assemblies. ICSE 2013, 13–22. 论文与 Coq 源码：https://perso.ens-lyon.fr/damien.pous/rrca/
- [Ham09] M. Hammer. How To Touch a Running System: Reconfiguration of Stateful Components. PhD thesis, LMU München, 2009. https://edoc.ub.uni-muenchen.de/10192/1/hammer_moritz.pdf
- [EBBS18] R. El Ballouli, S. Bensalem, M. Bozga, J. Sifakis. Programming Dynamic Reconfigurable Systems. FACS 2018, LNCS 11222. https://verimag.univ-grenoble-alpes.fr/PEOPLE/Joseph.Sifakis/papers_pdfs/facs18.pdf
- [ACLPR24] F. Arfi, H. Coullon, F. Loulergue, J. Philippe, S. Robillard. An Overview of the Decentralized Reconfiguration Language Concerto-D through its Maude Formalization. ICE 2024, EPTCS 414:21–38. https://arxiv.org/abs/2412.08233
- [SHBSN05] G. Stoyle, M. Hicks, G. Bierman, P. Sewell, I. Neamtiu. Mutatis Mutandis: Safe and Predictable Dynamic Software Updating. POPL 2005. https://www.cl.cam.ac.uk/~pes20/update-popl-2005.pdf
- [HMHFF12] C. M. Hayden, S. Magill, M. Hicks, N. Foster, J. S. Foster. Specifying and Verifying the Correctness of Dynamic Software Updates. VSTTE 2012；读的是技术报告 CS-TR-4997。http://drum.lib.umd.edu/bitstream/1903/12167/1/CS-TR-4997.pdf
- [Sun24] X. Sun et al. Anvil: Verifying Liveness of Cluster Management Controllers. OSDI 2024. https://www.usenix.org/system/files/osdi24-sun-xudong.pdf
- [OSGi-DS] OSGi Compendium Release 8.1, ch. 112 Declarative Services. https://docs.osgi.org/specification/osgi.cmpn/8.1.0/service.component.html
- [OSGi-Res] OSGi Core Release 8, ch. 58 Resolver Service. https://docs.osgi.org/specification/osgi.core/8.0.0/service.resolver.html
- [Her91] M. Herlihy. Wait-Free Synchronization. TOPLAS 13(1):124–149, 1991.
- [ACS14] D. Alistarh, K. Censor-Hillel, N. Shavit. Are Lock-Free Concurrent Algorithms Practically Wait-Free? STOC 2014.
- [Lam94] L. Lamport. The Temporal Logic of Actions. TOPLAS 16(3), 1994. https://lamport.azurewebsites.net/pubs/lamport-actions.pdf
- [GH19] R. van Glabbeek, P. Höfner. Progress, Justness and Fairness. ACM Computing Surveys 52(4):69, 2019. https://arxiv.org/abs/1810.07414
- [AL95] M. Abadi, L. Lamport. Conjoining Specifications. TOPLAS 17(3):507–533, 1995；读的是 SRC RR-118。
- [SWG+11] T. Sewell, S. Winwood, P. Gammie, T. Murray, J. Andronick, G. Klein. seL4 Enforces Integrity. ITP 2011, LNCS 6898:325–340. https://sel4.systems/Research/pdfs/sel4-enforces-integrity.pdf
- [MMB+13] T. Murray et al. seL4: from General Purpose to a Proof of Information Flow Enforcement. IEEE S&P 2013.
- [Rus81] J. Rushby. Design and Verification of Secure Systems. SOSP 1981, OSR 15(5):12–21. https://www.csl.sri.com/users/rushby/papers/sosp81.pdf
- [NY17] R. Neykova, N. Yoshida. Let It Recover: Multiparty Protocol-Induced Recovery. CC 2017, 98–108；读的是技术报告 DTRS16-10。
- [CGB+11] M. Castro, V. M. Gulías, C. Benac Earle, L.-Å. Fredlund, S. Rivas. A Case Study on Verifying a Supervisor Component Using McErlang. ENTCS 271:23–40, 2011.
- [CFMT17] I. Cassar, A. Francalanza, C. A. Mezzina, E. Tuosto. Reliability and Fault-Tolerance by Choreographic Design. PrePost 2017, EPTCS 254:69–80.
- [CF03] G. Candea, A. Fox. Crash-Only Software. HotOS IX, 2003.
- GNU make 手册（Options Summary，`-k`）；Bazel 命令行参考（`--keep_going`）；Nix 手册（common options，`--keep-going`）。
- [HA19] J. M. Hellerstein, P. Alvaro. Keeping CALM: When Distributed Consistency is Easy. arXiv:1901.01930v2, 2019.
- [AKNZ15] T. J. Ameloot, B. Ketsman, F. Neven, D. Zinn. Datalog Queries Distributing over Components. ICDT 2015, LIPIcs 31:308–323.
- [AHV95] S. Abiteboul, R. Hull, V. Vianu. Foundations of Databases. Addison-Wesley, 1995，第 12、15 章。http://webdam.inria.fr/Alice/
- [ABDZ09] P. Abate, J. Boender, R. Di Cosmo, S. Zacchiroli. Strong Dependencies between Software Components. ESEM 2009, 89–99；读的是 arXiv:0905.4226。
- [ADTZ12] P. Abate, R. Di Cosmo, R. Treinen, S. Zacchiroli. Learning from the Future of Component Repositories. CBSE 2012. https://upsilon.cc/zack/research/publications/cbse2012-futures.pdf
- [Dol06] E. Dolstra. The Purely Functional Software Deployment Model. PhD thesis, Utrecht, 2006.
- [Car97] L. Cardelli. Program Fragments, Linking, and Modularization. POPL 1997, 266–277.

未核实（只见摘要、二手转述，或读不到原文）：

- Vandewoude 等，Tranquility（IEEE TSE 33(12), 2007）：只见摘要；具体条件只有二手材料。
- Herlihy 与 Shavit，On the Nature of Progress（OPODIS 2011）：按 [ACS14] 的转述。
- Hammer 与 Knapp（ENTCS 260, 2010）：只见摘要片段。
- Acar、Blelloch、Harper（TOPLAS 2006）；Adapton PLDI 2014 正式版的定理编号；Shake（2012）；Skip。
- Francez，Fairness（1986）；Wermelinger 与 Fiadeiro（SCP 2002）；Concerto（SCP 2021）。
- Ameloot、Neven、Van den Bussche 的 JACM 2013 版与 PODS 2014 的弱单调性论文；EDOS 的 ASE 2006 论文；Welder 的发表情况；pluto 机械化项目的结果。
