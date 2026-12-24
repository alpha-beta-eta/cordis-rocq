# DSU 与热代码加载文献保证的"大性质"

范围：动态软件更新（DSU）、热代码加载、内核 livepatch 的文献**证明或声称**的、能用一句话讲给外行听的保证。
不重复 [components-dsu.md](../../components-dsu.md) 已有的系统介绍，只讲性质；那份笔记已覆盖的条目（GJB96 有效性、
KM90 quiescence、MBG+11 版本一致性、BGP13 不变式、Nix 原子切换）这里只在映射时引用。

核实标注：**[已核]** = 书目信息经检索核对；**[摘要]** = 内容只读到摘要/作者主页/检索摘录；**[记忆]** = 内容出自
记忆，本轮未在原文核实，使用前应查原文。"证明强度"一栏：**形式证明**（纸面或机械化定理）/ **经验**（实验评估）/
**设计目标**（文档或系统声称，无定理）。

映射记号：**精确** / **近似** / **缺**（我们的列表里没有）。我们的列表：S 安全（用到的都活着，provider 比依赖者活得久）、
L 活性（输入停止后静默）、R 恢复精确、C 合流（等于静态组装）、Loc 局部性、计划中：Sub 可替换性、G 无毛刺、
E 事件投递、K 重载保留状态。

## 问题 0：大性质总目录

### Takeaway
DSU 文献的保证可归成十来条：类型安全、（事务）版本一致性、更新点/时机安全、及时性、状态迁移有效性、
客户可见行为正确（向后兼容 / 等价于新版重启）、两版本有界并存、原子性与回滚、更新不丢请求、
单任务一致性（livepatch）。其中**只有类型安全与 TVC 有纸面形式证明**；状态迁移、回滚、"不丢请求"基本都是
经验或设计目标。我们的列表里**缺**的主要是：及时性（更新多久能生效）、回滚/前滚的原子性、"新旧并存期间的
行为可观察检查"（MVE）、类型/接口随版本变化的安全性。

### Cited Findings（目录表；细节与出处见后面各节）

| # | 一句话陈述 | 正式名 | 谁、何种强度 | 主要前提 | 映射 |
|---|---|---|---|---|---|
| P1 | 更新后的程序不会因新旧表示混用而出类型错误 | type safety / con-freeness（Proteus）；activeness safety | Proteus POPL05/TOPLAS07 形式证明；Jvolve、Hicks–Nettles 设计+验证器 | 更新只在 con-free 的更新点生效；用户提供类型变换函数 | 近似：S 的"用到的都活着"是存在性层面的类型安全；我们键与状态类型不随版本变，所以**类型变化**这一维缺 |
| P2 | 程序员标出的事务块看起来整段运行在同一个代码版本上 | transactional version consistency (TVC) | Neamtiu–Hicks–Foster–Pratikakis POPL08，contextual effects，形式化 | 程序员标事务块；静态分析 prior/future effects | 近似→精确：G（无毛刺）+ components-dsu C3 的"激活粒度版本一致性"；粒度是 fiber 激活而非程序员事务 |
| P3 | 更新只在安全点发生（不更新正在活动的函数 / 手工标出的事件循环点） | activeness safety (AS), con-freeness safety (CFS), manual update points | Hayden 等 TSE 2012 经验评估：三者都挡住大多数失败，只有手工更新点挡住全部 | 系统测试覆盖到的更新点 | 近似：守卫 `¬held`；演算任意两步之间都可转向，更新点即 `L-Step` 边界 |
| P4 | 更新请求发出后在有界时间内生效 | timeliness / bounded update delay | Hayden–Saur–Hicks–Foster HotSWUp12 经验（0.155–107.558 ms）；livepatch 明确**不**保证（可无限期停在 transition） | 事件驱动程序、少量手工更新点 | **缺**：我们的 L 是"输入停止后终会静默"，没有"在输入持续时更新也终会落地"或时间界 |
| P5 | 更新后的状态是新版本自己可能到达的状态 | validity（GJB96） | GJB96 纸面，且证明一般不可判定 | 状态映射 S | 近似：C（static_assembly）在无状态迁移时更强；有状态迁移时缺（components-dsu C2） |
| P6 | 更新后，客户看到的行为符合规格：要么和旧版一样（向后兼容），要么按规格规定的方式改变 | client-oriented specification (CO-spec)；backward compatibility | Hayden 等 VSTTE12：合并程序 + 证明合并变换正确，自动验证器检查；Shen–Bazzi 2015 定义向后兼容（arXiv） | 每次更新写规格；向后兼容需要等价框架覆盖不终止执行 | 近似：Sub（观察等价可互换）+ C；我们不必逐次写规格 |
| P7 | 同一模块至多两个版本并存，仍在跑最老版本的进程在第三个版本到来时被杀 | （Erlang 无正式名）"current/old code"，purge | Erlang/OTP 文档，设计保证 | 完全限定调用才切到新版 | 形似：我们等依赖者自己卸载而不杀；"版本数有界"在我们这里由 ω 记 pid + 守卫隐含，没单独陈述 |
| P8 | 每个任务要么全用旧函数、要么全用新函数，切换只在其栈上没有被补丁函数时发生 | livepatch consistency model（per-task consistency） | Linux 内核文档，设计保证；依赖 reliable stacktrace | HAVE_RELIABLE_STACKTRACE；kthread 需个别处理；force 会破坏保证 | 近似：G 的 per-fiber 版本；我们的守卫按 fiber 判断，与"栈上无被补丁函数"同构 |
| P9 | 更新可以中途撤销，系统回到原状态 | rollback / reversed transition | livepatch（可反向 transition）设计；PROTEOS "单个容错事务" [摘要]；TTST、Mvedsua 回滚（经验） | 更新尚未提交；或保留旧进程 | 近似：R（卸载后等于未安装）是"撤销插件"而非"撤销一次更新"；**缺**"一次更新整体原子：要么全落地要么全不落地" |
| P10 | 更新期间服务不中断，不丢请求 | （无正式名）"higher availability"，zero downtime | Mvedsua ASPLOS19 经验；Kitsune/Ekiden 保留套接字 [记忆] | 旧版继续服务；MVE 比对 | 近似：E（不丢不重事件）；我们没有"更新期间请求延迟有界"的陈述 |
| P11 | 新旧版本对同一输入给出相同回应，否则自动回滚 | divergence check（MVE） | Mvedsua、Mx（Hosek–Cadar ICSE13）经验 | 更新对外行为本应不变 | 近似：Sub 的运行时检查版本 |
| P12 | 每个分布式事务全程只看到旧版本或全程只看到新版本 | version consistency（MBG+11） | 已在 components-dsu 1.1 | — | 近似：见 components-dsu 问题 1 |
| P13 | 节点升级期间能同时扮演多个版本，旧客户端照常被服务 | simulation objects（Ajmani–Liskov–Shrira） | 已在 components-dsu 1.5 | — | 缺：我们单版本 |

### Inferences
- "等价于重启（restart-equivalence）"在 DSU 文献里**不是**一个被证明的定理名；它以三种形式出现：GJB96 的有效性
  （新版可达）、Kitsune/Ekiden 的设计哲学（整程序更新 ≈ 带状态重启）[记忆]、Hayden VSTTE12 的 CO-spec
  （后更新行为对客户等同于某规格）。我们的 `static_assembly` 是这一族里最强的陈述（任意交错后终态 = 只部署幸存者），
  但只在无持久状态时成立。
- 对外讲时最能区分我们的是：文献的"大性质"几乎都是**一次更新**的性质，或某一时刻的安全条件；没有找到对
  "任意多次增删改交错后终态唯一"的陈述（与 components-dsu 问题 4 一致）。

### Gaps
- 没找到 2015–2026 年对 DSU 正确性的机械化（Coq/Isabelle）证明；检索只返回 BDLM16（Coqcots，已在旧笔记）与
  VSTTE12（自动验证器，非证明助手）。

## 问题 1：更新安全：类型安全、版本一致性、更新点与及时性

### Takeaway
类型安全（con-freeness）与事务版本一致性（TVC）是 DSU 里仅有的两条带纸面形式证明的"大性质"；更新点/activeness
是工程上的时机约束，其价值由经验研究衡量（手工更新点最好）；及时性只有经验数据，没有保证。

### Cited Findings
- Proteus（Stoyle, Hicks, Bierman, Sewell, Neamtiu，POPL 2005；TOPLAS 29(4) 2007）是 C 风格语言的 DSU 核心演算，
  通过 **con-freeness** 保证更新后程序仍类型正确：命名类型被更新后，仍依赖旧表示的代码不得"具体地"使用该类型的值；
  这是流敏感性质，取决于程序点；静态可更新性分析为每个候选更新点估计哪些类型可能不 con-free，运行时再检查，
  在对所有类型都 con-free 的点上，良构更新不会动态失败。[已核书目；性质摘自检索摘录] —
  [POPL05 PDF](https://www.cl.cam.ac.uk/~pes20/update-popl-2005.pdf); [TOPLAS 期刊版](https://www.cs.umd.edu/~mwh/papers/mutatis-journal.pdf)
  - 定理形式（类型安全/可靠性：良类型程序配合通过检查的更新不会卡住）[记忆]，本轮未见原文定理编号。
- **TVC**（Neamtiu, Hicks, J. S. Foster, Pratikakis，"Contextual effects for version-consistent dynamic software updating
  and safe concurrent programming"，POPL 2008，pp. 37–50，DOI 10.1145/1328438.1328447）：TVC "ensures that
  programmer-designated transactional code blocks appear to execute entirely at the same code version"，即使更新发生在块中间；
  称其为"a novel correctness property for dynamic software updates"；手段是 contextual effects（prior / future effects）。
  [已核书目；摘要] — [UMD 页](https://www.cs.umd.edu/~mwh/papers/neamtiu08context.html); [TR](https://www.cs.ucr.edu/~neamtiu/pubs/ctxeffs-tr.pdf)
  - 关键机制 [记忆]：块中间允许更新，只要块已经执行的部分（prior effect）和尚未执行的部分（future effect）
    不会同时触及被更新的定义——所以 TVC 比"块内禁止更新"弱，比 activeness 精细；是否有机械化证明未见。
- **三种时机约束的经验比较**（Hayden, Smith, Hardisty, Hicks, J. S. Foster，"Evaluating dynamic software update safety using
  efficient systematic testing"，IEEE TSE 38(6):1340–1354, 2012）：
  activeness safety（AS，不更新活动函数）、con-freeness safety（CFS，只在可证明类型安全时改活动函数）、手工标出
  事件处理循环中的更新点；在 OpenSSH、vsftpd、ngIRCd 的补丁上，于系统测试到达的每个更新点施加更新：三者都挡住大多数
  失败，**只有手工更新点一个失败都不漏**，且延迟小、开发者工作量最小。[已核；摘要] —
  [UMD 页](https://www.cs.umd.edu/~mwh/papers/hayden12testing-journal.html)
  - 这说明"类型安全 ≠ 更新正确"：AS/CFS 都保证类型安全，仍会漏掉行为错误。
- **及时性**（Hayden, Saur, Hicks, J. S. Foster，"A study of dynamic software update quiescence for multithreaded programs"，
  HotSWUp 2012, pp. 6–10）：六个事件驱动的真实程序中所有线程到达更新点用时 0.155–107.558 ms，多数低于 1 ms；
  所考察的 quiescent 点从不持锁；结论是少量手工更新点即可及时更新，不必用复杂机制。[已核；摘要] —
  [UMD 页](https://www.cs.umd.edu/~mwh/papers/hayden12quiescence.html)
- **Jvolve**（Subramanian, Hicks, McKinley，"Dynamic software updates: a VM-centric approach"，PLDI 2009, pp. 1–12）：
  在 DSU 安全点停住线程以避免因更新时机产生的动态类型错误；借字节码验证与 VM 线程同步保证"更新总产生类型正确的执行"；
  支持三个开源服务器 22 个更新中的 20 个。[已核；摘要/学位论文转述] —
  [UMD 页](https://www.cs.umd.edu/~mwh/papers/subramanian09jvolve.html)
- An, Ma, Cao, Yu, Xu，"An event-based formal framework for dynamic software update"，QRS 2015（DOI 10.1109/QRS.2015.33）：
  以程序**外部行为**（事件）而非内部状态转换来刻画 DSU 正确性，称可避免过度规格化，并自动合成运行时监视器以在不损安全的
  前提下改善及时性。[已核书目；摘要] — [检索记录](https://www.bohrium.com/paper-details/an-event-based-formal-framework-for-dynamic-software-update/814594372203970562-102491)

### Inferences
- P1 类型安全对应我们的 S 只到"存在性"层面：我们保证用到的 provision 还在、ω 指向的 pid 有绑定；因为统一服务 Σ
  键与状态类型不随版本变，con-freeness 要防的"新旧表示混用"在演算里**不会发生**。若将来允许接口随版本演化，
  con-freeness 是现成的标准。
- P2 TVC 与我们计划的 G（无毛刺）几乎同构：TVC 的"事务块"↔ fiber 的一次激活；"看起来整段运行在同一版本"↔ 一次激活中
  ω 不变且 provider 不撤销任何效应。我们的版本**更强**（provider 的内部效应也不动），也**更粗**（粒度固定为激活，不能由
  程序员缩小）。对外可一句话讲："插件一次运行中看到的依赖不会被换掉一半"。
- P4 及时性是我们列表上真正**缺**的一条：L 只说输入停止后静默；可以考虑陈述"若 target 变化后不再有新输入，受影响的
  fiber 在有限步内落到新 target"（已由 termination 蕴含），以及更难的"输入持续到来时更新仍终会落地"（公平性前提下）。

### Gaps
- Proteus 与 TVC 的定理原文（编号、是否机械化）本轮未读到；有无 Coq/Isabelle 版本未找到证据。
- TSE 2012 中 AS/CFS 漏掉的失败数未在摘要中给出。

## 问题 2：状态迁移的正确性

### Takeaway
状态迁移的"正确"在文献中有三种表述：有效性（新版可达，GJB96）、客户可见规格（Hayden VSTTE12，合并程序法，合并变换有正确性
证明）、向后兼容（Shen–Bazzi）。具体系统（Kitsune、Ekiden、Rubah、Jvolve、PROTEOS）只给机制与经验评估，不给状态映射正确性定理。

### Cited Findings
- **CO-spec 与合并程序**（Hayden, Magill, Hicks, N. Foster, J. S. Foster，"Specifying and verifying the correctness of dynamic
  software updates"，VSTTE 2012, LNCS 7152, pp. 278–293；扩展版 TR CS-TR-4997 含定理证明）：按客户可见行为写规格
  （client-oriented specifications）；把旧版、新版与规格合并成一个模拟"运行中更新"的程序，用现成验证器检查；**形式化了合并变换并
  证明其正确**；实现 C 合并器，在 Redis 更新与合成程序上用 Thor（验证）与 Otter（符号执行）检查，能抓到错误补丁，平均约 4 倍开销。
  [已核；摘要] — [UMD 页](https://www.cs.umd.edu/~mwh/papers/hayden12dsucorrect.html); [TR](https://www.cs.umd.edu/~mwh/papers/hayden11dsucorrectTR.html)
  - 规格两类 [记忆，components-dsu 已提]：向后兼容规格（更新后对旧客户行为不变）与后更新规格（描述更新前后行为如何变化）。
- **向后兼容**（Shen, Bazzi，"A formal study on backward compatible dynamic software updates"，arXiv:1503.07235, 2015）：
  针对与**未必更新**的环境交互的程序，给出向后兼容的一般定义；基于真实程序演化提出若干向后兼容更新类，覆盖约 32% 的程序变更；
  更新类以一个把已有结果推广到**不终止执行**的程序等价框架为参数；基于带类型的 W 语言扩展。[摘要] —
  [arXiv](https://arxiv.org/abs/1503.07235)
  - 冲突：components-dsu 记为 SEFM 2015；arXiv 页本身未列会议，本轮未核实 SEFM 出处。
- **Ekiden**（Hayden, Smith, Hicks, J. S. Foster，"State transfer for clear and efficient runtime updates"，HotSWUp 2011,
  pp. 179–184）：启动运行新版本的新进程，把状态从旧进程搬过去，以避免原地更新的困难。[已核；摘要] —
  [UMD 页](https://www.cs.umd.edu/~mwh/papers/hayden2011xfer.html)（一处馆藏记录将会议记为 ICDEW 2011，与 UMD 列表冲突，取后者。）
- **PROTEOS**（Giuffrida, Kuijsten, Tanenbaum，"Safe and automatic live update for operating systems"，ASPLOS 2013, pp. 279–292）：
  关键新意是 **state quiescence**（只在安全、可预测的系统状态更新），并能把所有 OS 组件放在**单个容错事务**里更新。[摘要] —
  [PDF](https://download.vusec.net/papers/asplos-2013.pdf); [VU 记录](https://research.vu.nl/en/publications/safe-and-automatic-live-update-for-operating-systems/)
- **TTST**（Giuffrida 等，"Back to the future: fault-tolerant live update with time-traveling state transfer"，LISA 2013）：
  把状态正向迁移到新版、再反向迁回旧版副本比对，以检测状态迁移错误并在出错时回滚 [记忆；仅核到 LISA 2013 演讲页存在] —
  [USENIX 页](https://www.usenix.org/conference/lisa13/technical-sessions/presentation/giuffrida)
- Rubah（Pina, Veiga, Hicks，OOPSLA 2014）：整程序更新、在 JVM 上做（含惰性/并行的）状态迁移 [记忆，书目见 components-dsu]。

### Inferences
- TTST 的"往返迁移后状态不变"是一个可陈述的大性质：**状态迁移 τ 有左逆**（τ⁻¹∘τ ≃ id）。这与我们的 R（恢复精确）同族：
  R 说"装上再卸掉 = 没装过"，TTST 说"迁过去再迁回来 = 没迁过"。若做 components-dsu C2（持久状态），可把 TTST 往返检查
  作为 τ 的义务之一（可选），与 GJB96 有效性并列。
- 我们演算里"重载保留状态"（K）目前没有对象（核心演算无持久状态，见 components-dsu 问题 3）；文献的状态迁移正确性
  都需要**每次更新**给 τ 写义务，而我们可以把义务一次性写成"τ 尊重 ≃"，换来合流对持久部分为输入时成立。

### Gaps
- Kitsune、Rubah、Jvolve 的状态迁移是否带任何正确性定理：本轮未找到，判断为无（只有机制与经验）。
- PROTEOS"单个容错事务"的具体提交/回滚机制未读原文。

## 问题 3：Erlang/OTP 热代码加载的保证与形式化

### Takeaway
Erlang 保证的是**机制性**的：至多两个版本并存，完全限定调用切到当前版，第三次加载时清除旧版并杀掉滞留进程；
`code_change` 只是钩子，正确性由程序员负责。形式化只有 Bierman 等的更新演算一脉，未找到对 release handling 的机械化语义。

### Cited Findings
- 模块首次加载为 "current"；再加载新实例时旧的变 "old"；"Fully qualified function calls always refer to current code"；
  "Old code can still be evaluated because of processes lingering in the old code"；再加载第三个实例时，"the code server removes
  (purges) the old code and any processes lingering in it are terminated"。[已读文档源] —
  [OTP 源中 code_loading.md](https://github.com/erlang/otp/blob/master/system/doc/reference_manual/code_loading.md)
  （erlang.org 本轮证书错误，未能直接打开。）
- 挂起 → `code_change` → 恢复、pid 不变、appup 依赖顺序：已在 components-dsu 1.6。
- Lounas, Mezghiche, Lanet，"Formal methods in dynamic software updating: a survey"，Int. J. Critical Computer-Based Systems
  9(1/2):76–114, 2019：按范式分类 DSU 系统、考察**正确性判据**、按形式化方法归类。[已核书目；摘要] —
  [Inderscience](https://www.inderscience.com/offer.php?id=98794); [DBLP](https://dblp1.uni-trier.de/rec/journals/ijccbs/LounasML19.html)
- Charlton, Horsfall, Reus，"Formal reasoning about runtime code update"，HotSWUp 2011：在过程可写入堆的语言中对更新做形式推理
  （程序逻辑）。[仅见检索摘录] — [academia.edu](https://www.academia.edu/77983079/Formal_reasoning_about_runtime_code_update)

### Inferences
- Erlang 的"版本数有界（≤2）"是一个外行能懂的大性质，我们没有单独陈述。演算中对应的是：一个键同一时刻至多一个可见 provision，
  但处于 Unloading 的旧 provider 与新 provider 可以并存吗？由 `O-Insert` 不相交前提，同一键至多一个提供者，因此**并存版本数为 1**，
  比 Erlang 更严——代价是更新必须先拆后建（参见已证的 ReachExists"先拆后建"）。可作为一句话推论陈述。
- Erlang 选择"杀掉滞留者"保证有界；我们选择"等待"（守卫）保证安全，于是有界性要靠 L（活性）间接给出。

### Gaps
- 没找到 `code_change`/release handler 的机械化语义（与 components-dsu 结论一致）。

## 问题 4：等价于重启、回滚、原子性、不丢请求

### Takeaway
回滚与原子性在工业系统（livepatch、PROTEOS、Mvedsua、TTST）里是设计目标或经验结果；"不丢请求/高可用"由 Mvedsua 的多版本执行
经验地支持；没有找到把"更新等价于重启"作为定理证明的工作（除 GJB96 的有效性）。

### Cited Findings
- **Linux livepatch 一致性模型**：补丁按任务应用，"when the task is deemed safe to switch over"；每个任务处于 unpatched 或
  patched；中断处理继承被中断任务的状态，fork 的子任务继承父任务状态；三种切换途径：睡眠任务的栈检查（"If no affected functions are on
  the stack of a given task, the task is patched"）、返回用户态时切换、idle 循环中切换；栈检查需要 HAVE_RELIABLE_STACKTRACE，没有它的架构
  "not considered fully supported"。[已读文档] — [kernel.org livepatch](https://docs.kernel.org/livepatch/livepatch.html)
  - **不保证及时**："A patch can remain in transition indefinitely, if any of the tasks are stuck in the initial patch state"；每 15 秒发假信号催促。
  - **回滚**：transition 进行中把 `enabled` 写成相反值即可反转，任务收敛回原状态。
  - **force 破坏保证**：强制把所有任务标为 patched；用过 force 后永久禁止 rmmod 补丁模块；循环禁用/启用会导致引用计数无界。
  - 文档本身没有"任务绝不混跑新旧函数"的字面陈述，这是由按任务切换隐含的。
  - 同一时刻只允许一个补丁处于 transition。
- **Mvedsua**（Pina, Andronidis, Hicks, Cadar，ASPLOS 2019，DOI 10.1145/3297858.3304063）：在 fork 出的副本上施加更新，原版本继续服务；
  检查两版本对相同输入给出相同回应，出现意外分歧则回滚；Kitsune + Varan 实现；Redis、Memcached、vsftpd 上显著降低更新时延，稳态开销小，
  易从更新错误恢复。[已核；摘要] — [UMD 页](https://www.cs.umd.edu/~mwh/papers/pina19mvedsua.html); [Imperial](https://srg.doc.ic.ac.uk/publications/19-mvedsua-asplos.html)
- **Mx**（Hosek, Cadar，"Safe software updates via multi-version execution"，ICSE 2013）：新旧版本并行运行，一方崩溃时用另一方的行为继续。
  [已核书目；内容为记忆] — [Imperial](https://srg.doc.ic.ac.uk/publications/13-mx-icse.html)
- PROTEOS"单个容错事务"更新所有组件（见问题 2）。[摘要]

### Inferences
- livepatch 的 per-task 一致性是 G（无毛刺）的工业版本，前提（reliable stacktrace ↔ 我们的"守卫能准确判断 held"）与失效方式（force ↔
  去掉守卫）都很好对照。它**不**保证及时（可无限期 transition），这正好衬托我们的 L：在 `Above` 良基与输入停止的前提下，transition 一定结束。
- 原子性：我们没有"一次更新整体原子"的陈述。演算中一次 `O-Upgrade`/替换是 `IDis`+`IIns`，中间状态可被观察（依赖者短暂 Inactive）。
  对外可诚实地说：我们保证"终态等于静态组装"与"中间每个插件看到一致的依赖"，但**不**保证"中间没有服务空窗"。这是一条
  值得列为"刻意不保证"的性质（与 OSGi DS static 一致）。
- "不丢请求"↔ E（事件投递）：Mvedsua 的做法依赖旧版继续服务，即双版本并存；我们的单 provider 设计下，更新期间到达的事件要么排队要么
  在依赖者 Inactive 时丢弃——E 需要明确选哪一种，并说明与 C 的关系。

### Gaps
- PROTEOS、TTST 的原子提交与回滚定义未读原文。
- 未找到任何把"更新期间不丢请求"写成形式定理的工作。

## 问题 5：近年工作（2015–2026）

### Takeaway
近十年 DSU 的新工作偏工程与经验：MVE 结合 DSU（Mvedsua）、内核 livepatch 一致性模型、Rust 热补丁（RUSPATCH 及若干 crate）、
综述（Lounas 2019；Islam 等 2022/23）；新的形式化"大性质"很少，主要是事件/外部行为视角（An 等 2015）与向后兼容（Shen–Bazzi 2015）。

### Cited Findings
- Islam, Prokhorenko, Babar，"Runtime software patching: taxonomy, survey and future directions"，arXiv:2203.12132（2022，v2 2023）：
  七个粒度层级、两种策略、三方实体的概念模型、四种能力；摘要**不**讨论一致性模型、回滚或原子性，只提"避免数据丢失"。[摘要] —
  [arXiv](https://arxiv.org/abs/2203.12132)
- RUSPATCH（Yufei Wu, Baojian Hua，中国科学技术大学）：Rust 应用的漏洞热补丁；发表年份与会议本轮未核实。[仅见 PDF 检索条目] —
  [PDF](https://wyf18.github.io/Files/ruspatch.pdf)
- Rust crate `dynpatch` 声称激活前做 ABI/类型检查、事务式交换与回滚、初始化 panic 时回滚（设计声称，无证明）。—
  [docs.rs](https://docs.rs/crate/dynpatch/latest)
- Mvedsua 2019、livepatch 一致性模型：见问题 4。

### Inferences
- 近年的方向（MVE 分歧检查、事务式交换+回滚）都在补"原子性/回滚/可观察等价"这一块，而非类型安全；这与我们计划中的 Sub（可替换性）
  最相关：Mvedsua 是"运行时测试两个实现观察等价"，我们是"证明观察等价则可互换"。

### Gaps
- eBPF 程序热替换（如 `bpf_link` 原子替换）的一致性保证：本轮未检索到可靠的一手资料，未写入。
- 任务中提到的 "TOSTING"：检索未找到这一名称的 DSU 工作，无法核实，可能是误记。
- 2020 年后对 DSU 的机械化证明：未找到。
- kpatch/kGraft 原始论文与 Seifzadeh 等、Miedes & Muñoz-Escoí 综述本轮未核实，未引用。
