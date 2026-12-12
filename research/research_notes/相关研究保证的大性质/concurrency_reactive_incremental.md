# 相关领域的"大性质":结构化并发/actor/监督、反应式/FRP/signals、增量计算/构建系统、事件投递

范围说明:不重复 `research/concurrency.md` 与 `research/incremental.md` 已写的内容(nursery/Kotlin Job/SE-0304 的机制、OTP 策略表、
Anvil ESR、BSalC 的定义 2.1/3.1、Adapton、React/Solid cleanup 等),只在映射时引用它们。重点是**能用一句话对外行说的保证**,
以及它们在我们的性质清单里是精确、近似还是缺失。

标注约定:**[形式]** = 有机器检查或纸面证明;**[经验]** = 测试/实现层面声称;**[设计]** = 文档写的目标;
**[摘要]** = 本次只看到摘要或二手来源,正文未读;**[未核实]** = 本次没有检索到,来自记忆,不应直接引用。

我们已有的清单(简称):S 安全(用到的都活着、提供者比依赖者活得久、子不逃逸);Lv 活性(输入停后静止并稳定、按秩无死锁);
R 恢复精确;C 合流(终态只依赖插件集合 = 静态组装,含反应);Lo 局部性(只动依赖锥、一次输入后每个 fiber 至多开始一次、失败即缺席);
SL 结构化生命期与责任链。计划中:Sub 可替换性、G 无 glitch、E 事件投递、K 重载保留状态。

---

## 问题 1:结构化并发、actor 与监督给出哪些大性质?

### Takeaway
这一领域最响亮的几条保证——"不会死锁"(Kobayashi/Padovani 的类型系统,**[形式]**)、"没有数据竞争"(Pony,**[形式]**)、
"同一对 actor 之间消息不乱序"(Erlang/Akka,**[设计]**,且明确不可传递)、"至多一次投递"(Akka,**[设计]**)——
里,我们的"按秩无死锁"与 Kobayashi/Padovani 的 level 排序是同一个想法,应当明说;而"每个挂起的交互最终完成"(lock freedom)、
"每对通信者 FIFO"、"没有数据竞争"三条在我们的清单里没有对应陈述。OTP 监督树至今没有找到机械化语义(与 concurrency.md 结论一致)。

### Cited Findings

**死锁自由与锁自由(类型保证)**
- Kobayashi 的类型系统:良类型的 π 演算进程无死锁,并支持类型推断,比此前可推断的系统表达力强得多;已并入分析器 TyPiCal。
  N. Kobayashi, *A New Type System for Deadlock-Free Processes*, CONCUR 2006, LNCS 4137, pp. 233–247, DOI 10.1007/11817949_16。**[形式][摘要]**
  — [Springer](https://link.springer.com/doi/10.1007/11817949_16);[作者 PDF](https://www.kb.ecei.tohoku.ac.jp/~koba/papers/concur2006.pdf)
- Padovani 给线性 π 演算两种细化,使良类型进程分别**无死锁**与**无锁**。两者区别:deadlock freedom 保证"除非整个进程发散,
  通信最终成功";lock freedom 保证"不论是否发散,在调度公平的假设下,每个挂起的通信最终成功";无发散时二者重合。
  L. Padovani, *Deadlock and Lock Freedom in the Linear π-Calculus*, CSL-LICS 2014, DOI 10.1145/2603088.2603116。**[形式][摘要]**
  (LICS 归档页把题目误印为"linear λ-calculus"。)— [PDF](https://iris.unito.it/retrieve/e27ce428-bc36-2581-e053-d805fe0acbaa/lics_2014.pdf);[LICS 归档](https://lics.siglog.org/archive/2014/Padovani-Deadlockandlockfree.html)
- 后续:Padovani 的类型重构算法覆盖交错的二元会话与很大程度上的多方会话(COORDINATION 2015)。**[摘要]** — [HAL](https://hal.archives-ouvertes.fr/hal-01105202)

**数据竞争自由(actor)**
- Pony 的"拒绝能力"(deny capabilities):引用能力描述主体**不能**做什么;给出拒绝性质矩阵,得到 `tag`、`trn` 两种新能力;
  目标是静态的数据竞争自由,性能与最快的不安全系统相当或更好。S. Clebsch, S. Drossopoulou, S. Blessing, A. McNeil,
  *Deny Capabilities for Safe, Fast Actors*, AGERE! 2015, pp. 1–12, DOI 10.1145/2824815.2824816。存在带证明的版本(ponylang.io 的 "fast-cheap-with-proof.pdf")。**[形式][摘要]**
  — [作者 PDF](https://www.doc.ic.ac.uk/~scd/fast-cheap-AGERE.pdf);[SPLASH 2015](https://2015.splashcon.org/details/agere2015/2/Deny-Capabilities-for-Safe-Fast-Actors);[带证明版](https://www.ponylang.io/media/papers/fast-cheap-with-proof.pdf)

**actor 消息投递保证(Akka 文档,[设计])** — [Akka: Message Delivery Reliability](https://doc.akka.io/libraries/akka-core/current/general/message-delivery-reliability.html)
- 一般规则是 **at-most-once**,即"不保证投递",消息可能丢失。
- **每对 actor 的顺序**:"对给定的一对 actor,第一个直接发给第二个的消息不会乱序接收";保证的是入队顺序,优先级邮箱可改变处理顺序。
- **不可传递**:A 发 M1 给 C,再经 B 转发 M2 给 C,C 可能以任意顺序收到;跨主机延迟不同时因果序可被违反。
- **exactly-once** 定义为"恰好对接收者投递一次",是最贵的一类,要接收端状态去重;Akka 一般规则不提供,Reliable Delivery 用确认、重试、去重在其上构造。
- **dead letters** 只是尽力而为,经不可靠网络丢失的消息不会出现在 dead letters 里,不能据此实现可靠投递。

**Erlang 信号顺序([设计],文本只部分看到)**
- ERTS 文档:同一实体向同一目标实体发多个信号时保持顺序;多个发送者发给同一目标时到达顺序不规定;投递延迟"未规定但为正";
  经分布式通道时,通道断开可丢信号。— [ERTS communication(旧版文档)](https://www.erlang.org/docs/21/apps/erts/communication.html);
  规则的确切措辞本次未能取到全文(当前文档站证书错误),只从文档补丁片段("arrive after S2")与引用它的形式化论文推断。
  — [文档补丁](https://build.opensuse.org/projects/home:Ledest:erlang:23/packages/erlang/files/3606-Reference-manual-Improve-documentation-of-signals.patch?expand=0);[Core Erlang 形式化,arXiv 2311.10482](https://arxiv.org/pdf/2311.10482)
- Armstrong 在邮件列表中的非规范说法:信号(消息、link、monitor 等)在进程对之间有序投递,"若出错你会被告知"。— [erlang-questions 2017-11](https://erlang.org/pipermail/erlang-questions/2017-November/094331.html)

**OTP 监督的形式化**
- 本次扩展检索没有找到对 OTP 监督策略(one_for_one / rest_for_one / one_for_all)或重启强度的 Coq/Isabelle 机械化模型;
  找到的是 Core Erlang 的 Coq 大步语义与 Isabelle/HOL 形式化(含并发部分,arXiv 2311.10482)。— [OTP 监督文档](https://www.erlang.org/doc/system/sup_princ.html);[arXiv 2311.10482](https://arxiv.org/pdf/2311.10482)
- OTP 文档:重启强度由 `intensity`、`period` 两个整数定义;`temporary` 子进程即使在 rest_for_one/one_for_all 下也从不重启。— [supervisor 文档](https://www.erlang.org/doc/apps/stdlib/supervisor.html)
- 已有的 McErlang 案例(Castro 等 ENTCS 2011)、Cassar 等 PrePost 2017、Neykova–Yoshida CC 2017 见 concurrency.md §1.3,此处不重复。

### Inferences
- **"按秩无死锁"= Kobayashi/Padovani 的 level 论证。** 这些类型系统给每个通道/义务一个 level,要求等待只沿 level 单调方向发生,
  于是等待图无环。我们的 rank(`Above` 良基、`held` 守卫只让高秩等低秩撤离)是同一结构,只是由运行时状态而非类型强制。
  对外可说:"我们的无死锁论证与 π 演算无死锁类型系统同源,但不需要程序员写类型。"映射:**近似**(机制不同,性质同形)。
- **lock freedom 是我们清单里缺的那一半。** 我们证明的是"输入停后整个系统静止"(全局 quiescence,且对所有调度成立,比 Padovani 的公平性假设更强),
  但没有逐请求的陈述:"每个已发出的服务调用/每个等待中的 fiber 最终得到结果或得知提供者缺席"。在封闭、有界程序下,全局终止
  已经蕴含它(停下时没有挂起的东西),所以写出来是一个推论;但一旦考虑**输入不停**(持续热重载)的情形,
  lock freedom(某个 fiber 的等待不会被无限推迟)就不是推论,需要公平性或"每次输入后的有界步数"。映射:**缺失(封闭情形为平凡推论)**。
- **每对 FIFO 应成为 E(事件投递)的组成部分,且要明说不可传递。** Akka 与 Erlang 都只保证同一发送者到同一接收者的顺序。
  Cordis 若在 E 中只陈述"不丢、不重、不投给已卸载者",就比 actor 系统少了顺序这一维;若陈述"全局顺序",又可能比实现强。
  建议 E 写成:per-(emitter, handler) FIFO + 不丢不重 + 只投给在场者,并附一个反例说明经第三方转发的事件不保证因果序(或证明 Cordis 因单线程调度而保证)。
- **数据竞争自由**:演算的每个 `L-Step` 是原子的,共享状态访问由服务操作封装,所以在模型层面"没有数据竞争"平凡成立;
  这是一个对外很好讲、但内容来自建模选择而非定理的性质。映射:**近似(建模中平凡,实现层另需 D6 的论证)**。
- **位置透明**:Cordis 不涉及分布,**不适用**。
- **"let it crash"的可陈述保证**只有两条:重启次数有界则最终放弃并升级(终止性),以及升级沿监督树向上。concurrency.md 课题 C2 已覆盖;
  这里补充的结论是:领域里**没有**任何系统把"重启后系统状态等于从未崩溃"作为保证——OTP 只是丢弃进程状态。我们的 R(恢复精确)
  在这一点上严格多于监督树文献。

### Gaps
- Kobayashi 与 Padovani 的正文未读,"level"与我们 rank 的对应是基于摘要与对该系列工作的一般了解;具体规则(如 Kobayashi 的 obligation/capability level)需读原文核对。
- Erlang 当前参考手册中信号顺序的原文措辞未能取到(证书错误),只有旧版文档与补丁片段。
- 没有找到 Trio/Kotlin/Swift 对"取消必然完成""清理恰好运行一次"的形式化;这些在文档中都只是**设计**(concurrency.md 已述),本次没有发现新的形式工作。
- Swift 6 的"编译期数据竞争安全"(Sendable、actor 隔离)本次未检索核实,**[未核实]**。

---

## 问题 2:反应式编程 / FRP / signals 给出哪些大性质?

### Takeaway
反应式领域的大性质有四类:**一致性/无 glitch**(拓扑序传播;并发下 REScala 证明/声称可串行化)、**无空间泄漏与时间泄漏**
(Krishnaswami ICFP 2013、Simply RaTT ICFP 2019,**[形式]**)、**因果性**(输出不依赖未来输入,由模态类型保证)、
**按需最少重算**(push-pull)。要注意:"glitch-free"在文献中有两个不同含义——TC39 Signals 提案把它定义为"不做不必要的计算",
而 FRP 文献指"观察不到新旧混合值"。我们计划的 G 应选后者并另立"最少重算"(已部分由 Lo 覆盖)。

### Cited Findings

**glitch freedom 与并发一致性(REScala 系列)**
- Distributed REScala:变化传播不需要中心化的依赖图知识,同时保持 glitch freedom。J. Drechsler, G. Salvaneschi, R. Mogk, M. Mezini,
  *Distributed REScala: An Update Algorithm for Distributed Reactive Programming*, OOPSLA 2014。**[摘要]**
  — [SPLASH 2014](https://2014.splashcon.org/event/oopsla2014-distributed-rescala-an-update-algorithm-for-distributed-reactive-programming);[PDF](https://aaxiyao1823.github.io/assets/pdf/papers/2014_Distributed_REScala_An_Update_Algorithm_for_Distributed_Reactive_Programming.pdf)
- Drechsler 的博士论文:glitch freedom 在单线程本地设定下给出同步语义,在分布式应用中失效;传播必须隔离运行,数据流图分散在多台主机上,
  因此 glitch freedom 与并发控制都需要去中心化算法。**[摘要]** — [论文节选(core.ac.uk)](https://core.ac.uk/download/226765475.pdf)
- *Thread-Safe Reactive Programming*(Drechsler, Mogk, Salvaneschi, Mezini, PACMPL 2(OOPSLA) 107, 2018,已在 incremental.md 核实):
  指出 Distributed REScala 用全局锁保证线程安全,因此无并行;本文目标是并发传播下的线程安全与无 glitch(把一次变化的传播当作事务,可串行化)。
  本次下载的 PDF 无法抽取文本,性质的确切定义与是否有证明**未在本次核实**。— [预印本](https://www.st.informatik.tu-darmstadt.de/preprints/PREPRINT%20Thread-Safe%20Reactive%20Programming%20Camera-Ready.pdf)
- 后续容错工作:Mogk, Drechsler, Salvaneschi, Mezini, *A Fault-Tolerant Programming Model for Distributed Interactive Applications*, OOPSLA 2019。**[摘要]**
  — [节选](https://tuprints.ulb.tu-darmstadt.de/server/api/core/bitstreams/e9c606b8-7d56-4a04-88a5-81f6572a426b/content)

**TC39 Signals 提案(Stage 1,[设计])** — [tc39/proposal-signals](https://github.com/tc39/proposal-signals)
- "Computation is 'glitch'-free, meaning no unnecessary calculations are ever performed."(注意:这里 glitch-free = 不做不必要的计算。)
- "A computed Signal always observes the Signal graph in a consistent state."(这才是 FRP 意义的无 glitch。)
- computed 惰性、按读取拉取;`set()` 时向下标脏(push 通知);无内建 effect,调度交给框架;`Watcher.notify` 同步运行但不能读写 signal。
- 回收是"如果可能"的目标:"若没有活的东西为将来的读取引用它,computed Signal 应当可被垃圾回收";被 watch 的 signal 在其源可达时保持存活。
- `watched`/`unwatched` 钩子在获得第一个/失去最后一个 watcher 时触发。

**push-pull 与按需**
- Elliott 的 push-pull FRP:结合数据驱动与需求驱动,值只在必要时重算,反应近乎即时;动机是纯需求驱动的采样浪费且有延迟。
  C. Elliott, *Push-Pull Functional Reactive Programming*, Haskell Symposium 2009, pp. 25–36, DOI 10.1145/1596638.1596643。参考实现 Hackage `reactive` 包自述"仍有一些 bug"。**[摘要]**
  — [researchr](https://researchr.org/publication/Elliott09/bibtex);[Hackage reactive](https://hackage.haskell.org/package/reactive)

**事件顺序(Elm)**
- Elm 的异步 FRP:默认事件按全局顺序处理,程序员可标记哪些事件处理可以脱离全局顺序,使长计算异步运行而界面保持响应;给出核心异步 FRP 语言的语义。
  E. Czaplicki, S. Chong, *Asynchronous Functional Reactive Programming for GUIs*, PLDI 2013, pp. 411–422, DOI 10.1145/2462156.2462161。**[摘要]**
  — [Harvard DASH](https://dash.harvard.edu/entities/publication/73120378-ccb2-6bd4-e053-0100007fdf3b);[BibTeX](https://bibtex.github.io/PLDI-2013-CzaplickiC.html)

**无空间泄漏、无时间泄漏、因果性([形式])**
- Krishnaswami ICFP 2013(已在 incremental.md 核实):模态类型静态排除时空泄漏。
- Simply RaTT:Fitch 风格模态演算;指出其他模态 FRP 语言中一个时间泄漏来源——在延迟计算里展开不动点——并由类型系统排除;
  操作语义"按构造排除空间泄漏";用 Kripke 逻辑关系证明可靠性。P. Bahr, C. U. Graulund, R. E. Møgelberg, PACMPL 3(ICFP) 2019, DOI 10.1145/3341713。**[形式][摘要]**
  — [ICFP 2019](https://icfp19.sigplan.org/details/icfp-2019-papers/29/Simply-RaTT-A-Fitch-style-Modal-Calculus-for-Reactive-Programming-Without-Space-Leak);[ITU](https://pure.itu.dk/en/publications/simply-ratt-a-fitch-style-modal-calculus-for-reactive-programming/)
- 后续 Rattus(*Modal FRP for All*, JFP)把该方法带进 Haskell。— [JFP PDF](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/9BE20E8D61E9B74811CF3CF97B5D10C7/S0956796822000132a.pdf/modal-frp-for-all-functional-reactive-programming-without-space-leaks-in-haskell.pdf)(年份、卷号本次未核实)

### Inferences
- **G 的两种定义要分开。** (G1) 一致性:任何反应在执行时看到的依赖值都来自同一"版本"(不会新 a 配旧 b)。
  (G2) 最少计算:一次输入后每个节点至多重算一次,且只重算受影响者。我们的 Lo("一次输入后每个 fiber 至多开始一次"、"只动依赖锥")
  已经是 G2 的精确对应;TC39 的 "glitch-free" 指的正是这个。所以 G 应专指 G1,并在对外说明中注明术语的两义。映射:G2 **精确(Lo 已证)**,G1 **计划中**。
- **并发输入下的 glitch freedom = 可串行化。** REScala 线的结论是:单线程下拓扑序传播即得无 glitch;并发下必须把每次输入的传播当作事务,
  要求结果等价于某个串行顺序。我们的 ReachTwice("两个在途输入时 L4 依赖调度")恰好是这个问题的形式:合流说终态与调度无关,
  但**中间**状态是否可串行化是另一回事。建议在 G 中加一条"多个在途输入时,每个反应看到的视图等于输入的某个串行前缀所产生的视图"
  ——这是 REScala 的 serializability 在我们演算中的读法。映射:**缺失**(是 G 的并发版本)。
- **空间泄漏自由 ↔ 恢复精确 + 卸载后不可达。** FRP 的"无空间泄漏"是"旧值不被无限期保留";TC39 的目标是"不被观察的 computed 可回收"。
  Cordis 的对应物有两层:R(共享状态里不留被卸载插件的痕迹)已证;但"卸载后没有任何活的东西引用插件的代码/闭包"(插件代码可被回收,
  类似 JVM 类加载器泄漏问题)不在清单里,也不在演算的模型里(演算不建模闭包与引用)。映射:效应层 **精确(R)**,引用/内存层 **缺失(模型外)**。
- **因果性**(反应只依赖已发生的事件)在我们的小步语义中按构造成立,不需要定理;对外可以一句话说明,但不必形式化。映射:**平凡**。
- **Elm 的"全局顺序 + 显式异步"** 是 E 的一个可借鉴形态:默认所有事件按到达顺序处理,只有显式标注的才可乱序。若 Cordis 的事件派发是单线程的,
  可以把"全局顺序"作为 E 的强版本。

### Gaps
- Thread-Safe RP 正文未能读取(PDF 无法抽取),其性质(glitch freedom、可串行化、是否有 abort/活性保证)的确切定义与证明状态未核实。
- Svelte、SolidJS 的保证本次未检索;incremental.md 已有 Solid 的 cleanup 语义,未见形式化。
- "glitch"一词的最早定义出处(FrTime 之前)未追溯。
- 没有找到 signals(TC39/Solid/Preact)的形式语义论文;不确定是否存在。

---

## 问题 3:增量计算与构建系统给出哪些大性质?

### Takeaway
核心大性质是**从头一致性**("增量结果 = 从零重算的结果",Acar 等 **[形式]**、Salsa **[设计]**、forward build 的 Agda 证明 **[形式]**)、
**最小性**(只重做受影响部分且每个至多一次)、**提前截断**、**代价界**(变化传播的工作量与 trace 稳定性成比例,Acar)、
**密封性/可复现**(Bazel,**[设计]**,文档明说依赖用户配置)。前两条我们已有精确对应(C、Lo);代价界与"无未声明依赖"(hazard freedom)是我们缺的。
Salsa 的源码注释承认 backdating(即提前截断)在 durability 降级和环上的正确性未被证明——这是"提前截断很微妙"的直接证据。

### Cited Findings
- **forward build 正确性(形式)。** Spall, Mitchell, Tobin-Hochstadt 给 forward build(按顺序运行用户命令,而不声明目标与依赖)一个形式正确性定义,
  主结果是 Rattle 的优化(记忆化、投机执行、并行执行)保持该正确性;Fabricate 与 Memoize 也被证明正确;全部在 Agda 中完成;
  形式化过程中发现并修复了 Rattle 的 hazard 计算中的一个小 bug。S. Spall, N. Mitchell, S. Tobin-Hochstadt, *Forward Build Systems, Formally*, CPP 2022, DOI 10.1145/3497775.3503687。**[形式][摘要]**
  — [arXiv 2202.05328](https://arxiv.org/abs/2202.05328);[CPP 2022](https://popl22.sigplan.org/details/CPP-2022-papers/14/Forward-build-systems-formally)
- 前作 *Build Scripts with Perfect Dependencies*(Spall, Mitchell, Tobin-Hochstadt;arXiv 2007.12737)提出 Rattle。会议出处(据记忆为 OOPSLA 2020)**[未核实]**。— [arXiv](https://arxiv.org/pdf/2007.12737)
- **自调整计算。** Acar 的博士论文提出 trace stability 分析:用它判断变化传播的有效性,并证明若干应用的复杂度在专用算法最佳界的期望常数因子之内(CMU-CS-05-129, 2005)。
  **[摘要]** — [CMU 论文](https://www.csd.cmu.edu/sites/default/files/phd-thesis/CMU-CS-05-129.pdf)
- Hammer、Neis、Chen、Acar 描述:可修改值改变时,trace 经变化传播自动编辑,结果总与完全重算一致。**[摘要]**(具体论文本次未核实标题)
- Acar, Blume, Donham, *A Consistent Semantics of Self-Adjusting Computation*, JFP 23, 2013:给出语义并证明其正确且一致(Twelf)。已在 incremental.md 核实。— [JFP PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/441A28C813BDA23B57F1ED2BB1A7E36E/S0956796813000099a.pdf/a-consistent-semantics-of-self-adjusting-computation.pdf)
- 二手说法:变化传播的耗时取决于计算 trace 对输入变化的稳定程度。— [arXiv 1108.3265](https://www.arxiv.org/pdf/1108.3265)
- **Salsa(rust-analyzer、rustc 查询系统)。** rustc 开发指南:Salsa 的目标是以"sound"的方式重用过去的计算,"得到与从头计算相同的结果"。**[设计]**
  — [rustc-dev-guide: Salsa](https://rustc-dev-guide.rust-lang.org/queries/salsa.html)
- Salsa 的 backdating:重算结果不变时阻止失效传播到依赖者(即提前截断);条件是新的 durability ≥ 旧的,且值相等。— [backdate.rs](https://docs.rs/crate/salsa/0.27.0/source/src/function/backdate.rs)
- Salsa 测试 `durable_to_less_durable` 的注释:输入值不变但 durability 降低时,依赖查询可能被保留,"不注意到它不再是高 durability",之后对该输入的修改会产生错误结果;
  backdate.rs 中的 TODO 承认"写一个测试说明参与环的查询做 backdating 不安全"。**[经验/源码]** — [durability 测试](https://docs.rs/crate/salsa/latest/source/tests/durability.rs);[backdate.rs](https://docs.rs/crate/salsa/0.27.0/source/src/function/backdate.rs)
  (该问题是否已修复,本次未核实。)
- **Bazel 密封性([设计])。** "a hermetic build system always returns the same output" 给定相同输入,手段是把构建与宿主隔离;好处是可复现。
  但文档措辞是"try to ensure the sameness of inputs",并列出常见的非密封来源(时间戳/构建 ID 写进输出、系统二进制、写源码树等)和排查步骤,
  说明这是依赖配置的目标而非自动保证。— [Bazel: Hermeticity](https://bazel.build/basics/hermeticity)
- BSalC 的正确性/最小性/提前截断/云构建,见 incremental.md §1.7,不重复。

### Inferences
- **从头一致性 = C(合流 = 静态组装)。** 我们的陈述"任意动态执行的终态 = 只按顺序插入幸存插件的静态组装"与 Acar/Salsa/Spall 的
  "增量 = 从头"同构;差别是我们比较的是**不同调度与输入历史**,他们比较的是**增量与重算**。对外一句话可以直接借用:"热重载多少次、按什么顺序,
  结果都和一次性干净启动一样。"映射:**精确(陈述形状)**。
- **forward build 与 Cordis 的结构最像。** Rattle 没有声明的依赖,依赖在运行中发现;它的正确性定义是"优化后的执行 ≃ 顺序执行脚本",
  hazard(读写竞争、读了之后被写)是违反正确性的唯一来源。Cordis 也有"投机"(在途 `L-Step` 在 target 变后落地)与并行(交错)。
  可借鉴的大性质:**hazard freedom = 插件只通过声明的依赖与他人交互**("没有未声明的依赖")。我们的 S("用到的都活着")蕴含被用到的提供者存在,
  但没有陈述"插件不会观察到未声明的提供者的效应"。若演算的服务访问按构造只经声明的键,这是平凡的,值得写成一句对外保证。映射:**近似/平凡(待核对演算)**。
- **最小性 = Lo。** BSalC 定义 2.1 的两半——"每个任务至多执行一次"与"只执行传递依赖于已改变输入的任务"——分别对应 Lo 的
  "每个 fiber 至多开始一次"与"只动依赖锥"。映射:**精确**(注意 incremental.md 写时认为"无对应定理",现已由 Lo 补上)。
- **代价界是缺失项。** Acar 的保证不只是"结果对",还有"工作量与变化大小成比例"(trace stability)。Lo 给出"只动依赖锥",但没有"一次输入后
  生命周期步数 ≤ Σ_{锥中 fiber}(2·程序长度 + 子 fiber 数 …)"这样的显式界。终止证明里的度量 μ 已经有这个形状,把它限制到锥上即可得到一条
  "重载代价只与受影响部分成比例"的定理。映射:**缺失(可由现有度量推出)**。
- **提前截断是有意缺失。** Salsa 的 durability/环问题印证 incremental.md 的判断:截断在可变/分层状态上难以做对。我们不做截断且有理由(共享可变状态),
  对外可以把它写成设计选择。映射:**缺失(有意)**。
- **确定性/可复现。** Bazel 的"同输入同输出"对应 C 的"终态只依赖插件集合"。差别:Bazel 靠沙箱隔离"未声明输入",我们靠演算的封闭性;
  我们的版本是**定理**而 Bazel 是**目标**。映射:**精确(在模型内)**。

### Gaps
- Jane Street Incremental 的文档保证(stabilize 后所有被观察节点与从头计算一致、截断用 `phys_equal` 等)本次未检索,**[未核实]**。
- Nix 的可复现性/纯函数式部署(Dolstra 博士论文 2006)未检索,**[未核实]**。
- Hammer–Neis–Chen–Acar 那篇论文的标题与出处未核实(可能是 PLDI 2011 的 "Self-adjusting stack machines" 或 Hammer 等的其他工作)。
- Shake 的正确性是否有形式证明:BSalC 给出模型与 QuickCheck 级检验,未见机械化证明(据 incremental.md 已读的 BSalC 正文;本次未再核实)。

---

## 问题 4:事件系统 / pub-sub 的投递保证有哪些标准定义?

### Takeaway
标准三分法是 **at-most-once / at-least-once / exactly-once**(Akka 文档给出操作化定义;exactly-once 需要接收端去重状态)。
顺序保证分 **per-pair FIFO**(Erlang/Akka 提供)、**因果序**、**全序**,actor 系统普遍只提供 per-pair 且明确不可传递。
pub/sub 的形式框架(Baldoni 等)用 **completeness(完整性)** 与 **minimality(最小性)** 刻画"订阅者收到所有、且只收到匹配的通知"。
我们计划的 E(不丢、不重、不投给已卸载者)对应 exactly-once + 只投给在场订阅者 + minimality,但缺少顺序这一维。

### Cited Findings
- Akka 的定义:at-most-once = 不保证投递;exactly-once = "exactly one delivery is made to the recipient",需要接收端状态过滤重复,最贵;
  可靠投递靠确认、重试、去重在 at-most-once 之上构造;每对 actor 不乱序,不可传递。— [Akka](https://doc.akka.io/libraries/akka-core/current/general/message-delivery-reliability.html)
- Erlang:同一发送者到同一接收者的信号保序;多发送者到同一接收者的到达顺序不规定;分布通道断开可丢信号。— 见问题 1 的出处。
- Baldoni, Beraldi, Tucci Piergiovanni, Virgillito, *On the Modelling of Publish/Subscribe Communication Systems*, Concurrency and Computation: Practice and Experience 17(12): 1471–1495, 2005, DOI 10.1002/cpe.879:
  给出 pub/sub 上分布式计算的形式框架,定义一个解析度量——系统保证投递给订阅者的通知百分比——并用模拟验证。**[摘要]**
  — [dblp](https://dblp.uni-trier.de/rec/journals/concurrency/BaldoniBPV05.html);[researchr](https://researchr.org/publication/BaldoniBPV05)
- 同组 WORDS 2003 *Modeling Publish/Subscribe Communication Systems: Towards a Formal Approach*:提出 pub/sub 计算模型与 **completeness**、**minimality** 等性质。**[摘要]**
  — [dblp](https://dblp.uni-trier.de/rec/conf/words/BaldoniCPV03.html)

### Inferences
- **E 的建议拆分(每条一句话):**
  1. *无丢失(completeness)*:事件发出时已订阅且直到处理时仍在场的每个处理者,恰好收到一次。
  2. *无重复*:任何处理者对同一事件至多处理一次(与 1 合起来是 exactly-once)。
  3. *无幽灵投递(minimality 的生命期版本)*:不投给已卸载(或发出时尚未订阅)的处理者。Baldoni 的 minimality 原意是"不投给不匹配的订阅",
     我们需要的是时间维度上的版本:订阅区间 = 插件安装区间,这与 SL(结构化生命期)直接相连——订阅是 `acc` 中的一项,卸载时撤销。
  4. *per-pair FIFO*:同一发出者的两个事件按发出顺序到达同一处理者。
  5. *订阅区间的边界语义*:发出时刻在订阅区间内但处理时已卸载——属于"丢失"还是"正确地不投"?pub/sub 文献把订阅与发布的并发称为
     "订阅传播延迟"问题(Baldoni 的百分比度量正是量化它)。Cordis 需要明确选择,建议:以**处理时**在场为准,并证明卸载时在途事件被丢弃而不是投给已撤销的处理者。
- **exactly-once 在单进程演算中是可证的**,在分布式中不可能无条件实现(需要去重状态)。因为 Cordis 是单进程,E 可以是强保证;对外说明时要
  避免与分布式消息系统的"exactly-once"宣传混淆。
- **与重载(K)的交互**:插件重载期间发给它的事件——丢弃、缓冲、还是投给新实例?actor 文献的 dead letters 是"尽力而为";
  Erlang 的热代码替换保持进程身份与邮箱(**[未核实]**,来自记忆)。若 K(重载保留状态)要成立,E 需要一条"重载期间的事件要么全部投给新实例,要么都被显式丢弃"。

### Gaps
- 可靠广播的经典形式定义(Hadzilacos & Toueg 1994 的 validity/agreement/integrity;Cachin、Guerraoui、Rodrigues 2011 教科书的 perfect links:reliable delivery、no duplication、no creation)本次未检索,
  **[未核实]**,但它们正是"不丢、不重、不凭空产生"三条的标准名字,值得补检后引用。
- Eugster 等 *The Many Faces of Publish/Subscribe*(ACM CSUR 2003)与 Mühl、Fiege、Pietzuch *Distributed Event-Based Systems*(2006)中的 pub/sub 安全/活性定义本次未检索,**[未核实]**。
- Baldoni 等的 completeness/minimality 的精确定义只见摘要。

---

## 问题 5(汇总):大性质目录与对我们清单的映射

### Takeaway
在本次覆盖的领域中,**我们清单缺失的大性质**按价值排序:(1) 多个在途输入下的**可串行化视图**(REScala);(2) 重载**代价界**(Acar trace stability 的类比,可由现有度量推出);
(3) 事件投递的 **per-pair 顺序**及订阅区间边界语义;(4) 逐请求的 **lock freedom**(输入不停时才非平凡);(5) **无未声明依赖**(forward build 的 hazard freedom);
(6) 卸载后**不可达/可回收**(模型外)。已有项中,C、Lo、R、按秩无死锁分别与"从头一致性""最小性""(无对应,严格更强)""level 类型系统"精确或近似对应。

### Cited Findings
目录(一句话陈述 | 谁证明或声称 | 名称 | 假设 | 映射)。出处见问题 1–4 的条目。

| # | 一句话陈述 | 系统/论文(性质类别) | 形式名 | 主要假设 | 对我们的映射 |
|---|---|---|---|---|---|
| 1 | 良类型的程序不会死锁 | Kobayashi CONCUR 2006;Padovani LICS 2014 [形式] | deadlock freedom | 类型良好;level 排序 | 按秩无死锁:**近似**(运行时守卫代替类型) |
| 2 | 每个挂起的通信最终完成 | Padovani LICS 2014 [形式] | lock freedom | 调度公平 | **缺失**;封闭有界情形为 Lv 的推论 |
| 3 | 没有数据竞争 | Pony(Clebsch 等 AGERE 2015)[形式] | data-race freedom | 引用能力类型 | **近似**:原子步使其在模型内平凡 |
| 4 | 同一对 actor 间消息不乱序 | Erlang、Akka [设计] | per-pair FIFO | 无网络分区(Erlang 分布时可丢) | **缺失**,建议并入 E |
| 5 | 消息至多投递一次 / 恰好一次 | Akka [设计] | at-most-once / exactly-once | exactly-once 需接收端去重 | E 计划中(单进程可证强版本) |
| 6 | 重启次数有界,超限则升级 | Erlang/OTP [设计];McErlang 案例 [模型检测] | restart intensity / escalation | 时间窗口 | concurrency.md C2;**近似**(按次数) |
| 7 | 崩溃后状态等于从未运行 | 无系统声称 | — | — | R:**我们独有** |
| 8 | 反应看不到新旧混合值 | FrTime、REScala [设计/算法];TC39 [设计] | glitch freedom(一致性) | 拓扑序传播;无环 | G 计划中 |
| 9 | 并发更新等价于某个串行顺序 | Thread-Safe RP(OOPSLA 2018)[声称,证明状态未核实] | serializability of propagations | 事务化传播 | **缺失**(ReachTwice 是其反面现象) |
| 10 | 一次变化每个节点至多重算一次、只重算受影响者 | BSalC 定义 2.1;TC39 称之为 "glitch-free" [设计] | minimality | 无环 | Lo:**精确** |
| 11 | 旧值不会被无限保留 | Krishnaswami 2013;Simply RaTT 2019 [形式] | space-leak freedom | 模态类型 | 效应层 R **精确**;引用层 **缺失(模型外)** |
| 12 | 输出不依赖未来输入 | 模态 FRP [形式] | causality | — | **平凡**(小步语义按构造) |
| 13 | 不被观察的计算可被回收 | TC39 Signals [设计,"if possible"] | GC of unobserved computeds | — | **缺失(模型外)** |
| 14 | 增量结果与从头重算相同 | Acar 等 JFP 2013 [形式];Salsa [设计];Spall 等 CPP 2022 [形式] | from-scratch consistency | 无未追踪副作用;无环 | C:**精确**(比较对象不同) |
| 15 | 更新工作量与变化大小成比例 | Acar 论文 2005(trace stability)[纸面] | complexity bound / stability | 稳定的 trace | **缺失**(可由 μ 限制到锥上推出) |
| 16 | 结果不变时不重建下游 | Shake、Bazel、Salsa backdating [实现;Salsa 自承环/durability 未证] | early cutoff | 值相等可判定;不可变输出 | **缺失(有意)** |
| 17 | 同样输入总得同样输出 | Bazel [设计,依赖配置] | hermeticity / reproducibility | 沙箱、固定工具链 | C:**精确(模型内定理)** |
| 18 | 优化(记忆化、投机、并行)不改变结果 | Spall 等 CPP 2022(Rattle)[形式] | correctness w.r.t. sequential execution;hazard freedom | 无 hazard | C 覆盖"投机"(落地步);"无未声明依赖" **近似/待核对** |
| 19 | 订阅者收到所有匹配通知,且只收到匹配的 | Baldoni 等 2003/2005 [形式框架,摘要] | completeness, minimality | 订阅传播延迟 | E 计划中;需补"订阅区间 = 安装区间" |
| 20 | 默认事件按全局顺序处理,显式标注者除外 | Elm(Czaplicki & Chong PLDI 2013)[语义] | 全局事件顺序 | — | E 的强版本候选 |

### Inferences
- **对外"一句话"版本的建议措辞**(只用我们已证的):不会死锁(1);热重载多少次结果都与干净启动相同(14/17);改一个插件只动依赖它的那些,而且每个最多重启一次(10);
  卸载后不留痕迹(7,领域里无人声称);提供者总比用它的插件活得久(SL,结构化并发只保证树形,我们是 DAG)。
- **最值得新增的两条定理**:多输入在途时的可串行化视图(9),以及限制到依赖锥上的代价界(15)。前者把 ReachTwice 的负面观察变成正面陈述("中间视图仍可串行化,只有终态之外的瞬态依赖调度");
  后者把 Lo 从"动哪些"升级为"动多少",与 Acar 的保证同形。
- **术语风险**:"glitch-free"(TC39 = 最少计算;FRP = 一致性)、"exactly-once"(单进程可证;分布式需去重)、"minimality"(BSalC = 最少重算;Baldoni = 不投不匹配者)
  三个词在不同社区意义不同,我们的文档使用时应注明取哪一义。

### Gaps
- 表中 [摘要] 标注的条目,正文均未读;尤其是 #9 的证明状态与 #19 的精确定义。
- 未覆盖:Swift 6 数据竞争安全、Jane Street Incremental、Nix、可靠广播教科书定义、Eugster 综述——均在上文各节 Gaps 中列出,需补检后才能引用。
