# 组件模型、插件系统与模块系统保证的"大性质"

2026-12-12。范围:(a) 带动态重配置的组件模型,(b) 插件/扩展系统,(c) 编程语言的模块系统,以及包管理的依赖求解。
目的:列出能用一句话对非专家讲清的保证,标明出处与证据强度(**形式证明 / 经验 / 设计目标**),并对照我们的清单:
S = safety(用到的都活着,provider 比依赖者活得长);L = liveness(输入停止后收敛并稳定);R = recovery exactness
(卸载后服务状态 ≃ 从未安装);C = confluence(终态只取决于插件集合,等于静态组装);Loc = locality(一次变化只动依赖锥,失败即缺席);
计划中:Sub = substitutability,G = glitch freedom,E = event delivery,K = 跨重载保持状态。

不重复 components-dsu.md(KM quiescence、tranquility、版本一致性、OSGi DS、Fractal/BGP13、Mefresa、Aeolus、Concerto、DSU、Erlang、Nix)
与 extension-points.md(Eclipse/VS Code/IntelliJ 的撤回责任、顺序、CRDT)已有的内容,只补"它们保证什么"以及我们清单里没有的。
标注:**[摘要]** = 只读到摘要或检索摘要;**[二手]** = 只见二手材料;**[未核实]** = 书目信息未能核实。

## 问题 1:动态重配置的组件模型保证什么

### Takeaway
这一脉的头条保证几乎都是**"重配置保持一致性"**(结构良构、架构不变式、事务一致、版本一致),外加 **"不打扰无关部分"**;
证据从设计目标到 Coq 证明都有。两条我们清单里没有的:**重配置的原子性/ACID**(Léger 等)和**通信完整性**(组件只沿声明的连接通信,ArchJava)。
没有一篇陈述"任意调度终态唯一"(与 components-dsu.md 问题 4 的结论一致)。

### Cited Findings
- **Kramer–Magee 的两条目标**:变化规则在配置层陈述、不涉及应用状态;变化施加后系统保持一致,并且"不打扰运行系统中未受影响的部分"。
  证据:设计目标 + Conic 中的实现(经验)。— [TSE 16(11) 1990 书目与摘要](https://typeset.io/papers/the-evolving-philosophers-problem-dynamic-change-management-4pe2im5nsj) **[摘要]**
  - 未找到原文中"quiescence 可在有限时间内达到"的陈述,不要引用这一说法。— 同上检索,未命中
- **Tranquility** 的出发点是 quiescence"打扰太大";目标是更低扰动的安全更新条件(设计目标 + 实验)。— [Vandewoude 等, TSE 33(12) 2007 记录](https://vufind-test.katalog.k.utb.cz/SummonRecord/FETCH-LOGICAL-c511t-a8591a11b6beb1ac5a6579c1105f68d54dd3b0b202cdb301d4306a0680b774893) **[摘要]**
- **Fractal 的事务式重配置**(Léger、Ledoux、Coupaye):ARM 2007 工作坊版"从重配置的 ACID 性质出发",用**完整性约束**定义系统一致性,
  运行时由事务强制;避免重配置操作之间的冲突(隔离);失败时有恢复机制。会议版:CBSE 2010, LNCS 6092, doi:10.1007/978-3-642-13238-4_5,
  处理错误恢复与分布式、并发重配置。证据:设计 + 实现(非机械化证明)。— [CBSE 2010 书目](https://bibtex.github.io/CBSE-2010-LegerLC.html);[HAL ARM 2007 版](https://hal-univ-tlse3.archives-ouvertes.fr/INRIA/hal-00468476v1) **[摘要]**
- **ArchJava 的通信完整性**(Aldrich、Chambers、Notkin, ICSE 2002, pp. 187–197):"实现中的每个组件只能与架构中和它相连的组件直接通信";
  由类型系统强制(形式:类型系统 + 健全性论证)。早期版本只覆盖组件间调用,不覆盖经共享数据的通信;Aldrich 2003 博士论文给出面向对象系统中
  通信完整性的第一个精确定义。ECOOP 2002 "Architectural Reasoning in ArchJava" 用 12,000 行的 Taprats 做动态架构案例(经验)。—
  [ICSE 2002 PDF](https://userweb.cs.txstate.edu/~rp31/papersSA/archJava_icse02.pdf);[ECOOP 2002 PDF](https://khoury.northeastern.edu/home/lieber/com3205/f02/resources/ecoop02-archjava.pdf);[Aldrich 论文](https://digital.lib.washington.edu/researchworks/items/bf8f09e5-cc18-42d1-9b1c-4e949319a21f) **[摘要]**
- **DR-BIP**(El Ballouli、Bensalem、Bozga、Sifakis):由"架构 motif"(一组组件实例 + 协调规则)组成;覆盖三种动态性(交互变化、架构重配置、组件迁移);
  **外生**(exogenous),行为与架构严格分离。FACS 2018;期刊版 STTT 23:701–719, 2021。保证以设计原则为主;我未读到关于重配置的定理。—
  [Verimag FACS 2018 PDF](https://verimag.univ-grenoble-alpes.fr/PEOPLE/Joseph.Sifakis/papers_pdfs/facs18.pdf);[HAL](https://hal.archives-ouvertes.fr/hal-01888550) **[摘要]**
- **Reo**(Arbab, MSCS 14(3):329–366, 2004):外生协调;复杂连接器由更简单的连接器**组合地**构造,五种基本通道即可表达一类协调模式(组合性是形式语义的性质)。—
  [Cambridge](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/reo-a-channelbased-coordination-model-for-component-composition/7EDB5FDF8CB5D3C2E5D11011B3391722) **[摘要]**
- **Darwin**(Magee、Kramer, SIGSOFT FSE 1996, pp. 3–14):懒实例化与直接动态实例化两种动态结构,在 π 演算中给出操作语义并讨论推理。
  DOI 两处记录不一致(10.1145/250707.239104 vs 10.1145/239098.239104)。— [researchr](https://researchr.org/publication/MageeK96/bibtex);[typeset](https://typeset.io/pdf/dynamic-structure-in-software-architectures-vznkcz7puh.pdf) **[摘要]**
- **B 方法中的重配置验证**(FEMTO-ST 一脉,Kouchnarenko、Lanoix 等):先证层次化 B 模型的一致性(证明),再用有界模型检测验证 LTL 表达的重配置行为;
  "组件替换"一文提出**可替换性约束**,保证重配置中替换组件时保持封装。— [HAL hal-00642348](https://hal.archives-ouvertes.fr/hal-00642348);[arXiv 1404.0848](https://arxiv.org/pdf/1404.0848) **[摘要]**(作者与会议未逐一核实)
- **Madeus**(Chardet、Coullon、Pertin、Pérez 2018):组件生命周期用 Petri 网结构描述,可表达组件间依赖,形式化了操作语义,用于 OpenStack 部署,
  报告部署时间最多缩短 71%(经验);Coullon、Jard、Lime, IFM 2019, pp. 120–137, doi:10.1007/978-3-030-34968-4_7 做集成模型检测。**未找到 Madeus 或 Concerto 的 Coq 验证**。—
  [HAL Madeus](https://hal.archives-ouvertes.fr/hal-01858150);[IFM 2019 书目](https://bibtex.github.io/IFM-2019-CoullonJL.html) **[摘要]**
- **Bradbury、Cordy、Dingel、Wermelinger**(WOSS 2004, pp. 28–33, doi:10.1145/1075405.1075411)综述 14 种动态架构的形式规格方法(图、进程代数、逻辑等),
  按能否规格化自管理系统、表达力、可扩展性评估。— [ORO](https://oro.open.ac.uk/23229)
- 任务提到的 "Mezghani" 的重配置形式化:**检索未找到**,不引用。

### Inferences
- 文献中重配置的大性质可归为五类:(1) **一致性保持**(Mefresa、BGP13、B 方法、Léger 的完整性约束)→ 我们的 WF 保持与 S,**近似**;
  (2) **低扰动/不打扰无关部分**(KM、tranquility)→ Loc,**近似**(我们是"只动依赖锥",KM 是"被动化集合");
  (3) **原子性/ACID**(Léger)→ **缺失**:我们对单个 fiber 的失败有 R(回滚该 fiber),但没有"一批变化(装 A、卸 B、换 C)要么全生效要么全不生效"的陈述;
  C 让中间态无关紧要地收敛,但中间态对外可见。可写成"批量输入的外部可观察原子性":在 quiet 点之间宿主看不到半完成的批次——这需要一个观察的定义,与 G 相关;
  (4) **通信完整性**(ArchJava)→ **近似/未陈述**:若演算的 `L-Step` 只能作用于 `d(c)` 中声明的键(经 ω 解析),完整性按构造成立,但没有作为定理陈述;
  一句话版本:"插件只能碰它声明依赖的服务"。
  (5) **组合性**(Reo、BIP 的外生协调)→ 我们的 C/`static_assembly` 是组合的一种,但 Reo 的组合性指"连接器的语义由部件语义组合得出",我们没有对应的指称语义。
- 可替换性约束(Kouchnarenko/Lanoix)是"替换前后保持封装"的结构条件,比我们计划的 Sub(观察等价)弱且是语法的;可作为 Sub 的文献锚点之一。

### Gaps
- KM90、tranquility、Léger CBSE 2010 原文均未读到,ACID 中"I"与"D"在 Fractal 中的具体含义(持久化?)未确认。
- DR-BIP 是否证明了"重配置保持某不变式"的定理,未查到。
- BIP 的 "correctness by construction"(交互组合保持死锁自由等)本次未检索核实,不写入。

## 问题 2:插件/扩展系统保证什么

### Takeaway
工业插件系统的头条保证是**隔离**(扩展崩溃不拖垮宿主)、**最小权限/特权分离**(Chrome)、**懒激活**(启动不被插件拖慢)、**解析一致性**(OSGi class space consistency)
和**不卸被使用者**(Linux 模块引用计数)。这些多是设计目标或经验,只有 Chrome 扩展模型的设计有安全论文支撑。
其中**最小权限/能力约束**、**资源隔离(一个插件不能饿死别人)**、**懒激活**在我们的清单里没有。Chrome MV3 的 service worker 还提供了 E 与 K 的**反面例子**。

### Cited Findings
- **Chrome 扩展系统**(Barth、Felt、Saxena、Boodman, NDSS 2010;UCB/EECS-2009-185):以**最小权限、特权分离、强隔离**为原则,目标是限制攻击者利用扩展漏洞后能做的事;
  对 25 个流行 Firefox 扩展的研究显示 88% 只需要部分特权,76% 使用了不必要的强大 API(经验)。此设计成为 Chrome 扩展系统的基础。—
  [NDSS 2010](https://www.ndss-symposium.org/ndss2010/protecting-browsers-extension-vulnerabilities/);[Berkeley TR](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2009/EECS-2009-185.html) **[摘要]**
  - 三层结构(content script / extension core / native binary),content script 与 core 只经消息传递,扩展之间按 origin 隔离,core 与 native 在不同 OS 进程。— [UCSD 课程笔记](https://cseweb.ucsd.edu/~dstefan/cse291-fall16/notes/chrome-extension-system/) **[二手]**
- **Chrome MV3 service worker**:空闲 30 秒被终止;**全局变量在终止时丢失**,应存入 `chrome.storage`;监听器必须在脚本顶层同步注册,
  否则 worker 因事件被唤醒时监听器还没挂上,**事件被丢弃**。— [Chrome 迁移指南](https://developer.chrome.com/docs/extensions/develop/migrate/to-service-workers.md.txt);[生命周期](https://developer.chrome.com/docs/extensions/develop/concepts/service-workers/lifecycle)
- **VS Code 扩展宿主**:扩展在独立的扩展宿主进程中运行,"分开的进程提供良好的隔离边界,帮助 VS Code 保持核心编辑器稳定";激活由 activation event 懒触发,
  旧文档说行为不良的扩展"不能影响 VS Code,尤其是启动时间"。隔离是宿主与编辑器之间,**不在扩展之间**(社区 wiki)。— [Extension Host](https://code.visualstudio.com/api/advanced-topics/extension-host);[Activation Events](https://code.visualstudio.com/api/references/activation-events);[旧版"Our Approach"](https://vscode-docs1.readthedocs.io/en/stable/extensions/our-approach/)
  - 反例:扩展宿主崩溃循环、看门狗杀掉无响应宿主等问题报告(经验,社区)。— [vscode#80165](https://github.com/microsoft/vscode/issues/80165)
- **OSGi class space consistency**:每个 capability 可用 `uses` 指令声明它用到的包;解析器**必须保证解析不违反类空间一致性**(规范要求)。Resolver Service 要实现标准命名空间语义。
  违反只会在同一包有多个提供者时出现(Harrop 2008)。Felix 的解析器在可选资源找不到一致类空间时整体失败(FELIX-4182)。—
  [OSGi Core 8 Resource API](https://docs.osgi.org/specification/osgi.core/8.0.0/framework.resource.html);[Resolver Service](https://docs.osgi.org/specification/osgi.core/8.0.0/service.resolver.html);[Spring 博客](https://spring.io/blog/2008/11/22/diagnosing-osgi-uses-conflicts);[FELIX-4182](https://issues-test.apache.org/jira/browse/FELIX-4182)
- **OSGi Event Admin**:`postEvent` 是"异步、有序的投递,事件按本方法收到的次序投递";`sendEvent` 同步。Felix 实现文档:不同线程发出的事件并行投递(跨线程无序)。
  较新的 Typed Event 规范明说异步发布返回时不保证任何监听者已被通知。— [EventAdmin Javadoc 8.1](https://docs.osgi.org/javadoc/osgi.cmpn/8.1.0/org/osgi/service/event/EventAdmin.html);[Felix Event Admin](https://felix.apache.org/documentation/subprojects/apache-felix-event-admin.html);[Typed Event 157](https://docs.osgi.org/specification/osgi.cmpn/8.1.0/service.typedevent.html)
- **Linux 内核模块**:`try_module_get()`/`module_put()` 的使用计数保护模块不被移除;模块的导出符号被别的模块使用时也不能移除。`try_module_get` 本身与卸载存在竞争,调用者需持有有效引用并加锁(邮件列表讨论)。—
  [Kernel hacking guide](https://www.kernel.org/doc./htmldocs/kernel-hacking/routines-module-use-counters.html);[LKML 讨论](https://lkml.iu.edu/hypermail/linux/kernel/2107.3/03622.html)

### Inferences
- **隔离/崩溃遏制**(VS Code、Chrome)→ 我们的 Loc 中"失败即缺席"是**近似**:我们保证一个 fiber 的 `Fail` 只回滚它自己并让依赖它的退场,不污染别人;
  但 VS Code/Chrome 的隔离还覆盖**不终止、资源耗尽、崩溃**,我们的 L 以启动程序终止为前提(需核对 `termination` 的假设;后改为 `TermWF.v` 的 `termination_wf`),一个死循环插件在演算里会阻塞收敛吗?
  这是**缺失**的大性质:"一个不终止的插件不妨碍其他插件稳定"(资源/时间隔离)。
- **最小权限/特权分离**(Chrome)→ **缺失**。演算没有权限概念;最接近的是通信完整性(问题 1)。一句话:"插件只拿到它声明需要的能力"。
- **懒激活**(VS Code、Eclipse)→ **缺失**(extension-points.md 课题 3 已提)。大性质版本:"懒激活与急切激活在被观察的结果上不可区分"——这是 C 的一个推广(激活时机无关),值得作为陈述。
- **class space consistency**(OSGi)→ 与我们的"每个键至多一个提供者"(`O-Insert` 前提)**近似**:OSGi 允许多提供者,再由 `uses` 约束保证每个 bundle 看到的包是一致的一个;
  我们干脆禁止多提供者,一致性平凡成立。可陈述为"所有依赖者对同一个键看到同一个提供者"。
- **Linux 模块计数**、Emacs 拒绝卸被 require 的库 → S(provider 比依赖者活得长)**精确**对应;Linux 的竞争问题说明工业实现里这条性质常因竞态失守,而我们是证出来的。
- **E(事件投递)的参照物**:OSGi `postEvent` 给"单发送者内有序",不保证跨线程次序,也不讨论发给已注销处理器;Chrome MV3 是"重载/唤醒时丢事件"的真实例子。
  我们计划的 E(不丢、不重、不发给已卸载插件)比两者都强;Chrome 的例子说明 E 与 K 在"插件被宿主为省资源而卸载后再唤醒"时最容易被破坏,可当作动机。
- **K(跨重载保持状态)**:Chrome 的做法是把状态推给宿主的持久存储(`chrome.storage`),与 components-dsu.md C2 "把持久部分显式分出来"的建议同形。

### Gaps
- 未找到 OSGi 或 VS Code 扩展激活的形式模型给出定理(Blech 的 OSGi 形式化见 components-dsu.md,无大性质)。
- Chrome 扩展权限模型是否有形式验证(例如对 manifest 权限的模型检测)本次未检索。
- 未核对 Firefox WebExtensions 或 Wasm 插件宿主(Extism 等)的保证。

## 问题 3:模块系统保证什么

### Takeaway
模块系统的大性质是成熟的形式理论:**表示独立性/抽象**(换一种内部实现,客户看不出)、**全抽象与稳健性质保持**(编译/链接不破坏源级抽象)、
**类型安全链接**(链接时检查保证拼起来的程序不出错)、**组合式编译正确性**(分别编译再链接 = 整体正确)、**一致性/coherence**(一个类型一个实例,加新库不改变旧代码含义)、
**shared-nothing 组件**(Wasm)。其中表示独立性与全抽象是我们 Sub 的直接先例;**coherence 的"加库不破坏下游"**与 Loc/单调性对应;**稳健安全(对抗恶意插件)**我们完全没有。

### Cited Findings
- **表示独立性**:Mitchell, "Representation Independence and Data Abstraction", POPL 1986, pp. 263–276。后续文献把表示独立性/关系参数性当作数据抽象封装的形式刻画。—
  [POPL 1986 书目](https://bibtex.github.io/POPL-1986-Mitchell.html) **[书目;内容依据二手]**
- **全抽象作为保护的标准**:Abadi, "Protection in Programming-Language Translations", ICALP 1998, LNCS 1443, pp. 868–883:以全抽象为判据检查保护抽象的实现,例子是 Java 类到字节码、π 演算私有通道到密码学实现。—
  [Springer](https://link.springer.com/chapter/10.1007/BFb0055109);[书目](https://bibtex.github.io/ICALP-1998-Abadi.html) **[摘要]**
- **综述**:Patrignani、Ahmed、Clarke, "Formal Approaches to Secure Compilation: A Survey of Fully Abstract Compilation and Related Work", ACM Computing Surveys 51(6), 2019, doi:10.1145/3280984。—
  [dblp](https://dblp.uni-trier.de/rec/journals/csur/PatrignaniAC19.html)
- **稳健性质保持**:Abate、Blanco、Garg、Hriţcu、Patrignani、Thibault, "Journey Beyond Full Abstraction", CSF 2019:研究与对抗性代码链接时对 trace 性质(安全)、超性质(无干扰)、
  关系超性质(trace 等价)的**稳健保持**,给出无性质的等价刻画并按强度排序;全抽象一般**不**蕴含这些稳健保持。— [arXiv 1807.04603](https://arxiv.org/pdf/1807.04603);[HAL](https://hal.archives-ouvertes.fr/hal-02398915) **[摘要]**
- **组合式编译正确性**:Patterson、Ahmed, "The Next 700 Compiler Correctness Theorems (Functional Pearl)", PACMPL 3(ICFP), Article 85, 2019, doi:10.1145/3341689:
  有链接时编译正确性定理的陈述五花八门,给出统一框架理解它们。— [作者 PDF](https://www.ccs.neu.edu/home/amal/papers/next700ccc.pdf) **[摘要]**
- **类型安全链接**:Glew、Morrisett, "Type-Safe Linking and Modular Assembly Language", POPL 1999, pp. 250–261, doi:10.1145/292540.292563:
  "浏览器及其他可扩展系统的安全关键地依赖链接时必须执行的一组检查";基于 TAL,支持循环引用、用户定义类型抽象与**动态链接**;建立在 Cardelli 的链接演算上。—
  [Cornell 摘要页](https://www.cs.cornell.edu/talc/papers/mtal-abstract.html) **[摘要]**
  - Cardelli, "Program Fragments, Linking, and Modularization", POPL 1997:**[未核实]**(检索无结果;只见 Glew–Morrisett 对它的引述)。
- **Rust coherence 与 orphan rule**:coherence = 任一类型对任一 trait 至多一个实现;orphan rule 只允许 trait 或某个类型在当前 crate 中定义时写实现;
  Reference 说 orphan rule 让库作者"可以给自己的 trait 加新实现而不担心破坏下游代码"。orphan rule 是局部检查,要保护的是全局性质(internals 讨论)。—
  [Rust Reference implementations](https://rust.googlesource.com/rust-lang/reference/+show/refs/heads/master/src/items/implementations.md);[Chalk coherence](https://rust-lang.github.io/chalk/book/clauses/coherence.html);[internals](https://internals.rust-lang.org/t/orphan-rules/1322)(设计 + 编译器检查;无完整形式证明)
- **Wasm 组件模型**:组件与宿主**不共享线性内存**,只经 WIT 定义的有类型导入/导出交互;资源以整数句柄跨边界,句柄表与线性内存分开;组件只能访问显式声明的导入,默认什么都没有(能力式)。—
  [Fermyon 博客](https://www.fermyon.com/blog/webassembly-component-model);[F5 博客](https://www.f5.com/company/blog/what-is-the-webassembly-component-model);[Explainer 分支副本](https://github.com/phyBrackets/component-model/blob/main/design/mvp/Explainer.md) **[二手;未读官方规范]**
- **语义化版本的检查**:Elm 包管理器按导出 API 的类型签名差异自动决定版本号(新增 → minor,改/删 → major),不先 bump 不能发布;社区指出类型只覆盖部分语义,可能在不知情时破坏 semver(issue #868)。—
  [elm-lang.org#868](https://www.github.com/elm/elm-lang.org/issues/868);[Julia discourse 对 Elm 源码的引述](https://discourse.julialang.org/t/enforce-semver-like-elm/6026) **[二手/社区]**
  - Lam、Dietrich、Pearce, "Putting the Semantics into Semantic Versioning", Onward! 2020, pp. 157–179, doi:10.1145/3426428.3426922:质疑版本号能否刻画兼容性,主张语义版本计算器,以**契约**为输入。— [arXiv 2008.07069](https://arxiv.org/abs/2008.07069v1)

### Inferences
- **表示独立性 / 全抽象 → Sub,近似**。我们的 Sub("观察等价的插件可互换",lockstep 版已证)正是"上下文 = 其余插件 + 宿主"的上下文等价;
  模块文献提示两个推广:(i) 从 lockstep 走向**逻辑关系/双模拟**式的表示独立性(内部状态表示不同、只在边界相关);(ii) **全抽象**问题的对应物:
  "插件级等价 ⇔ 装进系统后的等价"——我们若只有 ⇒(等价则可互换),⇐(系统中不可区分则插件等价)就是全抽象的另一半,属于**缺失**。
- **稳健安全(对抗任意插件)→ 缺失**。我们的 R、C 都对"良好行为的插件"(满足 `HCom`、`CoPair` 等交换性前提)成立;"一个恶意或违反前提的插件也不能破坏其他插件的 S/R"是另一条大性质,
  Abate 等的稳健保持给出陈述形状:对任意(满足接口的)对手插件,良好插件的某性质保持。
- **组合式正确性 → 近似/未陈述**。"单独验证一个插件对其接口规格成立,装进任意系统后仍成立"——我们有 Loc 与框架性质,但没有"插件对接口的规格 + 系统定理 ⇒ 整体规格"的组合推理原则。
- **coherence → 与"每键唯一提供者"精确同构**;"加新 crate 不改变旧代码的实例选择"→ Loc 中的单调性/不干扰,**近似**。Rust 用局部规则(orphan)保证全局唯一,正如我们用局部规则得到全局 C,可作类比。
- **Wasm shared-nothing + 能力导入 → 缺失**(我们的服务是共享状态,恰是 shared-nothing 的反面;合流的交换性前提就是为共享付的代价)。
- **semver/向后兼容 → 缺失**:Sub 是"等价才可替换";升级需要的是**精化**("新版本对依赖者是安全替换"),即 Sub 的不对称版本:新 provider 的行为是旧行为的精化/扩展,则所有依赖者的性质保持。
  Elm 的"按类型 diff 自动定版本"给出可执行检查的样子;Lam 等指出需要契约,这与我们的服务规格对应。

### Gaps
- 未读 Mitchell 1986、Glew–Morrisett 原文,对其定理的转述只到摘要级。
- 未找到 Wasm 组件模型官方规范中"隔离"的精确定理化陈述(是否有机械化的 shared-nothing 证明,本次未查到)。
- Rust coherence 的形式化(如 Chalk 的逻辑规格或学术证明)未核对。

## 问题 4:组合性、架构一致性与依赖解析的正确性

### Takeaway
"依赖解析"的大性质在包管理中是**可靠性(解出的配置满足所有约束)与完备性(有解必找到)**,代价是 NP 完全;我们的演算没有版本和可替代者,解析退化为不动点,
所以对应的是"终态 Active 集合可提前算出且唯一"。"架构一致性/conformance"的大性质是 ArchJava 的通信完整性与 OSGi 的类空间一致性。

### Cited Findings
- **可安装性是 NP 完全**:Mancinelli、Boender、Di Cosmo、Vouillon、Durak、Leroy、Treinen, "Managing the Complexity of Large Free and Open Source Package-Based Software Distributions", ASE 2006:
  主定理是"给定包在仓库中是否可安装"NP 完全(Debian 式依赖,含析取与冲突);EDOS 说明 DEB 与 RPM 的安装问题都 NP 完全。— [Leroy 主页 PDF](https://xavierleroy.org/publi/edos-ase06.pdf);[EDOS 算法说明](https://www.mancoosi.org/edos/algorithmic) **[摘要]**
- **现状**:Abate、Di Cosmo、Gousios、Zacchiroli, "Dependency Solving Is Still Hard, but We Are Getting Better at It", SANER 2020, pp. 547–551, doi:10.1109/SANER48275.2020.9054837:
  SAT/PBO/MILP 等通用求解器在包管理中渐受采用,但把求解外包给可复用组件基本没有流行。— [arXiv 2011.07851](https://arxiv.org/abs/2011.07851)
- **通信完整性**、**class space consistency**:见问题 1、2。

### Inferences
- **解析可靠性** → 我们的 `begin_requires_deps`(只有依赖都可见才启动)就是可靠性,**精确**。
- **解析完备性** → "只要依赖可满足,插件最终会 Active"——由 `active_iff`、`fix_unique` 与 L 得出,**近似**(components-dsu.md C4 的 `predict_correct` 会把它变成可执行的陈述)。
- **复杂度**:NP 完全来自析取依赖、冲突与版本选择;我们一个键一个提供者、无析取,解析是线性/多项式的不动点。可作为一句话的设计说明:"Cordis 之所以能保证终态唯一,部分原因是它不做版本求解"——
  一旦加入"多个提供者择一"(OSGi ranking、可选依赖 reluctant),既失去唯一性(components-dsu.md 问题 2),也可能失去多项式可解性。
- **conformance(实现符合架构)** → 演算中 ω 由声明决定,若 `L-Step` 只能经 ω 访问服务,则"运行时依赖图 ⊆ 声明依赖图"按构造成立;建议陈述为定理(问题 1 的 (4))。

### Gaps
- 未找到对 OPAM/npm/Cargo 解析器的机械化正确性证明(PubGrub 等只有设计说明,本次未核)。
- "依赖地狱"的经验研究(npm 重复安装、菱形依赖)未检索。

## 问题 5:汇总目录与对照

### Takeaway
相对我们已有的 S/L/R/C/Loc 与计划的 Sub/G/E/K,文献里**确有而我们缺**的大性质主要是:能力约束/最小权限、通信完整性(作为定理)、资源与不终止隔离、
重配置批次的原子性、全抽象的另一半、对抗性插件下的稳健性、升级的精化式替换(semver)、懒激活无关性。C(任意调度终态唯一)与 R(卸载 = 从未安装)在这三个领域都没有先例。

### Cited Findings
- 下表每行的出处见问题 1–4 中对应条目;证据强度:**F** = 形式证明,**M** = 模型检测,**E** = 经验/实现,**D** = 设计目标/规范要求。

| # | 一句话陈述 | 系统/文献 | 证据 | 正式名称 | 前提 | 对照 |
|---|---|---|---|---|---|---|
| 1 | 重配置后系统仍然一致 | KM90;Léger CBSE'10;Mefresa;BGP13;B 方法 | D/E;D/E;F(Coq);F(Coq);F+M | consistency / integrity constraints / well-formedness | 重配置在 quiescent 点进行;约束可检查 | S + WF 保持,近似 |
| 2 | 重配置不打扰无关部分 | KM90;tranquility | D/E | minimal disruption | 依赖结构已知 | Loc,近似 |
| 3 | 一批重配置要么全做,要么全不做 | Léger(ACID) | D/E | transactional reconfiguration | 有回滚/恢复 | **缺失**(只有单 fiber 的 R) |
| 4 | 并发重配置互不干扰 | Léger(隔离) | D/E | isolation | 冲突检测 | C,近似(我们更强:任意交错同终态) |
| 5 | 组件只与声明连接的组件通信 | ArchJava | F(类型系统) | communication integrity | 无共享别名(早期版本) | **未陈述**,可能按构造成立 |
| 6 | 每个依赖者对同一接口看到一致的提供者 | OSGi uses;Rust coherence | D;编译器检查 | class space consistency;coherence | OSGi 允许多提供者 | "每键唯一提供者",精确 |
| 7 | 加一个新库/插件不改变已有代码的含义 | Rust orphan rule | D | coherence 的模块性 | orphan 规则 | Loc(单调性),近似 |
| 8 | 被使用者不会被卸载 | Linux 模块计数;Emacs;IntelliJ 否决 | E/D | — | 计数正确,无竞态 | S,精确(我们是证出来的) |
| 9 | 扩展崩溃不拖垮宿主 | VS Code;Chrome | E/D | isolation / crash containment | 进程隔离 | Loc 的"失败即缺席",近似;不终止/资源耗尽**缺失** |
| 10 | 扩展只拿到声明需要的权限 | Chrome(NDSS'10);Wasm 组件 | D/E | least privilege, privilege separation;capability imports | manifest/WIT 声明 | **缺失** |
| 11 | 插件不运行也能先用其声明;懒激活不改变结果 | VS Code;Eclipse | D | lazy activation | 声明式贡献 | **缺失**(C 的推广候选) |
| 12 | 同一发送者的事件按序投递 | OSGi Event Admin `postEvent` | D | ordered delivery | 单线程发送 | E,弱于计划 |
| 13 | 唤醒/重载后事件不丢、状态不丢 | Chrome MV3(**反例**:不保证) | D(文档) | — | 监听器顶层注册;状态存 storage | E、K 的动机 |
| 14 | 换一种内部实现,客户看不出 | Mitchell 1986 | F | representation independence | 抽象类型边界 | Sub,近似 |
| 15 | 源级等价 ⇔ 目标级等价 | Abadi 1998;Patrignani 等综述 | F | full abstraction | 编译/链接 | Sub 只有一半(⇒);⇐ **缺失** |
| 16 | 与任意对手代码链接仍保持安全性质 | Abate 等 CSF'19 | F | robust property preservation | 对手满足接口 | **缺失** |
| 17 | 分别编译再链接 = 整体正确 | Patterson–Ahmed ICFP'19 | F | compositional compiler correctness | 链接规格 | 组合推理原则,**缺失**(有 Loc/框架) |
| 18 | 通过链接检查的程序拼起来不出类型错 | Glew–Morrisett POPL'99 | F | type-safe linking | 链接时检查 | S(按依赖可见才启动),近似 |
| 19 | 组件之间不共享内存 | Wasm 组件模型 | D | shared-nothing | 规范 | **反向**:我们是共享服务状态 |
| 20 | 新版本对依赖者是安全替换 | Elm;Lam 等 Onward'20;Kouchnarenko/Lanoix | 工具检查;D;F+M | semantic versioning;substitutability constraints | 类型/契约捕获兼容性 | Sub 的精化版,**缺失** |
| 21 | 若存在满足依赖的配置,解析器能找到 | Mancinelli ASE'06;Abate SANER'20 | F(复杂度) | resolution soundness/completeness | NP 完全(析取、冲突、版本) | 可靠性精确,完备性近似(C4) |
| 22 | 组合起来的系统语义由部件语义组合得出 | Reo;DR-BIP | F(语义);D | compositionality / exogenous coordination | 外生协调 | C/`static_assembly` 形似 |
| 23 | 任意调度终态唯一,等于静态组装 | (无先例;Nix 构造性最近) | — | — | — | C,**我们独有** |
| 24 | 卸载后状态 = 从未安装 | (无先例;VS Code 重启宿主当规格) | — | — | — | R,**我们独有** |

### Inferences
- 对外讲"大性质"时,最有说服力的对比是:工业插件系统的隔离靠**进程边界**(VS Code、Chrome)并以**重启**兜底(VS Code、IntelliJ),
  我们在**共享状态**下证明 R 与 C;代价是交换性前提——这正是 Wasm 选择 shared-nothing 想避免的。
- 优先建议补的三条(都可由现有定理推出或小扩展):(i) **通信完整性定理**("插件只经声明依赖访问服务"),多半是按构造的推论;
  (ii) **Sub 的全抽象另一半与精化版**(为升级/semver 提供依据);(iii) **不终止隔离**——先核对 `termination` 是否假设启动程序终止,若是,则写清"一个发散插件会/不会阻塞别人收敛"。
  原子批次与最小权限属于设计层面的新特性,不在现有演算里。

### Gaps
- 表中"可能按构造成立"(#5)需对照 `theories/` 中 `L-Step` 的前提核实,本笔记未查代码。
- 证据强度以摘要为据者(Léger、DR-BIP、Darwin、Mitchell、Glew–Morrisett、Abate 等)未读原文;Cardelli 1997 与 "Mezghani" 未核实;Wasm 组件模型只有二手材料。
