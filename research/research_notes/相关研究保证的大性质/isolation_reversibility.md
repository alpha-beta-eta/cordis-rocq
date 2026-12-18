# 隔离、信息流、可逆与补偿:相关领域的"大性质"目录

2026-12-12。范围:(a) 对象能力与语言级隔离,(b) 信息流与 OS 内核验证,(c) 可逆计算、补偿、事务,(d) 资源安全。
目的:列出能"一句话讲给外行听"的保证,标出谁证明了(形式/实证/设计目标)、正式名称、前提,以及与我们已有或计划的
性质(安全、活性、恢复精确、合流、局部性、键卫生;计划:可替换、无毛刺、事件投递、跨重载保留状态)的对应:
**精确 / 近似 / 缺失**。

不重复 [reversibility.md](../../reversibility.md)(RCCS/CCSK、Loop Lemma、SP/BTI/WF、因果安全 CS 与因果活性 CL、roll-π、
croll-π、可逆 Erlang、saga 与 cCSP 的逆序补偿、可逆会话)与 [isolation.md](../../isolation.md)(SES、ShadowRealm、`vm`、
Node 权限模型、闸门)。那两篇已有的条目这里只在映射时一句带过。

核实方式:每条文献的作者、会议、年份都经检索(出版方页面、DOI、dblp 或作者主页)确认;"仅摘要"指内容只核对了摘要或
二手描述。OCPL(Swasey 等 2017)读了 PDF 全文中的相关段落。

---

## 问题 1:对象能力与语言级隔离给出哪些大性质?

### Takeaway
对象能力文献的核心大性质是**鲁棒安全**("任意不可信代码都破坏不了我的内部不变式")与**能力安全**("只有连接才能产生
连接"),以及在其上的**撤销**("撤销之后对方再也碰不到")。我们的键卫生是能力安全的一个弱近似(只管谁能解析到服务,
不管拿到值之后怎样传播);**鲁棒安全与"卸载之后不再被使用"(use-after-unload 自由)在我们的列表里缺失**,是最值得补的两条。

### Cited Findings

**目录条目 1:鲁棒安全(robust safety)**
- 一句话:经过验证的代码可以与**任意**不可信代码链接,它自己的内部断言永远不会失败。
- 形式证明:OCPL 是 Iris 上的程序逻辑,定理 RobustSafety:若用户代码的规格保证它导出的值都是"低完整性值"(low value),
  则在任意不含 assert 的对抗上下文 C 下运行,用户代码的内部断言永不失败;全部在 Coq 中机械化 —
  [Swasey, Garg, Dreyer, OOPSLA 2017, PACMPL 1, Art. 89, doi:10.1145/3133913](https://people.mpi-sws.org/~dg/papers/oopsla17-obj.pdf)
- "低值"的定义:无论什么代码都无法从中提取到私有状态的直接引用;用逻辑关系定义 — 同上(§1)。
- 前提:不可信代码与用户代码同一语言(HLA),不含 assert,且表层语法里没有内存地址字面量;一元运算把低值映到低值 — 同上(§2)。
- 作者的论点:"鲁棒安全正是一门语言要支持对象能力模式所必须满足的性质";该元定理借自安全协议验证(Gordon & Jeffrey 2001、
  Bengtson 等 2011,**这两篇只经 OCPL 的引用看到,未单独核实**) — 同上(§1)。
- 早期的逻辑关系路线:Devriese、Birkedal、Piessens 用分步索引 Kripke 逻辑关系与**效应参数性**推导出内存访问界,后者此前被用来刻画
  能力安全 — [EuroS&P 2016, pp. 147–162](https://lirias.kuleuven.be/handle/123456789/529252)(**仅摘要**)。OCPL 指出它缺少"一段代码可与
  不可信代码共享"的一般性质与模式的组合式规格 — [OCPL §1](https://people.mpi-sws.org/~dg/papers/oopsla17-obj.pdf)。
- 映射:**缺失**。我们的所有定理都假设参与者是演算里的程序且服务满足 `WellBehaved`;没有"对任意其他插件集合,某个已验证提供者的
  服务不变式保持"的陈述。局部性的 assume-guarantee 形式(闭集不受外部失败影响)是**近似**:它说的是外部**失败**,不是外部**任意行为**。

**目录条目 2:能力安全 / "只有连接产生连接"(only connectivity begets connectivity)**
- 一句话:一个组件能碰到的东西,只能来自它被创建时给的、它自己创建的、或别人通过已有连接递给它的。
- 来源:Miller 博士论文 *Robust Composition*(Johns Hopkins, 2006),设计原则与非形式论证(已在 isolation.md 核实元数据)。
- 形式化:Maffeis、Mitchell、Taly 在 JS 子集上证明隔离并提出 "authority safety"(S&P 2010,已在 isolation.md 核实);
  Devriese 等 2016 的"内存访问界"(上);Georges 等在能力机器上把"能力安全"证明为不可信代码的**通用契约**(universal contract) —
  [POPL 2021, PACMPL 5, Art. 6, doi:10.1145/3434287](https://cs.au.dk/~timany/publications/pub_pages/2021_popl_iris_capabilities/)(**仅摘要**)。
- 映射:**近似**。键卫生 = "服务私有于提供者子树,除非导出",对应能力安全中"可达性受连接约束"在**名字解析**层的一半;另一半
  ("拿到服务值后能否转手给别人")我们不管——依赖者可以把读到的数据或闭包经自己提供的服务再转出。可补的定理:**权威上界**——
  一个 fiber 执行的每个 `Op` 都落在它声明的依赖(经作用域解析)所指的 pid 上。若现有不变式已蕴含,值得以此名字陈述。

**目录条目 3:撤销(revocation)与 caretaker / membrane**
- 一句话:授权方随时可以收回对方的访问;收回之后对方的任何调用都到不了资源。
- 设计论证:Miller、Yee、Shapiro 驳斥"能力不可撤销"的迷思,用转发者(caretaker)实现撤销 —
  [Capability Myths Demolished, JHU SRL TR SRL-2003-02, 2003](https://papers.agoric.com/papers/capability-myths-demolished/abstract/)
  (转发者细节**只见于二手摘要**)。
- 形式规格(OCPL §4):`wrap ct f` 在 caretaker 启用时行为与 f 相同,禁用时**卡住**;`disable` 把不变式 R 的所有权还给验证方,
  `enable` 要求先重建 R。于是不可信代码只在 R 成立时能访问资源,验证方在禁用期间可以临时破坏 R —
  [OCPL](https://people.mpi-sws.org/~dg/papers/oopsla17-obj.pdf)。membrane(§5)把这一点提升到穿越边界的整个值图:高完整性位置在
  出界时被替换为影子位置,保证不可信代码拿不到高完整性位置 — 同上。
- 硬件层:Cornucopia 为 CHERI 堆提供非概率的**时间安全**(扫描撤销,释放后的指针能力被撤销),SPEC CPU2006 平均开销 < 2%,
  最坏 8.9%(实证) — [Filardo 等, IEEE S&P 2020](https://www.microsoft.com/en-us/research/publication/cornucopia-temporal-safety-for-cheri-heaps/)。
  Georges 等 2021 用"未初始化能力"实现可证明的局部能力撤销(形式,Iris/Coq) — 上。
- 映射:**近似到缺失**。
  - 我们有 `withdraw_waits`:撤回 provision 时没有别的已安装 fiber 解析它;pid 不复用,重新提供得到新 pid(避免 ABA,
    与 CHERI 时间安全"撤销后旧能力全部失效"同形)。
  - 但**没有显式定理**"pid 被撤回之后,任何 fiber 都不再在该 pid 上执行 `Op`"(use-after-revoke 自由)。EDSL 运行时的 `seal`
    (卸载后闭包调不到)是运行时机制,不在 Rocq 里。这一条可以用一句话讲给外行听("插件卸载后,它留下的东西谁也调不动"),
    建议补:在演算层陈述"撤回后无使用",在 EDSL 层把 `seal` 对应到 caretaker 的永久禁用。
  - caretaker 的"禁用期间可临时破坏不变式、启用前恢复"与我们的 Unloading/重载过程同构:提供者卸载期间服务不变式可暂不成立,
    依赖者被 `¬held` 挡在外面。计划中的"跨重载保留状态"可以按 caretaker 规格写:disable 交出 R,enable 要求 R。

**目录条目 4:防御一致性(defensive consistency)与有限故障传播**
- 一句话:一个服务即使有些客户端行为恶意,对行为正确的客户端仍然给出正确服务。
- 来源:Miller 2006 论文中的设计概念(**本轮未重新读原文,定义凭 isolation.md 已核实的元数据与通行用法**,标为二手)。没有找到以
  这个名字陈述的机械化定理;OCPL 的鲁棒安全是它在"不变式"层面的形式化近亲。
- 映射:**近似**。局部性 F/Rec-loc("失败等同于缺席")说外部失败不影响闭集;防御一致性要求的是**同一服务的其他客户**行为任意时,
  正确客户仍看到正确结果。我们的 `CoPair`/`RevertIndep` 义务是服务对**正确**操作对的义务,没有"恶意操作序列"的量化。

**目录条目 5:能力的声明式策略(谁能用、谁能影响)**
- 一句话:不仅限制谁**持有**能力,还限制谁能**影响**能力的使用。
- 形式:访问控制策略用高阶契约强制,完整性策略用信息流类型系统强制 —
  [Dimoulas, Moore, Askarov, Chong, CSF 2014, pp. 3–17](https://dblp.org/rec/conf/csfw/DimoulasMAC14.html)(**仅摘要**)。
- 映射:**缺失**。键卫生是"谁能持有";"谁能影响一个服务的使用方式"(如依赖者的输入决定提供者的副作用)没有对应。

### Inferences
- 我们的演算在"良好行为的作者"威胁模型下证明了生命周期性质;对象能力文献的大性质都是在"任意对手"下陈述的。最小的过渡是
  **鲁棒的局部性**:把局部性中的"外部失败"推广为"外部任意合法程序"(仍在演算内,但不对其加义务),这与 OCPL 的"对抗上下文不含 assert"
  同一做法:对手可以是任何程序,只是自己不带规格。
- "撤销后无使用"很可能已由现有不变式蕴含(`withdraw_waits` + 累加器为空 + 不复用 pid),成本低,大性质的叙事价值高。

### Gaps
- Miller 2006 对 defensive consistency 的精确定义本轮未读原文。
- 没有找到"插件卸载 = 能力撤销"的形式化先例;Wasm 组件模型的撤销保证未检索到权威来源(仅知其资源句柄设计,未核实,故不列)。

---

## 问题 2:信息流与 OS 内核验证给出哪些大性质?"能学到什么 vs 能影响什么"

### Takeaway
信息流把"安全"拆成**机密性**(你学不到不该学的)与**完整性**(你改不动不该改的);seL4 分别证明了**完整性 + 权威受限**
(ITP 2011)与**非干扰**(S&P 2013)。我们的局部性 L2("波及集外状态不变")是**一次重配置**的完整性/框架性质,键卫生是访问
控制;**机密性(插件能学到什么)完全缺失**,而且访问控制推不出它(服务可以转手数据)。

### Cited Findings

**目录条目 6:非干扰(noninterference)**
- 一句话:高安全级用户做什么,低安全级用户都观察不到任何差别。
- 来源:Goguen & Meseguer 1982 引入,用 purge 函数定义 —
  [论文 PDF(Purdue 镜像)](https://www.cs.purdue.edu/homes/ninghui/readings/AccessControl/goguen_meseguer_82.pdf)(**内容只经二手讲义描述**)。
- 不传递版本:Rushby 1992 给出 intransitive noninterference,应用于通道控制与 assured pipeline —
  [SRI CSL-92-2](https://www.csl.sri.com/~rushby/abstracts/csl-92-2);van der Meyden 指出该定义有细微缺陷并给出改进(二手,同一检索结果)。
- 映射:**缺失**。最近的东西是可替换(计划):观察等价的插件可互换,是"插件实现的差别对其他插件不可观察",与非干扰同为
  双执行(2-safety / 关系)性质。若把可替换写成"对任何观察者上下文,两个实现给出相同观察",它就是以**插件内部**为高、
  **其余世界**为低的非干扰。

**目录条目 7:seL4 完整性与权威受限(integrity, authority confinement)**
- 一句话:没有写权限,就改不了数据;一个子系统的权限不会自己长大。
- 形式:Isabelle/HOL,经精化对 C 实现成立 —
  [Sewell, Winwood, Gammie, Murray, Andronick, Klein, "seL4 Enforces Integrity", ITP 2011, LNCS 6898, doi:10.1007/978-3-642-22863-6_24](https://trustworthy.systems/publications/papers/Sewell_WGMAK_11.abstract)。
- 映射:完整性 ↔ **近似**:局部性 L2 说一次输入只改波及集里的状态;键卫生说未导出服务不可被子树外解析。但两者都不是"按权限"陈述:
  我们没有"没有服务 k 的依赖声明就不会改变 k 的状态"这样的定理(见目录条目 2 的"权威上界")。
  权威受限 ↔ **近似**:组件的依赖声明是静态的,权威不会增长;但运行期 `O-React` 子 fiber 与贡献键能否扩大可达集合,需要检查。

**目录条目 8:seL4 信息流强制(非干扰,机密性)**
- 一句话:分区之间除了配置允许的通道,不泄露任何信息。
- 形式:首个对通用微内核实现的完整机器检查的信息流安全证明,证明 intransitive noninterference 的一个变体,覆盖 C 代码,
  明列内核在什么假设下强制分区隔离 —
  [Murray, Matichuk, Brassil, Gammie, Bourke, Seefried, Lewis, Gao, Klein, IEEE S&P 2013, pp. 415–429, doi:10.1109/SP.2013.35](https://trustworthy.systems/publications/nictaabstracts/Murray_MBGBSLGK_13.abstract)。
  不覆盖时间通道(据 NICTA 幻灯片,二手)。
- 前提(按摘要):静态分区配置、调度按分区轮转等(**具体假设清单未读原文**)。
- 映射:**缺失**。注意 seL4 先证完整性、两年后才证机密性,后者难得多——同样的顺序对我们也合理。

**目录条目 9:降密(declassification)与鲁棒降密**
- 一句话(降密):程序可以有意放出一部分秘密,但只按规定的"什么、谁、哪里、何时"放。
  Sabelfeld & Sands 按 what/who/where/when 四个维度组织,并提出可作"健全性检查"的原则 —
  [JCS 17(5):517–548, 2009, doi:10.3233/JCS-2009-0352](https://research.chalmers.se/en/publication/103418)(**仅摘要**)。
- 一句话(鲁棒降密):攻击者无法利用降密机制放出比本意更多的信息;类型系统可证地强制;并推广到"提升完整性"(endorsement) —
  [Myers, Sabelfeld, Zdancewic, CSFW 2004, pp. 172–186](https://dblp.uni-trier.de/rec/conf/csfw/MyersSZ04.html);期刊版加入 qualified robustness,
  JCS 2006, pp. 157–196(**仅摘要**)。
- 映射:**缺失**。对应物会是:"导出"(export)是键卫生里的有意放行;鲁棒性问的是"被导出的服务能否被不可信依赖者利用,
  让它影响本来私有的状态"。这正是"能影响什么"一侧:导出键成了完整性的降级点。

### Inferences
- **"学到什么 vs 影响什么"对我们是新的分法。** 现有性质几乎都在"影响"一侧:恢复精确(卸载后影响清零)、局部性(影响限于波及锥)、
  键卫生(影响通道受限)。"学到什么"一侧完全空白;而且我们的服务是共享可变状态,访问控制(键卫生)不蕴含机密性——
  提供者 A 的数据可以被依赖者 B 读出、再经 B 导出的服务给 C。
- 最便宜的切入点是**完整性形式的局部性**:"插件 P 未声明依赖 k(且不在 k 的子树里),则 P 的任何执行都不改变 k 的服务状态"。
  这是 seL4 integrity 的同形陈述,很可能由键卫生 + `Op` 只作用于已解析 pid 推出。机密性(双执行)排在后面,与可替换共用基础设施。
- 恢复精确本身可以读成一种**时间上的非干扰**:被卸载插件对之后世界的影响按 ≃ 不可观察。这与 Goguen–Meseguer 的 purge 形式同构
  (purge 掉 n 的动作 ≈ `shadow_run` 删去 n 的全部操作与撤销)。这一对应值得在论文里点名。

### Gaps
- Murray 等 2013 的完整假设清单、seL4 机密性定理的精确陈述(展开/unwinding 条件)本轮未读原文。
- 没有找到插件系统或热重载框架的信息流定理;"动态更新下的非干扰"未检索。

---

## 问题 3:可逆计算、回滚恢复、补偿与事务给出哪些我们没有的大性质?

### Takeaway
(因果一致性、CS/CL、saga 逆序补偿已在 reversibility.md。)新增的大性质主要来自分布式回滚恢复与事务:**无孤儿**、
**输出提交**、**补偿正确性的形式标准**、**不透明性/可串行化**。我们的 `¬held` 在 provide→resolve 边上给出"无孤儿";
**输出提交**(外部可见输出一旦发出就不会被回滚掉)与**原子重配置**(观察者看不到半途状态)缺失;后者与计划中的无毛刺直接相关。

### Cited Findings

**目录条目 10:一致的恢复线 / 无孤儿(no orphans)**
- 一句话:回滚之后,不会有进程依赖于一个"已经被撤销的事件"(孤儿)。
- 来源:回滚恢复综述,分检查点式与日志式,消息在无故障运行中引入进程间依赖 —
  [Elnozahy, Alvisi, Wang, Johnson, ACM Computing Surveys 34(3):375–408, 2002, doi:10.1145/568522.568525](https://cs.cornell.edu/courses/cs717/2001fa/papers/alvisi-survey.pdf)
  (**检索只核实了元数据与概述;孤儿与输出提交的具体定义本轮未从原文核对**,以下陈述按领域通行用法)。
- 映射:**精确(provide→resolve 边)/ 近似(整体)**。`withdraw_waits`/`unload_waits` 保证提供者撤回 provision 时没有已安装的依赖者
  还在用它——即没有孤儿 fiber。与分布式回滚的区别:那里孤儿由消息依赖产生且要事后检测并级联回滚;这里依赖是声明的,
  守卫事前阻止孤儿产生,级联由 target 驱动(reversibility.md 2.1)。数据层面的"孤儿"(依赖者读到的值来自已撤销操作)
  由 `Hind` 假设处理,不跟踪。

**目录条目 11:输出提交(output commit)**
- 一句话:系统对外部世界发出的输出,永远不会因为之后的回滚而"收不回来"。
- 来源:同上综述(日志式协议为更快的输出提交付出额外开销,据二手讨论摘要)。
- 映射:**缺失**。我们所有效应都可撤销,外部 IO 在模型外(reversibility.md 3.2)。对 dsh 有直接意义:插件写终端、发网络请求
  后被卸载,恢复精确对这些不成立。一个可陈述的弱形式:"不可逆效应只能在 Active 之后、经声明的 resource 原语发出",
  使恢复精确的例外集合是**显式**的。

**目录条目 12:补偿正确性 / 语义原子性**
- 一句话:长事务中途失败时,补偿让系统回到"在语义上等价于从未执行"的状态,即使别的事务在中间读写过。
- 来源:Garcia-Molina 1983 用事务语义类型、步骤划分、兼容集与反步骤(countersteps)换取并发 —
  [TODS 8(2):186–213, doi:10.1145/319983.319985](https://www.scilit.net/publications/84e879d7c91c1e0ea51f36813edb7cac)
  ("semantic atomicity"一词是否出自该文**未能确认**,只见后人引用)。
  Korth、Levy、Silberschatz 给出补偿的形式模型,把补偿看作从普通 undo 到应用特定补偿事务的谱系 —
  [VLDB 1990, pp. 95–106](https://www.vldb.org/conf/1990/P095.PDF)(**仅首页/摘要**;reversibility.md 第 36 条"未核实"至此元数据已核实)。
- 映射:**精确到更强**。`recovery_exact` 正是"补偿在交错下的语义正确性",且给出服务层的充分义务(`RevertIndep`);
  saga 文献一般把它留给应用。可以在论文中把 `recovery_exact` 直接称为 KLS 意义下补偿正确性的一个可机械检查的充分条件
  (需读 KLS 正文核对其正确性标准的精确形式后再下断语)。

**目录条目 13:不透明性(opacity)与可串行化——作为"原子重配置"的对照**
- 一句话(可串行化):并发事务的结果等于某个串行顺序的结果。
- 一句话(不透明性):连**最终中止的事务**也从不看到不一致的状态。Guerraoui & Kapałka 引入,并证明单版本、不可见读、
  不中止无冲突事务的 TM 在最坏情况下单操作需 Ω(k) 步 —
  [PPoPP 2008, pp. 175–184, doi:10.1145/1345206.1345233](https://infoscience.epfl.ch/record/114303)。
- 映射:**缺失(原子性)/ 近似(不透明性)**。
  - 我们的重配置**不是原子的**:一次输入触发的卸载—重载在波及锥内与其他 fiber 交错,外部观察者可以看到中间状态(依赖者已卸、
    提供者未回)。合流保证终点唯一,局部性保证范围有限,但没有"中间状态不可观察"。
  - 不透明性的类比:一个被 `L-Divert` 放弃的加载("中止的事务")在放弃前是否只看到一致的依赖?`begin_requires_deps`
    (开始加载时依赖都 Active)加 `¬held`(加载期间提供者不会开始撤销)给出近似:**正在加载或已加载的 fiber 从不看到半卸载的提供者**。
    这可以作为一条大性质单独陈述("插件永远不会看到一个卸载到一半的依赖"),它也是计划中**无毛刺**的一半。
  - 无毛刺的另一半(观察者不会看到新旧版本的混合)对应可串行化:波及锥内的重配置在观察上等价于某个原子替换。这条我们没有,
    且在交错语义下通常不成立,需要"观察者只在静止点读"一类前提(components-dsu.md 的 quiescence)。

**目录条目 14:因果安全 / 因果活性(已覆盖,仅映射)**
- 见 reversibility.md 1.1、2.1:CS 在 provide→resolve 边上**精确**,CL 按细粒度因果**不成立**(守卫更强)。不在此重复。

### Inferences
- 可逆计算一侧对我们最有用的"新"大性质不是更多的可逆定理,而是**原子性与外部输出**两条边界:前者把"无毛刺"放在 STM
  的坐标系里(不透明性 ≈ 不见半卸载依赖,可串行化 ≈ 原子替换),后者明确恢复精确的适用范围。
- 回滚恢复的"无孤儿"给 `¬held` 一个系统界熟悉的名字,比"因果安全"更容易讲给外行("没有插件会在它依赖的东西被拆掉之后还在用它")。

### Gaps
- Elnozahy 等综述中孤儿、输出提交的原文定义未核对。
- KLS 1990 的补偿正确性标准原文未读,"recovery_exact 是其充分条件"只是待核实的推断。
- 未找到"动态重配置的不透明性"形式先例(检索有限)。

---

## 问题 4:资源安全给出哪些大性质?

### Takeaway
资源安全的大性质是**无释放后使用**(use-after-free)、**无泄漏**(leak freedom)与**无死锁**;代表性的机械化结果来自 RustBelt
与 Iris 上的连接图方法。我们的恢复精确 + 终止蕴含"卸载完毕时一切效应已撤销",是**效应层面的无泄漏**;
**无死锁/卸载总能完成**由活性部分覆盖;**无释放后使用**(对应撤回后无使用)缺失,见条目 3。

### Cited Findings

**目录条目 15:类型安全蕴含内存安全(含无 use-after-free)**
- 一句话:类型检查通过的程序(加上验证过的 unsafe 库)不会访问已释放或不属于它的内存。
- 形式:RustBelt 给出 Rust 现实子集 λRust 的首个机器检查的安全证明,并给出验证使用 unsafe 的新库的方法;Iris/Coq —
  [Jung, Jourdan, Krebbers, Dreyer, POPL 2018, PACMPL 2, Art. 66, doi:10.1145/3158154](https://plv.mpi-sws.org/rustbelt/popl18/)。
- 映射:**近似**。"可扩展的安全性:新库只要满足语义规格就安全"与我们的"服务满足 `WellBehaved` 则定理成立"同一结构
  (语义类型 ≈ 服务义务)。use-after-free ↔ use-after-withdraw,**缺失**(条目 3)。

**目录条目 16:无泄漏与无死锁(leak freedom, deadlock freedom)**
- 一句话:程序结束时没有遗留的资源;所有参与者都不会互相永远等待。
- 形式:连接图(顶点为线程与通道、边为引用、边标签为协议),以进展+保持的方式证明无死锁与无内存泄漏,实例化到高阶二元会话类型语言,
  Coq 机械化 — [Jacobs, Balzer, Krebbers, POPL 2022, doi:10.1145/3498662](https://popl22.sigplan.org/details/POPL-2022-popl-research-papers/1/Connectivity-Graphs-A-Method-for-Proving-Deadlock-Freedom-Based-on-Separation-Logic)
  (**仅摘要/程序页**);后续 LinearActris(POPL 2024)用线性分离逻辑得到无死锁与无泄漏(同一检索,二手)。
- 映射:**近似**。我们的"卸载终止且累加器清空、子 fiber 全部退休"是效应的无泄漏;活性(`Termination.v`、`¬held` 的等待无环)
  是生命周期的无死锁。差别:他们的"无泄漏"是**可达性**意义(无不可达却未释放的资源),我们的是**撤销完整**意义;若资源
  经 `resource` 原语逃出(EDSL 的逃生口),泄漏不在定理内。可补的一句话陈述:"插件到达 Inactive 时,它获取的每个资源都已释放"。

### Inferences
- 我们已证的东西比通常的"无泄漏"强(按 ≃ 回到从未安装),但叙事上缺一个外行熟悉的名字;建议在大性质表中把
  "恢复精确"同时标注为"无泄漏的强形式"。
- 线性/仿射类型路线(RustBelt、LinearActris)给出的是**静态**保证;我们的 EDSL lint 是静态近似、Rocq 定理是动态语义上的,
  中间缺"良类型载荷 ⇒ 满足服务义务"的桥(effects-coeffects.md 课题 A 的方向)。

### Gaps
- 未找到插件/模块热卸载语境下的形式化无泄漏定理(OSGi 类加载器泄漏是众所周知的工程问题,但无形式先例被检索到)。

---

## 汇总目录(一句话 → 映射)

| # | 大性质(一句话) | 正式名称 | 代表来源(形式/实证/设计) | 关键前提 | 我们的对应 |
|---|---|---|---|---|---|
| 1 | 任意不可信代码都破坏不了我的内部不变式 | robust safety | OCPL, OOPSLA 2017(形式, Coq) | 只导出低完整性值;对手同语言、无地址字面量 | 缺失;局部性为近似 |
| 2 | 能碰到的只来自被给的、自建的、经连接递来的 | capability safety / connectivity begets connectivity | Miller 2006(设计);MMT S&P 2010、Devriese 等 2016、Georges 等 2021(形式) | 语言无环境权威 | 近似(键卫生);"权威上界"可补 |
| 3 | 收回之后对方再也碰不到 | revocation / temporal safety | Miller–Yee–Shapiro 2003(设计);OCPL caretaker(形式);Cornucopia S&P 2020(实证) | 所有访问经转发者 | 缺失(撤回后无使用);pid 不复用为近似 |
| 4 | 对正确客户的服务不受恶意客户影响 | defensive consistency | Miller 2006(设计) | — | 近似(失败即缺席) |
| 5 | 限制谁能影响能力的使用 | capability integrity policy | Dimoulas 等 CSF 2014(形式,仅摘要) | 契约 + IFC 类型 | 缺失 |
| 6 | 高级用户做什么,低级用户都看不出差别 | noninterference | Goguen–Meseguer 1982;Rushby 1992 | 安全格/干扰关系 | 缺失;可替换为同类 2-safety;恢复精确 ≈ purge |
| 7 | 没有写权限就改不了数据;权限不自增 | integrity, authority confinement | seL4, ITP 2011(形式, Isabelle) | 初始配置良好 | 近似(L2 + 键卫生) |
| 8 | 分区之间只经允许的通道流动信息 | (intransitive) noninterference | seL4, S&P 2013(形式) | 静态分区、不含时间通道 | 缺失 |
| 9 | 有意放行的秘密不会被利用来放出更多 | (robust) declassification | Sabelfeld–Sands JCS 2009;Myers–Sabelfeld–Zdancewic CSFW 2004 | 类型系统 | 缺失(导出键是降级点) |
| 10 | 回滚后没有依赖已撤销事件的参与者 | no orphans / consistent recovery line | Elnozahy 等 CSUR 2002(综述) | 依赖跟踪 | 精确(provide→resolve 边) |
| 11 | 已发往外部的输出不会被回滚收回 | output commit | 同上 | 稳定存储 | 缺失 |
| 12 | 补偿后语义上等价于从未执行 | compensation correctness / semantic atomicity | Garcia-Molina TODS 1983;KLS VLDB 1990 | 应用给出补偿 | 精确到更强(`recovery_exact`) |
| 13 | 连中止的事务也看不到不一致状态;结果等于某串行顺序 | opacity / serializability | Guerraoui–Kapałka PPoPP 2008 | TM 历史模型 | 近似(不见半卸载依赖)/缺失(原子重配置);与无毛刺相关 |
| 14 | 结果撤销前不撤原因;可按任何相容顺序撤销 | causal safety / causal liveness | 见 reversibility.md | — | CS 精确(边上),CL 不成立 |
| 15 | 良类型程序不会用已释放的内存 | type safety ⇒ memory safety | RustBelt POPL 2018(形式) | unsafe 库满足语义规格 | 近似(结构同);use-after-withdraw 缺失 |
| 16 | 结束时无遗留资源;不会互相永远等待 | leak / deadlock freedom | Jacobs–Balzer–Krebbers POPL 2022(形式) | 线性、无环连接图 | 近似(恢复精确 + 终止;逃生口除外) |

建议优先补的三条(都可一句话讲给外行):
1. **撤回后无使用**(条目 3/15):"插件卸载后,它留下的东西谁也调不动。"可能由现有不变式推出,成本低。
2. **完整性形式的权威上界**(条目 2/7):"一个插件只能改它声明依赖的服务。"seL4 integrity 同形。
3. **不见半卸载依赖**(条目 13):"插件永远不会看到一个拆到一半的依赖。"是无毛刺的一半,有 STM 不透明性作参照。
