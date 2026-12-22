# 声明式协调与配置/部署系统的"大性质"目录

范围:Kubernetes 控制器及其验证/测试(Anvil、Sieve、Acto、Kivi)、配置管理(Rehearsal、Hanappi 等)、IaC(Terraform)、函数式部署(Nix/Guix)、包管理(依赖求解)、CRDT/SEC、自适应系统(控制论)、优雅降级。
不重复 `research/incremental.md` 已写的内容(ESR 公式本体、level-triggered、级联删除、PVC 保护、Recreate/RollingUpdate、构建系统最小性/提前截断)。
映射所用的"我们已有/计划"清单:安全性、活性(静止并 settled)、恢复精确、合流(=静态组装,`Ext/ESR.v`)、局部性(只动依赖锥)、监督者重启次数不影响终态;计划中:可替换性、glitch freedom、事件送达、重载保持状态。
标记:**[全文]** 读过原文相关段落;**[摘要]** 只见摘要/元数据/二手来源;**[记忆]** 未在本轮检索中核实内容,只核实了题目/作者/年份或完全未核实。

## Q1. Anvil 的 ESR 之外:公平性、"稳定"部分、故障下的活性;其他验证控制器;Sieve/Acto 的故障类别蕴含哪些保证

### Takeaway
ESR 的"□"(稳定)部分和"故障有限后停止"的故障模型是我们封闭模型里平凡或缺失的;Sieve 的三类扰动(中间态、陈旧视图/时间旅行、未观察到的状态)和 Acto 的三条操作正确性要求(收敛到期望、回滚到上一个好状态、抵御误操作)各对应一条可一句话说清的大性质,其中"回滚 = 恢复到之前的好状态"与我们的恢复精确/合流基本吻合,"容忍陈旧视图"与"容忍崩溃后任意残留"是我们缺的。

### Cited Findings
- ESR 的三部分在 Sun 的博士论文中被拆为:进展(最终 match)、稳定(match 后不再偏离;图 3.1(b) "first matches d but then deviates" 违反 stability)、外层 □("regardless of its past execution")。若 d 永不停止变化则 ESR 空真。**[全文]** — [Sun, PhD dissertation, UIUC 2025](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- 实际含义:ESR 严格只保证"d 永久不变后的那一次协调",但因外层 □,d 缓慢变化时会给出多次成功协调;作者明说回避"多久算够久"。**[全文]** — [Sun 2025, §3.3](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- 稳定性违反的来源:与其他控制器的冲突交互使集群在 match 后又偏离,这类 bug 被 ESR 排除。ESR 排除了 Sieve 所发现 bug 的 61%(28 个"永不 match"类)与 Acto 所发现 bug 的 75%。**[全文]** — [Sun 2025, §3.3](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- 故障模型:控制器可崩溃重启任意多次,每次离线任意步,崩溃后丢失内存状态、从协调过程开头重来;任何请求可因超时失败。假设:"任意有限次故障,但最终停止",作者类比部分同步("similar in spirit to partial synchrony but for faults")。过强(最多崩溃一次)则保证太弱,过弱(永远崩溃)则活性不可证。**[全文]** — [Sun 2025, §4.1–4.2.3](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- 环境模型:异步网络(无序)、带 MVCC 版本检查的 API server、内置控制器(GC、StatefulSet、DaemonSet)、随时改期望的客户端;TOCTOU(基于陈旧视图发更新)在复合状态机中自然出现;对 ZooKeeper API 的可信模型也假设弱公平("发请求最终得到响应")。**[全文]** — [Sun 2025, §4.2.3, §4.4.1](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- 证明分解:(1) `model ⊨ □desire(d) ⇝ stable_model(d)`(环境最终稳定:无故障、无冲突、d 不变,"largely automated");(2) `stable_model(d) ⊨ any_state() ⇝ □match(d)`。**[全文]** — [Sun 2025, §4.3](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- ESR 之外的安全性:RabbitMQ 控制器证明"副本数永不减少"(防数据丢失的缩容),用归纳不变式("网络中没有减少副本的请求")证明;验证中发现的安全 bug 来自 RabbitMQ 控制器与 K8s GC 的并发交互——仅靠校验规则禁止 desired state 中减少副本仍不够。作者承认 ESR 不排除所有安全违反,安全性通常是控制器特定的;"不可恢复的中间态永不出现"可作为一条安全性陈述,但写出它需要事先知道 bug 的性质。**[全文]** — [Sun 2025, §4.4.2, §4.6](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- Anvil 的可信基:环境模型、shim 层、可信外部 API、验证器/编译器/OS;Acto 对已验证控制器的端到端测试找到一个由不完整的可信 ZooKeeper API 规约(未覆盖 ZooKeeper 误配置)引起的 bug。**[全文]** — [Sun 2025, §4.5–4.6](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- Sieve(OSDI 2022)三类扰动:(1) 中间态(在两次控制器更新之间注入崩溃),(2) 陈旧状态/过去的集群状态,(3) 因漏掉某些状态转移而未观察到的状态;以有无扰动时集群状态演化的差分作为 oracle,找到 46 个安全与活性 bug(35 确认、22 修复),误报率 3.5%。**[摘要+全文]** — [USENIX OSDI'22 页面](https://www.usenix.org/conference/osdi22/presentation/sun);[NSF PAR](https://par.nsf.gov//servlets/purl/10357315);[Sun 2025, ch.5](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- "时间旅行":控制器重连到一个尚未看到某些更新的陈旧 API server,视图退回到它过去观察过的状态;"Controllers are expected to tolerate stale views that lag behind the latest states";MongoDB 控制器在时间旅行后据陈旧状态删除了全部 pod 与卷。**[全文]** — [Sun 2025, §5.2, 图 5.3](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- 未观察状态:维护全部变化历史代价过高,所以控制器应是 level-triggered 的,"decision must be based on the currently observable cluster state (level), not on seeing every single change (edge)";Cassandra 控制器在缩容中漏掉事件而误删卷。**[全文]** — [Sun 2025, §5.2, 图 5.4](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- Acto(SOSP 2023)检查三条"操作正确性"要求:operator (1) 总把应用协调到期望状态;(2) 能通过回滚到之前的好状态从不期望/错误状态恢复;(3) 抵御误操作,阻止其把应用推入错误状态。**[全文,但为 Sun 论文中的转述;Acto 原文未读]** — [Sun 2025, §6](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- Kivi(USENIX ATC 2024;Bingzhe Liu、Gangmuk Lim、Ryan Beckett、P. Brighten Godfrey):把控制器与事件建模为进程,用模型检查穷举其交错;靠在缩小的拓扑上检查来扩展规模;在 Kubernetes 控制器源码中找到两个新问题。**[摘要]** — [USENIX ATC'24](https://www.usenix.org/conference/atc24/presentation/liu-bingzhe);[arXiv 2311.02800](https://arxiv.org/abs/2311.02800)
- 社区层面另有手写的 TLA+ 有界模型(Argo CD、Flux、ACK 的协调循环),作者自述"通过只说明界内无反例,不是关于 Go 代码的证明";另有 FROM 2026 的 TLA+ 轨迹检查多租户集群的工作。**[摘要,非同行评审/工作坊]** — [gecube/ack-tla](https://github.com/gecube/ack-tla);[arXiv 2609.34881](https://arxiv.org/pdf/2609.34881)

### Inferences
- **ESR 的"稳定"在我们这里平凡,但不是因为我们更强,而是因为没有第二个写者**。Anvil 中稳定性违反的来源是别的控制器(GC、StatefulSet)在 match 之后改写状态;演算以 `p` 两两不相交静态排除了"两个 owner",所以没有可比的定理。可以一句话写成大性质"没有别的组件能把一个已 settled 的插件推离它的状态"(**近似**:由 disjoint provision + `quiet` 得到,但未陈述为对外部写者的鲁棒性)。
- **"故障有限次后停止"对应我们监督者的"重启次数/时机不影响终态"**:二者都是"任意有限多次扰动后仍收敛到同一终态"。差别:Anvil 的崩溃丢内存态、从任意残留(`any_state()`)出发;我们的重启是规则内的、走完整撤销。→ **近似**。缺的是"从任意(不满足不变式的)残留状态出发也收敛",即**自稳定**(self-stabilization)意义的恢复。
- Sieve 三类扰动各给出一条大性质:
  1. "在任意两步之间崩溃,重启后仍能收敛"(crash safety of intermediate states)。我们的 `L-Divert` 允许在加载中途转向并精确撤销,恢复精确覆盖"中途撤销",但**没有崩溃(丢失运行时状态,如 `acc`)的模型** → 近似/缺失。注意:Cordis 运行时若崩溃,撤销日志本身丢失,恢复精确无从谈起;这条若要做需要持久化 `acc` 或幂等的 disposer。
  2. "控制器容忍陈旧视图/时间旅行"。我们的规则读的是原子的当前全局状态,不存在缓存视图 → **缺失**。最接近的是 incremental.md 已提的"target 转向后在途 `L-Step` 仍落地"(有界的旧视图执行)。
  3. "漏看中间转移不影响结果"(level-triggered 的定理形式)。我们 `target` 只读当前状态,且 `dynamic_agree` 说终态只取决于幸存组件集合,与中间出现过什么无关 → **精确(作为推论)**,可单独陈述为"历史无关性"(history independence):两段编排输入序列只要幸存组件序列相同,终态一致。
- Acto 的 (2)"回滚到上一个好状态" = 把期望状态改回去后系统回到原来的状态。在演算中是"插入 c 再 dispose c,等价于从未插入"——恢复精确(服务状态)+ 合流(整体终态)→ **精确**。Acto 的 (3)"拒绝会导致错误状态的误操作" = 准入控制/输入校验 → **缺失**(`O-Insert` 的前提只排除 provision 冲突,不排除"会失败"的插件;errors/ 视图把失败记为终态而不是拒绝)。
- Anvil 的控制器特定安全性(单调量永不减少)提示一类我们没写的大性质:**单调安全**("某个插件的某个服务在期间内从不消失")。对 dsh 有意义的一句话版:"重载一个插件时,不依赖它的插件提供的服务从不中断"——这其实是局部性的时间版本(局部性说终态只动依赖锥;时间版说**途中**锥外的绑定从不被撤)。**近似**:需要检查局部性定理是否覆盖中间状态。

### Gaps
- Acto 原文(Gu 等,SOSP 2023)未直接打开,其 oracle(一致性 oracle、差分 oracle)的精确定义只见 Sun 论文转述。
- Kivi 检查的具体性质(例如是否包括控制器之间的振荡、滚动更新中的可用性下限)只看到摘要,未核实。
- 未找到除 Anvil 外对 K8s 控制器做演绎式活性证明的同行评审工作;"Kube-verify" 未找到对应文献。

## Q2. 配置管理与 IaC:幂等、收敛、确定性、可交换/保持;Terraform 漂移与"plan = apply"

### Takeaway
配置管理领域的形式化大性质有三条:确定性(依赖允许的任意顺序结果相同)、幂等(再跑一次不变)、收敛(到达期望后再以任意顺序执行也**一刻都不离开**);Hanappi 等给出"两两保持 ⇒ 全局收敛"的定理,结构上正对应我们"服务两两可交换假设 ⇒ 合流"。Terraform 的"plan 等于 apply"与漂移检测只是工程机制,无形式保证,官方文档明说做不到。

### Cited Findings
- Rehearsal(Rian Shambaugh、Aaron Weiss、Arjun Guha,PLDI 2016,Distinguished Artifact Award):对 Puppet 做可靠、完备、可扩展的确定性(determinacy)分析,化为可判定的 SMT 公式,并复用该分析检查幂等性。论文立场:配置很容易非确定,也很容易写出不幂等的 manifest。**[摘要]** — [arXiv 1509.05100](https://arxiv.org/abs/1509.05100);[PLDI'16 页面](https://pldi16.sigplan.org/details/pldi-2016-papers/32/Rehearsal-A-Configuration-Verification-Tool-for-Puppet)。(确定性的精确定义——"所有与依赖图一致的资源顺序在所有输入上产生同一结果"——是 **[记忆]**,本轮未从全文核实。)
- Hanappi、Hummer、Dustdar,"Asserting Reliable Convergence for Configuration Management Scripts",OOPSLA 2016,Distinguished Paper,DOI 10.1145/2983990.2984000。**[全文]** — [PDF](https://dsg.tuwien.ac.at/Staff/sd/papers/OOPSLA_2016_O_Hanappi.pdf);[SPLASH'16](https://2016.splashcon.org/details/splash-2016-oopsla/42/Asserting-Reliable-Convergence-for-Configuration-Management-Scripts)。要点:
  - 模型:动作 `a : S → S × {⊤,⊥}`,假设确定、原子(不建模部分执行,但重跑被中断的动作会出现额外变化,因而可被测出)。
  - 定义 2/3:幂等 `a = a ▷ a`;幂等动作的序列不一定幂等。
  - 定义 4/6(收敛):对任何使 `c_π1(s) = (s′,⊤)` 的 s,以任意执行顺序 π2 重跑时,**每个前缀**都保持 `(s′,⊤)`——"does not (even temporarily) leave this state on re-executions";允许脚本多次以 ⊥ 失败地重跑,直到某次成功到达目标。定理 1/2:收敛 ⇒ 幂等。
  - 定义 5(规格幂等)与 6 显式量化"重跑可以用不同的执行顺序"。
  - 定义 7(保持):b 保持 a 当且仅当任何满足 a 的状态经 b(无论成功失败)后仍满足 a;等价写作 `a ▷ b ▷ a = a ▷ b`。定理 3:若每个资源幂等,且保持其祖先和无关资源,则配置收敛;引理 1:任何成功执行结束时满足每个资源。从"全部执行顺序"(线性扩展计数为 #P 完全)约化到两两检查。
  - 工具基于 Puppet,在已知有问题的脚本中检出幂等/收敛问题,并在大规模随机样本中发现新 bug。
- Terraform:保存的计划通过 `terraform plan -out` 生成、`terraform apply <FILE>` 应用;HCP Terraform 在保存的计划确认前若有别的 run 已 apply 或状态被修改,就**自动丢弃**该计划(即用"作废"而不是"重算"保证计划不陈旧);refresh-only 模式只更新状态文件而不动基础设施,用于把漂移(带外修改)吸收进状态;HCP 文档写明"cannot guarantee that a plan in this mode will produce no changes"。**[文档]** — [HCP Terraform run modes and options](https://developer.hashicorp.com/terraform/cloud-docs/run/modes-and-options);[refresh-only 教程](https://developer.hashicorp.com/terraform/tutorials/cli/refresh);[HashiCorp 漂移博客](https://hashicorp.com/de/blog/detecting-and-managing-drift-with-terraform)

### Inferences
- **确定性(Rehearsal)= 我们的合流**,精确对应:二者都说"依赖允许的任意调度给出同一终态"。差别:Rehearsal 的单位是一次 manifest 应用,我们的单位是一整段编排执行,并且还说明这个终态等于静态组装。
- **Hanappi 的收敛比 ESR 多一条"重跑不离开(even temporarily)"**。我们的对应:quiet 状态没有生命周期规则可用(平凡);但"重跑"在演算里的对应物是 `O-Restart`——对一个 settled 插件重启,会先完整卸载再加载,**会暂时离开**。所以 Hanappi 意义的收敛在 restart 下**不成立**,成立的只是"重启后回到 ≃ 原状态"(由合流/监督者性质得到)。这是一条值得写明的设计取舍:我们的重启是 Recreate,不是幂等的"重新应用"。→ 幂等:**近似**(终态意义上成立,轨迹意义上不成立)。
- **两两保持 ⇒ 全局收敛 ↔ `HCom`/`HRI` ⇒ 合流**:结构同构,都是"把对所有交错的全称约化到资源/操作对的局部条件"。Hanappi 的保持只要求"b 不破坏 a 的满足",是**单向**、**语义**(满足谓词)的;我们的 `HCom` 是双向的交换律。可以考虑能否把我们的假设弱化为单向的"保持"形式——在只关心 settled 谓词(而非精确状态 ≃)的场合。→ **近似**,并且是一个可能的研究方向。
- Hanappi 的"允许以 ⊥ 失败多次,重跑直到成功"= **重试下的收敛**。我们 `Fail` 是终态、不自动重试(DESIGN 差异 f),监督者在外部重启——"监督者重启次数不影响终态"与此**近似**;缺的是"部分执行(非原子操作中途失败)后重跑仍收敛",因为我们的操作是原子的。
- "plan = apply"(预览忠实)在我们的演算里没有对应定理,但有一个自然的版本:**在执行编排输入之前,可以静态算出将被重载的插件集合(依赖锥),且实际执行恰好只动这些插件**。这是局部性加上"锥可静态计算",一句话:"dsh 能在 reload 前告诉你哪些插件会重启,而且说得准"。→ **近似**(局部性给上界;"恰好"即下界未必已证)。Terraform 靠"状态被改就作废计划"保证,我们的对应是编排输入串行化。
- 漂移检测(带外修改被发现并纠正)需要开放环境;演算封闭,**缺失且范围外**。若 Cordis 的服务状态可被插件以外的东西改动(如用户直接改配置文件),那就是漂移,演算不覆盖。

### Gaps
- Rehearsal 全文定义未读到(PDF 解析未做),确定性与幂等的精确定义标为记忆。
- 未查 CFEngine(Burgess 的 convergent operators/promise theory)的原始文献;Hanappi 引用的 [10](收敛概念来源)未核实是哪篇。
- 未找到对 Ansible/Chef 幂等性的形式化证明(只见测试类工作)。
- 未找到对 Terraform "plan = apply" 的任何形式化。

## Q3. Nix/Guix 与包管理器:纯粹性、可复现、原子升级、回滚、多版本共存、GC 安全;依赖求解的可靠/完备/最优

### Takeaway
Nix/Guix 的大性质("升级要么全成要么全不成"、"随时回到上一代"、"多版本共存互不干扰"、"GC 不删仍被引用的东西")都是设计保证,靠"存储只增不改 + 一次符号链接切换"实现,无机械证明;依赖求解的可安装性在 Debian 式元数据下是 NP 完全的,其根源(析取依赖与冲突)在我们的演算里不存在,这正是我们能证明"活跃集合唯一"的原因。

### Cited Findings
- Dolstra、Hemel,"Purely Functional System Configuration Management",HotOS 2007:新配置的激活是原子的,不覆盖旧配置的任何东西,因而支持回滚。**[摘要/搜索摘录]** — [USENIX HotOS'07](https://www.usenix.org/legacy/events/hotos07/tech/full_papers/dolstra/dolstra_html)
- Dolstra、Löh,"NixOS: A Purely Functional Linux Distribution",ICFP 2008;扩展版加 Nicolas Pierron,JFP 20(5–6), 2010, pp. 577–615:用 Nix 从模块化、纯函数式规格构建整个系统配置。**[摘要]** — [ICFP 2008 录用页](https://www.icfpconference.org/icfp2008/accepted/59.html);[JFP](https://cambridge.org/core/journals/journal-of-functional-programming/article/nixos-a-purely-functional-linux-distribution/C1ACBA2A51D2E5466820F5B5086EA2CE)
- Courtès,"Functional Package Management with Guix",arXiv 1305.4584(2013,European Lisp Symposium):建在 Nix 底层构建部署层之上,特性包括事务性升级与回滚、非特权包管理、每用户 profile、垃圾回收。**[摘要]** — [arXiv 1305.4584](https://arxiv.org/abs/1305.4584)
- Dolstra 博士论文 "The Purely Functional Software Deployment Model"(Utrecht, 2006)。**[只核实了题目与年份]** — [Guix 博客转载条目](https://guix.gnu.org/blog/2006/purely-functional-software-deployment-model)。以下内容为 **[记忆]**,未在本轮核实:论文主张"完整部署"(以闭包保证运行时不缺依赖)、"非干扰"(不同版本住在以输入哈希命名的不同路径)、GC 安全(以保守的哈希扫描找出运行时引用,根可达的不删)。
- Mancinelli、Boender、Di Cosmo、Vouillon、Durak、Leroy、Treinen,"Managing the Complexity of Large Free and Open Source Package-Based Software Distributions",ASE 2006, pp. 199–208, DOI 10.1109/ASE.2006.49;EDOS 系列结果:Debian 式元数据下"给定包在给定仓库中是否可安装"是 NP 完全的,对 Maven、OSGi 这类较弱元数据亦然。**[摘要+二手]** — [Leroy 主页 PDF](https://xavierleroy.org/publi/edos-ase06.pdf);[Mancoosi:From EDOS to Mancoosi](https://arxiv.org/pdf/0811.3620);[distcheck MSR 2015](https://upsilon.cc/zack/research/publications/distcheck-msr-2015.pdf)
- 升级问题(满足约束且按目标函数最优)用 MILP/SAT 求解。**[摘要]** — [Handling software upgradeability problems with MILP solvers, arXiv 1007.1020](https://arxiv.org/pdf/1007.1020)

### Inferences
- **原子升级**("切换要么完全是旧的,要么完全是新的,外界看不到混合")在我们这里**缺失**,而且演算刻意不是这样:重载走"依赖锥先按秩卸载再加载",途中存在部分插件未加载的可观察状态。Nix 能原子,是因为新旧闭包同时存在,只翻一个指针;我们每键一个绑定(incremental.md 的 RollingUpdate 讨论)。一句话的弱化版本可以做:"重载期间,任何观察者看到的是**某个一致的**插件集合的部分组装"——这就是计划中的 glitch freedom 的部署版本。→ 缺失,与 glitch freedom **近似**。
- **回滚**("随时能回到上一代,结果与当初一样"):我们有"撤销 = 从未安装"(恢复精确)和"终态只由插件集合决定"(合流),合起来得到"把插件集合改回旧集合,终态 ≃ 旧终态",即**以重算实现的回滚**。→ **精确(终态意义)**;Nix 的回滚是 O(1) 切换、不重算,这一点无对应。
- **多版本共存/非干扰**:缺失(每键一个绑定,`p` 两两不相交)。
- **GC 安全**("还被引用的不删"):对应 `unload_waits`(提供者等依赖者全部离开),incremental.md 已与 PVC 保护对照,这里不再展开 → 近似。反方向"**不再被引用的最终被删**"(GC 完备性/无泄漏)在我们的对应是:dispose 后其效应全部撤销,活性保证撤销跑完 → 近似(我们是主动卸载,不是可达性回收)。
- **闭包完整/不缺依赖**("运行时永远找不到缺失的依赖"):`begin_requires_deps`、`provider_outlives` → **精确**。
- **纯粹性/可复现**("同样输入,同样输出,与机器上已有什么无关"):我们的合流说终态只取决于插件集合(与调度、历史无关),但插件效应可以读写共享服务状态,不是"只依赖声明输入";若加一条"插件只能通过声明的键影响/被影响"(效应封闭),就得到 Nix 式纯粹性的类比。→ **近似**;"插件只能碰它声明的键"若未单独陈述,可作为一条大性质补上(可能已隐含在局部性里)。
- **依赖求解**:我们的组件静态声明确定的键集,无版本、无析取、无冲突声明,所以"可加载集合"是单调不动点、唯一(`fix_unique`)——NP 完全性的两个来源都不存在。一句话:"给定插件集合,哪些能加载是唯一确定的,无需求解器、无需选择"。→ 这是我们**已有但未作为大性质宣传**的一条(**精确**,对照"求解可靠+完备+无歧义")。若将来 Cordis 引入可选依赖(`Ext/Optional.v`)或版本范围,唯一性与可判定代价要重新看。

### Gaps
- Dolstra 2006 论文的具体性质陈述未打开核实;OSTree、transactional-update、apt/dpkg 的事务性与崩溃一致性本轮未检索,无可引用来源。
- OPAM 求解器(CUDF、Abate 等)的可靠/完备/最优声明本轮未核实。
- 未找到任何对 Nix 原子升级或 GC 安全的机械证明。

## Q4. CRDT 与最终一致性作为"收敛"型保证的来源

### Takeaway
强最终一致性(SEC)——"收到同样更新集合的副本处于等价状态,无论更新次序"——与我们的合流(终态只依赖插件集合,与插入/调度次序无关)是同一形状的大性质;CRDT 文献的充分条件(半格单调或操作可交换)对应我们的服务交换假设,并且已有 Isabelle 机械证明,可作直接参照。

### Cited Findings
- Shapiro、Preguiça、Baquero、Zawirski,"Conflict-Free Replicated Data Types",SSS 2011,LNCS 6976, pp. 386–400:定义 SEC,给出收敛的充分条件(半格中的单调性和/或可交换性),满足者即 CRDT;作者称无冲突性在任意多故障下保证安全与活性,副本以自稳定的方式收敛。**[摘要]** — [Springer](https://link.springer.com/doi/10.1007/978-3-642-24550-3_29);[PDF](https://www.cs.tufts.edu/~nr/cs257/archive/marc-shapiro/CRDTs_SSS-2011.pdf)
- Gomes、Kleppmann、Mulligan、Beresford,"Verifying Strong Eventual Consistency in Distributed Systems",PACMPL 1(OOPSLA), Article 109, 2017(Distinguished Paper + Artifact):Isabelle/HOL 框架,含网络模型以避免早先机械证明中的问题;抽象收敛定理给出 SEC 的形式定义;首次机械证明 RGA、OR-Set、增减计数器的正确性;证明收入 AFP。**[摘要]** — [arXiv 1707.01747](https://arxiv.org/abs/1707.01747);[crdt-isabelle](https://github.com/trvedata/crdt-isabelle)

### Inferences
- SEC = "最终送达"(活性:每个更新最终到达每个副本)+ "收敛"(安全:送达集合相同 ⇒ 状态相同)。我们的对应:**收敛 ↔ `dynamic_agree`/`static_assembly`(精确,形状相同)**;**最终送达 ↔ 计划中的"事件送达"**,可借用 Gomes 等把"送达"写成网络模型公理、把收敛写成与送达次序无关的抽象定理的分解方式。
- CRDT 的充分条件是"并发操作可交换";我们的 `HCom`/`HRI` 也是交换型的,但多了 LIFO 撤销(逆操作)。CRDT 一般不支持撤销任意一个更新(OR-Set 的 remove 只针对观察到的 add)。→ "撤销一个插件的全部效应后等于从未发生"(恢复精确)是 CRDT 文献中少见的,值得在比较中强调。
- "自稳定方式收敛"对应 Q1 中我们缺的"从任意残留出发收敛"。

### Gaps
- 未检索"可撤销 CRDT"(undo in CRDTs)的专门文献,无法判断是否有与恢复精确对应的定理。

## Q5. 自适应/自主系统(MAPE-K、控制论):稳定、调节时间、超调,是否适用于插件协调(无振荡/无抖动)

### Takeaway
控制论式自适应软件声称的保证是稳定性、零稳态误差、调节时间、超调、鲁棒性,均在"对被控软件的模型假设"之下;对插件协调,能平移的是"不振荡(不抖动)"和"有界调节时间",前者我们已有(终止),后者有步数上界但未作为大性质陈述;超调对应"多余的加载/卸载",即 incremental.md 中的最小性,仍缺失。

### Cited Findings
- Filieri、Hoffmann、Maggio,"Automated Design of Self-Adaptive Software with Control-Theoretical Formal Guarantees",ICSE 2014:全自动合成自适应控制器,使控制论方案"及其形式性质"适用于广泛的软件自适应问题。**[摘要]** — [Imperial Spiral](https://spiral.imperial.ac.uk/entities/publication/69074389-0cd8-4d45-bd17-90f7779e96ee)
- Filieri、Hoffmann,多目标控制,ESEC/FSE 2015。**[摘要]** — [PDF](https://cs.unibg.it/esecfse_proceedings/fse15/p13-filieri.pdf)
- Filieri、Maggio 等,"Software Engineering Meets Control Theory"(SEAMS 2015):控制器在关于运行条件的精确假设下给出关于其有效性与行为的形式保证;多数直接套用控制论结果的尝试范围有限。**[摘要;venue 按我记忆为 SEAMS 2015,本轮搜索未确认]** — [academia.edu 条目](https://www.academia.edu/172800332/Software_Engineering_Meets_Control_Theory)
- Shevtsov、Berekmeri、Weyns、Maggio 的系统综述(IEEE TSE 2018,**[venue/年份为记忆]**)把"考虑哪些控制器保证"列为研究问题,并指出形式性质的证明常被忽视。**[摘要]** — [Lund 记录](https://lup.lub.lu.se/record/4249347)
- arXiv 2108.08139 给出带稳定性、超调、调节时间保证的设计并移植到 C。**[摘要]** — [arXiv 2108.08139](https://www.arxiv.org/pdf/2108.08139)

### Inferences
- "**无振荡/无抖动**"(flapping-freedom):一旦输入停止,系统不会在加载/卸载之间来回摆动。我们由 `termination`(任意调度强正规化;后改为 `TermWF.v` 的 `termination_wf`)直接得到 → **精确**。值得作为大性质单独写:Kubernetes 文档承认集群可能永不稳定,控制论需要稳定性证明,而我们是"不需要公平性的稳定"。
- "**调节时间**":`Termination.v` 的秩上界 `Rb` 给出步数上界 → **近似**(有界但未以"每次输入后至多 f(锥大小) 步"的形式陈述)。一句话版本:"一次 reload 引起的工作量只与受影响的依赖锥大小成正比"——这是局部性 + 终止的代价版本。
- "**超调**":多做的加载/卸载(一个插件被 divert 多次)。对应最小性,incremental.md 已列为缺失,这里只记其控制论名称。
- "**零稳态误差**" = 终态等于静态组装 → 精确(就是合流)。
- 控制论保证依赖被控对象模型的准确性(鲁棒性裕度);我们的对应是 `Revertible`、`ConfHyps` 等服务假设,假设不成立时无保证 → 一条可写的"鲁棒性"缺口:服务假设部分违反时终态偏离多少,无定理。

### Gaps
- 未检索 MAPE-K 形式化(如 ActivFORMS、运行时模型检查)给出的保证;SimCA 本轮未核实。

## Q6. 降级保证:优雅降级、部分可用

### Takeaway
优雅降级的经典形式化是 Herlihy–Wing 的"放松格":故障越多,满足的规格越弱但仍有规格。我们按视图记录失败(`vstatic_assembly`)与局部性合起来,几乎就是一个两层的放松格:"一个插件失败只拖垮依赖它的插件,其余插件的终态与没有它时一样",这条值得作为大性质明确写出。

### Cited Findings
- Herlihy、Wing,"Specifying Graceful Degradation",IEEE TPDS 2(1), 1991, pp. 93–104, DOI 10.1109/71.80192:放松格(relaxation lattice)是由约束集参数化的规格格,约束越强规格越严;用于描述容忍站点崩溃、网络分区、时序异常、同步冲突、安全破坏的程序。**[摘要]** — [Crossref 记录](https://vufind.lboro.ac.uk/PrimoRecord/cdi_crossref_primary_10_1109_71_80192)
- Sun 论文指出 Acto 的第 (3) 条要求是阻止误操作把应用推入错误状态(一种"不让局部错误扩散"的要求)。**[全文转述]** — [Sun 2025, §6](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)

### Inferences
- **故障隔离/部分可用**:"插件 X 失败时,不(传递)依赖 X 的插件照常加载,且其终态 ≃ X 不存在时的终态"。由 errors/ 的视图记录失败 + 局部性(依赖锥)应可得到 → **近似**(若尚无一条把二者合起来的定理,这是低成本的补充)。
- 放松格视角:规格层级"全部插件加载" ⊒ "除失败插件的上闭包外全部加载" ⊒ …,每层由失败集合参数化。这给出把 `static_assembly`(无失败前提)与 `vstatic_assembly`(带失败)统一陈述的方式。
- 反方向,"降级后恢复":失败插件被 `O-Reset` 后,系统回到无失败的终态 → 由合流 + 恢复精确得到,**近似**。

### Gaps
- 未检索微服务/云原生的"部分可用"形式化(如断路器、舱壁)的同行评审文献。

## 汇总目录(一句话大性质 → 来源 → 形式名 → 假设 → 与我们的映射)

| # | 一句话陈述 | 来源(形式/经验/设计) | 形式名 | 关键假设 | 映射 |
|---|---|---|---|---|---|
| 1 | 期望不变后,系统最终达到并一直保持期望状态 | Anvil(形式,Verus) | ESR `□desire(d) ⇝ □match(d)` | 弱公平;故障有限;冲突最终停止 | 精确(`Ext/ESR.v`,有限版本,无需公平) |
| 2 | 达到期望后不会被别的组件推离 | Anvil(形式) | ESR 的"稳定"部分 | 其他控制器冲突最终停止 | 近似(静态排除第二写者,未陈述为鲁棒性) |
| 3 | 任意有限次崩溃后仍收敛,崩溃丢内存态 | Anvil(形式) | 故障下的活性 / "faults eventually stop" | 崩溃从协调开头重来 | 近似(监督者重启无关性);"从任意残留出发"缺失 |
| 4 | 在任意两步之间崩溃都能恢复 | Sieve(经验) | crash safety of intermediate states | — | 近似(`L-Divert`+恢复精确);崩溃丢 `acc` 的情形缺失 |
| 5 | 看到陈旧/回退的视图也不做错事 | Sieve(经验) | stale-view / time-travel tolerance | — | 缺失(规则读原子当前状态) |
| 6 | 漏看中间变化不影响结果 | Sieve(经验)、K8s 设计 | level-triggered / history independence | — | 精确(`target` 只读当前状态 + `dynamic_agree`),宜单独陈述 |
| 7 | 把期望改回去,系统回到原来的状态 | Acto(经验) | rollback/undo correctness | — | 精确(恢复精确 + 合流) |
| 8 | 误操作被拒绝,不会把系统推入错误状态 | Acto(经验) | misoperation resilience / admission | — | 缺失 |
| 9 | 某个关键量(副本、服务存在)途中从不倒退 | Anvil RabbitMQ(形式,控制器特定) | 单调安全不变式 | — | 近似/待查:局部性是否覆盖中间状态 |
| 10 | 依赖允许的任何执行顺序给出同一结果 | Rehearsal(形式,SMT 判定) | determinism / determinacy | 资源语义可建模 | 精确(合流) |
| 11 | 再执行一次不改变任何东西 | Rehearsal、Hanappi(形式/测试) | idempotence `a = a▷a` | 动作确定、原子 | 近似(终态意义成立;`O-Restart` 轨迹上不成立) |
| 12 | 达到期望后,以任何顺序重跑都一刻不离开 | Hanappi(形式定义+测试) | convergence(定义 6) | 同上 | 部分:quiet 下平凡;restart 下不成立(Recreate 取舍) |
| 13 | 两两不冲突 ⇒ 整体收敛 | Hanappi 定理 3(证明) | pairwise preservation ⇒ convergence | 资源幂等;保持祖先与无关者 | 近似(`HCom`/`HRI` ⇒ 合流,同构;对方是单向语义条件) |
| 14 | 失败后反复重跑最终成功收敛 | Hanappi(定义),配置管理设计 | convergence under retry | — | 近似(监督者);非原子部分执行缺失 |
| 15 | 预览说会改什么,执行就恰好改这些 | Terraform(设计,文档承认无保证) | plan/apply faithfulness | 状态未被并发修改(否则作废) | 近似(局部性给上界,恰好性待证) |
| 16 | 带外修改会被发现并纠正 | Terraform、K8s(设计) | drift detection/correction | 开放环境 | 缺失,范围外 |
| 17 | 升级要么全成要么全不成,看不到新旧混合 | Nix/Guix(设计) | atomic upgrade | 只增存储 + 指针切换 | 缺失;与计划中的 glitch freedom 近似 |
| 18 | 能回到上一代,结果与当初相同 | Nix/Guix(设计) | rollback | 旧代未被 GC | 精确(终态意义:恢复精确+合流);O(1) 切换无对应 |
| 19 | 多版本同时存在互不干扰 | Nix/Guix(设计) | non-interference | 哈希命名路径 | 缺失(每键一绑定) |
| 20 | 运行时永远不缺依赖 | Nix(设计) | closure completeness | — | 精确(`begin_requires_deps`、`provider_outlives`) |
| 21 | 仍被使用的东西不被回收;不再使用的最终被回收 | Nix GC(设计)、K8s finalizer | GC safety / liveness | — | 近似(`unload_waits`;卸载活性) |
| 22 | 同样输入得到同样结果,与已有环境无关 | Nix/Guix(设计+经验) | purity / reproducibility | 构建沙箱 | 近似(合流);"只能碰声明的键"可补为定理 |
| 23 | 哪些插件能装上由声明唯一确定,无需求解 | 对照 EDOS:一般情形 NP 完全(形式) | installability / solver soundness+completeness | 无析取、无冲突 | 精确(`fix_unique`),宜作为大性质宣传 |
| 24 | 收到同样更新的副本状态相同,与次序无关 | CRDT(形式,Isabelle) | SEC = 最终送达 + 收敛 | 操作可交换/半格单调 | 收敛精确(合流);送达对应计划中的事件送达 |
| 25 | 输入停止后不来回抖动 | 控制论(形式,对模型) | stability / no flapping | 被控对象模型 | 精确(`termination`,无需公平) |
| 26 | 每次变化后在有界时间内安定 | 控制论 | settling time | 同上 | 近似(`Rb` 上界;未按锥大小陈述) |
| 27 | 不做多余的来回 | 控制论 | overshoot ↔ 最小性 | — | 缺失(见 incremental.md 课题 D) |
| 28 | 故障越多保证越弱,但总有保证;失败只拖垮依赖它的部分 | Herlihy–Wing(形式框架) | graceful degradation / relaxation lattice | — | 近似(errors/ 视图 + 局部性,宜合成一条定理) |

### 最值得补的(按成本/价值)
1. #6 历史无关性、#23 无需求解的唯一可加载集合、#25 无抖动:已蕴含,只需陈述——对外最好讲。
2. #28 故障隔离(失败只影响上闭包,其余 ≃ 无它时):errors/ + 局部性的合成,小。
3. #9 / #15 局部性的时间版与"恰好"版:"reload 时锥外服务途中从不中断""预告的重启集合准确"。
4. #13 把 `HCom` 弱化为 Hanappi 式单向保持(对 settled 谓词):研究性,中。
5. #3/#4/#5 崩溃丢状态、从任意残留收敛、陈旧视图:需要扩模型,大;与 failures.md 的范围划分一起决定。
