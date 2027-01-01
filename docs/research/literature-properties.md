# 相关研究保证的大性质：对照、缺口与先后

日期：2026-12-12。对照对象：`Summary.v` 的四条（安全、活性、恢复精确性、合流），[docs/properties/LOCALITY.md](../properties/LOCALITY.md) 的波及范围（L1–L5、F、C-loc、Live-loc、Rec-loc、M0–M3），以及 [docs/properties/PROPERTIES.md](../properties/PROPERTIES.md) 计划中的 P1 可替换性、P2 无毛刺、P3 事件投递、P4 重载保留状态。

材料来自五份调研笔记（2026-12-22 已删去，最后见于提交 5705da6 的 `research/research_notes/相关研究保证的大性质/`；本报告已改正其中的错误），覆盖九个领域：动态软件更新、组件模型与动态重配置、插件与模块系统、结构化并发与监督、反应式/增量计算/构建系统、声明式协调与部署、对象能力与隔离、信息流、可逆计算与补偿。已有报告写过的系统介绍不重复，只在映射时引用：[README.md](README.md)、[components-dsu.md](components-dsu.md)、[incremental.md](incremental.md)、[concurrency.md](concurrency.md)、[reversibility.md](reversibility.md)、[isolation.md](isolation.md)、[locality.md](locality.md)。

"大性质"指能用一句话向不读证明的人讲清楚的保证。笔记中凡是关于本仓库的说法（"按构造成立""由某定理推出""某定理已有"），都在 `theories/` 与两份设计文档里核对过；核对不了的标为**推测**。文献的核实程度沿用笔记的标注，不升级，记号见参考文献一节开头。

> **更正（2026-12-13）。** B/C/D 组精读发现本报告有几处说法不准：机密性并非空白（`closure_state` 等已给出终态无干扰）；`value_moves` 限制的是许可而不是权威；`recovery_exact` 推出 KLS 正确性只在 ≃ 为相等时成立；Padovani 的 lock freedom 不要求公平性。详见 [B、C、D 组精读综合](close-reading-bcd/README.md) 第 2 节。

## 简短的回答

1. **九个领域的大性质可以归成十族，我们的覆盖面集中在四族：** 依赖存在、终态唯一、撤销精确、波及范围。这四族里，我们的定理比文献普遍更强：文献多是设计目标或经验结论，形式证明的也多只对某个算法或某次更新成立；我们对任意调度、任意输入历史成立。
2. **真正缺的集中在另外四族：**
   - 过程中的一致性：原子升级、批次原子、多输入下的可串行化视图；
   - 替换与演化：精化式（不对称）替换、全抽象的另一半、接口随版本变化；
   - 事件投递：顺序这一维、订阅区间的边界；
   - 机密性：插件能学到什么。

   崩溃丢状态、陈旧视图、自稳定这类故障模型的扩展也缺，但都要先扩模型。
3. **有八九条其实已经由现有定理蕴含，只差写成具名推论或在对外表述里点名。** 最值得先写的三条：
   - **撤回后无使用**："插件卸载后，它留下的东西谁也调不动。"由 `withdraw_waits`、`withdraw_no_items` 与 `load_step` 的 pid 检查拼出。
   - **权威上界**："插件只能改它声明的服务。"`value_moves` 已是单步形式。
   - **能卸干净**：PROPERTIES.md 第 5 节已提出。
4. **笔记里有四处把已证的东西列成了缺口：**
   - 故障隔离（"失败只拖垮依赖它的部分"）是 `FailAbsent.v` 的 `fail_absent`、`fail_two`；
   - "重载时锥外服务途中不中断"是 `reach_L1` 加 `state_frame`（后拆为 `owner_frame`、`free_frame`）；
   - "一个发散插件会不会挡住别人稳定"由 `LiveLoc.v` 回答；
   - 历史无关性就是 `dynamic_agree` 本身。
5. **术语有四处冲突，对外使用时必须注明取哪一义：**
   - glitch-free：TC39 指"不做多余计算"，FRP 指"看不到新旧混合值"；
   - minimality：构建系统指"最少重算"，pub/sub 指"不投给不匹配者"；
   - exactly-once：单进程里可证，分布式里要去重状态；
   - non-interference：信息流里指机密性，Nix 里指多版本共存互不影响。

## 1. 对照总表

"我们的对应"一栏取五个值：

- **精确**：已有定理，陈述形状相同；
- **已蕴含未陈述**：由现有定理或按构造成立，还没有具名定理，或者有定理但没有以这个说法出现；
- **近似**：有相关定理，但范围、前提或强度不同；
- **缺失**：模型能表达，没有定理；
- **模型外**：要先扩模型。

证据强度：形式（纸面或机械化证明）、模型检测、经验、设计（文档或规范声称）。出处的核实程度在参考文献里。

### 1.1 依赖存在与唯一性

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 闭包完整 | 运行时永远不缺依赖 | Nix（设计）；类型安全链接，Glew–Morrisett（形式） | **精确**：`begin_requires_deps`、`provider_outlives` |
| 被使用者不卸 | 还在被用的东西不会被拆掉 | Linux 模块计数、Emacs `require`（设计，实现有竞态）；Nix GC 安全（设计）；K8s finalizer | **精确**：`withdraw_waits`、`unload_waits`，是证出来的 |
| 无孤儿 | 回滚以后，没有参与者依赖一个已被撤销的事件 | 回滚恢复综述，Elnozahy 等（综述） | **精确**（provide→resolve 边）：守卫事前阻止孤儿，不是事后检测。数据层面的孤儿由 `Hind` 假设处理 |
| 唯一提供者 | 所有依赖者对同一个接口看到同一个提供者 | OSGi class space consistency（规范要求）；Rust coherence（编译器检查） | **精确**：`WF.wf_disjoint`。OSGi 允许多提供者再加约束，我们直接禁止 |
| 版本数有界 | 同一模块同时至多 N 个版本 | Erlang 至多两个，第三个到来时杀掉滞留进程（设计） | **已蕴含未陈述**：由 `wf_disjoint`，同一键同时至多一个提供者，N = 1。代价是更新必须先拆后建 |
| 解析可靠且无歧义 | 哪些插件能装上，由声明唯一确定，不需要求解器 | 包管理：一般情形下可安装性 NP 完全（Mancinelli 等，形式） | **精确**：`Confluence.fix_unique`、`active_iff`，`Predict.v` 的 `predict_settled`、`predict_static`。NP 完全的两个来源（析取依赖、冲突声明）在演算里不存在 |
| 更新后类型安全 | 更新不会因新旧表示混用而出类型错 | Proteus 的 con-freeness（形式）；Jvolve（设计+验证器） | **近似**：键与服务状态的类型不随版本变，混用不会发生；接口随版本变化这一维**模型外** |

### 1.2 活性与稳定

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 无死锁 | 不会互相永远等待 | Kobayashi、Padovani 的按 level 类型系统（形式）；连接图，Jacobs 等（形式） | **精确**：`summary_live`，等待关系在 `Waits.v`（`waits_above`、`rank_progress`）。与 level 排序同源，由运行时守卫而不是类型强制 |
| 最终稳定 | 期望不变以后，系统最终达到并一直保持期望状态 | Anvil 的 ESR（形式，Verus，要弱公平） | **精确**：`Ext/ESR.v` 的 `esr`，不需要公平性 |
| 无抖动 | 输入停下以后，不会在加载与卸载之间来回摆 | 控制论式自适应软件的稳定性（形式，对被控模型） | **已蕴含未陈述**：就是 `termination`（后改为 `TermWF.v` 的 `termination_wf`） / `summary_live` 的另一种说法，只需在对外表述里点名 |
| 逐请求完成（lock freedom） | 每个挂起的交互最终完成 | Padovani（形式，要公平调度） | 封闭情形**已蕴含未陈述**：由 `termination` 与 `quiet_settled`，停下时没有挂起的东西。输入不停时**缺失** |
| 及时性 | 更新请求发出后，在有界时间内生效 | DSU：只有经验数据（Hayden 等）；livepatch 明确不保证 | 输入停止时**已蕴含未陈述**，同上。输入持续时**缺失**；数值界见 1.5 节代价界 |
| 局部活性 | 一个发散或违约的插件不妨碍别的插件稳定 | VS Code、Chrome 靠进程隔离（设计） | **精确**：`LiveLoc.v`。`finitely_many_U` 不需要公平性，U 外可以一直走；`eventually_settled` 要求对 U 公平，U 两向封闭。U 外依赖 U 的插件能挡住 U 的卸载，所以要向上封闭（[locality.md](locality.md) 第 4 条） |
| 故障下的活性 | 任意有限次崩溃以后仍收敛 | Anvil（形式，"故障最终停止"） | **近似**：监督者的重置与重启不影响终态（`Ext/Supervisor.v` 的 `sup_agree`）。崩溃丢失内存状态的情形**模型外** |
| 自稳定 | 从任意（不满足不变式的）残留状态出发也收敛 | CRDT 的声称（Shapiro 等）；Anvil 的 `any_state()` | **模型外**：我们的定理都从可达状态出发 |

### 1.3 终态唯一与从头一致

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 从头一致 | 增量结果与从零重算相同 | 自调整计算，Acar 等（形式，Twelf）；Salsa（设计）；forward build，Spall 等（形式，Agda） | **精确**（陈述形状）：`static_assembly`。他们比较增量与重算，我们比较不同调度与不同输入历史 |
| 确定性 | 依赖允许的任意执行顺序给出同一结果 | Rehearsal（形式，SMT 判定） | **精确**：`dynamic_confluence` |
| 强最终一致性 | 收到同样更新集合的副本状态相同，与次序无关 | CRDT，Shapiro 等；Gomes 等（形式，Isabelle） | 收敛一半**精确**（合流）；送达一半对应 P3 |
| 两两条件推出整体收敛 | 资源两两不冲突，整体就收敛 | Hanappi 等定理 3（形式） | **近似**：`HCom`、`HRI` 推出合流，结构相同；对方是单向的、谓词意义的"保持"，比我们的交换律弱 |
| 历史无关 | 漏看中间变化不影响结果；只要幸存插件序列相同，终态就相同 | K8s 的 level-triggered（设计）；Sieve 的"未观察状态"（经验） | **精确**：`dynamic_agree` 正是这个陈述（前提 `scomps ins1 = scomps ins2`） |
| 重启等价 | 热更新多少次，结果都与干净启动相同 | DSU：GJB96 有效性（形式，一般不可判定）；Kitsune 的设计哲学 | **精确**：`static_assembly`，但只在无持久状态时成立 |
| 可复现 | 同样输入得到同样输出，与环境里已有什么无关 | Bazel 密封性（设计，文档说要靠配置）；Nix（设计） | **精确**（模型内）：合流是定理，不是目标 |
| 回滚到旧集合 | 把期望改回去，系统回到原来的状态 | Acto 的回滚要求（经验）；Nix 的回到上一代（设计） | **已蕴含未陈述**：插入再撤除与不插入，`scomps` 相同，由 `dynamic_agree` 直接得到。Nix 的 O(1) 切换无对应 |
| 监督重启无关 | 重启的次数与时机不影响终态 | OTP 只保证重启次数有界后升级（设计） | **精确**：`sup_agree`、`sup_static` |

### 1.4 撤销、回滚与补偿

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 补偿正确 | 长事务中途失败，补偿后在语义上等价于从未执行 | Garcia-Molina 1983；Korth–Levy–Silberschatz 1990（形式模型，留给应用） | **精确且更强**：`recovery_exact` 给出服务层的充分义务 `RevertIndep`。"是 KLS 意义下的充分条件"要读 KLS 正文后再说（**推测**） |
| 崩溃等于没跑过 | 重启后的状态等于从未崩溃 | 监督树文献无人声称；OTP 只丢弃进程状态 | **我们独有**（R）：见第 3 节 |
| 能卸干净 | 依次卸载全部插件，落定后等于什么都没装 | 无直接先例 | **已蕴含未陈述**：PROPERTIES.md 第 5 节，两种读法 |
| 无泄漏 | 插件到达 Inactive 时，它获取的一切都已释放 | 连接图，Jacobs 等（形式，可达性意义）；RustBelt（形式） | **近似**：恢复精确加终止，是"撤销完整"意义，比可达性意义强；`resource` 原语逃出的部分不在定理内 |
| 状态迁移可往返 | 状态迁过去再迁回来，等于没迁过 | TTST（经验） | **模型外**：核心没有持久状态（`NoMigration.withdraw_initial`），属于 P4 |
| 输出提交 | 已发往外部的输出不会被回滚收回 | 回滚恢复综述（综述） | **模型外**：外部 IO 不在模型内。可以先做弱形式：把恢复精确的例外集合显式化 |
| 更新可撤回 | 一次更新进行到一半也能撤回 | livepatch 反向 transition（设计）；Mvedsua、TTST（经验） | **近似**：`L-Divert` 加恢复精确覆盖"中途放弃一个加载"；"一次更新整体撤回"见 1.6 节的原子性 |

### 1.5 波及范围与扰动

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 最小扰动 | 变更不打扰无关部分 | Kramer–Magee、tranquility（设计） | **精确且更强**：L1（`reach_L1`）、L2（`state_frame`），对任意调度成立。文献对照见 [locality.md](locality.md) |
| 最少重算 | 一次变化每个节点至多重算一次，只重算受影响者 | BSalC 定义 2.1（定义）；TC39 Signals 称之为 "glitch-free"（设计） | **精确**，有范围限制：L1 加 L4（`reach_L4`）。L4 只在单输入、无 spawn 时对所有调度成立；多输入有反例（`ReachTwice.two_inputs`），只有存在形式（`reach_L4_exists`） |
| 代价界 | 更新的工作量与变化大小成比例 | Acar 的 trace stability（纸面）；控制论的调节时间 | **近似**：L3 的度量形式（`measure_frame`）：执行长度只由波及集支付。数值界**缺失**，要先有按步计数的终止证明 |
| 锥外途中不中断 | 重载一个插件时，不依赖它的插件提供的服务一刻也不中断 | Anvil RabbitMQ 控制器的单调安全（形式，控制器特定） | **精确**：`reach_L1`（锥外 fiber 记录与 target 不变）加 `state_frame`（锥外拥有者的绑定 pid 与拥有者不变）。笔记把它列为待查，其实已证 |
| 预览忠实 | 预告说会动哪些，执行就恰好动这些 | Terraform plan/apply（设计，文档明说不保证） | 重启**精确**：上界 L1，下界 L5（`reach_L5`，针对实际波及集 `ConeA`）。插入与撤除的下界**缺失** |
| 故障隔离 | 一个插件失败，只拖垮依赖它的插件，其余终态与它不存在时相同 | make `-k` 等（设计）；Herlihy–Wing 放松格（形式框架） | **精确**：`fail_absent`、`fail_two`。笔记把它列为待合成，其实已证 |
| 崩溃遏制 | 扩展崩溃不拖垮宿主 | VS Code、Chrome（设计） | **近似**：F 与 C-loc 管失败，Live-loc 管发散；资源耗尽**模型外** |
| 加库不改旧代码 | 加一个新插件不改变已有插件的结果 | Rust orphan rule（设计） | **精确**：M1（`Locality.v` 的 `add_keeps`、`add_frame`）与 M3（`OpenWorld.v`） |

### 1.6 过程中的一致性

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 事务版本一致 | 程序员标出的块看起来整段运行在同一个版本上 | TVC，Neamtiu 等（形式） | **近似**：粒度固定为一次激活，不能由程序员缩小；但提供者的内部效应也不动，所以更强。属于 P2 |
| 按任务一致 | 每个任务要么全用旧函数，要么全用新函数 | livepatch（设计，依赖 reliable stacktrace，force 会破坏） | **近似**：守卫按 fiber 判断，与"栈上无被补丁函数"同构 |
| 不见半卸载依赖 | 插件永远不会看到一个拆到一半的依赖 | STM 的不透明性，Guerraoui–Kapałka（形式，作参照） | **已蕴含未陈述**：`unload_waits`，卸载中的提供者在任何依赖者还解析它的 provision 时什么都不撤销。是 P2 的一半 |
| 无毛刺（一致性义） | 反应看不到"新 a 配旧 b" | FrTime、REScala（设计/算法）；TC39 的 "consistent state"（设计） | 计划中，P2a；P2b（落定时一致）是**已蕴含未陈述**，**推测** |
| 可串行化视图 | 多个输入同时在途时，每个插件看到的依赖等于某个输入前缀下的视图 | Thread-Safe RP，Drechsler 等（声称，证明状态未核实） | **缺失**。笔记说 `ReachTwice` 是它的反面现象，不准确：那个例子里 D 开始加载时看到的旧 A 是 Active 的，属于"第一个输入之后"的一致视图，出问题的是加载两次，不是视图混合。是否成立是开问题（**推测**倾向成立） |
| 原子升级 | 升级要么全成、要么全不成，外界看不到新旧混合 | Nix/Guix（设计，靠只增存储加指针切换） | **缺失，而且是刻意的**：重载先按秩拆、再建，中间状态可观察。应当作为一条"刻意不保证"写明 |
| 批次原子 | 一批重配置要么全做，要么全不做 | Fractal 事务式重配置，Léger 等（设计+实现） | **缺失**：只有单个 fiber 的回滚 |
| 容忍陈旧视图 | 看到回退的视图也不做错事 | Sieve 的时间旅行（经验） | **模型外**：规则读原子的当前全局状态。最接近的是"target 转向后在途 `L-Step` 仍落地"（`step_coherent`） |

### 1.7 替换与演化

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 表示独立 | 换一种内部实现，客户看不出 | Mitchell 1986（形式） | **精确**，限同形状：P1 第一版，`Subst.v` 的 `run_rel`、`subst_one` |
| 全抽象的另一半 | 装进系统后不可区分的两个插件，本身就等价 | Abadi 1998；Patrignani 等综述（形式） | **缺失**：P1 只有"等价则可互换"一个方向 |
| 精化式替换 | 新版本是旧版本的安全替换（不必等价） | Elm 按类型差异定版本（工具）；Lam 等（设计）；Kouchnarenko–Lanoix（形式+模型检测） | **缺失**：P1 的不对称版本 |
| 客户可见正确 | 更新后，客户看到的行为符合规格 | Hayden 等 VSTTE 2012（形式化了合并变换）；Shen–Bazzi 向后兼容（形式定义） | **近似**：P1 加合流，不需要逐次写规格 |
| 分歧即回滚 | 新旧版本对同一输入给出相同回应，否则自动回滚 | Mvedsua、Mx（经验） | **近似**：P1 的运行时检查版本 |
| 多版本共存 | 新旧版本同时存在、互不干扰 | Nix（设计）；Ajmani 等的模拟对象 | **缺失，而且是刻意的**：每键一个绑定 |

### 1.8 权威、隔离与信息流

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 通信完整性 | 组件只与声明连接的组件通信 | ArchJava（形式，类型系统） | **已蕴含未陈述**：`load_step` 对键 k 的操作，k 是依赖时经视图解析，否则只在 k 由自己拥有时可用，其余以 `EUnresolved` 失败 |
| 权威上界（完整性） | 插件只能改它声明的服务；没有写权限就改不了数据 | seL4 integrity（形式，Isabelle） | **已蕴含未陈述**：`value_moves` 是单步形式（绑定的值只被声明或提供该键的 fiber 的 `L-Step`、`L-Undo` 改动），整段版本是对执行归纳 |
| 撤销后无使用 | 收回之后，对方再也碰不到 | caretaker、OCPL（形式）；CHERI Cornucopia 时间安全（经验） | **已蕴含未陈述**：撤回时没有别的已安装 fiber 解析它（`withdraw_waits`），没有任何 fiber 还挂着对它的操作项（`NoMigration.withdraw_no_items`），操作要求绑定的 pid 等于解析到的 pid（`load_step`），新 provision 取新 pid。"之后永远不再有"这一前向陈述还没写，pid 不复用也没有具名引理 |
| 能力安全 | 能碰到的只来自被给的、自建的、经连接递来的 | Miller 2006（设计）；Maffeis 等、Devriese 等、Georges 等（形式） | **近似**：键卫生管名字解析这一半，不管拿到值之后的转手 |
| 鲁棒安全 | 任意不可信代码都破坏不了我的内部不变式 | OCPL，Swasey 等（形式，Coq） | **近似**：C-loc、Live-loc 已是假设—保证形式，U 外可以失败、违约（[LOCALITY.md](../properties/LOCALITY.md) 4.2 节），但对 `Foot(U)` 上的外部操作仍要求被覆盖 |
| 防御一致性 | 对正确客户的服务不受恶意客户影响 | Miller 2006（设计） | **缺失**：服务义务只对正确的操作对量化 |
| 最小权限 | 扩展只拿到声明需要的权限 | Chrome 扩展，Barth 等（设计+经验）；Wasm 组件（设计） | 演算**缺失**；EDSL 运行时有能力对象与 `seal`（[README.md](README.md) 现状一节），不在 Rocq 里 |
| 数据竞争自由 | 没有数据竞争 | Pony（形式） | **已蕴含未陈述**（模型内平凡）：每步原子 |
| 非干扰（机密性） | 高级用户做什么，低级用户都看不出差别 | Goguen–Meseguer；seL4 S&P 2013（形式） | **缺失**：LOCALITY.md 第 6 节说明，插件之间观察上的无干扰在共享可变服务上不成立，只在冻结读取的贡献模型下成立 |
| 鲁棒降密 | 有意放行的秘密不会被利用来放出更多 | Myers 等（形式） | **缺失**：导出键是完整性的降级点 |

### 1.9 事件与跨重载状态

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 恰好一次 | 每个事件对每个接收者恰好投递一次 | Akka（设计，要接收端去重） | P3 计划中（**模型外**）。单进程可以作强保证，要与分布式的宣传区分 |
| 同对 FIFO | 同一发送者到同一接收者的消息不乱序，不可传递 | Erlang、Akka（设计）；OSGi `postEvent`（规范） | **缺失**：P3 草案没有顺序这一维 |
| 完整与最小 | 订阅者收到所有匹配通知，且只收到匹配的 | Baldoni 等（形式框架） | P3 计划中。需要"订阅区间 = 安装区间"这一时间维度的版本 |
| 全局顺序 | 默认事件按全局顺序处理，显式标注者除外 | Elm 异步 FRP（语义） | P3 强版本的候选 |
| 不丢请求 | 更新期间服务不中断、不丢请求 | Mvedsua（经验，靠双版本） | **缺失**：单提供者设计下必须选"排队"或"丢弃" |
| 状态迁移有效 | 更新后的状态是新版本自己可能到达的状态 | GJB96（形式，一般不可判定） | P4 计划中（**模型外**） |
| 唤醒不丢 | 宿主为省资源卸载插件再唤醒后，事件与状态都不丢 | Chrome MV3（反例：文档写明会丢） | P3、P4 的动机 |

### 1.10 其余

| 性质 | 一句话 | 出处与证据强度 | 我们的对应 |
|---|---|---|---|
| 提前截断 | 结果不变时不重建下游 | Shake、Bazel；Salsa backdating（源码注释承认环与 durability 降级下未证） | **缺失，而且是刻意的**：共享可变状态下难以做对（[incremental.md](incremental.md)） |
| 懒激活无关 | 懒激活与急切激活在观察上不可区分 | VS Code、Eclipse（设计） | **模型外**：懒激活意味着不用就不激活，终态与合流的终态不同，要扩模型 |
| 误操作拒绝 | 会把系统推入错误状态的操作被拒绝 | Acto（经验） | **缺失**：`O-Insert` 只排除提供冲突 |
| 幂等 | 再执行一次不改变任何东西 | Rehearsal、Hanappi（形式定义） | **近似**：终态意义成立；`O-Restart` 是 Recreate，轨迹上会暂时离开 |
| 漂移纠正 | 带外修改会被发现并纠正 | Terraform、K8s（设计） | **模型外**：演算封闭 |
| 无空间泄漏 | 旧值不被无限保留；不被观察的计算可回收 | Krishnaswami、Simply RaTT（形式）；TC39（设计） | 效应层**精确**（R）；引用与内存层**模型外** |
| 因果性 | 输出不依赖未来输入 | 模态 FRP（形式） | 小步语义下按构造成立，不必形式化 |

## 2. 各族说明

### 2.1 依赖存在：工业系统常失守的，我们是证出来的

这一族在工业系统里几乎都是设计目标。Linux 的 `try_module_get` 本身与卸载存在竞态，调用者要另外持锁（LKML 讨论）；OSGi 只要求解析器保证类空间一致，违反只在同一包有多个提供者时出现。我们以 `wf_disjoint` 直接禁止多提供者，于是"所有依赖者看到同一个提供者"平凡成立，"版本数 ≤ 1"也随之成立。代价是更新必须先拆后建（`reach_L4_exists` 的调度正是如此），这与 Erlang 的"两个版本并存、第三个到来时杀掉滞留者"是相反的取舍：Erlang 用杀进程换有界，我们用等待换安全，有界性要靠活性间接给出。

依赖求解一条值得单独对外讲。Debian 式元数据下的可安装性是 NP 完全的（[Mancinelli 等 2006](https://xavierleroy.org/publi/edos-ase06.pdf)），来源是析取依赖、冲突与版本选择；演算一个键一个提供者，没有析取，`act` 是正 Datalog 程序（LOCALITY.md 第 5 节），终态 Active 集合由 `fix_unique` 唯一确定。一旦加入"多个提供者择一"或可选依赖，唯一性与多项式可解性都要重新看（[components-dsu.md](components-dsu.md) 问题 2 的 reluctant 反例）。

### 2.2 活性：不需要公平性，这是与 Anvil 和控制论的区别

Anvil 的 ESR 要求弱公平，并假设"故障有限次后停止"（[Sun 2025, §4.1–4.3](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)）；Padovani 的 lock freedom 要求公平调度；控制论的稳定性依赖被控对象模型。我们的 `termination` 对所有调度成立，所以"无抖动"不是新性质，只是 `summary_live` 的通俗说法。

缺口在输入**不停**的情形。livepatch 文档写明补丁可以无限期停在 transition（[kernel.org](https://docs.kernel.org/livepatch/livepatch.html)），Hayden 等只给出 0.155–107.558 ms 的经验数据。我们在输入停止时已经蕴含及时性与逐请求完成；输入持续到来时，"某个 fiber 的等待不会被无限推迟"不是推论，需要公平性或每次输入后的步数界。`ReachMulti.v` 已经允许中途输入，但只讲波及范围，不讲完成。

局部活性一条，笔记以为是开问题，实际已由 `LiveLoc.v` 回答。U 的步数有限不需要公平性（`finitely_many_U`），U 外可以一直走、可以不满足 `Bounded`；U 最终落定要求对 U 公平，并且 U 向上封闭，因为 U 外依赖 U 的插件能挡住 U 的卸载。这比 VS Code 的进程隔离弱一点（后者连宿主之外的资源耗尽也管），但它是定理。

### 2.3 终态唯一：所有领域都只有其中一块

这一族的先例最多，但每个先例只对应合流的一块：

- Rehearsal 的确定性对应"同一输入的任意交错"（`dynamic_confluence`）；
- Acar、Salsa、Spall 的从头一致性对应"增量等于重算"；
- CRDT 的强最终一致性对应"与送达次序无关"，并且已有 Isabelle 证明（[Gomes 等 2017](https://arxiv.org/abs/1707.01747)）；
- K8s 的 level-triggered 设计对应"漏看中间变化不影响结果"。

我们的 `dynamic_agree` 把它们合在一条里：两段编排输入只要幸存插件序列相同，静止终态就一致（按改名），中间经过什么插入、撤除、重启、重置都无关。笔记建议把"历史无关"单独陈述，其实 `dynamic_agree` 的前提 `scomps ins1 = scomps ins2` 就是它，只需在对外表述里这样讲。"回滚到旧集合"（Acto 的第二条要求）也是它的直接实例：插入 c 再撤除 c，与不插入 c，`scomps` 相同。

Hanappi 等的定理 3 值得记一笔（[OOPSLA 2016](https://dsg.tuwien.ac.at/Staff/sd/papers/OOPSLA_2016_O_Hanappi.pdf)）："每个资源幂等，并且保持其祖先与无关资源，则配置收敛"，把对 #P 完全多个执行顺序的全称约化到两两检查。这与"`HCom`、`HRI` 推出合流"同构，但对方的"保持"是单向的、谓词意义的（`a ▷ b ▷ a = a ▷ b`），我们的交换律是双向的、按 ≃ 的。在只关心落定谓词、不关心精确状态的场合，能否把义务弱化成单向保持，是一个研究方向。

Hanappi 的收敛还多一条："到达目标后以任意顺序重跑，一刻也不离开。"`O-Restart` 先完整卸载再加载，会暂时离开，所以这个意义的收敛在重启下不成立。这是 Recreate 式重启的取舍，应当写明。

### 2.4 撤销：补偿正确性在别处留给应用，我们给出义务

saga 一系把补偿正确性留给应用；Korth–Levy–Silberschatz 给出形式模型，但标准由应用给。`recovery_exact` 是交错下补偿语义正确性的一个可机械检查的充分条件，`RevertIndep` 是服务层的义务。监督树文献没有任何系统把"重启后等于从未崩溃"作为保证，CRDT 一般不支持撤销任意一个更新（OR-Set 的 remove 只针对观察到的 add），所以 R 在这三个领域都没有先例。

这一族的缺口在边界上，不在核心：

- **输出提交。** 外部 IO 不在模型内（[reversibility.md](reversibility.md) 3.2 节），插件写终端或发网络请求后被卸载，恢复精确对这些不成立。可做的弱形式是"不可逆效应只能经声明的 `resource` 原语发出"，让例外集合显式化。
- **状态迁移的往返。** TTST 的"迁过去再迁回来等于没迁过"与 R 同族，是 P4 里迁移函数 τ 可选的义务之一，与 GJB96 的有效性并列。
- **能卸干净。** PROPERTIES.md 第 5 节已给出两种读法：经 `summary_static`（`scomps ins = []`，要核对 `AgreeL` 在无根时是否就是逐键相等），或经 `summary_recovery` 对插件个数归纳。

### 2.5 波及范围：笔记低估了已有的进展

五份笔记写作时没有逐条对照 LOCALITY.md 的状态节，有三条把已证的东西列成了待做：

- reconciliation 笔记第 28 条"故障隔离宜合成一条定理"：`fail_absent` 说含失败的落定状态与去掉失败根的无失败落定状态在活跃与否上一致，`fail_two` 说两次执行的差别限于失败组件的波及集。
- 同一笔记第 9 条"锥外服务途中从不中断，待查局部性是否覆盖中间状态"：`reach_L1` 对整段执行成立，锥外 fiber 记录、target 都不变，且没有生命周期规则可用；`state_frame` 说锥外拥有者的绑定 pid 与拥有者在整段执行中不变。
- 组件笔记"一个死循环插件会阻塞收敛吗"：见 2.2 节。

还要注意范围限制：

- 最少重算（L4）只在单输入、无 spawn 时对所有调度成立；
- 代价界（L3）只有度量形式；
- 预览忠实的下界（L5）只对重启证过。

TC39 Signals 提案所说的 "glitch-free"（"no unnecessary calculations are ever performed"，[tc39/proposal-signals](https://github.com/tc39/proposal-signals)）对应的是 L4，不是 P2。

### 2.6 过程中的一致性：最大的缺口，部分是刻意的

文献在这一族有两种做法：

- **原子派**：Nix 只翻一个指针，Fractal 用事务，STM 要求不透明性。
- **按单元一致派**：TVC 按事务块，livepatch 按任务。

我们属于后者，粒度是 fiber 的一次激活。已有的部分是"不见半卸载依赖"：`unload_waits` 说卸载中的 fiber 在它的任何 provision 还被别人解析时，什么都不撤销，所以依赖者面对的是提供者的全部效应。这是 STM 不透明性的类比，也是 P2 的一半，可以直接点名。

缺的有三条：

- **P2a**：激活时一致，计划中。
- **可串行化视图**：多输入在途时，每个插件看到的视图等于某个输入前缀下的视图，是 REScala 线的可串行化在我们演算里的读法。笔记把 `ReachTwice` 当作它的反例，不对：`two_inputs` 里 D 开始加载时 A 仍是 Active，D 看到的是"插入 D 之后、重启 E 之前"的一致视图，随后 divert 重来，问题是加载两次而不是视图混合。所以这条是开问题，不是已知不成立。
- **原子升级与批次原子**：演算刻意不是这样，重载先按秩拆、再建，中间有依赖者短暂 Inactive 的可观察状态。这应当写成一条"刻意不保证"，与 OSGi DS 的 static 策略一致，同时说明我们保证的是终态（合流）与每个插件看到的一致性（守卫），不保证"中间没有服务空窗"。

### 2.7 替换与演化：P1 只有对称的一半

P1 第一版（`Subst.v`）是"同形状、逐操作相关则一步对一步对应"，对应 Mitchell 的表示独立性在同形状情形下的版本。文献提示还有三个方向：

- **不同形状**：PROPERTIES.md 1.7 节已列，需要带停顿的模拟。
- **全抽象的另一半**："装进任何系统都不可区分，则本身相关。"按 `ProgR` 要求形状相同，这一半在第一版的定义下多半不成立（形状不同而行为相同的程序装进系统后不可区分），所以它要等不同形状的版本，并且可能需要换一种等价（**推测**）。
- **精化**：升级真正需要的是"新版对依赖者是安全替换"，不是等价。在 `OpR` 中把"同时失败、输出相等"放宽为"新版的输出集合包含于旧版"一类的不对称条件，结论变成依赖者的性质保持。这条是 semver、Elm 的版本检查、Shen–Bazzi 向后兼容的共同形状。

### 2.8 权威与信息流："影响什么"一侧大多已蕴含，"学到什么"一侧空白

信息流把安全拆成完整性（改不动不该改的）与机密性（学不到不该学的），seL4 先证前者（ITP 2011）、两年后才证后者（S&P 2013）。我们现有的性质几乎都在"影响"一侧，其中两条已经按构造成立，只差陈述。

- **通信完整性与权威上界。** `load_step` 对键 k 做操作时，k 是依赖就经视图解析，不是依赖就只在绑定由自己拥有时可用，否则以 `EUnresolved` 失败；`value_moves` 据此给出单步形式：绑定的值只被声明或提供该键的 fiber 的 `L-Step`、`L-Undo` 改动。整段版本"插件 P 没有声明 k，则 P 的任何执行都不改变 k 的服务状态"是对执行归纳，与 seL4 integrity 同形。
- **撤销后无使用。** 撤回 provision p 时：没有别的已安装 fiber 解析 p（`withdraw_waits`）；没有任何 fiber 挂着 p 上的操作项（`withdraw_no_items`）；此后的操作都要求绑定的 pid 等于视图中的 pid，而新 provision 取 `next γ` 作 pid。三者合起来应当推出"p 被撤回之后，任何执行中都不再有作用在 p 上的成功操作或撤销"。前向的陈述与 pid 不复用都还没有具名引理，但不需要新不变式（**推测**工作量小）。EDSL 的 `seal` 是它在运行时的对应，可以对照 OCPL 的 caretaker 永久禁用来讲。

机密性是空白，而且不能由访问控制推出：提供者 A 的数据可以被依赖者 B 读出，再经 B 导出的服务给 C。LOCALITY.md 第 6 节已经说明插件之间观察上的无干扰在共享可变服务上不成立。若要做，P1 的双执行框架（`Rel`）是现成的基础设施：P1 本身可以读成"以插件内部为高、其余世界为低"的非干扰。恢复精确也可以读成时间上的非干扰，与 Goguen–Meseguer 的 purge 同构（删掉 n 的全部操作与撤销），这一点值得在论文里点名。

### 2.9 事件：P3 草案缺顺序与边界

actor 系统普遍只保证同一发送者到同一接收者的顺序，并且明说不可传递（[Akka 文档](https://doc.akka.io/libraries/akka-core/current/general/message-delivery-reliability.html)）；OSGi `postEvent` 给单发送者内有序，Felix 实现中跨线程并行。PROPERTIES.md 3.4 节的 P3 草案有"不漏、不重、不送给离开的人"，比这些都强，但少两样：

- **顺序。** 建议加"同一发出者的两个事件按发出顺序到达同一处理者"，并对经第三方转发的情形给出反例，或者证明单线程分发下它也成立。
- **订阅区间的边界。** 事件发出时处理者还在、处理时已卸载，算"丢失"还是"正确地不投"？pub/sub 文献把这叫订阅传播延迟（Baldoni 等的百分比度量正是量化它）。建议以处理时在场为准，并证明卸载时在途事件被丢弃，而不是投给已撤销的处理者。这与 P3 第三条"卸载先停止接收事件，再撤销登记"是同一件事的两面。

Chrome MV3 是 P3 与 P4 同时被破坏的真实例子：service worker 空闲 30 秒被终止，全局变量丢失，监听器若不在顶层同步注册，唤醒时事件被丢弃（[Chrome 迁移指南](https://developer.chrome.com/docs/extensions/develop/migrate/to-service-workers.md.txt)）。

## 3. 我们独有的性质

下面几条在九个领域里都没有找到先例，或先例明显更弱：

- **合流对任意调度、任意输入历史成立，并等于静态组装**（`dynamic_agree`、`static_assembly`）。Rehearsal 只管一次应用，CRDT 不管撤销，DSU 与组件模型都只讲一次更新（[components-dsu.md](components-dsu.md) 问题 4）。
- **卸载等于从未安装，在共享可变状态上**（`recovery_exact`）。监督树只丢弃状态，CRDT 一般不能撤销任意更新，saga 把补偿正确性留给应用。
- **波及范围对所有调度成立**（`reach_L1`；单输入的 `reach_L4`）。先例的"至多一次"都依赖某个确定的调度器（[locality.md](locality.md) 简短回答第 2 条）。
- **失败即缺席是定理**（`fail_absent`、`fail_two`）。make `-k`、Bazel、Nix 的 keep-going 只有文档。
- **重启的次数与时机不影响终态**（`sup_agree`）。OTP 只保证重启次数有界后升级。
- **无死锁不需要类型，也不需要公平性**（`termination`、`Waits.v`）。与 Kobayashi、Padovani 的 level 排序同源，由运行时守卫强制。

对外最有说服力的对比是：工业插件系统靠进程边界隔离（VS Code、Chrome），以重启兜底；我们在共享状态下证明 R 与 C，代价是交换性前提。Wasm 组件模型选择 shared-nothing，正是为了避开这个代价。

## 4. 建议的先后

### 4.1 只需对外点名，不动 Rocq

这些已经有定理，只是没有以通俗的说法出现。建议在 PROPERTIES.md 第 5 节或对外介绍里加一张"通俗说法 → 定理"表：

| 通俗说法 | 定理 |
|---|---|
| 输入停下来以后不会来回抖动 | `termination`、`summary_live` |
| 漏看中间变化不影响结果；回到旧插件集合就回到旧终态 | `dynamic_agree` |
| 哪些插件能装上由声明唯一确定，不需要求解器 | `fix_unique`、`predict_settled` |
| 同一个服务同一时刻只有一个提供者 | `wf_disjoint` |
| 插件永远不会看到一个拆到一半的依赖 | `unload_waits` |
| 一个插件失败只拖垮依赖它的插件 | `fail_absent`、`fail_two` |
| 重载一个插件时，与它无关的服务一刻也不中断 | `reach_L1`、`state_frame` |
| 一个发散的插件挡不住与它无关的插件稳定 | `finitely_many_U`、`eventually_settled` |
| 加一个新插件不改变已有插件的结果 | `add_keeps`、`add_frame`、`open_static` |

同时写明三条**刻意不保证**：

- 重载不是原子的；
- 不支持多版本共存；
- 重启是 Recreate，不是幂等的重新应用。

### 4.2 便宜的具名推论（当前模型，不需要新不变式）

1. **撤回后无使用。** 由 `withdraw_waits`、`withdraw_no_items`、`load_step` 的 pid 检查与 pid 新鲜性推出，顺带补一条 pid 不复用的引理。叙事价值高，有 caretaker、CHERI 时间安全两个参照。
2. **权威上界的整段版本。** 对执行归纳 `value_moves`：未声明 k 的 fiber 在整段执行中不改变 k 的绑定。对外是"插件只能改它声明的服务"，与 seL4 integrity 同形。**已证**：`Integrity.v`，见 [INTEGRITY.md](../properties/INTEGRITY.md)。
3. **能卸干净。** PROPERTIES.md 第 5 节的两种读法。
4. **P2b 落定时一致。** PROPERTIES.md 2.3 节认为可由 `settled` 的定义与 `WF` 推出。
5. **封闭情形的逐请求完成与及时性。** 输入停止后，每个 Loading 或 Unloading 的 fiber 最终落定，每个 target 改变了的 fiber 最终落到新 target。由 `termination` 与 `quiet_settled` 得到。

### 4.3 当前模型内的新定理

1. **P2a 激活时一致。** 已在计划中，零件最齐（`Episode.v`、`step_coherent`）。
2. **P1 的后续。** 依次是：不同形状的程序；汇总定理前提在两张表之间的搬运；精化式（不对称）版本。精化版对升级与 semver 的叙事价值最高；全抽象的另一半放在最后，并且要先确定等价的取法。
3. **可串行化视图。** 多输入在途时，每次 `L-Begin` 看到的视图等于某个输入前缀下的视图。把 `ReachTwice` 的观察变成正面陈述："加载可能重来，但看到的东西总是一致的。"是否成立未知。
4. **L3 的数值界与 L5 对插入、撤除的版本。** 前者要先有按步计数的终止证明；后者补全"预览忠实"。
5. **把 `HCom` 弱化为单向保持。** 只对落定谓词，属研究性质，成败不确定。

### 4.4 要先扩模型

1. **P3 事件投递。** 在 PROPERTIES.md 3.4 节的草案上补同对 FIFO 与订阅区间的边界语义。顺带给 Cordis 一条可检验的建议：卸载先停止接收事件。
2. **P4 重载保留状态。** 持久状态与迁移函数 τ。τ 的义务可选：GJB96 有效性、TTST 往返、尊重 ≃。写法可以借 OCPL 的 caretaker 规格：disable 交出不变式，enable 要求重建。
3. **输出提交的弱形式。** 让恢复精确的例外集合显式化。
4. **故障模型的扩展。** 包括崩溃丢失 `acc`、从任意残留出发收敛、陈旧视图，要与 [failures.md](failures.md) 的范围划分一起决定。
5. **机密性。** 只在冻结读取的贡献模型下有意义，排在最后。
6. **懒激活无关、批次原子、多版本共存、接口随版本变化。** 前两条与现有设计取舍冲突，后两条与每键唯一提供者冲突；先作为设计讨论，不建议近期动 Rocq。

## 5. 可靠性说明

- 本报告提到的 Rocq 名字都在 `theories/` 中检索确认过存在：`withdraw_waits`、`unload_waits`、`value_moves`、`begin_requires_deps`、`provider_outlives`、`step_coherent` 在 `Ordering.v`；`wf_disjoint` 在 `Preservation.v`；`withdraw_no_items`、`withdraw_initial` 在 `NoMigration.v`；`fix_unique`、`active_iff` 在 `Confluence.v`；`dynamic_agree`、`dynamic_confluence`、`static_assembly` 在 `Dynamic.v`；`sup_agree` 在 `Ext/Supervisor.v`；`esr` 在 `Ext/ESR.v`；`fail_absent`、`fail_two` 在 `FailAbsent.v`；`reach_L1`、`state_frame`、`measure_frame`、`reach_L4`、`reach_L4_exists`、`reach_L5`、`two_inputs` 分别在 `Reach.v`、`ReachState.v`、`ReachOnce.v`、`ReachExists.v`、`ReachTight.v`、`ReachTwice.v`（现在 `Counterexamples/` 下）；`finitely_many_U`、`eventually_settled` 在 `LiveLoc.v`；`run_rel`、`subst_one` 在 `Subst.v`。
- **推测**的几处：撤回后无使用与权威上界的整段版本"工作量小"；P2b 可直接推出（沿用 PROPERTIES.md 的判断）；可串行化视图是否成立；全抽象另一半在 `ProgR` 下多半不成立；`recovery_exact` 是 KLS 意义下补偿正确性的充分条件。
- 笔记对文献的转述多数只到摘要级，下表逐条标出。读过原文的只有 Sun 的博士论文、Hanappi 等 OOPSLA 2016、OCPL，以及若干系统文档（livepatch、Akka、Chrome、TC39、Bazel、Terraform、OSGi、Rust Reference、Erlang `code_loading.md` 源）。
- 笔记中出现、但未能核实而本报告不引用的：任务中提到的 "TOSTING"、"Mezghani"、"Kube-verify"；Swift 6 数据竞争安全、Jane Street Incremental、可靠广播教科书定义（Hadzilacos–Toueg、Cachin 等）、Eugster 综述的具体内容。

## 参考文献

记号：

- **全文**：读过原文相关段落（含系统文档、规范、源码）；
- **摘要**：只读到摘要、作者页或检索摘录；
- **二手**：只见他人转述；
- **书目**：只核实了作者、题目、出处；
- **记忆**：内容未在调研中核实。

同一文献在多份笔记中出现的已合并，核实程度取较低的一次。

### 动态软件更新

- G. Stoyle, M. Hicks, G. Bierman, P. Sewell, I. Neamtiu. Mutatis Mutandis: Safe and Predictable Dynamic Software Updating. POPL 2005；TOPLAS 29(4), 2007。**摘要**（定理形式为**记忆**）。[POPL PDF](https://www.cl.cam.ac.uk/~pes20/update-popl-2005.pdf)；[TOPLAS](https://www.cs.umd.edu/~mwh/papers/mutatis-journal.pdf)
- I. Neamtiu, M. Hicks, J. S. Foster, P. Pratikakis. Contextual Effects for Version-Consistent Dynamic Software Updating and Safe Concurrent Programming. POPL 2008, pp. 37–50。**摘要**。[UMD](https://www.cs.umd.edu/~mwh/papers/neamtiu08context.html)
- C. M. Hayden, E. K. Smith, E. A. Hardisty, M. Hicks, J. S. Foster. Evaluating Dynamic Software Update Safety Using Efficient Systematic Testing. IEEE TSE 38(6), 2012。**摘要**。[UMD](https://www.cs.umd.edu/~mwh/papers/hayden12testing-journal.html)
- C. M. Hayden, K. Saur, M. Hicks, J. S. Foster. A Study of Dynamic Software Update Quiescence for Multithreaded Programs. HotSWUp 2012。**摘要**。[UMD](https://www.cs.umd.edu/~mwh/papers/hayden12quiescence.html)
- S. Subramanian, M. Hicks, K. S. McKinley. Dynamic Software Updates: A VM-Centric Approach. PLDI 2009。**摘要**。[UMD](https://www.cs.umd.edu/~mwh/papers/subramanian09jvolve.html)
- C. M. Hayden, S. Magill, M. Hicks, N. Foster, J. S. Foster. Specifying and Verifying the Correctness of Dynamic Software Updates. VSTTE 2012。**摘要**。[UMD](https://www.cs.umd.edu/~mwh/papers/hayden12dsucorrect.html)
- Z. Shen, R. Bazzi. A Formal Study on Backward Compatible Dynamic Software Updates. arXiv:1503.07235, 2015。**摘要**（会议出处与 components-dsu.md 记的 SEFM 2015 未核实）。[arXiv](https://arxiv.org/abs/1503.07235)
- An 等. An Event-Based Formal Framework for Dynamic Software Update. QRS 2015。**摘要**。[检索记录](https://www.bohrium.com/paper-details/an-event-based-formal-framework-for-dynamic-software-update/814594372203970562-102491)
- C. M. Hayden, E. K. Smith, M. Hicks, J. S. Foster. State Transfer for Clear and Efficient Runtime Updates（Ekiden）. HotSWUp 2011。**摘要**。[UMD](https://www.cs.umd.edu/~mwh/papers/hayden2011xfer.html)
- C. Giuffrida, A. Kuijsten, A. S. Tanenbaum. Safe and Automatic Live Update for Operating Systems（PROTEOS）. ASPLOS 2013。**摘要**。[PDF](https://download.vusec.net/papers/asplos-2013.pdf)
- C. Giuffrida 等. Back to the Future: Fault-Tolerant Live Update with Time-Traveling State Transfer. LISA 2013。**记忆**（只核到演讲页）。[USENIX](https://www.usenix.org/conference/lisa13/technical-sessions/presentation/giuffrida)
- L. Pina, A. Andronidis, M. Hicks, C. Cadar. Mvedsua: Higher Availability Dynamic Software Updates via Multi-Version Execution. ASPLOS 2019。**摘要**。[UMD](https://www.cs.umd.edu/~mwh/papers/pina19mvedsua.html)
- P. Hosek, C. Cadar. Safe Software Updates via Multi-Version Execution（Mx）. ICSE 2013。**书目**（内容为**记忆**）。[Imperial](https://srg.doc.ic.ac.uk/publications/13-mx-icse.html)
- Linux kernel livepatch 文档。**全文**。[kernel.org](https://docs.kernel.org/livepatch/livepatch.html)
- Erlang/OTP 参考手册 Code Loading（源文件）。**全文**。[GitHub](https://github.com/erlang/otp/blob/master/system/doc/reference_manual/code_loading.md)
- R. Lounas, M. Mezghiche, J.-L. Lanet. Formal Methods in Dynamic Software Updating: A Survey. IJCCBS 9(1/2), 2019。**摘要**。[Inderscience](https://www.inderscience.com/offer.php?id=98794)
- M. Islam, N. Prokhorenko, M. A. Babar. Runtime Software Patching: Taxonomy, Survey and Future Directions. arXiv:2203.12132。**摘要**。[arXiv](https://arxiv.org/abs/2203.12132)

### 组件模型、插件与模块系统

- J. Kramer, J. Magee. The Evolving Philosophers Problem: Dynamic Change Management. IEEE TSE 16(11), 1990。本组笔记为**摘要**；[locality.md](locality.md) 读过全文。[typeset](https://typeset.io/papers/the-evolving-philosophers-problem-dynamic-change-management-4pe2im5nsj)
- Y. Vandewoude 等. Tranquility. IEEE TSE 33(12), 2007。**摘要**。[记录](https://vufind-test.katalog.k.utb.cz/SummonRecord/FETCH-LOGICAL-c511t-a8591a11b6beb1ac5a6579c1105f68d54dd3b0b202cdb301d4306a0680b774893)
- M. Léger, T. Ledoux, T. Coupaye. Reliable Dynamic Reconfigurations in a Reflective Component Model. CBSE 2010。**摘要**。[书目](https://bibtex.github.io/CBSE-2010-LegerLC.html)；[HAL ARM 2007](https://hal-univ-tlse3.archives-ouvertes.fr/INRIA/hal-00468476v1)
- J. Aldrich, C. Chambers, D. Notkin. ArchJava: Connecting Software Architecture to Implementation. ICSE 2002。**摘要**。[PDF](https://userweb.cs.txstate.edu/~rp31/papersSA/archJava_icse02.pdf)
- R. El Ballouli, S. Bensalem, M. Bozga, J. Sifakis. DR-BIP. FACS 2018；STTT 23, 2021。**摘要**。[PDF](https://verimag.univ-grenoble-alpes.fr/PEOPLE/Joseph.Sifakis/papers_pdfs/facs18.pdf)
- F. Arbab. Reo: A Channel-Based Coordination Model for Component Composition. MSCS 14(3), 2004。**摘要**。[Cambridge](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/reo-a-channelbased-coordination-model-for-component-composition/7EDB5FDF8CB5D3C2E5D11011B3391722)
- Kouchnarenko、Lanoix 等，B 方法中的重配置与组件替换。**摘要**（作者与会议未逐一核实）。[HAL](https://hal.archives-ouvertes.fr/hal-00642348)；[arXiv 1404.0848](https://arxiv.org/pdf/1404.0848)
- A. Barth, A. P. Felt, P. Saxena, A. Boodman. Protecting Browsers from Extension Vulnerabilities. NDSS 2010。**摘要**。[NDSS](https://www.ndss-symposium.org/ndss2010/protecting-browsers-extension-vulnerabilities/)
- Chrome 扩展 MV3 service worker 迁移指南与生命周期文档。**全文**。[迁移指南](https://developer.chrome.com/docs/extensions/develop/migrate/to-service-workers.md.txt)；[生命周期](https://developer.chrome.com/docs/extensions/develop/concepts/service-workers/lifecycle)
- VS Code Extension Host 与 Activation Events 文档。**全文**。[Extension Host](https://code.visualstudio.com/api/advanced-topics/extension-host)
- OSGi Core 8 Resource API、Resolver Service；Compendium 8.1 Event Admin。**全文**（规范）。[Resource API](https://docs.osgi.org/specification/osgi.core/8.0.0/framework.resource.html)；[EventAdmin](https://docs.osgi.org/javadoc/osgi.cmpn/8.1.0/org/osgi/service/event/EventAdmin.html)
- Linux 内核模块使用计数。**全文**（文档）；竞态问题见 [LKML](https://lkml.iu.edu/hypermail/linux/kernel/2107.3/03622.html)。[Kernel hacking guide](https://www.kernel.org/doc./htmldocs/kernel-hacking/routines-module-use-counters.html)
- J. C. Mitchell. Representation Independence and Data Abstraction. POPL 1986。**书目**（内容为**二手**）。[书目](https://bibtex.github.io/POPL-1986-Mitchell.html)
- M. Abadi. Protection in Programming-Language Translations. ICALP 1998。**摘要**。[Springer](https://link.springer.com/chapter/10.1007/BFb0055109)
- M. Patrignani, A. Ahmed, D. Clarke. Formal Approaches to Secure Compilation. ACM CSUR 51(6), 2019。**书目**。[dblp](https://dblp.uni-trier.de/rec/journals/csur/PatrignaniAC19.html)
- C. Abate 等. Journey Beyond Full Abstraction. CSF 2019。**摘要**。[arXiv](https://arxiv.org/pdf/1807.04603)
- D. Patterson, A. Ahmed. The Next 700 Compiler Correctness Theorems. ICFP 2019。**摘要**。[PDF](https://www.ccs.neu.edu/home/amal/papers/next700ccc.pdf)
- N. Glew, G. Morrisett. Type-Safe Linking and Modular Assembly Language. POPL 1999。**摘要**。[Cornell](https://www.cs.cornell.edu/talc/papers/mtal-abstract.html)
- Rust Reference: Implementations（coherence 与 orphan rule）。**全文**（文档）。[Reference](https://rust.googlesource.com/rust-lang/reference/+show/refs/heads/master/src/items/implementations.md)
- WebAssembly 组件模型。**二手**（未读官方规范）。[Fermyon 博客](https://www.fermyon.com/blog/webassembly-component-model)
- P. Lam, J. Dietrich, D. J. Pearce. Putting the Semantics into Semantic Versioning. Onward! 2020。**摘要**。[arXiv](https://arxiv.org/abs/2008.07069v1)
- Elm 包管理器的自动定版本。**二手**。[elm-lang.org#868](https://www.github.com/elm/elm-lang.org/issues/868)
- F. Mancinelli 等. Managing the Complexity of Large Free and Open Source Package-Based Software Distributions. ASE 2006。**摘要**。[PDF](https://xavierleroy.org/publi/edos-ase06.pdf)
- P. Abate, R. Di Cosmo, G. Gousios, S. Zacchiroli. Dependency Solving Is Still Hard, but We Are Getting Better at It. SANER 2020。**摘要**。[arXiv](https://arxiv.org/abs/2011.07851)

### 结构化并发、反应式、增量计算与事件

- N. Kobayashi. A New Type System for Deadlock-Free Processes. CONCUR 2006。**摘要**。[PDF](https://www.kb.ecei.tohoku.ac.jp/~koba/papers/concur2006.pdf)
- L. Padovani. Deadlock and Lock Freedom in the Linear π-Calculus. CSL-LICS 2014。**摘要**。[PDF](https://iris.unito.it/retrieve/e27ce428-bc36-2581-e053-d805fe0acbaa/lics_2014.pdf)
- S. Clebsch, S. Drossopoulou, S. Blessing, A. McNeil. Deny Capabilities for Safe, Fast Actors. AGERE! 2015。**摘要**。[PDF](https://www.doc.ic.ac.uk/~scd/fast-cheap-AGERE.pdf)
- Akka: Message Delivery Reliability。**全文**（文档）。[Akka](https://doc.akka.io/libraries/akka-core/current/general/message-delivery-reliability.html)
- ERTS 信号顺序。**二手**（当前文档站证书错误，只见旧版文档与补丁片段）。[旧版文档](https://www.erlang.org/docs/21/apps/erts/communication.html)
- J. Drechsler, G. Salvaneschi, R. Mogk, M. Mezini. Distributed REScala. OOPSLA 2014。**摘要**。[SPLASH](https://2014.splashcon.org/event/oopsla2014-distributed-rescala-an-update-algorithm-for-distributed-reactive-programming)
- J. Drechsler, R. Mogk, G. Salvaneschi, M. Mezini. Thread-Safe Reactive Programming. PACMPL 2(OOPSLA), 2018。**书目**（incremental.md 核实；正文本次未能抽取，性质定义与证明状态未核实）。[预印本](https://www.st.informatik.tu-darmstadt.de/preprints/PREPRINT%20Thread-Safe%20Reactive%20Programming%20Camera-Ready.pdf)
- TC39 Signals 提案（Stage 1）。**全文**。[GitHub](https://github.com/tc39/proposal-signals)
- C. Elliott. Push-Pull Functional Reactive Programming. Haskell Symposium 2009。**摘要**。[researchr](https://researchr.org/publication/Elliott09/bibtex)
- E. Czaplicki, S. Chong. Asynchronous Functional Reactive Programming for GUIs. PLDI 2013。**摘要**。[Harvard DASH](https://dash.harvard.edu/entities/publication/73120378-ccb2-6bd4-e053-0100007fdf3b)
- P. Bahr, C. U. Graulund, R. E. Møgelberg. Simply RaTT. ICFP 2019。**摘要**。[ICFP](https://icfp19.sigplan.org/details/icfp-2019-papers/29/Simply-RaTT-A-Fitch-style-Modal-Calculus-for-Reactive-Programming-Without-Space-Leak)
- S. Spall, N. Mitchell, S. Tobin-Hochstadt. Forward Build Systems, Formally. CPP 2022。**摘要**。[arXiv](https://arxiv.org/abs/2202.05328)
- U. A. Acar. Self-Adjusting Computation. 博士论文, CMU-CS-05-129, 2005。本组笔记为**摘要**；[locality.md](locality.md) 读过全文。[PDF](https://www.csd.cmu.edu/sites/default/files/phd-thesis/CMU-CS-05-129.pdf)
- U. A. Acar, M. Blume, J. Donham. A Consistent Semantics of Self-Adjusting Computation. JFP 23, 2013。**全文**（incremental.md 核实）。[JFP](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/441A28C813BDA23B57F1ED2BB1A7E36E/S0956796813000099a.pdf/a-consistent-semantics-of-self-adjusting-computation.pdf)
- Salsa：rustc 开发指南与 `backdate.rs`、`durability.rs` 源码。**全文**。[rustc-dev-guide](https://rustc-dev-guide.rust-lang.org/queries/salsa.html)；[backdate.rs](https://docs.rs/crate/salsa/0.27.0/source/src/function/backdate.rs)
- Bazel: Hermeticity。**全文**（文档）。[Bazel](https://bazel.build/basics/hermeticity)
- R. Baldoni, R. Beraldi, S. Tucci Piergiovanni, A. Virgillito. On the Modelling of Publish/Subscribe Communication Systems. CCPE 17(12), 2005；WORDS 2003 版。**摘要**。[dblp](https://dblp.uni-trier.de/rec/journals/concurrency/BaldoniBPV05.html)

### 声明式协调与部署

- X. Sun. 博士论文（Anvil、Sieve、Acto 的汇总）, UIUC 2025。**全文**；其中 Acto 的三条要求为**二手**（Acto 原文未读）。[PDF](https://tianyin.github.io/thesis/SUN-DISSERTATION-2025.pdf)
- X. Sun 等. Sieve. OSDI 2022。**摘要**，经上面的论文读到相关章节。[USENIX](https://www.usenix.org/conference/osdi22/presentation/sun)
- B. Liu, G. Lim, R. Beckett, P. B. Godfrey. Kivi. USENIX ATC 2024。**摘要**。[USENIX](https://www.usenix.org/conference/atc24/presentation/liu-bingzhe)
- R. Shambaugh, A. Weiss, A. Guha. Rehearsal: A Configuration Verification Tool for Puppet. PLDI 2016。**摘要**（确定性的精确定义为**记忆**）。[arXiv](https://arxiv.org/abs/1509.05100)
- O. Hanappi, W. Hummer, S. Dustdar. Asserting Reliable Convergence for Configuration Management Scripts. OOPSLA 2016。**全文**。[PDF](https://dsg.tuwien.ac.at/Staff/sd/papers/OOPSLA_2016_O_Hanappi.pdf)
- HCP Terraform run modes and options；refresh-only 教程。**全文**（文档）。[HashiCorp](https://developer.hashicorp.com/terraform/cloud-docs/run/modes-and-options)
- E. Dolstra, A. Hemel. Purely Functional System Configuration Management. HotOS 2007。**摘要**。[USENIX](https://www.usenix.org/legacy/events/hotos07/tech/full_papers/dolstra/dolstra_html)
- E. Dolstra, A. Löh, N. Pierron. NixOS: A Purely Functional Linux Distribution. JFP 20(5–6), 2010。**摘要**。[JFP](https://cambridge.org/core/journals/journal-of-functional-programming/article/nixos-a-purely-functional-linux-distribution/C1ACBA2A51D2E5466820F5B5086EA2CE)
- E. Dolstra. The Purely Functional Software Deployment Model. 博士论文, Utrecht, 2006。**书目**（具体性质为**记忆**）。[条目](https://guix.gnu.org/blog/2006/purely-functional-software-deployment-model)
- L. Courtès. Functional Package Management with Guix. arXiv:1305.4584。**摘要**。[arXiv](https://arxiv.org/abs/1305.4584)
- M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski. Conflict-Free Replicated Data Types. SSS 2011。**摘要**。[PDF](https://www.cs.tufts.edu/~nr/cs257/archive/marc-shapiro/CRDTs_SSS-2011.pdf)
- V. B. F. Gomes, M. Kleppmann, D. P. Mulligan, A. R. Beresford. Verifying Strong Eventual Consistency in Distributed Systems. PACMPL 1(OOPSLA), 2017。**摘要**。[arXiv](https://arxiv.org/abs/1707.01747)
- A. Filieri, H. Hoffmann, M. Maggio. Automated Design of Self-Adaptive Software with Control-Theoretical Formal Guarantees. ICSE 2014。**摘要**。[Imperial](https://spiral.imperial.ac.uk/entities/publication/69074389-0cd8-4d45-bd17-90f7779e96ee)
- M. Herlihy, J. Wing. Specifying Graceful Degradation. IEEE TPDS 2(1), 1991。**摘要**。[记录](https://vufind.lboro.ac.uk/PrimoRecord/cdi_crossref_primary_10_1109_71_80192)

### 对象能力、信息流、可逆与资源

- D. Swasey, D. Garg, D. Dreyer. Robust and Compositional Verification of Object Capability Patterns（OCPL）. OOPSLA 2017。**全文**（相关段落）。[PDF](https://people.mpi-sws.org/~dg/papers/oopsla17-obj.pdf)
- D. Devriese, L. Birkedal, F. Piessens. Reasoning about Object Capabilities with Logical Relations and Effect Parametricity. EuroS&P 2016。**摘要**。[Lirias](https://lirias.kuleuven.be/handle/123456789/529252)
- A. L. Georges 等. Efficient and Provable Local Capability Revocation Using Uninitialized Capabilities. POPL 2021。**摘要**。[页面](https://cs.au.dk/~timany/publications/pub_pages/2021_popl_iris_capabilities/)
- M. S. Miller, K.-P. Yee, J. Shapiro. Capability Myths Demolished. JHU SRL TR, 2003。**摘要**（转发者细节为**二手**）。[Agoric](https://papers.agoric.com/papers/capability-myths-demolished/abstract/)
- M. S. Miller. Robust Composition. 博士论文, JHU, 2006。**二手**（isolation.md 核实元数据；防御一致性的定义未读原文）。
- N. W. Filardo 等. Cornucopia: Temporal Safety for CHERI Heaps. IEEE S&P 2020。**摘要**。[MSR](https://www.microsoft.com/en-us/research/publication/cornucopia-temporal-safety-for-cheri-heaps/)
- C. Dimoulas, S. Moore, A. Askarov, S. Chong. Declarative Policies for Capability Control. CSF 2014。**摘要**。[dblp](https://dblp.org/rec/conf/csfw/DimoulasMAC14.html)
- J. A. Goguen, J. Meseguer. Security Policies and Security Models. 1982。**二手**。[PDF](https://www.cs.purdue.edu/homes/ninghui/readings/AccessControl/goguen_meseguer_82.pdf)
- J. Rushby. Noninterference, Transitivity, and Channel-Control Security Policies. SRI CSL-92-2, 1992。**摘要**。[SRI](https://www.csl.sri.com/~rushby/abstracts/csl-92-2)
- T. Sewell 等. seL4 Enforces Integrity. ITP 2011。**摘要**。[页面](https://trustworthy.systems/publications/papers/Sewell_WGMAK_11.abstract)
- T. Murray 等. seL4: from General Purpose to a Proof of Information Flow Enforcement. IEEE S&P 2013。**摘要**（假设清单未读原文）。[页面](https://trustworthy.systems/publications/nictaabstracts/Murray_MBGBSLGK_13.abstract)
- A. Sabelfeld, D. Sands. Declassification: Dimensions and Principles. JCS 17(5), 2009。**摘要**。[Chalmers](https://research.chalmers.se/en/publication/103418)
- A. C. Myers, A. Sabelfeld, S. Zdancewic. Enforcing Robust Declassification. CSFW 2004。**摘要**。[dblp](https://dblp.uni-trier.de/rec/conf/csfw/MyersSZ04.html)
- E. N. Elnozahy, L. Alvisi, Y.-M. Wang, D. B. Johnson. A Survey of Rollback-Recovery Protocols in Message-Passing Systems. ACM CSUR 34(3), 2002。**摘要**（孤儿与输出提交按领域通行用法）。[PDF](https://cs.cornell.edu/courses/cs717/2001fa/papers/alvisi-survey.pdf)
- H. Garcia-Molina. Using Semantic Knowledge for Transaction Processing in a Distributed Database. TODS 8(2), 1983。**书目**。[scilit](https://www.scilit.net/publications/84e879d7c91c1e0ea51f36813edb7cac)
- H. F. Korth, E. Levy, A. Silberschatz. A Formal Approach to Recovery by Compensating Transactions. VLDB 1990。**摘要**（仅首页）。[PDF](https://www.vldb.org/conf/1990/P095.PDF)
- R. Guerraoui, M. Kapałka. On the Correctness of Transactional Memory. PPoPP 2008。**摘要**。[EPFL](https://infoscience.epfl.ch/record/114303)
- R. Jung, J.-H. Jourdan, R. Krebbers, D. Dreyer. RustBelt. POPL 2018。**摘要**。[页面](https://plv.mpi-sws.org/rustbelt/popl18/)
- J. Jacobs, S. Balzer, R. Krebbers. Connectivity Graphs: A Method for Proving Deadlock Freedom Based on Separation Logic. POPL 2022。**摘要**。[程序页](https://popl22.sigplan.org/details/POPL-2022-popl-research-papers/1/Connectivity-Graphs-A-Method-for-Proving-Deadlock-Freedom-Based-on-Separation-Logic)
