# 调研:Cordis 演算与 PL 技术的结合点

计划见文末附录。七个方向各一份报告,每份都有领域概览、对照表(注明精确对应、近似对应或仅形似)、
差异、候选课题和核对过的参考文献。

Rust 版 Cordis 的调研单独放在 [rust/](rust/README.md),包括语言机制、插件形态、保证手段三部分。

| 报告 | 一句话结论 |
|---|---|
| [reversibility.md](reversibility.md) 可逆计算与补偿 | 守卫 `¬held` 蕴含因果安全,但比它强:它连与依赖者无因果关系的效应也冻结了,所以不满足细粒度的因果活性。`recovery_exact` 可以读成"因果等价推出共终"(按 ≃),`RevertIndep` 是 Square Property 的两个实例;Loop Lemma 对应的是 `Witnessed`,不是 `recovery_exact` 本身。 |
| [effects-coeffects.md](effects-coeffects.md) 效应与余效应 | `Prog` 就是操作签名上的自由单子,`Bridge.denote` 和 EDSL 的各个解释都是处理器。与效应文献的区别在于:撤销是精确的,余效应的满足是动态的(`provider_outlives`、`held`),用户不能写处理器。审计中的猴补丁、`globalThis` 等,用效应的语言说就是环境权限和能力逃逸。 |
| [session-types.md](session-types.md) 会话类型 | 生命周期骨架(获取、使用、释放)像共享会话,交互内容不像:服务操作没有协议,提供者也不参与。对应最紧的是 Jacobs 与 Balzer 2023 年的高阶锁:唯一的拥有者引用,拥有者等全部客户放下引用之后才回收(对应 `wf_bind`、`withdraw_waits`)。fiber 的四态不适合做类型状态。 |
| [components-dsu.md](components-dsu.md) 动态组件与 DSU | `quiet` 与 Kramer–Magee 的 quiescence 只是名字相近,真正对应 quiescence 的是 `¬held`,而且要求更强。OSGi DS 的 static 策略就是 target 驱动的重载,默认的 reluctant 策略会破坏合流。核心演算卸载时没有状态可迁移,要做 DSU 式的状态迁移,得先引入持久状态。合流在这些文献里基本没有对应物。 |
| [incremental.md](incremental.md) 增量计算与协调 | target 驱动的收敛加合流,就是以静态组装为期望状态的 ESR(Anvil, OSDI 2024),而且对每个调度都成立,不需要公平性。服务状态共享且可变,所以一般做不到"提前截断"。 |
| [concurrency.md](concurrency.md) 结构化并发与监督 | `wf_parent` 加 `parent_waits_child` 就是"子任务不逃出作用域"的不变量。它和结构化并发有三点不同:子 fiber 失败不传给父 fiber,相当于 SupervisorJob;生命期还沿依赖边嵌套,构成一个 DAG;依赖者自动重启,相当于按依赖关系做的 rest_for_one。落地(差异 h)不等于 `mask`。 |
| [retractable-folds.md](retractable-folds.md) 可撤回的折叠(单篇论文对照:Rewind, POPL 2027) | 该文与 `layer_vs_store` 是同一个问题,解法方向相反:贡献模型保留全部贡献的多重集,值由折叠推导,这正是 Rewind 搜索空间里最大的"完整历史"lifting;因为本仓库的值只依赖多重集,该文的规范化在这里是平凡的。可借用的是值层所有者的增量推导,以及用预算规约 ρ 在"合流"与"只可撤销"之间加一档。 |
| [hygiene.md](hygiene.md) 键卫生(2026-11-30,对照 keys/) | 按实例改名与宏卫生精确对应;`Local x` 在 fiber 树上是词法的,对组件代码却是动态作用域,只是上下文可以静态枚举(`ScopedLexicalRank.v` 正是展开成词法)。OSGi 服务查找并列时按注册次序(`service.id`)决胜,依赖调度,违反 K4;"并列即等待"在检索到的系统里没有先例。 |
| [failures.md](failures.md) 失败进模型(2026-11-30,对照 errors/) | 按 provision id 让失败失效,属于构建系统"按输入缓存失败"一类;长期运行的运行时若不缓存失败,终止就不成立。合流包含失败与 LVars 的 quasi-determinism 不是同类保证:后者的失败是整体的、吸收的,前者是 fiber 级的、可清除的,代价是按组件的义务。 |
| [layers-advice.md](layers-advice.md) 分层与 advice、方法组合、MOP、Racket 类系统(2026-12-01,对照 LAYERS) | CLOS 同键方法互相替换,撤掉后者不恢复前者,即 `layer_vs_store`;值层是一种可交换的方法组合;AMOP 增删方法是整体重算加缓存;Racket 的 Beta 式 `inner` 让所有者控制何时调用各层,层遮不住基函数。多数 advice 机制(Emacs nadvice 同 depth、AspectJ/Spring 跨切面、Nix `mkOrder`)的次序依赖定义历史,只有 CLOS 的标准方法组合与分层同类。猴补丁式撤销有两种不精确:写回旧值(`mock.patch`,即 `layer_vs_store`)和只在自己仍在最外层时才撤(shimmer)。与 DOP 相比,分层不要求可交换,而是加全序;包装层的同优先级并列目前不报告,可以补上。 |
| [extension-points.md](extension-points.md) 扩展点与可交换累加(2026-12-01,对照贡献模型) | Eclipse、VS Code、IntelliJ 的贡献都是声明式数据,但由扩展点所有者(一个插件)读全部贡献,所以卸载时的撤回是所有者的义务;贡献模型把 view 交给宿主,这条义务消失。各系统并列时多按注册次序决胜。`TokenContrib` 精确对应 (令牌, 条目) 上的 U-Set,不是 OR-Set。CmRDT 只在可达状态上要求交换,正是 `RevAfter` 的形状。 |
| [isolation.md](isolation.md) 载荷的运行时隔离(2026-12-01,回答 EDSL.md 第 11 节待定问题 5) | 能按载荷隔离的只有同线程的 Compartment(SES、LavaMoat)和"每个载荷一个 Worker 加权限模型";`vm` 不是安全机制,ShadowRealm 仍在 Stage 2.7。推荐:lint 保留为纪律的定义,先加 `module.registerHooks` 模块闸门(实测有效,`process.getBuiltinModule` 可绕过),再在测试进程里试 SES 能否与宿主共存。 |
| [recheck.md](recheck.md) 复核(2026-11-30) | 冻结读取的贡献服务对依赖者不再是共享可变状态,所以提前截断、就地重绑、局部回卷的主要障碍对这类服务不成立;守卫可能只需管 `UProv`(推测)。收窄 `Hind` 宜先做 `RevAfter` 一路。 |
| [verification.md](verification.md) 验证与测试 | lockstep 模型测试适合测**运行时**,不适合测插件:插件是不透明的 TS,所以 checker 现有的自身比较判据要保留。合流定理保证无失败时落定状态唯一,因此抽取出的 `step` 在"落定"这个粒度上可以直接当 oracle。证明 Cordis 精化演算有四档路线,Iris 一档没有现成地基。 |
| [locality.md](locality.md) 波及范围(2026-12-11,对照 docs/properties/LOCALITY.md) | 没有找到 L1 式的定理:Kramer–Magee 把"不打扰未受影响的部分"写成设计目标而未证明,Hammer 证了范围给定时的不可观察,pluto 的最小性只对一个算法成立;"至多一次"的先例都靠调度器。`act` 无条件单调,冲突例外在实际组装。局部活性需要按动作的弱公平(守卫让 U 外的依赖者能阻塞 U)。另改正 components-dsu.md 对 Kramer–Magee 的一处转述。 |
| [literature-properties.md](literature-properties.md) 相关研究保证的大性质(2026-12-12,对照 docs/properties/PROPERTIES.md) | 九个领域的大性质归成十族,我们集中覆盖依赖存在、终态唯一、撤销精确、波及范围四族,且强于文献;缺的是过程中的一致性(原子升级、可串行化视图)、精化式替换与全抽象另一半、事件顺序与订阅边界、机密性;撤回后无使用、权威上界、能卸干净已由现有定理蕴含,只差写成推论。 |
| [close-reading-a/](close-reading-a/README.md) A 组精读(2026-12-13,四份笔记加综合) | P1 不同形状用 Leroy star 图加翻转引理,关系带名字部分双射 β,私有键即 Ahmed 的"岛",不需要演化世界或 prophecy;分 S0 按键索引带 β、S1 私有操作跳过、S2 私有 provide 与纯读取。P2 先证闭包一致 P2c(FRP 意义的无毛刺),ReachTwice 不是毛刺。 |
| [close-reading-bcd/](close-reading-bcd/README.md) B、C、D 组精读(2026-12-13,七份笔记加综合) | 文献承诺的大多已证或几步可得(从头一致、链接可靠、ESR、安装顺序无关、终态无干扰、lock freedom、BIP 组合);真正要扩模型的是 P3 emission、P4 持久表与迁移、批次在途隐藏、所有权转移;列出九条便宜的具名推论;更正 PROPERTIES.md 第 5 节与大性质报告的四处说法。 |
| [reading-list.md](reading-list.md) 待读文献的链接(2026-12-13) | 上一份报告之后待找文献的链接,分四组(无毛刺与可替换性的后续;事件投递、跨重载状态、批次原子与权威;待补核;未检索的系统),逐条打开核对过,并注明哪些没有开放全文。 |
| [shigma/](shigma/README.md) Shigma 的设计决策(2026-12-23,对照 SUGGESTIONS.md) | 汇总 cordiverse/cordis 全部 issue 与 PR 里作者说过的决策,195 条,引文逐字核对。默认并发、依赖要显式表达(#196、#418);`ctx.get` 是认可的"可能在"通道,可选依赖有意删除(#97、#454);恢复由外部驱动,被取代的加载的失败不算数(#165、#189)。据此改写了建议 2.2、2.3、2.4 与 m。 |
| [vharness.md](vharness.md) vHarness / veriDSH 与本仓库对照(2026-12-25,12-28 重写;arXiv 2612.20556,实测脚本在 [vharness-repro/](vharness-repro/README.md)) | 两边研究 dsh 的两层:vHarness 用 Verus 证 harness 控制面的一份 Rust 实现(G1 调用配对、G2 批准后执行、G3 插件生命周期),只证安全,规范与源码不公开;我们用 Rocq 证插件组合的演算,有活性、恢复、合流、波及范围,与 Cordis 之间靠对拍。缺口方向相反,只在卸载次序上重合。veriDSH 不改 Cordis 调度,只在旁边记账;它证的无环是活动图的不变式,不是演算用作活性前提的声明无环,成环的声明实测照旧永远 PENDING。50 个审计见证在 veriDSH 上结论不变,完整宿主上 A、A′、C 类的 15 个有效场景也与同版本 dsh 一致,L4 的 `twice_rank` 照旧复现;veriDSH 的 profile 换装反倒会抹掉启动后不久的停用(rc.4、rc.5 都复现)。 |
| [delimited-continuations.md](delimited-continuations.md) 定界延续与操作系统(2026-12-29,单篇论文对照:Kiselyov 与单中杰,CONTEXT 2007) | "请求加延续、由外面的权威解释"就是 `Prog` 与 `step` 的形状;该文靠旧版本撤销,会抹掉别人后来的改动,插件要用精确的逆。对话记录相当于一串帧,上下文压缩不满足 `Migrate.v` 的左逆前提(类比,未形式化)。延续能否多次使用取决于它是否含一次性资源(对照 Tov–Pucella 2011、Tang 等 2024、Affect 2025);局部回卷是另一种办法,先撤销再续上。空白是撤不回的外部写入,候选课题 D1–D4 用发件箱处理,未做。 |

## 现状(2026-11-30 核对;第一、二梯队状态 12-01 更新,第三梯队 12-02;2026-12-22 再核对)

调研写于 11-25。此后几天的工作没有照下面的课题排序做,包括 errors/、keys/、贡献键与 OPLIB、`Layer.v`、
`CatalogExtension.v`、EDSL 的原语与 lint、difftest 的各组对拍。但其中有几项落在了课题上,也让报告里的几处说法过时。
各报告正文没有改,以本节为准;课题排序表里的"状态"一列也按本节填写。
贡献模型、处理器视角对各报告论证前提的影响,见 [recheck.md](recheck.md)。

### 落在课题上的工作

| 工作 | 涉及的课题 | 关系 |
|---|---|---|
| difftest/:Cordis 的每个生命周期事件在抽取出的 `step` 上重放;rt.js 逐步对拍(`difftest/rt/`),后来扩到 `Intersect.v`、`Scoped.v`、`Async.v`、`Layer.v`、贡献键,以及键卫生的组合 | 第 6 项(验证 T1),验证 T2 与精化路线第 1 档 | T1 做了,方式与报告不同:有界枚举编排脚本,不用 fast-check 状态机;粒度是每一步,比报告设想的"落定"细。对 Cordis 的事件重放就是第 1 档的"轨迹检查"。T2 已做(2026-12-08,difftest/README.md"受控的完成时机"):完成时机由测试控制,撤销乱序时模型侧对可交换的逆换序 |
| errors/:失败按视图记录,合流包含失败(`vconfluence_failures`、`vstate_confluence`、`vspawn_confluence`、`vdynamic_agree`、`vstatic_assembly`) | 结构化并发 C2、C5,验证 T1 第 6 步 | 见下面"过时的说法"第 1 条 |
| errors/`AsyncKind.v`:每个理想失败恰好是被拒的读取、程序失败、操作失败之一 | 会话 D(`blame_chain`) | 只回答"这个 fiber 为什么失败"。"依赖者为什么没运行"的归因链已于 12-01 补上(`theories/Structured.v` 的 `blame_chain`);rt.js 据此输出诊断已于 12-02 做了(`Manager.why`/`explain`);Cordis 上的插件由 `checker/predict.mjs` 静态给出同样的原因链 |
| EDSL 分析器(`edsl/racket/sym.rkt`):未声明的键、未声明的 provide、反应中的 provide、每条到 `done` 的路径恰好提供每个声明的键一次、有秩 | 第 1 项(效应 A、会话 B) | 课题 1 的 EDSL 一半大部分有了。"同一路径上先对自己的键操作、后 provide"的检查与 Rocq 一侧的 `ProvOK`、`provok_total` 已于 12-01 补上(见课题排序表第 1 项) |
| keys/:导出名有多个提供者时按优先级解析,冲突是值,不是失败 | 第 1 项 | 在 keys 扩展里,`EConflict` 的一部分来源变成了值 |
| 贡献模型与 OPLIB:只有 `Read`/`Put`,服务义务按构造成立;EDSL 中 G 取全关系 | 第 9 项(效应 C) | 对 EDSL 插件,`Covers G` 由构造满足,链接期相遇检查的必要性下降。TS 一侧的静态扫描已于 12-01 做了(`checker/scan.mjs`,与审计的 S1 判定 24/26 一致) |
| 载荷 lint(`edsl/lint.js`,PROTOTYPE.md 10.15);载荷只收到受限的能力对象;`seal` 让卸载后的闭包作废 | 第 9 项(效应 B) | 能力化做了"能力对象 + 静态纪律"这一半。运行时一侧 12-01 加了模块闸门(PROTOTYPE.md 10.22)与 SES 试验(10.24):lockdown 与运行时、Cordis 共存,闭包载荷可选在 Compartment 里加载;交给载荷的对象 harden、npm 依赖、dsh 宿主在 lockdown 下能否运行未做 |
| 交集生命期(`Ext/Intersect.v`)、调用期作用域、资源原语 | 效应 E(`effect`/`bracket`) | 作用域内的效应已经以另一种形式进了模型(带载荷的反应、`calls`),没有走 Hefty 式展开。课题 E 基本被取代 |
| 异步获取先落地再卸载(137e800,[RESOURCE-EXACTNESS.md](../../errors/RESOURCE-EXACTNESS.md)) | 结构化并发 C3;rust 结论 3 | 对外部资源,EDSL 选了"落地"策略,与核心的 `may_step` 一致。两段式运行时的模拟定理已于 12-02 证了(`theories/TwoPhase.v`,落地与放弃两种策略) |
| `Layer.v`、`edsl/runtime/layers.js` | retractable-folds 课题 1 | 所有者仍每次从全部层重算(`effVal`),增量推导没做 |

### 过时的说法

1. **"有失败时合流不成立"。** 出处:verification.md 第 0 节和对照表,concurrency.md C2 第 3 步与 C5,
   rust/assurance.md 第 6 条与对照表。errors/ 的扩展把失败按视图记录,另加义务 `HNoRej`、`HProv` 和 spawn 义务 B;
   在这些前提下合流包含失败,两次执行的失败集合相同。核心演算没变,`Summary.v` 仍以终态无失败为前提。由此:
   - concurrency C2 的主要动机("重试是否影响合流")弱了。依赖换了提供者时清除失败,已经是 errors/ 的一条规则;
     剩下的是同一视图下由监督者发 `O-Reset` 的部分,12-01 已由 `Ext/Supervisor.v` 补上(`sup_agree`)。
   - verification T1 第 6 步"有失败时给出可达 quiet 状态的集合",在 errors/ 的规则下可以退回单一 oracle。
2. **"dsh 是否需要 `Try`/补偿结构"**(本文件可靠性说明)**仍然未查证**。137e800 去掉的是 EDSL 运行时对
   "放弃加载时在途获取"的补偿,和 reversibility 课题 4 的 `Try P Q`(失败后撤销一段、改走替代分支)不是一回事。
3. **rust 结论 3"取消 future 就是 `L-Divert` 的放弃"。** 对服务操作仍然成立;对外部资源的异步获取,EDSL 选择了
   不放弃、先落地(137e800)。Rust 版若要在获取途中放弃,就要承担 RESOURCE-EXACTNESS.md 末尾说的另一条补偿义务。

## 总体结论

1. **演算处在几个领域的交点上,但哪一个领域都没有把它整个覆盖。** 每个方向都找到了精确的局部对应:
   - 自由单子与处理器;
   - 高阶锁的拥有者/客户纪律;
   - 结构化并发的作用域不变量;
   - 可逆计算的 Square Property;
   - ESR。

   但下面三样东西,任何一个领域都没有同时具备:
   - 共享可变服务上的精确撤销;
   - 动态满足的余效应;
   - 合流,也就是"任意调度的终态与静态组装一致"。

   这正是对外表述时可以主张的贡献。

2. **合流是最独特的结果。** DSU 和组件模型的文献按计划执行重配置,Nix 靠构造保证结果唯一,Kubernetes 由用户显式写出期望状态。演算里没有显式的期望状态,合流定理正好用来定义它。

3. **我原先对会话类型的判断偏乐观。** manifest sharing 能给共享服务一个类型上的定位,但给不了撤销和交换方面的元理论。对演算更有用的是会话类型文献里两种证明技术:
   - 按秩证明无死锁;
   - 线性地持有句柄。

   给服务操作加协议这条路,两份报告都不建议走。

4. **几个方向在同一个结构上相遇。** 依赖边与父子边上的"区间嵌套"至少出现了四次:
   - 可逆计算课题 2 的嵌套引理;
   - 会话类型课题 A 的等待关系;
   - 结构化并发课题 C1 的 `dag_scoped`;
   - 会话类型课题 D 的归因链。

   这说明值得先把等待关系与嵌套抽成一个公共文件,后面几个课题都建在它上面。

## 课题排序

按三条标准排序:与现有成果的贴合度、预期收益、工作量。
课题号指向对应报告中的编号。表中提到的定理名原是报告提议的新引理;做了的课题,"状态"一列给出仓库里实际的名字(多数照提议,如 `waits_above`、`blame_chain`、`sup_agree`;也有改了名的,如提议的 `dag_scoped` 实际是 `installed_closed`)。

### 第一梯队:小,贴合度高,能直接引用

| # | 课题 | 来源 | 产出 | 工作量 | 状态 |
|---|---|---|---|---|---|
| 1 | **提供状态的静态判断**。由检查推出 `Total`/`TotalProv`,排除插件自己造成的 `EConflict` 和 `EUnresolved` | 效应 A + 会话 B(两份报告独立提出) | `Summary.v` 的组件义务从假设变成检查结果;EDSL 分析器多两项检查 | 小到中 | 完成(2026-12-01):Rocq 一侧 `theories/ProvCheck.v`(`ProvOK`、`provok_total`、`checked_no_self_fail`,汇总定理以检查代替 `TotalProv`);EDSL 两版分析器补上"provide 之前使用自己的键"一项,反例 `bad/early.rkt` |
| 2 | **等待关系与嵌套的公共引理**:`waits_above`、`rank_progress`,用它们重证 `quiet_settled` | 会话 A,结构化并发 C1 | 无死锁与优先级类型的对应变成"同一条引理的实例";后面三个课题的地基 | 小 | 完成(2026-12-01,`theories/Waits.v`);`OptProgress`、`IntersectLive` 已改用 `quiet_settled_by_waits` |
| 3 | **执行级结构定理**:结构化生命期、失败局部性、"为什么没运行"的归因链 | 结构化并发 C1、C4,会话 D | 对外可引用的陈述;Cordis 可以据此输出诊断 | 小到中 | 完成(2026-12-01,`theories/Structured.v`):`installed_closed`、`gone_forever`;失败局部性 `fail_step_local`、`unload_local`、`retire_local`;归因链 `blame_chain`、`blame_chain_reachable`。rt.js 的诊断输出已做(12-02,`Manager.why`/`explain`,`edsl/test/why.js`);对真实 Cordis 上的 dsh 插件由 `checker/predict.mjs` 静态给出 |
| 4 | **ESR 定理**:把收敛、保持、期望状态写成一条与 Anvil 同形的陈述 | 增量 A | 演算在声明式协调工作中的定位 | 小 | 完成(2026-12-01,`theories/Ext/ESR.v`);含失败的匹配就是 errors/ 的 `vstatic_assembly`,不另打包 |
| 5 | **静态预测终态**,外加 reluctant 策略的反例 | 组件 C4、C1 | 对插件清单运行的检查工具;对 Cordis 的设计依据 | 小到中 | 完成(2026-12-01):`theories/Predict.v`(`predict_settled`,含 spawn;`predict_static`,无 spawn 时由初态算出)、`theories/Counterexamples/Reluctant.v`(`reluctant_not_confluent`)。对插件清单运行的工具已做(12-02,`checker/predict.mjs`):在真实宿主的服务图上预测 28 个插件,装到真实 Cordis 上对照,可比的 25 个全部一致 |

### 第二梯队:中,带来新的保证或工具

| # | 课题 | 来源 | 说明 | 状态 |
|---|---|---|---|---|
| 6 | 抽取 `step`,对 `edsl/runtime/rt.js` 和真实 Cordis 做落定粒度的 lockstep 测试 | 验证 T1 | 复用 checker;检查的是运行时这一环的信任假设 | 完成,超出计划:逐步对拍,覆盖到各扩展 |
| 7 | 监督者作为编排扩展 | 结构化并发 C2 | `scomps` 不看 `IReset`/`IRestart`,所以"重启的次数与时机不影响合流"几乎可以直接由 `dynamic_agree` 得到 | 完成(2026-12-01,`theories/Ext/Supervisor.v`):预算内的重置与重启是编排输入(`srun_drun`),终态与重试的次数、时机无关并等于静态组装(`sup_agree`、`sup_static`),rest_for_one 由目标完成(`sup_rest_for_one`)。升级(预算用完时 dispose)与监督非根 fiber 未做。升级与监督非根 fiber 已做(2026-12-17,`theories/Ext/Escalate.v`):被放弃的根相同则终态一致(`esc_same_gives`),放弃集合取决于调度(`gives_depend_on_schedule`),合流一档下也是(`gives_depend_on_schedule_conf`,REVIEW3 B1) |
| 8 | 沿依赖边收窄 `Hind`,证明多个 fiber 整体撤销的恢复精确性 | 可逆 2 | 减弱服务义务;依赖第 2 项的嵌套引理 | 部分(2026-12-01,`theories/RecoveryDep.v`):按操作对收窄了一个方向:依赖者待撤的逆对提供者自己的操作不必撤销独立(`CoPairD`;新不变式 `LoadFree`:Loading 的 fiber 的 provision 没有人解析)。反方向仍要 `Hind`:影子存储保留依赖者的操作而跳过提供者的,提供者的逆要挪过它们。`Recovery.v` 改成只在 `ShiftOK`、`CommOK` 两处用独立性,原有定理签名不变。按状态的一条(`RevAfter`)与多个 fiber 整体撤销仍未做。多个 fiber 整体撤销已做(2026-12-14,`RecoveryGroup.v`);按状态的一条已做(2026-12-17,`theories/RecoveryAfter.v`):只在"a 之后"的状态上要求挪动,不要求逆的交换,`FrozenContrib`、`Listeners` 有了恢复精确性;多个 fiber 整体撤销的按状态版本已做(2026-12-20,`RecoveryAfterGroup.v`);与 `CoPairD` 叠加已做(2026-12-21,`theories/RecoveryAfterLoc.v` 的 `recovery_dep_after`:不带失败的挪动与失败的一半都只对 `CoPairD` 的对要求) |
| 9 | 能力化的 EDSL 运行时;余效应推断与跨插件相遇检查 | 效应 B、C | 让审计中的 S3 写法写不出来;把 `Covers G` 变成链接期检查 | 部分,又进一步(2026-12-01):SES 试验(PROTOTYPE.md 10.24)——lockdown 下 29 条运行时测试全过,闭包载荷可选在 Compartment 里加载,反例 8 项成立;交给载荷的对象 harden、npm 依赖、dsh 宿主在 lockdown 下能否运行未做。TS 静态扫描 `checker/scan.mjs`:未注入读取与撞名,与审计的 S1 判定 24/26 一致。EDSL 一侧的 `Covers G` 在贡献模型下由构造满足,未另做链接期检查 |
| 10 | TLA+ 有界精化;服务操作的线性一致性测试 | 验证 T4、T3 | 回答"放宽某个原子性假设会不会坏"这类在 Rocq 里改起来很贵的问题 | 部分(2026-12-01):`tla/`——演算与 Cordis 式实现的有界模型,TLC 检查拆开的 Begin 加 epoch 复查精化演算、不复查即违反 `ViewBound`(D6 的 TOCTOU)、并发撤销违反恢复(差异 e);M7 的活锁未做。`checker/linear.mjs`——按 D6 的三条测逻辑原子性:并发历史里混入监听器与回调的重入读写、介质写失败,Wing–Gong 判定;对照组分别抓到违反第 1 条(丢写)与第 2 条(批量操作中途通知)的实现;dsh 的 storage-domain 表与 credentials-local 都通过(12-02)。webServer、tools 的登记是同步的,第 1 条按构造成立,第 2 条未测;settings/config-editor 依赖太多,未测 |

### 第三梯队:大,或者研究性质

- `recovery_exact` 放进 Lanese–Phillips–Ulidowski 的公理框架(可逆 1)。收益在于理论定位,不产生新结论。
- 局部回卷,只重做受影响的后缀(增量 B)。要放宽 `unload_waits`。(2026-12-17 起合流已有 Rocq 证明,见下表。)
- 持久状态与状态迁移(组件 C2)。合流对持久部分一般不成立。
- 两段式运行时对演算的模拟(结构化并发 C3)。
- Iris 精化证明(验证 T6);用连通图方法重证无死锁(会话 E)。

截至 2026-11-30,这一梯队都未做。2026-12-02 的状态:

| 课题 | 状态 |
|---|---|
| LPU 公理框架(可逆 1) | 完成第 1–3 步:`theories/Reversible.v`。抽象的带独立关系的 LTS,由 Loop Lemma 与 Square Property 推出"按 ≍ 改写后的轨迹照样能跑,终点 ≃"(`rews_cofinal`);在服务存储上实例化,`Witnessed` 是 Loop Lemma(`store_loop`),`RevertIndep` 的两半是 Square Property(`store_square`);`Service.omission` 成为它的推论(`omission_lpu`)。第 4 步(演算的 `L-Step`/`L-Undo` 投影到这个 LTS,得到 `recovery_exact` 的第二个证明)未做。第 4 步已做(2026-12-17,`theories/RecoveryLPU.v`):`recovery_lpu` 从初始状态出发、前提不变,结论是真实状态 ≃ 删去 n 以后轨迹的终点;连到影子存储的 `shadows_agree` 仍用 `recovery_from_init`,所以不是影子陈述的独立第二证明(REVIEW3 A7);一般起点未做 |
| 局部回卷(增量 B) | 有界模型检测:`tla/Rewind.tla`。只对不提供键的 fiber 开放;撤到变化的键上的操作之下,保留其余,等这些键重新可见后从回卷点继续。TLC 在预算 6 上查出:安全、恢复、无死锁、收敛都成立,终态与整体重载相同(`Canonical`)。也查出一个设计上的必要条件:等待中的 fiber 必须随时可以退回整体卸载,否则它等的键若永不回来(提供者被 dispose),它永远停在 Loading。Rocq 版(2026-12-17,`theories/Ext/Rewind.v`):安全、不留痕迹、与整体重载一致(`rewind_confluence`,相对于一次核心执行);2026-12-18 收紧 `es_deeper` 要求进展,证了存在形式的活性(`rewind_settles`)与再深一层的次数上界(`deeper_bound`);2026-12-19 证了终止(`theories/Ext/RewindTerm.v`,不要公平性);第四轮审查后终止不要 `Total`,活性对任意扩展执行(含编排与反应)到达的状态成立(`rewind_settles_orch`),终止推广到夹着不含反应的编排步的执行(`rewind_converges_orch`);2026-12-20 终止只要叶子组件不 spawn,编排步里也可以有非叶组件的反应;2026-12-21 起活性不要程序有界,2026-12-22 起终止也不要(`RewindTerm.v` 改用 `TermWF` 的度量);2026-12-27 提供键的 fiber 也回卷,终止的度量改成按秩逐层,对一切扩展步成立,编排之后的终止也不再排除反应;同日持有 spawn 项的 fiber 也回卷(`es_retire`,先处置子 fiber),仍只对根;带编排的合流未做 |
| 持久状态与迁移(组件 C2) | 完成第 1 步:`theories/NoMigration.v`。撤回 provision 的那一步,它的状态 ≃ 创建时的初始状态(`withdraw_initial`、`withdraw_initial_reachable`),即核心演算卸载时没有可迁移的状态;用到一条新不变式 `OpSrc`(操作项指向视图里解析的 provision,或下方有自己的 `UProv`)。持久部分与 `O-Upgrade` 未做。第 2–4 步已做(2026-12-17,`theories/Ext/Persist.v`;第 1 层活性 `persist_live` 12-18 补上,REVIEW3 B8):持久表放在演算旁边,原子升级 `PUpg` 与"处置、迁移、插入"同执行、拒收时是空操作,合流以持久表为输入 |
| 两段式运行时(结构化并发 C3) | 完成:`theories/TwoPhase.v`。prepare 之后 commit:落地即 `L-Step`,放弃即 `L-Divert`(只在目标离开承诺视图时),prepare 与丢弃过期的标记不动演算状态(`rstep_sim`);于是运行时的每个执行投影为演算的执行,汇总定理的安全、活性、恢复各层对两种策略都成立(`rt_wf`、`rt_live`、`rt_recovery`)。TLA+ 一侧的 `ImplRecheck` 是同一件事在有界模型上的版本 |
| Iris(验证 T6、会话 E) | 做过第一步(守卫在 HeapLang 里的实现及其 Iris 证明,`iris/Guard.v`),2026-12-22 已删去(最后见于提交 5e5c0b8)。与 `Calculus.step` 的精化、连通图方法未做 |

### 不建议做

- 给服务操作加会话协议。
- 把四态生命周期做成类型状态。
- DS dynamic 式的就地重绑(组件 C5)。报告预计结论多半是否定的。

## 可靠性说明

- **参考文献。** 各报告的参考文献都经检索核对过。完全未核实的有几条,如 Korth 等的 VLDB 1990、quickcheck-state-machine;另有几条只核实了部分字段,如作者名或卷号。这些在各报告中都已逐条标出。
- **转述依据。** 少数条目的内容转述只依据摘要或二手材料,文中也已注明。
- **定理名。** 报告里被当作已有定理引用的 Rocq 名字,都在仓库中检索确认过存在。候选课题里出现的新名字是提议;其中做了的(如 `waits_above`、`blame_chain`、`sup_agree`)现在仓库里已有,没做的仍只是提议,以"课题排序"一节的状态列为准。
- **未查证的工程事实。** 有几项报告没有查证,例如 QuickChick 是否支持 Rocq 9.1,以及 dsh 是否真的需要 `Try`/补偿结构,开工前需要先确认。
  截至 2026-11-30 两项都仍未查证;137e800 去掉的补偿是另一回事,见"现状"一节。

## 附：调研计划:Cordis 演算与 PL 技术的结合点

### 1. 目的

本仓库已经把 Cordis 的生命周期形式化为一个演算([docs/calculus/RULES.md](../calculus/RULES.md)),并证明了保持性、顺序、
恢复精确性、进展、终止、合流。这次调研要回答的问题是:

> 哪些 PL 领域的现成技术,能 (a) 给这个演算一个理论定位,借用已有的元理论;
> (b) 给 Cordis 或 dsh 插件提供新的静态保证或工具;(c) 反过来,Cordis 的哪些特征是那些领域还没处理好的。

调研的产出不是综述本身,而是**可以动手的课题**:每个课题写明对应演算里的哪条规则或哪个定理、要做什么、
预期得到什么、风险在哪里。

### 2. 演算中值得对照的特征

调研时以这些特征为锚,逐一看各领域有没有对应物:

| 编号 | 特征 | 演算中的位置 |
|---|---|---|
| F1 | LIFO 撤销日志 `acc`,每个操作带逆 | `L-Step` 的 `Op`,`L-Undo`;`Recovery.v` |
| F2 | 守卫 `¬held`:别人仍依赖我的 provision 时,我不撤销任何一项 | §4.2 守卫;`Ordering.unload_waits` |
| F3 | target 驱动:声明期望状态,生命周期规则逐步收敛 | `target`,`quiet`;`Progress.v`、`Termination.v` |
| F4 | 依赖 `d(c)` 是对上下文的需求,提供 `p(c)` 静态声明 | 余效应上下文;`O-Insert` 的前提 |
| F5 | 共享服务:一个 provision 被多个依赖者同时解析、读写 | Binding `⟨pid, o, s⟩`;`resolves` |
| F6 | 父子 fiber,父卸载时先请子退出再等待 | `L-RetireChild`;`parent_waits_child` |
| F7 | 加载中途可放弃(divert)、可落地,失败带错误停住,外部重置 | `L-Divert`、`Fail`、`O-Reset` |
| F8 | 运行期效应:事件反应是子 fiber,可单独撤销 | `O-React`;`Runtime.effect_exact` |
| F9 | 合流:任意调度的终态与静态组装一致(服务状态在 ≃ 意义下) | `Confluence.v` … `Dynamic.v` |
| F10 | 热重载:restart、配置更换、依赖替换引起的重新加载 | `O-Restart`;设计点 l |

### 3. 调研方向

每个方向一个文件,放在本目录。

| 文件 | 方向 | 主要对照的特征 |
|---|---|---|
| [reversibility.md](reversibility.md) | 可逆计算与补偿:RCCS、因果一致可逆性、可逆 π、saga 与补偿事务 | F1 F2 F7 F8 |
| [effects-coeffects.md](effects-coeffects.md) | 效应系统、余效应、分级类型、代数效应与处理器 | F1 F4 F8 |
| [session-types.md](session-types.md) | 会话类型、共享会话、优先级与无死锁、取消、类型状态 | F2 F5 F6 F7 |
| [components-dsu.md](components-dsu.md) | 动态组件模型与动态软件更新:OSGi、Fractal、依赖注入、DSU、Erlang 热加载 | F3 F4 F10 |
| [incremental.md](incremental.md) | 增量计算与声明式协调:自调整计算、FRP、React、Kubernetes 控制器、构建系统 | F3 F9 F10 |
| [concurrency.md](concurrency.md) | 结构化并发、取消、Erlang/OTP 监督树 | F6 F7 |
| [verification.md](verification.md) | 验证与测试:Iris/分离逻辑 refinement、模型检测、状态机性质测试 | F9;`checker/` |

每个文件的结构:

1. **领域概览**:核心概念和代表工作,只写与本演算有关的部分。
2. **对照表**:领域概念 ↔ 演算中的规则、定义或定理,注明是精确对应、近似对应还是只有形似。
3. **差异**:演算有而该领域没有的,或反过来。
4. **候选课题**:每个课题写目标、做法、预期产出、风险、工作量粗估(小/中/大)。
5. **参考文献**:每条都核对过作者、题目、会议或期刊、年份;核对不了的标注"未核实"。

### 4. 方法

- 先读 [docs/calculus/RULES.md](../calculus/RULES.md) 和 [docs/calculus/DESIGN.md](../calculus/DESIGN.md),定位上面的十个特征。
- 每个方向检索经典工作和近五年的工作,优先读原论文的摘要和相关章节,不凭记忆写引用。
- 对照时落到具体规则和 Rocq 定理名,不停在类比层面。
- 七个方向互相独立,并行调研;最后由一个人统一核对引用、去重、排序。

### 5. 产出

- 七个方向文件。
- [README.md](README.md):索引、总体结论、课题排序(按与现有成果的贴合度、预期收益、工作量)。

### 6. 不做的事

- 不改动演算、证明和其他目录。
- 不追求文献完整;一个方向找到能支撑课题判断的代表工作即可。
- 插件业务逻辑的验证不在范围内,与整个仓库一致。
