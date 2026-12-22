# 失败进模型:errors/ 的文献定位

日期:2026-11-30。对照对象:errors/ 扩展([errors/DESIGN.md](../../errors/DESIGN.md))。对照的原则是 DESIGN 0.2 节的
P1(失败由程序与输入决定,不由调度决定)、P2(暂时的障碍是等待,不是失败)、P3(失败局部,撤销不失败)、
P4(失败可归因)、P5(保守)。11-25 的七份报告写在 errors/ 之前;结构化并发、OTP 监督见 [concurrency.md](concurrency.md),
自调整计算、Adapton、构建系统、Kubernetes 控制器见 [incremental.md](incremental.md),这里不重复,只补与失败有关的部分。

简短的回答:

1. **失败按视图记录。** 构建系统对失败有三种做法:不缓存(Bazel 的动作缓存、默认的测试缓存、今天的 Nix),
   按输入缓存(Build Systems à la Carte 把错误当作值 `Either e v`、Salsa 的查询结果、Bazel `--cache_test_results=yes`、
   早年 Nix 的 `build-cache-failure` 与 Hydra),缓存到显式重置为止(React error boundary 的默认行为、核心演算、Cordis 现状)。
   errors/ 属于第二种,键是依赖的 provision id;同视图的重试交给 `O-Reset`,即第三种的重置。构建系统可以选"不缓存",
   因为每次调用只跑一遍;长期运行的运行时选"不缓存"就是无限重试,`vtermination` 不再成立。
   `react-error-boundary` 的 `resetKeys` 是近似对应:键变了就重置,但键由程序员挑选,不是依赖本身。
2. **合流包含失败与 quasi-determinism。** 是不同类型的保证,在各自的范围内 errors/ 的更强。LVars/LVish 的
   quasi-determinism 说"两次运行要么结果相同,要么有一次是整体的 `error`";Par monad 说"要么一致地给出同一个值,
   要么一致地没有值"。两者的失败都是整个程序的失败。errors/ 的失败是单个 fiber 的、局部的,终态里有一个失败集合,
   定理(`vconfluence_failures`、`vspawn_confluence`、`vdynamic_agree`)说这个集合本身与调度无关,没有"或者出错"的出口。
   代价是更强的前提:`HNoRej`、`HProv` 与 spawn 义务 B 对每个组件、每个服务提出要求,而 LVars 的结论对语言中所有程序成立。
   另一个区别:LVars 的 `error` 是吸收态,errors/ 的失败会被清除(非单调),确定性只在 quiet 状态上陈述。
3. **等待与失败。** 文献中最接近 P2 的是数据库的锁等待(冲突锁一定会释放,于是等;死锁才中止)和
   Build Systems à la Carte 的重启调度器(依赖尚未建好的任务被推迟,不算失败)。Kubernetes 的 `Pending`
   覆盖调度与拉取镜像的等待,与 P2 一致;但 `CrashLoopBackOff` 是对同一输入按时间退避重试,errors/ 不这样做。
   systemd 的 `Requires=` + `After=` 让依赖失败传播为本单元不启动,`Requisite=` 在依赖未激活时立即失败,两者都与 P2、P3 相反。
4. **外部读取。** `Async.v` 把读取按世界展开(`unfold`),就是"用一个固定回答函数的处理器解释读操作"。
   record/replay(rr)和确定性模拟(FoundationDB)是同一个思路的工程形态:把非确定的外部回答变成输入。
   `unsafeInterleaveIO` 是反面:读取的时机由求值顺序决定,同一个纯函数能观察到不同结果。
5. **释放失败。** Java try-with-resources 的规则"一个资源关闭时抛错不妨碍其余资源关闭"与 P3 一致,
   但关闭异常仍会传播(或挂到主异常上);Rust `Drop` 没有返回值,失败只能吞掉或 panic;Python 曾因清理异常掩盖用户异常而
   改为忽略清理错误。errors/ 的做法(记为泄漏、不传播、令牌恰好入账一次)在这些语言里都没有对应的"泄漏日志 + 精确性"保证。

## 1. 领域概览

只写与 errors/ 有关的部分。

### 1.1 失败的结果缓不缓存,按什么键失效

**Build Systems à la Carte。** 模型假设每个 `compute` 都成功;第 6.1 节说,失败可以把值类型实例化为 `Maybe v` 或
`Either e v` 来表示,这样错误就和别的值一样存进 store、进 trace,输入不变就不重算,输入变了就失效;代价是构建系统
不能对错误做特别处理(例如提前中止)[MokhovMPJ18]。这就是"按输入缓存失败"的最一般形式:失败的键与成功的键相同,
都是 trace 记下的依赖。同一篇的重启调度器(Excel、Bazel)里,任务若因依赖尚未处理而"失败",调度器把它推迟,
等依赖建好再重启;这种"失败"不进 store,是等待。

**Bazel。** 两处不同的做法:

- 动作缓存不存失败的动作。BuildGrid 的议题记录了 Bazel 一方的决定"不允许缓存失败的动作",并提到 REAPI
  规范里没有写下这条限制 [BuildGrid151];Bazel 的提交"remote: don't upload failed action outputs"(修复 #7232,只经检索结果的标题核对)也停止上传失败动作的输出。
- 测试结果:`--cache_test_results=auto`(默认)下,测试失败过就重跑,即使输入没有变;取 `yes` 时"可能也缓存测试失败"
  [BazelManual]。前者是不缓存,后者是按输入缓存。

**Nix 与 Hydra。** Nix 曾有 `build-cache-failure` 选项,在本地记下失败的 derivation(键是 derivation,即输入的哈希),
`nix-store --clear-failed-paths` 清除。Dolstra 在 NixOS 论坛上解释后来去掉它的原因:基本只有 Hydra 用,Hydra 已有自己的
负缓存;并且"很难区分暂时的失败和永久的失败" [NixDiscourse]。Hydra 缓存失败,但配有一套重启构建的机制。
这句话直接对应 P2:按输入缓存失败,前提是失败只由输入决定;暂时的失败混进来,缓存就把它变成永久的。

**Shake。** `shakeErrorsDatabase` 返回上一次运行在哪些键上出错,文档说"之前依赖的东西运行时出错,依赖它的东西会被重新运行"
[ShakeDB]。同输入的失败规则在下一次构建中是否重跑,文档没有直接写,本文不下结论。

**Salsa / rust-analyzer。** Salsa 记住 tracked 函数的返回值和它读过的输入,输入不变就返回记住的值 [SalsaBook];错误按惯例
写在返回值里,或者通过 accumulator 作为旁路信息(诊断)收集。于是"错误按输入缓存"是默认行为。另一方面,查询的取消
(有写者等待时)以 panic 实现,载荷是 `Cancelled` [SalsaCancelled]:被取消的查询不是失败的结果,而是"之后重做"。
这与 P2 同构:可以消失的障碍不留下结果。

**Adapton、Buck2。** 本次检索没有找到 Adapton 对失败计算的专门处理,也没有找到 Buck2 官方文档对失败动作缓存策略的说明,
这里不下结论。

**React。** error boundary(`getDerivedStateFromError`)捕获子树渲染时的错误、显示后备 UI;官方文档的例子里错误状态一经
设置就不清除,直到组件重新挂载 [ReactComponent]。`react-error-boundary` 包的 `resetKeys`:"这些键改变时,重置已触发的
error boundary",用于"错误条件与某个可以用键唯一标识的状态相关"的情形;`resetErrorBoundary` 由后备 UI 调用,清除错误
并重试 [REB]。React 本身的 `key` 变化让子树从头重建、状态全部丢弃 [ReactResetState],也能用来清除 boundary 的错误。
README 没有说明 `resetKeys` 怎样比较。

### 1.2 确定性并行里的失败

**Par monad。** IVar 只能 `put` 一次,重复 `put` 是错误;语义里把它建模为"没有转移"。确定性的陈述是:`runPar M`
要么一致地产生同一个值,要么一致地不产生值(语义上等于 ⊥)[MarlowNPJ11]。失败是整个 `runPar` 的,而且两个 `put`
竞争时 `runPar` 不会结束,而不是给出依赖调度的结果。

**LVars。** 只有单调写(取最小上界)和阈值读时,冲突的写"确定地"抛出异常,类似 IVar 的 multiple put [KuperN13,
引自 KuperTKN14 第 2 节]。加入 freeze 与事件处理器之后,freeze 与写不交换,得到 quasi-determinism:
两次终止的运行,终态在位置重命名下相同,或者其中一个是 `error`(定理 1);`error` 是唯一的、吸收的配置
[KuperTKN14]。LVish 的 `runParThenFreeze` 把 freeze 推到所有写完成之后,恢复完全的确定性。PLDI 2014 的 LVish 论文
把这套做法扩展到更多效应 [KuperTTN14]。

**确定性并行 Java(DPJ)。** 用类型与效应系统(区域、效应规约、交换的调用效应)静态保证并行部分无干扰,从而确定
[BocchinoADA+09]。本次没有核对它对异常的处理,不作比较。

**不精确异常。** Haskell 的不精确异常让一个纯表达式的语义是一个异常集合,实际抛出哪个由实现决定,以保留优化所需的
代数律 [PeytonJonesRHHM99]。它确定的是"是否出错",不确定"出哪个错"。

### 1.3 等待还是失败

- **数据库的锁。** PostgreSQL 文档:只要没有检测到死锁,请求锁的事务会无限期等待冲突的锁释放;检测到死锁时中止其中一个
  事务,中止哪一个难以预测 [PGLocks]。等待的理由是持锁者一定会结束;死锁时这个理由不成立,才中止。
- **Kubernetes。** `Pending` 包括等待调度和下载镜像的时间;`Failed` 指所有容器已终止、至少一个失败、且不会自动重启。
  容器反复失败时,kubelet 以 10s、20s、40s…… 的指数退避重启,上限 300 秒,正常运行 10 分钟后重置;这时
  `kubectl` 显示 `CrashLoopBackOff` [K8sPod]。
- **systemd。** `Wants=` 的依赖启动失败不影响本单元;`Requires=` 的依赖激活失败且设了 `After=` 时本单元不启动;
  `Requisite=` 的依赖若未激活,本单元立即失败;`BindsTo=` 在依赖意外停止(含失败)时停止本单元 [SystemdUnit]。

### 1.4 外部读取的确定性

- **处理器。** Plotkin 与 Pretnar 的处理器是对程序语法的折叠([effects-coeffects.md](effects-coeffects.md) 第 1 节已讲)。
  把读取操作交给一个"按固定函数回答"的处理器,结果就是不再含读取的程序。
- **record/replay。** rr 在用户态记录真实的低并行度程序并重放,开销低 [OCallahanJFH+17]。这一类工具的共同做法是把
  非确定的外部输入记下来,重放时按记录回答。
- **确定性模拟。** FoundationDB 先写了确定性的随机模拟框架,再写数据库;网络、磁盘、进程故障都在模拟中注入,同一个
  种子给出同一次运行 [ZhouXS+21]。外部世界整个成了输入。
- **惰性 IO。** `unsafeInterleaveIO` 让 IO 推迟到值被需要时才执行 [BaseUnsafe]。Kiselyov 2009 年在 Haskell 邮件列表上
  给出例子:一个类型为 `Int -> Int -> Int` 的纯函数,按参数求值顺序不同返回不同整数 [Kiselyov09];讨论中 Marlow 同意
  惰性 IO 的副作用能在纯代码中被观察到。

### 1.5 释放失败

- **Java。** JLS 14.20.3:资源按初始化的逆序关闭;一个资源关闭时抛出的异常不妨碍其余资源关闭;若之前已有异常(初始化、
  `try` 块或别的资源关闭),这个异常被"抑制",即 `addSuppressed` 挂到主异常上。没有主异常时,最右边资源的关闭异常
  成为主异常并传播 [JLS21]。
- **Python。** PEP 654 的动机之一:`tempfile.TemporaryDirectory` 的 `__exit__` 中清理出错,掩盖了用户的异常(用户异常只
  作为清理异常的上下文),当时的修复是让清理忽略错误;PEP 认为可以改为抛出包含两者的 `ExceptionGroup` [PEP654]。
- **Rust。** `Drop::drop` 没有返回值;文档建议不要在 `drop` 中 panic,因为展开期间再 panic 很可能中止程序;即使 `drop`
  panic,值也被视为已经 drop [RustDrop]。
- **Haskell。** `bracket` 在体抛出异常时先运行释放、再重新抛出;释放本身抛出时哪个异常传播,`base` 文档没有写
  [BaseException]。haskell-cafe 上有帖子说当前行为是丢弃原异常、传播释放的异常 [HaskellCafeBracket],未在文档中核实。

## 2. 对照表

"程度"一列:**精确** = 同一性质,可直接互译;**近似** = 主体一致,有明确差别;**形似** = 只有外形相同。

| 领域概念 | errors/ 中的对应 | 程度 | 说明 |
|---|---|---|---|
| 错误作为值进 trace,按依赖失效(BSaC 6.1,`Either e v`) | 失败按视图记录:`fview`,规则 `VClear`(`ViewFail.v`) | 近似 | 键都是依赖;BSaC 按依赖的**值**(verifying trace 比较哈希),errors/ 按 provision id,内容相同的重新 provide 也清除 |
| Salsa:输入不变返回记住的结果(含错误值) | `vquiet_current`:quiet 时每个失败都在当前 target 下 | 近似 | Salsa 按需、按输入版本;errors/ 急切,依赖换了提供就自动重试 |
| Bazel `--cache_test_results=yes`、早年 Nix `build-cache-failure` | 同上;同视图的重试只有 `O-Reset` | 精确(策略层) | 都是"同输入的失败不重做,外部显式清除"(`--clear-failed-paths` ≈ `O-Reset`) |
| Bazel 动作缓存不存失败、默认测试缓存重跑失败 | 无 | — | 对长期运行的运行时就是无限重试,与 `vtermination` 冲突 |
| Nix 去掉失败缓存的理由:暂时与永久难以区分 | P2;5.2 节"一次运行中同一请求同一回答" | 近似 | errors/ 把区分前移到模型:暂时的障碍是等待,外部回答在一次运行内固定 |
| `resetKeys` 改变时重置 error boundary | `VClear`:target ≠ 记录的视图时清除 | 近似 | `resetKeys` 由程序员挑,可以漏键或多键;errors/ 的键就是依赖,由规则自动维护 |
| `resetErrorBoundary`;React `key` 变化重建子树 | `O-Reset`;替换组件(dispose 后 insert) | 近似 | `key` 变化丢弃全部状态,对应差异 l 的"配置变更 = 换组件" |
| 失败的 boundary 默认留到重新挂载 | 核心:`Inactive (Some ξ)` 只能 `O-Reset`;`core_diverges`、`core_stuck` | 精确 | 正是第 1 节反例的情形;`view_agrees` 是加上 `VClear` 后的对照 |
| Par monad:一致地给值或一致地 ⊥ | `vconfluence_failures` | 形似 | Par 的失败是整个 `runPar`;errors/ 的失败是 fiber 级的,终态其余部分照常 |
| LVars 冲突写确定地报错 | `load_fail_ideal`、`failed_same`:每个失败都是理想失败,两次执行失败集合相同 | 近似 | 都把"失败与否"变成程序与输入的函数;LVars 的错误是全局吸收态 |
| quasi-determinism(定理 1:相同或其一为 `error`) | 无"或其一失败"的出口;核心的合流要求 `NoFailed`,errors/ 去掉了这条前提 | 形似 | 核心合流"终态没有失败才相同"在形式上接近 quasi-determinism,errors/ 把它加强到失败集合确定 |
| LVars Independence 引理(独立效应交换) | `HNoRej`、`op_fail_ideal` | 近似 | `HNoRej`:相遇的两个操作各自成功,则先后执行仍成功;LVars 的 lub 交换性在格上自动成立 |
| freeze 与写不交换,是非确定的来源 | 第 3 节"调度决定"的四类失败 | 近似 | LVish 用 `runParThenFreeze` 把观察推到静止之后;errors/ 用 `VClear`、`Superseded` 和静态义务分别消除 |
| `runParThenFreeze`:只在静止后观察 | 定理都只陈述 quiet 终态 | 近似 | quiet 由 `vtermination` 保证可达 |
| 不精确异常:是否出错确定,出哪个不确定 | `kinds_exclusive`、`kind_ext`:失败种类唯一且只取决于依赖 | 形似 | errors/ 连种类也确定,因为每个 fiber 的理想轨迹是确定的(`etr_det`、`efail_unique`) |
| 锁等待,死锁才中止 | 接纳队列:与已退役 fiber 冲突就排队(`Queue.v`,`qstep_core`) | 近似 | 都以"持有者一定会离开"为等待的理由;队列中的组件还不是 fiber、不持有任何东西,所以没有死锁,终止由 `qtermination` 给出 |
| 死锁时中止其中一个事务 | `Q-Insert` 拒绝与未退役 fiber 冲突的组件 | 形似 | 都是"等待不会结束时不再等";数据库中止哪一个难以预测,errors/ 的拒绝由状态决定、即时发生,不会与已在场的 fiber 争抢 |
| Kubernetes `Pending` | 依赖缺失时 `Inactive None`;排队中的组件 | 近似 | 都是"不是失败,条件满足就前进" |
| `CrashLoopBackOff`:同输入按指数退避重启 | 无;同视图只由 `O-Reset` 重试 | — | 若要,应作为编排者的输入源(见 concurrency.md C2) |
| systemd `Requires=`+`After=`:依赖失败,本单元不启动 | 提供者失败时依赖者回到 `Inactive`,不记失败(DESIGN 5.4) | 形似 | systemd 把依赖失败记在本单元的启动任务上;errors/ 只记在失败者自己身上(P3) |
| systemd `Requisite=`:依赖未激活就失败 | 无 | — | 与 P2 相反 |
| 处理器按固定函数解释读取 | `unfold`、`Async.v`:展开后是普通核心组件表;`ebounded_unfold`、`atermination`、`acontrol_confluence` | 精确 | `world c` 就是这个固定函数;每个组件一个世界 |
| record/replay、确定性模拟的种子 | `world : C → E → option R` 是输入 | 近似 | 工具记录或生成回答;errors/ 假定回答已经固定,不处理记录本身 |
| `unsafeInterleaveIO`:读取时机由求值顺序决定 | 被"同一请求同一回答"排除 | 形似(反例) | errors/ 中读取不计步、不碰 S,时机无关 |
| JLS:一个资源关闭失败不妨碍其余资源关闭 | `RFail n` 与 `RCore (LUndo n)` 都是核心的一步(`rstep_core`);撤销一定走完 | 精确 | Cordis 2.3 第 4 条(同组剩下的 disposer 不再调用)正是 JLS 这条规则禁止的情形 |
| suppressed exceptions、`ExceptionGroup` | 泄漏日志 `leaked`;`rinv_reachable`、`all_unloaded` | 近似 | Java/Python 把释放失败附在异常上,最终仍传播给调用者;errors/ 不传播,只记录 |
| Rust `Drop` 不能报错;panic 后值仍算已 drop | `RFail`:S 上照常撤销,外部是否放手另记 | 近似 | 都是"释放在模型里总是完成";Rust 不留记录,errors/ 留泄漏记录 |

## 3. 差异

### 3.1 errors/ 有、这些领域没有的

- **失败非单调,确定性仍成立。** LVars 的确定性依赖单调:状态只往上走,`error` 是顶。errors/ 的失败会因 `VClear` 消失,
  fiber 回到 `Inactive None` 再加载。确定性靠两件事:失败只在 quiet 状态上比较,以及终止(`vtermination` 用新度量 `vmu`)。
  构建系统里"失败被清除"发生在两次调用之间,由用户触发;errors/ 里它发生在同一次运行中,由运行时触发,所以要证终止。
- **局部失败的集合是合流的一部分。** 确定性并行的文献把失败当作整个计算的结果(⊥ 或 `error`)。errors/ 的终态里失败的
  fiber 和 Active 的 fiber 并存,失败集合、标记、视图都确定(`failed_same`),而且在重命名意义下、与编排交错时也成立
  (`vspawn_confluence`、`vdynamic_confluence`)。
- **失效键是 provision id。** 构建系统用内容哈希,能做提前截断;errors/ 用 pid,依赖被重新 provide 就重试一次,即使内容相同。
  incremental.md 第 3.3 节已说明服务状态共享可变,内容比较在本演算中基本做不到,所以这是有意的选择,代价是可能多一次重试。
- **释放失败有精确的账目。** `ResourceExactness.v`:全部卸载后,每个已入账的获取令牌在释放与泄漏日志中恰好出现一次。
  Java、Python、Rust 都没有这种全局账目,只有沿调用栈传递的异常。

### 3.2 这些领域有、errors/ 没有的

- **暂时的外部失败。** Nix 的经验说明真实世界里暂时与永久的失败难分。errors/ 的世界在一次运行内固定,外部拒绝就是
  确定的失败;网络抖动这类失败在模型外。重新读取只能由编排者替换组件。
- **同输入的自动重试与退避。** Kubernetes、Hydra 都有。errors/ 刻意不做:同视图自动重试会破坏终止,也会让失败与否依赖时间。
- **按需。** Salsa、Adapton 只算被需要的部分;errors/ 急切地加载、急切地清除失败。
- **失败的聚合与报告。** `ExceptionGroup`、suppressed 列表把多个失败组织成树交给调用者;errors/ 的泄漏只是一个日志,
  `AsyncKind.v` 回答"这个 fiber 为什么失败",不回答"依赖者为什么没运行"(docs/research/README.md 已记为未做)。
- **对所有程序成立的确定性。** LVars 的 quasi-determinism 不需要对程序加义务。errors/ 去掉 `HNoRej` 之后(例如同名登记表)
  没有任何合流结论,连"相同或其一失败"也没有。

## 4. 候选课题

### F1 quasi-confluence:去掉 `HNoRej` 时的弱结论(中)

- **目标**:对允许对称拒绝的服务(登记表),给出 LVars 式的弱合流:两次 quiet 执行要么在重命名下一致(含失败集合),
  要么两者都有一个"调度决定"类别的失败,并且分歧只出在这些 fiber 及其依赖者上。
- **做法**:沿 `FailCrux.v` 的理想轨迹;`op_fail_ideal` 在 `HNoRej` 不成立时改为"实际被拒,则理想被拒或与某个相遇操作竞争"。
  `failed_same` 的秩归纳把"竞争"标记沿依赖传播。
- **预期产出**:一条比核心 `NoFailed` 前提更有信息量的定理,覆盖 Cordis 现有的同名登记;给第 7 节建议 1 一个对照:
  不改设计时能保证什么。
- **风险**:"分歧只出在这些 fiber 上"的陈述可能不好写,依赖者的视图会因竞争的胜者不同而不同。可能退而只证"两者都含竞争失败"。
- **工作量**:中。

### F2 暂时的外部失败:读取内部的有限重试仍是一个世界(小)

- **目标**:回答 Nix 遇到的问题在 errors/ 中的位置。把"有限次重试直到得到回答或确定拒绝"放在读取内部,证明它仍是
  `unfold` 的一个实例,即存在一个世界使两者相同。
- **做法**:在 `Async.v` 上定义带重试的回答序列,取其极限为 `world c e`;外层定理原样适用。另写一段说明:不能收敛的重试
  (无限次暂时失败)不在模型中,应由编排者替换组件。
- **预期产出**:一条引理与 DESIGN 5.2 节的一段补充;给第 7 节建议 3 一个更明确的运行时规则:暂时失败在读取内部等待(P2),
  确定拒绝才进入失败。
- **风险**:低。主要是陈述,证明平凡。
- **工作量**:小。

### F3 失效键的取舍:pid 还是内容(小,文档)

- **目标**:把"pid 作键会多一次重试,但不会少一次"写成定理或注记,与 BSaC、Salsa 的按值失效对照。
- **做法**:说明 `VClear` 的条件是 target ≠ 记录的视图;若改为"依赖的初始状态不同才清除",`failed_same` 的论证仍成立
  (理想失败只取决于依赖的初始状态,`ideal_fails_ext`),但 `vtermination` 的度量要重看。先只写分析,不改证明。
- **预期产出**:DESIGN 第 1 节的一段;判断按内容失效是否值得做。
- **风险**:按内容比较要求服务状态可判等,与 ≃ 的设定冲突;多半结论是"不值得"。
- **工作量**:小。

### F4 给 Cordis 的建议的文献依据(小)

DESIGN 第 7 节的建议可以引用的先例:

| 建议 | 文献依据 |
|---|---|
| 1 插入时检查冲突,与正在 dispose 的冲突时排队 | 数据库锁等待:持有者一定离开时等待 [PGLocks];BSaC 重启调度器把"依赖未就绪"当作推迟而非失败 |
| 2 失败记下视图,依赖换了提供者时自动重试 | BSaC 6.1、Salsa:错误作为值按输入失效;`react-error-boundary` 的 `resetKeys` 是用户层的同一做法;Nix 的教训:前提是失败只由输入决定 |
| 3 区分程序失败与外部失败,外部结果固定 | rr、FoundationDB:外部回答作为输入;惰性 IO 是反例 |
| 4 每个 disposer 单独隔离,释放失败只记录 | JLS 14.20.3"一个资源关闭失败不妨碍其余资源关闭";PEP 654 的 `TemporaryDirectory` 例子说明清理异常掩盖主异常的害处 |

注意一处措辞:DESIGN 第 7 节建议 3 写"外部结果按视图缓存",而 5.2 节的实际形式已经去掉视图,改为"一次运行内同一请求
同一回答、重新读取由替换组件完成"。建议应按 5.2 节改写为"按请求缓存,组件替换时丢弃"。(2026-12-01 已按此改正。)

### 排序建议

F4 与 F3 只是文档,先做;F2 小而有用,直接补 5.2 节;F1 是唯一需要新证明的,收益是覆盖 Cordis 现有的登记表,
可以等第 7 节建议 1 有了 Cordis 方的回应再定。

## 5. 参考文献

每条都经检索核对;只核对了部分字段的在条目后注明。

- [MokhovMPJ18] Andrey Mokhov, Neil Mitchell, Simon Peyton Jones. Build Systems à la Carte. Proc. ACM Program. Lang. 2(ICFP),
  Article 79, 2018. 核对了正文第 4.1.2 节(重启调度器)、第 5 节 Excel/Bazel 调度器与第 6.1 节(Partial Stores and Exceptions)。
- [BuildGrid151] BuildGrid 议题 #151,"Should failed actions be cached?"(gitlab.com/BuildGrid/buildgrid/issues/151)。
  核对了议题正文;Bazel 一方的决定是议题转述,未找到 Bazel 官方文档的原文。
- [BazelManual] Bazel 用户手册,`--cache_test_results` 条目(bazel.build/docs/user-manual)。2026 年 11 月查阅。
- [NixDiscourse] NixOS Discourse,"Nix caches successful builds. Why doesn't it cache unsuccessful builds?"
  (discourse.nixos.org/t/18696)。核对了 edolstra 关于去掉失败缓存的两条理由。`build-cache-failure` 被去掉的具体版本**未核实**。
- [ShakeDB] Shake 文档,`Development.Shake.Database`(shake-0.19.9,hackage)。核对了 `shakeErrorsDatabase` 的说明。
- [SalsaBook] Salsa book,Overview(salsa-rs.github.io/salsa/overview.html)。核对了记忆化与 accumulator 的说明。
- [SalsaCancelled] Salsa 的 `Cancelled` 类型文档(docs.rs,ra_ap_salsa)与 salsa book 的 tuning 一章。只经检索摘要核对
  "取消以 panic 实现、载荷为 `Cancelled`",**未逐字核对**。
- [ReactComponent] React 文档,`Component` 参考页的 error boundary 部分(react.dev/reference/react/Component)。
- [ReactResetState] React 文档,Preserving and Resetting State(react.dev/learn/preserving-and-resetting-state)。
- [REB] `react-error-boundary` README,版本 6.1.6(unpkg.com/react-error-boundary@6.1.6/README.md)。核对了 `resetKeys`、
  `onReset`、`resetErrorBoundary` 的说明;README 未写维护者;React 文档链接的仓库是 github.com/bvaughn/react-error-boundary。
- [MarlowNPJ11] Simon Marlow, Ryan Newton, Simon Peyton Jones. A Monad for Deterministic Parallelism. Haskell Symposium 2011,
  pp. 71–82. DOI 10.1145/2034675.2034685. 核对了正文第 5.1、5.2 节。
- [KuperN13] Lindsey Kuper, Ryan R. Newton. LVars: Lattice-Based Data Structures for Deterministic Parallelism. FHPC 2013,
  pp. 71–84. DOI 10.1145/2502323.2502326.(经 researchr 的元数据核对;"冲突写确定地报错"引自 [KuperTKN14] 第 2 节,未打开本文正文。)
- [KuperTKN14] Lindsey Kuper, Aaron Turon, Neelakantan R. Krishnaswami, Ryan R. Newton. Freeze After Writing: Quasi-Deterministic
  Parallel Programming with LVars. POPL 2014, pp. 257–270. DOI 10.1145/2535838.2535842. 核对了摘要、定理 1 与引理 2、3 的陈述。
- [KuperTTN14] Lindsey Kuper, Aaron Todd, Sam Tobin-Hochstadt, Ryan R. Newton. Taming the Parallel Effect Zoo: Extensible
  Deterministic Parallelism with LVish. PLDI 2014. DOI 10.1145/2594291.2594312.(页码未核实。)
- [BocchinoADA+09] Robert L. Bocchino Jr., Vikram S. Adve, Danny Dig 等十人. A Type and Effect System for Deterministic Parallel
  Java. OOPSLA 2009, pp. 97–116.(其余七位作者未逐一核对。)
- [PeytonJonesRHHM99] Simon Peyton Jones, Alastair Reid, Fergus Henderson, Tony Hoare, Simon Marlow. A Semantics for Imprecise
  Exceptions. PLDI 1999, pp. 25–36.(作者顺序各处记载不一,这里按牛津大学的记录。)
- [PGLocks] PostgreSQL 文档,Explicit Locking(postgresql.org/docs/current/explicit-locking.html),版本 19。
- [K8sPod] Kubernetes 文档,Pod Lifecycle(kubernetes.io/docs/concepts/workloads/pods/pod-lifecycle/)。核对了 `Pending`、
  `Failed` 的定义,重启退避与 `CrashLoopBackOff` 的说明。
- [SystemdUnit] systemd.unit(5) 手册(freedesktop.org/software/systemd/man/latest/systemd.unit.html)。核对了 `Wants=`、
  `Requires=`、`Requisite=`、`BindsTo=`、`After=`。
- [OCallahanJFH+17] Robert O'Callahan, Chris Jones, Nathan Froyd, Kyle Huey, Albert Noll, Nimrod Partush. Engineering Record and
  Replay for Deployability. USENIX ATC 2017, pp. 377–389. arXiv:1705.05937. 只核对了摘要;"记录非确定输入"是对这类工具的
  一般描述,未在正文中逐句核对。
- [ZhouXS+21] Jingyu Zhou, Meng Xu, Alexander Shraer 等 21 人. FoundationDB: A Distributed Unbundled Transactional Key Value Store.
  SIGMOD 2021, pp. 2653–2666.(作者顺序各处记载不一;关于模拟框架的说法经二手摘要核对,未打开正文。)
- [BaseUnsafe] Haskell `base` 文档,System.IO.Unsafe(base-4.22.0.0)。
- [Kiselyov09] Oleg Kiselyov. Lazy IO breaks purity. Haskell 邮件列表,2009 年 3 月。只经回帖与归档标题核对,原帖正文**未打开**。
- [JLS21] The Java Language Specification, Java SE 21 Edition,第 14.20.3 节。核对了原文。
- [PEP654] Irit Katriel, Yury Selivanov, Guido van Rossum. PEP 654 – Exception Groups and except*. 2021,Python 3.11。
- [RustDrop] Rust 标准库文档,`std::ops::Drop`(doc.rust-lang.org)。
- [BaseException] Haskell `base` 文档,Control.Exception(base-4.22.0.0)的 `bracket`、`finally`。
- [HaskellCafeBracket] haskell-cafe 帖子"Brackets and Asynchronous Exceptions"(mailman.haskell.org)。只见检索摘要,
  **未核实**作者与日期。

本文没有重复列出:Plotkin 与 Pretnar 的处理器见 effects-coeffects.md;Haskell `mask`/`bracket` 与结构化并发见
concurrency.md;Adapton、自调整计算、Kubernetes 控制器见 incremental.md。
