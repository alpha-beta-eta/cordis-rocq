# P4 重载保留状态与 DSU 正确性：B07–B10、C08、C12、C16 精读笔记

状态截至 2026-12-13。本笔记回答三个问题：

1. 每篇文献保证什么，前提是什么（更新点、静止、状态迁移函数、版本一致性）；
2. P4 在演算里要先加什么，候选陈述是什么，它与 `Subst.v`（R 取 τ 的图）是什么关系，更新点与静止条件在演算里对应什么（`Unloading`、`settled`、`quiet`）；
3. 文献里的保证，哪些已由现有定理蕴含，哪些要补具名推论，哪些要先扩模型，哪些不适用。

本笔记接着 [A 组精读的 full_abstraction_dsu.md](../close-reading-a/full_abstraction_dsu.md) 第 8 节写。那里已经讲过 Hayden 等 VSTTE 2012 的客户导向规格（CO-spec）、"合并程序在演算里是免费的"（合并组件表 `prog⁺`，更新就是输入序列里的 `IDis i; IIns c′`）、`upgrade_as_restart`，以及"可符合 = 带状态变换的 `Subst`"的初步说法。这些不再重复，下文只在需要时引用。

对照的本仓库文件：`docs/properties/PROPERTIES.md` 第 4 节、`theories/Calculus.v`、`theories/Subst.v`、`theories/NoMigration.v`、`theories/Ordering.v`、`theories/ProvCheck.v`、`theories/Dynamic.v`、`theories/ReactSurv.v`、`theories/ReactConf.v`、`theories/Summary.v`、`docs/research/components-dsu.md` 课题 C2。

## 0. 阅读范围

PDF 用 pymupdf 抽出文字后阅读。页码一律指 PDF 页；Stoyle TOPLAS 与 Kitsune TOPLAS 的 PDF 页与刊印页脚一致（Kitsune 的页脚形如 A:8）。

| 编号 | 文献 | 读法 |
|---|---|---|
| B07 | Giuffrida, Iorgulescu, Kuijsten, Tanenbaum, *Back to the Future: Fault-tolerant Live Update with Time-traveling State Transfer*, LISA 2013 | **精读** §1、§2 开头、§3、§4（第 1–7 页，含表 2 与 STATE DIFF 算法）、§7 的 "Live update safety" 与 "Update testing" 两段、§8。**没读** §5（状态迁移框架的实现）与 §6（评测） |
| B08 | Hayden, Smith, Hicks, Foster, *State Transfer for Clear and Efficient Runtime Updates*, HotSWUp 2011 | **全读**（6 页） |
| B09 | Hayden, Smith, Denchev, Hicks, Foster, *Kitsune*，OOPSLA 2012 与 TOPLAS 36(4) 2014 | 以 TOPLAS 版为主。**精读** §1 的 "Related work" 段、§2（三个阶段、2.1、2.2 的 control/data migration、清理、"Checking correctness"）、§3.1 与 3.1.1、§3.3、§4 开头与 4.1、4.2 开头、§7 的 "Code updates""Data updates""Timing""Checkpointing""Multi-threaded quiescence"。**没读** §4 的大部分例子与注解、§5 应用经验的细节、§6 性能。OOPSLA 版只对照了 §2.2 关于更新点与静止的段落（与 TOPLAS 版基本相同，脚注编号不同），并按关键词检索过：TOPLAS 版的 "Checking correctness"（程序更新到自身）一段在 OOPSLA 版里没有检索到对应文字 |
| B10 | Pina, Veiga, Hicks, *Rubah: DSU for Java on a Stock JVM*, OOPSLA 2014 | **精读** §2（2.1–2.5，第 2–5 页）、§3.3.1 正确性条件与不变式 1、2（第 7 页）、§3.3 末尾的 wait-free 论证。**没读** §3 两个算法的伪代码细节、§4 实现、§5 评测 |
| C08 | Stoyle, Hicks, Bierman, Sewell, Neamtiu, *Mutatis Mutandis*，POPL 2005 与 TOPLAS 29(4) 2007 | 以 TOPLAS 版为主。**精读** §1（第 2–4 页）、图 12 的 (update) 规则与 U[−] 的说明（第 20–22 页）、§4.4 与图 16 的 `updateOK`、`conFree`（第 23–25 页）、§4.5 定理 4.2 与引理 4.3、§5 开头与 5.1、§5.5 引理 5.1–5.4（第 34–35 页）、§6.1 开头。**没读** §2、§3、§5.2–5.4 的类型规则、§6.2–6.3、§7、附录 A 的证明。POPL 版只定位并对照了定理 3.1 与引理 4.1–4.4 |
| C12 | Shen, Bazzi, *A Formal Study on Backward Compatible Dynamic Software Updates*, arXiv:1503.07235v2（SEFM 2015 的长版，71 页） | **精读** §1、§2 全节（定义 1–6，图 1 的六种情形，第 2–5 页）、§5.1 开头、定义 20 与定理 5 的陈述（第 37–38 页）、§5.5（第 45 页）、§6.1 的定义 25。**没读** §3、§4，以及第 10–66 页的绝大部分证明 |
| C16 | Pina, Hicks, *Tedsuto: A General Framework for Testing Dynamic Software Updates*, ICST 2016 | **精读** §I、§II、§III（A–F），§IV-A 开头。**没读** §IV 其余部分、§V 评测、§VI |

## 1. 各篇：保证什么，前提是什么

### 1.1 B08 Hayden 等 2011（Ekiden，状态迁移式更新）

**机制。** 更新时启动新版本的进程，把旧进程里"打了标签"的状态序列化传过去，新进程变换后接着运行，旧进程退出（第 1 页，Introduction）。程序员要做三件事（§II-A，第 2 页）：

- **标记状态。** "The programmer must identify the critical state to be transferred at update time. Some state need not be transferred if it will be correctly initialized during new-version start-up or can be derived from other state."
- **更新点。** "We advocate placing a single update point at the beginning of each long-running event-processing loop in the program ... At such update points, the server is between events and hence tends to be 'quiescent,' which typically makes it easy to map program state between the old and new versions."
- **控制迁移。** 新版本启动后要跳到与旧版本更新点对应的位置（`upd_from("cl loop")`）。

`tag_st` 的语义（第 3 页）："If a program is started as an update from a previous version, the tag st function initializes its first argument with a value that is deserialized, and tag st returns false. Otherwise, tag st returns true." 图 1(b) 里的写法是 `if (tag_st(&nclients, import_int, export_int)) { nclients = 0; }`。

**两条与本演算直接相关的观察。**

- 第 4 页："We found that, overall, most state in VSFTPD need not be transferred, as it is initialized during server start-up and only read during subsequent execution." 第 5 页又说，原地更新要为"写一次"的状态（如命令表）写变换代码，而状态迁移式更新让新版本启动时自然重建它。
- 第 4 页："we found it useful to construct and test 'updates' from one version to the same version. This testing allowed us to check that the state necessary to resume execution was transferred."

**一句话。** 没有定理；它主张的是一种方法：只迁移标记过的状态，其余状态由新版本的启动代码重建，更新只在事件循环头部发生。

**前提。** 更新点：程序员手写，放在事件循环头部。静止：在"事件之间"的意义上，靠更新点的位置保证。迁移函数：程序员为每个标记的状态写序列化、反序列化与变换。版本一致性：整个进程换版本，不混用新旧代码（§III，"version consistency error" 是作者批评原地更新时用的词，第 5 页）。

### 1.2 B09 Kitsune（Hayden 等 OOPSLA 2012 / TOPLAS 2014）

**三个阶段**（TOPLAS §2，A:4）：正常执行；更新准备，"the application thread(s) must reach a state in which the update can be safely applied ... such calls are dubbed update points"；更新执行，"The threads running the old code have their stacks unwound, the entire new program is loaded, and its main function is called by the main thread." 新版本的 `main` 要做两件事："(1) migrate and transform the old version's data, and (2) direct control to a point in the new version that is equivalent to the point at which the update took place in the old version"。

**静止的定义**（A:8）：更新点放在长循环的开头，"because the program is quiescent, i.e., in between events, when update-relevant state is not in the middle of being modified"。脚注 3："our definition of quiescent differs from (and is not comparable to) that of some prior work, which defines it to mean that all updated functions are inactive, i.e., not running." Rubah 的脚注 2 用了同样的话。

**数据迁移**（A:8–9，表 I）：全局变量默认全部迁移（"automigrated"），可用 `kitsune_no_automigrate` 排除，让它"initialized normally—with pointers to new version functions—rather than overwritten with old version data"；局部变量只有在标注过的函数里才能迁移。迁移函数由 xfgen 生成。xfgen 的规格（§4.1，图 3）有两类：`INIT new var: {action}` 初始化新变量，`old var → new var: {action}` 变换改了类型或名字的变量。§4.2（A:17）：".xf file is rejected if it fails to define a transformer that applies to migratable data that was added or whose type changed between versions."

**更新何时完成**（A:9）："That point is when the new program version reaches the same update point at which the update occurred".

**正确性检查**（TOPLAS A:10，"Checking correctness"）："To test that code supporting dynamic updates is correct, a programmer can test that the program properly updates to itself ... Doing so ensures that all of the control and data migration code works as it should, preserving the state following the update. In our experience, such self updates are the most challenging part of retrofitting a program to use Kitsune".

**多线程**（§3.1，A:10）："Once all threads have blocked at update points, the system has reached full quiescence and is ready to be begin the actual update." §3.1.1 列出了全静止可能被无限推迟的情形：不可中断的阻塞调用，以及"one thread could hold a mutex when it reaches its update point, but then another thread could block on the same mutex prior to reaching its own update point, delaying full quiescence indefinitely"。

**与其他系统的时机比较**（§7 "Timing"，A:35）：只在改动的代码不活跃时更新的系统，"While this restriction reduces post-update errors, it does not eliminate them"；混用新旧代码"substantially increases the chances of errors"。

**一句话。** 没有形式定理；它给出一个整程序更新的运行时：所有线程停在程序员指定的更新点以后，卸下旧代码、调用新版本的 `main`，由程序员写的数据迁移（xfgen）与控制迁移把状态和控制带到新版本的对应更新点。

**前提。** 更新点：程序员指定，在长循环开头。静止：Kitsune 自己的定义（事件之间、相关状态不在修改中），多线程时要全静止。迁移函数：xfgen 生成，类型变了的数据必须有变换器，否则拒绝。版本一致性：整程序更新，更新执行时不混用新旧代码。

### 1.3 B10 Rubah（Pina、Veiga、Hicks 2014）

**三个阶段**（§2.1，第 2–3 页）："In the first stage, quiescence, the driver gets each thread to a point at which it is safe to perform the update. In the second stage, state transformation, the driver initiates (and may complete) the modification of object instances whose class changed ... In the final stage, control flow migration, each thread is restarted and shepherded to a point equivalent to the one at which the update took place."

**更新点**（§2.3，第 3 页）：放在循环头，"At this point it has finished processing the last client command and has not started to process the next one. State relevant to an update is not in the middle of being modified." 更新到来时 `Rubah.update` 抛出 `UpdatePointException`，异常沿栈传到线程入口。第 4 页："The developer also needs to ensure that the exception does not change any state by being propagated, therefore actions within finally blocks must be guarded to account for possible updates".

**控制迁移**（§2.4，第 4 页）：重启每个线程的 `run`，线程走到与原先同标签的更新点阻塞；初始化代码用 `Rubah.isUpdating` 守卫，避免重做。

**状态变换**（§2.5，第 4–5 页）：每个字段集合变了的类有一个实例转换方法 `convert(v0.C o0, v1.C o1)`；名字与类型都没变的字段默认照抄。图 3 的例子把 `writeCount` 改名为 `writeCountBase`，新加的 `readCount`、`writeCount` 置零，作者的说法是 "This transformation code makes the store act as if it was opened when the update took place."

**正确性条件**（§3.3.1，第 7 页）："Any state transformation algorithm is correct if, once the program threads are restarted after reaching quiescence, they only run up-to-date code and access up-to-date state. This is trivially true for the parallel algorithm." 惰性算法靠不变式 1 保证这一点："After the update, the program only uses objects that are safe to access"。

**测试**（§2.5 末，第 5 页）：两类测试。新旧版本结果相同的测试，"we can run the test and update the program at various moments during the test, making sure the test still passes"；只对新版本成立的测试，先用旧版本命令建立状态、其间任意时刻更新，再在新版本上完成测试。

**一句话。** 保证的只是实现层面的"更新后只运行新代码、只访问已转换的状态"，惰性转换与急切转换对此等价；状态转换本身是否正确由程序员负责、由测试检查。

**前提。** 更新点：程序员指定的 `Rubah.update`。静止：所有线程停在更新点（Kitsune 意义）。迁移函数：每类一个转换方法，默认抄字段、新字段置默认值。版本一致性：整程序更新。

### 1.4 B07 Giuffrida 等 2013（TTST，时间旅行状态迁移）

**机制**（§1，第 2 页；§3，第 4–5 页）：三个进程。past（旧版本，运行中）、future（新版本，从 past 迁移状态）、reversed（past 的克隆，再从 future 迁回状态）。"we first allow a forward ST run to initialize the state of the new version from the old one ... Next, we allow a second backward run which implements the reverse state transformation from the new version back to a copy of the old version ... we compare the program state of the original version against the final state produced by our overall transformation."

**回滚**（第 5 页）："In our fault model, the past version is always immutable and adopted as a oracle when comparing the states. If the state is successfully validated (i.e., the past and reversed versions are identical), control moves back to the future version to resume execution." 出错时："The immutability of the past version's state allows the execution to resume exactly in the same state as it was right before the live update process started."

**能检测什么**（§4 "Fault model"，第 5 页）：只检测运行时错误与内存错误。"Gupta's formal framework has already dismissed the possibility to automatically detect semantic state transfer errors in the general case [41]. Unlike memory errors, semantic errors are consistently introduced across forward and backward state transfer runs and thus cannot automatically be detected by our technique."

**验证面**（§4 "State validation surface" 与表 2，第 5–6 页）：每个状态对象要有前向与后向迁移函数才能验证；删掉的对象自动验证；新增的对象无法用状态比较验证；语义改变的对象要用户提供后向函数，否则不进入验证。用户若提供后向函数，"the backward transfer function provided can be used to perform a cold rollback from the future version to the past version"。

**一句话。** 给出一个运行时检查：对可往返的状态对象，若 backward(forward(s)) 与 s 逐字节相等，就接受更新，否则回到未曾更新过的旧进程；它不判断状态迁移在语义上是否正确。

**前提。** 更新点与静止：交给所用的 live update 库，"start the live update when the program is quiescent [46] and all the external events are blocked"（第 4 页）。迁移函数：前向必需，后向可选，往返等于恒等是被检查的性质。版本一致性：按进程隔离版本，不混用。

### 1.5 C08 Stoyle 等（Proteus，Mutatis Mutandis）

**con-freeness**（TOPLAS §1，第 2 页）："after a dynamic update to some type t, no updated values v′ of type t will ever be manipulated concretely by code that relies on the old representation. We call this property 'con-t-freeness'". 表示一致性（同页）："we require that at no time can different parts of the program expect different representations of a type t; a concept we call representation consistency."

**更新规则**（图 12，第 20 页）：`updateOK(upd, Ω, H, E[0])` 时，`Ω; H; E[update] --upd--> U[Ω]upd; U[H]upd; U[E[0]]upd`；否则 `update` 求值为 1，不更新。U[−] 把每个 `abs_t e` 改写成 `abs_t (c e)`，c 是用户给的类型变换函数 τ→τ′（第 20 页）。作者提醒："coercions should be written to act locally and avoid side-effecting computation"（第 21 页）。

**更新安全**（§4.4，第 23 页）："we say a configuration Ω; H; e is con-free for an update upd if for all named types t that the update will change, con_t is not a subexpression of (1) the active expression e or (2) any of the bindings in the heap that are not replaced by the update." 图 16 的 `updateOK` 是 `conFree[H]upd ∧ conFree[e]upd ∧ ⊢U[Ω]upd ∧`（每个类型变换函数 c 在新环境下有类型 Ω(t) → τ）`∧`（替换与新增的绑定有类型）。

**主定理**（§4.5，第 25 页）：

> Theorem 4.2 (Type Soundness). If ⊢Ω; H; e : τ then either (i) there exists Ω′, H′, e′ such that Ω; H; e → Ω′; H′; e′ and ⊢Ω′; H′; e′ : τ or (ii) e is a value

> Lemma 4.3 (U[−]−preserves type-safety). Given ⊢Ω; H; e and an update, upd, for which we have updateOK(upd, Ω, H, e), then ⊢U[Ω]upd; U[H]upd, U[e]upd : τ.

POPL 版的定理 3.1 多一种结局，"Ω; H, e → UpdEx"，即更新失败时程序异常终止（POPL 第 7 页）；TOPLAS 版改成更新失败时 `update` 求值为 1、程序照常继续。

**静态可更新性分析**（§5，第 25–26、34–35 页）：给每个 `update` 标上能力 Δ，Δ 是更新点之后的续延里可能具体使用的类型；运行时只接受不改 Δ 中类型的更新。"if we can type-check our program containing only update points with empty capabilities, we can be sure that no update will fail due to bad timing."（§5.1）引理 5.1（Preservation）、5.2（Update Program Safety）、5.3（Update Capability Weakening）、5.4（Capability strengthening）构成可靠性证明；证明是纸面的，附录 A 给出。

**一句话。** 良类型的 Proteus 程序在任何满足 `updateOK` 的更新之后仍然良类型，所以不会因为更新而卡住；`updateOK` 的时机部分就是 con-freeness，可以动态检查，也可以由能力类型系统静态保证。

**前提。** 更新点：显式的 `update` 表达式，可静态推断出"对所有类型都 con-free"的位置（§5.4）。静止：不要求，允许更新正在运行的函数（当前调用继续用旧版本）。迁移函数：每个改了的命名类型一个变换函数 c : Ω(t) → τ，作用于堆与活动表达式中所有 `abs_t` 值；语义上只要求良类型。版本一致性：表示一致性，任何时刻只有一种表示；代码可以新旧混跑（旧函数的当前调用继续），但不会有旧代码具体使用新表示的值。正确性只到类型安全，不涉及行为。

### 1.6 C12 Shen–Bazzi 2015（向后兼容的 DSU）

**状态分两部分**（§2.1，第 2 页）："We make a distinction between internal state of a program and external state (e.g., application settings) of the local environment in which the program executes. Such external state can include the state of a file system that program can access". 状态是 M × I，M = M_int × M_ext。

**混合执行与状态映射**（§2.2，第 3 页）："State mapping is a function δ mapping an internal state and a non-halt step of one program P to an internal state and a step of another program P′ ... The external state is not mapped because the environment is not necessarily updated." 定义 4（Hybrid execution）：P 的执行接上 P′ 的执行，衔接处 `(M′_int, s′) = δ(M_int, s)`，并且 `(i′ = i) ∧ (I′_r = I_r) ∧ (IO′ = IO) ∧ (M_ext ⊆ M′_ext)`。

**向后兼容**（§2.3，第 4 页）：

> Definition 5. (Backward compatible hybrid executions) ... a hybrid execution (M_ext, I, C_P; C′_P) from P to a program P′ ... is backward compatible with implicit specification of P if all of the following hold: • The last configuration in C_P is not an error configuration ... • The hybrid execution satisfies the specification Σ of P ... • Inputs/outputs/external states of P are a subset of those of P′ : I ⊆ I′, O ⊆ O′ and M_ext ⊆ M′_ext;

> Definition 6. (Backward compatible updates) We say an updated program P′ is backward compatible with a program P in configuration C if there is hybrid execution, from configuration C of P to P′ that is backward compatible with specification of P.

注意定义 6 只要求**存在**一个兼容的混合执行，是对给定配置 C 的存在性陈述。

**六种情形**（图 1，第 5 页）：1 旧行为（含外部状态扩展）；2 旧输入上旧行为、新输入只来自新客户；3 旧程序终止处新程序多输出；4 旧程序输出错误处新程序终止；5 功能等价的不同输出；6 对程序状态施加限制。作者认为 1、2 显然兼容，3–6 要靠关于语义的假设。

**程序等价**（§5.4）：定义 20（Same output sequence，第 37 页）要求两边任一可达状态的输出，另一边都能走到相同的输出；定理 5（第 38 页）："Two statement sequences S1 and S2 satisfy the proof rule of the behavioral equivalence, S1 ≡S_O S2. If S1 and S2 start in states m1(f1, σ1) and m2(f2, σ2) where both of the following hold: • Crash flags are not set, f1 = f2 = 0; • Value stores σ1 and σ2 agree on values of the output deciding variables of S1 and S2 ... then S1 and S2 produce the same output sequence". 证明是纸面的，没有机械化。

**从等价到 DSU**（§5.5，第 45 页）："We do not provide a practical algorithm to calculate the state mapping. Instead we only show that there exists new program configurations corresponding to some old program configurations via a simulation. The treatment in this section is informal." 做法是在旧程序"下一步是输出"的配置上，模拟新程序吃同样的输入，得到对应配置。

**一句话。** 若两个程序满足他们的证明规则（同输出序列，含不终止的情形），则在旧程序的输出点上存在一个状态映射，使得混合执行与旧程序输出相同；更一般的向后兼容（图 1 的 2–6）按情形给证明规则。

**前提。** 更新点：旧程序下一步是输出语句的配置（§5.5，非形式）。静止：不要求。迁移函数：δ 只映射内部状态与控制点，外部状态不映射、只允许扩展；δ 的存在由模拟论证给出，不构造。版本一致性：不涉及（整程序换版本）。另要求更新时的配置不是错误配置（判定交给假设的神谕 J_P）。

### 1.7 C16 Tedsuto（Pina、Hicks 2016）

**基本判据**（§I，第 2 页）："A system test that passes when running either software version should also pass when being dynamically updated, no matter which update opportunity is taken." 对只在新版本上通过的测试，测试者用 `ensureUpdated` 标出最晚的更新时刻（§III-C）。

**不可判定**（§II-B，第 3 页）："Gupta et al. have shown that, in general, establishing that an update is correct is undecidable [14]."

**两个新技术**（§III-E、F，第 5 页）：

- 更新点同步：每个更新机会都让所有线程同步一次再放行，不真更新。它找出了"一个线程持锁停在更新点、另一个线程等这把锁"这类只因更新而出现的死锁。
- 控制流重启（control-flow reboot）："Tedsuto can initiate a null update by performing an update synchronization, and then 'rebooting' each thread, causing it to restart. But instead of restarting at the new version, we restart it at the current version, and thereby test this alternative startup path. If the control migration code is correct, the program will return to the state it was in before the null update".

**一句话。** 没有定理；它把"更新在任何更新机会发生，系统测试都照样通过"系统化地测试，并用空更新（更新到同一版本）单独检查控制迁移代码。

**前提。** 更新机会由被测 DSU 系统决定（对 Rubah 是更新点）；测试须确定性才能按序号对齐更新机会，否则用操作标注。

## 2. 总表

| 文献 | 保证 | 形式程度 | 更新点 | 静止 | 迁移函数 | 版本一致性 |
|---|---|---|---|---|---|---|
| B08 Ekiden | 方法：只迁标记状态，其余由启动重建 | 无定理 | 手写，事件循环头 | "事件之间" | 手写序列化与变换 | 整进程 |
| B09 Kitsune | 运行时：全静止后换整程序，迁数据与控制 | 无定理 | 手写，长循环头 | 事件之间；多线程全静止 | xfgen，缺变换器则拒绝 | 整程序 |
| B10 Rubah | 实现正确：只跑新代码、只碰已转换状态 | 非形式不变式 | `Rubah.update` | 所有线程在更新点 | 每类转换方法 | 整程序 |
| B07 TTST | 运行时检查：往返为恒等才接受，否则回到旧进程 | 无定理 | 交给库 | 交给库 | 前向必需，后向可选 | 整进程 |
| C08 Proteus | 类型安全（定理 4.2，引理 4.3、5.2） | 纸面证明 | `update` 表达式 | 不要求 | 类型变换函数 c | 表示一致，代码可混跑 |
| C12 Shen–Bazzi | 存在保持输出的状态映射（定理 5 加 §5.5） | 纸面证明，§5.5 非形式 | 输出点 | 不要求 | δ，只映内部状态 | 不涉及 |
| C16 Tedsuto | 测试：任意更新机会下测试照过 | 无定理 | 交给系统 | 交给系统 | 交给系统 | 交给系统 |

七篇里只有 C08 与 C12 有形式定理，两者都没有机械化。C08 的正确性只到类型安全；C12 的是行为等价，但 DSU 那一步是非形式的存在性论证。其余五篇提供的是机制、设计原则与测试方法。它们对 P4 的价值主要在三处：状态应当怎么分（B08、B09、C12），迁移函数放在哪里、负什么义务（B09、B10、B07），以及"更新到自身"作为最基本的检验（B08、B09、C16）。

## 3. P4：模型要先加什么，陈述是什么

### 3.1 现状：核心演算里重载必然丢掉运行期状态

这一条已经有三条定理，读法彼此独立：

- `NoMigration.withdraw_initial`（`theories/NoMigration.v`）：撤回 provision 那一步，绑定状态 ≃ 创建时的初始状态。
- `ReactSurv.hit_loses` 与 `react_survival`（`theories/ReactSurv.v`）：一次反应的子 fiber 在静止终点还在，当且仅当之后没有任何标签 restart 或 dispose 它上游锥里的成员、也没有 dispose 它本身。重载就是一次 hit。
- `ReactConf.react_static`（`theories/ReactConf.v`）：所有反应都随父亲撤掉以后，终态与幸存根的静态组装一致，也就是"来了又走的反应不留痕迹"。

所以 PROPERTIES.md 4.2 节说的"核心演算没有持久状态"不只是缺定义，而是有定理证明它的反面：重载之后，运行期写下的一切都被精确撤销。P4 必须先扩模型。

### 3.2 要加的两样东西

文献给出了一致的切分方式：

- B08：只迁移"在执行中演化的"状态，启动时写一次的状态由新版本的启动代码重建。
- B09：全局变量默认迁移，`kitsune_no_automigrate` 的变量照常初始化；新版本的 `main` 照常运行，只是用 `kitsune_is_updating` 跳过初始化。
- C12：内部状态由 δ 映射，外部状态（配置、文件）不映射、只扩展。

对到演算上：**易失部分**就是启动程序（`body`）建立的状态，重载时被撤销、由新版本的 `body` 重建，这正是现有语义；**持久部分**是运行期（`OReact` 的处理器）写下、卸载时不应撤销的状态。演算的控制迁移因此是平凡的：每个 fiber 只有一个"更新点"，即 Active 且处于两次反应之间，重载就是从 `body` 开头重跑。Kitsune 与 Rubah 里最费力的部分（按标签跳回对应的更新点、迁移局部变量）在演算里没有对应物，代价是插件想跨重载保留的状态必须放在键上，不能放在处理器的局部变量里。

具体建议（细化 components-dsu.md 课题 C2）：

1. **持久表。** `State` 加一项 `ptab : K -> option Sp`，按键索引。绑定加一项持久值 `bpst : Sp`。定义 `pval γ k`：键 k 有绑定时取绑定的 `bpst`，否则取 `ptab γ k`。按键而不是按组件名索引，理由是组件名在升级时会变（合并组件表里旧版是 c，新版是 c′），键是跨版本稳定的接口名；这与 Kitsune 按变量名、Rubah 按类名加字段名匹配的做法一致。
2. **持久操作。** 新程序构造 `PPOp k a κ`，只改 `bpst`，**不压撤销项**。只允许拥有者（绑定的 owner）使用，于是持久部分对依赖者私有。持久部分不放进 `St Σ`：持久操作不满足 `Witnessed`（逆不能把状态还原），放进去会破坏 `WellBehaved`，也就破坏所有以它为前提的定理。
3. **卸载时保存。** 撤销 `UProv k p` 时，把绑定的 `bpst` 写进 `ptab k`，再删除绑定。
4. **迁移函数放在新版本里。** `PProvide k s μ P`，其中 `μ : option Sp -> Sp`。provide 时 `bpst := μ (ptab k)`。`None` 分支是首次安装的初始化，`Some` 分支是迁移。这就是 Ekiden 的 `tag_st` 与 Kitsune `INIT` / `old → new` 两类规格合在一起的形状；μ 由新版本携带，与 Kitsune 的 xfgen 产物、Rubah 的 update class、Proteus 的 `upd.UN` 一样随补丁走。旧版本只要写 `μ = keep`（`Some p ↦ p`，`None ↦ s₀`）就得到"重载保留状态"。

### 3.3 撕裂问题与提交纪律

只做 3.2 节的四步还不够。现有语义里，父亲重载时，它的反应子 fiber 先被 `LRetireChild` 置为 disposed；子 fiber 若还在 Loading，`may_step` 对非 `PDone` 的程序总是放行（`Calculus.v` 的注释称之为惯性宿主），它可以继续走几步操作，直到 `PDone` 处因 target 为 ⊥ 而只能 `LDivert`。易失写入随后被精确撤销，没有问题；持久写入不压撤销项，会留下**一半**。这正是 DSU 文献要求更新点放在"事件之间、相关状态不在修改中"的原因（B08 §II-A，B09 A:8，B10 §2.3）。

演算不必要求静止，可以用提交纪律代替：

- **方案 A（单操作原子）。** 一个处理器对一个键的持久部分至多做一次 `PPOp`，多字段的更新打包成一个操作。按键原子，跨键仍可能撕裂。实现最简单，检查可以放进 `ProvCheck` 一类的语法判断。
- **方案 B（完成时提交）。** 处理器的持久写入先记在 fiber 的写集合里，到 `L-Done`（变为 Active）时一次写入；没走到 `L-Done` 的处理器不留任何持久痕迹。provider 的迁移 μ 也可以同样延后到 provider 的 `L-Done` 才写进 `ptab`：新版本加载失败时，`ptab k` 仍是旧值，重新装上旧版本就能回滚。这是 TTST "past version is always immutable" 在演算里的对应物。

方案 B 让每个反应成为一个事务，于是"任何时刻都处于更新点"：易失部分靠精确撤销，持久部分靠全有或全无。这比 Kitsune 的全静止更强，也不会出现 Kitsune §3.1.1 与 Tedsuto §III-E 记载的"等全静止等到死锁"。建议先做 A，B 作为第二步。

### 3.4 候选陈述

下面 `pval` 见 3.2 节。"k 上没有持久写入"指区间内没有对 k 的 `PPOp` 生效（方案 B 下指没有处理器提交对 k 的写）。

- **P4.0（框架）。** 除了对 k 的持久写入与 k 的 provide，任何一步都不改变 `pval γ k`。特别地，`LUndo`、`LRetireChild`、`LDivert`、`LLeave`、`LUnloaded`、`LRemove`、`ORestart`、`ODispose` 都不改变它。证明是逐规则检查。
- **P4.1（重载保留）。** 设 k 的提供者那一行用 `μ = keep`。从 γ 出发的任意执行到 γ′，若其间 k 上没有持久写入，则 `pval γ′ k = pval γ k`（按 ≃）。这覆盖 `ORestart`、`IDis i; IIns c`、因上游变化而 divert 再重载等所有途径。它是 Kitsune 的"更新到自身"、Ekiden 的"同版本更新"、Tedsuto 的空更新与控制流重启在演算里的定理形式。
- **P4.2（迁移落地）。** 在合并组件表 `prog⁺` 上，设区间内 k 上没有持久写入，并且 k 恰被新版本 c′ provide 一次，c′ 的迁移是 μ′，则区间末 `pval γ′ k = μ′ (pval γ k)`。这是 A 组笔记 8.5 节 put-get 的精确版。
- **P4.3（可符合的更新不可见）。** 见第 4 节。
- **P4.4（τ 的义务）。** 三条义务都只谈 τ 本身，不谈演算：
  - 往返（TTST）：存在 τ_b 使 τ_b ∘ τ ≃ id。演算里的推论由 P4.2 用两次得到：升级到 c′ 再降回 c（μ 取 τ_b），持久部分回到原值。
  - 有效性：τ 把旧版本可达的持久值映到新版本可达的持久值（Gupta 等 1996，docs/research/components-dsu.md 已记，原文未取得）。Shen–Bazzi 定义 5 的"不是错误配置"也属于这一类前提。
  - 与操作交换：见第 4 节，是 P4.3 的前提。

现有四条元定理要改的陈述，与 components-dsu.md C2 第 4 步一致，这里只补一句理由：安全与活性不受影响，因为持久操作不改 `fibers` 与 `binds` 的结构，且每个持久操作只是一步；恢复精确性改成"在易失部分上精确"，因为持久操作不留撤销项；合流对持久部分一般不成立（两个反应写同一个持久值的先后由调度决定），只能把持久表的演化当作输入。PROPERTIES.md 5 节的"能卸干净"也只能对易失部分成立：卸载以后 `ptab` 里留下的值，正如卸载应用后留在磁盘上的配置文件。

## 4. 与 `Subst.v` 的关系：R 取 τ 的图

### 4.1 用法

A 组笔记 8.5 节说过"可符合 = 带状态变换的 Subst"。这里把用法写具体，并列出现有 `Subst.v` 差在哪里。

τ 只定义在旧格式上，而 R 要同时管更新前后两段，所以取 τ̂：旧格式上是 τ，新格式上是恒等（持久值带版本标签，正如 Kitsune 用 `kitsune_is_updating`、Ekiden 用 `tag_st` 的返回值区分两种来源）。新版本的迁移 μ′ 也取 τ̂ 的形状：`μ′ (Some p) = τ̂ p`。

比较的两张表：

- 表 1 是合并组件表 `prog⁺`：旧行 c（及其处理器行）与新行 c′ 并存。
- 表 2 是把 `prog⁺` 的旧行换成新行内容（处理器名按旧名对齐）的表。

同一串输入 `IIns c; …; IDis i; IIns c′; …` 在表 1 上是"旧版本运行，在某一时刻升级"，即 Shen–Bazzi 的混合执行；在表 2 上是"新版本从一开始就装着，在同一时刻重载一次"。表 2 的那次重载由 P4.1 保证不丢持久状态（τ̂ 在新格式上是恒等）。

**P4.3 候选。** 若每一对对应的持久操作在 τ̂ 的图下 `OpR` 相关（`a′ (τ̂ s) ≃ τ̂ (a s)`，输出相等），易失部分照 P1 的方式相关，则两次执行一步对一步地对应：每个操作两边输出相同；k 的持久值在升级前满足"表 2 的值 = τ (表 1 的值)"，升级后两边相等。结论读作：**升级到可符合的新版本，与"新版本一开始就在、并在同一时刻重载一次"不可区分。**

它同时给出几家文献的说法：

- Hayden 的可符合规格。
- Shen–Bazzi 图 1 的情形 1：输出序列相同，δ 取 τ̂；键的其余部分相当于他们的外部状态，不映射。
- Stoyle 的表示一致性：在表 1 上，升级后 k 的持久值只被新版本的操作碰到。

它还把 Kitsune 与 Ekiden 的测试方法变成一条定理："新版本能正确地更新到自身"加上"τ 与操作交换"，推出"从旧版本升级是正确的"。

### 4.2 现有 `Subst.v` 差的五处

以下各条都按 `theories/Subst.v` 的定义核对过：

1. **R 是全局的。** `Context (R : St Σ -> St Σ -> Prop)` 对所有键用同一个关系。R 取 τ̂ 的图时，τ̂ 会作用于每个键。需要按键索引的 R，这正是 A 组定下的 S0 那一期要做的事。
2. **`Rel` 不含持久表。** `Rel` 只有 `r_next`、`r_fib`、`r_bind`、`r_ini` 四项，要加一项：对每个 k，两边的 `pval` 按 τ̂ 的图相关。`ProgR` 的 `PR_Provide` 也要加条件：μ₁、μ₂ 把相关的输入映到相关的输出（option 上的 `FunR`）。
3. **`OpR` 无条件。** `OpR a1 a2` 对**所有** R 相关的状态对量化。τ̂ 的图把旧格式的 s 与新格式的 τ s 相关，于是新版本的操作 a′ 被要求在旧格式状态上也表现良好，而 a′ 实际永远碰不到旧格式。`OpR` 要相对于一个不变式 I（格式标签）陈述，并证明 I 沿执行保持。
4. **`subst_one` 用不上。** `subst_one` 在 `Section Refl` 里，前提 `Hrefl : forall s, R s s` 与 `Hops : forall a, OpR a a`。τ̂ 的图在旧格式上不自反，所以不能走 `subst_one`，要直接用 `run_init`，对每一行给出 `CompR`。未改动的行不碰 k 的持久部分（它对拥有者私有），在按键索引的 R 下自然相关。
5. **处理器名。** `CompR` 要求 `reacts` 列表**相等**。在 `prog⁺` 里旧行的处理器名与新行不同，所以表 2 要把新行的处理器内容放到旧名下。这是组件名上的改名，与 A 组 S0 关系里的 β（fiber 名、pid、token 之间的部分双射）不是一回事。

另外，`ProgR` 要求两版程序**形状相同**。形状不同的升级（加一个操作、拆一个操作）要等 P1 的 S1、S2 两期。

### 4.3 不扩模型、现在就能写的一条

用现有 `run_init`，取全局 R 为某个 τ̂ 的图（τ̂ 在旧版本状态以外是恒等），若每一行的每个操作都与自己在 τ̂ 下 `OpR` 相关，那么"整段运行旧版本"与"整段运行新版本"一步对一步地对应，状态按 τ̂ 相关。这就是 Ajmani 等的 simulation object 的意思：τ 是两版之间的抽象函数。它不涉及迁移，因为核心演算里重载会把状态全部重置，所以价值有限；可以作为 P1 的另一个实例记一笔，不必单列成定理。

## 5. 更新点与静止在演算里对应什么

| 文献概念 | 演算中的对应 | 说明 |
|---|---|---|
| 更新点（B08、B09、B10：事件循环头，事件之间） | 一个 fiber 处于 Active，并且没有 Loading 的反应子 fiber | 每个 fiber 只有这一个更新点，控制迁移因此平凡：重载就是从 `body` 重跑 |
| "相关状态不在修改中"（Kitsune、Rubah 的静止） | 易失部分：不需要，精确撤销可以在任何时刻中止。持久部分：3.3 节的提交纪律 | 核心演算允许在任何时刻 `ORestart`、`ODispose`，靠撤销而不是靠时机保证安全 |
| 全静止（Kitsune §3.1：所有线程停在更新点） | 被更新插件的下游闭包里没有 Loading 的 fiber | 演算不要求它。`held` 守卫只要求依赖者先卸完，它们不是被暂停，而是被卸载后重跑 |
| 栈展开（Kitsune 的 "stacks unwound"，Rubah 的 `UpdatePointException`） | `Unloading` 与 `LUndo` | Rubah 要求异常传播时 finally 块不改状态（第 4 页）；对应地，P4.0 要求撤销不碰持久部分 |
| 更新完成（Kitsune：新版本到达同一更新点；Rubah：所有线程停在同标签的更新点） | `settled`：每个 Active 的 fiber 的视图等于它的 target；Inactive 的 fiber 要么带着错误，要么 target 为 ⊥；没有 Loading 或 Unloading 的 fiber | `quiet`（没有生命周期规则可用）在活性义务下推出 `settled`（`Progress.quiet_settled`）；`Summary.summary_live` 说输入停止后会到达 |
| 不活跃条件（Ksplice、K42 一类：改动的函数不在栈上） | 无对应 | 演算从不更新正在运行的代码，更新总是先卸载 |
| con-freeness、表示一致（Proteus） | 任何已安装 fiber 的视图里 k 的 pid 都等于 k 当前绑定的 pid | 由 `Ordering.provider_outlives` 与"每个键至多一个绑定"直接推出；新 provision 只能在旧的撤回以后出现（`load_step` 遇已有绑定即 `EConflict`），撤回只在没人解析它时发生（`Ordering.withdraw_waits`） |
| 更新失败（Proteus POPL：`UpdEx` 终止；TOPLAS：不更新、继续） | 新版本加载失败：`Unloading … (Some z)`，撤销后 `Inactive (Some z)`，可 `OReset` | 核心里没有持久部分，失败无可回滚；扩展后按 3.3 节方案 B 保持 `ptab` 旧值 |

两条值得单独记下：

- **演算里不存在时机问题。** Proteus 的 `updateOK` 一半在管时机，Kitsune、Rubah、Tedsuto 都在管"停在哪里"。演算的更新不是原地的，而是卸载加重载，正如 Ekiden 与 TTST 的进程级更新，所以旧代码与新状态从不相遇。代价已在 A 组笔记 8.2 节写过：更新不是原子的，依赖者会被迫重载。
- **静止条件变成了持久部分的提交纪律。** DSU 要静止，是因为迁移函数读的是一个可能写到一半的状态。演算对易失部分用精确撤销回避了这个问题，只剩持久部分需要"写到一半"的处理，也就是 3.3 节。

## 6. 分类：已蕴含、具名推论、要扩模型、不适用

表中"已蕴含"的条目都在 `theories/` 里用 grep 核对过定理名（见第 8 节）。

| 文献的保证 | 归类 | 依据或缺口 |
|---|---|---|
| Proteus 定理 4.2（更新后仍然良类型、不卡住） | 已蕴含（类比） | 演算没有类型；对应的安全性是 `Summary.summary_wf`，直接用在合并组件表 `prog⁺` 上（A 组笔记 8.2 节） |
| Proteus 的 con-freeness 与表示一致 | 已蕴含，建议补一条具名推论 | 由 `Ordering.provider_outlives`（视图里的 (k, p) 必有绑定、pid 为 p）加单绑定直接得到"所有视图在 k 上都指向当前 pid"；`ProvCheck.checked_no_self_fail` 已说明通过检查的程序不会因 `EUnresolved` 失败。这条推论与 P2c 的第一层相同，建议与 P2c 一起写，不单独立项 |
| Proteus 的静态可更新性分析（能力 Δ） | 不适用 | 演算不更新正在运行的代码，每个时刻对"所有类型"都是 con-free 的 |
| Kitsune、Rubah：更新会完成，新版本到达对应的更新点 | 已蕴含 | 不含反应时：`summary_live` 加 `summary_static`（静止终态等于幸存根的静态组装，`Dynamic.static_assembly` 的说明明确包括 restart）。含反应时：`ReactConf.react_static`、`react_agree` |
| Rubah 正确性条件前一半：重启后只运行新代码 | 已蕴含 | 被 dispose 的旧根不在幸存根里，静止终态与 `scomps ins` 的静态组装一致（`static_assembly`） |
| Rubah 正确性条件后一半：只访问已转换的状态 | 要扩模型 | 核心里重载后的状态就是新版本的初始状态，平凡成立；有了持久部分以后，就是 4.2 节第 3 条的格式不变式 I |
| 更新到自身无痕迹（Kitsune A:10、Ekiden 第 4 页、Tedsuto 空更新） | 核心版已蕴含；保留状态版要扩模型 | 核心版：`static_assembly` 对任意 restart 历史成立。它之所以成立，恰恰因为重载丢掉了运行期状态（`hit_loses`、`react_static`）。保留状态版是 P4.1 |
| Ekiden、Kitsune：迁移标记的状态 | 要扩模型 | P4.0、P4.1、P4.2。反面已有定理：`withdraw_initial`、`hit_loses`、`react_static` |
| B08、B09：启动时写一次的状态由新版本重建 | 已蕴含（作为语义） | 就是 `body` 重跑；它是易失与持久切分的依据，不需要新定理 |
| TTST 往返等于恒等 | 要扩模型 | P4.4 的义务；"升级再降级等于没升级"由 P4.2 用两次得到 |
| TTST 失败时回到未更新的旧进程 | 易失部分已蕴含；持久部分要扩模型 | 易失部分：`recovery_exact`（精确撤销）。持久部分：3.3 节方案 B，`ptab` 在新版本 `L-Done` 前不变 |
| TTST 检测内存错误（逐字节比较） | 不适用 | 模型里没有内存错误 |
| Shen–Bazzi 定义 5、6 的情形 1（输出相同） | 要扩模型，并要推广 `Subst` | P4.3：R 取 τ̂ 的图，需第 4.2 节的五处推广 |
| Shen–Bazzi 情形 2–6（新输入、修 bug、更多或更少输出） | 超出 P1/P4 | 是不对称的精化；相关研究报告已列为 `OpR` 放宽为"新版输出包含于旧版"一类的方向 |
| Shen–Bazzi 对不终止循环的程序等价（定理 5 等） | 不适用 | 演算里 `body` 是有限的树，不终止只来自环境不断送来的输入 |
| Tedsuto："任何更新机会下测试照过" | 形式上已蕴含 | 现有定理对所有输入序列量化，输入可在执行中途到达（`Dynamic.DRun`、`ReactConf.DRunR`）。内容要等 P4.3 |
| Kitsune §3.1.1、Tedsuto §III-E：等全静止可能死锁 | 已蕴含（问题不出现） | 演算的更新不暂停任何 fiber，而是卸载；在活性义务下 `summary_live` 保证到达 `quiet`。这一点值得在对外介绍中点出 |
| Rubah 惰性转换与急切转换等价、wait-free | 不适用 | 属于实现策略 |
| 全静止、不活跃条件、控制迁移的标签对应 | 不适用 | 每个 fiber 只有一个更新点（见第 5 节） |

## 7. 建议

1. **P4 的设计文档先定三件事**：持久表按键索引；迁移函数 μ : option Sp → Sp 随新版本的 provide 走；持久写入先用单操作原子（3.3 节方案 A），再考虑完成时提交（方案 B）。
2. **定理按 P4.0 → P4.1 → P4.2 的顺序做。** 三条都是单次执行上的框架性质，不碰 `Subst`，主要工作在扩展规则与重新陈述 `recovery_exact`（只在易失部分上精确）。
3. **P4.3 排在 P1 的 S0 之后。** S0 带来按键索引的 R；P4.3 在此之上加持久表、相对于格式不变式的 `OpR`、组件名对齐。它的结论"升级等于新版本在同一时刻重载"是本组文献里形式化程度最高的两条（Hayden 的可符合规格、Shen–Bazzi 的情形 1）在演算里的统一形式，也把 Kitsune 与 Ekiden 的"更新到自身"测试法变成定理。
4. **补一条具名推论**：所有视图在 k 上指向当前 pid，与 P2c 合写，对外可以说成"旧代码永远碰不到新版本的状态"，即 Proteus 的表示一致性在演算里自动成立。
5. **对外介绍里点出两点**：演算的更新不需要静止，也就不会因为等静止而死锁；核心演算里重载丢掉运行期状态，这是由定理（`hit_loses`、`react_static`、`withdraw_initial`）确认的事实，也是 P4 的动机。

## 8. 核实记录

下列名字都在 `theories/` 中 grep 到了声明：

- `Subst.v`：`OpR`、`ProgR`、`CompR`、`Rel`（四个字段 `r_next`、`r_fib`、`r_bind`、`r_ini`）、`run_rel`、`run_init`、`subst_one`（在 `Section Refl`，前提 `Hrefl`、`Hops`）、`rel_quiet`、`rel_settled`；`Context (R : St Σ -> St Σ -> Prop)` 是全局关系。
- `NoMigration.v`：`withdraw_initial`、`withdraw_initial_reachable`。
- `Ordering.v`：`begin_requires_deps`、`provider_outlives`、`withdraw_waits`、`step_coherent`。
- `ProvCheck.v`：`checked_no_self_fail`。
- `ReactSurv.v`：`survive_no_hit`、`hit_loses`、`react_survival`。
- `ReactConf.v`：`react_agree`、`react_confluence`、`react_static`，以及含反应的执行 `DRunR`。
- `Dynamic.v`：`dynamic_agree`、`static_assembly`（其说明写明对任意的插入、处置、restart、reset 历史成立）；`DRun` 不含 `OReact`（`olabel_not_react`）。
- `Summary.v`：`summary_wf`、`summary_live`、`summary_recovery`、`summary_static`。
- `Progress.v`：`settled`、`settled_fiber`、`quiet_settled`；`Calculus.v`：`quiet`、`ORestart`、`may_step`。

下列名字在 `theories/` 里 grep 不到，确实尚未形式化：任何持久表或持久操作（检索 `persist`、`migrat`、`upgrade` 只命中注释与无关的引理名，如 `LiveLoc.out_persist`、`RecoveryLoc.comp_persists`；`Ext/Emit.v` 里的 "persistent configuration" 指输入记录，不是服务状态）、`O-Upgrade` 规则、`upgrade_as_restart`、"视图指向当前 pid"的具名推论。
