# 权威、完整性与非干扰：B、C、D 组精读笔记

2026-12-13。本笔记回答三件事：

1. 安全文献里的四条性质（完整性、权威上界、机密性即非干扰、不传递的信道控制策略）在本演算里怎么陈述；
2. 每条现在的等级（已由现有定理蕴含、需要具名推论、需要扩展模型、不适用）和证法；
3. "non-interference" 在安全文献里的意思与我们波及范围（LOCALITY）里的意思有什么区别。

凡是说本仓库"有"或"没有"某个定理，都在 `theories/`（以及 `keys/theories/`）里用 grep 核对过，文件与名字随文给出。`theories/`、`keys/`、`errors/` 里没有任何以 integrity、authority、confidential、noninterf、nonleak、unwinding、purge 命名或在正文中出现这些词的定理；下文提到的对应物都是以别的名字存在的。

---

## 一、逐篇笔记

页码说明：B12、B13 用作者版 PDF 的页码；C02 用报告自身的印刷页码（PDF 页码减 4）；C01 用会议论文集页码（pp. 11–20）；B15 用论文的印刷页码。C02 的 PDF 用 Type3 字体，数学符号抽取后是乱码，下文引用的公式按上下文重排了符号，文字部分照抄。

### B12 Sewell 等 2011，seL4 Enforces Integrity（ITP 2011）

**阅读程度**：全文读过（16 页）。Isabelle 的完整定义没有看，论文只给了顶层定义。

**两条性质**（摘要，p.1）："Integrity provides an upper bound on write operations. Authority confinement provides an upper bound on how authority may change." §1 的说法是："Integrity means that information may not be written without write authority." 以及 "Authority confinement means that without explicit authority to do so, authority may not be propagated to other subjects."

**策略与保护状态的分离**（§2.3，p.6）：策略是保护状态的抽象，给每个对象、主体一个标签，标签之间的权限是有向图。这样做的好处之一是 "the policy is static over each system call whereas the protection state may change"。

**PAS 记录与主观性**（§3，p.7）：PAS = 策略、抽象函数、当前主体。"The integrity property depends on which subject carries out an action, because whether that action is allowed or not depends on the allowed authority of the subject performing it." 策略良构（§3.2，p.8）只对给定主体陈述，要求主体对别的组件没有 Everything 权限、对自己有一切权限、有 Grant 边的两方互有 Everything。例子中 RM 不满足良构，定理对 RM 当主体的那一步不适用（§4.2，p.13）。

**完整性的定义**（§3.4，p.10）：`integrity p s s'` 是三部分的合取，分别约束内核对象堆、用户内存、能力派生树（cdt）的变化。对象一级由八条引入规则定义，代表性的三条是：主体可以任意改自己的标签；不变总是允许；向有 Send 权限的端点发消息时可以改等待中接收者的寄存器。

**关键引理**（p.10）："Lemma 1. integrity p s0 s1 ∧ integrity p s1 s2 −→ integrity p s0 s2"，"Lemma 2. integrity p s s"。作者说明传递性是必须的："This must be true at the top level for our statement about a single system call to compose over an execution which is a sequence of such calls."

**顶层定理**（§3.5，p.11）：

- Theorem 1 (Integrity)：`{|pas-refined pas ∩ invs ∩ (λs. ev ≠ Interrupt −→ ct-active s) ∩ is-subject pas ◦ cur-thread ∩ (λs. s = st)|} call-kernel ev {|λ-. integrity pas st|}`。
- Theorem 2 (Authority Confinement)：同样的前提下 `pas-refined pas` 在内核调用前后保持。

**用途**（§3.5，p.11）："We envision the integrity theorem being useful mainly as a framing rule, with a component programmer appealing to the integrity theorem to exclude interference from other components and to the kernel model to reason about the component's own actions."

**机械化**：Isabelle/HOL，10500 行，经精化传到 C 代码（§4.1，p.13）。

**对我们的意义**：

1. seL4 的完整性是**单步**性质（一次内核调用），整段执行靠自反、传递拼起来。我们的 `Ordering.value_moves` 正是单步形状，缺的是把它写成自反、传递的关系。
2. "主观"的写法（定理只对良构主体成立，其余主体另行推理）对应我们的假设—保证：`ClosureProj` 对 U 之外什么都不假设。
3. 权威限制（Theorem 2）在 seL4 里难，是因为能力可以经 Grant 传递。我们的核心演算里权限由组件表静态给出（`deps`、`provs`），没有运行期授予，所以这一条几乎是平凡的（见第三节 2）。

### B13 Murray 等 2013，seL4: from General Purpose to a Proof of Information Flow Enforcement（S&P 2013）

**阅读程度**：§I–§V.C 逐段读过（PDF pp.1–12）；§V.D（经验教训）只看了开头；§VI 相关工作、§VII 结论没读。

**性质**："a variant of intransitive noninterference"（摘要）。威胁模型（§II）："The attacker's goal is to read or indirectly infer the contents (i.e. private state) of a partition that according to the information flow policy should remain secret to it." 时间信道不在范围内。

**从访问控制策略算出信息流策略**（§IV-A，p.5）：先算每个分区的 extent，即它能直接推知其内容的主体集合，"This includes those that Pi can read directly as well as those that the kernel reads during a system call and then reveals to Pi in the results or effects of the system call."，再用两条规则：

1. "Pi ⇝ Pj if the access control policy allows Si to affect any subject in Pj's extent."
2. "PSched ⇝ Pi for all Pi, and PSched ⇝ PSched."

"影响"用完整性定理来判定：存在只在 Sk 的某个对象上不同、满足 `integrity pas s s'` 的 s、s'。

**为什么不用 purge**（§IV-C，p.7）：调度是静态的，调度分区总知道每个分区走了多少步，所以条件写成 nonleakage："it does not prevent them from learning about the occurrence of transitions of others"。

**定义**（§IV-C，p.8）：

- `sources 0 s p = {p}`；`sources (n+1) s p = ⋂{sources n s' p | (s,s') ∈ Step} ∪ {w | w = part s ∧ (∀s'. (s,s') ∈ Step −→ (∃v. part s ⇝ v ∧ v ∈ sources n s' p))}`。
- "nonleakage ≡ ∀n s t p. reachable s ∧ reachable t ∧ s ~PSched t ∧ s ≈(sources n s p) t −→ s ~p,n t"。
- 两条执行长度相同，终止不敏感。

**Theorem 1**（§IV-D，p.8）：`invs s0 ∧ pas-refined-wellformed pas s0 ∧ only-timer-irq s0 ∧ sscc pas s0 −→ nonleakage_A`。Theorem 2 把它经精化搬到 C。

**展开条件**（§IV-E，p.9）："The following unwinding condition, called confidentiality-u, is sound and complete for (i.e. is equivalent to) nonleakage"：

`confidentiality-u ≡ ∀p s t. reachable s ∧ reachable t ∧ s ~p t ∧ s ~PSched t ∧ (part s ⇝ p −→ s ~(part s) t) −→ s ~p,1 t`。

证明分情形。Case 2.b（当前分区不能影响 p）直接用 Sewell 的完整性："the current transition may not alter p at all"。

**两条要点**：

- **sscc**（§IV-E，p.10）：删除最后一个能力时内核行为取决于别的分区是否还持有指向同一对象的能力，这是存储信道。修法是建分区时把每个跨主体能力在一个谁也碰不到的 CNode 里多放一份，使它永远不会成为最后一个。作者的总结："Intuitively, this restriction enforces that communication interfaces between partitions should be static, because any change in that interface causes a bidirectional information flow."
- **不确定性**（§V-C，p.11）："our information flow security formulation tolerates no user-visible nondeterminism"，因为可精化封闭的安全条件不能容忍可见的不确定性。

**机械化**：Isabelle/HOL，在抽象规格上证，经精化到 C。

**对我们的意义**：

1. Case 2.b 的结构说明：**完整性（框架性质）是非干扰证明的一个零件，不是非干扰本身**。我们的 `ClosureProj.frame_step` 就处在这个位置。
2. sscc 揭示的信道在 Cordis 里原样存在：提供者撤回 provision 要等依赖者都不再解析它（`Calculus.held`、`relied`；`Ordering.withdraw_waits`、`withdraw_blocked`）。提供者的卸载能否推进，取决于依赖者的状态。Murray 用"接口静态"堵住它；Cordis 的接口本来就是动态的，所以这条从依赖者到提供者的（时序）信道是固有的，只能写进策略。
3. 我们的 `step` 是函数，给定标签没有不确定性；不确定性全部在调度者选标签上。这正是 nonleakage 需要的形状。全局计数器 `next` 的作用类似 Murray 的中断预言机位置：它是所有人都看得到的共享量（见第三节 3）。

### B15 Miller 2006，Robust Composition（博士论文）

**阅读程度**：按要求只读了相关章节：第 5 章 §5.1–§5.6 全文；第 8 章全文；第 9 章 §9.1、§9.2 全文，§9.3 读到 caretaker 的代码说明；§9.4 以后、第 10、11 章没读。

**依赖与防御**（第 5 章）：

- §5.1（p.29）："If P's correct behavior is allowed to depend on another component R's correct behavior, we will say that P relies upon R"，并定义 reliance set。
- §5.5（p.32）："a program P is defensively correct if it continues to provide correct behavior to well behaved clients despite arbitrary behavior on the part of its other clients." 同一节给出权威的第一个定义："We define Q's authority as the set of effects Q could cause."
- §5.6（p.32）："a defensively consistent object will never give incorrect service to well-behaved clients, but it may be prevented from giving them any service."
- §5.6（p.33）："When a system is composed of defensively consistent abstractions, to a good approximation, corruption is contagious only upstream, from providers to clients."

**权限与权威**（第 8 章，p.57）："Permissions determine what actions an individual program may perform on objects it can directly access. Authority describes the effects that a program may cause on objects it can access, either directly by permission, or indirectly by permitted interactions with other programs."

§8.1 的 Bob 例子（p.58–59）：Bob 没有写 `/etc/passwd` 的权限，但 Alice 有，并且替 Bob 写任何他要求的内容，于是 Bob 有写它的权威。表 8.1（p.60）区分七种界：CP、EP、BP、TP（权限）与 EA、BA、TA（权威），关系是 "CP ⊆ EP ⊆ BP ⊆ TP"、"EA ⊆ BA ⊆ TA"。只看拓扑的界 TA 容易算但太大；把部分程序行为考虑进来的 BA "is both safe and useful"。p.61："Permission is relative to a frame of reference. Authority is invariant." 脚注 1（p.58）：本论文只讨论显性因果，不讨论隐蔽信道与旁信道。

**对象能力模型**（第 9 章）：

- §9.2 列出 Bob 得到 Carol 引用的全部途径：初始条件、parenthood（自己创建）、endowment（创建者在创建时给）、introduction（持有两者的 Alice 递过去）。
- §9.2.5（p.68）："only connectivity begets connectivity—all access must derive from previous access."
- §9.3 的 caretaker 是可撤销转发器。

**对我们的意义**：

1. 本演算的权限模型**不是**对象能力，而是静态清单。键名可以计算（`POp k a κ` 的 κ 可以由输出算出下一个键），但能不能操作由 `load_step` 按组件声明检查：在 `deps` 里，或者绑定归自己所有。所以"知道名字"不给任何权限。这更像 Chrome 扩展的 manifest，或者 seL4 的静态策略，而不是 Miller 的引用即权限。
2. 我们演算里没有 introduction，只有 parenthood：spawn 出的子组件的权限是它自己那一行声明的，不从父亲继承。`keys/` 的作用域键里，私有名字沿 spawn 树向下可见，这对应 endowment。
3. Miller 的权限与权威之分，正好把我们的两组结果分开：`value_moves` 讲权限（谁能直接改 k）；L1/L2 讲权威的一种（一个输入经生命周期间接能改到哪里）。见第三节 2。
4. 防御一致性在核心里一般不成立：一个依赖者在 k 上的操作改的是提供者的服务状态，其余依赖者读到的就是被它改过的状态。这是服务的性质，不是演算的性质，见第三节 2.4。

### C01 Goguen、Meseguer 1982，Security Policies and Security Models（S&P 1982）

**阅读程度**：读的是重做 OCR 的文本（`C01_..._ocr.txt`），全文读过，§1、§2（Definition 1、2）、§3（Definition 3–6，Example 1–8）逐段读过。OCR 有缺字，引文中的符号按上下文补全。

**系统模型**（§2，p.13–14）：

- Definition 1：状态机 = 用户集 U、状态集 S、命令集 C、输出集 Out，`out: S × U → Out`，`do: S × U × C → S`，初态 s0。
- Definition 2：能力系统再加上能力表 Capt、能力命令 CC 与 `cdo: Capt × U × CC → Capt`。作者称之为两台机器的 cascade connection：能力子机决定命令是否被授权。

**非干扰**（§3，p.15–16）：一条非干扰断言说 "what one group of users does using a certain ability has no effect on what some other group of users sees"。

- Definition 3 定义删去子序列：P_G(w) 删去 G 中用户的命令对，P_A(w) 删去 A 中的命令，P_{G,A} 两者都满足才删。
- Definition 4："G does not interfere with (or is non-interfering with) G', written G :| G', iff for all w in (U × C)* and all u in G', [[w]]_u = [[P_G(w)]]_u"。对能力 A 与混合形式 A,G :| G' 同理。
- p.16："Notice that neither the "noninterfering with" relation, nor its complement relation, "potentially interfering with," are assumed to be transitive."
- Definition 5："A security policy is a set of noninterference assertions."

**例子**（p.16–17）：

- Example 4 隔离："G :| −G and −G :| G"。
- Example 5 信道控制："A very general notion of channel is just a set of commands, i.e., an ability A"；G 与 G' 只经 A 通信写成 "−A,G :| G' and −A,G' :| G"。

**动态策略**（§3.2，p.17）：Definition 6 条件非干扰 "G,A :| G' if P"，删去的是满足条件 P 的那些前缀之后的命令。Example 7 自主访问："(u),{c} :| U if not CHECK(u,c)"，即没有能力时使用命令没有任何可见效果；还有 pass、unpass 的条件断言。

**验证**（§5，p.19）："This can be done by induction over the commands of the system." 没有给展开定理。

**对我们的意义**：

1. 本演算正是 Definition 1 的形状：`step : State → Label → option State` 是确定的，标签相当于 (用户, 命令)。删去 = 从标签序列中删去某些 fiber 的标签。
2. 有一个障碍是 Goguen–Meseguer 模型里没有的：我们的标签用 fiber 名指代对象，而 fiber 名取自全局计数器。删去一个 `OInsert` 会让之后所有名字错位，删去后的序列不再指同样的 fiber。`ClosureProj.tr` 的处理方法正好是绕开这一点：U 外的插入不删去，而是记作"插入后立刻处置并移除"，以保持编号（见第三节 3）。
3. Example 7 的条件非干扰（没有授权的命令没有效果）在我们这里只部分成立。fiber 对没声明的键做操作，以 `EUnresolved` 失败（`load_step`）。失败那一步不改绑定，也不改别人的 target（`Structured.fail_step_local`），但这个 fiber 此后不会 Active，它的依赖者也起不来。所以"未授权的尝试"影响的是它自己的波及集（`FailAbsent.fail_two`），而不是"没有任何效果"。
4. Rushby 1992 指出 Goguen–Meseguer 对不传递策略的处理是错的（见 C02）。不能把 Definition 4 直接配上不传递的 ⇝ 来表达"只经 B"。

### C02 Rushby 1992，Noninterference, Transitivity, and Channel-Control Security Policies（SRI CSL-92-02）

**阅读程度**：第 1–6 章全文读过（印刷页 1–37）；附录（Ehdm 规格与证明链）没读。

**基本非干扰**（第 2 章）：

- Definition 1（p.6）：系统有状态 S、动作 A、输出 O，`step: S × A → S`，`output: S × A → O`。
- 策略是 D 上的自反关系 ⇝（p.7）。
- Definition 2（p.8）：purge 删去 `dom(a) ⇝̸ v` 的动作；安全 = `test(α, a) = test(purge(α, dom(a)), a)`。
- Definition 3（p.9）：view-partitioned，每个域一个等价关系 ~u；output consistent：`s ~dom(a) t ⊃ output(s,a) = output(t,a)`。
- Definition 4（p.10）：locally respects：`dom(a) ⇝̸ u ⊃ s ~u step(s,a)`；step consistent：`s ~u t ⊃ step(s,a) ~u step(t,a)`。
- Theorem 1 (Unwinding Theorem)（p.10）：output consistent、step consistent、locally respects ⇝ 的系统对 ⇝ 安全。证明对 α 的长度归纳，证 `s ~u t ⊃ run(s,α) ~u run(t, purge(α,u))`（式 2.1）。

**访问控制解释**（§2.1，p.12–15）：Definition 5 的结构化状态有名字 N、值 V、`contents`，以及 `observe, alter: D → P(N)`。三条 Reference Monitor Assumptions：

1. 输出只依赖 dom(a) 能 observe 的位置；
2. 被改的位置的新值只依赖 dom(a) 能 observe 的位置（式 2.5）；
3. "if an action a changes the value of object n, then dom(a) must have alter access to n"。

Theorem 2（p.14）：满足 RMA，并且 `u ⇝ v ⊃ observe(u) ⊆ observe(v)`、`n ∈ alter(u) ∧ n ∈ observe(v) ⊃ u ⇝ v`，则安全。

**传递性**（第 3 章）：

- p.16：在 purge 定义下，"Red ⇝̸ Black means that there must be no way for Black to observe activity by Red"，太强。
- p.17："We conclude that intransitive policies seem to have no useful interpretation under the present formulation of noninterference."
- Theorem 3、4（p.18–19）：传递策略恰是 MLS 型策略。

**不传递非干扰**（第 4 章）：

- p.24："Surely we should only delete those actions of u that are not followed by actions of w: this is the essence of Haigh and Young's reformulation of noninterference."
- Definition 8（p.24）：`sources(ε, u) = {u}`；`sources(a∘α, u) = sources(α, u) ∪ {dom(a)}`，若存在 `v ∈ sources(α, u)` 使 `dom(a) ⇝ v`，否则 `sources(α, u)`。
- ipurge（p.25）：保留 a 当且仅当 `dom(a) ∈ sources(a∘α, u)`。安全 = `test(α, a) = test(ipurge(α, dom(a)), a)`。
- Definition 10（p.26）weakly step consistent：`s ~u t ∧ s ~dom(a) t ⊃ step(s,a) ~u step(t,a)`。
- Theorem 7（Unwinding Theorem for Intransitive Policies，p.28–29）：output consistent、weakly step consistent、locally respects ⇝ 推出安全。
- Theorem 8（p.29）：只需 `n ∈ alter(u) ∧ n ∈ observe(v) ⊃ u ⇝ v` 加 RMA，不传递策略也成立。
- 弱步一致的直观意义（§5.2，p.35）："when an action a is performed, those elements of the system state visible to u change in a way that depends only on those same elements, plus those visible to the domain that performed the action."
- Theorem 9、10（p.32）：策略传递时 ipurge = purge，两个展开定理一致。
- §5.2（p.36）用 U、V、W、X 四域的例子论证 Haigh–Young 的展开定理不对。

**机械化**：Ehdm，附录。

**对我们的意义**：

1. Rushby 的三条展开条件给出了检查本演算的固定格式。每个 fiber 的"视图"（它读的部分）与"改动"（它写的部分）可以逐条规则列出来（第二节表）。
2. Theorem 8 的条件 `alter(u) ∩ observe(v) ≠ ∅ ⊃ u ⇝ v`，就是从演算算出最小策略的办法。算出来的策略不传递，原因是生命周期：一个 fiber 的 target 只读它直接提供者的可见性（`Calculus.target`；`Reach.target_eq`）。
3. RMA 2 要求新值只依赖可观察的部分。我们的 `run a (next γ) s` 读全局计数器 `next`，违反 RMA 2，除非服务满足 token 无关（`HTI`，见 `Dynamic.v`、`ClosureProj.v` 的 Hypothesis）。

### D15a Calzavara、Bugliesi、Crafa、Steffinlongo 2015，Fine-grained Detection of Privilege Escalation Attacks on Browser Extensions（ESOP 2015）

**阅读程度**：§1–§3 全文读过；§4 的 flow logic 只读了 ρ-conservative（Definition 7）与 Theorem 1 的陈述和证明开头；§4 的例子分析读了结论；§5 的实现、§6 只看了结论。

**模型**（§3.1–3.2）：

- 系统 = 内存 µ、处理器 h、实例 i。
- 处理器 `a(x ◁ ρ : ρ').e` 只接受权限至少为 ρ 的发送者，以权限 ρ' 运行。
- (R-Sync) 做双向检查；消息只能是可序列化值（Definition 1），指针不跨边界。
- (JS-SetRef)、(JS-Deref) 要求恰好具有引用上标注的权限："instances with different privileges cannot communicate through the memory."
- `exercise(ρ)` 抽象一次特权 API 调用，(R-Exercise) 要求 ρ ⊑ ρa。

**定义**（§3.3）：

- Definition 2 (Exercise)：存在一条迹含有 `a:ρa ≫ ρ`。
- Definition 3 (Opponent)：ρ-opponent 是处理器与实例的对 (h, i)，各自权限 ⊑ ρ，变量取自不可信集合。
- Definition 4 (Privilege Leak)："A (initial) system s = µ; h; ∅ leaks ρ against ρ′ (with ρ ⋢ ρ′) iff, for any ρ′-opponent (ho, io), the system s′ = µ; h, ho; io exercises at most ρ."

**定理**（§4）："Theorem 1 (Flow Safety). Let s = µ; h; ∅. If E ⊩ s despite ρ, then s leaks SLeak_ρ(E) against ρ." 它是静态分析（flow logic）的可靠性，给出泄露权限的上近似。

**例子**（§1.1、§4）：一个后台页 B 以单一入口按消息标签分派，于是被攻破的内容脚本 C 能提升到 Cookies 权限（"the system leaks B against C"）。把两类消息分到两个信道 b1、b2 以后，只泄露 MemB。作者把它称为 bundling 的危险。

**对我们的意义**：

1. Definition 4 是"在任意对手下，能被行使的特权有上界"，即 Miller 意义的权威上界，而且对手是任意代码。我们对应的陈述是：一组被攻破的插件 O（它们的程序换成任意同声明的程序）能改动的键，不超过某个由组件表算出的集合（第三节 2.3）。
2. bundling 在 Cordis 里的对应：一个键上的服务只有一种操作类型，凡在 `deps` 里声明该键的插件都能做任何操作。要做到"C 只能做 policy 类操作"，要么拆成两个键，要么给键加"别人可用的操作集合"（A 组 `representation.md` 对 A09 的意义第 1 条已经提出）。这是模型扩展。

### D15b Guha、Fredrikson、Livshits、Swamy 2011，Verified Security for Browser Extensions（S&P 2011；MSR-TR-2010-157）

**阅读程度**：下载到的是 MSR 的出版物页面，只有摘要，没有正文；作者 PDF 链接失效（reading-list 已记）。下面只引摘要。

**摘要中的主张**：

- "an empirical survey we conducted shows that many extensions are over-privileged under existing mechanisms"；
- "we develop a logic-based specification language for describing fine-grained access control and data flow policies that govern an extension's privilege over web content"；
- "We formalize the semantics of policies in terms of a safety property on the execution of extensions and we develop a verification methodology that allows us to statically check extensions for safety"。

**对我们的意义**：只能说形状。他们把策略的语义定为执行上的安全性质（单条执行），这与 seL4 完整性、我们的 `value_moves` 同类，不是非干扰。"过度授权"对应组件声明了却从不使用的键，这是检查器一侧的问题，不在本笔记范围内。

---

## 二、本演算里谁读什么、谁写什么

下表按 `Calculus.v` 的规则逐条列出一步读到的状态（observe）和可能改动的状态（alter）。"作用者"是 `ClosureProj.actor` 给出的 fiber。`OInsert` 没有作用者。

| 规则 | 读 | 改 |
|---|---|---|
| `OInsert c` | `conflict`：所有在场 fiber 的组件是否与 c 共同提供某键；`next` | 新 fiber 的记录；`next` |
| `ODispose n`、`OReset n`、`ORestart n` | n 的记录 | n 的记录 |
| `LBegin n` | n 的记录；`target`：n 的 `deps` 上每个键的绑定（pid、拥有者）与拥有者是否 Active | n 的记录 |
| `LStep n`，`POp k a κ` | n 的记录与视图；k 的绑定（若 k 在 `deps`，按视图里的 pid；否则要求拥有者是 n）；`next`（作 token） | k 的服务状态；n 的记录；`next` 与 `oplog` |
| `LStep n`，`PProvide k s` | k 是否已绑定；`next` | k 的绑定（新建，拥有者 n）；`next`、`inilog` |
| `LStep n`，`PSpawn c` | `conflict`；`next` | 新子 fiber；n 的记录；`next` |
| `LStep n`，`PDone` | `target_is`（同 `LBegin`） | n 的记录 |
| `LDivert n`、`LLeave n` | `target_is` | n 的记录 |
| `LUndo n` | `held`/`relied`：**其他已安装 fiber 的视图**；`UOp` 时读 k 的绑定；`USpawn m` 时读子 fiber 是否还在 | 撤销 `UOp` 时改 k 的服务状态；撤销 `UProv` 时删除 k 的绑定；n 的记录 |
| `LRetireChild n` | 子 fiber 记录 | 子 fiber 记录（使其撤除）；n 的记录 |
| `OReact n i` | n 的记录 | 新子 fiber；n 的记录；`next` |

由此得到的事实：

- **写**只落在作用者自己、它的子 fiber、它声明的键（`Declares`：`deps` 或 `provs`）以及计数器和日志上。值的部分已有定理 `Ordering.value_moves`。撤销项只针对声明过的键，是不变式 `Ordering.Decl`（`decl_step`、`decl_reachable`）。操作能解析到的键必是声明过或自己拥有的，是 `Ordering.resolved_declares`。
- **读**比写宽，有三处读到别人的生命周期：`target` 读直接提供者是否 Active；`held` 读依赖者的视图；`conflict` 读共同提供者是否在场。还有一处所有人共享的量 `next`。程序本身看不到名字，续延 κ 只拿到 `Out`。在服务满足 `HTI`（输出与后继状态不依赖 token）时，`next` 对程序不可观察；但它进入状态里的 fiber 名、pid、token。

---

## 三、四个问题

等级用四个值：**已由现有定理蕴含**（含已有具名定理）、**需要具名推论**、**需要扩展模型**、**不适用**。

### 1. 完整性：插件的状态只经它持有或被授予的键改变

**1.1 单步候选陈述。** 对作用者 n 的一步 γ → γ'，定义 `Integ n γ γ'`：

- n 与它的子 fiber 之外，每个 fiber 的记录不变；
- 每个 n 不声明的键 k，绑定（pid、拥有者、状态）不变；
- 计数器只增，日志只在旧计数器之上新增。

orchestrator 的 `OInsert` 另算：只新增一个 fiber。

**等级：需要具名推论。**（已证：`Integrity.v` 的 `key_step`、`fiber_frame`、`integrity_reachable`，见 [INTEGRITY.md](../../properties/INTEGRITY.md)。下面是证之前的分析。）零件都在，但没有一个定理以这个形状出现：

- `Ordering.value_moves`（Ordering.v:734）只讲 pid 不变的绑定的**值**，结论是"不变，或者被一个声明 k 的 fiber 的 `LStep`、`LUndo` 改动"。绑定的新建（`PProvide`，要求 k 在 `provs`）与删除（撤销 `UProv`，删的是自己的 provision）要另加两种情形。
- 别的 fiber 记录不变：`Ordering.fiber_step` 只说留下的 fiber 形状合法（`Same`）；`Ordering.new_fiber` 说新 fiber 取名 `next γ`；`Structured.fail_step_local`、`unload_local`、`retire_local` 是三种规则下的单步局部性。没有一条对所有规则说"作用者以外的记录不变"。
- 对一个封闭集合 U 已有现成的形式：`ClosureProj.frame_step`（ClosureProj.v:1004）。U 外的作用者走一步，U 的投影只发生 `Ext` 变化（计数器变大、日志在旧计数器之上新增）。`LiveLoc.framev_step` 是更弱的版本（`ExtV`，允许值变）。

**1.2 整段执行。** 按 Sewell 的 Lemma 1、2，把 `Integ` 推广到一组作用者 A 的关系 `IntegA`，它自反、传递，于是"一段只由 A 走步的执行满足 `IntegA`"是对执行归纳的一行证明。

**以输入为单位的整段版本已经证过**：`ReachState.state_frame`（ReachState.v:208；后拆成两条，这一合取现为 `ReachState.free_frame`）的第二个合取说，没有任何从波及集出发、经 spawn 可达的组件声明的键（`ReachDecl`），在整段执行中绑定完全不变；含反应的版本是 `ReachStateR.state_frame_react`。所以先前调研报告第 311 行把"权威上界的整段版本"列为待做，只对"以 fiber 为单位"的版本成立；以输入为单位的版本就是 L2。

**1.3 "或被授予"。** 核心演算没有运行期授予：权限是组件表 `prog` 的静态声明，`prog` 在整个执行中不变。

- 动态的保护状态只有两样，都被静态声明约束：绑定的拥有者，以及视图里的 pid。前者要求拥有者提供该键（`Preservation.v` 的 `WF`，`wf_bind`），后者的键都在 `deps` 里（`wf_view_keys`）。
- 所以 Sewell 的 Theorem 2（权限限制）在核心里**已由现有定理蕴含**：`WF` 的保持（`preservation`）加上 `Decl` 的保持（`decl_reachable`），就是"保护状态始终在静态策略之内"。
- 唯一类似"授予"的是 `keys/` 的作用域键：私有名字由祖先提供、沿 spawn 树向下可见，对应 Miller 的 endowment。`keys/theories/Scoped.v` 证明扩展的每一步是核心的一步（`kstep_core`、`kstep_conservative`），所以核心的完整性搬过去不需要新证明。作用域本身的引理（如 `ScopedLexicalRank.rekey_private_use_has_ancestor`）存在，陈述没有逐条核对。

**1.4 证法。** 照 Sewell：每条规则一条"保持 `Integ`"的引理，再用传递性。我们已有的写法是记录式的框架关系（`ClosureProj.Ext`、`LiveLoc.ExtV`、`StateInv` 的 `FR`），直接套用即可。

### 2. 权威上界

**2.1 先分清权限与权威。** 按 Miller 第 8 章：

- **权限**是一个插件能直接做什么。在本演算里就是 `Declares f k`，单步界就是 `value_moves`。先前调研说"权威上界：`value_moves` 已是单步形式"，说的其实是权限上界。
- **权威**是一个插件能**引起**的全部效果，包括经由别人的行为间接引起的。它本质上是反事实的：比较"有它的这些行为"与"没有"的两次执行。所以权威上界是一条双执行性质，与非干扰同一类（第 3 节），只是关心的是写入一侧。

在本演算里，间接的途径有两条：

1. **生命周期。** P 重载、失败、卸载，会使依赖 P 可能提供的键的 fiber 改变 target，进而卸载、撤销它们自己在别的键上的操作。这条途径沿波及集 `Cone` 传播。
2. **数据。** P 在键 k1 上的操作改变 k1 的状态；另一个在 k1 上读、在 k2 上写的插件 B，可以把这个差别带到 k2。这条途径沿"共同声明一个键"的图传播，并且取决于 B 的程序（Miller 的 BA，表 8.1）。

**2.2 以输入为单位：已证。** 对 orchestrator 加在 P 上的一个输入（插入、撤除、强制重启、重置），从落定状态出发：

- 生命周期的波及就是 L1（`Reach.reach_L1`）；
- 状态的波及就是 L2（`ReachState.free_frame`，`ReachDecl`）。

两者合起来是 Miller 意义下"这个输入的拓扑权威界（TA）"，并且已经包括了生命周期途径。失败也一样：`FailAbsent.fail_two` 说两个终态的差别限于失败 fiber 的波及集。**等级：已由现有定理蕴含（具名定理已有）。**

这里数据途径不会把波及范围扩大。L1 的证明用到 target 不读绑定的值（LOCALITY.md 3.3 节），所以波及集内 fiber 重新加载时做的操作不会让波及集外的 fiber 走步；波及集外的 fiber 一步不走，也就读不到这些操作的结果。L2 的 `ReachDecl` 把波及集内 fiber 可能写的键都算进去了。

**2.3 以插件程序为单位（对手模型）：需要具名推论。** Calzavara 的 Definition 4 问的是：把一组插件 O 的代码换成任意代码（声明不变），别的地方最多会被影响到哪里。候选陈述：

> 设 U 满足 `ClosureProj` 的封闭条件（`Hdep`、`Hcop`、`Hkid`、`Hfoot`），两张组件表在 U 上逐行相等，在 U 外任意。同一串输入在两张表上的两次执行，若终态中 U 的 fiber 都落定、没有失败，则两个终态在 U 上 `AgreeL`。

O 的权威上界就是"所有不含 O 的封闭集合之并"的补集。

现状：`ClosureProj.closure_state`（ClosureProj.v:1482）只对**一张**表陈述。但它的证明把两次执行都投影到 `progU`，而 `progU c = if ub c then prog c else dummy` 只依赖表在 U 上的行，投影 `proj` 根本不读表。所以跨两张表的版本应当是现有证明的直接重排：对每张表各用一次 `jinv_run`，再在同一个 `progU` 上用 `final_agree`。这是**推测**，没有试证。

封闭条件里的 `Hfoot`（凡在 U 提供的键上可能做操作的组件都在 U 中）正是数据途径的界。它比"依赖闭包"大，这正是 LOCALITY.md 第 6 节观察到"依赖闭包上的无干扰不成立"的原因。

**2.4 防御一致性：需要扩展模型。** Miller §5.6 要求对行为良好的客户，服务不会因别的客户而出错。在本演算里，一个依赖者在 k 上的任何操作都会改变 k 的服务状态，其余依赖者读到的就是改过的状态。所以提供者（准确地说是 k 上的服务）对它的客户至多是 Miller 的"合作正确"。

- 防御性只能来自服务本身：服务的每个操作都保持服务的不变式。这是对服务的要求（与 `WellBehaved` 同一层），演算帮不上忙。
- 演算能做的是限制谁能做哪些操作：给每个键加"别人可用的操作集合 A_k"（Devriese 的公开转移，A 组 `representation.md`），或者区分只读依赖与可写依赖。这两样都是模型扩展。（前者已做成组件表上的条件，不改规则：`KeyPolicy.v`，见 [INTEGRITY.md](../../properties/INTEGRITY.md) 第 3 节。）Calzavara 的 bundling 例子是它的动机。

现有的 `recovery_exact`（`Recovery.v`）给的是另一件事：坏客户卸载以后，它的效果被精确撤掉，相当于 caretaker 的撤销，不是防御一致性。

**2.5 BA 一级（考虑中间插件的程序）。** 要知道 B 会不会把 k1 的差别带到 k2，需要分析 B 的程序，这是 Calzavara 那样的程序分析。**不适用**于演算层的定理，留给检查器。

### 3. 机密性（非干扰）：一个插件能观察到的，只取决于它闭包里的键

**3.1 "闭包"必须取对。** 若"闭包"取依赖闭包（提供者的传递闭包），陈述不成立：同一个键的另一个依赖者在 k 上的写操作，会改变 P 读到的值，而那个依赖者不在 P 的依赖闭包里。LOCALITY.md 第 6 节说的就是这一点。

按 Rushby Theorem 8 由第二节的表算出的最小策略是 `u ⇝ v ⇔ alter(u) ∩ observe(v) ≠ ∅`，它包含以下几种：

- 共同声明一个键的 fiber 互相干扰（数据，双向）；
- 提供者 ⇝ 依赖者（`target` 读可见性）；
- 依赖者 ⇝ 提供者（`held` 读依赖者视图，只影响撤销能否推进，是时序信道；也就是 Murray sscc 那一类）；
- 共同提供者互相干扰（`conflict`）；
- 父子互相干扰（spawn、`USpawn` 等待、`LRetireChild`）；
- 若计数器 `next` 算作可观察，则所有 fiber 互相干扰。

P 的"源闭包"是这个关系的逆向传递闭包。`ClosureProj` 的封闭条件正好是它去掉时序信道以后的样子：

- `Hdep` 是提供者；
- `Hcop` 是共同提供者；
- `Hkid` 是父子双向；
- `Hfoot` 是在 U 的键上写的人。

只读 U 的键而不做操作的外部依赖者不必进 U，因为它们只经 `held` 推迟 U 的卸载，而终态不看时序。

**3.2 终态、终止不敏感的形式：已由现有定理蕴含。** `ClosureProj.closure_state` 及含反应的 `closure_stateR`、`closure_quiet` 说：对满足封闭条件的 U，两次输入相同的执行，只要 U 在终态落定、没有失败，终态在 U 上一致，U 外什么都不假设。

这就是以 U 为"低"、U 外为"高"的非干扰，形状上是 Murray 的 nonleakage 只取终态：

- 比较的是同一串输入下高部分行为不同的两次执行（调度不同、外部插件失败与否不同）；
- 结论只讲终态；
- 前提要求终态落定，因此终止不敏感。

2.3 节的跨表推论会把"高部分行为不同"扩大到"高部分程序不同"。所以先前调研报告说"机密性是空白"不准确。缺的是**过程中**的观察（每一步输出给 U 的 `Out`）与 purge 形式，不是所有形式都缺。

**3.3 过程中的形式：需要具名定理，基础设施基本已有。** 两种陈述可选。

(a) **Goguen–Meseguer/Rushby 的 purge 形式。** 对满足封闭条件的 U 与任意标签序列 α：

> proj(run(init, α)) ≈ run_{progU}(init, purge(α, U))

purge 删去作用者不在 U 中的标签，U 外的 `OInsert` 按 `ClosureProj.tr` 改写以保持编号。

- 展开条件已经齐了。`ClosureProj.sim_step`（ClosureProj.v:742）是 step consistency 的强形式：U 的作用者走一步，等于 `progU` 在投影上走同一步，即一步只读投影。`frame_step` 是 local respect：U 外的作用者走一步，投影只发生 `Ext`。两者都只依赖封闭条件和 `WF`、`Prov`、`Inv2`、`Decl`，不需要服务的任何假设。
- 障碍在 ≈ 上。`Ext` 允许计数器变大：在原执行里，U 外的步把计数器推高，此后 U 新取的 fiber 名、pid、token 都和 purge 后的执行错开。所以 ≈ 必须容许一个名字的部分双射 β，并且要求服务满足 `HTI`，否则 token 会经输出泄露 U 外的步数。这与 P1 的 S0 期要做的改名设施（A 组 `README.md` 1.2、1.4 节）是同一件事。**等级：需要具名定理，依赖 P1-S0 的 β。**

(b) **Murray 的 nonleakage 形式，把计数器当公开量。** Murray 允许所有分区知道"发生了多少步"，因为调度是公开的。我们可以同样把 `next` 归入一个公开的部分，陈述"两个在 U 的投影上相同（计数器也相同）的可达状态，经过同一串标签以后，投影仍相同"。

- 这个形式不需要 β。证明是 `sim_step` 加上"`step` 在 `progU` 上是函数"。
- 难点在 U 外的步：同一个标签在两边可能一边可用、一边不可用（`step` 返回 `option`），于是计数器分叉。要么像 Rushby 那样把系统改成全函数（不可用的标签当作空步），要么把计数器也纳入要求相同的部分，只对两边都可用的标签序列陈述。**等级：需要具名定理**，工作量推测中等。

**3.4 哪些观察在任何形式下都不在保证之内。** 这些都是演算的固有信道，应当在陈述里明说，而不是当作缺陷：

- **依赖者 → 提供者（时序）。** 提供者能否撤回 provision 取决于有没有依赖者还解析它（`withdraw_waits`、`withdraw_blocked`）。这就是 Murray 用 sscc 堵上的那条信道。Cordis 的接口是动态的，堵不上。
- **共同提供者（存在性）。** 插入、spawn 时的 `conflict` 检查读所有在场 fiber。U 由 `Hcop` 把共同提供者包进来，所以在 3.2 的陈述里它不出现。
- **计数器。** 在 `HTI` 不成立的服务上（例如 `EventBus` 把 token 存进状态），U 外的步数可以经状态进入 U 的观察。

### 4. 不传递策略：依赖图作为信道控制策略

**4.1 为什么本演算的策略天然不传递。** 生命周期的影响沿依赖边一层一层传，每一层都要经过中间 fiber 自己的一步：

- 一个 fiber 的 target 只读它 `deps` 上键的可见性，也就是直接提供者是否 Active、pid 是否不变（`Calculus.target`；`Reach.target_eq`，Reach.v:111）；
- 它只在 target 变了时才 divert 或 leave（`Ordering.divert_only_when_changed`、`leave_only_when_changed`）；
- 一个提供者的可见性只在它自己走生命周期步时改变。

所以 A ⇝ B ⇝ C 而 A 不直接提供给 C 时，A 的任何动作要影响 C，中间必须有 B 的动作。这正是 Rushby 图 3.1 的 assured pipeline。数据途径也一样：A 写 k1，C 不声明 k1，则 C 要看到差别，必须有一个同时声明 k1 与 C 的某个键的 B 先读后写。

**4.2 候选陈述。**

(a) **完整的 Rushby 形式**（Theorem 7）：

> view_v(run(init, α)) ≈ view_v(run(init, ipurge(α, v)))

域取 fiber，⇝ 取 3.1 节由读写表算出的关系。这需要：

- 把 `step` 改成全函数或改写 ipurge 以保持可用性；
- 名字稳定（同 3.3(a)）；
- 一条"一步只读作用者的视图"的引理（弱步一致）。

现有的 `sim_step` 只是封闭集合上的特例，没有对任意 fiber 视图的版本。**等级：需要扩展模型（全函数化）加新定理**，成本高，收益主要是叙事。

(b) **中介引理**，单执行、便宜。在任何执行中，若 fiber c 离开（`LLeave`/`LDivert`），那么在此之前 c 的某个直接提供者改变了可见性（离开、被移除或 pid 换了），或者 c 被撤除。在落定起点加一个输入的情形，可以推到"c 第一次走步之前，c 与输入之间的依赖链上每一层都已走过步"。

零件是 `leave_only_when_changed`、`divert_only_when_changed`、`target_eq` 与 L1 的不变式 `RInv`。**等级：需要具名推论。**

L5（`ReachTight.v`）已经说明波及集中原本 Active 的 fiber 在强制重启下都至少走一步。所以中介引理加 L5 正好说出 Rushby 意义的"只经中间者，且中间者确实会动"。

**4.3 不应当做的。** 不要把依赖图直接当作 Goguen–Meseguer Definition 4 的不传递 ⇝ 去配 purge。Rushby 第 3 章证明这样陈述的不传递策略没有意义：它要求 C 完全看不到 A，而 C 当然会看到 A 重载的后果。要么用传递闭包配 purge（3.2、3.3(a) 已经是这样：封闭集合 U 就是 sources 封闭），要么用 ipurge。

**4.4 证法对照。** Rushby 的三条展开条件与我们现有的证明结构一一对应：

| Rushby | 我们 |
|---|---|
| view-partition ~u | 投影 `ClosureProj.proj`（对集合）；`Reach.KeyAgree` 加记录相等（对单个 fiber） |
| output consistency | 程序只看 `Out`；`Out` 只依赖 k 的状态，不依赖 token（`HTI`） |
| step consistency / 弱步一致 | `ClosureProj.sim_step`（一步只读投影） |
| local respect | `ClosureProj.frame_step`、`LiveLoc.framev_step`、`Reach.input_frame`、`Structured.*_local` |
| 对 α 归纳（式 2.1、Lemma 5） | `ClosureProj.jinv_run`、`Reach.reach_run`、`ReachState.sinv_run` 的不变式归纳 |
| RMA 3（改动要有 alter 权限） | `Ordering.value_moves`、`Decl` |

区别有一处：Rushby 的系统是全函数、单一初态、标签不带名字；我们的标签用全局计数器出的名字指代 fiber，这是所有 purge 形式都要先处理的问题。

---

## 四、术语冲突："non-interference" 在这里有几种意思

本仓库与相关文献里至少有五种用法，对外必须注明取哪一种：

1. **安全意义的非干扰**（Goguen–Meseguer、Rushby、Murray）。比较**两次执行**：删去或改变高部分的动作，低部分**看到的**不变。它是超性质，讲观察（机密性）；以完整性为目标时讲"可信的输出不受不可信输入影响"。本笔记第三节 3、4 用的是这一义。我们的 `closure_state` 属于这一义的终态形式。
2. **完整性、框架性质**（Sewell、`value_moves`、`frame_step`、LOCALITY 的 L1/L2）。讲**一次执行**：作用者只改它有权改的部分，或者一个输入只牵动波及集。这是安全性质（单迹），不讲谁学到了什么。它是非干扰证明的零件（Murray Case 2.b、Rushby 的 local respect），本身不是非干扰。LOCALITY.md 称它们为"波及范围"，没有用"非干扰"，这是对的，应保持。

   有一点要说明：L1/L2 从**落定**状态出发，而落定状态上没有生命周期规则可用。所以"波及集外与输入前相同"恰好也等于"波及集外与没有这个输入的执行相同"。在这个特例下，L1/L2 同时是一条 purge 形式的完整性非干扰。离开落定起点，这个等同不成立。
3. **独立、可交换**。`Service.v` 的 `RevertIndep`、`Commute`，`Recovery.v` 的 `CoPair`（"可能相遇"），`Independence.v`，以及 DPJ 一类"并行部分无干扰"。讲两个操作的次序无关，服务于合流。它与 Owicki–Gries 的 interference freedom、rely-guarantee 的"干扰"是一类，与安全意义无关。
4. **共存**。先前调研里 Nix 的 non-interference 指多版本同时存在、互不影响。我们每键一绑定，这一义在核心里不成立，也不是目标。
5. **Rushby 的 "locally respects"** 与我们的"局部"（LOCALITY 的波及范围）字面相近。前者是非干扰展开条件之一，即"不被允许干扰 u 的动作不改变 u 的视图"，在意义上对应我们的框架引理，而不是 LOCALITY 的 L1–L5 整体。

**建议的用词：**

- "非干扰"只用于第 1 义，并标明形式（purge、ipurge、nonleakage、终态）；
- 第 2 义称"完整性"（以作用者为单位）或"波及范围"（以输入为单位）；
- 第 3 义称"可交换"或"撤销独立"，不要称"互不干扰"；
- LOCALITY.md 第 6 节的"插件之间观察上的无干扰"属于第 1 义，那里的否定结论只针对依赖闭包。对 `Hfoot` 封闭的集合，终态形式已经由 `closure_state` 给出。这一句可以在 LOCALITY.md 里补注。

---

## 五、对先前调研报告的更正

先前调研报告指 `docs/research/literature-properties.md`，下文称"报告"。

1. **报告第 21、139、311 行"权威上界"。** `value_moves` 是**权限**上界的单步形式，不是 Miller 意义的权威上界。以输入为单位的整段权威（拓扑界）已经由 L1、L2（`reach_L1`、`state_frame`（后拆为 `owner_frame`、`free_frame`）、`state_frame_react`）与 `fail_two` 证明。缺的是以 fiber 为单位、对一组作用者的整段完整性关系（具名推论，1.1–1.2 节），以及跨两张表的对手版本（2.3 节）。
2. **报告第 146、260、330 行"机密性是空白"。** 不准确。终态、终止不敏感的非干扰对 `Hfoot` 封闭的集合已经成立（`closure_state`、`closure_stateR`）。缺的是过程中的观察与 purge 形式（3.3 节）。
3. **报告第 143 行"防御一致性：缺失"。** 结论对，原因要补：它不是演算层可以补的定理，取决于服务。演算层能做的只是限制每个键对外开放的操作（模型扩展，2.4 节）。
4. **报告第 260 行"恢复精确也可以读成时间上的非干扰，与 Goguen–Meseguer 的 purge 同构"。** 方向对，但要注意 purge 删的是标签，而恢复精确撤销的是一个 fiber 的全部效果，并且要求 `Revertible`。两者在"删去 n 的全部动作，其余所见不变"这一点上同形，名字与可用性的问题同 3.3(a)。

---

## 六、建议次序

| # | 项 | 等级 | 估计 |
|---|---|---|---|
| 1 | 单步完整性 `Integ` 与整段 `IntegA`（1.1–1.2 节） | 具名推论，**已证**（`Integrity.v`） | 小：`value_moves` 加 `PProvide`、`UProv` 两种情形，传递性一行 |
| 2 | 跨两张表的 `closure_state`（2.3 节），即对手模型下的权威上界与终态非干扰 | 具名推论 | 小到中（**推测**）：`progU` 只依赖 U 上的行 |
| 3 | 生命周期中介引理（4.2(b)） | 具名推论 | 小到中 |
| 4 | 过程中的 nonleakage，计数器公开（3.3(b)） | 新定理 | 中：`sim_step` 已是核心一步 |
| 5 | purge 形式（3.3(a)） | 新定理，依赖 P1-S0 的 β | 随 S0 |
| 6 | 完整的 ipurge 形式（4.2(a)） | 模型扩展加新定理 | 大，收益主要是叙事 |
| 7 | 键上的操作集合 A_k、只读依赖（2.4 节） | 操作集合**已做**，不改规则（`KeyPolicy.v`）；只读依赖没有单独做，可写成只开放读操作的策略 | — |

第 1–3 项都是把已证的东西换成安全文献的说法，适合放进论文里"与安全性质的关系"一节。第 4 项是唯一一条在内容上超出现有定理、又不需要扩模型的新结果。
