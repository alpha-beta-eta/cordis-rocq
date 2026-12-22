# 全抽象、鲁棒性质保持与更新正确性：A05–A08 精读笔记

状态截至 2026-12-13。两个问题：

- (a) 可替换性的"另一半"，以及好插件面对坏插件时的鲁棒性（全抽象 / 鲁棒性质保持）；
- (b) "一次更新是正确的"指什么（Hayden 等的客户可见规格），它与 P1（可替换性）、P4（重载保留状态）的关系。

对照的本仓库文件：`theories/Subst.v`、`docs/properties/PROPERTIES.md`（P1 含 1.7 节，P4）、`docs/properties/LOCALITY.md` 第 4 节（C-loc 等）、`theories/Summary.v`、`theories/ClosureProj.v`（`progU`、`sim_step`、`frame_step`）、`theories/Calculus.v`（`ORestart`）、`theories/Dynamic.v`（`Input`、`static_assembly`）、`theories/Observe.v`（`Indist`、`Admissible`、`bus_no_commute`）。

## 0. 阅读范围

| 编号 | 文献 | 读法 |
|---|---|---|
| A05 | Abadi, *Protection in Programming-Language Translations*, SRC RR-154 (1998)，ICALP 1998 版的技术报告 | **全读**（正文 §1–§4 与参考文献） |
| A06 | Patrignani, Ahmed, Clarke, *Formal Approaches to Secure Compilation: A Survey of Fully Abstract Compilation and Related Work*, ACM CSUR 2019（读的 PDF 页眉写 2018 年 1 月, Vol. 1 No. 1, 46 页） | **精读**：§3.1（定义 3.1–3.3）与 §3.1.1；§4 全节（4.1–4.3，定义 4.1–4.9，Property 1）；§6；附录 B（证明技术）。**略读**：§5 只按关键词定位了几段（如 §5.2.2 中 Devriese 等的 Coq 机械化）；附录 A 只看了定义清单；§1–§2 没有读 |
| A07 | Abate, Blanco, Garg, Hriţcu, Patrignani, Thibault, *Journey Beyond Full Abstraction*, CSF 2019（读的是带附录的 70 页全文版） | **精读**正文 §1–§8（第 1–15 页）。**略读**附录：C（各判据与 Coq 文件名的对应）、D.1、E 开头、F 的定理列表、G 的开头与 G.4 的定义；附录 B 与 E、G 中的证明没有读 |
| A08 | Hayden, Magill, Hicks, Foster, Foster, *Specifying and Verifying the Correctness of Dynamic Software Updates*, UMD CS-TR-4997（VSTTE 2012 的扩展版） | **全读**（正文 §1–§6，附录 A、B，附录 C 读到 PDF 末页的 Lemma 10） |

下文引用的节号、定义号、定理号都是原文里出现过的；原文没有编号的段落按它的小标题称呼。

## 1. A05 Abadi 1998：全抽象作为保护的判据

### 1.1 定义（§1，小标题 "Full abstraction, revisited"）

> "We say that two expressions are equivalent in a given language if they yield the same observable results in all contexts of the language. A translation from a language L1 to a language L2 is equationally fully abstract if (1) it maps equivalent L1 expressions to equivalent L2 expressions, and (2) conversely, it maps nonequivalent L1 expressions to nonequivalent L2 expressions"

关键解读：把上下文看成攻击者，那么条件 (1) 意味着"the translation does not introduce information leaks"；等式也能表达一部分完整性性质，所以 (1) 也保住这部分完整性。全文因此"focus on it; we mostly ignore condition (2)"，只说 (2) 可以排除平凡的翻译。同一段还提到逻辑全抽象（保持表达式的逻辑性质，引 Longley–Plotkin），本文不区分两者。

另一句值得记下的限定：源程序本身可能写得愚蠢、无能乃至恶意，"full abstraction is clearly not sufficient for security; however, ... it is often relevant"。

§1 开头用"显示任意但固定字符串"的规格给出动机：普通的精化（refinement）不保持安全性质，实现选了用户密码作为那个字符串，功能上正确，但 I(P) 与 I(P′) 可区分而 S(P) 与 S(P′) 不可区分，于是这个映射不全抽象。

### 1.2 例子

- **§2.1–§2.2，Java 到 JVML。** 字节码校验器限制了 JVML 上下文，使它们接近 Java 上下文："As the set of JVML contexts decreases, the set of equivalences satisfied by JVML programs increases"，作者甚至说可以把全抽象看作字节码校验的目标。§2.2 的反例：内部类被展平时编译器加上包内可见的访问器 `get x`，于是 JVML 上下文能读到 Java 上下文读不到的私有字段，全抽象失败。
- **§3.1–§3.2，π 演算到 spi 演算。** 私有信道实现为公共信道上的加密通信。§3.2 列出的"全抽象障碍"都是熟悉的攻击：流量模式泄露、平凡的拒绝服务、重放、消息相等性泄露、缺乏前向保密。对拒绝服务的一句处理值得注意："such attacks can sometimes be ignored by focusing on process equivalences that capture only safety properties, and not liveness properties."
- **§4（"Full Abstraction in Context"）。** 作者承认"we still have only a limited understanding of how to specify and prove that a translation preserves particular security properties"，建议先从信息流这类特例入手。这正是 A07 后来做的事。

### 1.3 前提与机械化

全文自称"rather informal and partly tutorial; its contributions are a perspective on some security problems and some examples, not new theorems"。没有定理，没有机械化。

## 2. A06 Patrignani、Ahmed、Clarke 综述

### 2.1 上下文等价（§3.1）

- 定义 3.1（Context）：带洞的程序 C，填入组件 P 得到完整程序 C[P]。
- 定义 3.2（Divergence）：P 执行无界多步，记 P⇑。
- 定义 3.3（Contextual equivalence）："P1 ≃ctx P2 ≜ ∀C. C[P1]⇑ ⟺ C[P2]⇑"。严格终止的语言把"同发散"换成"都终止并给出相同的基类型值"。

§3.1.1 指出两点局限：侧信道（计时等）不能用上下文等价表达；所有表述都去不掉对上下文的全称量词，证明困难。于是常换用 trace 语义、弱互模拟、applicative bisimilarity、逻辑关系，"but only if they are proved to be as precise as contextual equivalence"。给定等价 ≈，**correct**（不区分 ≃ctx 等价的程序）且 **complete**（≃ctx 等价的程序在 ≈ 下仍等价）时才能代替 ≃ctx；脚注 3 说这时 ≈ 本身被称为 fully abstract。我们下面第 7 节的问题 2 用的就是这一组概念。

### 2.2 三类编译器性质（§4）

- 定义 4.1（Compiler）：从源组件到目标组件的函数 ⟦·⟧。定义 4.2（Modular compiler）：先链接再编译等于分别编译再链接。
- §4.1 保类型编译；§4.1.1 保安全类型编译。要点：保类型不等于保安全，例如把私有字段编进无类型语言，类型保住了，私有性丢了。
- §4.2 保语义编译。定义 4.3（Compiler correctness）只针对完整程序：Behav(P) = Behav(⟦P⟧)；源语言非确定时把 = 换成 ⊇。§4.2.2 讲组合式正确性：各家对"可以和什么链接"的约定不同，相当于不同的攻击者模型。Property 1 是这些表述都应推出的推论："∀P1, P2. P1 ≃ctx P2 ⇐ ⟦P1⟧ w≃ctx ⟦P2⟧"，其中定义 4.4 的 well-behaved 上下文等价只量化那些"行为像某个源上下文"的目标上下文。
- §4.3.1，定义 4.5（Fully abstract compilation）："∀P1, P2 ∈ S. P1 ≃ctx P2 ⟺ ⟦P1⟧ ≃ctx ⟦P2⟧"。随后拆成两半：
  - **Preservation**（⇒）：源等价推出目标等价，与安全相关；
  - **Reflection**（⇐）："usually follows as a consequence of compiler correctness"。
  综述还指出：（组合式）编译正确性与全抽象互不蕴含；源语言有反射时上下文等价退化为 α 等价，全抽象就没有安全意义了。
- 定义 4.6、4.7（Modular full-abstraction）；定义 4.8（Secure compartmentalizing compilation, SCC）。SCC 的形状值得记：把程序划分为未受损组件 CS 与受损组件 BS；如果目标层能区分 ⟦CS⟧+⟦BS⟧ 与 ⟦DS⟧+⟦BS⟧，那么存在满足接口 BI 的源组件 AS，使 CS+AS 与 DS+AS 在源层可区分。它是 preservation 的逆否形式，再固定了"谁可能变坏"的划分。
- §4.3.2：保持非干涉（Bowman–Ahmed）；定义 4.9（TPC，trace-preserving compilation，Patrignani–Garg）。TPC 保持超安全性质（hypersafety）。

### 2.3 证明技术（附录 B）

难的是 preservation 方向。把它写成逆否形式："⟦P1⟧ ≄ctx ⟦P2⟧ ⇒ P1 ≄ctx P2"，即对每个能区分两个编译结果的目标上下文，**反向翻译**出一个能区分源程序的源上下文（附录 B.1）。两大类：

- B.2 部分求值：B.2.1 类型导向（只适用于纯函数、可正规化的语言）；B.2.2 基于 trace：取两条 trace 的公共前缀，构造先重放前缀中所有 ?-动作、再对不同的 !-动作做出不同反应的源上下文。
- B.3 嵌入：B.3.1 精确嵌入（源与目标同一语言，用 wrapper）；B.3.2 过近似嵌入（New 等，用通用类型 Univ 与 embed/proj 回缩）；B.3.3 欠近似嵌入（Devriese 等，按步数近似，n 步内精确）。

### 2.4 机械化状况

综述本身没有机械化。它在 §5.2.2 说 Devriese 等的 STLC 到无类型 λ 演算的结果"was then mechanised, making it the first full abstraction result to be fully mechanised in Coq [36]"。§6 的开放问题里提到：还没有以并发无类型汇编为目标的安全编译器。

## 3. A07 Abate 等 2019：鲁棒性质保持的层级

### 3.1 设置（§2.1）

编译链包括源、目标语言，各自有部分程序 P、上下文 C、链接 C[P]、产生 trace 的语义 C[P] ⇝ t，以及编译器 P↓。脚注 1："for simplicity we assume that any partial program can be linked with any context, irrespective of their interfaces"，附录 G 用可链接谓词 ⋈ 补上接口。脚注 2：假设源与目标的 trace 完全相同（CompCert 也这样）。

**鲁棒满足（robust satisfaction）**：P 与任意（敌对）上下文链接后都满足性质 π。**鲁棒保持**：源中鲁棒满足的性质，编译后在目标中仍鲁棒满足。

### 3.2 判据与无性质刻画（逐字抄自正文）

各判据都有一个"property-free"的等价刻画，作者用它指明证明里反向翻译出的源上下文 CS 可以依赖哪些信息。

| 判据（节） | 定义 | 无性质刻画 | CS 可依赖 |
|---|---|---|---|
| RTP（§2.1） | ∀π ∈ 2^Trace. ∀P. (∀CS t. CS[P] ⇝ t ⇒ t ∈ π) ⇒ (∀CT t. CT[P↓] ⇝ t ⇒ t ∈ π) | RTC：∀P. ∀CT. ∀t. CT[P↓] ⇝ t ⇒ ∃CS. CS[P] ⇝ t | P、CT、一条 t |
| RSP（§2.2） | 同上，π 限于 Safety | RSC：∀P. ∀CT. ∀m. CT[P↓] ⇝ m ⇒ ∃CS. CS[P] ⇝ m（m 为有限前缀） | P、CT、一个有限前缀 |
| RHP（§3.1） | ∀H ∈ 2^(2^Trace). ∀P. (∀CS. Behav(CS[P]) ∈ H) ⇒ (∀CT. Behav(CT[P↓]) ∈ H) | RHC：∀P. ∀CT. ∃CS. ∀t. CT[P↓] ⇝ t ⟺ CS[P] ⇝ t | P、CT（对所有 t 用同一个 CS，且双向） |
| RSCHP（§3.2） | RHP 限于子集封闭的超性质 | RSCHC：∀P. ∀CT. ∃CS. ∀t. CT[P↓] ⇝ t ⇒ CS[P] ⇝ t | 同 RHC，但只要单向 |
| RHSP（§3.3） | RHP 限于 Hypersafety | RHSC：∀P. ∀CT. ∀o ∈ Obs. o ≤ Behav(CT[P↓]) ⇒ ∃CS. o ≤ Behav(CS[P]) | P、CT、一个有限观察 o |
| R2rHP（§4.1） | ∀R ∈ 2^(Behavs²). ∀P1 P2. (∀CS. (Behav(CS[P1]), Behav(CS[P2])) ∈ R) ⇒ (∀CT. (Behav(CT[P1↓]), Behav(CT[P2↓])) ∈ R) | R2rHC：∀P1 P2 CT. ∃CS. Behav(CT[P1↓]) = Behav(CS[P1]) ∧ Behav(CT[P2↓]) = Behav(CS[P2]) | P1、P2、CT |
| RrHP（§4.1，最强） | 任意元数的关系 | RrHC：∀CT. ∃CS. ∀P. Behav(CT[P↓]) = Behav(CS[P]) | 只有 CT |
| R2rTP（§4.2） | 关系作用在两条 trace 上 | R2rTC：∀P1 P2 CT t1 t2. (CT[P1↓] ⇝ t1 ∧ CT[P2↓] ⇝ t2) ⇒ ∃CS. (CS[P1] ⇝ t1 ∧ CS[P2] ⇝ t2) | |
| R2rSP（§4.3） | 2 元关系安全 | R2rSC：同 R2rTC，t 换成有限前缀 m | |

§4.1 的总结："In RTC, the source context CS may depend on the target context CT, the source program P and a given trace t. In RHC, CS may depend only on CT and P. In RrHC, CS may depend only on CT."

与编译正确性的关系（§2.1）：RTC 形似向后模拟 TC："∀W. ∀t. W↓ ⇝ t ⇒ W ⇝ t"，它等价于保持完整程序的所有 trace 性质（TP）。组合式的版本：SCC（"∀P. ∀CS. ∀t. CS↓[P↓] ⇝ t ⇒ CS[P] ⇝ t"）与 CCC（目标上下文 CT 与某个 CS 相关时）。RTP 与 SCC、CCC 互不可比：RTP 允许任意目标上下文，但源层推理必须对任意源上下文成立；SCC、CCC 可以对一个已知的源上下文推理。

§2.2 有一段对我们很要紧：敌对上下文本身可以发出"坏事件"，鲁棒安全怎么可能成立？两种办法：一是源语义禁止上下文产生（坏）事件，编译链对上下文做沙箱；二是在 trace 里记下每个事件的来源，只要求"上下文的事件永远不算坏"的安全性质。后者的全局保证弱一些："one cannot enforce that the whole program never makes a dangerous system call, but only that the partial program cannot be tricked by the context into making it."

### 3.3 定理

- 定理 2.1：RTP ⇒ RSP，但 RSP ⇏ RTP。
- 定理 3.1：RTP ⇏ RTINIP；定理 3.2：∀K. RKHSP ⇏ R(K+1)HSP。
- §3.5：鲁棒超活性保持与 RHP 等价，所以图中没有单列。
- 定理 4.1：RHP ⇏ R2rSP。反例是目标上下文能读取程序代码。结论："To robustly preserve any subclass of relational (hyper)properties, compilation must ensure that target contexts cannot learn anything about the syntactic program they interact with beyond what source contexts can also learn."
- 定理 4.2：源语言有完全反射时，RHP ⇒ RKrHP，RSCHP ⇒ RKrTP，R2HSP ⇒ RFrSP。定理 4.3：源语言的上下文有内部非确定选择 ⊕ 时，RTP ⇒ RKrTP，RSCHP ⇒ RFrSCHP，RSP ⇒ RFrSP。
- §5：全抽象中与安全相关的方向是 OEP："∀P1 P2. P1 ≈ P2 ⇒ P1↓ ≈ P2↓"。确定性的设定下 OEP 与 RTEP（鲁棒保持 trace 等价）一致。定理 5.1：源语言确定、目标语言确定且输入全（input total）时，R2rXP ⇒ RTEP。定理 5.2：存在两个确定语言间的编译器，满足 RTEP、TP、SCC、CCC，却不满足 RSP。也就是说，**全抽象加编译正确性，推不出最弱的鲁棒安全保持**：编译后的代码只要对"不像任何源上下文"的输入做坏事，就不破坏等价。

图 1 的三个区域对应三种保护要求：trace 性质只要沙箱上下文、保护程序内部不变式（数据完整性）；超性质另要数据保密；关系超性质还要代码保密。

### 3.4 证明技术（§6）

- §6.3：用"universal embedding"（New 等）证一个小型有类型到无类型翻译的 RrHP，反向翻译把目标上下文整个嵌进源语言，配一个带反向翻译类型的逻辑关系。
- §6.4：用基于 trace 的反向翻译证 RFrXP：只需从一组有限执行前缀造出源上下文，把 call/return 的树翻成嵌套条件。作者说这种技术"only depends on the context-program interaction ... while ignoring all other language details"。

### 3.5 机械化

§1 结尾："Many of the theorems formally or informally mentioned in the paper were also mechanized in the Coq proof assistant ... around 4400 lines of code"，仓库 `secure-compilation/exploring-robust-property-preservation`。附录 C 逐条给出文件名：判据与无性质刻画的等价在 `Criteria.v`（如 `RTC_RTP`、`RHC_RHP`、`RrHC_RrHP'`），RTEP 相关在 `Robustdef.v`、`R2rTP_RTEP.v`、`R2rXP_RTEP.v`，E.1 的分离例子在 `Separation.v`，F 的坍缩在 `FullReflection.v`、`InternalNondet.v`。§6 那个具体编译链的证明在附录 G 是纸面证明（我只略读了 G，没看到 Coq 文件的引用）。

另：§7 提到 Abate 等 CCS 2018 的 *When good components go bad: Formally secure compilation despite dynamic compromise*（参考文献 [5]），用 RSP 的一个变体保护互不信任、可能动态被攻破的组件。这与我们"好插件面对坏插件"最接近，**本轮没有读**，建议列入待读。

## 4. A08 Hayden 等：更新正确性

### 4.1 对已有正确性概念的批评（§2.1）

- Kramer–Magee：更新正确 = 观察等价。Bloom–Day 指出这太严，更新本来就要修 bug、加功能。
- Gupta 等的可达性（reachability）：更新后程序最终到达新程序的某个可达状态。既太松又太严。vsftpd 1.1.2 加了每主机连接数上限：保留超限的旧连接就永远到不了新程序的可达状态；反过来，断开所有连接的更新却满足可达性——"if we were willing to drop existing connections we could just restart the server!"
- 结论：不追求通用的正确性定义，让程序员写一组性质，表达更新应给活跃客户提供的连续性。

### 4.2 客户导向规格（CO-spec，§2.2，附录 A）

CO-spec 像一个客户程序：开连接、发消息、断言收到的输出正确；其中的键、值、交错的任意操作留成非确定（`?`）。验证时把服务器的 main 换成 CO-spec，直接调用 `get`、`set` 等服务函数（绕开主循环与网络代码）。四类：

- **向后兼容（backward-compatible）**："describe behaviors that are unaffected by an update"。图 1(b)：`set(k, v_in)`，任意多次与 k 无关的操作，再 `get(k)` 必须得到 v_in，不论中途何时更新。附录 A.1：对新旧两版**各自**成立的 CO-spec 可以直接拿来检查更新后的执行。
- **更新后（post-update）**：只描述新版本的行为，用 `assume(is_updated)` 保证检查时已经更新。附录 A.2 给出机械变换 P⟦φ⟧：先任意调用旧版函数（`assume(running p0)`），再 `assume(running p1)`，再运行新版规格 φ。限制："only CO-specs that assume the server could be in an arbitrary initial state are suitable for the post-update transformation"，例如断言"存储一开始是空的"就不行。
- **可符合（conformable）**：接口统一改变而核心功能不变（例：加命名空间）。附录 A.3：给出部分元函数 F⟦f(v)⟧，把新版调用翻成旧版调用；C⟦φ⟧ 在旧版运行时走 F，遇到没有旧版对应的调用（如新的 `del`）就先 `assume(running p1)`。作者说 F 类似 Ajmani 等的 future simulation object。
- **一般（general）**：不属于上面三类，例如 vsftpd 那个更新"已有连接保留哪些"。

§2.2 末尾：这几类涵盖已有概念。向后兼容规格"capture the spirit of Kramer and Magee's condition, but apply to individual, not all, behaviors"；向后兼容加更新后对应 Bloom–Day 的 future-only implementations 与 invisible extensions；向后兼容加可符合对应 Ajmani 等。

### 4.3 合并程序（§3）

- §3.1–§3.2 演算：基于 Proteus，单线程，A-normal form。`update` 非确定地走到 0（不更新）或带标签 π 走到新程序，π = (p_π, e_π)，e_π 是立即执行的状态变换表达式；已在运行的旧函数实例不受影响。规格原语 `running p`、`assume v`（v = 0 时卡住）、`assert v`（v = 0 时变成 error）。
- §3.3 合并变换 ⟨p, σ, e⟩ ⋈ π（图 3）：新版函数 g 改名 g′；每个旧版函数 g 生成 `gptr`，按 `isupd()` 分派到 g′ 或 g；全局变量 `uflag` 初值 ≤ 0；旧代码里的 `update` 改写成"若未更新，则 `uflag := ?`，若取到正值就执行 e_π"。`running p` 在旧代码里翻成 `isupd()` 的测试，在新代码里翻成常量。限制：p_π 不删除 p 的函数（删除写成函数体为 `assert(0)` 的新版本）。
- §3.4，定义 1（Correctness）："A configuration ⟨p; σ; e⟩ and an update π are correct, written |= ⟨p; σ; e⟩, π, if and only if for all p′, σ′, e′ it is the case that ⟨p; σ; e⟩ →π* ⟨p′; σ′; e′⟩ implies e′ is not error." 也就是不出现断言失败；正确的程序不必真的应用 π，但不能有别的更新。
- 定理 1（Equivalence）："For all p, σ, e, π such that dom(p_π) ⊇ dom(p) we have that |= ⟨p; σ; e⟩, π if and only if |= (⟨p, σ, e⟩ ⋈ π)."

### 4.4 证明与前提（附录 C）

- 证法是互模拟。Lemma 1（Soundness）：原程序的执行（不更新或更新一次）都被合并程序模拟；Lemma 2（Completeness）：合并程序的执行，再多走几步，总能对上原程序、新程序或更新后程序的执行。Lemma 3–5 是 soundness 的单步情形（更新前、更新那一步、更新后），Lemma 6–7 是 completeness，Lemma 8–10 是辅助引理（Error、Non-Zero、Substitution）。
- 前提：单线程；更新只在显式的 `update` 点发生；dom(p_π) ⊇ dom(p)；Lemma 3 的证明假设原语运算与值的翻译交换，因此排除函数指针上的 `<`；类型错误（卡住）不在定理范围内，实现里把类型变化的函数和全局变量改名，把对旧定义的访问变成断言失败。
- 附录 B：多次更新可以逐次合并（g0、g1、g2 …，uflag1、uflag2 …），只是草图。
- 机械化：**没有**。纸面证明，附录 C 只给出关键引理的证明梗概，Lemma 5 写"Similar to the previous soundness lemmas"。实现：C 上的合并器（基于 Ginseng），用 Otter（符号执行）与 Thor（验证）检查；合并程序平均慢约 4 倍。

## 5. 我们的设定

为了回答问题，先把三篇论文的概念对到演算上。

| 论文中的概念 | 演算中的对应 |
|---|---|
| 部分程序 P | 一个组件集合 U（若干行），通常要求依赖闭、spawn 双向闭、`Foot(U) ⊆ U`，即 `ClosureProj.v` 的 `Hdep`、`Hcop`、`Hkid`、`Hfoot` |
| 上下文 C | 组件表的其余各行，加上编排输入（`Dynamic.Input`）与调度（标签序列） |
| 链接 C[P] / 可链接 ⋈ | 两张表按名字拼成一张；上面的封闭条件就是可链接条件（A07 脚注 1、附录 G 的 ⋈） |
| trace / 带来源的事件 | U 的投影（`proj`）：U 的 fiber 记录、U 拥有的绑定；即 A07 §2.2 第二种办法，只看部分程序自己的事件 |
| 源上下文 / 目标上下文 | 满足义务的上下文（`Bounded`、秩、`TotalProv`、`Covers` 等，`Summary.v` 的世界）/ 任意上下文 |
| 鲁棒满足 | "不论其他插件怎么写，U 都满足 Φ" |
| 上下文等价 ≃ctx（行一级） | 两行在任何组件表、任何标签序列下，其余部分看到的都一样 |

## 6. 问题 1：哪一种鲁棒保持对应"好插件不论别人怎样都保住自己的保证"

### 6.1 结论

对应的是**鲁棒满足**（robust satisfaction），而且是"只看部分程序自己的事件"的那一种（A07 §2.2 第二种办法）。若要套"保持"的框架，编译器取恒等，源上下文 = 满足义务的组件表，目标上下文 = 任意组件表，那么"好插件的保证从守规矩的环境推广到任意环境"就是一条 RTP 型（或更强）的判据：

- 性质保持形式：对 U 的投影上的任意性质 Φ，若 U 与任何满足义务的上下文链接时 Φ 都成立，则 U 与任意上下文链接时 Φ 也成立。
- 无性质刻画（RTC 的形状）：U 与任意上下文的每一次执行，其 U 投影都是 U 与某个满足义务的上下文的某次执行的 U 投影。

**我们已经证了这个无性质刻画，而且比 RTC 强。** `ClosureProj.v` 的投影论证正是一个反向翻译：坏上下文的每一步，要么是 U 的一步，在 `progU`（U 外的行全换成 `dummy`：无依赖、无提供、程序体 `PDone`、无处理器）里也能走（`sim_step`）；要么是 U 外的一步，投影只多出计数与日志（`frame_step`）。U 外对根的输入经 `tr` 变成"插入后立刻处置"或丢掉。`dummy` 平凡地满足一切义务，所以 `progU` 是一个"好上下文"。

按 A07 的量词顺序比较：RTC 允许 CS 依赖 P、CT 和一条 t；RHC 允许依赖 P 和 CT；RrHC 只允许依赖 CT。我们的 CS 是"U 外全空"，只依赖 U 的边界，**既不依赖坏上下文，也不依赖 trace**。量词顺序是 ∀U. ∃CS. ∀CT. ∀t，比 RHC 的 ∀P. ∀CT. ∃CS. ∀t 更强。只差一处：A07 的 RHC 要求双向（⟺），我们只有单向——坏上下文下 U 的执行都能在 `progU` 里重现，反过来则不一定（U 外的依赖者可以推迟 U 的卸载）。所以严格说我们得到的是 **RSCHC 的形状**，并且由于 CS 统一，关系型的版本（多个 U 共用同一个空上下文）也随之成立。注意两处保留：投影后的执行，输入经 `tr` 改写过，计数器与日志位置也不同（`Ext`）；所以 Φ 必须对这两样不敏感，相当于 A07 脚注 2 "源与目标 trace 相同"这一假设在我们这里要改成"按投影与改名比较"。

### 6.2 与 C-loc（假设—保证）的关系

- LOCALITY.md 4.2 节最初的 C-loc 是假设—保证的形式：对 U 外只作安全性假设（在 `Foot(U)` 上的操作被 `Covers` 覆盖、只经声明的操作改动 U 的绑定）。这相当于对**受限的上下文类**鲁棒满足，与 A06 定义 4.4 的 well-behaved 上下文、A07 §2.1 的 CCC 同类：只承诺对"像源上下文的"目标上下文成立。
- 证出来的 `closure_state` 把环境假设去掉了：把 `Foot(U)` 并入 U，U 外**什么都不假设**（可以失败、无界、违反秩）。剩下的只有拓扑性的封闭条件，它们在 A07 的框架里是**可链接条件** ⋈，不是对上下文行为的假设。所以现在的 C-loc 已经是真正的鲁棒满足，比假设—保证强。
- C-loc 的结论是"同一输入的两次执行，U 上静止终态一致"，这是两条执行之间的关系，即**超性质**。它与 A07 §3.3 提到的 observational determinism、TINI 同属"只对终止（静止）执行作比较"的 2-超安全一类，而且是子集封闭的（去掉执行不会破坏一致）。所以 C-loc 落在 RSCHP 这一层，正好与上面得到的 RSCHC 形状吻合：一个统一的空上下文同时解释两次执行，这就是 `closure_state` 能直接套用 `final_agree` 的原因。
- A07 说超性质一般需要数据保密。C-loc 不需要，因为它比较的是 U 自己的状态，与上下文能观察到什么无关；需要保密的是"上下文观察不到 U 的秘密"一类超性质（NI）。图 1 的分区是对整类性质说的，个别超性质可以只靠完整性得到。
- Live-loc（`finitely_many_U`、`eventually_settled`）是单条执行上的性质，落在 RTP 层；其中第 1 层不要公平性，第 3 层的 `FairU` 是对调度（环境）的活性假设。A07 把活性放在附录 B（dense properties），这里正好提醒：对环境的活性假设不能像安全假设那样自由组合（Abadi–Lamport，LOCALITY.md 已引）。
- F（`fail_absent`、`fail_two`）是"失败的上下文等于缺席的上下文"：它把一个坏上下文（含失败）显式地反向翻译成一个好上下文（去掉失败的根的静态组装），是一个**具体的**反向翻译，而不只是存在性的。

### 6.3 与 `Summary.v` 各层的关系

`Summary.v` 的四层有三层对**所有**组件提出义务（`Obligations` 对所有 c 量化，`TotalProv`、`Covers G` 也是；第四轮审查后合流不再要 `TotalProv`），它们是闭世界的陈述，对应 A07 §2.1 的 TP（完整程序的性质保持），不是 RTP。各层的鲁棒状况：

| 层 | 汇总定理的前提范围 | 鲁棒版本 | 状况 |
|---|---|---|---|
| 安全 | 无前提（`summary_wf`） | 本来就对任意组件表成立，相当于"robust safety"已经是平凡的鲁棒满足 | 已有 |
| 活性 | 所有组件的 `Bounded` 与秩（第四轮审查后只要秩与上界；`LiveLoc` 仍要 U 有界） | Live-loc：只要 U 的义务，U 外任意 | 已证（`LiveLoc.v`） |
| 恢复精确 | 服务层所有操作 `WellBehaved`（第四轮审查后只对组件体里出现的操作，`RevertibleU`）、全部操作对 `Covers` | Rec-loc：收窄到 n 可能操作的键 kn | 已证（`RecoveryLoc.v`） |
| 合流 | 所有组件的义务（第四轮审查后只要秩，`RankInc`）、`TotalProv`（第四轮审查后不要）、`Covers` | C-loc：只要 U 的义务，U 外任意 | 已证（`ClosureProj.v`） |

### 6.4 候选陈述（文字）

1. **鲁棒转移定理（元定理）。** 设 U 满足封闭条件。对 U 投影上的任何谓词 Φ（对计数改名与 `tr` 改写不敏感），如果对 `progU` 的所有执行 Φ 成立，那么对任何与 `prog` 在 U 上逐行相同的组件表的所有执行，Φ 在 U 的投影上成立。证明就是 `sim_step` 加 `frame_step` 的归纳，与 A07 `Criteria.v` 的 `RTC_RTP` 一样平凡。好处：以后每条在闭世界证明的性质，只要结论只读 U 的投影，就能一次性得到鲁棒版本，不必像 C-loc、Live-loc 那样各写一遍投影论证。建议把 `ClosureProj.v` 与 `LiveLoc.v` 中共同的部分抽成这条引理。
2. **鲁棒汇总定理。** 对满足封闭条件、义务只在 U 上成立的 U，`Summary.v` 的四层在 U 的投影上同时成立，U 外不受任何约束。这是把 6.3 节的表合成一句话，适合对外讲："一个守规矩的插件群，不论别的插件怎么写、怎么坏，它的生命周期、恢复与终态都与它单独存在时一样。"
3. **双向版本（RHC 形状）的条件。** 若再要求 U 向上封闭（依赖 U 的组件都在 U 内，`LiveLoc.v` 第 2、3 层用的条件），猜想反方向也成立：`progU` 的每次执行都能在原表中重现（U 外的步只要不走即可，因为它们不能阻塞 U）。这样 U 的投影行为**恰好等于**它单独存在时的行为，是 RHC 的形状，可以鲁棒保持任意超性质。未证。

### 6.5 一个更深的层次：模型之外的上下文

以上的"任意上下文"仍是**演算里的**组件表：坏插件只能通过声明的操作、按解析规则访问键。这些规则本身就是 A07 §2.1 所说的目标语言自带的保护机制。真实的 Cordis 宿主里，JS 插件还能走模型之外的路（`globalThis` 槽、直接改服务对象、留着裸 disposer，见 `docs/extensions/CONTRIB.md` 的审计）。从"演算"到"宿主"是又一层翻译，这一层的鲁棒保持多半不成立，情形与 Abadi §2.2 的内部类访问器一模一样：宿主给了上下文模型中没有的能力。补救也同 Abadi 说的字节码校验器一样，是限制上下文：EDSL 或检查器保证插件只能经声明的操作访问服务。A07 定理 5.2 还提醒，即使有了等价保持，也推不出安全保持，两者要分开陈述。

## 7. 问题 2：可替换性的"全抽象"是什么，我们有哪一半

### 7.1 两种读法

把"编译"换成"替换组件表的一行"，有两种不同的读法，答案不同。

**读法 A：行一级的等价是否恰好刻画上下文等价（A06 §3.1.1 的 correct/complete）。**
定义行的上下文等价：c1 ≃ctx c2 当且仅当，在任何组件表（以 c 那一行为洞）、任何标签序列下，两边同时可走或同时不可走，所有 fiber 的生命周期形状与视图相同，每个操作的输出相同，每个键的服务状态 `Indist`。

- **我们有的方向（correct / soundness）。** `subst_one` 与 `run_init`：`CompR c1 c2` ⇒ c1 ≃ctx c2。注意上下文是**任意的**组件表，`subst_one` 不要求其余各行满足任何义务，唯一的全局前提是服务层的 `OpR a a`（R 自反、每个操作与自己相关；`subst_one_wb` 中由 `WellBehaved` 给出）。这是对"语言"（可用的操作）的要求，不是对其他插件的要求。所以 `Subst.v` 本身已经是对任意上下文鲁棒的。
- **没有的方向（complete）。** c1 ≃ctx c2 ⇒ `CompR c1 c2`。**照现在的定义不成立。** 反例：
  1. 死分支。`ProgR` 的 `PR_Op` 要求对**所有**输出 o 都有 `ProgR (κ1 o) (κ2 o)`。若操作 a 实际只会输出 o0，κ1 与 κ2 在其他输出上可以任意不同，而上下文永远看不到。
  2. 不可达状态。`OpR` 对所有 R 相关的状态对、所有令牌量化，包括执行中永远到不了的状态。两个操作在可达状态上一致、在不可达状态上不同，就不 `OpR`。
  3. R 的选取。`Subst.v` 的 R 是参数，不一定是最粗的；只有取 R = `Observe.Indist`（最粗的可容许等价）时才有希望完全。
- **完全性需要什么。** 把 `OpR`、`ProgR` 改成依赖状态的版本：只在某个对执行保持的不变式（Kripke 世界）内比较状态，只要求可能出现的输出上的后继相关，R 取 `Indist`。完全性的证明是一个**可定义性**论证，对应 A06 附录 B 的反向翻译：给定两行不相关，构造一个观察者组件（声明依赖相关的键，在两步之间插入运行 `Observe.ValidTest` 那样的操作序列）把它们区分开。上下文的观察力在我们这里很强：标签可以插在任何两步之间，外部组件可以对任何能解析的键做任何操作。所以我估计**按逐步（lockstep）的观察，精化后的完全性很可能成立**，A10f（Ahmed 2009，依赖状态的表示独立性）是现成的技术来源。中等把握，未证。
- **完全性有什么用。** 有了它，"不可替换"就有证据：两行不相关时可以生成一个区分它们的测试插件。这对 EDSL 改写的对照有直接用处：给出的不再只是"没证出等价"，而是一个具体的反例插件。

**读法 B：一个改写变换 T（如 EDSL 改写、把 `LOn` 改成 `LPrepend`）是否全抽象。**
FA(T)：c1 ≃ctx c2 ⟺ T c1 ≃ctx T c2。若对每个 c 都有 `CompR c (T c)`（`subst_prepend` 正是这样），由 `Subst.v` 得 c ≃ctx T c，而 ≃ctx 是等价关系，于是两个方向都由传递性平凡得到。**源与目标是同一个语言、同一类上下文时，"逐行正确"就推出全抽象。** A06 §4.3.1 说 reflection 通常由正确性得到，这里连 preservation 也平凡了，因为目标上下文没有比源上下文更强。

全抽象成为真问题，是在**目标上下文比源上下文更强**的时候。仓库里已有一个现成的例子：

- 启动模型里没有分发，监听器服务按置换比较状态，于是 `LOn` 与 `LPrepend` 相关（`subst_prepend`），两种插件上下文等价。
- 一旦把分发放进模型（P3 要做的事），上下文就能看到监听器的顺序。`Observe.bus_no_commute` 证明此时没有任何可容许的等价能让两次登记交换，原来等价的两个插件变得可区分。
- "启动模型 → 含分发的模型"这一嵌入因此**不全抽象**，失败的方向是 preservation，形状与 Abadi §2.2 完全一样：新语言给了上下文新的观察手段。P3 建模时应把这一点写明：P1 的哪些实例（`subst_prepend`）在加入分发后失效。

### 7.2 小结

| 方向 | 读法 A（CompR 对 ≃ctx） | 读法 B（变换 T） |
|---|---|---|
| ⇒（相关推出不可区分 / 保持） | 已证：`subst_one`、`subst_one_wb`，对任意组件表 | 同一模型内：由逐行 `CompR` 平凡推出；跨到更强的上下文（含分发的模型、真实宿主）：不成立，有 `bus_no_commute` 为证 |
| ⇐（不可区分推出相关 / 反射） | 现定义不成立；改成依赖状态、R = `Indist` 后，lockstep 观察下很可能成立 | 同一模型内平凡；跨模型时通常由 T 的正确性得到 |
| 不同形状的程序 | 若观察者只看静止点（`AgreeL`），≃ctx 变粗，需要带停顿的模拟；但共享键上的中间状态对别的插件可见，所以只有在中间状态不可观察时才可能相等 | — |

## 8. 问题 3：插件重载的"更新正确性"怎么陈述

### 8.1 演算里已有的零件

- `ORestart n`（`Calculus.v`）：强制把 Loading 或 Active 的 fiber 置为 Unloading，相当于 Cordis 的 restart。同一行，同一版本，撤销完后按目标重新加载。
- 编排输入（`Dynamic.Input`）：`IIns c`、`IDis i`、`IRestart i`、`IReset i`；`ReachMulti.v` 允许输入在执行中途到达。
- `static_assembly`（`Dynamic.v`，`summary_static`）：静止且无失败时，终态等于幸存根按插入顺序的静态组装。
- `NoMigration.v`：撤回 provision 时状态 ≃ 创建时的初始状态，核心演算里卸载时没有可迁移的状态。

### 8.2 合并程序在演算里是免费的

Hayden 的合并变换要做的事是：把"旧版本 + 新版本 + 在任何允许的点切换"编进一个普通程序，好让不认识更新的工具去验证。我们的演算本来就以组件表为参数、以编排输入为环境：

- **合并的组件表**：在名字集里加一个新名字 c′，`prog⁺ c′ = 新版本`，其余各行不变。这就是 Hayden 的"g 改名为 g′，两版并存"。
- **更新点**：一次更新就是输入序列中的 `IDis i`（i 是旧版本的根）后接 `IIns c′`。输入可以出现在执行的任何时刻，于是"在任何允许的点更新"就是"对所有输入序列量化"，对应 Hayden 把 `update` 插遍各处的异步更新模型。
- **Hayden 定理 1 的对应物**：对现在的编码，它是定义上成立的（更新执行**就是** `prog⁺` 的执行）。只有当我们另加一条原子的 `O-Upgrade` 规则（`docs/research/components-dsu.md` C2 的提议）时，才需要证一条真正的等价定理："`O-Upgrade i c′` 的执行与 `prog⁺` 上 `IDis i; IIns c′` 的执行互相模拟（再加上持久状态的迁移）"，证法照 Hayden 附录 C 的 soundness 加 completeness。
- **好处**：`Summary.v` 的所有定理都以组件表为参数，直接用在 `prog⁺` 上，更新执行就自动有了安全、活性、恢复与合流，不必为更新另建语义。

两处与 Hayden 不同，要写明：

1. **更新不是原子的。** Hayden 在更新点原子地换代码、跑状态变换。我们的 `IDis` 要先等依赖者离开（`provider_outlives`），再撤销，再由 `IIns c′` 重新加载；依赖者在中间会经历"没有提供者"的空档，并且自己也被迫重载。
2. **客户不能是依赖者。** 依赖 c 的 fiber 在 c 重载时自己也会卸载重来，不可能"跨越"更新。所以 CO-spec 里的"客户"不应建模为依赖 c 的组件，而应是**环境**：它发出 `OReact n i`（运行 c 的第 i 个处理器，对应 Hayden 的 CO-spec 直接调用 `get`/`set`），并通过键上的服务状态（按 `Indist`）观察结果。另一种做法是让客户依赖一个长寿的第三方提供者，与 c 只共享那个键。

### 8.3 CO-spec 在演算里的样子

- **CO-spec** = 一族输入序列（含 `OReact`、`IDis`/`IIns` 的位置非确定）加上对 U 投影的断言。Hayden 的"不出现 error"对应"断言谓词在所有可达状态上成立"，是安全性质。也可以把断言写进一个规格组件：观察到错误的输出时走 `PFail`，正确性就是该 fiber 从不以 `EUser` 失败。
- **向后兼容**：断言对 `prog[c := 旧]` 与 `prog[c := 新]` 各自成立，并且对 `prog⁺` 上所有插入了切换的输入序列成立。Hayden 附录 A.1 说前两条可以直接拿来，但第三条要另外验证；我们这里也一样。
- **更新后**：Hayden 用 `assume(running p1)`。演算里客户不能直接问"现在跑的是哪一版"，可以让每个版本提供一个版本键（初始状态为常量），规格只在读到新版本号以后才检查。Hayden 附录 A.2 的限制在我们这里反而自动满足：核心演算里重载后的状态**就是**初始状态。
- **可符合**：见 8.5 节。

### 8.4 P1：重载与升级到等价版本

1. **重载（`ORestart`）不可见于静止点。** 由 `summary_static`：不论中途 restart 多少次，静止且无失败时，终态与静态组装一致。按 Hayden §2.1 的分类，这是**可达性**式的保证："最终到达新程序的某个正常状态"。它也继承了可达性的毛病：断开所有连接、丢掉全部状态也满足它。核心演算的重载正是这样：所有状态回到初始状态。
2. **升级到 `CompR` 相关的版本，与重启旧版本一步对一步地不可区分。** 在 `prog⁺` 上，新版本 c′ 那一行与旧版本 c 那一行 `CompR` 相关时，对 `prog⁺` 与 `prog⁺[c′ := prog c]` 套用 `subst_one`：同一串输入（含 `IDis i; IIns c′`）在两张表上一步对一步地对应，每个键上服务状态 `Indist`。后者正是"把旧版本卸了再装一遍"。这条现在就能写成推论，不用新证明。它说明：**P1 把"升级"化归为"重启"**，所以凡是对重启成立的 CO-spec，对升级到等价版本也成立。
3. 第 2 条加第 1 条："升级到等价版本、静止以后，与从头部署旧版本无法区分"。

### 8.5 P4：持久状态与迁移

向后兼容的 CO-spec 里最典型的一条，是 Hayden 图 1(b) 的 put-get：更新前写入的值，更新后还能读到。核心演算里它**不可能成立**：`NoMigration.v` 说卸载时没有可迁移的状态，`recovery_exact` 说卸载后服务状态等价于从未装过。这正好是 P4 的动机，也说明 P4 与恢复精确性有直接冲突，不能只靠"让一个长寿组件保管状态"绕过去：c 在那个键上的写操作会在 c 卸载时被撤销。PROPERTIES.md 4.3 节与 components-dsu.md C2 的方案（状态拆成易失部分 Sₑ 与持久部分 Sₚ，持久部分的操作记恒等逆）是必要的；代价是持久部分要退出可逆那一层的前提。

有了持久部分，三类 CO-spec 各有一个自然的陈述：

- **向后兼容（put-get）**：在 `prog⁺` 上，`OReact` 写入持久部分以后，任意插入 `IDis i; IIns c′`（或 `O-Upgrade i c′ τ`），之后的读取得到 τ 映射后的同一个值。义务落在 τ 上。
- **更新后**：新版本对迁移后的任意持久状态满足它的单版本规格。这里 Hayden 附录 A.2 的限制回来了：只有对任意初始状态都成立的规格，才能这样搬过来。
- **可符合 = 带状态变换的 `Subst`。** Hayden 的可符合规格用 F 把新版调用翻成旧版调用。对应到演算：把 `Subst.v` 的 R 取成 τ 的图 {(s, τ s)}，`OpR` 改为在操作映射 F 下比较（旧操作 a 与新操作 F a 相关）。这时 `OpR` 说的正是 τ 与操作交换：τ(a(s)) = (F a)(τ(s))，输出相同。也就是**状态变换是一个模拟关系**（Ajmani 等的 simulation object 也是这个意思）。再加上初始状态满足 τ(旧初始) R 新初始，一个推广了 `CompR`（允许操作改名、允许 R 跨格式）的 `Subst` 就给出可符合规格：升级后的执行与"新版本从 τ(当前状态) 一直运行"逐步对应。`Subst.v` 现在的 R 已经不要求是等价关系，推广的主要工作在于允许两行的操作不同名、状态格式不同，以及迁移那一步。

### 8.6 对 P1、P4 的具体建议

1. 把 8.4 节第 2 条写成 `Subst.v` 的推论（名字如 `upgrade_as_restart`）：合并组件表上，升级到 `CompR` 相关的版本与重启旧版本 lockstep 对应。零新证明，适合放进 PROPERTIES.md 1.7 节的收益里。
2. P4 的设计文档里，按 Hayden 的分类写目标：只承诺向后兼容规格中关于持久部分的一类（put-get），对易失部分只承诺可达性式的 `static_assembly`。明确不追求 Kramer–Magee 式的全行为等价。
3. `O-Upgrade` 规则若要加，配一条"与合并组件表上的 `IDis; IIns` 加迁移互相模拟"的定理，就是 Hayden 定理 1 的对应物；不加的话，直接用合并组件表，什么都不用证。
4. 可符合规格用"带操作映射与状态变换的 `Subst`"陈述，τ 的义务是"与操作交换"。

## 9. 待读

- Abate 等 CCS 2018, *When good components go bad: Formally secure compilation despite dynamic compromise*（A07 的参考文献 [5]）：互不信任、会被动态攻破的组件，与 6 节最接近。
- Patrignani、Garg ESOP 2019, *Robustly safe compilation*（A07 的参考文献 [75]）：源语言有鲁棒安全的验证系统时，RSP 可以不经反向翻译证明。
- Ahmed 2009（本组 A10f）：依赖状态的表示独立性，7.1 节读法 A 完全性的技术来源。
- Ajmani、Liskov、Shrira ECOOP 2006：simulation object 与 transform function，8.5 节可符合规格的对照。
