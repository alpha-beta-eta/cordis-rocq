# 模拟与精化：为"不同形状的可替换性"选证明方法

精读笔记，2026-12-13。目标只有一个：在本演算里证明两张组件表可以互换，而换上去的那一行与原来的程序**形状不同**（多一次私有操作、多一次纯读取、少一次私有 provide 之类）。第一版 `theories/Subst.v` 只处理同形状、一步对一步的情形（`docs/properties/PROPERTIES.md` 1.7 节）。

前提回顾（来自 `Calculus.v` 与 PROPERTIES 1.5、1.7 节）：

- `step : State -> Label -> option State` 是函数；不确定性全部来自调度者选的标签。
- 每次 `POp`、`PProvide`、`PSpawn` 的成功步，以及 `OInsert`、`OReact`，都把全局计数器 `next` 加一；fiber 名、pid、操作 token 都取自这个计数器。标签里带 fiber 名（`LStep n`、`ODispose n`、`OReact n i` 等）。
- 别的插件可以插在任意两步之间，所以把共享键上的一个操作拆成两个是可观察的。形状不同的两种写法，只能在别人看不见的步骤上不同：对插件私有键的操作、纯读取、私有键的 provide，以及卸载时撤销这些步骤的 `LUndo`。
- 两边因此从计数器里取到的名字个数不同。之后所有名字（包括别的插件 spawn、insert 出的 fiber 名）在两边都可能错位，所以关系里必须带改名，标签也要改名。

---

## 第一部分：各篇读了什么，定义与定理原文

### 阅读程度一览

| 论文 | 读的程度 | 说明 |
|---|---|---|
| A10b Namjoshi 1997 | **全文精读** | 文本层可用，13 页全部读过 |
| A10c Leroy 2009 (CompCert 后端) | **只读相关节** | 精读 §2.1、§3.7；读 §6.3 的度量、§9.2、§13.3；其余约 70 页（各 pass 的语言与证明）未读 |
| A10g Abadi–Lamport 1991 | **大部分精读** | 文本层是坏 OCR，第 2、5、6、7、9、10 页按图片逐页读（§1.2、§2.4、§3、§4、§5.1、§5.2、§5.3 后半、§6、§7）；第 1、3、4、8、11 页只看了坏 OCR，属于略读（§5.2 的两个例子、§5.3 开头只略读） |
| A10h Lynch–Vaandrager 1995 | **主要节精读** | 文本层丢了所有数字，编号一律按页面图片核对。精读 §2.1–2.3、§3.1–3.4、§5.1、§5.3、§6 开头；略读 §4、§5.2 其余部分、§6 后半、§7；附录未读 |
| A10a Browne–Clarke–Grumberg 1988 | **略读** | 扫描差；只读了 §1 的说明与 §4 的定义 |
| A10i Sangiorgi 1994 (ECS-LFCS-94-299) | **部分精读，经转换** | 本机没有 Ghostscript（TeX Live 的 `rungs` 调用失败），我写了脚本从 dvips 生成的 PS 里直接抽出字符串。正文可读，数学符号大多成了乱码。精读 §2 的定义 2.1–2.5、定理 2.11、引理 2.13–2.16，§5.1（`Sub` 与引理 5.4），§7 的定理 7.1 与结语；其余（§3 CCS、§4 π 演算、§6 复制定理）只略读 |

下面引文是我的直译；符号尽量照原文。

### A10b Namjoshi, "A Simple Characterization of Stuttering Bisimulation" (1997)

**§2 定义（Stuttering Bisimulation，引自 [BCG 88]）。** 迁移系统 A = (S, →, L, I, AP)。关系 B ⊆ S × S 是 stuttering bisimulation，当且仅当 B 对称，并且对每个 (s, t) ∈ B：

1. L.s = L.t；
2. 对每条从 s 出发的 fullpath σ，存在从 t 出发的 fullpath δ 使 match.B.(σ, δ)。

fullpath 指无穷路径，或者末状态没有后继的有限路径。match 的意思是两条路径能切成同样多的非空有限段，同号段里的任意两个状态都在 B 中（附录给出 INC、corr 的形式定义）。

**§2 定义（Well-Founded Bisimulation）。** 设 rank : S × S × S → W 是全函数，(W, ≺) 良基。B 是相对 rank 的 well-founded bisimulation，当且仅当 B 对称，并且对每个 (s, t) ∈ B：

1. L.s = L.t；
2. 对每个 s → u，下面三条至少一条成立：
   - (a) 存在 t → v 使 (u, v) ∈ B；
   - (b) (u, t) ∈ B 并且 rank.(u, u, t) ≺ rank.(s, s, t)；
   - (c) (u, t) ∉ B，并且存在 t → v 使 (s, v) ∈ B 且 rank.(u, s, v) ≺ rank.(u, s, t)。

原文说明：W 是单点集时 (b)、(c) 都不适用，B 就是强互模拟。(b) 是"s 这边走了一步，t 不动"，(c) 是"t 这边先走一步去追，s 不动"；rank 每用一次都严格下降，所以两种停顿都只能有限次。

**定理 1（Soundness）。** 任何 well-founded bisimulation 都是 stuttering bisimulation。证明逐段构造匹配路径：用 (2b) 的那一段由 rank 下降保证有限，用 (2c) 的那一段同理；s 一侧终止时，用 (2b) 归纳说明 t 一侧的任何 fullpath 也有限。

**定理 2（Completeness）。** 对任何 stuttering bisimulation B，存在良基集 W 与 rank 使 B 是 well-founded bisimulation。构造是 W = W0 × W1 字典序；rank0 是一棵"只能用 (2b) 继续"的计算树的序数高度（引理 3：树良基；引理 4：子节点高度更小），rank1 是 t 侧匹配段的最短长度。

**命题 5。** 有穷分支时 W = N × N。**定理 6（Main）。** B 是 stuttering bisimulation 当且仅当 B 对某个 rank 是 well-founded bisimulation。

两点附注：

- 脚注 2：[dNV 90] 的 stuttering bisimulation 把死锁与发散视为等价，本文的定义区分二者（结构 M 的例子：M, c ⊭ EX.true，M, a ⊨ EX.true）。区别只出现在非全（non-total）迁移系统上。
- §3 末尾：定义为了简单取对称关系；非对称时定理仍成立，但 rank 要按匹配方向（B 或 B⁻¹）修改，"细节见全文"。所以**单向**版本本文没有给出。

**§4 的用法。** 交替位协议（§4.1）与令牌环（§4.2）的证明里，rank 都是**另一侧**还要走多少步的计数。令牌环例子正是 (2c)：进程 0 在 s 中收到令牌，而在相关的 t 中接收还没启用；这时 t 中其他进程的某一步使令牌更近或使"到下一次令牌传递的步数"减少，所得状态仍与 s 相关。§4.3 的商结构（定理 7）对本项目无直接用处。

**对本项目的意义。** (2c) 就是"另一侧先追几步私有步骤"；(2b) 就是"这一侧多走一步私有步骤，另一侧不动"。只看单步就能检查，不必在证明里写出有界但任意长的步骤序列。

### A10c Leroy, "A formally verified compiler back-end" (2009)

**§2.1 语义保持的几种说法。** 行为 B 包括终止、发散、出错，并带 I/O 迹。

- 定义 1（Bisimulation）：∀B, S ⇓ B ⇔ C ⇓ B。
- 定义 2（Backward simulation）：∀B, C ⇓ B ⇒ S ⇓ B。
- 定义 3：只对 Safe(S) 要求定义 2。
- 定义 4（Forward simulation）：∀B, S ⇓ B ⇒ C ⇓ B；定义 5：只对 B ∉ Wrong。
- 原文："一般而言，前向模拟比后向模拟容易证（对 S 的执行作结构归纳），但信息更少……但如果 C 是确定的，这就不会发生"。图 2：C 确定时 forward 推出 backward；S 确定时反向也成立。
- 定义 6（规范的保持）、定义 7（安全性的保持）。作者的路线是证"对安全程序的前向模拟"，再单独证目标语言确定（§13.3）。

**§3.7 通用模拟图。** 给出 L1、L2 状态之间的关系 ∼，要求初态相关、终态保持，以及下列之一：

- 定义 10（Lock-step simulation）：若 S1 ∼ S2 且 G1 ⊢ S1 →ᵗ S1′，则存在 S2′ 使 G2 ⊢ S2 →ᵗ S2′ 且 S1′ ∼ S2′。
- 定理 3：初态、终态、lock-step 三条假设下，P1 ⇓ B 且 B ∉ Wrong 推出 P2 ⇓ B。证明对有限执行归纳，对无穷执行余归纳。
- 定义 11（朴素 "star" simulation）：S2 →ᵗ* S2′。原文："这条假设足以保持终止行为，但因为经典的'无穷停顿'问题，不能保证发散行为被保持"：P1 可以做无穷多步 ε 迁移，而 P2 停在某个与所有 Sᵢ 都相关的状态上。
- 解决办法：在 L1 的状态上给一个度量 |S1|，取值于良基序 (M, <)，在可能停顿的情形要求严格下降。
- **定义 12（"Star" simulation）**：若 S1 ∼ S2 且 G1 ⊢ S1 →ᵗ S1′，则要么
  1. 存在 S2′ 使 G2 ⊢ S2 →ᵗ⁺ S2′ 且 S1′ ∼ S2′；
  2. 要么 |S1′| < |S1|，并且存在 S2′ 使 G2 ⊢ S2 →ᵗ* S2′ 且 S1′ ∼ S2′。

  原文括注：第 2 条可以等价地换成"|S1′| < |S1| 且 t = ε 且 S2 ∼ S1′"，但上面的写法实践中更方便。
- **定理 4**：初态、终态、star simulation 三条假设下，P1 ⇓ B 且 B ∉ Wrong 推出 P2 ⇓ B。发散情形的证明先余归纳地定义一个带度量 µ 的发散关系：要么走 →⁺ 并把度量重置为任意值，要么走 →* 而 µ 严格下降；再证这个关系推出普通发散（对 µ 作 Noetherian 归纳得到一个反演引理）。
- **定义 13（"Plus" simulation）**：总是 →ᵗ⁺。**定义 14（"Option" simulation）**：要么一步 →ᵗ，要么 |S1′| < |S1|、t = ε 且 S1′ ∼ S2（目标不动）。二者都推出 star simulation，因此都满足定理 4。图 4 画了四种图。

**实际怎么用。** §6.3（RTL 生成）用 star 图，度量是字典序对 (|s| + |k|, |s|)，即语句与续体的 AST 大小；引理 6 是"一条长长的情形分析"。§9.2（分支隧穿）用 option 图，度量是从当前点开始被跳过的 nop 个数 #nop_F(l)，关键性质是 D_F(l) = l，或者 l 是 nop(l′) 且 #nop_F(l′) < #nop_F(l)。

**§13.3 确定性。** PPC 只有"外部不确定性"（外部调用的返回值由环境决定）；若环境确定，则（取最小迹）行为唯一（定理 7）。这是用前向模拟推出后向模拟的前提。

**对本项目的意义。** 度量放在**被模拟的一侧**（S1）。option 图对应"这一侧多一步私有步骤，另一侧不动"；plus/star 图对应"另一侧要先追若干步私有步骤，再走匹配的那一步"。Leroy 那种"前向模拟加目标确定，所以后向也成立"的捷径在本演算里**不能用**，原因见第二部分 1.4 节。

### A10g Abadi & Lamport, "The Existence of Refinement Mappings" (1991)

**§1.2（问题）。** S1 实现 S2：S1 允许的每个外部可见行为 S2 也允许。要证明这一点，就要为 S1 的每个行为 ⟨⟨(e0,z0),(e1,z1),…⟩⟩ 找出 S2 的内部状态 yᵢ。若 yᵢ 只依赖 eᵢ 与 zᵢ，即存在 f 使 (eᵢ, yᵢ) = f(eᵢ, zᵢ)，并且 f 把 S1 的步映到 S2 的（可能停顿的）步，f 就叫 refinement mapping。原文列出 refinement mapping 不存在的三种原因：(1) S2 记录了 S1 不需要的历史信息；(2) S2 比 S1 更早做出不确定的选择；(3) S2 "走得比 S1 慢"（时钟例子：每个外部变化 S2 需要 59 个内部步）。对应的补救：(1) 加 history variable；(2) 加 prophecy variable；(3) 加"带停顿的 prophecy variable"（§5.3）。

**§2.4 定义（refinement mapping）。** 从 S1 = (Σ1, F1, N1, L1) 到 S2 的 refinement mapping 是映射 f : Σ1 → Σ2，满足

- R1：∀s ∈ Σ1，Π_E(f(s)) = Π_E(s)（保持外部可见分量）；
- R2：f(F1) ⊆ F2（初态到初态）；
- R3：若 ⟨s, t⟩ ∈ N1，则 ⟨f(s), f(t)⟩ ∈ N2 或 f(s) = f(t)（一步对一步，或停顿）；
- R4：f(P1) ⊆ L2（行为映到满足 S2 补充性质的行为）。

原文："R1–R3 是局部的，只需对状态或状态对推理"；R4 不是局部的，但可以用良基归纳之类的局部方法证。**命题 1**：若存在从 S1 到 S2 的 refinement mapping，则 S1 实现 S2。

**§3 定义 1（fin，有限不可见不确定性）**；**命题 2**：fin 的安全性质诱导的外部可见性质是安全性质；**引理 2** 用 König 引理。**§4 定理 1（安全性质可分开证）**。这些处理的是无穷行为与活性，对我们的有限执行定理不是主线。

**§5.1 History variables。** S^h 由 S 加 history variable 得到，当且仅当：

- H1：Σ^h ⊆ Σ × Σ_H；
- H2：Π[H](F^h) = F（初态对应）；
- H3：若 ⟨(s,h),(s′,h′)⟩ ∈ N^h，则 ⟨s,s′⟩ ∈ N 或 s = s′（S^h 的每一步模拟 S 的一步或停顿）；
- H4：若 ⟨s,s′⟩ ∈ N 且 (s,h) ∈ Σ^h，则存在 h′ 使 ⟨(s,h),(s′,h′)⟩ ∈ N^h（S 的每一步 S^h 都能跟上）；
- H5：L^h = Π[H]⁻¹(L)。

**命题 4（history variable 的可靠性）**：加 history variable 不改变外部可见性质。

**§5.2 Simple prophecy variables**：P1、P2′、P3、P4′、P5、P6，是把 H 的条件中时间方向反过来；P6（每个 Π⁻¹(s) 有限且非空）没有对应的 history 条件，"因为时间反演不对称：所有行为都有初态，但只有终止的行为才有终态"。**§5.3** 把 P2′、P4′ 放宽为"可以加停顿"。**命题 5**：加 prophecy variable 不改变外部可见性质（证明用 König 引理，需要 P6 的有限性）。

**§6 定义 2（internal continuity）。** **§7 定理 2（Completeness）**：若机器封闭的规范 S1 实现内部连续、fin 的规范 S2，则存在 S1 加 history variable 得到的 S1^h，以及 S1^h 加 prophecy variable 得到的 S1^hp，使得存在从 S1^hp 到 S2 的 refinement mapping。证明里 history 记录整个有限前缀，prophecy 猜 S2 的无停顿行为前缀。

**对本项目的意义。** 两点。

1. 我们的 `State` 已经带着 history variable：`oplog`、`inilog` 是"没有规则读取"的幽灵记录（`Calculus.v` 第 68–71 行的注释），正好满足 H3、H4。改名用的双射也可以作为 history variable 加进去（见第二部分第 2 节的方案 B）。
2. 本文的完备性说"总能找到函数式的 refinement mapping"，代价是 history 加 prophecy。我们需要的反而是**关系**（两边的位置都不是对方的函数），所以直接采用 Lynch–Vaandrager 的前向模拟更顺手；而 prophecy 在本演算里用不上，第二部分 2.4 节说明原因。

### A10h Lynch & Vaandrager, "Forward and Backward Simulations, Part I: Untimed Systems" (1995)

**§2.1 自动机。** 自动机 A：states(A)、非空 start(A)、含特殊内部动作 τ 的 acts(A)、steps(A) ⊆ states × acts × states；ext(A) = acts(A) − {τ}。执行片段、执行、trace（删去 τ 后的动作序列）。三个预序：A ≤*T B（有限迹包含）、A ≤ωT B（无穷迹包含）、A ≤T B（全部迹）。move：s′ ⇒^β s 表示存在迹为 β 的有限执行片段。

**§2.2 受限的自动机。** deterministic：|start(A)| = 1，并且对任何 s′ 与外部动作串 β 至多一个 s 使 s′ ⇒^β s；fin（有限不可见不确定性）；forest（每个状态有唯一一条到达它的执行）。**引理 2.2**：确定时 after(A) 是函数；fin 时 after(A) 像有限；forest 时 past(A) 是函数。

**§3.1 Refinement。** 从 A 到 B 的函数 r：(1) s ∈ start(A) ⇒ r(s) ∈ start(B)；(2) s′ →ᵃ_A s ⇒ r(s′) ⇒^â_B r(s)（â 是去掉 τ 后的动作）。**定理 3.4**：A ≤R B ⇒ A ≤T B。**定理 3.5**：A 是 forest、B 确定且 A ≤*T B 时 A ≤R B。

**§3.2 Forward simulation。** states(A) 与 states(B) 之间的关系 f：

1. s ∈ start(A) ⇒ f[s] ∩ start(B) ≠ ∅；
2. s′ →ᵃ_A s 且 u′ ∈ f[s′] ⇒ 存在 u ∈ f[s] 使 u′ ⇒^â_B u。

**引理 3.8**：推广到 move。**命题 3.9**：≤F 是预序（复合 f′ ∘ f）。**定理 3.10（forward simulation 的可靠性）**：A ≤F B ⇒ A ≤T B。**定理 3.11（部分完备）**：B 确定且 A ≤*T B ⇒ A ≤F B（取 f = after(B) ∘ past(A)）。**命题 3.12**：A 是 forest 且 A ≤F B ⇒ A ≤R B。

注意第 2 条：A 的一步 τ 可以由 B 的空 move 匹配（â 为空串，u = u′ 也允许），A 的一步外部动作由 B 的 τ* a τ* 匹配。这里**没有度量**：只要求迹包含，迹看不见发散，所以不需要排除无穷停顿。

**§3.3 Backward simulation。** 全关系 b：(1) s ∈ start(A) ⇒ b[s] ⊆ start(B)；(2) s′ →ᵃ_A s 且 u ∈ b[s] ⇒ 存在 u′ ∈ b[s′] 使 u′ ⇒^â_B u。**定理 3.17**：≤B 推出 ≤*T；像有限（≤iB）时推出 ≤T。**定理 3.18**：A 是 forest 且 A ≤*T B 时 A ≤B B；B 是 fin 时 A ≤iB B。**定理 3.22**：A ≤*T B ⇒ ∃C, A ≤F C ≤B B。

**§4.1** forward-backward simulation，**定理 4.1**：A ≤FB B ⇔ ∃C, A ≤F C ≤B B（只略读）。

**§5.1 History relations。** 关系 h 是从 A 到 B 的 history relation，当且仅当 h 是从 A 到 B 的 forward simulation，且 h⁻¹ 是从 B 到 A 的 refinement。unfold(A)（状态是 A 的有限执行）。**命题 5.1**：unfold(A) 是 forest 且 A ≤H unfold(A)。按本节的定义，"A 加 history variable 得到 B"是指 states(B) ⊆ states(A) × V，且 {(s,(s,v))} 是 history relation（**命题 5.4** 说明这与 Abadi–Lamport 的定义一致）。**定理 5.5**：A ≤H B ⇒ A ≡T B。原文："history relation 就是 Park 与 Milner 意义下的函数式（弱）互模拟"。**定理 5.6（Sistla）**：A ≤*T B ⇒ ∃C, A ≤H C ≤B B。

**§5.2、§5.3。** **定理 5.14**：prophecy relation 的可靠性；**定理 5.16**：A ≤B B ⇔ ∃C, A ≤P C ≤R B；**定理 5.18**（Abadi–Lamport 完备性的版本）：A ≤*T B ⇒ ∃C, D, A ≤H C ≤P D ≤R B，B 是 fin 时把 ≤P 换成 ≤iP。

**§6 Including invariants。** 不变式 = 可达状态集的超集。weak refinement、weak forward simulation 等只在满足不变式 I_A、I_B 的状态上要求条件。例如 weak forward simulation 第 2 条："若 s′ →ᵃ_A s，s′, s ∈ I_A，且 u′ ∈ f[s′] ∩ I_B，则存在 u ∈ f[s] 使 u′ ⇒^â_B u"。后面有 weak simulations 的可靠性定理（文本层丢了编号，我没有按图核对，不写编号）。

**对本项目的意义。** (1) 我们要的正是"关系、带 τ、带不变式"的 forward simulation，§3.2 加 §6 给出了标准形状；不变式部分对应我们在关系之外另带 `WF`。(2) "forward simulation = history relation 再接 refinement"（§5.1 的特征化，以及 §5.3 的分解）说明：只要沿途记下足够的历史（我们的改名双射），就能用前向方向完成证明。(3) backward simulation 与 prophecy 只在规范一侧"提前做选择"时才需要，第二部分 2.4 节说明我们不属于这种情况。

### A10a Browne, Clarke & Grumberg, "Characterizing Finite Kripke Structures in Propositional Temporal Logic" (1988)（略读）

**§4 定义。** 对两个有限 Kripke 结构定义 E0, E1, …：s E0 s′ 当且仅当两者标号相同；s E_{n+1} s′ 当且仅当 (1) 从 s 出发的每条路径 π，都有从 s′ 出发的路径 π′ 以及两者的分段 B0 B1 …、B0′ B1′ …，各段非空有限，且 Bj 中每个状态与 Bj′ 中每个状态 Eₙ 相关；(2) 反方向同样成立。E = ⋂ Eₙ。**引理 4.1**：有限结构上存在 l 使 E_l = E。接着的定理（文本层残缺；第 10 页称它为 "Theorem 4.2"）：若 s E s′，则二者满足同样的不含 nexttime 的 CTL* 公式。§1 的说明：在无 nexttime 的情形下，两个不等价的状态可以有完全相同的有限行为（模停顿），但无穷行为不同，所以证明更难。

**对本项目的意义。** 只用到一个结论：停顿等价保持所有"不含 X 的"时序性质。"最终静止""最终落定""从不失败"都不含 X，可以在停顿意义下转移；"下一步就静止"则不行。

### A10i Sangiorgi, "On the Bisimulation Proof Method" (1994，技术报告)

**§2 定义 2.1（progression）。** 关系 R progresses to S（写 R ↣ S），当且仅当 P R Q 推出：(1) P →^μ P′ 时存在 Q →^μ Q′ 使 P′ S Q′；(2) 反方向同样。**定义 2.2**：R 是互模拟当且仅当 R ↣ R。**定义 2.4（soundness）**：函数 F 是 sound 的，当且仅当对任何 R，R ↣ F(R) 推出 R ⊆ ∼。**定义 2.5（respectfulness）**：若 R ⊆ S 且 R ↣ S 推出 F(R) ⊆ F(S) 且 F(R) ↣ F(S)，则 F 是 respectful 的。**定理 2.11**：respectful 推出 sound。**引理 2.13–2.16**：恒等函数、常 ∼ 函数，以及复合、并、chaining 这几种构造保持 respectfulness。

**§5.1 在名字的单射代换下闭合。** Sub(R) = {(Pσ, Qσ) : (P,Q) ∈ R，σ 在 fn(P,Q) 上单射}。**引理 5.4**：若 σ 在有限集 V ⊇ fn(P) 上单射，则存在一个单射（实为双射）ρ，在 V 上与 σ 一致，且 (1) P →^μ P′ 推出 Pρ →^{μρ} P′ρ；(2) 反之亦然。证明里，把 σ 的像 W 与 V 的差集互相对换，得到全体名字上的一个双射。**命题 5.5**：Sub 是 respectful 的。

**§7 结语。** 本文只处理强互模拟；原文：弱互模拟的一些基本技巧"其可靠性有若干相当微妙之处，组合起来可能更脆弱"，引 [SM92] 的 "weak bisimulation up-to weak bisimilarity" 问题。定理 7.1 把定理 2.11 推广到一般完全格上的最大不动点。

**对本项目的意义。** "up to 单射改名"在强互模拟下是可靠的，证明的关键是引理 5.4：迁移对名字的双射**等变**。我们的 `step` 对名字也有类似的等变性，只有一处例外：新名字取自 `next`，而两边的 `next` 不同。所以不能直接照搬 Sub 闭包，要把"新抽到的一对名字"显式加进双射（相当于 π 演算里匹配 bound output 的新名字）。另外，Sangiorgi 自己提醒，up-to 技巧与 τ 停顿混用时可靠性很脆弱，这是我们不采用"up-to 闭包"而在关系里**显式携带**双射的理由之一。

---

## 第二部分：落到本演算

### 1. 选哪一种模拟

#### 1.1 标签分为外部与内部，判定依赖状态

把一步 `step γ ℓ = Some γ'` 分成两类。

**内部步（τ）** 只有插件 c0 自己的 fiber n 的下面几种步：

- `LStep n`，当 n 处于 `Loading (POp k a κ) ..`、k 是 c0 的**私有键**，或者 a 是**纯读取**（见下文的限制）；
- `LStep n`，当 n 处于 `Loading (PProvide k s P) ..`，k 是私有键；
- `LUndo n`，当 n 处于 `Unloading (u :: acc) ..`，u 是私有键上的 `UOp` 或 `UProv`，或者纯读取留下的 `UOp`。

私有键 k 的定义：k ∈ provs(c0)；在两张表里，k 不在任何组件的 deps 中；除 c0 外没有组件把 k 列入 provs。这样一来，按 `load_step` 的 `rp` 计算，只有 k 的拥有者能操作 k（不在 deps 中的键要求 `owner b = n`），也没有人通过 `visible`、`resolve` 看到它。还需要一条引理：私有 pid 不会被任何 fiber 解析，所以 `relied`、`held` 不受私有撤销项影响。这需要一条不变式：view 里的 pid 只来自 deps 中的键。

**其余所有步都是外部步**，包括 c0 的 `PDone`（变为 Active，改变 `visible`）、`PSpawn`、共享键上的写操作、`LDivert`、`LLeave`、`ORestart`、`LRetireChild`、`LUnloaded`、`LRemove`，以及所有编排输入。

注意：判定不能只看标签。同一个 `LStep n`，在一侧可能是私有步，在另一侧是公开步。所以内外之分是 `internal γ ℓ : Prop`，依赖当前状态。这与 Lynch–Vaandrager 中 τ 是固定动作不同，处理办法是在 `step` 之上定义一个分类后的迁移关系：

```
TStep γ None γ'     := step γ ℓ = Some γ' /\ internal γ ℓ
TStep γ (Some ℓ) γ' := step γ ℓ = Some γ' /\ ~ internal γ ℓ
```

#### 1.2 纯读取只能有条件地删

共享键上的纯读取（成功时 s′ = s，逆为恒等）不改变别人看到的状态，但有两处会被观察到：

1. 它可能因为视图过时失败（`EUnresolved`），这一步当即把 fiber 推进 `Unloading`；
2. 它的输出 o 若影响后续程序，读的**时刻**就要紧，因为两次操作之间别的插件可以插进来。比如 `read k; λo. op k (f o)` 与原子的读改写 `op k a′` 不等价。

第 1 点的细节：一个 fiber 的视图在本次加载内固定；pid 是新抽的，绑定一旦换掉，原来的 pid 不会再回来。所以"读取失败"之后，同一键上的任何后续操作也一定失败。反过来不成立：没有这次读取的一侧，可能先在别的键上做了一次公开操作，再到 k 上失败，失败的时刻也就不同。所以第一版只允许删去这样的纯读取：它的续体不依赖输出（`∀ o, κ o ≈ P2`），并且它**紧接着**同一键上的一次公开操作（中间没有其他公开步）。更一般的情形留作风险项（第 3.4 节）。

#### 1.3 停顿与良基度量

形状不同时，图有三种：

- **A**：一侧走内部步，另一侧不动（Leroy 的 option 图第 2 种；Namjoshi 的 (2b)）；
- **B**：一侧走外部步，另一侧先追若干内部步再走对应的外部步（Leroy 的 star/plus 图；Namjoshi 的 (2c) 加 (2a)）；
- **C**：两侧在对应位置各走一步（两侧都有、并且彼此对应的私有操作，或者所有公开步）。

**要不要度量。** 分三件事看。

1. **有限执行的转移**（给定 ls1，存在 ls2）不需要度量。Leroy §3.7 明说朴素的 star 图已经足以保持终止行为。
2. **静止、落定的对应要"追平"。** 一侧静止时，另一侧可能还欠着几步内部步。追平需要另一侧的内部步**有限**。在本演算里这一点是结构上的：`Prog` 是归纳类型，私有前缀有限；更方便的是让程序关系 `ProgS` 本身也是归纳定义，"另一侧欠的步数"就是对 `ProgS` 推导作归纳。这正是 Namjoshi rank 的作用，只不过 rank 在这里由归纳结构隐式给出。
3. **发散。** 内部步只是某个已有 fiber 的 `LStep` 或 `LUndo`，每一步都使该 fiber 的剩余程序（`Termination.v` 的 `Bounded`）或撤销表长度下降，而且内部步从不创建 fiber。所以纯内部步的序列一定有限，Leroy 定义 11 担心的那种无穷停顿不会出现。

**建议。** 图写成 Leroy 定义 12 的 star 形式，并在 A 情形带一个 nat 度量：被模拟一侧 c0 的各 fiber "单侧跳过深度"之和。这个度量现在几乎不花代价；以后若想用模拟转移无穷执行上的性质（例如不靠 `Bounded` 重新证明活性），它就已经在那里，而 Namjoshi 定理 1 的论证照搬即可。另外，活性本来就不必靠模拟转移：PROPERTIES 1.7 已经指出 `Bounded` 与秩只看形状，在两张表上应当各自成立。

#### 1.4 单向还是双向

需要**双向**。Leroy 那种"前向模拟加目标确定，于是得到后向模拟"的捷径在这里不成立：`step` 对每个标签确定，但 τ 步可以插在任意两个外部步之间，到达的状态（名字分配、c0 fiber 的位置）各不相同，所以按 Lynch–Vaandrager §2.2 的意义，系统不是 deterministic 的。

**做法。** 定义一个**对称**的程序关系：`ProgS` 同时有左跳过与右跳过两种构造子，`Rel` 也左右对称。然后只证一个方向的 star 图，另一方向由翻转引理 `rel_flip : Rel β γ1 γ2 → Rel⁻¹ β⁻¹ γ2 γ1`（两张表、R 都取逆）直接得到。这对应 Namjoshi 的"B 对称"约定，也绕开了他留给全文的非对称 rank。

#### 1.5 各项观察由什么保持

| 观察 | 对应结论 | 靠什么 |
|---|---|---|
| 外部标签序列（模改名） | 两侧外部迹在 β 下相等 | B、C 两种图都带标签对应 `LabelR β ℓ1 ℓ2` |
| 共享键上的服务状态 | 每对相关状态上 `Indist` | `Rel` 在公开键上要求 R；`opr_admissible` 照旧 |
| 未改动插件的执行分支 | 同一个续体 | 共享键操作的输出相等（`OpR`） |
| 失败（`NoFailed`、`Inactive (Some z)`） | **精确**保持 | 失败只由外部步产生；私有操作被假设为不失败（或两侧以同样的 z 失败） |
| 静止（`quiet`） | **追平后**保持：quiet γ1 ∧ Rel γ1 γ2 → ∃γ2′, γ2 →τ* γ2′ ∧ quiet γ2′ ∧ Rel γ1 γ2′ | `ProgS`、`AccS` 的跳过有限，私有步总是可用 |
| 落定（`settled`） | 同上，追平后保持 | 同上 |
| "最终静止 / 最终落定" | 不含 X 的性质，在停顿等价下保持（Browne 那条定理；Namjoshi 定理 1） | 内部步序列有限 |

第一版里的 `rel_quiet`、`rel_settled` 是"同时"成立；不同形状时只能是"追平后"成立。`run_same_labels`（两侧接受的标签表完全相同）也随之消失，换成"外部迹模 β 相等"。

### 2. 名字、pid、token 的改名

#### 2.1 三种方案

**方案 A：关系里携带一个部分双射 β，并随执行增长（推荐）。**

`β : nat → nat → Prop`，函数且单射。它关联的是两侧**公开**取得的名字：fiber 名、公开 provide 的 pid、公开操作的 token。私有操作的 token 与私有 provide 的 pid 不进 β。每当两侧在对应的步骤上各抽一个新名字（`OInsert`、`OReact`、公开的 `PSpawn`、`PProvide`、`POp`），就把 (next γ1, next γ2) 加进 β。`Rel β γ1 γ2` 把 `Subst.v` 里所有的"名字相等"换成"在 β 下相关"：

- fiber：β 限制在 fiber 名上，是两侧现存 fiber 之间的双射；对应的 fiber 组件相同、`parent` 经 β 对应、`disposed` 相同、生命周期按 `LifeS β` 相关；
- 视图 `(k, p)`：键相同，pid 经 β 对应；
- 撤销项：`UOp` 的 pid 与 token 经 β 对应，`UProv` 的 pid 经 β 对应，`USpawn m` 经 β 对应；撤销表的关系 `AccS β` 允许任一侧多出私有项；
- 绑定：公开键上 pid、owner 经 β 对应，状态 R 相关；私有键见 2.3 节；
- `inilog` 按 β 对应或干脆去掉（它是幽灵记录）；`oplog` 照旧不比较。

标签对应 `LabelR β`：`LStep n1 ↔ LStep n2` 当 β n1 n2，以此类推；`OInsert c` 两侧相同。标签所指的名字若不在 β 中，`step` 在两侧都返回 `None`（这需要从 `WF` 推出：β 覆盖了全部现存 fiber），在成功的执行里不会出现。

这是 Sangiorgi §5.1 "up to 单射改名"的显式版本，也像 Kripke 逻辑关系里只增不减的 world。由于 β 单调增长，执行结束时的 β 对全程每一个外部标签都适用，所以外部迹的对应可以用最终的 β 陈述。

**方案 B：Abadi–Lamport 式 history variable。**

在每一侧的状态里加一个幽灵字段，比如 `pubidx : nat → option nat`，记下每个名字是第几次**公开**抽取得到的。这满足 AL 的 H3、H4，不影响行为，与现有的 `oplog`、`inilog` 同属一类。此时 β 是两侧 `pubidx` 的复合，不必存在量化。代价是要改 `State` 记录：`Calculus.v` 里 `with_fibers`、`bump`、`log_op` 等都用 `mkState` 显式构造，所有证明里涉及状态构造的地方都要跟着动，改动面很大。并且仍然要证"pubidx 在两侧一致地增长"，证明负担并不比方案 A 小。结论：数学上与方案 A 等价，工程上更贵，不推荐。

**方案 C：只在静止状态比较，用规范名对齐。**

`SpawnConf.v` 的 `CN` 给每个 fiber 一个规范名：根按标号 `rt`，子按"父亲的规范名，加上在父亲的 spawn 中的位置"。`AgreeL` 用它比较两个**终态**：同样的规范名、组件、活跃性，键的拥有者对应，状态 ≃。它完全不提 pid 与 token。`Dynamic.v` 把根按插入序号标记，`dynamic_agree` 说明同样输入、任意交错、最终静止且无失败的两个执行，终态在这种意义下一致。

于是有一条很便宜的路线：两张表各自满足合流的前提时，各自的终态都等于静态组装（`static` 一类定理）；比较两张表就化成比较两个**顺序**的静态组装，其中没有交错。这条路线有三个限制：

1. 只说终态，不说过程中别的插件看到了什么（共享键上每次操作的输出），而这正是 P1 主张的核心；
2. 要求两张表都满足 `ConfHyps`、`TotalProv`，终态无失败，并且排除 `O-React` 与非根 fiber 的撤除（`Dynamic.v` 开头列出的范围）；
3. `CN` 只在 `SInv`、`SLInv` 之下全且单值（`cn_total`、`cn_fun`），而撤除非根 fiber 会破坏 `SLInv`。

能否把 CN 用在**每一步**上，代替方案 A 里的 β？fiber 名可以，pid 也大致可以（用"拥有者的规范名加键"），但 token 会存进服务状态（例如事件总线的监听器 id），要给它找规范名就很别扭；而且每一步都要背上 `SLInv`。不划算。

**取舍。** 主线用方案 A。方案 C 可以作为一个早期的、只谈终态的里程碑；也可以在方案 A 完成后，作为推论把 β 与 CN 对齐（静止时 β 恰好关联规范名相同的 fiber），把结论接到 `AgreeL` 的说法上。

#### 2.2 token 进入服务状态的问题

`run a t s` 直接拿到 token t。第一版的 `OpR` 在两侧用**同一个** t，有了 β 之后两侧的 t 不同。两种办法：

- **(i) 假设 token 无关。** `Dynamic.v` 已经把它作为假设 `HTI`：`run a t s` 与 `run a t' s` 的结果 ≃ 且输出相等。这对 ≃ 已经抽象掉 token 的服务成立。最省事，第一步用它。
- **(ii) 让 R 以 token 双射为下标。** `R β s1 s2` 关于 β 单调；`OpRβ a1 a2 := ∀ β t1 t2 s1 s2, (t1, t2) 未被 β 使用 → R β s1 s2 → 结果在 β ∪ {(t1, t2)} 下相关`。这正是 Kripke 逻辑关系的形状（同目录下的 A10d Hur 2012、A10f Ahmed 2009，本次未读）。服务的状态里真正存 token 时（监听器 id 可以与 token 绑定），只能走这条路。

#### 2.3 私有键的状态

私有键上的状态别人看不见，但它的输出会影响 c0 自己的分支。分两种情况：

- 两侧都有这个私有键，并且私有操作一一对应（对应图 C）：给一个**耦合关系** Rp（数据精化），私有操作对 Rp 满足 `OpR`；
- 只有一侧有私有操作（对应跳过构造子）：要求该侧私有状态满足一个不变式 Ip，私有操作在 Ip 下不失败并保持 Ip，跳过构造子的续体对一切输出都相关（`∀ o`）。

两种情况下，私有操作都不能以别人可见的方式失败。即使失败，也要求两侧以同样的 z 失败，而这在"只有一侧做"时无法满足，所以干脆要求不失败。

#### 2.4 为什么不需要 prophecy

Abadi–Lamport 的第二种情况，以及 Lynch–Vaandrager 的 backward simulation 与 prophecy relation，是为"规范一侧**提前**做出不确定选择"准备的。本演算里的不确定性只有两种来源：

- **调度标签**：它们是外部动作，在 B、C 图里两侧在**同一时刻**对应。新名字也在这一时刻成对加入 β，不需要事先猜测；
- **内部步的时机**：每个 fiber 的程序是顺序的，内部步做什么由该 fiber 自己的程序决定；追平时另一侧走的内部步也由它自己的程序决定，同样不需要猜。

所以两个方向都用前向模拟（Lynch–Vaandrager §3.2 加 §6）就够了，β 就是所需的历史信息（对应 §5.1：forward simulation 是 history relation 再接 refinement）。如果以后允许"一侧在公开步**之前**先抽了一个后来才公开的名字"，比如私有地预先创建、稍后再暴露的东西，就可能需要 prophecy。现在的语法里没有这种构造。

### 3. 建议的证明结构

#### 3.1 分三期

**S0：带 β 的同形状版本。** 把 `Subst.v` 改写成携带 β，并把 `OpR` 换成 2.2 节 (i) 或 (ii) 的形式。程序关系仍是 `ProgR`，没有跳过；取 β 为恒等即可还原 `step_rel`。这一期的价值在于把改名的基础设施搭起来，并用已有证明的骨架检验它。

**S1：私有操作的跳过（对称）。** `ProgS` 加入 `skipL`、`skipR`（私有键上的 `POp`），`AccS` 加入私有 `UOp` 项的跳过；证明 star 图与翻转引理；把结论推到执行，并推出各推论。

**S2：私有 provide 与纯读取。** 加入私有 `PProvide` 的跳过（pid 不进 β），以及满足 1.2 节限制的纯读取跳过。

#### 3.2 主要定义（示意）

```coq
(* 部分双射，单调增长 *)
Record PBij := { bij : nat -> nat -> Prop;
                 bij_fun : forall a b b', bij a b -> bij a b' -> b = b';
                 bij_inj : forall a a' b, bij a b -> bij a' b -> a = a' }.

Inductive ProgS : Prog -> Prog -> Prop :=
| PS_Done | PS_Fail
| PS_Op    k a1 a2 κ1 κ2 : PubOrPrivOpR k a1 a2 -> (forall o, ProgS (κ1 o) (κ2 o)) -> ...
| PS_Prov  ... | PS_Spawn ...
| PS_skipL k a κ P2 : PrivK k -> SafePriv a -> (forall o, ProgS (κ o) P2) -> ProgS (POp k a κ) P2
| PS_skipR k a P1 κ : PrivK k -> SafePriv a -> (forall o, ProgS P1 (κ o)) -> ProgS P1 (POp k a κ)
(* S2: | PS_provL | PS_provR | PS_readL | PS_readR *).

Inductive AccS (β : PBij) : list Undo -> list Undo -> Prop :=
| AS_nil  : AccS β [] []
| AS_cons u1 u2 a1 a2 : UndoRβ β u1 u2 -> AccS β a1 a2 -> AccS β (u1 :: a1) (u2 :: a2)
| AS_skipL u a1 a2 : PrivItem u -> AccS β a1 a2 -> AccS β (u :: a1) a2
| AS_skipR u a1 a2 : PrivItem u -> AccS β a1 a2 -> AccS β a1 (u :: a2).

Record Rel (β : PBij) (γ1 γ2 : State) : Prop := {
  r_wf1 : WF prog1 γ1;  r_wf2 : WF prog2 γ2;
  r_dom : (* β 只关联两侧各自 next 以下的名字 *) ...;
  r_fib : (* β 在现存 fiber 上是双射，对应 fiber 按 FibRβ 相关 *) ...;
  r_bind_pub  : forall k, ~ PrivK k -> optR (BindRβ β) (binds γ1 k) (binds γ2 k);
  r_bind_priv : forall k, PrivK k -> PrivBindR β (binds γ1 k) (binds γ2 k)
}.
```

#### 3.3 定理

1. **派生量在 β 下一致**：`visible`、`resolve`（pid 经 β）、`target`、`target_is`、`resolves`、`relied`、`held`（私有项不影响）、`has_child`、`conflict`。
   要注意 `relied`、`has_child`、`conflict` 都对 `names γ = seq 0 (next γ)` 作 `existsb`，两侧长度不同，`Subst.v` 的 `names_rel` 不再成立。要先证"`existsb` 遍历 names 等价于存在一个现存 fiber"（用 `WF.wf_names`），再用 β 在 fiber 上的双射性搬过去。
2. **更新保持关系**：与 `Subst.v` 的 Updates 一节对应，外加 `rel_extend`（把 (next γ1, next γ2) 加进 β）以及单侧 `bump` 的引理。
3. **私有步的单侧引理**：一侧走内部步，另一侧不动，`Rel` 保持，度量下降（图 A）。
4. **追平引理** `catch_up`：对 `ProgS`、`AccS` 的跳过推导作归纳，另一侧可以走 τ* 到达一个对 c0 的某个 fiber "对齐"的状态，`Rel` 保持。
5. **主图** `step_sim`（Leroy 定义 12 的形式）：
   ```
   Rel β γ1 γ2 -> step prog1 γ1 ℓ1 = Some γ1' ->
     (internal γ1 ℓ1 /\ Rel β γ1' γ2 /\ μ γ1' < μ γ1)
     \/ exists γ2m ℓ2 γ2' β', TStar prog2 γ2 γ2m /\ step prog2 γ2m ℓ2 = Some γ2'
            /\ LabelR β' ℓ1 ℓ2 /\ Incl β β' /\ Rel β' γ1' γ2'
   ```
   内部步对内部步的对应（两侧各有一个彼此对应的私有操作）属于第二种情形。
6. **翻转** `rel_flip`；由此得到反方向的 `step_sim`。
7. **提升到执行**：定义带外部迹的执行 `RunT prog γ tr γ'`（τ 步不进迹）。`run_sim`：Rel β γ1 γ2 ∧ RunT prog1 γ1 tr1 γ1′ → ∃ β′ ⊇ β, tr2, γ2′，RunT prog2 γ2 tr2 γ2′ ∧ tr1 与 tr2 逐项 `LabelR β′` 对应 ∧ Rel β′ γ1′ γ2′。初态：`Rel ∅ init init`。
8. **推论**：失败精确对应；共享键上 `Indist`；静止与落定在追平后对应；`subst_one` 的不同形状版本（只换 c0 那一行，其余行自反）；一个实例，例如在一个插件里加一次私有计数器更新，或者删去一次结果不用的读取。

#### 3.4 规模估计

| 部分 | 估计行数 |
|---|---|
| β 的基础设施、`existsb`/names 的转换、标签改名 | 300–400 |
| 派生量在 β 下一致（含 held/relied 对私有项的引理，以及"私有 pid 无人解析"的不变式） | 300–450 |
| 更新、`load_step`、`undo_step` 的各个情形 | 500–700 |
| 主图、单侧私有步、追平 | 400–600 |
| 翻转、执行提升、外部迹 | 200–300 |
| 推论与实例 | 200–300 |
| **合计** | **约 1900–2750**（`Subst.v` 是 585 行） |

S0 约占三分之一。S0 的结果单独也有用：它说明名字本身不影响执行。

#### 3.5 主要风险

1. **遍历 `names` 的派生量**（`relied`、`has_child`、`conflict`）：两侧 `next` 不同，要重写成对现存 fiber 的存在量化，并处处依赖 `WF`。第一版证明完全不需要不变式，这一版需要，所以 `WF` 在两张表上的保持也成了前提（`Preservation.v` 有，但要对 prog1、prog2 各用一次）。
2. **token 进入服务状态**：`HTI` 不成立的服务要用 2.2 节 (ii) 的 Kripke 式 R，`OpR` 与 `wb_opr` 都要重写。
3. **共享键上的纯读取**：失败时刻与读取时刻都可观察，只能在 1.2 节的限制下删去；放宽需要另想办法。
4. **私有操作的失败**：必须假设不失败（不变式 Ip）。这是一条对插件程序的义务，要检查它在 EDSL 改写的实例里是否现实。
5. **内外之分依赖状态**：`LStep n` 在两侧可能含义不同。所以外部迹必须定义在分类后的迁移上，不能再像第一版那样直接比较原始标签表。
6. **结论变弱**：`quiet`、`settled` 只在追平后对应；`run_same_labels` 不复存在，换成外部迹模 β 相等。要在 PROPERTIES 里把 P1 的陈述改成这种形式。
7. **卸载中途**：`ORestart`、`LDivert` 可能发生在私有块中间，`AccS` 必须允许两侧各自多出私有项，并在 `LUndo` 的情形里处理"一侧的表头是私有项、另一侧不是"。`held` 不受私有 `UProv` 影响这一点要单独证明，依赖"view 里的 pid 只来自 deps 中的键"这条不变式。如果现有 `WF` 里没有这一条，就要新增并证明它被保持。
8. **私有 provide 与 provs**：若只有一侧真正 provide 私有键，两侧的 `provs` 仍应相同（`conflict` 是静态地按 provs 判定的）。所以要求组件声明不变，只放宽程序体。
9. **与汇总定理前提的衔接**：`Covers`、`ConfHyps` 讲的是程序可能相遇的操作对，与第一版一样，这一版也不处理（PROPERTIES 1.7 节"还没做的"第 2 条）。

---

## 结论摘要

- 模拟的种类：Leroy 定义 12 的 star 图，加上对称关系与翻转引理，相当于 Namjoshi 的 well-founded bisimulation 用于本演算。内部步是 c0 自己 fiber 的私有 `LStep`、`LUndo`（判定依赖状态）。度量可选：本演算里内部步序列必然有限，追平靠 `ProgS` 的归纳结构，所以度量只为以后转移无穷执行上的性质做准备。
- 保持什么：失败与共享键状态精确保持；静止、落定只在另一侧追平之后对应；外部迹在 β 下相等。不需要 backward simulation 或 prophecy，因为所有选择都是外部的、同时对应的。
- 改名：在关系里携带一个单调增长的部分双射 β（方案 A），只关联公开取得的名字；token 先用 `HTI` 处理，必要时把 R 改成以 β 为下标。AL 式 history 字段（方案 B）等价但改动面大；只在静止状态用 CN 对齐（方案 C）便宜但太弱，适合作为里程碑或最后的推论。
- 结构：S0 带 β 的同形状版本，S1 私有操作的跳过，S2 私有 provide 与纯读取；合计约 1900–2750 行。最大的风险是遍历 `names` 的派生量要改用 `WF`，以及 token 进入服务状态。
