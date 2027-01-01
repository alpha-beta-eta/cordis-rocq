# 表示独立与程序等价：A 组精读笔记

2026-12-13。目的：为 P1（可替换性，`docs/properties/PROPERTIES.md` 第 1 节）的第二版找定义。具体问题是：两个插件组件**什么时候算等价**，尤其是它们用不同的表示保存私有状态、私有步骤的数目也不同的时候。

我们这边的出发点（读过的代码）：

- `theories/Calculus.v`：组件 = `deps`、`provs`、`body : Prog`、`reacts`；`Prog` 只有 `POp k a κ | PProvide k s P | PSpawn c P | PDone | PFail` 五种形状，κ 是 Rocq 层的函数 `Out -> Prog`；一个服务 Σ 服务所有键，状态用 `st_eq`（≃）比较；`run a t s` 给出后继状态、逆和输出，t 是取自全局计数器 `next` 的令牌。
- `theories/Subst.v`：第一版 P1，一步对一步。R 是参数；`OpR`、`ProgR`（同形状）、`CompR`（deps、provs、reacts 相同）；`Rel` 要求 `next` 相同、每个 fiber 逐项相关、每个键的绑定 pid 与拥有者相同而状态 R 相关；`step_rel` 等。
- `theories/Observe.v`：`Indist`（测试词下不可区分），引理 32 的两半 `indist_admissible`、`admissible_indist`：Indist 是最粗的可容许等价。
- `load_step` 的 `POp` 分支：fiber n 能在键 k 上做操作，当且仅当 k 在它的 `deps` 里（按视图解析），或者 k 的绑定归 n 所有。所以**一个组件提供、而表里没有别的组件在 deps 里声明的键，只有拥有者能操作**。这是本笔记的出发点。

阅读程度在每篇开头标明。**节号、定义号、定理号都照原文；OCR 不清的地方另外注明。**

---

## 一、逐篇笔记

### A04 Mitchell 1986，Representation Independence and Data Abstraction（POPL'86）

**阅读程度**：全文读过。PDF 是扫描件，OCR 质量差：第 3、4 节（SOL 的语法、类型规则、环境模型）只粗看；第 2、5、6、7 节逐段读过，公式有缺字的地方在下面注明。

**等价概念**：观察等价。对一阶结构（§2.2）：两个结构对每个闭的整数项给出相同的值。对用户定义的抽象类型（§2.3）："multiset context" `abstype s with empty, insert, count is * in N`，两个实现 P、Q 放进任一这样的上下文，得到的意义被逻辑关系 𝓡 关联（𝓡 在 int 上是恒等）。

**关键定义与结论**：

- §2.2 Lemma 1：存在同态 h : 𝔄 → 𝔅 则观察等价。随后用两个反例说明逆命题不成立：(i) 有不可定义的"垃圾"元素；(ii) 两种 multiset 表示（〈元素，计数〉对的链表；长度 10 的计数数组加一张其余元素的表）观察等价，但两个方向都没有同态，因为一边相等的元素在另一边不相等。结论："The correct correspondence between observationally equivalent implementations involves relations."
- §2.2 Lemma 2：multiset 的两个结构观察等价，当且仅当存在关系 R^s ⊆ s^𝔄 × s^𝔅，使 R^s(a,b) ⊃ R^s(insert x a, insert x b) 且 R^s(a,b) ⊃ count x a = count x b。（OCR 丢了一行，按上下文应当还有 empty 相关这一条。）
- 一阶逻辑关系的定义（§2.2 末）："R relates the sorts of 𝔄 and 𝔅 in such a way that every function f interpreted by 𝔄 and 𝔅 maps related arguments to related results." Lemma 3：项的意义相关（基本定理的一阶形式）。
- §2.3 Lemma 4：P、Q 关于 𝓡 观察等价，当且仅当存在 R^s ⊆ s_P × s_Q，使 𝓡 ∪ {R^s} 是扩展结构 𝔄⁺、𝔅⁺ 上的逻辑关系。即"观察等价 ⇔ 操作之间存在对应"。扩展结构的做法是给表示类型另拷一份，这样 R^s 可以与表示类型原有的关系不同。
- §5.2 Theorem 6（∀∃ 演算逻辑关系的基本定理）：相关环境下，任何项的意义相关。§6.1 由它加替换引理推出：相关的两个实现被任何程序观察都给出相同结果（可靠性方向）。
- §6.3 Theorem 7（OCR 把小节号印成 "5,3"，正文前面写的是 "We will prove this in Section 6.3"）：两个包 `Inj a₀ c`、`Inj b₀ d` 在存在类型上相关，当且仅当在扩展模型上存在逻辑关系 𝒮，使 c、d 相关，并且 𝒮 在原有类型上与 𝓡 一致。注意 a₀、b₀ 本身不必被 𝓡 关联。
- §7：Theorem 6 说相关的实现不可区分，Theorem 7 说只要操作对应就相关，"it seems fair to conclude that SOL is type secure"。作者自己提出的开放问题："P and Q may be observationally equivalent if we decide to keep all other declarations fixed, but P and Q may become observably different when some other declarations are changed."

**前提**：类型规则 (AB.2) 抽象类型名不出现在 N 的其他自由变量的类型中；(AB.3) 抽象类型名不出现在 N 的类型中（表示不外泄）。作者明说 Theorem 6、7 依赖 (AB.3)。没有状态，没有递归（纯 ∀∃ 演算的模型论结果）。

**机械化**：无（1986 年的纸面证明）。

**对我们的意义**：Lemma 2/4 正是我们要的形状。"关系只需要被包自己的操作保持"对应"私有键上的关系只需要被拥有者自己的操作保持"。(AB.2)/(AB.3) 对应我们需要的**作用域纪律**：私有键不能出现在其他组件的 deps（也不能出现在其他组件的 provs）里。§7 的开放问题在我们这里同样存在：一个键是否私有取决于整张组件表，所以私有性必须写进组件的接口，并且作为对上下文的限制，不能事后从表里推出来。

---

### A10f Ahmed, Dreyer, Rossberg 2009，State-Dependent Representation Independence（POPL'09）

**阅读程度**：§1–§4 全文读过；§5.1–5.5、5.7、5.8 读过；§5.6（Callback with Lock）只看了开头；§6 读过。

**语言**：Fµ!，带非直谓多态、存在类型、同构递归类型、ML 式一般引用（引用可以存高阶值）。

**等价概念**：Definition 2.1（§2.1）上下文近似与上下文等价："for any well-typed program context C with a hole of the type of e1 and e2, the termination of C[e1] implies the termination of C[e2]"；等价是两个方向的近似。

**动机（§1.1）**：生成式 ADT。Symbol 函子用 `size` 与 `table` 两个引用实现符号表，抽象类型 t 的合法值是 1..!size。这个关系**随状态增长**："the relational interpretation we wish to assign to S.t depends on the current values stored in S's local state"。

**关键定义**：

- §3.2 世界与岛："Worlds in turn are constructed as a separating conjunction of smaller worlds ⟨w1, . . . , wn⟩, sometimes called islands, where each island is a relation that 'concerns' a disjoint piece of the store." 分配新存储时可以往世界里加一个新岛，因为新位置是新鲜的，只要不把它们公开，其他代码就破坏不了这个岛的不变式。
- §3.3 人口（population）与法则（law）："A population is a set of values that 'inhabit' an island and affect the definition of the store relation for that island. An island's population may grow over time ... we equip every island with an immutable law governing the connection between its population and its store relation." Symbol 的例子：V_n = {1..n}，ψ_n 要求两边 size 都是 n，L = {(ψ_n, V_n) | n ≥ 0}。
- §4 记号表：知识 η = (ψ, V, Σ1, Σ2)（存储关系、人口、两边各自关心的位置）；岛 w = (η, L)；世界 W = ⟨w1, …, wn⟩（有序列表，新岛只加在末尾，所以岛的位置可以当名字用）。
- Figure 3：世界扩展 ⊒：人口只增不减，关心的位置只增不减，法则不变，新岛只能加在末尾；Knowledge_k 要求 ψ 只依赖 dom(Σ1)、dom(Σ2) 上的内容；World_k 要求不同岛关心的位置不相交。
- Figure 4：值关系 V_n⟦τ⟧ρ、计算关系 E_n⟦τ⟧ρ、存储相关 s1, s2 :_k W。E 的形状：在 W 下相关的两个存储里，若左边 j 步算到值，则右边（步数任意）也算到值，且存在扩展的世界 W′ 使结果存储与值都在 W′ 下相关。引用类型 ref τ 不用专门机制，而是一个特殊岛 wref：人口为空，存储关系要求两个位置里的值在 τ 上相关。
- §3.4–3.5：存储关系要按世界参数化（因为高阶值存在堆里），这造成世界与关系的循环定义，用步数索引打破。

**主要定理**（§4.3）：Lemma 4.1（世界扩展下封闭），Theorem 4.2（基本性质：良类型项与自身逻辑相关），Theorem 4.3（相对上下文近似的可靠性）。**不完备**：§1.2 明说 "prove it sound (but not complete)"，§6 又说 "Like Ahmed's previous work, our logical relation is sound, but not complete"，并提到想沿 Ahmed–Blume 的路子做完备版本。

**例子要点**（§5）：5.1 名字生成器（计数器上界检查可删）；5.2 用 ref 当名字 vs 用整数：人口里记录 ⟨l, i⟩ 对，**用一个随时间增长的部分双射对应两边分配的位置**；5.3 双抽象：人口按来源分成两部分，记录调用历史；5.4 Koutavas–Wand 的 Cell 类，一个槽 vs 两个交替槽加标志位，岛在每次调用构造函数时加入，且之后不再变化；5.5 Pitts–Stark "awkward"：人口当作不可逆的标志位。做不了的：5.7 well-bracketed 状态变化（x 来回翻转），5.8 延迟发散。

**前提**：类型化语言；可靠性证明要 "store parametricity"（§4.3）。

**机械化**：论文没有提到机械化，证明在在线技术附录里。

**对我们的意义**：
1. "岛在分配时诞生、只关心自己那块存储、别人改不了"正好对应我们的私有键：`PProvide k s` 是分配，岛关心的就是 k 上的那个状态，别的组件碰不到 k。
2. 人口和法则解决的是**私有状态派生出的值流出模块**（类型 t 的值被客户拿着）以后，这些值的关系要随状态增长的问题。我们的演算里，操作的输出 `Out` 只进入拥有者自己的续延 κ，不流到别的组件；能流出的只有公共键上的状态。所以只要不允许"把私有表示里的值写进公共键"，就不需要人口；需要的状态依赖可以直接写在"程序位置 + 私有存储"这一对配置上（见第二部分）。
3. 5.2 的部分双射是我们一定会遇到的：私有步骤数不同时，全局计数器 `next` 发出的名字（fiber 名、pid、令牌）两边会错开，要用一个只增不减的双射对应起来。
4. 步数索引在我们这里不需要：服务状态是一阶的（我们的约定），`Prog` 是归纳类型，κ 是 Rocq 函数，没有存进存储的程序。

---

### A10d Hur, Dreyer, Neis, Vafeiadis 2012，The Marriage of Bisimulations and Kripke Logical Relations（POPL'12）

**阅读程度**：§1–§6 全文读过；§7 只看了 7.1 的开头（例子的形式证明没读）；§8 读了引理 6 及其后的前几段；§9 大部分读过；§10 读过。

**等价概念**：Definition 1（§2）上下文等价：任意良类型闭上下文 C、任意堆 h 下，C[p1] 与 C[p2] 同时发散或同时不发散。§3 还给了另一种刻画："contextual equivalence ... as the largest adequate congruence relation"。

**关键定义**：

- §3 全局知识与局部知识：局部知识 L 是"我们要在证明里验证的那些等价"；全局知识 G 是"世界上所有等价"。函数参数从 G 里取。关键一步："we don't try to define the global knowledge at all; instead, we take G to be a parameter of our model!" 并且 G 可以含垃圾（例如 (int→int, 4, tt)）。
- Figure 4（λµ）：LK = 关于 G 单调的映射 L : VRelF → VRelF；GK(L) = {G | G ⊇ L(G)}。
- Figure 5：E(G)(τ) 是余归纳定义的，三种情形：两边都发散；两边都算到在 G 下相关的值；两边都在若干步后停在 K_i[f_i v_i]，f、v 在 G 下相关，且续延 K1、K2 相关（K(G)：对 G 相关的值代入后 E 相关）。`consistent(L)`：L 声称等价的函数，对 G 相关的参数 β 归约后 E 相关。Γ ⊢ e1 ∼ e2 : τ 定义为存在一个一致的 L。
- Lemma 1（一致性对并封闭），Lemma 2（续延复合），Lemma 3（外部调用：只需对 G \ L 里的函数用第三种情形），Lemma 4（充分性），Theorem 5（λµ 的可靠性：∼ 包含于上下文等价）。
- §5 状态转移系统（取自 Dreyer 等人的 KLR）：抽象状态各自带一个物理的堆关系；两个前序：私有（完整）转移 ⊑ 与更小的公开转移 ⊑pub。"the private (or 'full') transition relation includes all legal state transitions, while the smaller, public transition relation governs the legal transitions that function calls can make (when their behavior is viewed extensionally)." well-bracketed 例子靠这一区分。
- Figure 9：世界 = (S, ⊑, ⊑pub, N, L, H)：状态空间、两个前序、拥有的抽象类型名、状态到局部知识的映射、状态到堆关系的映射。L 关于 ⊑ 单调；**H 不必单调**（"since a module's local state is hidden from the environment, there is no reason to require that heaps related in one state will continue to be related in future states"）。
- Figure 10：引用类型由专门的世界 Wref 解释，其状态是位置的有限部分双射（带类型），只增不减。
- Figure 11：提升 w↑ 与分离合取 w1 ⊗ w2。Figure 12：E_W(G)(s0, s)：函数体端到端的效果必须是从 s0 出发的公开转移；在外部调用处续延要对任意公开后继状态 s″ ⊒pub s′ 和任意更大的 G′ 都相关；定义里对帧堆量化（语义版帧规则）。

**主要定理**：λµ 上的可靠性（Theorem 5），完整 Fµ! 的性质与可靠性"extend naturally"，细节在附录。传递性：Lemma 6（λµ）；完整 Fµ! 的传递性留待后续论文。**没有完备性结论**；§9 说 RTS 不验证 η 等价，依赖 η 的例子（如 syntactic minimal invariance）做不了，所以不完备。

**机械化**：§10 "We have mechanized the metatheory of RTSs in Coq"。

**对我们的意义**：
1. 第三种情形（"两边都卡在相关的外部调用上，续延对任意相关结果相关"）几乎就是我们对公共操作该有的定义：公共键上的操作就是"外部调用"，结果由环境（别的插件交错进来改过的公共状态）决定，续延要对所有相关的结果都相关。我们这里没有高阶参数，所以 G 不需要参数化：相关结果就是 `Indist` 下相关状态给出的输出。
2. 公开/私有转移是为**重入**准备的：外部调用期间，环境可能回调本模块、改动本模块的局部状态。我们的组件体里没有重入（反应处理器是表里的另一行、另一个 fiber，按作用域纪律它碰不到本组件的私有键），所以第一阶段不需要公开/私有之分。如果以后允许"一组行共享私有键"（插件 = 多个组件），处理器的交错就是重入，这时公开/私有转移才有用。
3. "H 不必单调，因为局部状态对环境隐藏"与我们的情况一致：私有键的关系可以任意依赖当前私有状态。
4. Wref 的部分双射 = 我们需要的名字双射。

---

### A10e Koutavas, Wand 2006，Small Bisimulations for Reasoning About Higher-Order Imperative Programs（POPL'06）

**阅读程度**：§1 读过；§3–§5 全文读过；§6.1、6.3 读过，6.2 粗看；§7 读过；§8 读了与 Pitts–Stark 比较的一段；§2（语言）与附录没读。

**语言**：无类型 λ 演算加显式存储，所有值（包括高阶值）可存。

**等价概念**：Definition 3.1 标准上下文等价：任意存储 s 与上下文 C，⟨s, C[e]⟩ 与 ⟨s, C[e′]⟩ 同时终止。Theorem 3.2（值限制）把开表达式归结为闭的 λ 值。

**关键定义**：

- Definition 3.3：值关系 = 闭值对的集合；Definition 3.4：R* = 把 R 相关的值填进不含位置的公共上下文 d 得到的表达式对。
- Definition 3.7："A state is a triple (s, s′, R), where s and s′ are stores, and R is a value relation." 作者说这些状态类似 Kripke 结构的状态。
- Definition 3.8：上下文等价 ≡ 定义为满足条件的**最大**状态集：存储对位置封闭；R 里的值只提到已分配的位置；(e, e′) ∈ R* 则两边同时终止。要点：上下文只能通过 R 里的值访问位置，"any location l not mentioned in R is inaccessible"。Theorem 3.10：≡ 与 ≡std 一致。
- §4 从"直接证明上下文等价"里抽出证明义务，Definition 5.1（k 近似）、5.2（归纳假设 IH^L_X(k)、IH^R_X(k)）。
- Definition 5.3（bisimulation）八个条件：1–2 良构；3 相关值顶层构造子相同；4 常量相等；5 元组逐项；6 任意新鲜位置对 (l, l′) 加入后仍在 X 中；7 相关位置的内容相关（读）、写入相关值后仍在 X 中（写）；8 相关的 λ 应用于 R*_val 中的参数时，**在归纳假设 IH_X(k) 之下**满足 k+1 近似。

**主要定理**：Theorem 5.4（完备性：≡ 本身是 bisimulation），Theorem 5.5（可靠性：任何 bisimulation 包含于 ≡），Theorem 5.6（最大 bisimulation 存在且等于上下文等价）。完备性几乎是白送的：因为 ≡ 本来就定义成"最大的状态集"，只需验证它满足八个条件（附录 A.3）。

**例子**（§6）：6.1 局部存储分配不可观察（λg.νx.g ≡ λg.g）；6.3 一个槽的 Cell 与两个槽加计数器的 Cell：bisimulation X 把每个对象的私有位置 l 与 (l′1, l′2, l′p) 对上，"These locations are not themselves going to be related in the eventual bisimulation (since they are not accessible by the context), but their setter and getter procedures will."

**与 Sumii–Pierce 的差别**（§7）：允许"up-to 上下文"的封闭条件；条件 8 的参数只取自 R*_val，不必加新位置；以及在条件 8 里放进对推导高度的归纳假设，用来处理"把参数在内部调用"的高阶函数。

**机械化**：论文没有提到。

**对我们的意义**：这是最接近我们需要的写法。状态三元组 (s, s′, R) 换成我们的"(私有存储₁, 私有存储₂, 两边程序位置)"；"上下文只能通过 R 访问位置"换成"别的组件只能通过 deps 访问键"；6.3 中私有位置本身不相关、只有通过它们的操作可观察，正是私有键的情形。条件 8 的归纳假设技巧我们用不上（没有环境传进来的高阶函数），但"把完备性做成定义的直接推论"这一点值得照搬（见第二部分问题 2）。

---

### A10j Sumii, Pierce 2007，A Bisimulation for Type Abstraction and Recursion（JACM 版）

**阅读程度**：§1–§4 全文读过；§5.1、5.4 读过，5.2、5.3、5.5 只看了标题与片段；§6 没读；§7 读了条件 2′ 一段；§8 没读；§9 读过；附录没读。

**语言**：按值调用的 λ 演算，带全称、存在、递归类型；**无状态**。

**等价概念**：Definition 2.5，广义上下文等价 ≡：二元组 (Δ, R) 的集合，满足 (A) Δ ⊢ R（良类型）与 (B) (Δ, R)° 中任意一对都同时收敛。其中 Definition 2.1 具体化环境 Δ = {(α, σ, σ′)}（抽象类型 α 在两边分别由 σ、σ′ 实现）；Definition 2.2 带类型的值关系 R = {(V, V′, τ)}；Definition 2.4 (Δ, R)° = 把 R 相关的值放进以 α 为抽象类型的公共项 D。

**关键观察**（§1、Example 2.10）：bisimulation 必须是**关系的集合**而不是一个关系，因为两个各自正确的知识 R1、R2 的并不一定正确："the union of two 'valid' Rs is not always a valid R"。Example 2.10：Δ = {(α, int, bool)} 下 (1, λx.x=0) ≡ (true, λx.¬x)，(1, λx.x=0) ≡ (false, λx.x) 也成立，但两者放在一起就不等价。这也自然地解释了存在类型的生成性（打开同一个包两次得到不相容的内容）。

**关键定义**：Definition 3.1 bisimulation：(Δ, R) 的集合 X，满足 (1) Δ ⊢ R；(2) 相关函数作用于 (Δ, R)° 中的参数时同时收敛，结果加入知识后仍在 X 中；(3) 类型应用同理；(4) 相关的包：要么扩展 Δ 后内容加入 R，要么已有相同实现的 β；(5)–(7) 元组、注入、fold。最大 bisimulation ∼ 是所有 bisimulation 的并。作者特别指出它"may be reminiscent of Kripke logical relations ... but our bisimulation is not monotone about R"。

**主要定理**（§4）：Lemma 4.1（完备性 ≡ ⊆ ∼，验证 ≡ 满足各条件即可），Lemma 4.3/4.4（基本性质两部分，对求值推导归纳），Corollary 4.5（可靠性 ∼ ⊆ ≡），**Theorem 4.6：∼ = ≡**。§7 的条件 2′ 加入对推导高度的归纳假设（与 Koutavas–Wand 同源），仍然可靠且完备。

**例子**：5.1 (int, 1, x=0) vs (bool, true, ¬x)；5.4 计数器对象，状态 n 与 −n 对应（R 里有 (n, −n, st)）。

**前提**：无状态；§9 把状态列为未来工作（"it would be possible to treat state by passing around the state throughout the evaluation of terms and their bisimulation"）。

**机械化**：无；§9 说 "some mechanical support would be useful"。

**对我们的意义**：
1. "知识只增不减、在每个知识状态下检查一步"这一结构，对应我们"在每个公共事件后，关系仍然成立"。
2. "关系的集合"是为两件事准备的：抽象类型的值流向上下文，以及生成性。我们没有值流向上下文，生成性只出现在名字上，所以一个关系（加一个名字双射）就够，不必用集合。
3. 计数器 n vs −n 是我们第一阶段（同形状、按键索引）就能覆盖的例子。

---

### A09 Devriese, Birkedal, Piessens 2016，Reasoning about Object Capabilities with Logical Relations and Effect Parametricity（EuroS&P'16）

**阅读程度**：§1 读过；§2 读到 Theorem 1 与 Example 1（§2.1 全文，§2.2 只看了 Theorem 2 的位置）；§3 读了 Kripke 世界、未来世界、公开未来世界、Theorem 3；§4 读了开头、4.2 开头与 4.3 的证明草图片段；§5–§7 没读；§8 读过。

**性质**：这是**一元**逻辑关系（谓词，不是关系），刻画能力安全，不是程序等价。§8："In the TR, we discuss how our techniques generalise to relational rather than unary properties."

**关键定义**：

- §2.1 效应解释 (µ, ρ) 与可容许性公理 A-PURE、A-BIND、A-PRINT（形状就是单子的 return 与 bind，加上"能用的原始能力产生的效应是可接受的"）。Theorem 1（λout,FO 的基本定理）："For a valid effect interpretation (µ, ρ), Γ ⊢ e implies that for any γ ∈ ⟦Γ⟧µ,ρ, γ(e) is in E[µ Valµ,ρ]." Example 1：不持有 out 的代码不产生输出。
- §3 Kripke 世界：W = 岛名到岛的有限映射；岛 ι = (s, φ, φpub, H)：当前状态、转移关系、公开转移（φpub ⊆ φ，都自反传递）、状态到存储谓词的映射。"φpub represents an assumption about the available authority to modify the data structure." 例子：广告只能改它自己那棵子树（φpub），而 DOM 可以被别人任意改（φ）。
- 未来世界 ⊒：岛只增；状态沿 φ 可达；φpub 可以变大但不超过 φ（权限可以增加）。公开未来世界 ⊒pub：状态沿 φpub 可达，φpub 不变（"one does not have the authority to increase one's own authority"）。存储满足世界：可以切分成各岛的部分。
- Theorem 3（λJS 的基本定理）：良作用域项在满足 ⟦Σ⟧、⟦Γ⟧ 的世界中属于 E[µ JSVal]。不保证终止。
- §4 开头：IOstd 要求求值结束时存储满足某个**公开**未来世界。

**机械化**：论文没有提到；证明在技术报告里。

**对我们的意义**：
1. "岛的公开转移 = 当前代码拥有的权限"给出了比"私有/公共"二分更细的谱系：一个键可以只对别的组件开放部分操作（例如只能 push）。如果演算以后给每个键加"别人可用的操作集合 A_k"，公共键上的关系就只需要对 A_k 中的操作可容许，可以比 Indist 粗。这正是 Mitchell Lemma 4 的"关系只需被签名中的操作保持"。（策略本身已形式化，`KeyPolicy.v`，见 [INTEGRITY.md](../../properties/INTEGRITY.md) 第 3 节；用它放宽公共键上的关系没有做。）
2. 他们的能力安全基本定理与我们的键卫生（`load_step` 的解析规则）是同一类事实：没有权限就产生不了效应。我们的私有性论证就建立在这一条上。

---

## 二、对我们演算的回答

### 0. 事实整理：私有键在我们的演算里有多私有

从 `Calculus.v` 可以直接读出：

- 只有拥有者能在私有键上做操作（`load_step` 的解析规则）；别的组件、包括本组件 spawn 出的子组件和反应处理器（它们是表里的别的行、别的 fiber），都不行。
- 私有键的绑定在别处不可见：`visible`/`resolve` 只在别人的 `deps` 里查键；`conflict` 只看组件静态的 `provs`。所以只要别的行也不在 `provs` 里写这个键，私有绑定的存在与否别人看不出。
- 私有键的撤销项：`UProv` 不会被 `relied` 卡住（没人解析到它），`UOp` 的撤销对别人不可见。
- 操作输出 `Out` 只交给拥有者自己的续延 κ。别人能看到的只有：公共键上的状态、拥有者的生命周期形状与视图、它 spawn 了谁、它提供的公共键何时可见、卸载时对公共键的撤销。
- 但是**名字会泄露步数**：`POp`、`PProvide`、`PSpawn` 都调用 `bump`，令牌 `next γ` 交给 `run`。私有步骤多一步，之后全系统的 fiber 名、pid、令牌都错开一位。`EventBus` 的状态里存着令牌，比较用的是相等，所以公共事件总线上的状态会字面上不同。这一点 `Subst.v` 第一版通过"形状相同、`next` 相同"回避了。`SpawnConf.v` 的规范名 `CName` 用的是父亲的规范名加"第几次 spawn"（`SpawnAt` 只数 `spawns`），不受私有操作影响，可以拿来对齐 fiber 名；pid 与令牌还没有类似的东西。

### 问题 1：关系要不要按键索引、要不要依赖状态？候选定义

**结论**：

1. **按键索引是必要的，但不够。** 公共键的关系只能取 Indist（或 ≃）：上下文是任意一张表，表里的组件可以对公共键做任何操作，所以公共键上的关系必须对所有操作可容许，而 `Observe.v` 已经证明 Indist 是其中最粗的。私有键的关系只需被拥有者自己的操作保持（Mitchell Lemma 4 的形状）。但是"每个私有键一个关系、取乘积"表达不了**跨键的不变式**（Ahmed 的 Symbol 例子里 ψ 同时约束 size 与 table），也表达不了"一边把状态放在私有键里，另一边放在续延的闭包里"。所以私有部分的关系应当以**拥有者的一个实例**为单位：关联两边"程序位置 + 全部私有键的状态"这一对配置，而不是逐键关联。
2. **要依赖状态，但不需要会演化的世界。** Ahmed 的人口与法则、Hur 的状态转移系统、Devriese 的公开/私有转移，解决的是两种我们（第一阶段）没有的情况：私有表示派生出的值流向环境；环境在外部调用期间重入本模块、改它的局部状态。我们的组件体没有重入，输出不外流，私有存储只有拥有者会动，所以"世界"就是当前那一对配置本身，不变式由使用者选定的模拟关系直接表达（这已经是依赖状态的）。唯一需要只增不减的部分是**名字双射**（相当于 Ahmed 5.2 的部分双射、Hur 的 Wref）。
3. 如果以后允许"插件 = 若干行、共享一组内部键"（例如组件与它的反应处理器共享私有状态），处理器在任意时刻被编排输入触发，就构成重入，这时才需要 Hur/Dreyer 式的公开/私有转移。

**候选定义（文字版）。**

*接口与作用域纪律。* 组件 c 的接口是 `deps`、**导出的**提供键 `pub(c)`、`reacts`；其余提供键是内部键 `int(c)`。可替换性定理只对满足纪律的上下文成立：表中除 c 以外的行都不在 `deps` 或 `provs` 里提到 `int(c)`（Mitchell 的 (AB.2)/(AB.3) 的对应物）。c 与 c′ 接口相同；内部键可以名字不同、个数不同。

*局部配置。* c 的一个 fiber 在加载中时，局部配置是三元组 (P, σ, u)：剩余程序 P；内部键上的私有存储 σ；公共撤销表 u（累加器中涉及公共键的 `UOp`、公共键的 `UProv`、`USpawn`，按原顺序；涉及内部键的项去掉）。

*私有步与公共事件。* 私有步：在内部键上的 `POp`（对任意令牌）或在内部键上的 `PProvide`，它只改 σ（失败或冲突除外）。公共事件：公共键上的 `POp`、公共键上的 `PProvide`、`PSpawn c″`、`PDone`、失败（带错误种类）。

*组件模拟。* 局部配置之间的关系 S 叫组件模拟，如果每一对 (P1, σ1, u1) S (P2, σ2, u2) 满足：

- (不变式) u1 与 u2 逐项对应：同一个公共键、同一种项，`UOp` 的两个逆在 Indist 下 `FunR` 相关，`USpawn` 的子 fiber 在名字双射下对应。这样无论编排在哪一刻打断（divert、restart），两边卸载时对外的撤销都一致。
- (前进) 以下之一成立，并且定义是**归纳**的，保证私有步不会无限地只在一边走：
  - 左边能走一个私有步：对任意令牌，结果（成功后的新配置，或失败）都与右边当前配置相关；
  - 右边对称；
  - 两边都停在公共事件上，且事件匹配：同为公共键 k 上的操作时，对任意 Indist 相关的两个公共状态，两边同时失败或同时成功，后继状态 Indist 相关、逆 `FunR` 相关，输出满足某个关系 O，并且对所有 O 相关的输出，续延加上新撤销项后仍然 S 相关（输出**不必相等**，因为只有自己的续延看得见它）；同为公共键上的 `PProvide` 时初始状态 Indist 相关；同为 `PSpawn c″`（同一个 c″）；同为 `PDone`；同为失败且错误种类相同。

*组件等价。* c ≈ c′：接口相同，且存在组件模拟 S 使 (body c, ∅, []) S (body c′, ∅, [])。因为 `Prog` 是良基的树，所有满足条件的关系的并就是最大的组件模拟，可以直接定义成一个归纳谓词 `Sim : Prog × Store → Prog × Store → Prop`（带撤销表参数）。

*必须一致的观察（全局定理的结论）。* 对满足纪律的任意组件表与任意编排输入：一边的每次执行，在另一边都有一次执行，它对 c 以外的部分只差一个名字双射 π（只增不减），并且：

- c 以外的每个 fiber：组件、父亲（经 π）、撤除标记、生命周期形状、视图（pid 经 π）、程序相同，撤销项相关；
- c 的 fiber：生命周期形状、视图相同，公共撤销表相关；
- 每个公共键：绑定的 pid 与拥有者经 π 对应，服务状态在"令牌经 π 改名后 Indist"意义下相关；
- 内部键的绑定、`oplog`、内部键的 `inilog` 不比较。

标签序列两边不同：c 的私有 `LStep` 与私有撤销的 `LUndo` 在另一边对应零步（带停顿的模拟）。由此可得的推论与第一版相同：两边同时静止、同时落定、同时无失败。

**"不同的私有步数"在这里怎样体现。** 一边可以多读几次、把一个操作拆成两个、多维护一个私有键，另一边可以把同样的信息放在续延闭包里；这些都由"左私有步/右私有步"两条规则吸收。代价有两处：名字双射；以及停顿必须是有限的（由 `Prog` 的良基性白送）。

### 问题 2："另一半"（完备性）在这里是什么样子，对 ProgR 或其推广是否可能成立

**陈述。** 定义上下文等价 c ≈ctx c′：对满足纪律的任意组件表、任意编排输入，两边执行的观察（上面列出的那些）可以互相匹配。完备性是 c ≈ctx c′ ⇒ c ≈ c′。

**ProgR（第一版）不完备。** 反例：`POp k get (fun _ => P)` 与 `P`，k 是公共键，get 不改状态、逆是恒等。两者在任何上下文里不可区分（多出的一步只是停顿，名字错开由双射吸收），但形状不同，不是 `ProgR` 相关。按键索引的同形状版本也一样不完备。

**组件模拟的完备性，大概率在一个"可定义性"假设下成立。** 证明的思路照 Koutavas–Wand 的 Theorem 5.4 与 Sumii–Pierce 的 Lemma 4.1：证明"上下文等价的组件在局部配置上诱导出的关系"本身是一个组件模拟。需要的三样东西：

1. **服务层的完备性**：两个公共操作不满足"对 Indist 状态同败同成、后继 Indist"时，有一个测试能区分它们。这正是 `Observe.v` 的 `indist_admissible`（引理 32），已经有了。
2. **程序的确定性**：c 的行为是一棵"公共交互树"：把私有步全部执行掉以后，每个节点是一个公共事件，分支是环境给出的结果。私有步对令牌的依赖要处理（或要求私有操作不依赖令牌，或在定义中对令牌全称量化）。
3. **可定义性**：上下文必须能把 c 驱动到交互树的任一分支，也就是说，能构造公共键上的状态与交错，使 c 的公共操作得到任意给定的（可能的）结果；还要能在任意时刻打断 c，观察它的公共撤销表。若某个输出 o 没有任何上下文能产生，组件模拟仍要求 κ₁ o 与 κ₂ o 相关，而上下文等价不要求，完备性就会失败。所以有两种做法：要么假设服务是"可达的"（任何状态都能被某个组件序列构造出来，这对 `Services/` 里的具体服务可以逐个检验），要么把组件模拟里的"对任意 Indist 相关的公共状态"改成"对可达的公共状态"，后者让完备性更容易成立，但可靠性的证明需要一个可达性不变式。

另外要注意 Mitchell §7 的提醒：等价依赖于上下文的范围。我们的上下文范围由作用域纪律划定，纪律越严（不许别人提到内部键），可区分的上下文越少，等价越粗。

建议的证明顺序：先做可靠性（组件模拟 ⇒ 全局对应）；完备性作为第二步，并且仿照 Koutavas–Wand，把"组件模拟"定义成"最大的满足条件的关系"，这样完备性的证明就只剩逐条验证上下文等价满足条件。

### 问题 3：哪种技术在 Rocq 里最省

**按代价排序的建议。**

1. **立刻可做：按键索引的一步对一步版本。** 把 `Subst.v` 的 `R : St -> St -> Prop` 改成 `R : K -> St -> St -> Prop`；`PR_Op k` 用 `OpR (R k)`；`PR_Provide k` 要求 `R k s1 s2`；`BindR` 在键 k 上用 `R k`；`UndoR` 的 `UOp k` 用 `FunR (R k)`。改动的一处细节：`inilog` 按 pid 记，需要知道 pid 属于哪个键（可以从绑定读出，或让 `inilog` 同时记键）。再加上"输出关系"：`PR_Op` 允许续延在 O_k 相关的输出上相关，而不要求输出相等。前提改为：未改动的行在它能操作的每个键 k（deps 中的键与它自己提供的键）上使用的操作都满足 `OpR (R k) a a`；对私有键，这一条是空的（别人不在私有键上做操作），对公共键就是 R k ⊆ Indist。这一版不碰名字，`step_rel` 的证明结构几乎不变。它覆盖：Mitchell 的两种 multiset 表示（操作一一对应），Sumii–Pierce 的计数器 n 与 −n，以及"同样的步骤、不同的私有数据结构"。
2. **第二步：组件模拟 + 带停顿的全局模拟。** 局部的 `Sim` 是对 `Prog` 的归纳定义：没有步数索引（状态是一阶的，没有存进存储的程序），也不需要余归纳（`Prog` 良基，私有前缀有限）。全局定理沿用 `run_rel` 的形式，改为"一边每走一个标签，另一边走零个或一个标签"，对标签序列归纳即可。Koutavas–Wand 条件 8 的归纳假设、Sumii–Pierce 的关系集合、Hur 的全局知识参数 G、Ahmed 的人口与步数索引，在我们这里都不需要：它们分别为高阶参数、流向上下文的抽象值、高阶参数下的组合、高阶存储准备，我们都没有。κ 作为 Rocq 函数只意味着对输出全称量化，归纳谓词能直接处理（`ProgR` 已经这样做了）。
3. **名字问题是第二步的主要成本。** 三种做法：
   - (a) 关系里带一个只增不减的部分双射 π，并给服务加一个"改名作用"`rename : (nat -> nat) -> St -> St`，要求 `run` 对令牌改名等变。`EventBus` 满足它（对每个钩子的令牌作用 π）。代价是一个一次性的"步进对改名等变"引理，以及对每个服务检查等变性。
   - (b) 改演算，让名字与令牌不依赖全局交错：fiber 名改用 `SpawnConf.v` 的规范名（已有，且 `SpawnAt` 只数 spawn，不受私有操作影响），令牌改成"fiber 规范名 + 本 fiber 的公共操作计数"之类。这样私有步不再改变别人的名字。代价是改动 `Calculus.v` 及其上的大量证明。
   - (c) 只对"不看令牌"的公共服务陈述定理。最省，但排除了事件总线，而事件总线恰恰是我们最关心的服务。
   我的建议是 (a)：等变性是标准的名义技术，和 Ahmed 5.2、Hur 的 Wref 是同一个想法，而且只影响关系的定义，不动演算。
4. **以后再说：受限公共键。** 若给每个键加"别人可用的操作集合"（Devriese 的公开转移、Mitchell 的签名），公共键上的关系就只需对这些操作可容许，可以比 Indist 粗。这要求演算先能表达权限，不在 P1 的范围内。

---

## 三、一句话总结

在我们的演算里，私有键就是 Ahmed 的"岛"：在 `PProvide` 时分配，只有拥有者能碰，并且没有值外流、没有重入。所以表示独立不需要会演化的世界、步数索引或关系集合，只需要三样东西：一个关联"程序位置 + 全部私有存储"的归纳模拟关系，公共键上固定用 Indist，以及一个名字双射。建议先把 `Subst.v` 改成按键索引、允许输出不相等的版本（成本低），再做带停顿的组件模拟，名字问题用服务的改名等变性解决。完备性对 `ProgR` 不成立，对组件模拟在"上下文能产生任意公共结果"的假设下大概率成立，证法照 Koutavas–Wand 的 Theorem 5.4。
