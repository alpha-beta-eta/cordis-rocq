# P3 事件投递：四份文献精读笔记

目的：为 P3（[PROPERTIES.md](../../properties/PROPERTIES.md) 第 3 节）准备陈述。回答三件事：分布式广播与 pub/sub 文献里的各条投递保证，在插件事件订阅上对应什么，特别是订阅在重载中开始或结束时的边界；每条保证在演算里怎么陈述、先缺什么建模、属于哪一档；以及术语冲突。

四份文献：

- **B02** V. Hadzilacos, S. Toueg, *A Modular Approach to Fault-Tolerant Broadcasts and Related Problems*, Cornell TR 94-1425, 1994。
- **B03** P. Th. Eugster, P. A. Felber, R. Guerraoui, A.-M. Kermarrec, *The Many Faces of Publish/Subscribe*, ACM Computing Surveys 35(2), 2003（预印本）。
- **B05** Erlang/OTP Reference Manual, "Processes" 一章（master 分支的 `ref_man_processes.md`）。
- **B14** V. B. F. Gomes, M. Kleppmann, D. P. Mulligan, A. R. Beresford, *Verifying Strong Eventual Consistency in Distributed Systems*, PACMPL 1(OOPSLA), Article 109, 2017。

## 0. 读了什么、怎么读的

页码约定：B02 是扫描件，引用时写**印刷页码**（PDF 页码减 2）；B03 写预印本页码（与 PDF 页码一致）；B05 写节名与 md 文件行号；B14 写 `109:N`（与 PDF 第 N 页一致）。

| 文献 | 精读 | 略读 / 未读 |
|---|---|---|
| B02 | §1 引言；§2 模型（2.1–2.7，印刷第 3–7 页）；§3 广播规约全部（3.1–3.9，第 9–16 页），含 Theorem 1 及其证明；§3.11 不一致与污染（第 19–20 页）；§4 方法论（第 23–24 页）；§9 多播规约开头与 9.1–9.3（第 67–70 页） | §3.10 任意故障只扫了改动处；§5 的变换算法与正确性证明、§6–§8（点对点实现、共识、不可能性）、附录**未读** |
| B03 | §1、§2 基本交互模式、§3.3 通知（观察者模式）、§4.1 基于主题的订阅、§5.1 事件、§5.3 服务质量（持久、优先级、事务、可靠性）、§6 结论 | §3 其余兄弟范式、§4.2–4.4（基于内容、基于类型）、§5.2 传输介质只扫过 |
| B05 | Process Aliases、Process Termination、Signals（Sending、Receiving、Adding Messages to the Message Queue、priority messages）、Directly Visible Erlang Resources、Delivery of Signals、Irregularities、Links、Error Handling、Monitors | Process Creation、Registered Processes、Process Dictionary 未读；文件里出现 OTP 28 的优先消息，所以对应 OTP 28 及以后 |
| B14 | §1（109:1–3）、§4.3–4.4（109:9–10）、§5 网络模型全部（109:10–14） | Fig. 1 与 §3 扫过；§6–§9（RGA、计数器、OR-Set、相关工作）**未读** |

**OCR 问题。** B02 的 OCR 文本丢了几行：印刷第 9 页 §3 开头的第 (3) 条，第 14 页 Uniform Integrity 的定义行。这两页对照了页面图像，下文引文按图像订正。

**没有读到的相关文献。** reading-list B 组的 [1] Cachin 等的教科书和 [4] Baldoni 等的 pub/sub 形式框架都没有开放全文，本文没有读。动态成员下的投递（virtual synchrony、view-synchronous communication）不在 B 组，也没有读；第 2 节会说明它恰好是订阅边界问题在分布式里的对应物。

## 1. 四份文献说了什么

### 1.1 B02：广播规约的模块化定义

**模型。** 进程之间只经由 `broadcast` 与 `deliver` 两个原语通信（§3.1，第 9 页）。每条消息带 `sender(m)` 与 `seq#(m)`，"These fields make every message unique."（第 9 页）。故障分为崩溃、遗漏等，"If a process or a link commits a failure, we say that it is faulty; otherwise it is correct."（§2.3，第 5 页）。所以 correct 是一个**整次执行**上的性质：从头到尾都没出过故障的进程。

**Reliable Broadcast 的三条**（§3.1，第 10 页，原文）：

> Validity: If a correct process broadcasts a message m, then it eventually delivers m.
> Agreement: If a correct process delivers a message m, then all correct processes eventually deliver m.
> Integrity: For any message m, every correct process delivers m at most once, and only if m was previously broadcast by sender(m).

第 10 页紧接着说明：发送者有故障时，"either m is delivered by all correct processes or by none"。

**三种顺序**（第 10–13 页，原文）：

> FIFO Order: If a process broadcasts a message m before it broadcasts a message m′, then no correct process delivers m′ unless it has previously delivered m.
> Causal Order: If the broadcast of a message m causally precedes the broadcast of a message m′, then no correct process delivers m′ unless it has previously delivered m.
> Total Order: If correct processes p and q both deliver messages m and m′, then p delivers m before m′ if and only if q delivers m before m′.

- **FIFO 的措辞是"不许跳过"，而不只是"不许颠倒"。** 第 10 页专门批评了另一种写法（"all messages broadcast by the same process are delivered to all processes in the order they are sent"）：p 依次发出 m1、m2、m3，q 交付了 m1 和 m3 而永远不交付 m2，这种写法允许，作者的定义不允许，因为 "m3 was delivered without its proper context, namely m2"。动机是航空订票的例子：取消订票的消息不应送到还没"看到"订票消息的站点。
- **因果序**建立在 §2.7 的因果先行关系上（第 7 页）：同一进程内的先后、一条消息的广播先于它的交付、再取传递闭包。
- **Theorem 1**（§3.3，第 11 页）："Causal Order is equivalent to FIFO Order and Local Order." 其中 Local Order 是："If a process broadcasts a message m and a process delivers m before broadcasting m′, then no correct process delivers m′ unless it has previously delivered m." 第 12 页说明这个分解的用处：FIFO 和 Local Order 只涉及长度一和二的链，证明不需要归纳。
- **组合**（§3.9，第 16 页）：Reliable = Validity + Agreement + Integrity；FIFO / Causal Broadcast 再加对应的顺序；三者各自加 Total Order 得到 Atomic 版本。第 13 页指出 Atomic Broadcast 并不比 FIFO Broadcast 强：故障进程发 m 时出事、接着发 m′，正确进程可以只交付 m′。

**Uniform 版本**（§3.8，第 14–15 页）。普通版本对故障进程不加约束；uniform 版本把约束扩到所有进程，例如：

> Uniform Agreement: If a process (whether correct or faulty) delivers a message m, then all correct processes eventually deliver m.
> Uniform Integrity: For any message m, every process (whether correct or faulty) delivers m at most once, and only if m was previously broadcast by sender(m).

**不一致与污染**（§3.11，第 19–20 页）。即使只有良性故障，一个漏交付了消息的故障进程也会处在"不一致"状态；它接着广播的消息反映了错误状态，正确进程交付之后就被"污染"。作者的结论是 "even with benign failures, broadcasts can easily lead to the corruption of the entire system!"，而传统规约（包括 uniform 版本）都允许这种情形。防止污染的办法是"refusing to deliver messages from processes whose previous deliveries are not compatible with its own"。

**多播与静态组**（§9，第 67 页，原文）：

> We shall assume that groups are static, and that each process knows to which groups it belongs and the members of each of these groups. We shall not address the question of how these groups are formed, or how processes join or leave them. This is the group membership problem discussed in [Cri90a,RB91], and is outside the scope of this paper.

Reliable Multicast 的 Integrity 改成 "every correct process p delivers m at most once, and only if p is in group(m) and m was previously multicast by sender(m)"（§9.1，第 68 页）。FIFO 分 Global 与 Local 两种，区别在于跨组的消息之间是否也要保序（§9.2，第 68–69 页）。

### 1.2 B03：pub/sub 的分类

B03 是综述，没有形式定义，也没有定理。有用的是以下几处。

- **基本保证只有一句，并且带着例外**（§2，第 3 页）："Note that every subscriber will receive an event for every event conforming to its interest (obviously, failures might prevent subscribers from receiving some events)." `unsubscribe()` 只被描述为 "terminates a subscription"，没有说终止时在途的事件怎么办。
- **三种解耦**（§2，第 3–4 页）：空间（互不认识）、时间（"the publisher might publish some events while the subscriber is disconnected"）、同步（发布者不阻塞，订阅者经回调异步得到通知）。
- **观察者模式不算完全的 pub/sub**（§3.3，第 6 页）：订阅者直接向发布者登记，"Although publishers notify subscribers asynchronously, they both remain coupled in time and in space."
- **订阅主题就是加入组**（§4.1，第 8 页）："subscribing to a topic T can be viewed as becoming member of a group T, and publishing an event on topic T translates accordingly into broadcasting that event among the members of T."
- **持久**（§5.3.1，第 16–17 页）：分布式 pub/sub 一般不持久，"Unless the producer keeps a copy of each message, a faulty subscriber may not be able to get missed messages when recovering."
- **事务式消费**（§5.3.3，第 17 页）："If the consumer fails before committing, all messages are still available for re-processing after recovery." 这是"至少一次送达加事务"得到"效果恰好一次"的做法。
- **可靠性**（§5.3.4，第 18 页）："As events are generally not kept in the system for failed or disconnected (time-decoupled) subscribers, guaranteed delivery must be implemented by deploying dedicated processes that store events and replay them to requesting subscribers."
- **优先级**（§5.3.2，第 17 页）：两个订阅者可能以不同顺序处理消息，"because they process messages at different speeds, even though communication channels are FIFO"。也就是说，送达的顺序和处理的顺序是两回事。

### 1.3 B05：Erlang 的信号投递

- **唯一的顺序保证**（Delivery of Signals，第 497–512 行，原文）：

  > The only signal ordering guarantee given is the following: if an entity sends multiple signals to the same destination entity, the order is preserved; that is, if `A` sends a signal `S1` to `B`, and later sends signal `S2` to `B`, `S1` is guaranteed not to arrive after `S2`. Note that `S1` may or may not have been lost.

  同一段："If the receiver has terminated, the signal does not arrive"。这是允许跳过的 FIFO，正是 B02 第 10 页批评的那种写法。
- **运行时服务不保序**（Sending Signals 末尾）：一个服务由多个独立执行的实体组成，"the order between multiple signals sent from one service to one process is _not_ preserved. Note that this does _not_ violate the signal ordering guarantee"。顺序保证只对"同一个发送实体"成立。
- **别名失效时的边界**（Process Aliases，第 80–86 行，原文）：

  > When the alias has been deactivated, messages sent using the alias will be dropped before entering the message queue of the receiver. Note that messages that at deactivation time already have entered the message queue will _not_ be removed.

  边界画在"进入接收队列"这一刻：之后发来的丢弃，已经入队的保留。
- **监视与链接在接收时检查**（Receiving Signals）：`down` 信号 "Convert into a message if the corresponding monitor is still active; otherwise, drop the signal"；带 `link` 标志的 `exit` 信号在链接已失效时 "silently dropped"（Receiving Exit Signals）。判断看的是**接收时**的订阅状态，而不是发送时的。
- **离开通知在释放之后**（Sending Signals、Directly Visible Erlang Resources）：因链接发出的 `exit` 与 `down` 信号 "is sent after all _directly visible Erlang resources_ used by the process have been released"。
- **重复登记**（Links、Monitors）：链接是幂等的，"there can only be one link between two processes. Repeated calls to `link()` have no effect."；监视按引用区分，"Repeated calls to `erlang:monitor(process, Pid)` create several independent monitors, and each one sends a 'DOWN' message when `Pid` terminates."
- **优先消息**（Adding Messages to the Message Queue）：开启后，"two messages sent from the same sender may be in a different order from the order in which they were sent"，文档强调这不违反信号顺序保证，因为信号仍按序到达，只是入队位置不同。这又一次说明"到达顺序"和"取用顺序"是两件事。

### 1.4 B14：机械化的投递假设

B14 在 Isabelle/HOL 里把网络写成一组 locale 公理，然后只从公理推出 CRDT 的强最终一致性。

- **节点历史**（§5.1，109:10）：`locale node-histories`，`assumes histories-distinct: distinct (history i)`。节点数不限，"which allows us to model systems in which nodes join and leave the network over time. A node that does not exist is simply modelled as an empty list of events."（109:11）崩溃是"历史不再有后续事件"。
- **网络公理**（§5.2，109:11，原文）：

  ```
  locale network = node-histories history + fixes msg-id :: 'msg ⇒ 'msgid
  assumes delivery-has-a-cause: [[ Deliver m ∈ set (history i) ]] ⟹ ∃j. Broadcast m ∈ set (history j)
  and deliver-locally: [[ Broadcast m ∈ set (history i) ]] ⟹ Broadcast m ⊏i Deliver m
  and msg-id-unique: [[ Broadcast m1 ∈ set (history i); Broadcast m2 ∈ set (history j); msg-id m1 = msg-id m2 ]] ⟹ i = j ∧ m1 = m2
  ```

  不重复交付不是单独的公理，而是由 `histories-distinct` 推出（109:12）："due to the histories-distinct axiom we know that the same message is not delivered more than once to each node"。
- **明确不假设可靠性**（109:12）："Note that we make no assumptions about the reliability or the ordering of messages. ... Messages may be arbitrarily delayed, reordered, or even lost entirely."
- **因果交付**（§5.3，109:13）：`hb` 归纳定义三条（同节点先后广播、交付先于广播、传递），公理 `causal-delivery: [[ Deliver m2 ∈ set (history i); m1 ≺ m2 ]] ⟹ Deliver m1 ⊏i Deliver m2`。文中强调它 "does not strengthen the reliability assumptions"。
- **收敛定理**（§4.3，109:9，原文）：

  ```
  theorem convergence:
  assumes set xs = set ys and concurrent-ops-commute xs and concurrent-ops-commute ys
  and distinct xs and distinct ys and hb-consistent xs and hb-consistent ys
  shows apply-operations xs = apply-operations ys
  ```

  SEC 的两条（§4.4，109:9）是 `sec-convergence` 与 `sec-progress`，五条前提里 causality、distinctness、trunc-history 由网络模型给出，commutativity 与 no-failure 要对每个算法证。`trunc-history` 要求前缀封闭，所以收敛"holds at every step of the execution, not only at some unspecified time in the future"（109:10）。
- **公理一致**（109:14）：作者在 Isabelle 里构造了一个平凡模型，说明公理不矛盾。

## 2. 对应关系：订阅者是谁，一次送达是什么

### 2.1 演算里现有的东西

核对过的现状（均已 grep 确认）：

- **订阅是静态的。** `Calculus.v` 的组件有 `reacts : list C`。`OReact n i` 的前提是：`n` 存在、`life` 为 `Active acc w`、`reacts` 的第 i 项存在、`disposed f = false`、`conflict γ c = false`。结果是新建一个子 fiber（`Inactive None`，父亲为 `n`），并在 `n` 的累加器顶上压一个 `USpawn`。**`OReact` 不检查 target**：`n` 的 target 已经转向、注定要 `LLeave` 时，它仍能接收反应。`react_shape`（`Runtime.v`、`ReactConf.v`、`ReachReact.v` 各有一份）把这些前提写成了引理。
- **"谁该收到"不在模型里。** 没有 `OEmit` 标签，也没有发射记录（grep `OEmit`、`emlog` 无结果）。`Ext/Emit.v` 里的 "emit" 是 fiber 往编排输入队列里写输入，不是事件分发。
- **动态登记是一个服务。** `Services/EventBus.v` 的状态是 `list (Tok * Cb)`；`On`、`Prepend` 在令牌已存在时失败，逆是 `remove_tok`；`Emit` 按序读出回调；`OnByCallback` 的逆按回调删第一个，`on_by_callback_not_witnessed` 证明它不是逆。`Listeners.v` 在置换等价下证了合流（`listeners_confluence`），代价是排除了分发；`Observe.v` 的 `bus_no_commute` 证明这种排除是被迫的。
- **反应的效果与存活。**
  - `Ordering.parent_waits_child`：父 fiber 撤销 `USpawn m` 时 `m` 已不存在。
  - `Runtime.effect_exact`：一次运行期效应来过又走之后，每个绑定的状态都等价于它从没运行过。
  - `ReactSurv.react_survival`：反应在上游静止（`Up`）时送达，则到静止终点子 fiber 还在，当且仅当此后没有标签命中上游锥（`Hit`：锥内成员的 `ODispose`、`ORestart`，或子 fiber 的 `ODispose`）。
  - `ReactTwo.two_survive`、`two_agree`：两次执行都在静止状态送达反应时，存活与终态一致。
  - `ReactRace.upstream_race`：只要求上游静止时，两次执行的存活可以不同。
  - `ReactConf.react_agree`：留下的根与反应相同，终态就一致。
- **电平触发的反应已证。** `Ext/Each.v` 的 `each_level`：静止且没有可走的 each 步时，每个带处理器族的 Active fiber，对每个入口可见的实例，都有一个已落定的成员子 fiber。`each_once`：each 步从不产生第二个成员。

### 2.2 对应表

| 分布式 / pub/sub | 本演算 |
|---|---|
| 进程（B02）、节点（B14） | 一个 fiber 的一段**生命期**（一次 Active 区间），而不是 fiber 名 |
| correct 进程 | 在所讨论的区间里一直 Active、未撤除的 fiber |
| 崩溃 | 离开 Active：`LLeave`、`ORestart`、`ODispose` 之后的卸载 |
| 恢复后的进程 | 同一 fiber 名的下一段生命期。它的状态由精确撤销清空，再从 `body` 重新运行 |
| 组 / 主题（B02 §9、B03 §4.1） | 事件键 e；成员是登记了 e 的 (fiber, 处理器) |
| 组成员变更（B02 明确排除） | 订阅边界：生命期的开始与结束、登记与撤销登记 |
| `broadcast(m)` | 一次发射（拟加的 `OEmit e`） |
| `deliver(m)` | 有三个候选，见 2.3 节 |
| 发送者 | 现在只有一个：环境。插件发射需要另加建模 |

把"进程"对应到一段生命期，而不是 fiber 名，是本文最主要的取舍。理由有三。

1. 精确撤销让一次重载在状态上等同于崩溃加新进程：旧生命期的效果被撤干净（`effect_exact`），反应也不重放（REACT-CONFLUENCE §1 第 2 点）。
2. B14 正是这样处理节点的进出：节点崩溃就是历史不再增长，新加入的节点是另一份历史。
3. 按 fiber 名来对应，B02 的 FIFO 会在每次重载时被违反（2.4 节）。

### 2.3 "送达"一词要拆成三层

| 层 | 演算里的事件 | 对应文献 |
|---|---|---|
| 送达 | 一次 `OReact n i` 步：子 fiber 建立，`USpawn` 压栈 | B02 的 `deliver`；B14 的 `Deliver` 事件；Erlang 的"进入消息队列" |
| 执行 | 子 fiber 经 `LBegin`、`LStep` 跑到 Active（或失败） | B03 §5.3.2 的"处理"（process）；Erlang 的 `receive` 取用 |
| 存活 | 静止终点时子 fiber 仍在 | 没有直接对应；最接近 B03 §5.3.3 的"已提交的消费" |

三层的保证不同。送达可以做得很强（单进程、原子分发）；执行受活性义务约束（`summary_live`）；存活取决于此后的输入（`react_survival`）。P3 草案的"恰好一次"若不说明层次，就会在这三者之间滑动。

## 3. 订阅边界

B02 把组成员变更明确排除在外（§9，第 67 页），B03 只说 `unsubscribe()` "terminates a subscription"，B14 让节点进出只表现为历史的有无。三者都没有给出"订阅开始或结束那一刻，在途的事件怎么算"。只有 Erlang 给了具体的边界语义：别名在入队时检查，监视和链接在接收时检查，已入队的不撤回。所以订阅边界要由本演算自己定。下面逐个列出边界，并说明现状。

### 3.1 订阅区间的定义

**静态订阅。** 处理器 (n, i) 的订阅区间就是 `n` 的一段 Active 且未撤除的区间。这是 `OReact` 的前提直接给出的。

**动态订阅（经 `EventBus`）。** 一个挂钩的登记区间是从 `On` 那一步到它的 `UOp` 被撤销那一步。`On` 发生在 Loading 期间，撤销发生在 Unloading 期间，所以**登记区间严格包含 Active 区间**：开头多出"已登记、启动程序还没跑完"的一段，结尾多出"已离开 Active、还没撤到这条登记"的一段。

建议 P3 取两者的交：**投递区间 = 登记区间 ∩ Active 且未撤除区间**。PROPERTIES 3.3 节第 1 条"对其中每个属于 Active fiber 的监听器各触发一次反应"已经是这个意思，这里只是把它说成定义。按这个定义，落在两端多出部分里的事件不算"漏"：订阅者当时不在投递区间内。

### 3.2 各个边界

| 边界 | 现状 | 依据 |
|---|---|---|
| B1 启动中（Loading） | 收不到。事件不缓存 | `OReact` 要求 Active |
| B2 显式撤除（`ODispose n`，`n` 仍 Active） | 收不到。撤除标记一设上，`OReact n _` 立即不可走，早于任何撤销 | `OReact` 检查 `disposed` |
| B3 强制重启（`ORestart n`） | 收不到。一步变为 Unloading | `restart_shape` |
| B4 注定离开（target 已转向，`n` 仍 Active、未撤除） | **收得到**。反应随后随 `LLeave` 撤销，效果不留 | `OReact` 不查 target；REACT-CONFLUENCE §1 第 3 点、§4 |
| B5 在途的处理器（子 fiber 已建，父亲开始卸载） | 父亲撤到这一项之前，先让子 fiber 退役、移除；效果精确撤销 | `parent_waits_child`、`effect_exact` |
| B6 父亲正在卸载的子 fiber | 子 fiber 自己仍 Active、未撤除，**在父亲撤到它的 `USpawn` 之前照常收得到** | `LRetireChild` 只处理栈顶的 `USpawn` |
| B7 动态登记的两端多出部分 | 若分发直接读总线，会送给 Loading、Unloading 的 fiber | 3.1 节；需要按拥有者过滤 |

逐条说明：

- **B2 说明 3.4 节第三条在模型里已经部分成立。** "卸载先停止接收事件，再撤销登记"在显式撤除这条路径上是构造保证的：`disposed` 的检查早于任何 `LUndo`。还没成立的是 B4，也就是依赖变化引起的重载。所以给 Cordis 的建议可以缩窄为：**依赖变化让一个插件注定重载之后，它不应再收到事件。**
- **B4 是 B02 §3.11 "不一致"的对应物。** 注定离开的 fiber 视图已经过时，它对事件的反应建立在过时的状态上。不同的是后果：B02 里的污染是永久的，本演算里旧生命期被撤销时反应子 fiber 一并退役，它对其他键的写入被精确撤销（`effect_exact`）。例外是别人在撤销之前读到了这些写入，这由合流层的 `ConfHyps` 排除（REACT-CONFLUENCE §1 第 4 点）。B02 防污染的办法是拒收来自不一致进程的消息；本演算的办法是事后精确撤销，条件是写入没被读过。
- **B4 有两种收口方式。**
  - (a) 在分发处加守卫，只送给上游静止的订阅者（`ReactSurv` 的 `Up`）。这对应 Erlang"在接收时检查"的做法，也对应 REACT-CONFLUENCE §4 的方案 2（延后）。注意只检查 `n` 自己的 target 不够：上游锥里的提供者也可能注定重启。
  - (b) 不加守卫，把"送达但不存活"当作正常结局，由 `react_survival` 刻画。
- **B5 与 Erlang 方向相反。** Erlang 的别名失效后，已入队的消息保留。本演算里，订阅者离开时已送达、未执行完的处理器被撤销，效果不留。Erlang 的离开通知在资源释放**之后**发出；本演算的卸载守卫 `held` 则要求依赖者**先**离开，提供者才撤销。如果以后给"提供者移除"这类事件建模（EMIT-AUDIT 第 3 条的 `provider-removed`），要决定它在撤销之前还是之后发出，两种文献先例正好相反。
- **B6 是一个容易忽略的窗口。** "插件离开"若指整棵子树，那么父亲开始卸载以后，启动时较早 spawn 的子 fiber 还会继续收事件，直到父亲的撤销走到它。这在 Cordis 里是否同样存在，需要核对。
- **B7 是动态登记特有的。** 分发若直接按总线列表触发，就会送给还在 Loading 或已在 Unloading 的 fiber。所以 `OEmit` 必须知道挂钩属于谁。挂钩的令牌 t 记在拥有者累加器的 `UOp k p t g` 里，拥有者可以由此反查，不需要改服务的操作。

### 3.3 跨重载：不重放，也不缓存

事件在订阅者重载期间发出（B1 到 B3 之间的空档）时，演算的语义是丢弃。重载完成后不补投，旧生命期里送达过的事件也不重放。按 2.2 节的对应，这就是"崩溃的进程不受约束、新进程从头开始"，与 B02、B14、Erlang 都相容。

它与 B03 的"时间解耦"、"持久"相冲突：B03 的可靠订阅要求为断开的订阅者存下事件、恢复后重放（§5.3.4）。本演算不提供这种保证，也不应在 P3 里提供。真需要跨重载的事件就属于 P4（持久状态），或者改用电平触发：启动时读当前状态，而不是依赖事件历史。电平触发在演算里已有定理（`each_level`），dsh 的写法"先登记监听器、再检查当前状态"（EMIT-AUDIT 第 4 条）也是这个思路。

B02 第 10 页的订票例子在这里有直接的意义。FIFO 要求不跳过，是因为后一条消息的语境由前一条给出。重载以后，新生命期的状态被精确撤销清空，旧生命期收到的所有事件都不再构成它的语境。所以**跨生命期谈"不跳过"没有意义**；P3 的顺序保证只应在一段生命期之内陈述。

## 4. 逐条保证：候选陈述、缺的建模、档次

### 4.1 先要做的建模

在 PROPERTIES 3.3 节的基础上，按最小改动排列：

- **M1 发射标签与记录。** 加 `OEmit e`。先做**静态订阅**：组件增加 `subs : list (E * nat)`（事件到处理器下标）。定义

  `Lis γ e` = 按 fiber 名升序，所有满足以下条件的 (n, i)：`fibers γ n = Some f`、`life f` 为 Active、`disposed f = false`、`In (e, i) (subs (prog (comp f)))`。

  `step γ (OEmit e)` 依次对 `Lis γ e` 的每一项做一次 `OReact n i`，即原子打包。同时写一份幽灵记录 `emlog`：第几次发射、事件 e、每个 (n, i) 得到的子 fiber 名。像 `oplog` 一样，没有规则读它。
- **M2 发射成为唯一来源。** 把 `OReact` 从环境输入里拿掉，或者把它看作只送给一个监听者的 `OEmit`。否则"不凭空产生"无从谈起。
- **M3 处理器不提供键。** 取 `NoProv`（`Each.v` 已有同样的前提；REACT-CONFLUENCE §3 也假设处理器的 `provs = []`）。这时 `conflict γ c` 恒为假，原子打包不会中途失败。
- **M4 动态订阅（第二期）。** 事件键 e 绑定一个 `EventBus` 服务；`OEmit e` 读出挂钩列表，按令牌反查拥有者，只对 Active、未撤除的拥有者触发。这一期才会碰到 B7 和 `OnByCallback`。
- **M5 拆开分发（可选）。** 若要表达"延后送达"或 B4 的守卫 (a)，就要把 `OEmit` 拆成入队和逐个送达两段，并决定送不出时是丢弃还是在队头等待。`Ext/Emit.v` 的输入队列选的是"在队头等待"，可以照搬。
- **M6 插件发射（可选）。** 让处理器发射事件，才有多个发送者，因果序才不是空话。

### 4.2 档次的含义

- **已蕴含**：现有定理直接给出，至多换个说法。
- **具名推论**：现有定理加少量引理可得，值得单独写出。
- **扩模型**：要先做 4.1 节的某项建模；建模之后通常由构造或现有定理给出。
- **不适用**：在本演算的设定下没有对应的内容，或者有意不提供。

### 4.3 逐条

**(1) 不送给离开者**（B02 多播 Integrity 的 "only if p is in group(m)"；Erlang 的别名、监视失效后丢弃）

- 候选陈述：若 `step γ (OEmit e) = Some γ'`，`emlog` 记下 (n, i, m)，则 `fibers γ n = Some f`、`life f` 为 Active、`disposed f = false`。
- 在 `OReact` 这一层，这已由 `react_shape` 蕴含。做了 M1 以后，它是 `Lis` 的定义加 `react_shape`，成为**具名推论**。
- 边界版本"撤除之后永远收不到"：若 `disposed f = true`，此后任何一步 `n` 都不会被送达。这需要一条"撤除标记单调"的引理。grep 确认现在没有这条引理；`ReactSurv.fiber_dispose` 讲的是哪些标签会设上标记，方向相反。它是**具名推论**（小）。
- B4 窗口的版本：要么扩模型加守卫，要么接受。见 3.2 节。

**(2) 不凭空产生**（B02 Integrity 的后半句；B14 的 `delivery-has-a-cause`）

- 候选陈述：每个反应子 fiber 都对应 `emlog` 中唯一的一项。可读法：`ReactConf` 的不变式 `eplR` 把累加器分成启动轨迹与其上的反应前缀；反应前缀里的每个 `USpawn m` 都在 `emlog` 中出现。
- 档次：**扩模型**（M1 + M2）。之后由构造可得，`eplR` 提供分段。

**(3) 不重（at most once）**（B02 Integrity 前半句；B14 由 `histories-distinct` 推出）

- 候选陈述：一次发射里，每个 (n, i) 至多出现一次；同一次发射不会再次送达。
- 静态订阅下，`Lis` 遍历 `names γ = seq 0 (next γ)`，没有重复，由构造可得。
- 动态订阅下，要求总线状态里的令牌互不相同。`EventBus` 的 `On`、`Prepend` 在令牌已存在时失败，`remove_tok` 是过滤，所以沿执行保持 `NoDup (map fst s)`。这条对 `EventBus` 没有证过；对 `TokenContrib` 有同类定理 `fresh_tokens_preserve_unique_ownership` 与 `withdraw_preserves_unique_ownership`。照着写是一个**具名推论**。
- 跨重载不重放：由 `OReact` 只在发射那一步发生、反应不随父亲重放（REACT-CONFLUENCE §1 第 2 点）可得，**已蕴含**。
- 档次：**扩模型**（M1），之后由构造得到；动态版另需上面的具名推论。

**(4) 不漏**（B02 Validity + Agreement；B03 §2 那一句）

- 候选陈述（送达层）：`step γ (OEmit e) = Some γ'` 时，对 `Lis γ e` 的每一项 (n, i)，`emlog` 里都有它的子 fiber；并且在 M3 下，`OEmit e` 在任何状态都可走。
- 单进程、原子分发时，B02 的 "eventually" 退化为"在同一步"，Validity 与 Agreement 合成一条，按构造成立。这条本身几乎没有内容；有内容的是下面两层。
- 执行层：子 fiber 最终落定，由 `summary_live` 在 `Obligations` 下给出（`Progress.Spawns` 已把处理器算进秩的上升），**已蕴含**。
- 存活层：送达时上游静止，则送达的反应留到静止终点当且仅当此后无命中，由 `react_survival` 给出，**已蕴含**；两次执行的比较由 `two_survive` 给出，要求静止时送达。
- 动态订阅下，要改说"登记区间与 Active 区间的交"，见 3.1 节。
- 档次：送达层**扩模型**（M1 + M3）后按构造成立，执行层与存活层**已蕴含**。

**(5) 生命期内不跳过**（B02 FIFO 的"不跳过"读法）

- 候选陈述：若 `n` 在第 t1 到第 t2 步之间一直 Active、未撤除，并且累加器只在顶上增长，那么这期间每次登记了 (n, i) 的发射都送达了 (n, i)。
- `ReactSurv.active_step` 已经刻画了"Active 的 fiber 要么保持、要么只在顶上加项、要么卸载"，可以用来定义"同一段生命期"。
- 档次：**扩模型**（M1）后是**具名推论**。

**(6) FIFO、因果序、全序**（B02 的三种顺序；Erlang 的同对保序）

- **送达层。** 现在所有事件都来自同一个发送者，即环境；`OEmit` 又是原子的。这时 B02 的三种顺序重合为一条：任何两个订阅者都按发射顺序得到送达，子 fiber 的名字随发射先后递增。做了 M1 以后，这是**具名推论**，证明几乎是 `next` 单调。
- **执行层。** 不成立，而且是有意的：两个反应子 fiber 是并行的 fiber，步骤任意交错。B03 §5.3.2 和 Erlang 的优先消息都说明，送达顺序与处理顺序本来就不同。若要执行层的 FIFO，就要给每个订阅者加一个串行的处理器队列，这是**扩模型**，而且不清楚是否应该要。Cordis 的回调同步部分按序执行，异步部分交错，与演算的子 fiber 模型并不完全一致，这一条值得在 Cordis 上核对。
- **效果层。** 合流在这里扮演 B14 收敛定理的角色：`react_agree` 说留下的根与反应（按多重集）相同时终态一致，前提 `ConfHyps` 要求相遇的操作交换。这与 B14 的 `convergence`（集合相同、并发操作交换、无重复）同构，只是本演算不需要 `hb-consistent`，因为反应之间没有因果依赖。这一层**已蕴含**。
- **因果序要等 M6。** 插件能发射以后，处理器 A 收到 m、发出 m′，因果序要求任何订阅者先收到 m 再收到 m′。原子 `OEmit` 下由构造成立：m 的全部送达在 m′ 发出之前就完成了。要提醒的是同步分发的重入：如果 Cordis 的 `emit` 同步依次调用回调，而某个回调里又同步 `emit` 了 m′，那么排在后面的监听者会先收到 m′ 再收到 m，违反因果序。这是对 Cordis 的一个**可检验的问题**，尚未核实。档次：**扩模型**（M6）。

**(7) 一次分发内部的顺序**（不是 B02 的性质）

- 这是同一事件在监听者之间的先后，也就是 `waterfall`、`bail` 依赖的顺序。`bus_no_commute` 与 `EventBus.on_not_commute` 说明，它对观察者可见，不能在合流里抹掉。
- P3 对它只承诺"按总线列表顺序"这一定义，不提供跨调度的一致性。P3 是单次执行上的性质，这不构成障碍（PROPERTIES 3.3 节第 2 条）。
- 档次：**不适用**（作为保证）；作为定义，由 M1、M4 给出。

**(8) Uniform 版本**（B02 §3.8）

- 原子分发下，uniform 与非 uniform 没有差别：不存在"有的订阅者收到、有的没收到"的中间状态。
- 档次：**不适用**。拆开分发（M5）以后才有意义。

**(9) 时限**（B02 §3.7 的 Δ-Timeliness）

- 演算里没有时间。`summary_live` 只给终止，不给步数上界。
- 档次：**不适用**。

**(10) 持久、跨重载不丢**（B03 §5.3.1、§5.3.4；Chrome MV3 的反例）

- 本演算有意不提供，见 3.3 节。
- 档次：**不适用**于 P3；归 P4，或改用电平触发。

**(11) 电平触发的"恰好一个"**（Erlang 的链接幂等）

- `each_level`（存在）与 `each_once`（不重）已在 `Ext/Each.v` 证明。它是 (3)、(4) 在电平触发下的版本，**已证**，不应再列为缺口。

### 4.4 汇总

| 保证 | 层 | 档次 | 依据 / 要做的 |
|---|---|---|---|
| 不送给离开者 | 送达 | 已蕴含（`OReact` 层）→ 具名推论（`OEmit` 层） | `react_shape`；另加撤除标记单调 |
| 不送给注定离开者（B4） | 送达 | 扩模型（守卫或延后） | M5；`Up`；`react_survival` |
| 在途处理器随订阅者撤销 | 执行 | 已蕴含 | `parent_waits_child`、`effect_exact` |
| 不凭空产生 | 送达 | 扩模型 | M1 + M2；`eplR` |
| 不重 | 送达 | 扩模型，动态版另需具名推论 | M1；令牌 `NoDup`（仿 `TokenContrib`） |
| 跨重载不重放 | 送达 | 已蕴含 | `OReact` 只在发射时发生 |
| 不漏 | 送达 | 扩模型，之后按构造 | M1 + M3 |
| 不漏 | 执行 | 已蕴含 | `summary_live` |
| 不漏 | 存活 | 已蕴含 | `react_survival`、`two_survive` |
| 生命期内不跳过 | 送达 | 扩模型后具名推论 | M1；`active_step` |
| FIFO / 因果 / 全序 | 送达 | 扩模型后具名推论（单发送者时三者重合） | M1；因果序要 M6 |
| FIFO | 执行 | 不成立（有意）；要的话扩模型 | 串行处理器队列 |
| 终态与处理顺序无关 | 效果 | 已蕴含 | `react_agree`（`ConfHyps`） |
| 分发内部顺序 | — | 不适用（只作定义） | `bus_no_commute` |
| Uniform、时限 | — | 不适用 | — |
| 持久、跨重载不丢 | — | 不适用于 P3，归 P4 | — |
| 电平触发的存在与唯一 | 执行 | 已证 | `each_level`、`each_once` |

### 4.5 对 PROPERTIES 3.4 节草案的修订意见

1. **"恰好收到一次"要说明层次。** 送达层可以证"恰好一次"；存活层只能证"至多一次"，加上 `react_survival` 给出的存活条件。
2. **"不重"与 `OnByCallback` 的关联要改写。** 在令牌标识的登记（`On`）下，重复送达不会发生。`OnByCallback` 的缺陷在于撤销删错了挂钩：`Listeners.v` 证明在置换等价下它仍是精确的逆，所以缺陷只在顺序上。一旦挂钩要标明拥有者（M4），删错的后果是一个 fiber 的挂钩被另一个 fiber 的撤销删掉：前者漏收，后者留下无主的挂钩。所以它关系到"不漏"与"不送给离开者"，而不是"不重"。只有在 Cordis 那样按函数值识别回调、并且多个插件共用同一个函数值时，才会有归属上的问题，这一点需要在 Cordis 上核对。
3. **"不送给离开的人"已部分成立。** 显式撤除这条路径由 `disposed` 检查保证；建议改写为"注定离开的人"，即 B4。
4. **补上顺序一维，并注明层次。** 送达层由构造成立（单发送者时三种顺序重合），执行层不成立，效果层由合流给出。
5. **补上订阅区间的定义**：登记区间与 Active 且未撤除区间的交（3.1 节）。

## 5. 术语冲突

| 词 | 文献里的意思 | 本项目里的意思 | 处理 |
|---|---|---|---|
| exactly-once / 恰好一次 | B02 没有这个词：Integrity 给"至多一次"，Validity + Agreement 对 correct 进程给"至少一次"。工业界（Akka、Kafka）指效果恰好一次，靠至少一次送达加去重或事务（B03 §5.3.3） | PROPERTIES 3.1 指每次发射对每个 Active 订阅者恰好一次 `OReact`；效果跨重载是"至多一次"，没有重投 | 一律说明层次：送达、执行、存活 |
| deliver / 送达 | B02、B14：交给应用 | REACT-CONFLUENCE 的"送达"指 `IReact` 那一步 | 固定为送达层；处理器跑完叫执行，留到终点叫存活 |
| order / 顺序 | B02、Erlang：一个接收者那里**不同消息**的先后 | `EventBus.v`、`bus_no_commute`：同一次分发里**不同监听者**的先后 | 前者叫"消息顺序"，后者叫"分发内部顺序"或"监听者顺序" |
| Agreement | B02：correct 进程交付同一集合（单次执行内） | `AgreeL`：两次执行的终态在改名下一致 | 引用 B02 时写"交付一致"，不写"一致" |
| atomic | B02 Atomic Broadcast：全序，与"全有或全无"无关；B03 事务：全有或全无 | 拟议的 `OEmit` "原子打包"：一步内完成全部送达 | 说"一步分发"，避免"原子广播" |
| correct / faulty | B02：整次执行从不出故障 | "没有失败的 fiber"：没有处于 `Inactive (Some _)` 的 fiber。重载不是失败（`z = None`），但在投递上等同崩溃 | 不直接借用；用"一段生命期"与"一直 Active" |
| uniform | B02：约束也加到故障进程 | `TokenContrib.token_contrib_uniform_inverse`、`UniformInv`：逆与状态无关 | 不相干，引用时注明出处 |
| causal | Lamport 的因果先行（B02 §2.7，B14 的 `hb`） | 上游锥、◁：提供与父子关系 | 后者叫"支持关系"，不叫因果 |
| emit | Cordis 的分发调用（EMIT-AUDIT）；`EventBus.Emit`：读出回调列表 | `Ext/Emit.v`：fiber 往编排输入队列写输入；拟议的 `OEmit`：事件分发 | 同一个词有三种用法。P3 的规则名建议避开 `Emit`，例如叫 `ODispatch` |
| integrity | B02：至多一次且有来源 | B 组 B12 seL4 的 integrity：没有权限就不能写 | 不相干，引用时注明出处 |
| subscription / 订阅 | B03：向事件服务登记兴趣 | 静态的 `reacts`（拟加 `subs`）与动态的总线登记两种 | P3 先做静态，第二期做动态 |

## 6. 对证明工作的建议

1. **陈述形式学 B14：先写成迹上的公理，再证明演算满足它们。**
   - 把一次执行投影成每段生命期上的 `Dispatch e`、`React (n, i, m)` 事件序列。
   - 在 Rocq 的 `Section` 里用 `Hypothesis` 写出 `delivery-has-a-cause`、`distinct`、送达层的顺序，作用相当于 locale。
   - 证明加了 `OEmit` 的演算满足这些假设。
   - 下游定理只依赖这些假设，以后改成拆开分发（M5）时只需重证满足关系。
2. **先做静态订阅（M1 + M2 + M3）。** 它与 `reacts` 同构，送达层的各条大都按构造成立，工作量主要在 `emlog` 的幽灵记录与不变式。
3. **B4 窗口单独立项。** 决定守卫 (a) 还是接受 (b)。若取 (a)，守卫应是 `Up`（整个上游锥静止），并且 `react_survival` 正好成为"送达的反应只因此后的命中而丢失"的证明。
4. **先补两条与扩展无关的小引理。** 撤除标记单调；`EventBus` 令牌 `NoDup` 沿执行保持（仿 `TokenContrib`）。
5. **给 Cordis 的可检验问题：**
   - 依赖变化导致注定重载之后，是否还收事件（B4）；
   - 父插件卸载过程中，子插件是否还收事件（B6）；
   - 同步 `emit` 嵌套时是否违反因果序（4.3 节第 (6) 条）；
   - `unregister` 按函数值删挂钩时，多个插件共用同一函数是否删错归属（4.5 节第 2 条）。
