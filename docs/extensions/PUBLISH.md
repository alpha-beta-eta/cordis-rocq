# 公布：贡献在 Active 时才对外可见 (设计草案)

2026-12-28。状态：P1 至 P5 已完成。P1、P2 即第 3 节的命题 (`theories/Ext/Publish.v`、`PublishRewind.v`、`PublishContrib.v`) 与第 4 节的四个例子 (`theories/Examples/PublishEx.v`、`RewindGoneEx.v`)，不依赖任何公理。P3 是 rt.js 的过滤 (`edsl/runtime/rt.js` 的 `published`、`edsl/test/publish.js`)。P4 是真实 Cordis 上的过滤与通知：适配层 `edsl/runtime/cordis.js` 的 `Binding` 与 fork 的 `@cordisjs/contrib` (`0c1c274`)。P5 数了 65 个真实插件 ([清单](../audit/publish/README.md))，结论是不向 dsh 建议；dsh 自己的贡献表 (工具、路由) 没有改。

来源：Kiselyov 与单中杰《Delimited continuations in operating systems》(CONTEXT 2007)。Zipper 文件系统里，用户的改动在提交以前别人看不到。本文问的是：我们的加载过程能不能也这样。

## 0. 问题

一次加载可以看成一个事务：到 Active 算提交，卸载算中止 ([DIGEST.md](../DIGEST.md) 2.7 节)。加载对外做两种事，它们的可见时机却不同：

| 做什么 | 何时对外可见 | 依据 |
|---|---|---|
| `PProvide` | 提供者 Active 时 | `Calculus.visible` 要求绑定的所有者是 Active |
| `POp` (包括往贡献键上 `Contribute`) | 执行后立刻 | `load_step` 直接改写 `bst b` |

因此读贡献表的人会看到尚未完成的加载：

1. **会失败的加载也能造成冲突。** 甲已经 Active，占着公开名 7；乙加载时也贡献 7，随后失败。从乙贡献到它撤销为止，7 解析为 `RConflict`，甲也跟着失效 (第 4 节例一)。
2. **请求会到达还没准备好的插件。** 路由先登记，后面的初始化还没做完，请求就已经可以分派过来。
3. **卸载时逐项消失。** 有三份贡献的插件卸载时，表会依次经过剩两份、剩一份的状态。

合流与恢复精确性不受影响：前者只看终态，后者只看撤销之后的状态。这里要补的是**过程中**的性质。[PROPERTIES.md](../properties/PROPERTIES.md) 的 P2s 一条记着相关的缺口：值层面会读到未提交的写。

## 1. 做法：过滤，不缓冲

贡献键的表是从存活贡献**推导**出来的 ([CONTRIB.md](CONTRIB.md) 第 2 节)，所以不必推迟写入，只需改推导的输入：

> 对外推导只用 Active 的 fiber 持有的贡献，称为**已公布**的贡献。

`resolve`、`chain`、`parties` 与带守卫的 `effective` 都不变，只是作用在已公布的多重集上。写入、撤销项与撤销次序也不变。

**在演算里不需要新状态。** 谁持有哪份贡献，累加器里已经有了：

```
pubf f   := match life f with Active acc _ => uops acc | _ => [] end
pub γ m  := fiber m 的 pubf (m 不存在则为空)
```

`uops` 取累加器里的操作项 (`StateInv.v`)，操作本身由令牌在 `oplog` 里查到。键 k 上已公布的贡献，就是所有 fiber 的 `pub` 里落在该键当前绑定上的 `Contribute`，再加上提供者给的初始条目 (`inilog`)。前一部分就是 `Publish.v` 的 `pub_ops γ k p`。

**为什么不推广到所有服务。** 一般的 `Op` 要当场返回结果，后一个操作可能依赖前一个尚未公布的操作，只重放已公布的操作就可能失败。`Contribute` 从不失败 (`contribute_total`)，彼此可交换 (`contribute_commute`)，去掉任意几份都仍是合法的状态。能用这个做法的，是状态为"贡献的多重集"的服务。

## 2. 三个要定的选择

### 2.1 Unloading 时算不算已公布：不算

| | 甲：只算 Active (**建议**) | 乙：Loading 时隐藏，进入 Unloading 后仍可见 |
|---|---|---|
| 与 `visible`、事件投递 | 一致，两者都只认 Active | 不一致 |
| 要的状态 | 无 | 要多记一位。`Unloading acc w None` 可以来自 `LLeave`，也可以来自没有完成的加载 (`LDivert`)，从状态上分不出来 |
| 离开时 | 全部贡献在一步里消失 | 逐项消失 |
| 依赖者拆除期间 | 查表查不到提供者的贡献 (第 4 节例二) | 查得到 |

甲的代价在最后一行。守卫 `held` 的用意是让依赖者在提供者的效应都还在时拆除；按甲，效应还在，但经贡献表已经查不到。接受这一点的理由是：查表是一次新的解析，应当与 `visible` 同样对待，而后者在提供者离开 Active 时也已经是 `None`。已经拿到手的引用不受影响，它们到 `LUndo` 才作废。EDSL 插件的撤销项不运行作者的代码，碰不到这一点；手写的插件若在 disposer 里查表，就会碰到。

### 2.2 局部回卷留下的贡献：等待期间隐藏 (2026-12-28 定)

回卷以后，等着的 fiber 是 Loading，它留下的 put 现在仍在表里。按 2.1 的规则，它们隐藏到重新 Active 为止，回卷不作例外。理由有三条：

1. **保持可见会让终态出错。** 依赖若不再回来，rt.js 里等着的 fiber 会一直等下去，留下的贡献就永久留在表里；而静态组装里，缺依赖的插件不会 Active，也就没有贡献 (第 4 节例四)。`rewind_confluence` 不排除这种情形，因为它以终态全部回到 `PRun` (`AllRun`) 为前提。
2. **回卷因此是纯粹的优化。** 回卷与完整重载时，一个 fiber 公布的内容都是先变空、提交时再出现，除了空着的时间长短，从贡献表上分不出走的是哪一种。
3. **定义与定理更简单。** 已公布的贡献只由核心状态决定，回卷新加的步都不改变它 (3.2 节 `pub_estep`)。若保持可见，定义要看阶段表，`es_done` 等步也会改变公布的内容，而且公布着的 fiber 可能缺依赖，`commit_current` 这样的性质就不成立了。

代价：换依赖时，留下的工具或路由会短暂消失，与完整重载相同。回卷省下的是重做的工作：留下的资源 (例如 onebot 的 QQ 连接) 不断开，留下的 put 不重做。

确实需要某份贡献在换依赖时不消失的，应当把它拆到一个不声明那个依赖的组件里，它就不会跟着重载；不在公布规则里开例外。

### 2.3 子 fiber：各自公布

子 fiber 到 Active 就公布自己的贡献，不等父 fiber。所以父 fiber 加载失败时，已经 Active 的子 fiber 的贡献曾经公布过 (第 4 节例三)。

另一种办法是要求整条祖先链都 Active，这样一棵子树一起公布。不取它，因为子 fiber 的**提供**现在就不等父 fiber，贡献应当同样对待；要改就两者一起改，那是对核心的改动。由此，"失败的加载从未被看到"只对不 spawn 的加载成立，写承诺时要带上这个条件。

## 3. 要证的命题

放在 `theories/Ext/` 下的 `Publish.v`、`PublishRewind.v` 与 `PublishContrib.v`，核心不 import 它们。

### 3.1 切换只发生在提交与离开 (已证)

| 命题 | 内容 |
|---|---|
| `pub_step` | 设 `WF γ`，`step γ ℓ = Some γ'`。则对每个 m，`pub γ' m = pub γ m`，除非 ℓ 是 m 的提交 (`LStep m`，且程序已到 `PDone`)，或者是 m 的离开 (`LLeave m`、`ORestart m`) |
| `commit_publishes`、`leave_hides` | 提交的那一步，m 已公布的从空变成这次加载持有的全部操作项；离开的那一步，变成空 |
| `commit_current` | 提交的那一步，m 的 target 等于它的视图 |
| `pub_settled` | 落定的状态上，每个 fiber 的 `pub` 就是它持有的全部操作项 |
| `pub_ops_step` | 设 `WF γ`、`Prov γ`。不是任何 fiber 的提交或离开的一步，不改变任何键上已公布的操作 (`pub_ops`)，连列表里的次序都不变 |

这些命题对所有服务成立，不用任何服务假设。`pub_step` 与 `commit_publishes`、`leave_hides` 合起来说明一个 fiber 的贡献一次全部出现，一次全部消失；加载中的每一步、每次撤销，以及别的 fiber 的任何一步，都不改变它。

`commit_current` 说明，贡献公布的那一刻，它所依据的依赖是当前的。现在没有这个性质：target 变了以后，在途的 `L-Step` 仍会落地，写入的贡献立刻可见。

`pub_settled` 只要求落定，不要求无失败，因为失败的 fiber 已经撤完，不持有操作项。

### 3.2 推论 (已证)

与服务无关的在 `Ext/Publish.v` 与 `Ext/PublishRewind.v`，贡献键上的在 `Ext/PublishContrib.v`。

| 命题 | 内容 |
|---|---|
| `published_settled` | 设 `SInvW γ` (可达状态的不变式)，γ 落定。则从初始状态按次序重放已公布的操作 (`PubState`)，得到的状态与 `bst b` 相差 `≃`。对所有服务成立。贡献键上 (`contrib_published_settled`)，已公布的多重集与 `bst b` 相差一个排列，因此汇总定理关于 `resolve`、`chain` 的结论可以原样搬到公布后的读取上 |
| `loading_invisible` | 设 n 不是 Active，一段执行只含 n 自己的步，并且没有 n 的提交 (`OwnRun`：加载、失败、转向、撤销、卸载)。则在 n 不拥有的键上，绑定还在，提供与所有者不变，已公布的操作与初始状态也不变。贡献键上 (`contrib_loading_invisible`)，公布的表不变。n 自己提供的键在它 Active 以前没有别人能解析到，不必管 |
| `pub_estep` | 局部回卷的扩展步 (`Rewind.EStep`) 不改变 m 的 `pub`，除非它是 m 的核心提交，或者 m 原是 Active 而这一步离开。所以 `es_done`、`es_resume`、`es_deeper`、`es_give` 都不改变任何 fiber 的 `pub` |
| `rewind_published` | `rewind_confluence` 去掉 `AllRun`：带回卷的执行停在 `Stalled` 的状态，完整重载的执行最终静止，两者起点相同，都没有失败的 fiber。则存在的 fiber、各自原来的组件、是否 Active、键的所有者都相同，并且每个键上，前者已公布的操作产生的状态 `≃` 后者的终态。贡献键上 (`contrib_rewind_published`)，每个名字的解析相同，对操作只要求 `vmeet` |
| `seen_private` | 标记 q 的读者看到的是已公布的贡献，加上标记为 q 的未公布的贡献 (`seen`)；这样读私有名与现在完全相同 (经 `resolve_private_local`) |

**"没有别的步可走"的陈述。** 等着的 fiber 总可以放弃 (`es_give`)，所以有 fiber 在等的状态上，"没有步可走"永远不成立。`Stalled` 改说两件事：剩下的扩展步都是等待者的放弃；每个等待者的 target 仍等于它的视图，也就是没有什么逼它放弃。由此可推出它要的全套依赖解析不到 (`stalled_wait`)；反过来，具体状态用 `stalled_intro` 验证。

**证明的办法。** 让每个等待者放弃、撤完、卸载 (`wind_all`)。这只改变它自己的记录和绑定里的状态，不改变提供、所有者和日志；等待者本来就不是 Active，所以别人的 target 与已公布的内容都不变。要紧的是这样做不会惊动别人：唯一的可能是某个提供者的撤销原来被等待者挡着，而等待者的视图是当前的，它依赖的提供者都是 Active，不在撤销 (`st_held`)。于是得到的状态是静止的 (`stalled_quiet`)，再套用 `rewind_confluence`。

`rewind_published` 沿用 `rewind_confluence` 的其余前提：组件不 spawn，每个键在每条路径上都提供，起点以后没有外部编排。

原来的设计给 `loading_invisible` 加了"没有 spawn 过"的条件，证明时发现用不着：子 fiber 是另外的 fiber，它的提交不在 n 自己的步里。但含子 fiber 的步的执行仍可能公布内容 (2.3 节)。

`seen_private` 对应一条规则：**插件总能看到自己的贡献**，不论是否已公布。读公开名时它因此可能先于别人看到冲突。

### 3.3 不改变的，与没有解决的

- 演算没有变，已有的定理都不受影响。
- 程序里的 `Read` 读的仍是 `bst b`。EDSL 程序读不到贡献，不受影响；一般程序读到未提交的写，这个缺口还在。本文只管经宿主接口的读取。
- 一批插件的升级仍不是原子的。各 fiber 分别公布，中间可以看到只公布了一部分的状态。
- 计时器、文件锁、端口等外部资源不在表里，过滤管不到。

## 4. 四个例子

都用 `Contrib` 服务，前三个在 `PublishEx.v` 里由计算得到。例四的"现在"一栏在 rt.js 上跑出；同样情形的演算版本在 `RewindGoneEx.v` 里，两栏都由计算得到 (`gone_raw`、`gone_pub`)，它的终态满足 `Stalled` (`r6_stalled`)，`rewind_published` 的前提在它上面全部成立 (`gone_instance`)。"现在"对 `bst b` 解析，"公布后"对已公布的贡献解析。

| 例 | 时刻 | 现在 | 公布后 |
|---|---|---|---|
| 一：失败的加载 | 甲 Active，乙已贡献同一个名字，还没失败 | `RConflict` | `ROne` (甲) |
| | 乙失败并撤完 | `ROne` (甲) | `ROne` (甲) |
| 二：依赖者拆除 | 提供者与依赖者都 Active | `ROne` | `ROne` |
| | 提供者已 `LLeave`，依赖者还没卸载 | `ROne` | `RAbsent` |
| 三：子 fiber | 子 fiber 已 Active，父 fiber 还在加载 | `ROne` (子) | `ROne` (子) |
| | 父 fiber 加载失败，子 fiber 还没处置 | `ROne` (子) | `ROne` (子) |
| 四：依赖不再回来 | R 依赖 a、b，先在 b 上贡献 x，再在 a 上贡献 y；卸掉 a 并落定，R 声明了 `rewind` | `one` (R)，R 停在 loading | `absent` |
| | 同上，R 没有声明 `rewind` | `absent`，R 是 inactive | `absent` |

例一是动机；例二是 2.1 的代价，此时提供者的 `LUndo` 被守卫挡着；例三是 2.3 的边界；例四是 2.2 的主要理由。

## 5. 运行时

**rt.js (已完成)。** 每份贡献多记一个 `owner` (fiber id)。`resolve`、`chain`、`contributions` 先过滤 `phase === "active"`，给了 `tag` 时再加上同标记的贡献。`snapshot()` 照旧列出全部贡献，因为与演算的对拍比较的是 `bst b`。

- 守卫 `when` ([CONTRIB.md](CONTRIB.md) 的带条件贡献) 也只对看得到的贡献求值：条件里的名字要等贡献它的 fiber 提交才成立。`Ext/PublishContrib.v` 用的是没有守卫的 `Contrib`，所以 `seen_private` 不覆盖条件里提到公开名的私有贡献，这种私有名在别人提交前后可以读出不同的结果。
- `test/publish.js`：第 4 节的四个例子各一项。随机程序上每走一步，核对可见的贡献恰是 Active 的 fiber 的累加器里持有的，并且没有提交也没有离开时它不变。另对同一批随机程序与同样的操作，比较声明与不声明 `rewind` 的两份执行，每次落定后公布的内容相同，包括有 fiber 还在等的状态。

**fork 的 `@cordisjs/contrib` (已完成，fork 的 `0c1c274`)。** `Item` 多记贡献者的 fiber。过滤条件是 `fiber.isReady`，即 `ACTIVE` 或 `UPDATING`：后者仍在提供服务。读者用 `reader` 给出，三个读取都会加上与它同标记的未公布的贡献。`onChange` 原来每次增删都通知，现在是已公布的集合变了才通知：

- fiber 提交或离开时各通知一次，经组件表的 `status` 事件；离开时的通知先于任何一项撤销；
- 已经 Active 的 fiber 在运行中增删贡献时，立即通知。演算里 Active 的 fiber 自己不再执行操作，所以这种情形没有对应的定理；
- 加载中与卸载中的增删不通知，同标记的读者也收不到。

**适配层 (已完成)。** 贡献由适配层自己保存 (`Binding`)，所以四代 Cordis 都一样：每份贡献多记 `fiber`，`resolve`、`chain`、`contributions` 的过滤与 rt.js 相同，另加 `onChange`，通知的规则与上面相同。fork 线上判断 Active 还要看程序走完没有：停在 `await` 的 freer 程序，核心的 fiber 已是 `ACTIVE`，在演算里却还在加载。`@cordisjs/contrib` 只看核心的状态，所以直接用它的 freer 程序停在 `await` 时，先前的贡献已经可见，与这个程序在核心上提供的服务一样。`Binding.C` 仍是全部贡献。`edsl/test/contrib.mjs` 在四代上各跑一遍；`edsl/test/freer-diff.mjs` 在随机程序上与 rt.js 逐步比较全部的与可见的贡献。

两处都把状态监听器挂在根上：fork 上，fiber 自己挂的监听器收不到自己离开的那次事件。

**会受影响的插件写法：**

- 声明了 `rewind` 的插件：换依赖时留下的贡献会短暂消失 (2.2)。
- 加载中经宿主调用自己刚登记的公开路由或工具：现在能通，以后要等到 Active。
- `apply` 里等待一件很久才完成的事：它的贡献在此期间一直不出现。应当把这种等待移出加载过程。

真实插件里这样的写法很少 ([清单](../audit/publish/README.md)，65 个插件，dsh 0.3.0-rc.4)。前两种没有；第三种明确受影响的只有 dsh-im 5.12.0，它有意先登记路由，在初始化完成以前应答"正在初始化"，按本文的规则会变成查不到。收益也少：其余插件的登记与 Active 之间没有请求能插进来。所以不把这条规则建议给宿主。若以后要推广，得先给"有意提前公布"留出路。

## 6. 比较过的别的做法

- **把贡献写在程序末尾。** 不改运行时，作者把可能失败的步骤放在前面。它能减少例一，但靠自觉，多份贡献仍是逐份出现，卸载时也仍逐份消失。
- **写缓冲，提交时一并写入。** 能推广到一般服务，但提交时要重新校验每个操作的结果，结果变了还得重来，等于给演算加一套乐观并发控制。贡献键用不着它。
- **加一个 `Publish` 操作，由程序最后执行。** 不改演算，但多个键上要执行多次，不是一步完成；忘了写就永远不公布。

## 7. 计划

| 阶段 | 内容 | 完成的标准 |
|---|---|---|
| P1 | `Ext/Publish.v`：3.1 节与第 4 节的例一到例三 | 进 `_CoqProject`，不依赖公理。**已完成** (2026-12-28) |
| P2 | 3.2 节的各条，例四 | 同上。**已完成** (2026-12-28) |
| P3 | rt.js：过滤与测试 | 例一到例四各一项测试，例四的两种写法结果相同；随机程序上，每步比较已公布的集合与从累加器算出的结果；现有对拍不变。**已完成** (2026-12-28) |
| P4 | fork 的 contrib 包与适配层 `cordis.js`：过滤与通知 | 包的测试；提交时恰好通知一次。**已完成** (2026-12-28) |
| P5 | 数真实插件里受影响的写法，再决定是否写进 [SUGGESTIONS.md](../SUGGESTIONS.md) | 有清单。**已完成** (2026-12-28)，决定不写 |

分层 ([LAYERS.md](LAYERS.md)) 的层也是贡献，原则上可以同样处理，但所有者会把折叠的结果写到真实对象上，提交与离开时都要重新折叠，还没有做。
