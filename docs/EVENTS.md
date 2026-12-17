# P3 事件投递：建模文档

本文是 [PROPERTIES.md](PROPERTIES.md) 第 3 节的展开，在动 Rocq 之前定下模型与陈述。状态截至 2026-12-15：E0–E4、E6 已证（[theories/Events.v](../theories/Events.v)、[theories/Examples/EmitUnload.v](../theories/Examples/EmitUnload.v)、[theories/EventsSurv.v](../theories/EventsSurv.v)、[theories/EventsOrder.v](../theories/EventsOrder.v)、[theories/Examples/EmitInFlight.v](../theories/Examples/EmitInFlight.v)，见第 8 节）：定理 B 对总线成立而定理 A 用不上，在静止状态发出时定理 B 不需要上游落定的前提；投递先进先出，处理不保序；在途事件由反应者的卸载丢弃，退役前仍可能被处理；E5（两段式分发）还没做。

## 1. 主张

一个事件发出时，当时 Active、登记了这个事件的每个插件，每登记一次就恰好收到一次；正在卸载或已经卸载的插件收不到。拆成三条：

- **不漏：** 发出时每一条有效的登记都触发一次反应。
- **不重：** 每一条登记至多触发一次，撤销一条登记不会误删别的登记。
- **不送给离开的人：** 已经离开 Active 的 fiber，它的登记不再被分发。

P3 是关于单次执行的性质，不要求合流。两种调度下发出时 Active 的 fiber 本来就可以不同，送达的反应自然也不同。

## 2. Cordis 现在怎么做

依据是 `cordis-latest`（提交 97234d8）的 `packages/core/src/events.ts` 与 `fiber.ts`。

- **登记。** `ctx.on` 先要求 fiber 在运行（`assertRunning`：LOADING、ACTIVE 或 UPDATING），再作为一个效应把 hook 对象放进该事件的 hook 列表（`push`，或 `prepend` 时 `unshift`），返回的撤销函数是 `unregister(name, hook)`。
- **撤销按 hook 本身。** `unregister` 先把 `hook.removed` 置真，再用 `hooks.indexOf(hook)` 找到它删掉。这是按身份删，不是按回调删。[EventBus.v](../theories/Services/EventBus.v) 的 `OnByCallback` 与 `on_by_callback_not_witnessed` 对应的是旧版本的 `findIndex(hook => hook.callback === callback)`；在新版本里这个缺陷已经没有了，`EventBus.v` 里按令牌删的 `On` 正好是新版本的模型。
- **分发先取快照，逐个再查。** `_resolve` 用 `filter` 复制出当时的 hook 列表；`emit`、`serial`、`bail`、`waterfall` 依次走这个副本，每个 hook 走到时若已 `removed` 就跳过，`parallel` 也在调用前查。所以分发期间新登记的 hook 收不到这一次，分发期间被撤销的 hook 也不会再被调用。文档注释的说法是 "every matching listener still registered when reached runs"。
- **一个监听器出错不影响其他的。** `emit` 收集异常，最后合成一个 `AggregateError` 抛出；`parallel` 同样。`serial`、`bail` 遇到非空返回值就停，`waterfall` 由监听器自己决定是否调 `next()`。
- **卸载期间仍然收事件。** `_unload` 先等所有依赖它的 fiber 卸载完（注释："the effects of this fiber are only disposed after every dependent has unloaded"），然后才倒序执行效应的撤销函数。监听器的 hook 只在它自己的撤销函数执行时才置 `removed`。中间这段时间，fiber 已经离开 ACTIVE，它的监听器却照常被调用。`reflect.bind` 包装监听器时也不查 fiber 的状态。
- **加载期间也收事件。** 登记只要求 LOADING 及以后，所以 fiber 在激活函数里登记以后、激活完成以前，发出的事件就会送到它。

结论：Cordis 满足"不重"（按身份撤销），在快照与 `removed` 的意义下满足"不漏"，但不满足"不送给离开的人"，卸载中的 fiber 会收到事件，时间可以很长：它要等全部依赖者卸载完。

## 3. 演算现在有什么

- **反应。** `O-React n i` 由环境挑一个 Active 的 fiber n，在它下面 spawn 一个运行第 i 个处理器（`reacts (prog c)` 的第 i 项）的子 fiber，并把 `USpawn` 压到 n 的累加器上。`ReactConf.v`（定理 A）、`ReactSurv.v`（定理 B）都把"发生了哪些反应"当作已知。
- **登记。** 登记是对事件键 e 的一次操作：fiber n 在加载时执行 `POp e (On cb)`，服务的 `run` 拿到令牌 `next γ`，结果在 n 的累加器上记成 `UOp e p t g`，其中 t 就是这个令牌，g 是逆（`EventBus.reg_yields`：逆就是删掉自己令牌的那个 hook）。所以每个 hook 的令牌指向唯一一条 `UOp`，也就指向唯一一个持有它的 fiber。
- **登记与反应之间没有联系。** 现在哪条 hook 对应哪个处理器、该触发哪个 `O-React`，都不在模型里。
- **分发在启动期被排除。** `Listeners.v` 只建模登记，`Observe.bus_no_commute` 证明分发一旦进入启动模型，任何可容许的等价都不能让两次登记交换。这只约束启动期（插件在激活时读分发结果）；[EMIT-AUDIT.md](EMIT-AUDIT.md) 查过 dsh，读结果的分发都在运行期。P3 讲的正是运行期的分发，这一条不构成障碍。

## 4. 模型

### 4.1 不改核心：发出是一串反应

不给核心演算加新标签。`step` 不变，所有已有定理原样成立。发出写成一个由状态算出来的标签序列：

```
emit_labels γ e : list Label
  = 对 binds γ e 的 hook 列表依次取 (t, i)：
      设 n = holder γ e t（累加器里有 UOp e _ t _ 的那个 fiber），
      若 n 是 Active，产生 OReact n i，否则什么都不产生。
```

`EmitStep γ e γ'` 就是 `run_labels γ (emit_labels γ e) = Some γ'`。理由：

- `O-React` 只在 n 下面加一个 Inactive 的子 fiber、在 n 的累加器上压一个 `USpawn`，不改任何绑定，也不改别的 fiber 的生命，所以按快照逐个执行与一次性执行结果相同。这对应 Cordis 同步 `emit` 的快照语义：分发期间别人走不动。
- 发出既然只是若干 `O-React`，`ReactConf.react_agree` 与 `ReactSurv.react_survival` 对含发出的执行直接适用，不用重证。
- 回调就是处理器下标：`Cb := nat`，`On i` 登记的是登记者自己组件的第 i 个处理器。fiber 由令牌确定，不必放进回调。

**服务。** 第一版取 `Σ := EventBus nat`，所有键都是事件总线。以后要和别的服务并存，再借 `Services/Layer.v` 一类的组合，或者给 `St Σ` 加一个读出 hook 列表的投影并假设它对 `On`、`Prepend`、逆的行为。

**只送给 Active。** 这一条是模型的选择，与 Cordis 不同（第 2 节最后两条）。理由：

- 主张本身要求离开的人收不到。
- 给 Loading 或 Unloading 的 fiber spawn 反应子 fiber，会把 `USpawn` 压在启动轨迹中间或卸载途中，`ReactConf` 的不变式（`eplR`：反应 spawn 只在 Active 累加器的轨迹之上）不再成立。只送给 Active，`O-React` 原有的前提正好够用。

另写一个忠于 Cordis 的变体 `emit_labels_c`：不查 Active，只查 hook 还在。它不能直接用 `O-React` 表示（`O-React` 要求 Active），只用来陈述反例。

### 4.2 两段式分发（以后）

同步 `emit` 里监听器可以再发事件、登记、撤销登记、处置 fiber。要表达这些，得把分发拆开：`O-Emit e` 把快照放进状态里的一个待投递队列，`L-Deliver` 每次取队首，走到时再查 hook 还在、持有者还是 Active，满足就触发反应。这要给 `State` 加字段，所有 `mkState` 都要改，代价大，放到第一版之后，只在需要表达重入时再做。

## 5. 陈述

### 5.1 登记精确（不变式）

`HookExact γ e`：事件键 e 上的 hook 列表与"仍然有效的登记"一一对应。

- 列表里每个 hook `(t, i)` 恰有一个 fiber n 的累加器里有 `UOp e _ t g`，n 是装着的，g 是"删掉令牌 t"；
- 反过来，每个装着的 fiber 累加器里对 e 的每条 `On`/`Prepend` 登记，令牌都在列表里；
- 列表里令牌互不相同。

每一步都保持它：登记追加或前插一个新令牌（令牌 `next γ` 是新的），卸载弹出 `UOp` 时执行逆，恰好删掉那个令牌，`Emit` 不改状态。要用到的零件：`EventBus.reg_yields`（逆是删令牌）、`remove_tok_fresh`、`mem_remove_other`，以及"累加器里的令牌都小于计数器"。`Preservation.WF` 现在只对 fiber 名与 pid 有这一条（`wf_names`、`wf_pids`），令牌的这一条要补进 `HookExact` 或单独证。`OnByCallback` 不保持它，这正是 `on_by_callback_not_witnessed` 的内容；它对应的 Cordis 旧行为已经修掉，模型里不提供这个操作即可。

### 5.2 恰好一次（不漏、不重）

在 `HookExact γ e` 下：

- `emit_labels γ e` 里 `OReact n i` 出现的次数，等于 Active 的 fiber n 在 e 上登记处理器 i 的有效登记条数。
- 顺序就是 hook 列表的顺序，`Prepend` 的在前。

"不重"由令牌互不相同给出；"不漏"由反方向的包含给出。

### 5.3 不送给离开的人

- 对 `emit_labels`：产生的每个 `OReact n i`，n 在发出时是 Active。由定义直接得到，值得写出来，因为下一条说明它不是平凡的。
- 对 `emit_labels_c`（Cordis 的行为）：给一个具体实例。fiber B 提供事件总线，fiber A 依赖它并登记了监听器，A 还提供一个键给 fiber E。强制重启 A（`O-Restart A`）以后，A 进入卸载，但只要 E 还装着、还依赖 A 的那个键，守卫 `held` 就不让 A 撤销任何一项，包括它的登记；在这之间发出事件，`emit_labels_c` 送给 A。这是一个反例定理，不是不变式。它在演算里重现了第 2 节说的 Cordis 行为：撤销要等全部依赖者先卸载。

### 5.4 与已有定理的连接

- 含发出的执行就是含 `O-React` 的执行，定理 A 给出：两次以静止、无失败结束的执行，若留下相同的根和每个规范名下相同的存活反应，就在改名下一致。
- 定理 B 给出：哪些发出触发的反应能留到终点。
- 加上 5.2，可以把"存活反应"换成"发出时有效的登记"来陈述：同样的发出序列，若每次发出时各 fiber 的有效登记与 Active 状态在两次执行里对应，终态一致。这一条要先证 5.1、5.2，再看定理 A 的 `RxMatch` 能否由它推出。
- 实际结果（第 8 节 E4）：定理 A 的两条服务前提对事件总线都不成立，上面第一、三条都推不出来；定理 B 成立。

## 6. 对 Cordis 的建议

可以在 Cordis 上直接检验的一条：**卸载先停止接收事件，再撤销登记。** 具体做法是 fiber 离开 ACTIVE 时就把它全部 hook 置 `removed`（或者 `emit` 走到 hook 时检查 `hook.ctx.fiber` 是否仍是 ACTIVE），而不是等全部依赖者卸载完、执行到该效应的撤销函数时才置。

- 现在的行为下，正在卸载的插件仍会处理事件，而 fiber 的实例 `_instance` 在卸载一开始就已清掉，处理器面对的是拆了一半的插件。
- 加载期间收事件是另一个问题：激活函数里先登记、后完成初始化的插件，可能在初始化完成前就收到事件。是否也要挡住，取决于 Cordis 是否把"登记即生效"当作有意的语义，需要问作者。

## 7. 步骤与估计

| 步 | 内容 | 依赖 | 估计 |
|---|---|---|---|
| E0 | `theories/Events.v`：`Σ := EventBus nat`，`holder`、`emit_labels`、`EmitStep` | 无 | 100 行 |
| E1 | `HookExact` 及每步保持，含令牌小于计数器 | E0、`EventBus.v`、`Preservation` | 400–600 行 |
| E2 | 恰好一次（5.2）、只送给 Active（5.3 前半） | E1 | 200 行 |
| E3 | Cordis 行为的反例（5.3 后半），实例用 `vm_compute` 核对 | E0 | 150 行 |
| E4 | 与定理 A、B 的连接（5.4） | E2、`ReactConf`、`ReactSurv` | 实际约 200 行（含 `RegBus`） |
| E5 | 两段式分发（4.2） | 改 `State` | 大，暂不做 |
| E6 | 顺序与订阅区间的边界（第 8 节末） | E2 | 实际约 400 行（含例子） |

难点集中在 E1：服务是一般的 `Service`，登记的逆要从 `reg_yields` 一路带到卸载时的 `undo_step`，令牌的新鲜性要从计数器的不变式读出来。E0、E2、E3 都不大。

## 8. 进展

**E0、E1（2026-12-14）。** [theories/Events.v](../theories/Events.v)，555 行。下面记的是当时的样子；E4 把总线换成了只有登记的服务，见 E4 一段。

- **E0。** `holder`、`deliver`、`emit_labels`、`EmitStep` 按 4.1 节定义，`Σ := EventBus nat`。
- **E1。** `hook_exact`：每个可达状态里，每个事件键上的 hook 列表恰是它的有效登记，令牌互不相同，每个 hook 都是某个累加器上、在当前绑定的 pid 下的一条登记，反过来每条这样的登记都是一个 hook。`reg_holder_unique`：一条登记只由一个 fiber 持有。
- **两条前提**，都是对组件体的：不用 `OnByCallback`；每次 provide 的初始 hook 列表为空。以 `Recovery.Sub` 陈述（组件体的子程序里没有这样的操作或 provide），处理器也是组件，同样受约束。
- **不变式** `EInv` 是 `WF`、`Recovery.Prov` 加上 `Parts`：操作项的令牌与 pid 小于计数器，令牌在一个累加器内、在不同 fiber 之间都互不相同，每个操作项都是它令牌下记录的操作做出来的（`OpLog`，借幽灵记录 `oplog` 知道一个 `UOp` 是登记还是 `Emit`），以及 `HookExact`。
- **证法。** 每一步归到五种情形之一：不碰绑定、记录与操作项（`parts_frame`），一次操作（`parts_op`），一次 provide（`parts_prov`），撤销一次操作（`parts_undo_op`），撤销一次 provide（`parts_undo_prov`）。每种情形一条引理，`parts_step` 只负责把演算的每一步分到对应情形。与 5.1 节的预想不同，没有另证"令牌小于计数器"，`Recovery.Prov` 已经有，而且不要求任何服务假设；`StateInv.SInv` 有更强的描述，但要求同一键上的操作两两可交换，事件总线上的两次登记不可交换（`on_not_commute`），所以没有用它。（这条理由不对：`SInv` 要的是可撤销独立，不要求可交换，见 E4。）

**E2、E3（2026-12-14）。**

- **E2，恰好一次。** `emit_exact`：在不变式 `EInv` 下（可达状态都满足，见 `einv_run`），对绑定着的事件键，`emit_labels` 背后有一张 (令牌, fiber, 处理器) 表 `L`，发出的反应就是 `L` 依次映成的 `O-React`；`L` 里令牌不重复；三元组在 `L` 里，当且仅当那个 fiber 是 Active、没有被处置，并且在当前 pid 下持有这个令牌的一条处理器登记。不漏是"当"的方向，不重是令牌不重复加上一条登记只由一个 fiber 持有。顺序就是 hook 列表的顺序。
- **只送给 Active。** `emit_only_active` 是 E2 的推论。
- **发出能走完（2026-12-16，第二轮审查 G1）。** 原先 `deliver` 只查 Active，而 `O-React` 还拒绝已处置的反应者：反应者被处置以后仍是 Active，它的 `O-React` 走不了，整次发出在可达状态卡住，"恰好一次"只是对标签列表说的。现在 `deliver` 与 `Active` 都要求没有被处置，与 `O-React` 的守卫一致；`emit_runs` 证明，当这次发出的每个处理器编号都有对应的处理器、处理器组件不提供键时，整串反应都能走完（`EmitStep` 存在）：每次反应只 spawn 一个新的子 fiber、给反应者加一个撤销项，后面的反应者仍是 Active、未处置。处理器编号有效可以从组件推出（`emit_runs_reachable`）：不变式 `OpSrc` 说累加器里的每个操作项都是它所在 fiber 的组件体里的一个操作做出来的，记录 `oplog` 记下了是哪一个；初始成立，每一步保持（`osrc_step`：操作项只由 `L-Step` 从正在加载的程序取出，那是组件体的残余；令牌的记录只在取出时写一次；没有一步改 fiber 的组件）。于是只要每个组件体里的登记都指向本组件的处理器（`HandlersNamed`），处理器组件不提供键，provide 时登记表为空，可达状态上的每次发出都能走完。`Examples/EmitInFlight.v` 的 `emit_always_runs` 把它用在 5.3 节的组件表上。
- **E3，Cordis 的行为。** `emit_targets_c` 照 Cordis 的分发：凡是还登记着的 hook 都调用，不看 fiber 的状态。`Examples/EmitUnload.v` 的 `cordis_delivers_unloading` 走 5.3 节的实例：B 提供总线键，A 依赖它、登记处理器、提供另一个键给 E；强制重启 A 以后 A 在卸载，但 E 还装着，守卫 `held` 不让 A 撤销任何一项（`LUndo` 走不了），它的 hook 还在。这时 `emit_targets_c` 送给 A，`emit_labels` 什么都不送。整条执行用 `vm_compute` 核对。
- **与 5.2 节的出入。** 原设想按"出现次数"陈述，但标签的相等要求组件类型可判定，于是改成上面"存在一张表"的形式，它同时给出了顺序。

**E4（2026-12-14）。** [theories/EventsSurv.v](../theories/EventsSurv.v)，129 行；另在 [EventBus.v](../theories/Services/EventBus.v) 加了登记总线 `RegBus`。

- **换服务。** 定理 A、B 对服务的前提（良好行为、逆与状态无关）都是对服务的*每个*操作陈述的，不只是组件体里出现的。`OnByCallback` 的逆不是逆（`on_by_callback_not_witnessed`），所以完整的 `EventBus` 上这两条前提就不成立，无论程序怎么写。发出本来就不是组件体的操作（4.1 节），于是 `Events.v` 改用 `RegBus`：hook 与登记都一样，操作只有 `ROn`、`RPrepend`。E1 的第一条前提（不用 `OnByCallback`）因此并进了服务的类型，`OpLog` 也不再需要区分登记与 `Emit`；E1–E3 的结论不变。
- **定理 B 成立。** 对 `RegBus`，三条服务前提都无条件成立：`regbus_well_behaved`；`regbus_inv_uniform`，逆总是去掉自己的令牌；`regbus_shifted`，任意两次令牌不同的登记可撤销独立，所以不必看是不是共同提供者对。于是 `bus_sinv_run`：状态不变式 `SInv` 沿任何执行成立；`bus_react_survival`：`react_survival` 对总线不再要求服务的任何东西，剩下的只是对组件表的前提（有界、秩、provide 都会完成）与上游落定 `Up`。
- **定理 A 用不上。** 它要求令牌不可见（HTI），而 `bus_not_token_irrelevant`：用令牌 0 和 1 各登记一次，得到两个不同的状态；它要求共同提供者对的操作可交换，而 `regbus_not_commute`：两次 `ROn` 的顺序看得见。这不是证法的缺口：hook 列表的顺序本来就是分发的顺序，两次执行登记的顺序不同，终态就真的不同。所以 5.4 节的第一、三条要另起炉灶，要么按 hook 的多重集陈述（忘掉顺序与令牌），要么只比较分发的结果；这里没有做。
- **发出的反应能否留下。** `emit_survival`：从可达状态在键 `k` 上发出，`emit_labels` 依次是 `pre`、`O-React n i`、`post`。若 `n` 反应时上游已落定（`Up`），那么此后经 `post` 再接 `ls` 到达静止，子 fiber 留下当且仅当 `ls` 里没有标签击中它（`Hit`：处置或重启它的上游，或处置子 fiber 本身）。发出的其余部分永远不会击中它，因为 `emit_labels` 只有反应（`emit_labels_react`）。
- **没做的。** `Up` 仍是前提：在静止状态下，Active 的反应者的上游是否都 Active 且视图等于目标，需要一条"静止即落定"的引理，`ClosureProj` 有一个按组件集合的版本（`USettled`），还没有接上。（已补上，见下一段。）

**在静止状态发出（2026-12-14）。** `EventsSurv.v` 的 `emit_survival_quiet` 去掉了 `Up`：从一个可达的静止状态发出时，发出里的每个反应都在上游落定时送达，排在它前面的反应不碍事；它的子 fiber 留到静止终点，当且仅当发出以后没有标签击中它。

- **为什么不能直接用 `ReactTwo.up_quiet`。** 它只管在静止状态下走的那一个反应。一次发出是一串反应，第二个反应走的时候，第一个反应刚 spawn 的子 fiber 还是 Inactive，目标却可能不空，可以 `L-Begin`，所以状态已经不静止了。
- **换一个不变式。** `ReactTwo.AU`：每个装着的 fiber 都是 Active，视图等于目标。静止状态满足它（`au_quiet`，经 `quiet_settled`，用的是活性的义务）。一次反应保持它（`au_react`）：反应只改反应者的累加器、加一个 Inactive 的子 fiber，绑定不变，可见性不变，所以除了子 fiber 以外目标都不变；子 fiber 没装着，不受约束。由 `AU` 与 `WF` 得到 `Up`（`up_au`）：锥里的成员都装着，父亲由 `wf_parent` 给出，提供者由 `wf_bind` 给出。
- 前提只多了活性的义务（秩与它的界），总线本身仍然什么都不用满足。

**E6，顺序与订阅区间的边界（2026-12-15）。** [theories/EventsOrder.v](../theories/EventsOrder.v)、[theories/Examples/EmitInFlight.v](../theories/Examples/EmitInFlight.v)。回答[调研报告](../research/reports/相关研究保证的大性质.md) 2.9 节的两问。

- **投递先进先出。** 一次投递就是一个 `O-React`，在反应者下面 spawn 一个处理器子 fiber。一串反应的子 fiber 按反应的顺序取连续的名字，第 j 个是 `next γ + j`，父亲是第 j 个反应者，组件是它点名的处理器（`reacts_run`）。所以一次发出的投递按 hook 顺序命名（`emit_order`，接在 `emit_exact` 上），先发出的事件的每个投递，名字都小于后发出的事件的每个投递（`emit_fifo`）。名字记下的就是到达的先后。这是模型的构造（同步分发、投递时原子地 spawn 子 fiber），`emit_fifo` 只是把它记下来：它的证明只用计数器单调，换成任意两段执行也成立（第二轮审查 G4）。有内容的是 `emit_order` 与下一条的"处理不保序"。
- **处理不保序。** 两个已投递、还没开始的处理器子 fiber，target 都有时，可以按任意顺序开始（`begin_other`、`begin_any_order`：开始一个 fiber 不碰别的 fiber，也不改它们的 target）。所以后到的事件可能先被处理。要处理也先进先出，得像 L4 那样加调度条件；同步分发的 Cordis 里监听器在 `emit` 内依次跑完，相当于这样一条调度条件，演算的异步处理器没有它。
- **订阅区间的边界在两处。** 投递在反应者离开 Active 时停止（`emit_only_active`，E2）。在此之前投递、处理器还没开始的事件是在途的，它的去留由反应者的卸载决定：
  - 反应者卸载时要退役（`L-RetireChild`，处置）每个处理器子 fiber，并且子 fiber 还在时卸载完不了：不在装着的 fiber 没有子 fiber（`no_child_uninstalled`），走完 `L-Unloaded` 的反应者一个子 fiber 都不剩（`unloaded_no_child`）。
  - 退役时还没开始的子 fiber 永远不会运行：被处置又不在装着的 fiber，沿任何执行（含输入）都保持如此，直到被移除，名字也不会被重用（`retired_never_runs`）。所以在途事件被丢弃，而不是交给已撤销的处理器。这就是报告建议的"以处理时在场为准"，在场指处理器子 fiber 还没被退役。
  - 但退役不在离开 Active 的那一刻。依赖者还装着时守卫 `held` 让反应者什么都撤不了，这段时间里处理器子 fiber 照样可以开始。`EmitInFlight.late_processing` 走 E3 的实例：A 在 Active 时发出事件，两个处理器子 fiber 7、8 按 hook 顺序到达；强制重启 A 以后，E 还装着，A 既不能撤销也不能退役；读不到 A 的处理器 7 开始并进入 Active，A 一直在卸载。读 A 所提供的键的处理器 8 开始不了：键的拥有者离开 Active 以后键不可见，处理器没有 target（`owner_down_no_begin`）。
- **对 Cordis 的意义。** 第 6 节的建议"卸载先停止接收事件"在演算里只管到投递；处理器若不读本插件提供的东西，已投递的事件在插件卸载期间仍会被处理。要让卸载开始时在途事件也作废，可以在离开 Active 时就处置反应子 fiber，不等 `held` 放行。

**EDSL 的落实（2026-12-17）。** EDSL 的程序有了 `emit`（[EDSL.md](EDSL.md) 第 18 节），含义就是 4.1 节：运行时在发出的那一刻给出 `emit_labels`。EDSL 的运行时（rt.js 与在 Cordis 上的适配层）按第 6 节的建议只投递给 Active，并且在反应者离开 Active 时就处置还没开始的处理器子 fiber，不等 `held` 放行；处置是输入 `O-Dispose`，所以演算照样覆盖，对拍把它记成离开之后的一串处置。E6 的 `late_processing` 那种情形在 EDSL 的运行时里不再出现。

下一步可以是 5.4 节第一条的多重集版本，或者 E5。
