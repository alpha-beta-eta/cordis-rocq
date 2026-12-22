# B、C、D 组精读：综合

B、C、D 三组文献（[reading-list.md](../reading-list.md)）按主题拆成七份笔记，本页汇总它们的结论。笔记里凡是说"某定理已有"的地方，都在 `theories/`（必要时还有 `errors/theories/`、`keys/theories/`）里用 grep 核对过；汇总时又抽查了一遍，引到的定理名都存在。

| 笔记 | 文献 | 主题 |
|---|---|---|
| [p3_delivery.md](p3_delivery.md) | B02 Hadzilacos–Toueg、B03 Eugster、B05 Erlang、B14 Gomes | P3 事件投递 |
| [p4_state_transfer.md](p4_state_transfer.md) | B07 TTST、B08 Ekiden、B09 Kitsune、B10 Rubah、C08 Stoyle、C12 Shen–Bazzi、C16 Tedsuto | P4 重载保留状态，动态更新正确性 |
| [authority_noninterference.md](authority_noninterference.md) | B12/B13 seL4、B15 Miller、C01 Goguen–Meseguer、C02 Rushby、D15 浏览器扩展 | 完整性、权威、无干扰 |
| [compensation_deadlock.md](compensation_deadlock.md) | C03 Korth 等、C04 Garcia-Molina、C06 Kobayashi、C07 Padovani、D10 Yu | 补偿与恢复精确性，死锁与活性 |
| [deployment_reconcile.md](deployment_reconcile.md) | C05 Rehearsal、C09 Acto、C10 Kivi、C16 Anvil、C16 Boyer、C11 Nix、D06、D07 CUDF、D08 PubGrub | 部署、协调、原子升级、依赖求解 |
| [linking_incremental.md](linking_incremental.md) | C14 Hammer、C15 Cardelli、D02 Incremental、D03 Svelte/Solid、D13 一致性（coherence） | 从头一致、链接、反应式库 |
| [systems_components.md](systems_components.md) | D01 Swift、D04 livepatch、D05 eBPF、D09 Promise、D11、D12 Wasm 组件、D14 BIP | 系统与组件模型 |

没有开放全文、因此没读的：B-01 Cachin 教科书、B-04 Baldoni、B-06 Gupta–Jalote–Barua、B-11 Léger、C-13 Darwin。D15b Guha 只存到了摘要页。各篇读到什么程度，见各笔记开头。

## 1. 总的判断

- **文献承诺的大部分我们已经有。** 这些系统承诺的保证，大部分在演算里已经证明，或者几步就能推出。证明里的形式也普遍更强：它们多半只对一个算法、一次更新或公平调度成立，我们的对任意调度、任意输入历史成立。
- **真正需要扩展模型的有四处。**
  - 事件投递要有显式的发出（emit）步。
  - 重载保留状态要有不随撤销消失的持久部分。
  - 所有权转移。
  - 批次原子，也就是在途时把一批输入对外隐藏。

### 已证明、以前以为没有的

| 说法 | 已有的定理 |
|---|---|
| 从头一致（增量结果 = 重新计算） | `static_assembly`、`summary_static`、`esr`、`self_update`、`react_static`、`reconcile_complete`、`vstatic_assembly` |
| 链接可靠（Cardelli） | `link_checked`、`wf_reachable`、`link_confluence` |
| 协调最终稳定（Anvil 的 ESR） | `Ext/ESR.v` 的 `esr`，不需要公平性 |
| 安装顺序无关 | `install_order`、`dynamic_agree_perm`（`Ext/Orchestrator.v`），只对被接受的插入成立 |
| 回到旧集合 | `reconcile_complete`、`self_update` |
| 终态意义下的无干扰（不计终止） | `closure_state`、`closure_stateR`、`closure_quiet`；`sim_step`、`frame_step` 就是 Rushby 的 step consistency 与 locally respects |
| 撤回之后不再使用、版本迁移的移除保证（livepatch） | `withdraw_waits`、`unload_waits` |
| 电平触发反应的存在与唯一 | `Ext/Each.v` 的 `each_level`、`each_once` |
| 死锁自由加终止（Padovani 的 lock freedom） | `summary_live`，而且不需要公平性 |
| BIP 的组合保持死锁自由 | `summary_live`、`LiveLoc.v` 的 `eventually_settled` |
| 依赖求解的唯一解与预测 | `fix_unique`、`predict_settled`（充要） |

## 2. 对已有文档的更正

- **安装顺序无关的出处。** [docs/properties/PROPERTIES.md](../../properties/PROPERTIES.md) 第 5 节原说"安装顺序无关已由 `summary_static` 覆盖"，这不准确。`summary_static` 要求两边的 `scomps` 相同，而 `scomps` 是有序表。排列版本是 `install_order` 和 `dynamic_agree_perm`，只对被接受的插入成立，因为冲突的插入先到先得。这一处已在 PROPERTIES.md 改正。
- **[相关研究保证的大性质](../literature-properties.md) 的几处说法：**
  - **机密性。** 原说"机密性是空白"，这不对。以全部影响为闭包的终态无干扰已经由 `closure_state` 等给出。缺的是带改名的 purge 形式，以及把 `next` 当作公开的 nonleakage 形式。
  - **权威上界。** `value_moves` 只限制许可（plugin 能直接改什么），不限制 Miller 意义下的权威（能直接或经别人造成的一切）。对一次输入而言，沿依赖的权威上界已由 L1/L2 和 `fail_two` 给出；把一组插件当作攻击者的形式要一个跨表的 `closure_state`。
  - **补偿。** 原说"`recovery_exact` 足以推出 KLS 的正确性"，要收窄：只在 ≃ 就是相等、并且只看服务状态时成立。一般情形下它给出的是 R 取 ≃ 的 R-soundness。
  - **公平性。** Padovani 的 lock freedom 是"存在一条路径"的性质，不要求公平调度。`summary_live` 已经是"死锁自由加终止"的形式，比它强；字面形式"某条执行到达落定"还没有写成推论。

## 3. 各主题结论

### 3.1 P3 事件投递

- **进程对应一次化身。** 分布式里的一个"进程"对应 fiber 的一段 Active 期（一次化身），不对应 fiber 名。精确撤销加上反应不重放，使重载就像崩溃之后起了一个新进程。所以顺序保证只在一次化身之内陈述。
- **投递分三层。**
  - 已投递：发生了 `OReact`。
  - 已运行：子 fiber 到达 Active。
  - 留存：到静止时子 fiber 还在。

  "恰好一次"只在已投递这一层成立。对效果而言是至多一次，重载后不重投。
- **订阅边界。** 三篇论文都没有定义订阅边界，只有 Erlang 给了具体语义。演算里现有的行为是：
  - Loading 时、`ODispose` 之后、`ORestart` 之后都不投递。
  - 在途处理器随订阅者离开而被撤销，并且撤销精确（`parent_waits_child`、`effect_exact`）。
  - **真正的缺口：** `OReact` 只检查 Active，不检查 target。所以一个已经注定要重载的插件仍会收到事件，反应也可能对着过时的视图运行（链接与增量那份笔记独立发现了同一点）。修法有两种：一是加守卫，要求整个上游已落定，此后由 `react_survival` 给出其余部分；二是接受"已投递但丢失"。
- **分级。**
  - 已有：不重投、已运行层与留存层不丢（`summary_live`、`react_survival`）、终态与效果顺序无关（`react_agree`）。
  - 需要模型扩展：无创造、不重复，要有 emission 日志和一个新规则，建议名为 `ODispatch`。
  - 设计上不成立：已运行层的 FIFO。
- **对 PROPERTIES.md 第 3.4 节草案的更正。**
  - `OnByCallback` 的缺陷不是重复问题，而是顺序问题。
  - "不发给已离开的人"对显式处置已经成立，应改为"不发给注定要离开的人"。
- **现在就能证的小引理。** disposed 标志不复位；`EventBus` 的 token 唯一。

### 3.2 P4 重载保留状态

- **现状。** 核心演算里重载会丢失状态，而且这是已证的（`withdraw_initial`、`hit_loses`、`react_static`）。
- **要扩展的模型。**
  - 一张按键索引的持久表。用键而不用组件名，是因为组件名会随版本变化。
  - 持久操作不压撤销项，只有拥有者能碰。
  - 撤销 `UProv` 时把持久值存回持久表。
  - 新版本的 provide 携带迁移函数 μ : option Sp → Sp，`None` 表示首次安装。
- **新问题：写到一半。** `may_step` 允许被打断的处理器继续走，持久写可能只完成一半，要有提交纪律。方案 A 是每个处理器每个键至多一次持久操作，最简单，先做这个。方案 B 是在 `L-Done` 时提交。
- **候选陈述，按顺序：**
  - P4.0：卸载等步骤不改持久值。
  - P4.1：μ = keep 时重载保留状态，也就是 Kitsune 的自更新、Tedsuto 的空更新。
  - P4.2：升级后的值为 μ′(旧值)。
  - P4.3：相容的升级不可见。这一条接在 P1 S0 之后，R 取 τ̂ 的图。现在的 `Subst.v` 有五处要先推广：按键索引、覆盖持久表、`OpR` 相对于格式不变式、不依赖自反性、`reacts` 对齐。
- **静止条件。** 演算靠卸载而不是暂停，所以不需要静止条件。Kitsune 和 Tedsuto 里"等待完全静止导致死锁"的问题，在这里不出现。

### 3.3 完整性、权威、无干扰

- **单步完整性要一个具名推论。** 现有的 `value_moves` 只管 pid 不变的绑定，还要补两种情形：新建绑定、撤回自己的提供。然后像 Sewell 那样做成自反、传递的关系。整次执行的版本已有（`state_frame`（后拆为 `owner_frame`、`free_frame`）、`state_frame_react`）。
- **权威封闭由构造成立。** 核心没有运行时授权，`prog` 是固定的。
- **三条固有的信道，应当明说：**
  - **依赖者到提供者的时序。** 提供者的卸载要等依赖者（`withdraw_waits`）。这正是 Murray 用"跨分区的能力永不终结"堵住的那条信道，Cordis 堵不住。
  - **共同提供者。** `conflict` 检查会暴露另一个提供者是否在场。
  - **全局计数器。** 它经由违反 `HTI` 的服务泄露出去。
- **生命周期上的影响天然不传递。** `target` 只读直接提供者（`target_eq`），所以依赖图就是 Rushby 的 assured pipeline。可以写一个便宜的推论：C 离开，必然是因为某个直接提供者先变了。
- **术语。** "无干扰"至少有五种用法：
  - 安全意义上的两次执行比较；
  - 单次执行的完整性或 frame 性质；
  - 独立性或交换性；
  - Nix 意义上的多版本共存；
  - Rushby 的 locally respects，它对应我们的 frame 引理，不对应 LOCALITY 的波及范围。

### 3.4 补偿与死锁

- **精确撤销与 KLS 补偿。**
  - 一般情形下两者不可比；两者都适用时，我们的更强。
  - 我们是 KLS 定义 1 把 = 换成 ≃，并且只看服务状态。
  - 作为定理，它推广了 KLS 定理 1：去掉了约束 2（补偿原子），允许多个 fiber 和嵌套子 fiber 同时撤销。
  - 代价是前提更强：对每个 `CoPair` 都要静态地有 `RevertIndep`。
  - KLS 拿来比较的是"其余程序重新执行一遍"，我们只是同一条迹的投影。程序层面的版本要做成跨表的、形如 `Subst.Rel` 的陈述，属于模型扩展。
- **Garcia-Molina 的语义原子性就是 LIFO 的 Unloading。** 他禁止反向步等待，我们允许等待，并用 `waits_above` 证明等待无环。
- **Yu 的 CRDT 撤销。** 它在读取时过滤，相同的匿名操作算作一个意图，所以撤一个就撤了全部。我们按每次出现精确撤销。
- **活性。** 前提的划分与 Padovani 一致：死锁自由只需要 `Above` 良基，终止还需要 `Bounded` 和秩（第四轮审查后：终止不要 `Bounded`，只要有上界的秩，`TermWF.termination_wf`；`Bounded` 只给步数的数值界）。
- **两条具名推论。** 在 Rocq 里证"`Above` 无环 ⇒ 秩存在"（EDSL 已经算秩，但没有验证）；以及 Padovani 的字面形式"某条执行到达落定"。
- **真实的缺口。** 自己 spawn 自己的组件违反秩义务，要换成按 fiber 的秩，属于模型扩展。

### 3.5 部署与协调

- **Rehearsal。** 确定性对应 `dynamic_confluence`。幂等要看"再做一次"指什么：
  - 重复插入在设计上就不幂等。
  - 声明式的重新协调已证（`reconcile_fix`）。
  - 重启不改变终态，是一条便宜的推论。
- **Boyer 等（最接近的 Coq 前作）。** 他们证明的四项结果我们都已有，并且我们对任意调度成立，他们只对一个中心算法成立。他们明确拒绝用逆操作回滚，理由是逆操作会失败；我们的逆操作在类型上就是全函数（`St -> St`）。对外介绍时要点出这个假设。
- **原子与回滚。**
  - Nix 和 OSTree 的"原子"与"回滚"不适用：前者是切换一个符号链接，后者是崩溃原子性。
  - "全有或全无"的批次有一个便宜的终态版本：插入一批，若有成员失败就处置整批，由 `vdynamic_agree`，终态如同从未插入。在途时对外隐藏这一批，属于模型扩展，并且与 P2 相关。
- **依赖求解。** CUDF 和 PubGrub 的 NP 难度来自析取依赖、冲突和版本，我们都没有。版本求解属于编排器，在演算之外。
- **便宜的推论，三条：**
  - 回到旧集合（核心与 `errors/` 两版）；
  - 重启不改终态；
  - 一个组件为什么停在未激活：缺失键的链，类似 PubGrub 的失败解释。
- **应当明说的有意不保证：** 插入不幂等；重载不原子；没有 O(1) 回滚；冲突的插入先到先得。
- **术语。** "原子""回滚""事务""完全""一致"在这些来源里各有多种用法。我们的每一步都良构，但重载不原子，与 Boyer 的"incrementally consistent"同类。我们的撤销不应叫回滚。

### 3.6 链接与增量

- **从头一致与链接可靠都已证明**（见第 1 节的表）。
- **没写出来的两条。**
  - 从头加载那一侧确实能到达静止。可以由 `run_until` 加 `drun_lrun` 组装，`run_until` 不需要无 spawn 的假设。
  - 原地改一行组件之后的一致性，要把 `Subst` 与 `static_assembly` 结合。
- **一致性（coherence）。** "任一时刻，键 k 的所有消费者都解析到同一个 pid"，记作 `view_coherent`，由 `wf_view` 加上 `binds` 是函数直接推出，还没写。
- **唯一性的范围。** 我们的唯一性只在同时存在的 fiber 之间成立，不像 Rust、Swift、Haskell 那样在整个程序范围成立。这避开了 Racordon 指出的模块化问题，代价是新旧两个提供者不能并存。
- **生产库的承诺。**
  - 批次原子在任意调度下不成立：`ReachTwice` 在落定状态上连续施加两个输入，D 仍然开始两次。要成立就得有调度策略，属于模型扩展。深度为 1 的情形（同一个 fiber 的两个直接提供者在同一批里重启）看来可证。
  - 清理先于重跑，以及"清理看到的是旧值"，已有或只差具名推论。后者比 Svelte 那种暂时回退更强。
  - 恒等 cutoff 由 `reach_L1` 给出；按值的 cutoff 属于模型扩展。

### 3.7 系统与组件模型

- **livepatch 与我们同一族，取舍相反。**
  - 每个任务一个版本，对应每段生命一个视图：Loading 和 Active 已有，Unloading 要把 P2-tvc 扩展过去。
  - 移除保证即 `withdraw_waits`。
  - livepatch 承认迁移可能永不完成；我们靠 `Bounded` 证明终止（第四轮审查后：终止不要 `Bounded`，只要有上界的秩，`TermWF.termination_wf`；`Bounded` 只给步数的数值界）。
  - livepatch 允许新旧版本跨任务并存，我们每个键只有一个 pid，代价是依赖者要重启。`reach_L5` 证明这个代价减不下来。
- **新的推论：运行中途换一行。** 运行中途把一行换成与它 `CompR` 相关的行：在途的段落走完旧的续延，新的段落用新的 body。由 `run_init`（同一张表给出 `Rel γ γ`）加 `run_rel` 得到。这就是 kGraft 的惰性切换，并且推广了 `catalog_switch`（后者要求两行相同）。
- **Wasm 与 Swift。**
  - 句柄失效即陷入，对应 `checked_no_self_fail`。
  - "释放后不再使用"对应还没写的撤回后不用。pid 不复用也还没有引理。
  - 所有权转移属于模型扩展，P4 的状态交接会用到。
- **BIP。** BIP 的"无死锁"只是没有汇点状态，比我们的活性弱。它的组合结果我们都已有（`summary_live`、`eventually_settled`、`step_rel`）。BIP 的"universal glue"所依据的命题已被 Baranov–Bliudze 2016 指出有误，引用时要注意。
- **两边都没有的。** 输入持续到来时的活性。

## 4. 可以马上写的具名推论

2026-12-13 已完成的：

| 推论 | 完成情况 |
|---|---|
| 1 | `view_coherent`，与 P2c、P2a、P2b 一起写在 `Glitch.v` |
| 2 | disposed 部分完成（`disposed_stays`） |
| 3 | 完成（`no_use_after_withdraw`，在 `NoReuse.v`） |
| 5 | 核心版完成（`restart_invisible`、`back_to_old`，在 `Dynamic.v`） |
| 6 | 完成（`inactive_missing`） |
| 7 | 完成（`subst_midrun`，在 `Subst.v`） |

其余的还没做。

都很便宜，大多几十到一两百行。

1. `view_coherent`：同一个键的消费者解析到同一个 pid。和 P2c 一起写。
2. disposed 标志不复位；pid 与 `EventBus` token 不复用。
3. 撤回之后不再使用（`withdraw_waits` 加 pid 检查）。
4. 单步完整性：`value_moves` 补上新建与撤回两种情形，再做成自反、传递的关系。
5. 回到旧集合，重启不改终态，终态意义下全有或全无的批次。
6. 一个组件为什么停在未激活：缺失键的链。
7. 运行中途换一行（P1 推论，推广 `catalog_switch`）。
8. 生命周期中介：C 离开，必然是因为某个直接提供者先变了。
9. `Above` 无环 ⇒ 秩存在；某条执行到达落定。

## 5. 模型扩展，按价值排序

1. **P4 持久表与迁移**：先做 P4.0 → P4.1 → P4.2，P4.3 等 P1 S0。
2. **P3 的 emission 与 `ODispatch`**：先做静态订阅，再做动态总线。顺带决定 `OReact` 要不要检查 target。
3. **批次在途隐藏与调度策略**：与 P2s 相关。
4. **所有权转移**：P4 的状态交接要用。
5. **每个键允许的操作集**：防御一致性。
6. **按 fiber 的秩**：允许递归 spawn。

## 6. 要回 Cordis 核对的问题

- 一个注定要重载的插件，是否还会收到事件？
- 父插件卸载期间，子插件是否还在收事件？
- 同步嵌套的 `emit` 是否破坏因果序？
- 多个插件共用同一个函数时，按函数值 `unregister` 会不会删错钩子？
