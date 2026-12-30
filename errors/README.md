# errors：错误处理进模型

设计见 [DESIGN.md](DESIGN.md)。

目标是一个自足的演算，规则按原则取舍（DESIGN.md 0.2 节），不照搬 Cordis；Cordis 的现状是证据，
不同之处整理成给 Cordis 的建议（DESIGN.md 第 7 节）。

本目录与现有形式化隔离：

- 代码放在 `errors/theories/`，逻辑名 `CordisErr`，可以 import 核心（`Cordis.*`），核心与
  `theories/Ext/` 不 import 它（`grep -rn CordisErr theories/` 应为空）；
- 有自己的 `_CoqProject` 与 `build.sh`，根目录的构建不变；
- 每个模块给出对核心的保守性定理。

要处理的错误：调度决定的失败、外部失败、暂时的接纳冲突
（[cordiverse/cordis#358](https://github.com/cordiverse/cordis/issues/358) 是 Cordis 中的例子）、逆的失败。

## 构建

先构建核心（根目录 `sh build.sh`），再：

```sh
sh errors/build.sh
```

## 公理

2026-12-27 对 `theories/` 中全部 423 条 `Theorem`/`Lemma`/`Corollary` 等逐条 `Print Assumptions`：只有 9 条用公理，
都是函数外延（`functional_extensionality_dep`），没有别的：`OptionalAsync.v` 的 `unfold_elift`、`oa_component`、
`oa_tables`、`oa_step`、`unfold_embed`、`oa_stable`，`AsyncIntersect.v` 的 `ai_tables`、`ai_step`，`Reconfigure.v` 的
`unfold_agree`。其余都不依赖公理。

## 进度

| 文件 | 内容 | 状态 |
|---|---|---|
| `theories/Superseded.v` | 4.0：过时的加载不记失败；核心的精化，安全性、进展、终止直接搬过来 | 完成 |
| `theories/Counterexamples/Admit.v` | 4.1：Cordis 接纳做法的反例（`O-Insert` 不检查冲突）下 #358 的两次执行 | 完成 |
| `theories/Queue.v` | 5.1：与已退役 fiber 冲突时排队；对应核心执行，终止，quiet 时队列为空（spawn 的静态义务之下），#358 排队后只有一种结局（`q358_one_outcome`，从固定前缀之后穷举） | 完成 |
| `theories/ViewFail.v` | 失败按视图记录：对应核心执行，安全性，quiet 时失败都在当前视图下，计算的对比例子 | 完成 |
| `theories/SubstVF.v` | 失败按视图记录下的可替换性（docs/properties/PROPERTIES.md P1）：一侧可多走私有步的两张表，执行双向对应，失败与记下的视图在改名下对应，静止时一起静止 | 完成 |
| `theories/SubstAsync.v` | 外部读取下的可替换性（docs/properties/PROPERTIES.md P1）：扩展程序上的关系 `EProgS`（两边读同一个请求），对每个外部世界展开后都是 `ProgS`，于是两张展开后的表执行双向对应；只在一侧读不行 | 完成 |
| `theories/SubstFailConf.v` | 含失败的合流搬到换行以后的表（docs/properties/PROPERTIES.md P1）：新表两次静止的生命周期执行在同样的 fiber 上以同样的标记失败，fiber、组件、活性与共享键的拥有者相同；新行不用检查任何东西 | 完成 |
| `theories/SubstQueue.v` | 接纳队列下的可替换性（docs/properties/PROPERTIES.md P1）：两张表的执行双向对应，队列与票号两边相同，静止（不能再接纳）时一起静止 | 完成 |
| `theories/OptionalViewFail.v` | 可选依赖下的失败视图：加载失败按当前完整视图归因，清除失败按下一次启动的完整视图判断；复用原生转移并保持状态良构性 | 完成 |
| `theories/SubstOptionalVF.v` | 可选依赖下失败视图的可替换性（docs/properties/PROPERTIES.md P1）：`OptionalViewFail` 合成的演算 `ovstep` 上，逐行 `XCompS` 相关的两张表执行双向对应，记下的视图在改名下对应；清除的判断两边一致（`clear_S`） | 完成 |
| `theories/OptionalViewFailExamples.v` | 可选提供者出现后，旧的失败可被清除，正在加载的过时失败转为无错误卸载并保留撤销记录 | 完成 |
| `theories/VTermination.v` | 新度量下的终止：失败按视图记录之后生命周期步仍不会无限进行（`TermWF` 的良基度量，只要秩与上界，不要组件体有界） | 完成 |
| `theories/Classify.v` | 合流包含失败，第 1 层：失败集合相同时控制状态合流（要 `Total`；从不经反应可达的状态出发、不要 `Total` 也不要失败集合相同的版本是 `FailConf.vcontrol_confluence_nt`） | 完成 |
| `theories/IdealFail.v`、`theories/FailCrux.v`、`theories/FailConf.v` | 合流包含失败，第 2 层：失败都是理想失败，两次执行失败集合相同；主定理 `vconfluence_failures`（不含 spawn；新义务 `HNoRej`、`HProv`）：失败的 fiber 相同，错误标记相同，失败时的视图在依赖上解析到相同的初始状态 | 完成 |
| `theories/StateConfF.v` | 合流包含失败，服务状态：终态中每个绑定的服务状态 ≃（`vstate_confluence`） | 完成 |
| `theories/SpawnConfF.v` | 合流包含失败，含 spawn：沿规范名在重命名意义下一致，失败的 fiber 也对应且标记相同（`vspawn_confluence`；spawn 义务 B：提供键的子组件与其他组件不交、不在根上插入、唯一的 spawner、每条路径至多一次） | 完成 |
| `theories/DynamicF.v` | 合流包含失败，与编排交错：相同存活组件的两次执行 quiet 终态一致；静态组装；重启不留痕迹、装了再卸等于没装（`vdynamic_agree`、`vdynamic_confluence`、`vstatic_assembly`、`vrestart_invisible`、`vback_to_old`） | 完成 |
| `theories/Async.v` | 确定的外部读取：按世界展开即核心组件表，核心定理原样适用；组件义务写在扩展程序上 | 完成 |
| `theories/OptionalAsync.v` | 外部读取与可选依赖的组合：两种次序是同一张表（`oa_tables`），扩展版汇总定理的四层，义务在带读取的程序上陈述（edsl/EDSL.md 15.4） | 完成 |
| `theories/AsyncIntersect.v` | 外部读取与反应（交集生命周期）的组合：两种次序是同一张表（`ai_tables`），安全、不死锁、恢复三层，合流不含反应（edsl/EDSL.md 第 17 节） | 完成 |
| `theories/AsyncKind.v` | 外部失败的归因：每个理想失败恰好是被拒的读取、程序失败、操作失败之一，只取决于依赖的初始状态 | 完成 |
| `theories/Resource.v` | 外部资源的释放失败：每一步都是核心的一步；没有静默的泄漏；全部卸载后每个获取都已释放或记为泄漏 | 完成 |
| `theories/FailExamples.v` | 失败合流的具体实例：前提全部成立，且确有 fiber 失败；依赖者在每个 quiet 调度中失败（`read_fails_every_schedule`），spawn 出的子组件失败、每个 quiet 调度都与算出的一致（`spawn_fail_agree`） | 完成 |
| `theories/CoreLiveTokenFrame.v`, `theories/ResourceExactness.v` | 全部卸载后，每个已入账的获取操作令牌在释放与泄漏日志中恰好出现一次（[证明与条件](RESOURCE-EXACTNESS.md)） | 完成 |
| `theories/HandleScope.v` | 提供出去的资源句柄活得比解析它的 fiber 长：还有别的已装上的 fiber 解析某个提供时，提供者累加器里这个提供之下的部分一步不变，其中的资源保持 `Live`；声明了私有键的子 fiber 装上的整段时间里句柄都有效（`child_keeps_handle`，edsl/PROTOTYPE.md 10.37） | 完成 |
| `theories/AsyncAcquire.v` | 异步获取是一个原子步：运行时在核心状态旁记下在途的获取，擦掉发起步就是核心执行；在途的获取总能作为 `LStep` 落下；没有能走的步时没有在途的获取（edsl/EDSL.md 13.6） | 完成 |
| `theories/Settling.v`、`theories/Compensation.v` | 被放弃的加载收尾（fork 核心 `4.0.0-rc.16+fork.8` 的 `Load.settling`）：每一步都是 `AsyncAcquire.v` 运行时的一步，也是资源账本的一步；目标转向之后只落地在途的那一步，之后 fiber 停在原地，直到 divert 或 restart；在途的获取总能落下，停住的 fiber 总能离开；没有 fiber 装着时没有在途、没有停住的，每个入账的获取恰好计一次。对照（`Compensation.v`）：fork.7 适配层的补偿（先交回、提交前被放弃就记作孤儿，等下一次加载释放），一个两组件的实例里依赖者在交回与提交之间被处置，结束时两个 fiber 都已移除、日志为空，获取仍被占着（edsl/FREER.md 34.8、35）。在途的 fiber 总在 Loading，保持在途的一步要么核心不动、要么是别的 fiber 的（`pending_loading`、`pending_waits`），发出与落地是程序的同一步；`Split` 去掉这个等待，`Table.lost_outlives` 是一条执行，依赖者发出获取后被处置，结束时没有 fiber、获取落进 `lost`（edsl/FREER.md 36 调度器找到的缺口） | 完成 |
| `theories/LiveCell.v` | 子 fiber 把读到的服务写进外层对象：写入存活时子 fiber 装上、视图里的供给都还绑着且撤不走，写入只在同一个视图下存活（edsl/EDSL.md 13.6） | 完成 |
| `theories/LateRef.v` | 加载与调用期引用无关：获取是可以询问引用的载荷，正在加载的 fiber 自己的引用一律答"没有"、获取只问自己的引用时，每一步都是核心的一步，引用的回答不影响走到的状态，合流照旧；两个前提各有反例（edsl/PARTS.md P-6） | 完成 |
| `theories/LateQuiet.v` | 静止时调用期引用不过期：外层 Active 时它的 `late-k` 块还在，单元格里是提供 p 当且仅当 `k` 此刻可见的提供是 p；块没有失败，图无环，不要服务的合流前提（edsl/PARTS.md P-5） | 完成 |
| `theories/BlockLocal.v` | 只有块动：块依赖的键的提供者变了，外层与别的块的记录、目标不变，也没有步可走；是 L1 的推论，一般形式是对 spawn 与提供封闭的组件集 `Sealed`；附两个反例（edsl/PARTS.md P-3） | 完成 |
| `theories/Reconfigure.v` | 只替换标为变了的组件，与全部替换、与只插入新版本的冷启动在改名下一致（`chg`、`rep` 是任意参数，未变的组件取 `rep c = c`；它们怎样由世界的回答定出是建模约定，`unfold_agree` 说明这个约定合理：回答相同的世界展开成同一个程序，用了函数外延；前提含 `NoFailed`；edsl/EDSL.md 13.6） | 完成 |

### 可选依赖下的失败视图

加载中的 fiber 使用 `Optional.xtarget`，同时检查可选依赖的存在情况是否改变，以及捕获的绑定 PID 是否仍然一致。
执行到显式的 `PFail` 时，视图仍有效就用原生 `LStep` 记为用户失败，视图过时就用原生 `LDivert` 进入卸载。

清除已记录的失败时，通过 `OptTermination.bt` 计算下一次 `LBegin` 会选中的完整视图。
相同的视图保留失败。目标不同或暂时不可装配时可以通过原生 `OReset` 清除。
紧随其后成功的 `LBegin` 会捕获一个异于历史失败的视图。

以上定理涵盖显式 `PFail` 的分类、清除守卫和原生转移的良构性。与作用域扩展的组合，
以及组合演算的终止性与合流性，需要独立证明。
