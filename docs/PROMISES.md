# 对用户的承诺

本文按用户会做的事（装、卸、重启、升级、撞名、出错）列出演算能承诺什么。每条承诺写成一句话，附上撑着它的定理和限定。状态截至 2026-12-18；"撞名"一节的前两行 2026-12-29 更新。

读之前要知道三件事：

1. **这些是对演算的承诺，不是对今天的 Cordis 的承诺。** 演算与 Cordis 的差别见 [DESIGN.md](calculus/DESIGN.md) 第 2 节；"Cordis 现在"一栏没有另说时两个 Cordis（dsh 的与上游）都如此，其中的反例是 checker 在真实宿主（dsh 的 Cordis）上找到的（[checker/REPORT.md](../checker/REPORT.md)）。精化证明没有做，详见 [ROUTES.md](ROUTES.md) 第 8 条。
2. **承诺只覆盖守规矩的插件。** 守哪些规矩见 [CONTRACT.md](CONTRACT.md)。用猴补丁、`internal/*` 钩子、`globalThis` 跨实例共享的插件，不在任何一条承诺之内。审计过的 26 个热门插件里，这样的有 14 个（[PLUGIN-AUDIT.md](audit/PLUGIN-AUDIT.md)）。
3. **"状态"只指宿主管理的状态。** 也就是服务绑定、登记的条目、插件之间共享的服务状态。进程监听器、`globalThis`、子进程、文件、DOM 不在内，除非插件经 EDSL 的 `resource` 原语获取它们（[EDSL.md](../edsl/EDSL.md) 5.2 节）。

"限定"一栏里的前提名，含义见 [LEDGER.md](LEDGER.md)。

## 装

| 承诺 | 定理 | 限定 | Cordis 现在 |
|---|---|---|---|
| 装上以后，系统会停下来；停下来时，每个没在运行、也没有失败的插件都缺了某个依赖 | `summary_live`、`Glitch.inactive_missing` | 依赖无环（有上界的秩；不要插件有界，`TermWF.termination_wf`）；"停下来时缺依赖"只要依赖无环（`summary_settled_a`） | 依赖成环时永远停在 PENDING，不报错 |
| 装之前就能预测哪些插件会卡住，以及卡在哪条缺失的依赖链上 | `Predict.predict_settled`、`Structured.blame_chain` | 依赖无环；预测对落定、无失败的状态准确 | `checker/predict.mjs` 已对照真实 Cordis |
| 装一个插件，不会惊动与它无关的插件：依赖链之外的插件一步都不走 | `reach_L1`、`reach_L1_multi` | 起点落定；多个输入的版本取所有输入的波及集之并 | — |
| 加一个插件，不会让原本在运行的插件停下来 | `Locality.add_keeps`、`add_frame`、`settled_frame` | 新插件与已有插件没有提供冲突；前两条讲静态组装，搬到状态上要落定、无失败、整张表有秩 | — |
| 装的顺序不影响结果 | `Ext/Orchestrator.install_order` | 合流一档（见下文"重启"）；只对被接受的插入成立：冲突的插入先到先得 | — |

## 卸

| 承诺 | 定理 | 限定 | Cordis 现在 |
|---|---|---|---|
| 卸掉一个插件以后，服务状态如同它从没装过；还装着时，它已撤净的键上也是这样 | `summary_recovery`、`summary_recovery_key` | 插件用到的操作，服务的逆精确（`RevertibleU`），相遇的操作被覆盖（`Covers`） | 插件先做效应、后登记逆时，中途一次撞名就泄漏，停用后也撤不掉（A 类，6 个插件，其中 5 个撞名后再也装不回去）；正常卸载就残留路由（A′ 类，2 个插件） |
| 一次卸掉一批（一个插件连同它的子插件，或者全部），也如同它们从没装过 | `summary_recovery_group` | 同上；组内可以按任意顺序卸载 | — |
| 全部卸完，一个插件、一个绑定都不剩 | `summary_clean0_a` | 可达（经编排执行）、静止、依赖无环（`Acyclic`；`Above` 良基与有秩的推论是 `summary_clean0`、`summary_clean0_r`）；允许失败（原来的 `summary_clean` 借用了合流一档的全部前提） | — |
| 卸提供者时，依赖它的插件先停，全部停完才开始拆提供者 | `Ordering.unload_waits`、`provider_outlives` | 无 | 两个 Cordis 都如此。单独撤销效应的路径原有漏洞（上游 #305：依赖者清理还在途，提供者就关了服务），上游由 #353 修复，dsh 由 `c5b1a79` 修复 |
| 卸掉以后，它提供过的东西不会再被任何插件用到 | `NoReuse.no_use_after_withdraw` | 无 | EDSL 另有运行时保证：卸载后闭包作废（`seal`） |

外部资源释放失败时（`release` 抛错），受管状态照常撤销，资源记为泄漏，不会静默丢失（`errors/Resource.v` 的 `rinv_reachable`、`all_unloaded`）。

## 重启

这里的重启指插件自己重启，或者它依赖的服务重启。

| 承诺 | 定理 | 限定 | Cordis 现在 |
|---|---|---|---|
| 重启不留痕迹：不论中间重启过多少次，停下来时都和没重启一样 | `Dynamic.restart_invisible` | 合流一档：服务对插件用到的操作满足合流规格（`ConfHypsU`），插件无环（不要有界，也不要完整提供），终态无失败；允许失败的版本见 `errors/DynamicF.vrestart_invisible` | 服务重启一次，功能就静默消失（C2 类，4 个插件） |
| 依赖重启时，只有直接或间接依赖它的插件跟着重启 | `reach_L1` | 起点落定 | — |
| 跟着重启的插件，每个至多重启一次 | `reach_L4` | 起点落定、只有这一次输入、插件不 spawn，或插件 spawn 但没有带着子 fiber 加载失败（`reach_L4_safe`）；否则要求调度是耐心的（`reach_L4_patient`） | 两个 Cordis 的调度都不耐心，含 spawn 的两个反例都复现了（上游 `2d9c081`、dsh `fcc0ad4`，[LOCALITY.md](properties/LOCALITY.md) 第 3.2 节末） |
| 重启期间，插件读到的依赖始终是同一份一致的快照，不会新旧混用 | `Glitch.glitch_free`、`GlitchTVC.tvc_reachable` | 无 | — |

## 升级与改配置

| 承诺 | 定理 | 限定 | Cordis 现在 |
|---|---|---|---|
| 改配置等于卸旧装新，最终结果和直接装新的一样 | `Dynamic.dynamic_agree` | 合流一档 | dsh 换模块版本时正是这样做的 |
| 不论更新、升级怎样交错，最终结果等于每个插件带着最后的数据冷启动 | `Ext/Reload.update_static`、`upgrade_static` | 扩展模型（数据并进组件名；模型里数据只能经更新改变，不重启的写入不在模型内） | 写了数据却不重启，结果取决于重启时机（`Examples/WriteNoRestart.v`） |
| 新版本不接受旧数据时，这次升级不生效，旧版本照常运行 | `Ext/Reload.upgrade_rollback` | 同上；被拒绝的升级在编译时就丢掉了，没有"先试新版本再退回"的过程 | — |
| 运行中途把一个插件换成外界看不出区别的实现，其余插件观察到的一切都不变 | `Subst.subst_midrun`（只换一行、其余行与自身相关时是 `subst_one` 加 `rel_indist`；只碰公共键是一个充分条件） | 新旧两行逐行相关；"看不出区别"要靠关系 R、O 本身选得细（公共键上 R 自反、相关输出相等），`subst_midrun` 对任意 R、O 成立，取全关系时公共键上两边的状态可以不同；状态表示变了的键要先迁移（下一行） | — |
| 运行中途换成状态表示不同的新版本，先迁移已有的状态，此后与不换的执行一步对一步地对应 | `Migrate.migrate_midrun`、`migrate_one` | 迁移有左逆；服务的每个操作在每个键上都在新表示上有对应（`HμA`，不只旧代码用到的）；新旧两行在迁移的图下逐行相关 | — |

## 撞名

核心演算里，撞名的插件插不进来，已经在运行的不受影响。扩展给出了更细的行为，这些都还不是 Cordis 的行为。

| 承诺 | 定理 | 限定 | Cordis 现在 |
|---|---|---|---|
| 与已在运行的插件撞名的插件，插入时就被拒绝，不会半途失败 | `O-Insert` 的前提（[RULES.md](calculus/RULES.md)）；`errors/Counterexamples/Admit.core_refuses` | 无 | 已发布的版本：运行时才抛错；重载提供者时新实例可能永久 FAILED（[cordiverse/cordis#358](https://github.com/cordiverse/cordis/issues/358)）。上游 `2fa9086`（[#503](https://github.com/cordiverse/cordis/pull/503)，2026-12-29，尚未发布）：不拒绝，后来者停在 PENDING 等名字，`apply` 不运行 |
| 替换提供者时，新的先排队，旧的移除后自动接上 | `errors/Queue.q358_obs`、`qquiet_empty` | 扩展（接纳队列）；spawn 出的组件不与可插入的组件撞名 | 已发布的版本：同上。上游 `2fa9086` 已做到：名字释放后自动加载 |
| 插件内部用的服务名互不冲突；同一个插件可以装两份 | `keys/ScopedSafety`（插入、spawn、反应永不冲突） | 扩展（键卫生）：服务默认私有，要给别人用须导出 | 不支持 |
| 两个插件导出同一个名字时，按优先级选一个；并列时谁都不生效并报告；赢家离开，另一个自动接手；谁也不因撞名而失败 | `keys/ScopedDynamic.kdynamic_confluence`；接手 `keys/Takeover.takeover`、`takeover_sel`（依赖者还是原来那个，绑到终点上选中的一方）、`takeover_tied`（剩下的并列时依赖者不运行，由 `tied` 报告）；实例 `TakeoverEx.ex_takeover` | 扩展（键卫生）；结论在静止的终点上。依赖者是用户插入、没有处置过的根；表有秩（按原始名字算；秩不必有上界，组件体也不必有界）、满足 kSub；私有依赖可见；"剩下的一方在终点被选中"、"依赖者在终点没有失败"是前提，定理新给出的是依赖者还是原来那个。败者是否要重新加载没有定理：它若还依赖赢家导出的别的名字，就会重载 | 输的一方只打一条警告；赢家停用后无人接手 |
| 路由、工具名、提示段撞名时，结果是一个确定的值，与安装顺序无关 | `Services/Contrib.resolve_perm` | 扩展（贡献键） | 撞名抛错，或者被"复用"给别的插件 |

## 出错

| 承诺 | 定理 | 限定 | Cordis 现在 |
|---|---|---|---|
| 失败的插件就像没装：其余插件是否在运行，与不装它时相同 | `FailAbsent.fail_absent`；局部版本 `FailLoc.fail_absent_loc` | 落定状态；只覆盖谁在运行。全局版本要整张表有秩、装着的组件都完整提供；局部版本只对一个对提供者封闭的组件集要求秩与完整提供 | — |
| 一个插件失败，影响不出依赖它的那部分 | `FailAbsent.fail_two`、`fail_dependent`；局部版本 `FailLoc.fail_two_loc`、`fail_dependent_loc` | 落定状态；只覆盖谁在运行，不覆盖服务状态。全局版本要整张表有秩、装着的组件都完整提供；局部版本只对提供者闭包要求 | — |
| 一组守规矩、自成一体的插件，不受组外插件出错或违规的影响 | `ClosureLoc.closure_agree`、`ClosureProj.closure_state`、`RecoveryLoc.summary_recovery_loc`、`LiveLoc.eventually_settled` | 这组插件依赖闭并满足义务；服务状态的部分还要求组外插件不操作组内的键，并且 U 的组件会做的操作满足 `WellBehaved`、`UniformInv`、`TokIrr`；恢复只要 n 在执行中以那个组件出现过，终态里 n 可以已不存在；`closure_state` 的两次执行只要求 U 留下的根组件序列相同，组外的插入、撤销、重启可以不同；活性第 3 层要求这组与组外之间没有依赖边或 spawn 边，并对这组公平 | — |
| 加载半途中依赖变了，这次加载的失败不记下来 | `errors/Superseded.sfail_current` | 扩展（errors/） | — |
| 停下来时，留下的每个失败都是针对当前的依赖：依赖变了的失败已经清除并重试 | `errors/ViewFail.vquiet_current` | 扩展（失败按视图记录） | 失败的插件不随依赖恢复而重跑，路由从 1 条泄漏变成 0 条 |
| 一个插件没在运行时，总说得出原因：一条沿着它声明的键、和本该提供这个键的插件走下去的链，终点是某个插件的失败（带错误种类，撞名记为 `EConflict`）、某个键没有任何装着的插件提供，或者某个运行着的插件没有提供它声明要提供的键 | `Explain.no_silent_failure`、`explain_sound`（推广 `Structured.blame_chain`，不再要求完整提供）；实例 `Examples/ExplainEx` | 落定状态；整张表有秩（没有秩时，互相依赖的两个插件可以都说不出原因）。给出的是一条原因，不是全部 | — |
| 缺依赖而没运行的插件，依赖回来以后自己运行，不用重装：还是原来那个插件、原来的名字；落定时它在运行，当且仅当它声明的键都有人提供 | `Explain.recover_visible`、`recover_auto`、`root_predict`、`root_stays`；实例 `Examples/ExplainEx` | 落定状态；用户插入、没有处置过的插件；它自己没有失败。`recover_visible` 只要这些；`recover_auto` 把"键都有人提供"换成"提供者在运行"，为此要装着的组件都完整提供（`CInv0`，组件体不必有界），否则为假。`root_predict` 说是否运行只取决于现在装着哪些没失败的插件，要整张表有秩（它还要秩有上界，`root_predict_rank` 不要）；哪些插件失败与历史有关 | — |
| 核心里失败的插件不会自己重试，原因消失以后也不会，要用户或监督者重置它；errors/ 里因依赖而起的失败在依赖变化时清除并重试 | `Explain.failed_stays`；`errors/ViewFail.vquiet_current`；监督者 `Ext/Supervisor.v`、`Ext/Escalate.v` | 这一条是边界，不是保证 | hmr 在组件文件下次改动时重试 FAILED 的组件 |

## 没有承诺的

- **插件之间的隔离。** 一个插件不能篡改另一个插件或宿主，这不是生命周期的问题，不在范围内（[docs/research/isolation.md](research/isolation.md)）。
- **插件市场、自更新、bundle。** 编排别的插件的插件，义务在 [EXTENSIONS.md](extensions/EXTENSIONS.md) 的编排者一节，没有对用户的承诺。
- **快慢。** 一次改动后的步数只有粗的上界，由波及集里每个秩的插件个数决定，与其余插件无关（`ReachCost.reach_L3_bound`）；单个插件的步数不超过一个加载周期的步数（3Kb+4，Kb 是插件体的效应数上界）乘它的依赖变化次数加二，依赖变化又只来自它所依赖的键的提供者的步，加上它被撤掉的那一次（`ReachFiber.fiber_bound`、`fiber_pre`）；没有时间的界（[LOCALITY.md](properties/LOCALITY.md) 的 L3）。
- **插件的业务逻辑对不对。** 不在范围内。
