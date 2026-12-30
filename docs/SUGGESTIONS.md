# 给 Cordis 的建议

本文把散在各文档里的"对 Cordis 的建议"汇成一份清单，按它与作者已有决定的关系分组。状态截至 2026-12-23（上游 `8dece7f`，dsh `9e7a095`）；其中 #358 与差异 c（2.1 节、第 3 节的 c、第 6 节）2026-12-29 按上游 `2fa9086` 更新：#358 已由 [#503](https://github.com/cordiverse/cordis/pull/503) 修复，尚未发布，dsh 带的 Cordis（到 4.3.0）还没有这项修改。其余各条没有对照 `2fa9086` 重新核对。

读之前要知道四件事：

1. **建议出自演算，不出自对 Cordis 的模仿。** 每条建议先有演算里的原则和定理，再拿 Cordis 的现状对照（[DESIGN.md](calculus/DESIGN.md) 第 2 节的"取向"与"对 Cordis 的建议"两栏）。Cordis 已经做对的地方，演算跟着它，不在本文。
2. **建议建立在作者已有的决定上。** Shigma 在 issue 与 PR 里说过的设计决策汇总在 [research/shigma/](research/shigma/README.md)（195 条，引文逐字核对）。每条建议都写明作者的相关决定，并按它们的关系分组：
   - 在作者自己的原则下属于遗漏或回退的，可以直接提（第 2 节）；
   - 作者没有表态的，要先讨论（第 3 节）；
   - 作者已经作了相反取舍的，不再提，或者只改成文档约定（第 4 节）。
   下文的 #编号都指 cordiverse/cordis 的 issue 或 PR。
3. **对照两个 Cordis。**
   - 第 1–4 节针对上游 Cordis，"上游现状"按 cordiverse/cordis 的 `8dece7f`（2026-12-21）核对。不带前缀的行号都是上游 `8dece7f` 的；本地的 `D:\cordis` 检出仍停在 `1d10b98`，但已经 fetch 到 `8dece7f`。
   - 第 5 节针对 dsh，其中 dsh 的 Cordis（dsh 源码里 vendored 的那份）按 dsh `9e7a095` 核对。
   - 两个 Cordis 在各差异上的异同，见 DESIGN.md 第 2 节的总表。
4. **提不提、什么时候提，由人决定。** 本文只排出材料和次序（第 6 节）。对外提 issue 是对外的动作，每一条都要先确认。

作为证据引用的 `checker/` 已于 2026-12-23 封存：引用的文件与结论都还在，也仍可运行，但不再加新结论。新的审计证据，包括要在新版上重跑的，放在 [cordis-check](https://github.com/alpha-beta-eta/cordis-check) 与 [cordis-check0](https://github.com/alpha-beta-eta/cordis-check0)。`difftest/` 不在封存之列。

## 1. 已经落实或已关闭的

| # | 建议 | 结果 |
|---|---|---|
| p | 注销事件监听器按 hook 身份，而不是按回调 | 上游已改（`events.ts:338` 的 `_unregister`），#242 起分发中途注销的 hook 也跳过。dsh 的 Cordis 也已同步（dsh `vendor/README.md` 的 U4 搬进了 #242，dsh `events.ts:328-337`） |
| #305 | 单独撤销效应时，依赖者的清理还在途，提供者就关了服务 | 2026-12-06 关闭，修复是 #353。修法与 dsh 的 Cordis 早先的修复（dsh 提交 `c5b1a79`）相同：效应的包装留在所有者的列表里，直到异步清理完成（上游 `fiber.ts:1048-1064`，dsh `fiber.ts:548`）。`effect-inflight.mjs` 在上游 `8dece7f`、dsh `9e7a095` 上都不再复现 |
| #358 | 与正在卸载的旧实例撞名时排队（2.1） | 2026-12-29 关闭，修复是 [#503](https://github.com/cordiverse/cordis/pull/503)（`2fa9086`，尚未发布）：组件声明 `provide`，名字被占时 fiber 停在 PENDING，名字释放后自动加载。差异 c 的"声明提供集合"也随之落实，剩下的见第 3 节 c |
| #194 | `update()` 与生命期并发 | #398、#403 让更新进队列，与生命期串行（"A fiber runs one phase at a time"），#194 关闭 |

## 2. 可以直接提的：作者已有决定下的遗漏与回退

这几条都有定理，也在真实 Cordis 上复现过，改动范围小。除 2.1 外，每一条都能指到作者自己说过的原则，只是现在的实现没有做到。所以提法都是"补齐某个已有决定"，不要求作者改变取舍。

第 2 节四条都已在我们的私有 fork（`alpha-beta-eta/cordis`，本地 `D:\cordis-fork`，约定见其 `FORK.md`）里实现：每条一个提交，带测试。fork 的 `main` 2026-12-25 拉成线性以后，四条是 `main` 上的 `cae652f`（2.2）、`5f4539d`（2.3）、`1eaf136`（2.4）与 `46ea981`（2.1）；2.2–2.4 另各有一个从上游 `8dece7f` 切出、内容相同的分支 `fix/wait-children-reading-ancestor-provision`、`fix/skip-hooks-of-inactive-fibers`、`fix/superseded-load-binding`，2.1 的修改连同 "failures per view" 提交 `23f5bff` 里它的一处修复，原打算送上游前挑到 `upstream-main` 上（fork 的 `FORK.md`），#358 修复以后不必再送。提 issue 时可以附上这些提交作为建议的改法。fork 的 `main` 上，core 的测试全过，四条对应的复现脚本都不再复现，没有改动的 `effect-inflight.mjs` 照旧不复现。

### 2.1 与正在卸载的旧实例撞名时排队（#358，上游已修复）

- **上游的修复（2026-12-29）。** [#503](https://github.com/cordiverse/cordis/pull/503) 删去 `apply` 里动态调用的 `ctx.provide(name, value)`，改由组件声明 `provide: [...]`，fiber 在加载之前一次占住全部名字；有一个被别的 fiber 占着，就一个也不占，停在 PENDING，等名字释放后再加载。它与演算的 `Q-Insert` 一样在 `apply` 运行之前等待，所以没有下面 fork 做法"先跑了一部分 `apply`"的代价；但它对没有退役的占用者也等待，演算则拒绝（见第 3 节 c）。在 `2fa9086` 上用声明式写法重跑 #358 的场景：新实例先 PENDING，后 ACTIVE，依赖者依次读到 `[1, 2]`。例外是没有声明 `provide` 的旧式 `Service` 子类，名字要到构造时才推断出来，撞名时构造函数已经开始运行。以下是修复之前的记录。
- **修复前的上游现状（`8dece7f`）。** 冲突在 `provide` 运行到时才抛错（`reflect.ts:356`），不重试。重载提供者时，旧实例还在卸载，新实例撞名后永久 FAILED。
- **作者的相关决定。** #358 在 12-12 有一条补充（asukaminato0721，提交者本人）：上游 `f54ace1` 起，独立的提供者不等 `dispose()` 就重新插入，不需要依赖者也必然失败。作者 12-26 回复，认为 #359、#471 两个修法都不合适：`UNLOADING` 不只来自 dispose，也来自重启、配置更新与依赖暂时缺失，让别的 fiber 在此期间接管，会抢走只是在重载的提供者的名字；更有希望的方向是与 `inject` 并列的声明式 `provide`（"closer to the paper's `O-Insert`"）。#503 就是照这个方向做的，名字在重启、更新、失败期间都不释放。
- **当时的建议。** 与正在卸载的旧实例撞名时排队，旧实例移除后自动接上。
- **fork 里的实现（不再需要送上游）。** 分支 `feat/queue-retiring-provider`，提交 `46ea981`。Cordis 在插入时不知道提供集合，演算的 `Q-Insert` 排队做不到，只能在 `provide` 撞名时处理：占着名字的 fiber 已开始处置（`isDisposed`）时，`provide` 抛 `RetiringConflictError`；以它结束的加载不报错、不记失败，回滚已登记的效应，停在 PENDING（快照带 `waiting: ['svc']`），旧绑定一从 store 删掉就重新加载。与未在处置的提供者撞名照旧失败，对应演算里对未退役 fiber 的拒绝。与演算的差别：排队前已经跑了一部分 `apply`（效应会回滚，但 `apply` 里的非效应副作用不会），这正是 errors/DESIGN.md 5.1 节说的"运行时才知道提供集合"的代价。`await fiber` 在等待期间按 PENDING 拒绝，消息写明在等哪个服务。复现脚本 `difftest/cordis/reload-conflict.mjs`（12-23）：上游 `8dece7f` 与 dsh `9e7a095` 上新实例 FAILED、依赖者 PENDING，fork 上两者都 ACTIVE。
- **原则与证据。** 排队后只有一种结局：`errors/theories/Queue.v`（`q358_queued`、`q358_blocked`、`q358_obs`、`q358_one_outcome`），可替换性见 `SubstQueue.v`。不排队时，`Admit.v` 算出两种执行。

### 2.2 经祖先 provide 读服务的子 fiber，卸载时也要等（补齐 #196）

- **上游现状。**
  - 子 fiber 不经 inject，就能沿父链读到父 fiber 自己 provide 的服务（`locate`，`reflect.ts:119-140`），但它不在那个 provision 的 `dependents` 里。
  - 父 fiber 卸载时，provide 的逆与子 fiber 的 dispose 是两个效应，并发执行（`fiber.ts:789-791`）。provide 的逆只让出一个微任务就删掉服务（`reflect.ts:363-374`），子 fiber 的异步清理之后再读就抛错。
- **作者的相关决定。**
  - 沿父链读祖先的服务是有意支持的：`locate` 的查找由 `667a899`（2025-04）引入；`ctx.get` 的 JSDoc 写明祖先提供的服务可读。
  - #196（`9cad5e8`，2026-10-14）定下"提供者等全部依赖者卸载完，再清理自己的效应"。它保护了经祖先 *inject* 读服务的子 fiber（测试 "retains an ancestor injection until its child finishes cleanup"），也保护了显式 inject 父 fiber 服务的子 fiber（"waits for a child that explicitly injects its parent service"）。经祖先 *provide* 读服务的情形不在其中。
  - 同一 fiber 的效应之间并发是有意的，见第 4 节第 1 条。
- **建议。** 补上 #196 漏掉的这一种情形，有两种做法：
  - 把这样读到服务的子 fiber 记进那个 provision 的 `dependents`；
  - 或者让父 fiber 撤销 provide 之前，先等自己的子 fiber 退出。这是演算的差异 j。

  两种都不改变效应之间并发的默认。
- **fork 里的实现。** 分支 `fix/wait-children-reading-ancestor-provision`，提交 `515a9d8`，取第二种做法的变体：fiber 卸载、撤销效应期间，`provide` 的逆在等完依赖者之后，再等这个 fiber 的子 fiber 全部处置完，才删掉服务。效应仍然并发启动。经 `fiber.leak()` 移走的子 fiber 不等；为此把 `leak()` 与内部"把收集到的效应挪进所属效应节点"的那一步分开（后者原先也调用 `leak()`）。`teardown-order.mjs` 在 fork 上 `direct`、`separate`、`same` 三种写法都读到服务。
- **原则与证据。**
  - `difftest/cordis/teardown-order.mjs` 的 `direct` 写法（`ctx.provide` 之后直接 `ctx.plugin(child)`）是最自然的写法，它在上游 `8dece7f` 与 dsh `9e7a095` 上都复现，此前在上游 `1d10b98`、dsh `841f76d`、`fcc0ad4` 上也复现。只有把两者放进同一个效应迭代器的 `same` 写法读得到。
  - 演算里，`USpawn` 在后进先出序列中的等待（`parent_waits_child`）与守卫 `held` 一起，保证依赖者在提供者的全部效应都还在时卸载（RULES.md 4.2 节）。

### 2.3 fiber 离开 ACTIVE，它的监听器就算已移除（#242 的延伸）

- **上游现状。**
  - hook 只在撤销登记时才置 `removed`（`events.ts:338-339`），分发只跳过 `removed` 的 hook，不看 fiber 的状态（`events.ts:189-203` 等）。
  - 卸载先等全部依赖者退出，才执行到这一项的撤销。所以正在卸载的 fiber 仍会处理事件，而这时插件实例已经清掉，处理器面对的是拆了一半的插件。
  - #480 起，离开 LOADING/ACTIVE/UPDATING 的 fiber 不能再登记效应、监听或 task（`assertLive`，`events.ts:356`），但已登记的 hook 照样收到事件。官方指南让处理器开头自己检查 `if (!ctx.fiber.isLive) return`（`docs/guide/advanced/fiber.md:187`、`:218`）。
  - #478 起 `Context` 上的事件方法已弃用，事件改在具体的 `EventEmitter` 上定义。这不影响本条。
- **作者的相关决定。**
  - #242（2026-10-26）里，他把 "a plugin disposed by an earlier listener still receives the event while unloading" 列为问题，并选了 DOM 的模型："additions take effect from the next dispatch, while removals take effect immediately, including in dispatches already in progress"。
  - 他还要求不为每个监听器在每次分发时分配包装函数，改为在调用前检查 `hook.removed`。
  - #332："By design, a listener is registered and removed synchronously."
- **建议。** fiber 离开 ACTIVE 时，把它的 hook 全部置 `removed`；或者分发走到 hook 时，检查它的 fiber 是否仍 `isReady`。两种都只在调用前看一个标记，不新建包装。
- **fork 里的实现。** 分支 `fix/skip-hooks-of-inactive-fibers`，提交 `f99ab14`（线性 main 上是 `5f4539d`），取第二种做法：各分发方式（含 `cascade` 与 `error` 事件的上报）在调用前检查 `hook.removed || !hook.ctx.fiber.isLive`。用 `isLive` 而不是 `isReady`，与 #480 的 `assertLive` 一致，所以 LOADING 期间登记的监听器照样收到事件，上面"要问作者的一点"维持现状。指南 `fiber.md` 的 Liveness 一段相应补了一句。复现脚本 `difftest/cordis/emit-unloading.mjs`（12-23）：上游 `8dece7f` 与 dsh `9e7a095` 都把事件投给 UNLOADING 的提供者，fork 不投。
- **原则与证据。**
  - 演算：登记精确、投递恰好一次、只投递给 Active（`Events.v` 的 `hook_exact`、`emit_exact`）。Cordis 现在的行为是反例 `Examples/EmitUnload.v` 的 `cordis_delivers_unloading`。顺序与订阅区间的边界见 `EventsOrder.v`、`Examples/EmitInFlight.v`。
  - EDSL 的 rt.js 与适配层已经这样做（`useVoidOnLeave`，EDSL.md 第 18 节），在真实 Cordis 上对照过。
  - 要问作者的一点：激活函数里先登记、后完成初始化的插件，可能在初始化完成前就收到事件。加载期间要不要也挡住，取决于"登记即生效"是不是有意的语义（PROPERTIES.md 3.6 节）。

### 2.4 依赖换掉以后，作废的加载出错不算失败（#189 那项保证的回退）

- **上游现状。**
  - 场景：依赖者正在加载，它的提供者被卸掉（撤服务要等这次加载结束），这次加载随后因别的原因（超时、外部资源）抛错。
  - 上游 `1d10b98`、`2d9c081` 把它当作作废的加载，只报告错误，提供者回来后依赖者重新加载。
  - 从 `91f6069`（#467，12-17）起，错误记成失败，依赖者停在 FAILED，提供者回来也不再加载，只有手动 `restart()` 能解开。`8dece7f` 相同。
  - 原因：#467 把 epoch 改成计数器，依赖变化只更新暂存的绑定（`fiber.ts:939` 的 `_stage`），不推进 epoch，`_load` 因此把错误记成失败（`fiber.ts:755-761`），之后 `_advanceInactive` 走 `_failure` 分支（`fiber.ts:700`）。
- **作者的相关决定。** #189（2026-10-10）："Skip superseded loads and prevent their failures from overriding the new target"。依赖换掉以后的那次加载，正是被取代的加载。#467 是性能改动（按声明的服务建索引），描述里没有提到这一变化。
- **建议。** `_load` 判断作废时也看绑定。例如加载结束时，暂存的绑定与提交的不同，就只报告、不记失败，与 #467 之前一致。是否有意为之还没确认，提问时引 #189。
- **fork 里的实现。** 分支 `fix/superseded-load-binding`，提交 `8c64241`：`_load` 出错时，只有 epoch 未变且暂存的绑定仍可提交（`_committable()`）才记失败。`load-fail-stale.mjs` 在 fork 上落在 ACTIVE；`KEEP=1` 的对照照旧 FAILED。
- **原则与证据。**
  - 复现：`difftest/cordis/load-fail-stale.mjs`（2026-12-22），在上游 `8dece7f`、`91f6069`、`2d9c081`、`1d10b98` 与 dsh 的 Cordis（dsh `9e7a095`）上跑过。dsh 的 Cordis 与 #467 之前的上游一样，重新加载后落在 ACTIVE。`KEEP=1` 是对照：提供者不走时，各版都记成 FAILED。
  - 加载中已经拿到的服务一直可用到加载结束，所以服务撤走本身不会让加载出错；会走到这条路径的，是加载因别的原因出错、依赖又恰好在此时离开。
  - 演算：errors/ 里失败按视图记录，视图变了，失败就清除并重试（`ViewFail.v`）。

## 3. 要先讨论的：作者没有表态，或者有理由要正面回应

这些建议会改变 Cordis 的行为或接口。演算里有定理，但值不值得改取决于作者的取舍。"作者的相关决定"一栏写明他已经说过什么，提的时候要从那里接着说。

**fork 里的实现（12-23）。** 本节十条都已在私有 fork 实现，不等作者表态；用法写在 fork 的 `docs/guide/advanced/declarations.md`，与上游的差异汇总在 fork 的 `FORK.md`。各条的分支与取舍：

| # | fork 分支 | 做法 | 与演算或建议的差别 |
|---|---|---|---|
| c | `feat/declared-provisions` | 组件可声明 `provide: [...]`。插入时与在场 fiber 的声明及当前绑定对照：与未在处置的 fiber 撞名，或者插入后依赖成环，`use()` 抛错；与正在处置的 fiber 撞名时放行，由 2.1 的等待接上。声明了的组件只能 provide 声明的名字 | 只有声明了的组件参与检查，未声明的照旧在 `provide` 时才发现冲突。成环只沿"声明或当前绑定的提供者"找，spawn 边不在内。演算的排队在插入前，这里的等待在 `provide` 时（见 2.1） |
| m | `feat/optional-services` | 组件字段 `optional: [...]`，`fiber.present(name)` 判断在不在。在场集在加载开始时固定，在场的可读、被持有；出现、消失、换实现都重载 | 照 `Ext/Optional.v`。不是 #97 的 `required: false`：不进 `inject`，属性读不在场的服务照旧抛错 |
| d | `feat/check-at-provide` | `check` 在 `provide` 时以值为 `this` 求值一次，不过就不提供，名字留给别人 | **不兼容**：不再按依赖者的 ctx 求值，通知也不再重新求值。`[Service.check]` 在 `Service` 构造函数里求值，早于子类字段初始化 |
| L4 | `feat/patient-scheduling` | 组件字段 `patient: true`：除自己与祖先外没有 fiber 在 LOADING、UNLOADING 时才开始加载；等待期间 PENDING 但未落定 | 按组件选择，不是全局策略，所以只保证耐心的那些 fiber。祖先豁免，避免父 fiber 加载中 spawn 的子 fiber 被自己挡住。没有实现 `KPatient` 的"等导出者"一条。cordis-check 的 `twice` 的 restart 情形写成了测试：不耐心开始两次，耐心开始一次 |
| 失败 | `feat/retry-failure-on-new-view` | 失败记下它所用的绑定；必需的服务都在、且至少一个换了实现时清除失败并重新加载 | 演算（`ViewFail.v` 的 `VClear`）视图一变就清除，依赖消失也算；fork 在依赖缺席期间保留 FAILED，让原因看得见，等依赖回来且换了实现再重试 |
| 撞名 | `feat/exported-and-private-services` | `provide: { export: { name: { priority } }, private: [...] }`。私有名字按 fiber 隔离，与对它的 ctx 做 `isolate` 相同；导出名字绑定到就绪者中唯一的最高优先级，并列时不绑定并经 `error` 事件报告一次，赢家离开或不再就绪时下一个接手，更高优先级的就绪后接过 | 不做 `KPatient` 的"等导出者"。依赖者照旧写 `inject: ['x']`，没有 `local:` 前缀：私有名字靠隔离自动解析到最近的祖先。数组形式保持 c 的独占语义，不改成"同优先级的导出" |
| 升级 | `feat/upgrade-rollback`（原来的 `fix/rollback-followups` 已折进它，见 fork 的 `0e0ddc2`） | `replace(old, new, { rollback: true })`：新组件第一次加载失败就退回旧组件，失败照旧报告；到达 ACTIVE 后保留。hmr 改用它。退回后，文件的模块导出的是失败的那版，所以登记表记下"从哪个组件退回"，下一次替换失败的组件时一并带上退回的 fiber，下次编辑照样生效 | 只做代码。配置更新不回滚：作者的设计是"接受的配置保留"（#245、#474），无效配置已由校验在应用前拒绝，这对应演算里"检查不过就不升级"；演算没有"先试再退回"的定理，所以不把它推到配置上 |
| 外部 | `feat/resources-and-external` | `fiber.external(key, read)`：同一组件、同一 key 跨重启得到同一回答，拒绝也记住并以 `ExternalError` 抛出；替换组件或 `registry.forget()` 后重新读 | 回答不做 `structuredClone` 与冻结（rt.js 的 `ask` 做）。缓存挂在组件的 runtime 上，`replace` 并入已登记的组件时沿用那份缓存 |
| 释放 | `feat/resources-and-external` | `fiber.resource(acquire, release, label?)`：登记不会失败；`release` 抛错时经新的 `leak` 事件报告一次，卸载继续，不算 fiber 失败 | 只覆盖经 `resource()` 获取的资源；普通 effect 的 disposer 抛错照旧经 `error` 报告 |
| 数据 | `docs/declarations-and-conventions` | 写成约定（fork 的 `conventions.md` 末节），不改行为 | 没有给数据一个类似 EDSL `#:data` 的接口 |

| # | 建议 | 原则与依据 | 上游现状 | 作者的相关决定 |
|---|---|---|---|---|
| c | 组件声明提供集合（**#503 已落实**），插入时对照已有组件检查，撞名的不让装（#503 改为等待）；依赖成环在插入时报错（仍没有） | 演算的 `O-Insert` 不接纳与已有 fiber 的提供集合相交的组件，论文 §4.2.1 同样要求。单一提供者由此得到保证，依赖是否无环也就能静态判定，进展与合流都要用到无环（`Hwf`）。#503 之前，撞名时谁失败取决于谁先运行到 `provide`，结果因而依赖网络快慢；按插入检查以后，被拒的总是配置里后写的那一个（科普第 12 篇）。真实插件：dsh-remote 与 ds-harness-remote 争 `dshRemote`，输的一方只打警告就继续运行（checker/REPORT.md R3）；链接期检查原型 `checker/link/` 在 28 个真实插件上查出这一对 | **`2fa9086` 起（#503）**：组件声明 `provide`，与 `inject` 重叠时抛 `TypeError`。名字按装入的先后占住，占用者缺依赖或已经 FAILED 时也不放，所以谁得到名字不再取决于网络快慢；后来者停在 PENDING，快照的 `provide` 列出撞名的服务，只有 `await fiber` 会抛错。依赖成环仍不检查，双方停在 PENDING。以上都用小例子跑过。**`8dece7f`**：冲突在 `provide` 运行到时才抛错（`reflect.ts:356`）。组件不声明提供集合。依赖成环时永远停在 PENDING、不报错；#475 起 `await fiber` 以带 `missing` 的 `FiberError('PENDING')` 拒绝（`fiber.ts:546-561`），看得到缺哪个服务，但不指出是环。dsh 的 Cordis 还留着 `provide` 这个类型字段（dsh `registry.ts:108`），同样不检查 | #415（`dfb8318`，12-06）删掉了 `Component.provide`，它原先只是类型声明、用作 `Service` 的默认名字；PR 正文为空，理由未说明。他处理服务名冲突的办法是约定与结构：用 `std:` 命名空间隔开第三方服务与以后新增的官方服务（#383："so that a service name chosen by a third-party component cannot collide with an official service added later"）；把可多实例的 proxy 改成普通插件（#391）。同向的先例：fs 要求挂载前缀互不相交，重叠时 `mount()` 抛错（#411）。#503 加回并强制执行了声明，不必再问 #415 的理由。他对撞名选了等待而不是拒绝，没有说明为什么不拒绝；还值得提的只剩两点：依赖成环时报告，以及两个长期在场的提供者撞名时主动报告（现在后来者一直 PENDING，用户看不到原因） |
| m | 按服务在不在二选一（有就做 A，没有就做 B），给一个声明式的写法 | 嵌套 `ctx.inject` 在核心演算里就是 spawn 一个带必需依赖的子组件，合流与恢复都有定理。但"服务不在"写不成依赖，B 只能留在父 fiber 里，服务在时也照样运行，所以二选一表达不了。`Ext/Optional.v` 按加载时的在场集选变体（`xbody`），在场集一变就重载，合流与进展都成立。在场集变化时不重载就不合流：OSGi DS 默认的 reluctant 策略已有反例 `Reluctant.reluctant_not_confluent`。审计里真做二选一的有两例：dsh-token-diet 在 apply 时 `connection` 在就登记 connection RPC，否则登记 webServer 路由（audit/plugins/dsh-token-diet.md C2）；dsh-mobile-plugin 看宿主的 `apiProxy` 在不在，决定装不装帧桥（dsh-mobile-plugin.md C2）。dsh 非测试代码里 `ctx.get` 有 514 处（dsh `9e7a095` 即 0.3.0-rc.4；计 `.ts/.tsx/.js/.mjs/.cjs`，去掉 `test/`、`tests/`、`__tests__/` 与 `*.test.*`、`*.spec.*`），其中多少是二选一，没有统计 | 只能在 apply 里用 `ctx.get` 读一次再分支（`reflect.ts:289-299`）。服务后来出现或消失，分支都不重选 | #97：可选依赖是有意删除的（`b4b5501`，2026-05-12），理由四条，见第 4 节第 2 条。他给的替代是嵌套 `ctx.inject`，只覆盖"有就额外做"。所以本条只问二选一，并说明为什么嵌套写不出来；不要求加回 `required`，也不要求 `ctx.foo` 可空 |
| d | 可用性谓词 `check` 在提供时求值一次，或者删去 | 在通知时对可变的值重新求值，依赖者能否加载就取决于通知的时机，破坏合流。提供时求值，就是程序自己的判断（`Derived.provide_checked`） | 仍在依赖者解析时求值（`_resolveImpl`，`fiber.ts:954-963`，每次通知经 `_stage` 调用）；dsh 不传 `check` | 没有表态 |
| L4 | 调度耐心一些：一个 fiber 开始加载之前，等别的生命周期步走完 | 含 spawn 时，只有耐心的调度能在任意执行里保证依赖者至多重新开始一次、读到的上游都是新的（`ReachPatient.v`、`GlitchPatient.v`）。在加载失败的 fiber 不持有子 fiber 的执行里，对所有调度都成立（`ReachSafe.v`、`GlitchSafe.v`）。反例 `twice`、`twice_rank` 在 12-23 于上游 `8dece7f` 与 dsh 的 Cordis 4.2.1（dsh `9e7a095`）上重跑，D 都开始两次（cordis-check 的 `core/reach/`）。EDSL 的 rt.js 默认耐心（EDSL.md 第 16 节）。代价是延迟 | 依赖齐了就开始加载：提供者 `notify` 后，依赖者立即 `_advance`（`reflect.ts:383-391`、`fiber.ts:929-937`）。#474 加的 VALIDATING 只等配置校验，同步校验不停留（#482） | 没有直接表态。他在意可观察结果不依赖注册顺序（#131：聚合错误的消息不取"第一个原因"，因为加载顺序一变，同一组失败就落进不同的上报分组），重新开始的次数取决于调度，可以从这一点接着说 |
| 失败 | 依赖换了提供者时，清除失败并重试；至少让失败看得见 | 核心演算里失败的 fiber 要重置才重试（`Explain.failed_stays`），与 Cordis 一致。errors/ 的版本按视图记录失败，落定时留下的失败都针对当前依赖（`ViewFail.vquiet_current`）。不论哪种，没运行的插件总说得出原因（`Explain.no_silent_failure`）。真实宿主上：撞名失败以后重启 webServer，插件的路由从 1 条泄漏变成 0 条，表上只留一条过时的错误（checker/REPORT.md） | `_failure` 只由 `update`、`restart`、`_replace` 与 dispose 清除（`fiber.ts:569-575`、`:690-693`、`:633`、`:397`）。"看得见"有进展：#463 的 `fiber.snapshot` 给出 FAILED 的 `reason` 与 PENDING 的 `missing`；#475 的 `fiber.settle()` 与 `await fiber` 对 PENDING、DISPOSED 也拒绝并说明原因（`fiber.ts:464-561`）；#479 起配置校验失败也记为 FAILED | 配置是期望状态，运行结果是观测状态（#165）；被取代的加载的失败不算数（#189，见 2.4）；恢复由外部驱动：`restart`（#419）、`replace` 的冷启动（#266）、dispose（#400）都清除失败。所以"被取代的不算数"这一半他已接受，"依赖换了就自动重试"他没有表态。提的时候从 #189 接着说：依赖换了提供者，旧失败针对的目标也就被取代了 |
| 撞名 | 服务名分导出与私有：私有键按实例自动分作用域；导出名撞了按优先级选一个，并列时谁都不生效并报告；赢家离开，另一个接手 | 键卫生的演算（`keys/`）：插入、spawn、反应永不冲突（`ScopedSafety`），合流见 `kdynamic_confluence`，接手见 `Takeover.takeover`、`takeover_sel`、`takeover_tied`。真实宿主：停用 `dshRemote` 的赢家以后，另一个插件不会接手（checker/REPORT.md P1）。写法草案见 keys/DESIGN.md 第 3 节 | 不支持 | 他的办法是 `std:` 命名空间（#383）与可多实例的普通插件（#391），都在约定层面。按实例分作用域与接手，他没有表态 |
| 升级 | 代码升级失败时保留旧版本：新版本到达 ACTIVE 之前保留旧的，失败就退回 | 被拒绝的升级什么都不发生（`Ext/Reload.upgrade_rollback`，原子版见 `Ext/Persist.upgrade_atomic_noop`）；拆成"处置、迁移、插入"的做法，在拒收时已经丢了插件（`decompose_rejected`） | hmr 在新组件 apply 失败时让 fiber 留在 FAILED（`hmr/src/index.ts:756-759`，注释写明 "No rollback"）。只换配置时已经回滚：`fiber.update()` 校验失败只拒绝这次请求，保留当前配置（#474）；但校验通过、`update` 处理器抛错时，fiber 仍直接 FAILED（`fiber.ts:827-832`） | 界线很清楚：配置保留最后一个有效值（#245 "follows core"、#474），代码不回滚，HMR 应用失败的 fiber 停在 FAILED，"as on a cold start"（#244）。提这条要正面回应"与冷启动一致"：冷启动没有旧版本可退，升级有 |
| 数据 | 区分配置与数据：写了要生效的走 `fiber.update`（即写即重启）；不必立刻生效的缓存，不在 apply 里读来决定提供什么；模块级变量与 `globalThis` 上的状态交给配置或存储服务 | 写了不重启，终态取决于重启时机（`Examples/WriteNoRestart.v`）；持久表的写入不记逆、不重启（`Ext/Persist.v`）。PROPERTIES.md 4.6 节 | 不区分 | 配置是期望状态（#165），fs 服务把跨调用存在的资源都绑在调用方 fiber 上（#262）。数据与配置的区分，他没有表态 |
| 外部 | 区分程序失败与外部失败；外部结果按组件与请求缓存，一次运行里同一个请求同一个回答；重新读取外部世界由替换组件完成，不由重置完成 | `errors/theories/Async.v`、`AsyncKind.v`；errors/DESIGN.md 5.2 节 | 不区分 | 没有表态。错误归事件、不做全局捕获（#2）；失败从 fiber 的状态读（#244、#369） |
| 释放 | 服务上的登记（不能失败）与资源的释放（可能失败、要记录）分开 | `errors/theories/Resource.v`、`ResourceExactness.v`：全部卸载后，每个入账的获取恰好释放或泄漏一次 | 逆失败记日志后吞掉（`fiber.ts:791-803`）。同一效应内一个 disposer 抛错时，剩下的照样调用，错误合成 `SuppressedError`（`drain`，`fiber.ts:203-245`，#414）；卸载时各效应分别捕获 | 每个 disposer 隔离，这一半已做到（#414）；#369："A disposal does not reject: core reports the errors of disposers through the logger of the fiber."。登记与释放分开，他没有表态 |

## 4. 不再提的：作者已经作了相反取舍

下面几条，我们曾经想提或已经写进本文，后来发现作者已明确作了相反的取舍，并给出理由。演算保留自己的选择（取舍见 DESIGN.md 第 2 节），但不再向上游提出，能转成文档约定的，转入 5.4。

1. **同一 fiber 的效应之间默认串行后进先出（差异 e）。**
   - #144 提的正是这一点，被 #196 取代。#196 写明 "Unrelated fibers and sibling effects retain concurrent cleanup."
   - #418（12-06）给出可选的串行范围：从组件 `apply` 或 `Service.init` 收集的 disposer（含 yield 出来的）按后进先出串行，直接登记、没有 yield 的仍彼此并发。单个效应内部本来就串行（#414，对齐 `DisposableStack`）。#296 在注释里约定："Effects that depend on one another use an effect iterator or a service."
   - 作者的立场：默认并发，依赖要显式表达。演算默认串行，依赖由登记顺序表达；两种都能保证恢复精确，差别在默认值。不过 TLA+ 的最短反例（`tla/ImplAnyOrder.cfg`）说明，不显式表达依赖时，并发撤销会违反 `Recovery`。
   - 转为 5.4 的约定"依赖先登记者的效应，从组件 yield 出来"。其中经祖先 provide 读服务的那个遗漏另见 2.2。
   - 来历：`395f0a3`（2024-11）让 dispose 返回 Promise，把原来的"发出不等"改成 `Promise.all`。并发的理由作者没有明说。科普第 2 篇的"Cordis 现在不这样做"要补上这段来历。
2. **加回可选依赖 `inject: { foo: { required: false } }`。**
   - 已由 `b4b5501`（2026-05-12）有意删除。#97（2026-08，请求加回，出现、消失都重载）被作者关闭，理由四条：
     1. 旧的可选依赖不进 epoch、不参与响应，只是 `ctx.get` 的语法糖；
     2. 加回 `required`，每项 inject 都要多套一层包装，而 `required` 也不能作拦截配置里的保留键，因为服务自己的拦截配置可能有同名选项；
     3. 它让 `ctx.foo` 运行时可空而类型非空，约定是属性读表示一定在，`.get()` 表示可能在；
     4. "出现时加载、消失时卸载"用嵌套的 `ctx.inject` 就能写。
   - 前三条与演算不冲突，第四条只覆盖"有就额外做"，二选一的部分留在第 3 节的 m。
   - 旧写法删除后静默变成必需依赖。dsh-client-ui-diagrams 0.4.23 的客户端仍写 `{ slots: { required: false } }`（`lib/client.js:724`），在 `8dece7f` 与 dsh 4.2.1 上缺 `slots` 时停在 PENDING，回退永远不运行。`b4b5501` 之前的上游（`bd6e229`）照常加载，`slots` 出现后也不重载（cordis-check 的 `core/inject/optional-shape.mjs`，12-23）。这属于"有就额外做"，改成嵌套 `ctx.inject` 即可，由 cordis-check 跟进。
3. **对未注入的读取（`ctx.get`）报警。** `ctx.get` 是作者认可的"可能在"通道：#428 让它与属性读的解析规则一致；#454 把 `ctx.get('std:logger')?.` 写成正式用法（"A component that only produces output reads the service without injecting it"）。报警会打到这种用法。读的宽松只为补偿没有 fiber 的定义点无法 inject（#187）。演算的限定性（局部视图只含已声明的依赖）不受影响，`ctx.get` 在演算里属于越界的读（差异 m）。
4. **对 `inject` 值里的 `required` 报警。** `required` 可能是服务自己的拦截配置里的合法选项（#97 第 2 条），报警会误报。

## 5. 给宿主、loader 与文档的

### 5.1 宿主（dsh）

- **登记接口经调用者的 `ctx.effect` 登记。** `webServer.register` 等改成与 `tools.register` 一样，卸载时自动撤销。效应体中途抛错时，Cordis 本来就撤销已收到的 disposer（演算的 `L-Fail`）。这与作者在 fs 服务上的做法一致：跨调用存在的资源都是绑在调用方 fiber 上的效应（#262）。
- **同名登记按多重集保存，冲突时谁都不生效**，而不是先到者生效（贡献键，`Services/Contrib.resolve_perm`：结果与安装顺序无关）。

这两条已在 checker 与真实宿主上验证（CONTRIB.md 的 E6e、E6f）。插件代码不动，见证从 50 个降到 39 个，路由泄漏全部消失。真实宿主上只改 webserver 一个文件，A 类 5 个插件与 A′ 类 2 个插件的泄漏都不再出现，free-search 的撞名变成显式的 409。

两条的作用后来分开测过（2026-12-29，CONTRIB.md"只含 H1 的对照"）：见证的减少全部来自第一条，而且只需改 Web 服务器的三个接口；只加第二条仍是 50 个。只含第一条的真实宿主上，8 个路由泄漏缺陷全部消除（free-search 的那个用注入的非重名错误触发）。第二条是独立的取舍：冲突看得见，但冲突期间双方都用不了那条路径。所以先提第一条。截至 0.4.0-rc.1，`webServer.register`、`tapIndex` 与 `settings.configure` 仍只返回清理函数。

- **失败看得见。** 插件列表里标出含失败 fiber 的条目，并提供一键重启。现在外层 fiber 仍是 ACTIVE，错误只在日志里。

### 5.2 loader

- `@deepseek-ai/cordis-plugin-loader` 只在配置描述是 Schemastery 时才认 volatile 标记（`equalExceptVolatile`、`_commitVolatile`）。dsh-ops 自己写的 Config 标了 volatile，也照样整项重挂（checker/FINDINGS.md，2026-12-08）。可以在文档里写明只认 Schemastery，或者让 loader 按标准接口读这个标记。

### 5.3 dsh 的 Cordis

- 同步上游的 p（按 hook 身份注销）：已落实，dsh `9e7a095` 的 U4 搬进了 #242。

### 5.4 文档约定

不改行为，只把演算推出的约定写进 Cordis 的文档。差异 q、r 在两个 Cordis 上相同，下面各条对上游与 dsh 的 Cordis 都适用。

五条都已写进 fork 的 `docs/guide/advanced/conventions.md`（分支 `docs/declarations-and-conventions`）。最后一条已有答案：fiber 每次重跑都拿到**同一个** ctx（fork 的测试 "passes the same context to every run of a fiber"），所以按 ctx 判断"已经跑过"会在重启后误判。第二条上游的 `effects.md` 已有一节（Concurrent and Serial Teardown），约定页只给例子并链过去。

- **"有就额外做点什么"写成嵌套的 `ctx.inject`，不用 `ctx.get`**（第 4 节第 2 条）。`ctx.inject(['foo'], ctx => ...)` 在 `foo` 出现时加载、消失时卸载，生命周期由运行时管；`ctx.get` 只读一次，`foo` 后来出现或换了实例都不知道。这是作者在 #97 里给的写法。dsh 的 368 处 `ctx.get` 有一部分可以照此改写。
- **依赖先登记者的效应，从组件 yield 出来**（第 4 节第 1 条）。yield 出来的 disposer 按后进先出串行（#418），直接登记的效应彼此并发；同一个效应迭代器内部同样串行（#296）。
- **启动时 spawn 的子 fiber 不单独 dispose；需要单独回收的子 fiber，在事件处理器或 `ctx.effect` 里动态创建**（差异 q）。启动时的子 fiber 被单独处置后，父 fiber 在一次执行里保留原生命期，在另一次里重新加载并重新 spawn，终态不同。合流定理以 `SLInv` 排除这种情况，这在 Cordis 里同样成立。不建议禁止，dsh 大量用到。
- **依赖服务内部的条目，就把条目当作键**（差异 r）。登记条目的插件提供键 `entry X`，等它的插件声明依赖，加载与卸载的次序就由运行时保证（`begin_requires_deps`、`provider_outlives`），不必手写"监听登记事件，再检查当前状态"。更进一步，可以让插件以声明方式依赖条目。
- **因依赖重启而重跑 apply 时，ctx 是新的还是复用的**，要写明（checker/REPORT.md；dsh-free-search 按 ctx 判断"已经跑过"，结果丢了功能）。

## 6. 提交的次序与形式

作者的要求与回应方式（[research/shigma/](research/shigma/README.md) 2.8 节与第 4 节）：
- 新 API 先开 issue，给出具体用例（#21）。
- 一个 issue 或 PR 只讲一件事；内容过多会被拒（#39），夹带无关改动的会让位给不夹带的（#81）。
- 他回应的论点多是语义一致性（#242、#281）、类型与拼写的约定（#97）、性能（#242、#281），也接受用论文的不变式论证：#91 里他以 Lemma 68 为依据，限定只在运行中登记效应。演算的定理最好落到这几类论点上，例如"不重载就不合流"是一致性论点。

每条都先引作者已有的决定（编号与原话），只讲我们补上的部分。

1. **#358（2.1）已经修复**（#503，2026-12-29），不必再提。
2. **2.2、2.3、2.4 各开一个 issue。**
   - 2.2 按补齐 #196 来提，2.3 按 #242 的延伸来提，2.4 引 #189 提问。
   - 每个 issue 写四样：现象、最小复现脚本（2.2 用 `teardown-order.mjs`，2.4 用 `load-fail-stale.mjs`，2.3 从 `EmitUnload.v` 的场景写一个 mjs）、建议的改法、演算里的依据（一两句，附定理名，不要求读者读 Rocq）。
   - 开之前在最新上游（至少 `2fa9086`）上重跑复现。#503 改了提供与卸载的代码，删去了 `ctx.provide(name, value)`，复现脚本与 2.2 的写法都要先改成声明式的。
3. **第 3 节先只挑一两条**，以讨论的形式提（Discussion 或 issue 里的提问），不附实现。候选：
   - m：只问二选一，附 dsh-token-diet、dsh-mobile-plugin 两例，先回应 #97；
   - 失败：从 #189 接着说；
   - 升级：回应"与冷启动一致"。

   c 的主体已由 #503 落实；剩下的两点（报告依赖成环，报告长期撞名）可以作为候选，引 #503 接着说。
4. **第 4 节的各条不再提。**
5. **第 5 节给 dsh 的维护者**，5.1 的两条有现成的补丁与实验数字。给插件作者的 issue 由 cordis-check 跟进，不在本文。

### 还没核对的

- errors/DESIGN.md 2.3 节有五条只读代码得出的问题，原按 `1d10b98` 之前的上游写。12-22 只读代码对照了 `8dece7f`，五条都已不再出现（见该节括注），没有写测试，不列入本文。
- difftest 的编排脚本枚举没有在上游 `8dece7f` 上重跑，适配层要先跟上 VALIDATING 等变化；单独的见证脚本已重跑。
- 除 #358 与差异 c 之外，各条都没有对照 #503（`2fa9086`）重新核对；行号仍是 `8dece7f` 的。fork 的 2.1 与 c（`feat/declared-provisions`）和 #503 的做法不同，同步上游时要重新取舍。
- 作者决策的汇总只覆盖 issue 与 PR；不经 PR 的直接提交只有提交信息（如 `b4b5501`），他的不少 PR 正文为空（如 #415）。

## 7. 改写中的发现（12-23）

在 fork 里实现第 2、3 节时碰到的、事先不知道的事。7.1 是 Cordis 自身的，行号按 fork 的 `main`（`e5507bd`）或注明的上游版本；7.2 是我们自己的改动留下的问题；运行环境的事记在 fork 的 `FORK.md`。

### 7.1 关于 Cordis

1. **`fiber.leak()` 身兼两职。** 上游的 `_collect`（把一个效应收进收集它的那个效应节点，例如 effect 迭代器 yield 出来的 disposer）内部调用 `leak()`，而公开的 `leak()` 的意思是"本 fiber 不再负责它"，例如 include 把子 fiber 交给别处（`packages/include/src/index.ts:323`）。前者仍归本 fiber 处置，后者不归。2.2 的第一版按"被 leak 的子 fiber 不等"写，结果把挪进效应节点的子 fiber 也当成了交出去的，`teardown-order.mjs` 的 `separate` 写法因此仍然复现。fork 拆成内部的 `_unlist` 与公开的 `leak()`（`515a9d8`）。上游以后若在 `leak()` 上挂别的语义，会碰到同一个问题。
2. **暂存的绑定在卸载后就地修改。** `_staged` 与 `_committed` 共用一个对象，直到第一次变化才复制，但复制只在 `_staged === _committed` 时发生。fiber 卸载后 `_committed` 是 `undefined`，此后的 `_stage` 直接改 `_staged`。所以凡是要留存"当时的绑定"的地方都得自己复制，按引用存会被悄悄改掉。"失败"一条的第一版就是按引用记的，重新提供后新旧绑定看起来一样，重试从不触发；改成复制后才生效（整理前的 `6cb0abd`，现折进 main 上的 `42570da`）。
3. **2.4 只差一个条件。** "绑定变了，这次执行就不能再提交"已经有现成的判断 `_committable()`，`_advanceActive` 用它决定是否卸载；#467 只是在 `_load` 的出错分支里没有用它。这支持把 2.4 当作 #189 的回退来提，而不是新要求。
4. **`check` 在仓库里没有使用者，测试拿它当后门。** 上游非测试代码里没有一处传 `check` 或定义 `[Service.check]`。用到它的只有两个测试，做法都是改变量、再 `notify`，让一个绑定在不撤回的情况下"不可用"。d 改成提供时求值以后，这个手法没了：其中一个测试换成了对新语义的测试，另一个（"re-resolves the services of all names"，测 `setInject` 重新解析全部名字）没有别的办法构造场景，删掉了，`setInject` 的这一点现在没有测试覆盖。另外 `[Service.check]` 在 `Service` 基类构造函数里求值，早于子类字段初始化，提供时求值的 check 看不到子类自己的状态（第 3 节 d 行已注明）。
5. **退回升级不只是 fiber 的事。** `replace(old, new)` 删掉 `old` 的 runtime 记录并把 `old` 别名到 `new`；hmr 记的"这个文件现在的组件"是新模块导出的 `new`。fiber 退回 `old` 以后，下一次编辑执行 `replace(new, newer)`，`new` 的 runtime 里已经没有 fiber，编辑落空。hmr 自己的测试（"leaves a fiber failed…"改写后的"…retries"一步）抓到了这一点。fork 让登记表记下"哪些 runtime 是从某个组件退回来的"（并进了 `0e0ddc2`）。演算的原子升级 `PUpg` 保留插件下标，也是把"这是哪个组件"与"跑的是哪个版本"分开。
6. **"升级"不能推到配置上。** 配置更新失败时回滚的版本弄坏了上游 11 个测试，它们写的正是作者的规则："the update is applied before the chain runs, so the chain cannot reject it"（`config.spec.ts`），对应 #245、#474。演算也没有"先试新版本再退回"的定理（`Ext/Reload.v` 只在迁移后的数据通不过检查时整体不升级，那对应配置校验）。第 3 节"升级"一行原把"update 处理器抛错时 FAILED"放在同一格，读起来像连配置一起，这里更正：建议只针对代码。
7. **重跑拿到同一个 ctx。** 5.4 最后一条问的事已由测试确定（fork "passes the same context to every run of a fiber"）。
8. **排队前跑过的 `apply` 只回滚效应。** #358 的复现里依赖者读到的 id 是 `[1, 3]`：被挡下的那次加载在 `provide` 之前已经 `++id`。这正是 errors/DESIGN.md 5.1 节说的"提供集合运行时才知道"的代价，现在有了具体例子。声明了 `provide` 的组件（c）在插入时就查冲突，与正在处置的 fiber 撞名时仍然要靠 2.1 的等待，代价相同。上游的 #503 在加载之前等待，没有这个代价。

### 7.2 我们自己的改动

1. **两种"等待"的落定语义不一致。** 2.1 中排在正在处置的旧实例后面的 fiber 是已落定的 PENDING（快照带 `waiting`），`await fiber` 立即拒绝；L4 中等待开始的耐心 fiber 是未落定的 PENDING，`await fiber` 一直等。两种等待都必然结束，2.1 先写，L4 时才意识到问题。这会让 loader 一类 `await` 新装插件的调用者，在 #358 的场景里收到一个随后就失效的拒绝。倾向于把 2.1 也改成未落定，尚未改。上游的 #503 选的是已落定：等名字的 fiber 上 `await fiber` 立即拒绝（`conflicting svc`）。
2. **`await fiber` 的拒绝容易误踩。** 写测试时三次在提供者就绪前 `await` 依赖者，得到"pending"拒绝。这不是 fork 引入的，但与上一条相关：已落定的 PENDING 就拒绝，调用者分不清"缺依赖"和"马上就好"。
3. **"失败"一条与演算的差别是有意的。** 演算视图一变就清除失败，fork 在依赖缺席期间保留 FAILED（第 3 节"失败"一行；12-25 起 fork 也清除，见 8.3）。这让同一组事件下 fork 与演算的状态序列不同，以后若在 fork 上跑 difftest，这里会报分歧，要当作已知差异处理。

## 8. 扩展在 fork 上的试验（12-23）

把 `docs/extensions/` 里设想的扩展放进私有 fork（`main` 上到 `c24e2f1` 为止），看它们碰上真实的 Cordis 会怎样。五项做成独立的包，一项改核心；各有测试，全量测试的失败与上游 `8dece7f` 在同一环境下逐条相同（WSL 上的 39 个环境失败），新加 45 个测试全过。

| 扩展 | fork 里的形式 | 提交 | 演算 |
|---|---|---|---|
| 贡献键（CONTRIB.md） | `@cordisjs/contrib` | `e11577b`；`0c1c274` 起贡献在贡献者就绪时才可见 | `Services/Contrib.v`、`ContribGuard.v`；`Ext/Publish.v` |
| 分层（LAYERS.md） | `@cordisjs/layers` | `d8bec31` | `Services/Layer.v` |
| 按实例挂子 fiber、交集生命期 | `@cordisjs/each` | `08e2bc2` | `Ext/Each.v`、`Ext/Intersect.v` |
| 监督者与失败升级（EXTENSIONS.md 2.4、2.7） | `@cordisjs/supervisor` | `d4d15d8` | `Ext/Supervisor.v`、`Ext/Escalate.v` |
| 持久表与原子升级（EXTENSIONS.md 第 8 节） | `@cordisjs/persist` | `e6225a7` | `Ext/Persist.v` |
| 局部回卷（EXTENSIONS.md 第 7 节） | 核心：组件声明 `rewind: true` | `c24e2f1` | `Ext/Rewind.v` |

前三项的推导是 edsl 运行时的移植（`rt.js` 的 `resolveContrib`、`chainContrib`，`layers.js`，`cordis.js` 的 `each`），那里已与抽取的 Rocq 定义对拍过；这次只是让普通的 Cordis 插件不经 EDSL 也能用。

### 8.1 发现

1. **只有回卷真要改核心。** 原先估计监督者与持久表也要改核心，结果都只用公开接口：监督者靠 `restart()` 清除失败（上游 #419）与状态事件，持久表靠 fork 已有的 `replace(..., { rollback: true })` 与 `replace` 事件。反过来，edsl 的 Cordis 适配层在 dsh 的 Cordis 上要碰的内部（`_setEpoch`、`_error`、`_revision`、`_refresh`，PROTOTYPE.md 10.5、10.44），在 fork 上都用不着了：失败按视图记录已经是核心的行为。各包用到的只有标了 `@experimental` 的 `internal/status`、`internal/service` 事件和 `ServiceRegistry.store`，库作者要观察生命周期，没有更正式的入口。
2. **回卷在 JS 里只能"重跑再按位置接回"。** `Ext/Rewind.v` 的程序体是一列操作，回卷后从切点接着执行。Cordis 的 `apply` 是不透明的函数，不能从中间续上，只能从头重跑，把切点之前的效应按位置认回来（比较 setup 的源码与标签），像 React 的 hooks。这带来两个演算里没有的问题：
   - 留下的效应拿着第一次运行的闭包。前缀里的处理器与重跑后新建的处理器各看各的局部变量（测试 "keeps the closures of the run that created a kept effect"：`[[1, 1], [2, 0]]`）。演算的程序体没有局部状态，所以不出这个问题。
   - 认回只能是启发式的：源码相同而捕获的值不同，查不出来。认不上时整体重载，这一步是安全的，但"源码相同"不等于"同一个操作"。
   所以回卷适合状态都在效应与服务里的程序；在 Cordis 上它只能是作者自己声明、自己担保的优化。rt.js 也续不上：它的程序体是生成器（`f.gen.next(f.last)`），生成器只能跑一次、不能复制。要真正从切点续上，程序要写成显式带续延的形式（freer monad），见 8.2。
3. **"操作在哪个键上"要靠访问记录近似。** 演算里每个操作写明它用的键。fork 记的是加载期间第一次经 `ctx[name]` 读服务的位置，切点取变化服务第一次被读之前。加载之后才发生的读取（事件处理器里）不记，好在那时经 `ctx` 读到的已经是新的服务。
4. **守卫在 Cordis 上只在依赖服务时才有。** `each` 的服务作用域让成员 inject 实例的服务，成员的效应在提供者卸载之前撤销（测试里的次序 `member … down`、`agent … down`），这就是演算的 `held`，Cordis 免费给了。宿主作用域与 `within` 观察的是不提供服务的对象，只能事后撤销，与 PROTOTYPE.md 10.9 记的差别相同。
5. **Cordis 没有与调度无关的 fiber 名字。** 贡献的标记与层的全序都要一个与调度无关的名字。`fiber.id` 按分配次序，不能用；包里用组件名的路径，同一父 fiber 下同一组件的两个实例共用一个标记，正是 `Ext/Hygiene.v` 记下的局限（EDSL 用作用域路径补上了）。group 的成员有 `id`，可以拿来补，但核心没有统一的规范名（演算的 `CName`）。
6. **原子升级加上代码回滚，表也要跟着退。** `Persist.v` 的 `PUpg` 只在新版本拒收迁移后的数据时什么都不做；fork 的 `replace` 还会在新版本第一次加载失败时退回旧版本。这时表已经迁移过，必须一起恢复，并且要在 `replace` 事件里同步恢复：退回之后旧版本马上重新加载，晚一步它就按迁移后的值拍了快照。演算没有这一步，测试 "goes back with the code" 是唯一的检查。
7. **原子性要求键只属于一个 fiber。** 同一组件有多个 fiber 时，一个退回、一个升级成功，共享的表项没有一致的状态。`PUpg` 按插件序号 p 指称单个根，包里也只接受单个 fiber。
8. **监督者的预算随加载重建，自然就是 OTP 的语义。** 监督者是它所在 fiber 的一次加载的效应，上层重启子树时下层监督者重新建立、预算重满，不用另外记账。另一面：fork 的失败 fiber 在依赖换实现时会自动重试，这种重试不经监督者、不扣预算，两种重试的计数是分开的。

### 8.2 freer 编码（rt.js 与 fork 上都已做）

把插件体写成 freer monad，`Pure a | Impure (op, k)`，每个操作写明它用的键，续延 `k` 显式保存：

- 切点是精确的：第一个用到变化键的操作，不用访问记录近似（8.1 第 3 条）。
- 恢复是真正的续：记下切点之前最后一个操作的结果与它的续延，依赖回来后再调一次 `k`。前缀不重跑，不用按位置认回（8.1 第 2 条），留下的效应与续上的后缀同在一次运行的环境里，闭包问题随之消失。这正是 `Ext/Rewind.v` 由前提 `Tr`/`Corr` 给出、规则不计算的那个恢复点。
- 新的前提：续延要被调第二次，后缀不能改写前缀捕获的可变状态（状态放在续延的参数里，不放在可变变量里）。这比"整个 `apply` 确定"弱，而且对 DSL 可以按构造保证，对任意 JS 不行。
- 代价在写法：TS 没有 do 记法，生成器是通常的语法糖，但它只能跑一次。OCaml 前端的写法本来就是续延式的（`… done_`、`rest`），可以改为生成 freer 形式的 JS；TS 作者仍只能用 fork 现在的重跑加认回。

（2026-12-23）rt.js 上做了。插件声明 `freer: true` 时，程序体是节点 `{ op, next }`。撤销栈的每一项记下交出它的节点，回卷之后从栈顶那一项续上。规则逐条对应 `Ext/Rewind.v`（edsl/FREER.md 第 21 节）。

与 `EStep` 逐步对拍（difftest/README.md"局部回卷的对拍"）：长度 4 的脚本、4 个调度，287 492 次运行全部一致，回卷、续上、放弃、更深的回卷都走到了。把续上改成"从头重跑"（生成器能做到的）后，对拍查出了 232 次指令不符。

做的过程中有两点发现：
- 恢复点 P 在演算里由前提给出，不由规则计算。服务的输出是 `tt` 时，P 由程序体和留下的项唯一确定（`ExtractRewind.v` 的 `rwalk`）。有输出的操作要在撤销栈里连输出一起记下（2026-12-24 起 rt.js 的每一项都记下输出，见下面“读必须入栈”一段）。
- 等着的 fiber 停在 Loading。耐心调度"没有 fiber 在加载时才开始"的条件要把它除外，否则去掉的键的提供者永远开始不了，等待也就永远续不上。`Rewind.v` 不带调度，所以这一点只在实现里出现。

（2026-12-24）两版前端都能生成 freer 形式：Racket 写 `#:rewind`，OCaml 写 `~rewind:true`，没声明的插件输出不变。续延能调第二次这个前提由语言保证：没有可变变量，前缀的值只经续延参数流到后缀。

做的时候又发现一点：freer 插件的读必须入栈。rt.js 原来的读不入栈（逆是恒等），于是按换掉的键上读到的值做的 put，不在那个键上，会被当成留下的效应，留下的就是按旧值做的贡献。读入栈之后，`Kept` 要撤到读之前，与演算一致（演算的读也是 `POp`）。

fork 的 TS 一侧当时没有改，仍是重跑加认回；12-25 起改成加载句柄，不再重跑（8.3）。

（2026-12-24）fork 上也有了：包 `@cordisjs/freer`（分支 `feat/freer`，提交 `a5b0fe5`）在 `rewind: true` 之上跑 freer 程序。回卷之后它接管留下的效应，从撤到的那条访问续上，不重跑前缀。局部 catch、加载中途等待、fiber 内的并发、有界循环、试运行也一起搬了过去。与 rt.js 随机对拍，三个种子各 2000 个程序全部一致（edsl/FREER.md 第 27 节）。对拍顺带查出 fork 核心回卷的一个错，修复并进了回卷的提交 `c24e2f1`：回卷着等的 fiber 原先不理会后来出现的可选服务。对拍还从另一面印证了 8.1 第 2 条：两个形状相同的效应换了位置，按位置认回认不出来。

（2026-12-24）freer 编码顺带给了更强的控制流。rt.js 上做了局部 catch：程序标选择点 `try A else B`，A 中途失败时撤到选择点，保留之前的项，改走 B（edsl/FREER.md 第 22 节）。演算一侧是 `Ext/Catch.v`，证了安全与恢复（`catch_no_trace`）。与 `CStep` 逐步对拍，长度 4 的脚本、4 个调度，383 844 次运行全部一致，其中 catch 615 336 次。两版前端都有 `try` 语句。

做的时候发现一点：catch 换上的 handler 不能一直留着。演算的第一版让 fiber 的组件永久换成 `alt c j`，于是重新加载时直接走 handler；rt.js 重新加载从主体开始。补了一条 `cs_home`（非活动的根回到 `home c`），对拍才对得上。

（2026-12-24）rt.js 上又做了四样，都在 freer 编码之上，先做在 cordis-rocq 的 rt.js 与两版前端里，随后与局部 catch 一起搬到了 fork 的 `@cordisjs/freer`（见上一段）：

- 不执行效应的试运行（`Manager.dryRun`，edsl/FREER.md 第 23 节）；
- 有界循环（`loop … #:max n`，第 24 节）；
- fiber 内的并发（`par`，第 25 节，演算一侧是 `Ext/Par.v`）；
- 加载中途等待（`await k`，第 26 节）。

做的时候发现三点：
- 并发的分支失败时，若别的分支还有在途的异步获取，不能马上失败：那个获取会落地成泄漏。要先让在途的都落地，再失败。这样失败的那条指令在交错里排在这些落地之后，在途又失败的就丢掉。对拍时从日志读出的交错也要这样排。
- 加载中途停着的 fiber 不能算在加载，否则耐心调度永远不开始它等的提供者。这与回卷的 `f.wait` 是同一件事。
- rt.js 的 `_changedKeys` 原来只看必需的依赖：回卷着的 fiber 的可选键变了，它看不见，就会一直等下去。现在也看可选键。这两个扩展的组合起初没有证过，后来补了 `Ext/RewindOpt.v`：可选键上的就地续上保持安全与恢复。


### 8.3 fork 线：适配层只用公开接口（12-25）

EDSL 在 fork 上原先也靠一个碰内部的内核（`_setEpoch` 一类的替身、`_error`、`_refresh`）。这次反过来，让 fork 的核心与 `@cordisjs/freer` 补上演算要的东西，适配层只用公开接口，每个插件都交给 `@cordisjs/freer`（edsl/FREER.md 第 33 节）。fork 的 `main` 上为此四个提交（`23f5bff`、`ac9ba90`、`52f2a7e` 时核心版本是 `4.0.0-rc.16+fork`，`3219692` 起是 `4.0.0-rc.16+fork.6`）：

- **失败按视图记录、`fail`/`report`、串行撤销**（`23f5bff`）。依赖消失也算视图变了，fiber 清除失败回到 PENDING（与 `errors/ViewFail.v` 一致；原先只在依赖换实现时清除，7.2 第 3 条的差别因此没有了）。公开的 `fiber.fail(reason)` 与 `fiber.report(error)`：从加载之外让活着的 fiber 失败、报一个不让它失败的错，适配层的外部失败不再写 `_error` 再 `_refresh`。组件可以声明 `serial: true`：撤销按登记的逆序一个一个做，对应演算的撤销栈（上游 #418 只让 `apply` 交出的处置函数逆序串行；fiber 卸载时其余效应的撤销仍是 `Promise.all`）。抛错的加载不回卷。
- **`hold`、资源自己结束、重读外部世界、持久表的写**（`ac9ba90`）：`fiber.hold` 同步获取，释放可以异步；`acquire` 收到 `end`，资源自己结束算外部失败；`fiber.external` 的 `watch`、`scope: 'fiber'`、`equals`；`registry.reconfigure`、`fiber.reconfigure` 重读并只重启读过变了的回答的 fiber；`PersistentTable.update` 写即重启读者。其中 `end` 与 `reconfigure` 接着 #419 与 `fiber.external` 的方向，可以一起提。
- **嵌套的效应属于外层效应**（`52f2a7e`）：setup 同步执行期间同一个 fiber 上登记的效应是它的子项，随它撤销、随它回滚，回卷日志只记外层；`await` 之后的与事件监听器登记的不算。原先它们是顶层的，所以包的 `effect` 里不能调 `hold`：新效应在回卷日志里位置不对，局部 catch 撤到外层效应时也撤不到它。上游的 effect 已经把 setup 交回或交出的 disposer 收进外层（`_collect`），这一条把同样的归属推广到 setup 里顺手登记的效应。若提给上游，监听器的屏障是要讲清楚的一处：没有它，setup 里同步派发的事件会把别人的效应收进来。
- **加载句柄：回卷只给续跑加载的包用**（`3219692`）。原先核心对续上的加载重跑 `apply`，按 setup 的源码与 label 把第 i 个 `ctx.effect` 对上留下的第 i 个效应；这对普通组件没有道理（两次运行的局部变量不同），freer 包又本来就从存着的节点续上，只是在应付这套对位，还要读核心的私有成员。现在选项是 `resume`，普通组件不回卷（与上游同）；有 `resume` 的组件每次加载有一个句柄 `fiber.load`：`pending`、`current`、`adopt()`、`discard()`、`access(name)`、`mark()`/`undoTo(mark)`/`canUndo`、`atomic(mark)`，另有 `fiber.version(name)` 与 `isControl(error)`。核心只核对认领完之前没有别的效应、加载完没有没认领的。若回卷要提给上游，应当提这个接口，而不是 `rewind: true`。

在三份 Cordis 上的 `layered-diff`、`fork.mjs`、difftest 与 EDSL 测试查出的 fork 一侧的错，都已修进上面的提交：

1. **串行撤销与 `_waitChildren` 死锁。** 提供者的撤销要等它的子 fiber 退出（上游 #196 之后），子 fiber 的撤销登记得比提供更早，串行逆序时排在后面，两边互等。串行时不等（演算里子 fiber 的撤销本来就是栈里的一项）。
2. **抛错的加载被回卷了。** 加载抛错后依赖又换了，核心按访问记录回卷，留下了失败那次运行的前缀。修法：抛错的加载整个撤销。
3. **排队在退役提供者后面的加载被当成成功提交。** 第 2.1 节的排队让撞上退役提供者的加载等待；若它等的绑定在加载结束前就撤了，`_wait` 什么也不挂，失败的加载却被提交成 ACTIVE。修法是这时重新加载。这一条要并进给上游的 2.1 的改法。
4. **资源在加载中途自己结束，下一个效应失败**，不等加载走完；`hold` 的释放可以异步，串行撤销等它。
5. **freer：被放弃的加载要到下一个效应才停**，两者之间程序照样往下走；改为每个 `await` 之后看这次加载是不是当前的（现在经 `load.current`）。核心在加载在途时状态一直是 LOADING，从状态看不出加载已被放弃。
6. **freer：核心的排队与续跑信号被包成了操作失败**，局部 catch 会接住。改为原样抛出；起初只能按类名认核心的 `@internal` 错误，这说明核心缺一个公开的"这不是失败"的标记，后来就是 `isControl`。

适配层一侧也查出一处：dsh 与上游上适配层要 `leak` 子 fiber，好自己按栈序撤销；`leak` 也会把子 fiber 移出核心的子 fiber 表，核心就以为没有子 fiber，可以回卷。fork 上串行撤销已经给了这个次序，于是不再 `leak`（`st.keepChildren`）。

留下的差别：fork 的 freer 包在 par 区域上续得比 rt.js 细，留下的项可能多（edsl/FREER.md 27.3、33.5）；`layered-diff` 在 fork 上对带 par 的程序只放宽这一处，并报出放宽的行数。持久数据、贡献键与 each 仍由适配层实现，理由见 edsl/FREER.md 33.4。

给上游的：第 1 条说明串行撤销若进上游，要与 #196 的等待一起设计；"依赖消失也清除失败"与 `fail`/`report` 可以作为 #419 的后续提。
