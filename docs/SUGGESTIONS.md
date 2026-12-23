# 给 Cordis 的建议

本文把散在各文档里的"对 Cordis 的建议"汇成一份清单，按能不能直接提、提给谁分组。状态截至 2026-12-23（这天复核：上游最新仍是 `8dece7f`，dsh 最新仍是 `9e7a095`，#358 没有新回复）。

读之前要知道三件事：

1. **建议出自演算，不出自对 Cordis 的模仿。** 每条建议先有演算里的原则和定理，再拿 Cordis 的现状作对照（[DESIGN.md](calculus/DESIGN.md) 第 2 节的"取向"与"对 Cordis 的建议"两栏）。Cordis 已经做对的地方，演算跟着它，不在本文。
2. **对照两个 Cordis。** 第 1–3 节的建议提给上游 Cordis，"上游现状"按 cordiverse/cordis 的 `8dece7f`（2026-12-21）核对，不带前缀的行号都是上游 `8dece7f` 的（本地的 `D:\cordis` 还停在 `1d10b98`）。第 4 节给 dsh，其中 dsh 的 Cordis（dsh 源码里 vendored 的那份）按 dsh `9e7a095` 核对。两个 Cordis 在各差异上的异同见 DESIGN.md 第 2 节的总表。没有在新版上重跑测试的，在"证据"一栏注明。
3. **提不提、什么时候提，由人决定。** 本文只排出材料和次序（第 5 节）。对外提 issue 是对外的动作，每一条都要先确认。

文中作为证据引用的 `checker/` 已于 2026-12-23 封存：引用的文件与结论都还在、仍可运行，但不再在那里加新结论；新的审计证据（包括要在新版上重跑的）在 [cordis-check](https://github.com/alpha-beta-eta/cordis-check) 与 [cordis-check0](https://github.com/alpha-beta-eta/cordis-check0)。`difftest/` 不在封存之列。

## 1. 已经落实或已关闭的

| # | 建议 | 结果 |
|---|---|---|
| p | 注销事件监听器按 hook 身份，而不是按回调 | 上游已改（上游 `events.ts:338` 的 `_unregister`，#242 起分发中途注销的 hook 也跳过）。dsh 的 Cordis 也已同步（dsh `vendor/README.md` 的 U4 搬进 #242，dsh `events.ts:328-337`，见 4.3） |
| #305 | 单独撤销效应时，依赖者的清理还在途，提供者就关了服务 | 2026-12-06 关闭，修复是 #353。修法与 dsh 的 Cordis 早先的修复（dsh 提交 `c5b1a79`）相同：效应的包装留在所有者的列表里，直到异步清理完成（上游 `fiber.ts:1048-1064`，dsh `fiber.ts:548`）。`effect-inflight.mjs` 在上游 `8dece7f`、dsh `9e7a095` 上都不再复现。DESIGN.md 2.1 节已随之更新 |
| #194 | `update()` 与生命期并发 | #398、#403 让更新进队列，与生命期串行，#194 关闭 |

## 2. 可以直接提的

有定理、有在真实 Cordis 上的复现，改动范围小。

### 2.1 与正在卸载的旧实例撞名时排队（cordiverse/cordis#358）

这是差异 c 的一个实例，已经提出。差异 c 的其余部分（声明提供集合、插入时检查、成环报错）要加回上游删掉的元数据，挪到第 3 节。

**上游现状。** 冲突在 `provide` 运行到时才抛错（`reflect.ts:356`），不重试。重载提供者时，旧实例还在卸载，新实例撞名后永久 FAILED。

**建议。** 与正在卸载的旧实例撞名时排队，旧实例移除后自动接上。

**原则与证据。**
- 排队：`errors/theories/Queue.v`（`q358_queued`、`q358_blocked`、`q358_obs`，排队后只有一种结局 `q358_one_outcome`），可替换性 `SubstQueue.v`；不排队时 `Admit.v` 算出两种执行。
- #358 在 12-12 有一条回复（asukaminato0721）：上游 `f54ace1` 起，独立的提供者不等 `dispose()` 就重插，不需要依赖者也必然失败。

### 2.2 卸载时各效应之间也后进先出（差异 e）

**上游现状。** 单个效应内部严格后进先出（`drain`，`fiber.ts:203-245`）；同一 fiber 的不同效应之间按逆序**启动**、并发执行（`fiber.ts:789-791`，#472 把 `DisposableList` 换成 `Set` 以后仍是 `Promise.all`）。注释约定互相依赖的效应放进同一个效应迭代器或服务（#296）。

**建议。** 各效应之间也串行后进先出：前一个逆做完，再调用下一个。折中做法：只对声明为独立的效应并发，判据是这些逆以任意顺序施加，结果都 ≃。

**原则与证据。**
- 后注册的效应往往依赖先注册的（先建连接池，再在池上注册监听）。后进先出不需要额外假设就保证恢复精确（论文定理 16；`Recovery.v`）。
- TLA+ 的最短反例：`tla/ImplAnyOrder.cfg`，并发撤销同一 fiber 的项违反 `Recovery`。
- 最自然的写法不满足上游的约定：子 fiber 不经 inject 就能沿父链读到父 fiber 的服务（`locate`），它不在 `dependents` 里；provide 的逆只让出一个微任务就删掉服务，子 fiber 的异步清理之后再读就抛错。`difftest/cordis/teardown-order.mjs` 在上游 `8dece7f` 与 dsh `9e7a095` 上都复现（此前在上游 `1d10b98`、dsh `841f76d`、`fcc0ad4` 上也复现）；相关代码是 `locate`（`reflect.ts:119-140`）与 provide 的逆（`reflect.ts:363-374`）。
- 上游对相近的情形已有保护：#196（`9cad5e8`，2026-10-14）让提供者等经祖先 inject 读服务的子 fiber 清理完（测试 "retains an ancestor injection until its child finishes cleanup"），也等显式 inject 父 fiber 服务的子 fiber（"waits for a child that explicitly injects its parent service"）。子 fiber 经祖先 provide 读服务是上游有意支持的（`locate` 沿父链查找，`667a899`，2025-04；`ctx.get` 的 JSDoc 写明祖先提供的服务可读），却不在这层保护内。所以本条也可以提成补齐 #196 的遗漏，不必先改 #296 的约定。
- difftest 约 27 万个编排脚本，分歧只出在差异 c 与 e（DESIGN.md 2.1 节末）。
- 为并发能说的理由：卡住的 disposer 不拖住别的、快、依赖应当显式表达。来历：`395f0a3` 把"发出不等"改成 `Promise.all`，#296 只是把注释写成约定。科普第 2 篇的"Cordis 现在不这样做"要补上这段来历。

### 2.3 离开 ACTIVE 就停止投递事件（P3）

**上游现状。** hook 只在撤销登记时才置 `removed`（`events.ts:338-339`），各分发方法只跳过 `removed` 的 hook，不看 fiber 的状态（`events.ts:189-203` 等）。卸载先等全部依赖者退出，才执行到这一项的撤销，所以正在卸载的 fiber 仍会处理事件，而这时插件实例已经清掉，处理器面对的是拆了一半的插件。#480 区分了 liveness：离开 LOADING/ACTIVE/UPDATING 的 fiber 不能再登记效应、监听或 task（`assertLive`，`events.ts:356`），但已登记的 hook 照样收到事件；官方指南的例子让处理器开头自己检查 `if (!ctx.fiber.isLive) return`（`docs/guide/advanced/fiber.md:187`、`:218`，用意是避免 `fiber.task()` 抛错）。另外 #478 起 `ctx.on`、`ctx.emit` 等 `Context` 上的事件方法已弃用，改在具体的 `EventEmitter` 上定义事件，这不改变本条。

**建议。** fiber 离开 ACTIVE 时就把它的 hook 全部置 `removed`，或者 `emit` 走到 hook 时检查 `hook.ctx.fiber` 是否仍可用。

**原则与证据。**
- 演算：登记精确、投递恰好一次、只投递给 Active（`Events.v` 的 `hook_exact`、`emit_exact`）；Cordis 现在的行为是反例 `Examples/EmitUnload.v` 的 `cordis_delivers_unloading`。顺序与订阅区间的边界见 `EventsOrder.v`、`Examples/EmitInFlight.v`。
- EDSL 的 rt.js 与适配层已经这样做（`useVoidOnLeave`，EDSL.md 第 18 节），在真实 Cordis 上对照过。
- 要问作者的一点：激活函数里先登记、后完成初始化的插件，可能在初始化完成前就收到事件。加载期间是否也挡住，取决于"登记即生效"是不是有意的语义（PROPERTIES.md 3.6 节）。

### 2.4 依赖换掉以后，作废的加载出错不算失败（#467 起的回退）

- 现象：依赖者正在加载，它的提供者被卸掉（撤服务要等这次加载结束），这次加载随后因别的原因（超时、外部资源）抛错。
  上游 `1d10b98`、`2d9c081` 把它当作作废的加载，只报告错误，提供者回来后依赖者重新加载；从 `91f6069`（#467，12-17）起
  错误记成失败，依赖者停在 FAILED，提供者回来也不再加载，只有手动 `restart()` 能解开。`8dece7f` 相同。
- 原因：#467 把 epoch 改成计数器，依赖变化只更新暂存的绑定（`fiber.ts:939` 的 `_stage`），不推进 epoch，
  `_load` 因此把错误记成失败（`fiber.ts:755-761`）；之后 `_advanceInactive` 走 `_failure` 分支（`fiber.ts:700`）。
- 复现：`difftest/cordis/load-fail-stale.mjs`（2026-12-22，在上游 `8dece7f`、`91f6069`、`2d9c081`、`1d10b98` 与 dsh 的 Cordis（dsh `9e7a095`）上跑过，dsh 的 Cordis 与 #467 之前的上游一样重新加载、落在 ACTIVE；
  `KEEP=1` 是对照：提供者不走，各版都记成 FAILED）。加载中已经拿到的服务一直可用到加载结束，所以服务撤走本身不会让加载出错。
- 建议：`_load` 判断作废时也看绑定，例如加载结束时暂存的绑定与提交的不同就只报告不记失败，与 #467 之前一致。
  这也合演算：errors/ 里失败按视图记录，视图变了失败就清除并重试（`ViewFail.v`）。
- 是否有意为之没有确认，先问作者。

## 3. 要先和作者讨论语义的

这些建议改变 Cordis 的行为或接口，演算里有定理，但值不值得改取决于作者的取舍。

| # | 建议 | 原则与依据 | 上游现状 |
|---|---|---|---|
| c | 组件声明提供集合并强制执行：插入时对照已有组件检查，撞名的不让装；依赖成环时在插入时报错 | 演算的 `O-Insert` 不接纳与已有 fiber 的提供集合相交的组件，论文 §4.2.1 同样要求；单一提供者由此保证，依赖是否无环也就能静态判定，进展与合流都要用到无环（`Hwf`）。现在撞名谁失败取决于谁先运行到 `provide`，结果因而依赖网络快慢；按插入检查以后，被拒的总是配置里后写的那一个（科普第 12 篇）。真实插件：dsh-remote 与 ds-harness-remote 争 `dshRemote`，输的一方只打警告就继续运行（checker/REPORT.md R3）；链接期检查原型 `checker/link/` 在 28 个真实插件上查出这一对。上游已删去提供集合的声明，这条要加回一项元数据，是接口改动，所以放在本节 | 冲突在 `provide` 运行到时才抛错（`reflect.ts:356`）。组件不声明提供集合：`Component.provide` 原先只有类型声明、只用作 `Service` 的默认名字，#415（`dfb8318`，12-06）连同默认名字一起删去，`Service` 的名字改由构造参数给出（`service.ts:57-74`）；dsh 的 Cordis 还留着这个类型字段（dsh `registry.ts:108`），同样不检查。依赖成环时永远停在 PENDING，不报错；#475 起 `await fiber` 对停在 PENDING 的 fiber 以带 `missing` 的 `FiberError('PENDING')` 拒绝（`fiber.ts:546-561`），看得到缺哪个服务，但不指出是环 |
| m | 按服务在不在二选一的写法（有就做 A，没有就做 B）给一个声明式的说法；读取未注入的服务时给出警告。"有就额外做点什么"不在本条：作者已指出用嵌套的 `ctx.inject` 即可（见 4.4） | 限定性由构造保证：局部视图只含已声明的依赖。嵌套 `ctx.inject` 在核心演算里就是 spawn 一个带必需依赖的子组件，合流与恢复都有定理；但"服务不在"不能写成依赖，所以 B 只能留在父 fiber 里，服务在时也照样运行，二选一表达不了。可选依赖的演算 `Ext/Optional.v` 按加载时的在场集选变体（`xbody`），在场集一变就重载，合流与进展都成立。在场集变化时不重载就不合流：OSGi DS 默认的 reluctant 策略（只在选中的依赖消失时重载）已有反例 `Reluctant.reluctant_not_confluent`。审计里真做二选一的例子：dsh-token-diet 在 apply 时 `connection` 在就登记 connection RPC，否则登记 webServer 路由（audit/plugins/dsh-token-diet.md C2）；dsh-mobile-plugin 看宿主的 `apiProxy` 在不在决定装不装帧桥（dsh-mobile-plugin.md C2）。dsh 非测试代码里 `ctx.get` 有 368 处（清单见 `checker/scan.mjs`），其中多少是二选一、多少只是"有就额外做"，没有统计 | `ctx.get` 仍不要求 inject：提供者可用就返回（`reflect.ts:289-299`）；#428、#452 只改了不可用时的判定与值的追踪。上游原有可选依赖 `inject: { foo: { required: false } }`，`b4b5501`（2026-05-12）有意删去。[#97](https://github.com/cordiverse/cordis/issues/97)（2026-08，请求加回，出现、消失都重载）被作者关闭，理由四条：旧的可选依赖不进 epoch、不参与响应，只是 `ctx.get` 的语法糖；加回 `required` 要给每项 inject 多套一层包装，而 `required` 也不能作拦截配置里的保留键，因为服务自己的拦截配置可能有同名选项；它让 `ctx.foo` 实际可空而类型非空（约定是属性读表示一定在，`.get()` 表示可能在）；出现时加载、消失时卸载用嵌套的 `ctx.inject` 就能写。前三条与演算不冲突；第四条只覆盖"有就额外做"。所以不再建议原样加回可选依赖，也不建议对 `inject` 值里的 `required` 报警（会误报合法的拦截配置）。旧写法删去后静默变成必需依赖：dsh-client-ui-diagrams 0.4.23 的客户端仍写 `{ slots: { required: false } }`（`lib/client.js:724`），在 `8dece7f` 与 dsh 4.2.1 上缺 `slots` 时停在 PENDING，回退永远不运行；`b4b5501` 之前的上游（`bd6e229`）照常加载、`slots` 出现后也不重载（cordis-check 的 `core/inject/optional-shape.mjs`，12-23）。它的回退本来就一直运行，属于"有就额外做"，改成嵌套 `ctx.inject` 即可，由 cordis-check 跟进 |
| d | 可用性谓词 `check` 在提供时求值一次，或者删去 | 在通知时对可变的值重新求值，依赖者能否加载就取决于通知的时机，破坏合流。提供时求值就是程序自己的判断（`Derived.provide_checked`） | 仍在依赖者解析时求值（`_resolveImpl`，`fiber.ts:954-963`，每次通知经 `_stage` 调用）；dsh 不传 `check` |
| L4 | 调度耐心一些：一个 fiber 开始加载之前，等别的生命周期步走完 | 含 spawn 时，只有耐心的调度才在任意执行里保证依赖者至多重新开始一次、读到的上游都是新的（`ReachPatient.v`、`GlitchPatient.v`；加载失败的 fiber 不持有子 fiber 的执行里对所有调度成立，`ReachSafe.v`、`GlitchSafe.v`）。反例 `twice`、`twice_rank` 在真实 Cordis 上复现，12-23 在上游 `8dece7f` 与 dsh 的 Cordis 4.2.1（dsh `9e7a095`）上重跑，D 都开始两次（cordis-check 的 `core/reach/`，原在本仓库的 `checker/reach/`）。EDSL 的 rt.js 默认耐心（EDSL.md 第 16 节）。代价是延迟 | 依赖齐了就开始加载（按 `2d9c081` 核对，LOCALITY.md 3.2 节）。按 `8dece7f` 读代码仍是这样：提供者 `notify` 后依赖者立即 `_advance`（`reflect.ts:383-391`、`fiber.ts:929-937`），#474 加的 VALIDATING 只等配置校验，同步校验不停留（#482）。重跑结果与读代码一致 |
| 失败 | 失败记下它所在的视图，依赖换了提供者时清除并重试；至少让失败看得见 | 核心演算里失败的 fiber 要重置才重试（`Explain.failed_stays`），与 Cordis 一致；errors/ 的版本按视图记录，落定时留下的失败都针对当前依赖（`ViewFail.vquiet_current`）。不论哪种，没运行的插件总说得出原因（`Explain.no_silent_failure`）。真实宿主上：撞名失败以后重启 webServer，插件的路由从 1 条泄漏变成 0 条，表上只留一条过时的错误（checker/REPORT.md） | 有意不随依赖重跑（`8dece7f` 仍是：`_failure` 只由 `update`、`restart`、`_replace` 与 dispose 清除，`fiber.ts:569-575`、`:690-693`、`:633`、`:397`）。"看得见"部分有进展：#463 的 `fiber.snapshot` 给出 FAILED 的 `reason` 与 PENDING 的 `missing`，#475 的 `fiber.settle()` 与 `await fiber` 对 PENDING、DISPOSED 也拒绝并说明原因（`fiber.ts:464-561`）。#479 起配置校验失败也记为 FAILED |
| 撞名 | 服务名分导出与私有：私有键按实例自动分作用域；导出名撞了按优先级选一个，并列时谁都不生效并报告；赢家离开，另一个接手 | 键卫生的演算（`keys/`）：插入、spawn、反应永不冲突（`ScopedSafety`），合流 `kdynamic_confluence`，接手 `Takeover.takeover`、`takeover_sel`、`takeover_tied`。真实宿主：停用 `dshRemote` 的赢家以后，另一个插件不会接手（checker/REPORT.md P1）。写法草案见 keys/DESIGN.md 第 3 节 | 不支持 |
| 升级 | 升级失败时保留旧版本：新版本到达 ACTIVE 之前保留旧配置，失败就退回 | 被拒绝的升级什么都不发生（`Ext/Reload.upgrade_rollback`，原子版 `Ext/Persist.upgrade_atomic_noop`）；拆成"处置、迁移、插入"的做法在拒收时已经丢了插件（`decompose_rejected`） | hmr 在新组件 apply 失败时仍让 fiber 留在 FAILED（`hmr/src/index.ts:756-759`，注释写明"No rollback"）。只换配置时上游已这样做：`fiber.update()` 校验失败只拒绝这次请求，保留当前配置，fiber 不失败（#474，官方指南 fiber.md"Triggering an Update"）；但校验通过、`update` 处理器抛错时 fiber 仍直接 FAILED（`fiber.ts:827-832`） |
| 数据 | 区分配置与数据：写了要生效的走 `fiber.update`（即写即重启）；不必立刻生效的缓存不在 apply 里读来决定提供什么；模块级变量与 `globalThis` 上的状态交给配置或存储服务 | 写了不重启，终态取决于重启时机（`Examples/WriteNoRestart.v`）；持久表的写入不记逆、不重启（`Ext/Persist.v`）。PROPERTIES.md 4.6 节 | 不区分 |
| 外部 | 区分程序失败与外部失败；外部结果按组件与请求缓存，一次运行里同一个请求同一个回答；重新读取外部世界由替换组件完成，不由重置完成 | `errors/theories/Async.v`、`AsyncKind.v`；errors/DESIGN.md 5.2 节 | 不区分 |
| 释放 | 服务上的登记（不能失败）与资源的释放（可能失败、要记录）分开；每个 disposer 单独隔离，一个抛错不挡住同组剩下的 | `errors/theories/Resource.v`、`ResourceExactness.v`：全部卸载后每个入账的获取恰好释放或泄漏一次 | 逆失败记日志后吞掉（`fiber.ts:791-803`）。隔离一半已有：同一效应内一个 disposer 抛错时剩下的照样调用，错误合成 `SuppressedError` 再抛出（`drain`，`fiber.ts:203-245`，#414）；卸载时各效应分别捕获。登记与释放仍不分开 |

## 4. 给宿主、loader 与文档的

### 4.1 宿主（dsh）

- **登记接口经调用者的 `ctx.effect` 登记。** `webServer.register` 等改成与 `tools.register` 一样，卸载时自动撤销；效应体中途抛错时 Cordis 本来就撤销已收到的 disposer（演算的 `L-Fail`）。
- **同名登记按多重集保存，冲突时谁都不生效**，而不是先到者生效（贡献键，`Services/Contrib.resolve_perm`：结果与安装顺序无关）。

这两条已在 checker 与真实宿主上验证（CONTRIB.md 的 E6e、E6f）：插件代码不动，50 个见证降到 39 个，路由泄漏全部消失；真实宿主上只改 webserver 一个文件，A 类 5 个插件与 A′ 类 2 个插件的泄漏都不再出现，free-search 的撞名变成显式的 409。

- **失败看得见。** 插件列表里标出含失败 fiber 的条目，并提供一键重启（现在外层 fiber 仍是 ACTIVE，只有日志里有错误）。

### 4.2 loader

- `@deepseek-ai/cordis-plugin-loader` 只在配置描述是 Schemastery 时才认 volatile 标记（`equalExceptVolatile`、`_commitVolatile`）。dsh-ops 自己写的 Config 标了 volatile 也照样整项重挂（checker/FINDINGS.md，2026-12-08）。可以在文档里写明只认 Schemastery，或者让 loader 按标准接口读这个标记。

### 4.3 dsh 的 Cordis

- 同步上游的 p（按 hook 身份注销）：已落实，dsh `9e7a095` 的 U4 搬进了 #242。

### 4.4 文档约定

不改行为，只把演算推出的约定写进 Cordis 的文档（差异 q、r 两个 Cordis 相同，上游与 dsh 的 Cordis 都适用）：

- **启动时 spawn 的子 fiber 不单独 dispose；需要单独回收的子 fiber 在事件处理器或 `ctx.effect` 里动态创建**（差异 q）。启动时的子 fiber 被单独处置后，父 fiber 在一次执行里保留原生命期、在另一次里重新加载并重新 spawn，终态不同；合流定理以 `SLInv` 排除这种情况，这在 Cordis 里同样成立。不建议禁止，dsh 大量用到。
- **依赖服务内部的条目，就把条目当作键**（差异 r）：登记条目的插件提供键 `entry X`，等它的插件声明依赖，加载与卸载的次序就由运行时保证（`begin_requires_deps`、`provider_outlives`），不必手写"监听登记事件加检查当前状态"。更进一步可以让插件以声明方式依赖条目。
- **"有就额外做点什么"写成嵌套的 `ctx.inject`，不用 `ctx.get`**（建议 m）。`ctx.inject(['foo'], ctx => ...)` 在 `foo` 出现时加载、消失时卸载，生命周期由运行时管；`ctx.get` 只读一次，`foo` 后来出现或换了实例都不知道。这是作者在 #97 里给的写法，dsh 的 368 处 `ctx.get` 有一部分可以照此改写。
- **因依赖重启而重跑 apply 时，ctx 是新的还是复用的**，写明（checker/REPORT.md；dsh-free-search 按 ctx 判断"已经跑过"而丢了功能）。

## 5. 提交的次序与形式

1. **先等 #358（2.1）的回复。** 有回复后再以讨论的形式提第 3 节的 c（声明提供集合、插入时检查、成环报错），在 #358 下跟进或另开讨论都可以。
2. **2.2 与 2.3 各开一个 issue。** 每个 issue 只讲一条：现象、最小复现脚本（2.2 用 `teardown-order.mjs`，2.3 从 `EmitUnload.v` 的场景写一个 mjs）、建议的改法、演算里的依据（一两句，附定理名，不要求读者读 Rocq）。开之前在最新上游（至少 `8dece7f`）上重跑复现。
3. **第 3 节的先只挑一两条**，以讨论的形式提（Discussion 或 issue 的提问），不附实现。候选：m（只提二选一，附 dsh-token-diet、dsh-mobile-plugin 两例；先读 #97，不重复作者已回答的部分）、升级失败保留旧版本（hmr 用户能直接感到）；c 按第 1 条的时机。
4. **第 4 节给 dsh 的维护者**；4.1 的两条有现成的补丁与实验数字。给插件作者的 issue 由 cordis-check 跟进，不在本文。

### 还没核对的

- errors/DESIGN.md 2.3 节五条只读代码得出的问题，原按 `1d10b98` 之前的上游写；12-22 只读代码对照 `8dece7f`，五条都已不再出现（见该节括注），没有写测试，不列入本文。
- difftest 的编排脚本枚举没有在上游 `8dece7f` 上重跑（适配层要先跟上 VALIDATING 等变化）；单独的见证脚本已重跑。
- #358 在 12-23 查仍开着，只有 12-12 那一条回复；到 `8dece7f`（12-23 仍是上游最新）为止没有提交引用它。
