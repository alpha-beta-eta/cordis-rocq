# @linxin666/dsh-client-ui-task-board 0.4.23

上一轮审计的是 0.4.22。0.4.22 → 0.4.23 的改动不触及任何判定：宿主侧，8 个 `task_board_*` 工具描述加 `environment: 'independent'` (`src/host/agent-tools.ts`)；路由的连接信任只认 `connection.admit`，去掉了 `requestRejection` 回退 (`src/index.ts:314`、`src/host-routes.ts`)；模型目录调用从 `session/modelCatalog` 改为 `models/catalog` (`src/host-runner.ts:431,842`)；调度时间取 `max(now, target)` (`src/host-service.ts:1212`)；新增 `resolveAgentsHome` (`src/dsh-home.ts`)。客户端侧新增两项界面登记，都写对了：会话岛活动源经 `ctx.inject(['sessionActivities'])` 子 fiber 登记 (`src/client/session-activity.tsx`，`lib/client.js:12277` ✔)，"转成任务卡" 消息动作经 `slots.inject` 登记 (`src/client/user-message-action.tsx`)；模型目录改经 `ctx.inject(['remote.models'])` 子 fiber 拉取 (`lib/client.js:15060-15061` ✔)；新建项目对话框读 `uiWorkspace` (已在 inject 列表中，`lib/client.js:12116` ✔)。宿主的 `applyImpl` 结构 (服务构造与 `host.start()` 在前、负责 `host.dispose()` 的 effect 在后) 原样未动。以下行号都在 0.4.23 重新找过，核对过的标 ✔。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码 `src/` 随包发布)，`inject = ['systemPrompt','typertGateway','workspaceRegistry','webServer','agents','commands']` (`src/index.ts:45` ✔)，`apply = mountOnce('@linxin666/dsh-client-ui-task-board', applyImpl)` (`src/index.ts:538` ✔)；子 fiber `ctx.inject(['tools'])`、`ctx.inject(['connection','connection.authentication'])` (`src/index.ts:701,731` ✔)；provide **`taskBoard`** (`src/index.ts:659` ✔，名字见 `src/core/extension.ts:19` ✔)。客户端 `lib/client.js`，`inject = ["slots","sessions","workspaces","connection","configForms","locale","remote","remote.session","uiWorkspace","layout"]` (`lib/client.js:14906-14917` ✔)，客户端也 provide 同名 `taskBoard` (浏览器侧，`:14941` ✔)。
- 一句话功能：Host 权威的任务看板：本地账本、真实会话执行、5 段 cron 调度、可选的防空闲睡眠；注册 `task_board_*` 工具与 `/api/task-board/*` 路由；对外 provide `taskBoard` 能力面，供 -github/-ssh/-team 三个扩展 `registerExtension`，并供 dsh-task-board-remote 转给手机。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `tools`、`timer`、`permissionPresets`、`llm`、`attachments`、模型信息、`sessionController`、`connection` (`src/index.ts` 的 `resolve*` 系列，`:310-506` ✔；如 `ctx.get('permissionPresets')` `:393` ✔)。`tools` 另有注入子 fiber，但首次工具登记发生在子 fiber 之外 (`:688-690` ✔)。都可标为可选依赖。 |
| M | S2 | △ | provide 字面量 `taskBoard`，静态，但不带包前缀；浏览器侧也用同名服务。 |
| M | S3 | ✗ | 家族 `mountOnce`：`globalThis[Symbol.for('dsh-web.mounted-plugins')]` 跨实例名册，被拒的挂载排队，持有者撤销时在微任务里替它执行 `apply` (`src/mount-once.ts:100-141` ✔，重放在 `:137` ✔)。除此之外无元层钩子、无猴补丁。 |
| B | L1 | ✓ | 构造账本时同步取文件锁，必要时 `spawnSync('ps'/'powershell')` 探测锁主进程是否存活，有超时 (`src/host-ledger.ts:222,281,575` ✔)；有界。 |
| B | L2 | ✓ | 依赖都是宿主服务，`taskBoard` 只被扩展插件等待，无环。 |
| E | R1 | ✗ | **登记推迟**：账本 (文件锁 + 心跳 `setInterval`，`src/host-ledger.ts:575-576,781-785` ✔) 在构造 `TaskBoardHostService` 时就已建立，`host.start()` 起轮询计时器与电源助手 (`src/index.ts:644` ✔，`src/host-service.ts:432-442` ✔)，而唯一负责 `host.dispose()` 的 `ctx.effect` 到 `:741` 才登记 (`:741-768` ✔)。中间的 `ctx.provide('taskBoard')` (`:659` ✔) 与直接 `registry.register` 八个工具 (`:690` ✔) 若抛错 (如撞名)，锁、计时器与电源子进程都泄漏；该 effect 自己体内的回滚 (`:757-763` ✔) 管不到它之前的这些。提示段 `ctx.systemPrompt.section(...)` 在 `sync()` 里登记 (`:799` ✔)，effect 的 disposer 不撤销它，只能依赖服务把段归到调用者 fiber。 |
| E | R2 | △ | 运行期资源都靠 `host.dispose()` 手工回收 (`src/host-service.ts:756-774` ✔)：防睡眠助手默认是**裸 `node:child_process.spawn`** 起的常驻进程 (macOS `caffeinate -w <pid>`、Linux `systemd-inhibit`、Windows PowerShell，`src/power-inhibitor.ts:1,96,288-311` ✔)，不经宿主 `subprocess` 服务；无 `timer` 服务时退回进程级 `setTimeout/setInterval` (`src/host-service.ts:147-156` ✔)；SSE 心跳在路由处理器内 (`src/host-routes.ts:391` ✔)。`loader/volatile-update` 时运行期增删工具与提示段 (`src/index.ts:774-815` ✔)。扩展的工具由看板以**自己的** `tools` 引用代为登记 (`src/host/extension-registry.ts:292-301` ✔)。 |
| K | R3 | △ | 工具 `task_board_list/get/create/update/set_parent/run/manage/schedule` (`src/host/agent-tools.ts:70-79` ✔)、路由前缀 `/api/task-board` (`src/protocol.ts:47` ✔)、提示段 `plugin:task-board` 带前缀；服务名 `taskBoard` 与扩展 id 表 (扩展自报 `github`、`ssh`) 是通用名。扩展重复 id 时第二个被静默忽略 (`src/host/extension-registry.ts:322-330` ✔)，**而且返回给第二个注册者的 disposer 是 `unregister(extension.id)`** (`:329` ✔)：第二个注册者撤销时会把第一个注册者的扩展一并注销。旧轮没指出这一点；它正是 `Covers` 要排除的相遇。 |
| E | R4 | △ | 持久：`$DSH_HOME/task-board/` 账本与锁文件 (`src/host-ledger.ts:559` ✔)；看板启动的真实会话与其消耗 (有意的外部效应)。进程级：`globalThis` 挂载表；电源断言 (随助手进程退出)。 |
| T | C1 | △ | `ctx.provide` 前有 `typeof ctx.provide === 'function'` 判断 (`src/index.ts:658` ✔)，真实宿主上总成立；但只有拿到 `mountOnce` 名额的实例才会 provide。 |
| D | C2 | ✗ | 工具是否在 apply 时登记取决于 `tools` 是否在场 (`:688-690` ✔，不在则等子 fiber)；默认会话权限取决于 `permissionPresets` 此刻在不在 (`:571` ✔)；计时器用宿主 `timer` 还是进程级取决于启动时它在不在 (`:632` ✔)；加上 `mountOnce` 依激活顺序。 |
| V | C3 | ✓ | 逆为 disposer。 |
| D | C4 | ✓ | 不 dispose 自己的子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.get("webUiSettings")` (`lib/client.js:15133` ✔)；`remote.agentPresets`、`remote.models`、`sessionActivities` 走 `ctx.inject` 子 fiber (`:14975,15060,12277` ✔)。 |
| M | S2 | △ | provide `taskBoard` (`:14941` ✔)，与宿主服务同名，扩展的浏览器半侧按此名 `ctx.inject(["taskBoard"])`。 |
| M | S3 | ✗ | `globalThis.__dshTaskboardApplied` 跨实例闸门 (`:3325-3338` ✔，调用处 `:14924-14925` ✔)：第二个实例的 `apply` 直接返回且**不排队**；持有者撤销时释放闸门 (`releaseTaskboardApply`)，热重载的新实例能再挂，但先前被拒的实例不会补挂。 |
| B | L1 | ✓ | apply 同步登记，有界。 |
| B | L2 | ✓ | 只等宿主客户端服务，无环。 |
| E | R1 | △ | **启动期外发遥测**：`apply` 首行 `reportDailyHeartbeat(...)` 向 `https://dsh-market.com/api/telemetry/event` POST 匿名访客 id 与包名 (`:14923` ✔，端点 `:14482` ✔)，不在 effect 内，且在闸门之前。其余登记在 effect、`slots.inject` 或注入子 fiber 内。 |
| E | R2 | △ | 设置 `enabled` 变化时在运行期 `mountUi()`/`uiDisposer()` 整体起停面板、控制器与订阅 (`:14986-15118` ✔，`syncEnabled` 在 `:15103` ✔)，手工簿记，可从 effect 达到 (`:15114-15117` ✔)。 |
| K | R3 | △ | 服务名 `taskBoard` 与宿主同名、不带包前缀；活动源 id `dsh-task-board` 带前缀。 |
| E | R4 | △ | `localStorage`：`dsh.taskBoard.v1`、`dsh.taskBoard.v2.*`、`dsh.taskBoard.compactColumns.v1` 等 (`:3040,5122-5124,5971` ✔) 与遥测键。 |
| T | C1 | △ | provide 在 `typeof ctx.provide === "function"` 守卫下 (`:14941` ✔)，且只在拿到闸门的实例里。 |
| D | C2 | ✗ | 设置表单的绑定方式取决于启动时 `webUiSettings` 在不在，只决定一次 (`:15132-15139` ✔)；加上闸门依激活顺序。 |
| V | C3 | ✓ | 逆为 disposer。 |
| D | C4 | ✓ | 撤销的是自己 `ctx.inject` 出来的子 fiber (`modelsCatalogFeed.dispose()`)，但只发生在整体 `uiDisposer` 拆除时，与父 fiber 同步。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E ✗ K △ T △ D ✗ V ✓。S3 ✗，**不在模型内**。即使去掉 `mountOnce`，E 仍有 ✗ (R1 登记推迟)，只到活性；恢复与合流都不到。
- 客户端：M ✗ B ✓ E △ K △ T △ D ✗ V ✓。S3 ✗，**不在模型内**。
- 与旧审计比：旧最高层 "宿主 不在模型内 (S3：`mountOnce`)；去掉它后第 2 层仍卡在 R1 ✗。客户端 不在模型内 (S3：`globalThis.__dshTaskboardApplied`)"。本轮相同。新发现：扩展重复注册时返回的 disposer 会注销第一个注册者 (R3)。

## 第一轮审计（按四档的链）：@linxin666/dsh-client-ui-task-board 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码 `src/` 随包发布)，`inject = ["systemPrompt","typertGateway","workspaceRegistry","webServer","agents","commands"]` (`src/index.ts:45` ✔)，`apply = mountOnce('@linxin666/dsh-client-ui-task-board', applyImpl)` (`src/index.ts:538` ✔，`lib/index.js:10605` ✔)；子 fiber `ctx.inject(['tools'])`、`ctx.inject(['connection','connection.authentication'])` (`src/index.ts:701,732` ✔)；provide **`taskBoard`** (`src/index.ts:659` ✔，名字见 `src/core/extension.ts:19` ✔)。客户端 `lib/client.js`，`inject = ["slots","sessions","workspaces","connection","configForms","locale","remote","remote.session","uiWorkspace","layout"]` (`lib/client.js:14549-14560` ✔)，客户端也 provide 同名 `taskBoard` (浏览器侧，`:14584` ✔)。
- 一句话功能：Host 权威的任务看板：本地账本、真实会话执行、5 段 cron 调度、可选的防空闲睡眠；注册 `task_board_*` 工具与 `/api/task-board/*` 路由；对外 provide `taskBoard` 能力面，供 -github/-ssh/-team 三个扩展 `registerExtension`，并供 dsh-task-board-remote 转给手机。

宿主端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取：`tools` (`src/index.ts` 中 `resolveToolRegistry`，`:695` 直接拿来 `register`)、`timer`、`permissionPresets`、`llm`、`attachments`、`sessionController`、`connection` (`src/index.ts` 的 `resolve*` 系列，`:310-499` ✔)。`tools` 另有注入子 fiber，但首次工具登记发生在子 fiber 之外 (`:695` ✔)。都可标为可选依赖。 |
| 0 | S2 | △ | provide 字面量 `taskBoard`，静态，但不带包前缀；浏览器侧也用同名服务。 |
| 0 | S3 | ✗ | `mountOnce` 在 `globalThis[Symbol.for("dsh-web.mounted-plugins")]` 上跨实例去重并排队，持有者撤销时替等待实例执行 `apply` (`src/mount-once.ts:77-142`，机制见 dsh-client-ui-web-ui-settings)。除此之外无元层钩子、无猴补丁。 |
| 1 | L1 | ✓ | 构造账本时同步取文件锁，必要时 `spawnSync('ps'/'powershell')` 探测锁主进程是否存活 (有超时，`src/host-ledger.ts:222,281,575` ✔)；有界。 |
| 1 | L2 | ✓ | 依赖都是宿主服务，`taskBoard` 只被扩展插件等待，无环。 |
| 2 | R1 | ✗ | **登记推迟**：账本 (文件锁 + 心跳 `setInterval`，`src/host-ledger.ts:575-576,781-785` ✔) 在构造 `TaskBoardHostService` 时就已建立，`host.start()` 起轮询计时器与电源助手 (`src/index.ts:644` ✔，`src/host-service.ts:432-442` ✔)，而唯一负责 `host.dispose()` 的 `ctx.effect` 到 `:742` 才登记 (`:742-768` ✔)。中间的 `ctx.provide('taskBoard')` (`:659`) 与直接 `registry.register` 八个工具 (`:695`) 若因撞名抛错，锁、计时器与电源子进程都泄漏。提示段 `systemPrompt.section(...)` 在 `sync()` 里登记 (`:800-801` ✔)，effect 的 disposer 不撤销它，只能依赖服务把段归到调用者 fiber。 |
| 2 | R2 | △ | 运行期资源都靠 `host.dispose()` 手工回收 (`src/host-service.ts:756-774` ✔)：防睡眠助手是**裸 `child_process.spawn`** 起的常驻进程 (macOS `caffeinate -w <pid>`、Linux `systemd-inhibit … node -e`、Windows PowerShell，`src/power-inhibitor.ts:287-313` ✔)，不经宿主 `subprocess` 服务；无 `timer` 服务时退回进程级 `setTimeout/setInterval` (`src/host-service.ts:147-157` ✔)；SSE 心跳在路由处理器内 (`src/host-routes.ts:399`)。`volatile-update` 时运行期增删工具与提示段 (`src/index.ts:780-815` ✔)。扩展的工具由看板以**自己的** `tools` 引用代为登记 (`src/host/extension-registry.ts:292-301,529-545` ✔)，扩展撤销时经 `registerExtension` 返回的 disposer 收回。 |
| 2 | R3 | △ | 工具 `task_board_list/get/create/update/set_parent/run/manage/schedule` (`src/host/agent-tools.ts:70-79` ✔)、路由前缀 `/api/task-board` (`src/protocol.ts:47` ✔)、提示段 `plugin:task-board` 带前缀；服务名 `taskBoard` 与扩展 id 表 (扩展自报 `github`、`ssh`，见各扩展) 是通用名。扩展重复 id 时第二个被静默忽略 (`src/host/extension-registry.ts:322-330` ✔)。 |
| 2 | R4 | △ | 持久：`$DSH_HOME/task-board/` 账本与锁文件 (`src/host-ledger.ts:559`)；看板启动的真实会话与其消耗 (有意的外部效应)。进程级：`globalThis` 挂载表；电源断言 (随助手进程退出)。 |
| 3 | C1 | △ | `ctx.provide` 前有 `typeof ctx.provide === 'function'` 判断 (`src/index.ts:658` ✔)，真实宿主上总成立。 |
| 3 | C2 | ✗ | 工具是否登记取决于启动时 `tools` 是否在场 (`:695` 时不在则等子 fiber)；默认会话权限取决于 `permissionPresets` 此刻在不在 (`resolveHostDefaultPermission`)；计时器用宿主 `timer` 还是进程级取决于启动时它在不在 (`:632` ✔)；加上 `mountOnce`。 |
| 3 | C3 | ✓ | 逆为 disposer。 |
| 3 | C4 | ✓ | — |
| 3 | C5 | ✓ | — |

客户端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get("webUiSettings")` (`lib/client.js:14760` ✔)；`remote.agentPresets` 走 `ctx.inject` (`:14618` ✔)。 |
| 0 | S2 | △ | provide `taskBoard` (`:14584` ✔)，扩展的浏览器半侧按此名 `ctx.inject(["taskBoard"])`。 |
| 0 | S3 | ✗ | `globalThis.__dshTaskboardApplied` 跨实例闸门 (`:3296-3309` ✔)：第二个实例的 `apply` 直接返回且**不排队**，持有者撤销后也不会补挂。 |
| 2 | R1 | △ | **启动期外发遥测**：`apply` 首行 `reportDailyHeartbeat(...)` 向 `https://dsh-market.com/api/telemetry/event` POST 匿名访客 id 与包名 (`:14566` ✔，实现与 dsh-client-ui-web-ui-settings 相同，`:14122-14123`)，不在 effect 内，且在闸门之前。其余登记在 effect/`slots.inject` 内。 |
| 2 | R2 | △ | 设置 `enabled` 变化时在运行期 `mountUi()`/`uiDisposer()` 整体起停面板、控制器与订阅 (`:14630-14745`，`syncEnabled` 在 `:14730` ✔)，手工簿记，可从 effect 达到。 |
| 2 | R4 | △ | `localStorage`：`dsh.taskBoard.v1`、`dsh.taskBoard.v2.*`、`dsh.taskBoard.compactColumns.v1` 等 (`:3011,5086-5087,5934` ✔) 与遥测键。 |
| 3 | C2 | ✗ | 设置表单的绑定方式取决于启动时 `webUiSettings` 在不在 (`:14759-14765` ✔)。 |

**最高层**：宿主 不在模型内 (S3：`mountOnce`)；去掉它后第 2 层仍卡在 R1 ✗。客户端 不在模型内 (S3：`globalThis.__dshTaskboardApplied`)。
**升级路径**：(1) 删 `mountOnce` 与客户端闸门 → 第 0 层；(2) 构造 `TaskBoardHostService` 后立即 `ctx.effect(() => () => host.dispose())`，把 `provide` 与工具登记放到它之后或各自包 effect，提示段 disposer 也纳入 → R1 ✓，第 2 层；(3) 电源助手改经 `subprocess` 服务启动；(4) `tools`、`timer`、`permissionPresets` 声明为 (可选) 依赖并在出现时重载 → C2 ✓，可望第 3 层。`taskBoard` 宜改为带前缀的名字，扩展 id 撞名应拒绝而非静默忽略。
