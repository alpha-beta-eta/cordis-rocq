# @linxin666/dsh-client-ui-task-board 0.4.22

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
