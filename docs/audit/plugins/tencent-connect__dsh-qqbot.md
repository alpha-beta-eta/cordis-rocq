# @tencent-connect/dsh-qqbot 0.5.5

上一轮审计的也是 0.5.5，本地没有更新的版本，发布包未变。引用行逐一重开核对过，判定与上一轮相同。补一处行号：host adapter 的未注入读取经 `safeGet`/`globalService` (`lib/host/adapter.js:41,80,115-121`)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (`name='im-qqbot'`，`inject=['agents']`，async `apply`，`lib/index.js:6-10` ✔)，无 provide。bundle patch 插入 `im-qqbot` 条目。客户端 `lib/client.js` (`inject=['slots','sidebarRight','sidebarRightTabs']`)。
- 一句话功能：用 QQ 官方 Bot SDK 把 QQ 私聊、群聊接到 dsh agent；未配置凭据时走扫码绑定，把凭据写进 profile 的 `cordis.patch.yml` 触发热重载；附带 `qqbot_send_file`/`qqbot_describe_image` 工具、QQ 按钮式问答与审批通道。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | inject 只有 `agents`，其余靠未注入 `ctx.get` 并按存在与否降级：`tools` (`lib/gateway/bootstrap.js:65` ✔，`lib/media/send-file-tool.js:31` ✔，`lib/media/vision-tool.js:228` ✔)、`llm`/`attachments` (`vision-tool.js:229-230` ✔)、`userQuestions` (`lib/features/question-channel.js:34` ✔)、`agentPresets` 与任意名字的 `globalService(name)` (`lib/host/adapter.js:41,80,115-121` ✔，`lib/session/session-manager.js:125` ✔)。都是有意的可选依赖。上一轮记 ✗，按"读未注入的服务一律记 △"的规则应为 △；不影响结论，因为 S3 已是 ✗。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | (1) 猴补丁别的插件的服务实例：`userQuestions.ask` 被替换为 `qqRoutedAsk`，打 `__qqQuestionPatched` 标记 (`lib/features/question-channel.js:33-50` ✔)；`uninstall()` (`:54-59` ✔) 全包无调用者 (grep 只命中定义与 `.d.ts`) ✔。卸载后补丁残留，重载后新 fiber 因标记已在而跳过安装，旧闭包继续把 QQ 会话路由到已 dispose 的旧 manager。(2) 模块级单例 `activeService`：新实例启动时 dispose 旧实例的绑定服务 (`lib/setup/index.js:9,27-31` ✔)，即对另一个 fiber 的资源动手。(3) 写 profile `cordis.patch.yml` 的本插件条目触发 HMR (`lib/index.js:33-37` ✔，`lib/setup/persist.js:65`)、解绑删条目并 `delete process.env.QQBOT_*` (`lib/setup/bind-routes.js:228-234` ✔)：经 loader 条目的编排，按编排者扩展在模型内；删 `process.env` 属外部世界。 |
| B | L1 | △ | 已绑定路径：`bootstrapGateway` 同步登记后在 `ctx.effect` 里 `bot.start()` 不 await (`lib/gateway/bootstrap.js:158-169` ✔)，有界。未绑定路径：`apply` 立即返回，扫码轮询在 `ensureCredentials` 的 promise 里 (`lib/index.js:22`)，启动后半段 (`bootstrapGateway`) 推迟到扫码完成后的任意时刻 (`lib/index.js:41-47` ✔)。 |
| B | L2 | ✓ | inject 只有 `agents`；无 provide、无 `ctx.plugin`；`ctx.inject(['webServer'])` 等的是宿主服务 (`lib/setup/index.js:51,77` ✔)。 |
| E | R1 | △ | 已绑定路径的监听器由 fiber 收集；`tools.register` 返回值被丢弃 (`send-file-tool.js:119` ✔，`vision-tool.js:285` ✔)，但宿主 `ToolsService.register` 会挂到调用者 fiber，可回收。漏登记：`userQuestions.ask` 补丁 (见 S3)；`IdleEvictor` 的 `setInterval` 在 `SessionManager` 构造时就开 (`lib/session/session-manager.js:84` ✔，`lib/session/idle-evictor.js:11` ✔)，只由生命周期 effect 的 `disposeAll()` 清 (`session-manager.js:618`)，`bootstrapGateway` 在 `:158` 之前抛错则泄漏。与上一轮同记 △ (补丁本身的不还原已计入 S3、R4)。 |
| E | R2 | △ | 每个 QQ 会话的 agent handle 存在 `SessionManager.sessions` Map，空闲回收或卸载时手工 dispose，不是子 fiber；问答超时与流式节流定时器手工管理。 |
| E | R4 | ✗ | 有意持久：profile 凭据、`$DSH_HOME/settings.yaml` 的 vision 模型补写 (启动期执行，`vision-tool.js:145` ✔，`bootstrap.js:153` ✔)、模型偏好、入站附件。临时资源泄漏：`userQuestions.ask` 补丁不还原。进程级：解绑删 `process.env` 凭据；模块级 `activeService` 跨重载存活。 |
| K | R3 | ✗ | `approval/request` 以 `{ global: true, prepend: true }` 抢在最前拦截 QQ 会话的审批 (`lib/features/approval-channel.js:66-73` ✔)，与同样 prepend 的 @xmanrui/dsh-im 相对顺序取决于激活顺序。`__qqQuestionPatched` 只防自己重复包装。工具名 `qqbot_*` 带前缀。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动登记依赖未注入服务是否已在：`tools`/`llm`/`attachments` 缺失则不注册对应工具 (`send-file-tool.js:31-35` ✔，`vision-tool.js:228-233` ✔)，`userQuestions` 缺失则不装问答通道 (`question-channel.js:34-36` ✔)，capabilities 按 `agentPresets`/`sessionPersistence` 决定 (`lib/host/adapter.js:34-49` ✔)。另依赖凭据 (`lib/index.js:13-16` ✔) 与 `settings.yaml` (固定环境)。真实宿主上已复现：启动时 user-questions 还没激活，问答通道不装。 |
| D | C4 | ✓ | 不 dispose 启动时 spawn 的子 fiber。 |
| D | C5 | ✓ | 启动期不读有序分发结果。 |
| V | C3 | ✗ | `userQuestions.ask` 的替换，其逆 (`uninstall`) 依赖保存的旧值，状态相关，且从未调用。其余按名登记。 |

客户端：`installPanelStyles()` 往 `document.head` 插 `<style>` 不登记 (按 id 幂等)；其余 slot/tab 由 `ctx.effect` 统一释放。客户端不比宿主差。

## 结论

- 各原子最差：M ✗，B △，E ✗，K ✗，T ✓，D ✗，V ✗。
- 极大点：**不在模型内** (S3 ✗：猴补丁 `userQuestions.ask`、`activeService` 跨实例接管)。
- 与上一轮比：上一轮最高层"不在模型内"，相同。去掉猴补丁与 `activeService` 后到活性；E、K 的 ✗ 仍挡住恢复。

## 第一轮审计（按四档的链）：@tencent-connect/dsh-qqbot 0.5.5

- 是否 Cordis 插件：是。宿主入口 `lib/index.js` (`name='im-qqbot'`，`inject=['agents']`，async `apply`，`lib/index.js:6-10` ✔)，无 provide。bundle patch 插入 `im-qqbot` 条目 (`cordis.patch.yml`)。客户端 `lib/client.js` (`name='im-qqbot-client'`，`inject=['slots','sidebarRight','sidebarRightTabs']`，`lib/client.js:928-933` ✔)。
- 一句话功能：用 QQ 官方 Bot SDK (WebSocket) 把 QQ 私聊/群聊接到 dsh agent；未配置凭据时走扫码绑定，把凭据写进 profile 的 `cordis.patch.yml` 触发热重载；附带 `qqbot_send_file`/`qqbot_describe_image` 工具、QQ 按钮式问答与审批通道。

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✗ | inject 只有 `agents`，其余全靠未注入 `ctx.get` 并按存在与否降级：`tools` (`lib/gateway/bootstrap.js:65` ✔, `lib/media/send-file-tool.js:31` ✔, `lib/media/vision-tool.js:228` ✔)、`llm`/`attachments` (`lib/media/vision-tool.js:229-230` ✔)、`userQuestions` (`lib/features/question-channel.js:34` ✔)、`agentPresets`/`sessionPersistence` 及任意名字的 `globalService(name)` (`lib/host/adapter.js:16`, `:44`, `:81`, `:115-121` ✔；`lib/session/session-manager.js:125`)。有意为之 (注释写明"可选")，均可改成可选 inject。`webServer` 正确地走 `ctx.inject(['webServer'], …)` (`lib/setup/index.js:51`, `:77` ✔)。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | (1) 猴补丁别的插件的服务实例：`userQuestions.ask` 被替换为 `qqRoutedAsk` 并打 `__qqQuestionPatched` 标记 (`lib/features/question-channel.js:33-50` ✔)；`uninstall()` 存在 (`:54-59`) 但全包无调用者 (grep 只命中定义) ✔，卸载后补丁残留，重载后新 fiber 因标记已在而跳过安装，旧闭包继续把 QQ 会话路由到已 dispose 的旧 manager。(2) 编排者行为：绑定成功或手动提交时改写 profile `cordis.patch.yml` 的本插件条目以触发 HMR 重载 (`lib/index.js:33-37` ✔, `lib/setup/persist.js:23-70`)；解绑路由删除条目并 `delete process.env.QQBOT_APPID/SECRET` (`lib/setup/bind-routes.js:228-234` ✔)。(3) 模块级单例 `activeService` 跨 fiber 接管旧实例 (`lib/setup/index.js:9`, `:27-31` ✔)。 |
| 1 | L1 | △ | 已绑定路径：`await bootstrapGateway` 同步登记后在 `ctx.effect` 里 `bot.start()` 不 await (`lib/gateway/bootstrap.js:158-169` ✔)，有界；SDK 内部重连、IdleEvictor (`lib/session/idle-evictor.js:11`)、媒体清理 `setInterval` 都是 Active 期反应。未绑定路径：`apply` 立即返回，扫码轮询在 `ensureCredentials` 返回的 promise 里 (`lib/index.js:22`, `lib/setup/index.js:68`)，启动本身有界，但"启动的后半段" (`bootstrapGateway`) 被推迟到扫码完成后的任意时刻 (见 R1/C2)。 |
| 1 | L2 | ✓ | inject 只有 `agents`；无 provide、无 `ctx.plugin`；`ctx.inject(['webServer'])` 等待的是宿主服务，非后代。 |
| 2 | R1 | △ | 已绑定路径大体登记：`ctx.on('session/event'|'agent/assistant-stream'|'approval/request'|'system-prompt/assemble')` 被 fiber 收集；`tools.register` 返回值被丢弃 (`lib/media/send-file-tool.js:119`, `lib/media/vision-tool.js:285` ✔)，但宿主 `ToolsService.register` 经 `this.layers.effect(this.ctx, …)` 登记到调用方 fiber (`D:\deepseek-harness\packages\core\tools\src\index.ts:147-151` ✔)，可回收。漏登记：`userQuestions.ask` 猴补丁 (✗，见 S3)；`IdleEvictor` 的 `setInterval` 在 `SessionManager` 构造时就开 (`lib/session/session-manager.js:84`, `idle-evictor.js:11` ✔)，只由生命周期 effect 的 `disposeAll()` 清理 (`session-manager.js:618-619`)，若 `bootstrapGateway` 在登记 effect (`bootstrap.js:158`) 之前抛错则泄漏。未绑定路径：凭据持久化失败时 `void bootstrapGateway(ctx, …)` 在 `apply` 返回后异步登记全部监听/工具/effect (`lib/index.js:41-47` ✔)——仍挂在本 fiber 上，但不属于启动程序。 |
| 2 | R2 | △ | 每个 QQ 会话的 agent handle 存在 `SessionManager.sessions` Map，空闲回收/卸载时手工 dispose (`session-manager.js:84-92`, `:618-626` ✔)，不是子 fiber；问答通道超时 `setTimeout` (`question-channel.js:160`, `:221`)、流式节流定时器手工管理。按需 `spawn` 浏览器 (`lib/setup/presenters.js:74`，仅 `QQBOT_BIND_OPEN_BROWSER=1`) 是 detached+unref 的一次性子进程。 |
| 2 | R3 | ✗ | `approval/request` 以 `{ global: true, prepend: true }` 抢在最前拦截 QQ 会话的审批 (`lib/features/approval-channel.js:66-73` ✔)，与其他也 prepend 的审批通道 (例如 @xmanrui/dsh-im 的 `approval/request`/`user-questions/request` 也是 `{ global: true, prepend: true }`，`plugin-src/host/modern-harness-api.mjs:292-299`) 的相对顺序取决于激活顺序；`userQuestions.ask` 被包装后，QQ 会话的提问在进入 `user-questions/request` 分发之前还是之后被截走，取决于宿主 `ask` 的实现与其他插件的中间件 (未确认)，且标记属性 `__qqQuestionPatched` 只防自己重复包装。工具名 `qqbot_*` 带前缀；路由路径为插件专属常量 (`lib/setup/bind-routes.js:65-89`)。 |
| 2 | R4 | ✗ | 持久状态 (保证不覆盖)：profile `cordis.patch.yml` 凭据写入/删除 (`lib/setup/persist.js`)、用户级 `$DSH_HOME/settings.yaml` 的 vision 模型 `input` 补写 (`lib/media/vision-tool.js:145-210` ✔，在启动期执行)、模型偏好 `prefs-store` (`lib/model/prefs-store.js:197`)、入站附件落盘 (`lib/transport/attachment.js:185`)。临时资源泄漏：`userQuestions.ask` 补丁不还原 (bug)。进程级：解绑删 `process.env` 凭据 (`bind-routes.js:233-234`)；模块级 `activeService`、msgId 缓存跨重载存活。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 启动登记内容依赖未注入服务是否存在：`tools`/`llm`/`attachments` 缺失则不注册对应工具 (`send-file-tool.js:31-35`, `vision-tool.js:228-233` ✔)，`userQuestions` 缺失则不装问答通道 (`question-channel.js:34-36`)，host adapter 的 capabilities 按 `agentPresets`/`sessionPersistence` 是否存在决定 (`lib/host/adapter.js:36-53`)；启动分支还依赖凭据 (配置/环境变量) 是否存在 (`lib/index.js:13-16`) 与 `settings.yaml` 内容 (`vision-tool.js:145`)。后两者是"对固定环境合流"，前者依赖时机 (同级插件是否先激活)。 |
| 3 | C3 | ✗ | `userQuestions.ask` 的"替换方法"其逆 (`uninstall`) 依赖保存的旧值，属状态相关逆 (且未调用)。其余 (`ctx.on`、`tools.register`、`webServer.register`) 按名登记，逆与状态无关。 |
| 3 | C4 | ✓ | 不 dispose 启动时 spawn 的子 fiber；`ctx.inject(['webServer'])` 子 fiber 由框架管理。 |
| 3 | C5 | ✓ | 启动期不读有序分发结果；`system-prompt/assemble` waterfall 只在运行期参与。 |

客户端 (`lib/client.js`)：`installPanelStyles()` 直接往 `document.head` 插 `<style>`，不登记 (`lib/client.js:56-61`, `:1001` ✔，按 id 幂等，残留但无害)；其余 slot/tab 注册收集到 disposers 并由 `ctx.effect` 统一释放 (`:1004-1063` ✔)，`ctx.inject(['layout'])` 子 fiber 返回逆；`sidebarRight`/`sidebarRightTabs` 已 inject 却又判空 (`:1004-1006`)。`watchAndPrompt` 轮询 `fetch(BIND_STATE_PATH)` 属运行期反应。客户端可到第 2 层；style 收进 `ctx.effect` 后第 3 层也无明显障碍。

**最高层**：不在模型内 (宿主端)。`userQuestions.ask` 猴补丁且不还原 (S3/R1 ✗)，加上改写 profile `cordis.patch.yml` 的编排者行为；去掉猴补丁后，宿主端是第 1 层。
**升级路径**：(1) 删掉 `userQuestions.ask` 补丁，改成像审批通道一样挂 `user-questions/request` 中间件 (dsh-onebot-qq 就是这么做的)，S3/R1/C3 的 ✗ 去掉，到第 1 层；(2) 把 `tools`/`llm`/`attachments`/`userQuestions`/`agentPresets`/`sessionPersistence` 改为可选 inject，或用 `ctx.inject([...], …)` 子 fiber 承载工具注册；IdleEvictor 移进生命周期 effect；每会话 agent 用 `ctx.effect` 承载，可到第 2 层 (凭据写 patch 文件仍标为编排者义务)；(3) 第 3 层还需把"按服务存在与否注册"全部改成 `ctx.inject` 子 fiber，并去掉 `approval/request` 的 `prepend` 顺序依赖。

**EDSL 改写** (edsl/PROTOTYPE.md 10.47)：宿主半侧按升级路径 (1)(2) 改写，不改原插件：问答由替换 `userQuestions.ask` 改为 `user-questions/request` 的应答者 (原插件的 `qqRoutedAsk` 打在替身上，S3/C3)，tools、llm、attachments、userQuestions 与调用期读的服务都经 inject 交给子 fiber (S1/C2)；没有凭据时不跑扫码绑定。审批的 `prepend` (R3) 照原样。S3 与 C2 在真实宿主上复现：启动时 user-questions 还没激活，问答通道不装；第二次重载后补丁指向已 dispose 的会话管理器 (checker/FINDINGS.md)。
