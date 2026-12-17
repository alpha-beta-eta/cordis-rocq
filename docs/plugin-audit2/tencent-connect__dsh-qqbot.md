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
