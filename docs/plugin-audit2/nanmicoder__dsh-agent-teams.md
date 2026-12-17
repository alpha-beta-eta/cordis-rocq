# @nanmicoder/dsh-agent-teams 0.1.32

上一轮审计的也是 0.1.32，本地没有更新的版本，发布包未变。本轮重新打开了引用行：内容与上一轮一致；补正两处位置：对每个 agent 挂效应的是 `lib/capabilities.js:88` (`agent.ctx.effect`) 与 `:108` (启动时遍历 `ctx.agents.list()`)，`onAgentReady` 在 `lib/harness-compat.js:283-294`。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (tsc 输出)，`name = 'agent-teams'`、`inject = ['tools', 'llm', 'subagents', 'systemPrompt', 'agents']` (`lib/index.js:41-42` ✔)；可选的 `ctx.inject(['commands'])` 子 fiber (`lib/index.js:159` ✔)；`webServer`/`workspaceRegistry` 不注入，靠 `ctx.get` 加 `internal/service` 监听补登记 (`lib/index.js:173-174,455-460` ✔)。无 provide。客户端 `lib/client.js`，`inject = ["uiConversation", "slots", "sessions", "locale", "modelDirectories", "layout"]` (`lib/client.js:5409-5416` ✔)。`scripts/` 下的 doctor 与修复脚本是独立 CLI。
- 一句话功能：多 agent 团队协作：模型当队长，用 `agent_teams_*` 工具建团队、派生可续接的成员子 agent、拆带依赖的任务、互发消息、收集结果，状态存在工作区 `.agent-teams/` 下；Web GUI 有团队活动面板。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取：`webServer`/`httpServer`、`workspaceRegistry`/`workspace` (`lib/index.js:173-174` ✔)、`connection` (`lib/index.js:177` ✔，路由鉴权里惰性读)。可改为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | (1) `internal/service` 元层钩子 (`lib/index.js:455-460` ✔)。(2) 猴补丁 `subagents` 服务实例：`start`/`startContinuable`/`startActivation` 用 `Object.defineProperty` 换成包装 (`lib/harness-compat.js:165-206` ✔)；`manager.deliverToMember` 换成包装 (`:479-507` ✔)；旧宿主路径上换 `followup`、`sendMessage` 与按 `Symbol.for('dsh.subagent.queuePrompt'/'deliverPrompt')` 取到的宿主内部方法 (`:12,15,517-570` ✔)。调用点 `lib/members.js:1066,1176` ✔。(3) 把效应挂到别人的 ctx 上：对每个 agent 调 `agent.ctx.effect(…)` (`lib/capabilities.js:88` ✔，`lib/harness-compat.js:405` ✔)，对成员 agent 还 `agent.ctx.tools.restrict(…)` (`lib/capabilities.js:85-87` ✔)，在成员 `childCtx` 上挂 `agent/pre-step` 与 `systemPrompt.section` (`lib/members.js:555,586-588` ✔)。 |
| B | L1 | ✓ | `apply` 同步有界，启动时遍历 `ctx.agents.list()` 一次 (`lib/capabilities.js:108` ✔)；派生与调度都在事件或工具调用中。 |
| B | L2 | ✓ | 只 inject 宿主服务，无 provide，无环。 |
| E | R1 | ✓ | 工具经 `ctx.tools.register` 由宿主收集 (`lib/tools.js:805` 起 ✔)；提示段 `agent-teams:usage` 同 (`lib/capabilities.js:96-97` ✔)；4 条路由都在 `ctx.effect(() => webServer.register(…))` 里 (`lib/index.js:182,202,258,419` ✔，包装后的 `register` 返回宿主的 disposer，`lib/web-routes.js:130-133` ✔)；命令在 `commandCtx.effect` 里 (`lib/command.js:74-117` ✔)；猴补丁与审计 Worker 都有撤销 effect (`lib/harness-compat.js:168,479,517` ✔，`lib/workspace-audit-service.js:150-163` ✔)。 |
| E | R2 | △ | 路由在 `internal/service` 处理器里运行期补登记，`ctx.effect` 挂在根 fiber 而不是 `webServer` 的生命周期上；`webRegistered` 置真后不再复位，`webServer` 离开再回来后路由不会重登 (`lib/index.js:170-182` ✔)。审计 Worker 惰性创建，随 owner ctx 的 effect 释放 (`lib/workspace-audit-service.js:68-72,150-163` ✔)。成员子 agent 由宿主 `subagents` 持有并持久化，属有意持久。 |
| E | R4 | △ | 持久状态：`<workspace>/.agent-teams/<teamId>/` 的 `team.json`、`inbox/*.jsonl`、归档；成员会话。进程级：对 `subagents` 实例方法的替换 (卸载时有条件还原)。临时资源：审计 `worker_threads` Worker (随 effect 终止)。 |
| K | R3 | △ | 登记名带前缀：工具 `agent_teams_*`、路由 `/plugins/dsh-agent-teams/*`、命令 `agent-teams` 与 `agent-teams-<profile>` (`lib/command.js:4-18` ✔)。成员 ctx 上的提示段用宿主保留名 `deployment:persona-prefix` (`lib/members.js:587` ✔)，与同样登记该段的插件 (上一轮记的 dsh-mnemon) 在同一 agent 上相遇时谁生效取决于次序；对 `subagents` 方法的包装与其他包装者相遇时，还原结果依赖顺序。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 是否登记活动面板路由取决于 `webServer` 与 `workspaceRegistry` 当时是否已出现 (`lib/index.js:170-176` ✔)；`ctx.agents.list()` 的结果取决于哪些 agent 先于本插件创建 (`lib/capabilities.js:108` ✔)。 |
| D | C4 | ✓ | 不直接 dispose 启动子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果；`agent/pre-step` 中间件 (`lib/command.js:120` ✔、`lib/mailbox.js:73` ✔) 在运行期 `await next()` 后判定。 |
| V | C3 | ✗ | 猴补丁的逆是"若当前仍是我的包装则恢复原描述符" (`lib/harness-compat.js:196-203,498-505,555-563` ✔)，与状态相关。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.get("uiWorkspace")` (`lib/client.js:5436` ✔)。 |
| M | S3 | ✓ | 未见猴补丁或元层访问。 |
| E | R1 | △ | `ctx.uiConversation.events.register(agentTeamsCardDefinition)` 的返回值被丢弃 (`lib/client.js:5554` ✔)；样式标签在模块求值时插入 `document.head`，不随 fiber 删除 (`lib/client.js:775,920,3735,4164` ✔)。 |
| K | R3 | ✓ | slot key 都带 `agent-teams` 前缀。 |

客户端不比宿主差。

## 结论

- 各原子最差 (宿主)：M ✗，B ✓，E △，K △，T ✓，D ✗，V ✗。
- 极大点：**不在模型内** (S3 ✗：`internal/service` 钩子、猴补丁 `subagents`、在别的 agent 的 ctx 上挂效应)。不是编排者。
- 与上一轮比：上一轮最高层"不在模型内"，相同。若只修 S3，B、E、K 无 ✗，按格可到"活性 + 恢复"；合流还要去掉 C2、C3 的 ✗。
