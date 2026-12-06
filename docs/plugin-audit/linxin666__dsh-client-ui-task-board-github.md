# @linxin666/dsh-client-ui-task-board-github 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码 `src/` 随包发布)，**不导出 inject**；`apply = mountOnce(PACKAGE_NAME, applyImpl)` (`src/index.ts:407` ✔)；运行期按设置建 `ctx.inject(['taskBoard'])` 子 fiber (`:537` ✔) 与启动时的 `ctx.inject(['webServer'])` (`:594` ✔)；无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","configForms"]` (`lib/client.js:3569-3573` ✔)。依赖 @linxin666/dsh-client-ui-task-board 的 `taskBoard`。
- 一句话功能：任务看板的 GitHub 扩展：按设置的仓库列表轮询 issue/PR、映射成看板卡片，注册 `task_board_github_*` 工具 (建 PR、评论、关 issue 等) 与 `/api/task-board-github/*` 设置路由。

宿主端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `tools`、`llm`、`systemPrompt` (`src/index.ts:340,359,400` ✔)、`credentials` (`src/host/credentials.ts:47` ✔)、`settings` (`src/host/configuration.ts:53` ✔)、`workspaceRegistry` (`src/host/workspace-registry.ts:29` ✔)。均可标为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | `mountOnce` 在 `globalThis` 上跨实例去重并排队 (`src/mount-once.ts:77-142` ✔，机制见 dsh-client-ui-web-ui-settings)。此外无元层钩子、无猴补丁。 |
| 1 | L1 | ✓ | `apply` 同步，`sync()` 进 promise 链。 |
| 1 | L2 | ✓ | 只等 `taskBoard`/`webServer`，无环。 |
| 2 | R1 | △ | 设置路由在 `scope.effect` 内 (`:594-604` ✔)；总 effect 的 disposer 撤销 provider 注入、路由注入与提示段 (`:605-617` ✔)。但 provider 的 `ctx.inject(['taskBoard'])` 在 `sync()` 中 `await resolveGitHubToken(...)` **之后**才建 (`:522,537` ✔)，靠 `disposed` 标志防迟到；提示段同在异步 `sync()` 里登记 (`:497` ✔)。 |
| 2 | R2 | △ | `volatile-update` 与 `credentials/reference-updated` 触发运行期 `teardownProvider()` + 重建注入子 fiber (`:586-589` ✔)，以 `injection.dispose()` 手工管理，可从 effect 达到。轮询计时器由 `GitHubSyncService` 持有 (`src/host/service.ts:270`)，随扩展撤销停止。探测系统代理时 `execFileSync` (有超时，`src/host/proxy.ts:302-309` ✔)。工具经 `host.registerTool` 交给看板代为登记 (`src/host/extension.ts:168` ✔)，效应落在看板的 fiber 上，扩展 disposer 收回。 |
| 2 | R3 | △ | 工具 `task_board_github_*` 九个 (`src/index.ts:56-66` ✔)、路由前缀 `/api/task-board-github` (`src/core/setup.ts:29` ✔)、提示段 `plugin:task-board-github` 带前缀；向看板登记的扩展 id 是通用词 `github` (`src/core/types.ts:20` ✔)，同 id 第二个扩展会被看板静默忽略。 |
| 2 | R4 | △ | 外部：对 GitHub 建 PR、评论、关 issue (有意、不可撤销)。持久：经 `settings.mutate` 写回自己的仓库列表与代理设置 (`src/host/configuration.ts:101,124` ✔)，以及看板账本中扩展发布的摘要。进程级：`globalThis` 挂载表。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 提示段只在 `sync()` 当时 `systemPrompt` 在场时登记，之后不重试 (`:493-506`)；`mountOnce` 见 S3。 |
| 3 | C3 | ✓ | 逆为 disposer。 |
| 3 | C4 | △ | provider 的注入子 fiber 由自己 `dispose()` 后重建 (`teardownProvider`)，属"直接 dispose 自己 spawn 的子 fiber"，发生在运行期重配置时。 |
| 3 | C5 | ✓ | — |

客户端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get("webUiSettings")` (`lib/client.js:3585` ✔)；`taskBoard` 走 `ctx.inject` (`:3329,3344` ✔)。 |
| 0 | S3 | ✓ | 只往看板客户端声明的子槽 (`task-board.*`) 登记。 |
| 2 | R1 | ✓ | 登记都在 `ctx.effect` 内 (`:3651-3657` ✔)。 |
| 3 | C2 | ✗ | 设置表单绑定方式取决于启动时 `webUiSettings` 在不在 (`:3585`)。 |

**最高层**：宿主 不在模型内 (S3 仅因 `mountOnce`)；客户端 2。
**升级路径**：删 `mountOnce` → 第 0 层，R1/R2 均为 △，可到第 2 层。把 `systemPrompt`、`tools`、`credentials`、`settings` 声明为可选依赖、提示段放进 `ctx.inject(['systemPrompt'])` 子 fiber → C2 ✓，可望第 3 层。扩展 id 改为 `task-board-github`。
