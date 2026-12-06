# @linxin666/dsh-client-ui-task-board-ssh 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码 `src/` 随包发布)，**不导出 inject**；`apply = mountOnce(PACKAGE_NAME, applyImpl)` (`src/index.ts:243` ✔)；子 fiber `ctx.inject(['settings'])` (`:141` ✔) 与运行期按设置建的 `ctx.inject(['taskBoard', 'dshSsh'])` (`:172` ✔)；无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","configForms"]` (`lib/client.js:4314-4318` ✔)。依赖看板的 `taskBoard` 与 @linxin666/dsh-ssh 的 `dshSsh` (`src/core/contract.ts:322` ✔)。
- 一句话功能：任务看板的 SSH 扩展：把钉住远端主机的卡片通过 dsh-ssh 上传提示、在远端以 POSIX 启动脚本起一个无头 agent 会话 (dsh/claude/codex/自定义)，跟踪其日志与状态，注册 `task_board_ssh*` 工具。

宿主端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | `settings`、`taskBoard`、`dshSsh` 都在注入子 fiber 内读取 (`src/index.ts:141-148,172-190` ✔)；`workspaceRegistry` 为未注入读取 (`src/host/workspace-seam.ts:73` ✔)，记为可选依赖即可，不影响整体判定。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | `mountOnce` 在 `globalThis` 上跨实例去重并排队 (`src/mount-once.ts:77-142` ✔，机制见 dsh-client-ui-web-ui-settings)。此外无元层钩子、无猴补丁。 |
| 1 | L1 | ✓ | `apply` 同步。 |
| 1 | L2 | ✓ | 只等 `settings`/`taskBoard`/`dshSsh`，无环。 |
| 2 | R1 | △ | 扩展登记在 `scope.effect` 内 (`:173-202`)；总 effect 的 disposer 设 `disposed` 并 `void teardownProvider()` (`:234-241` ✔)。provider 注入在 promise 链中的 `sync()` 里建立，登记晚于 `apply` 返回。 |
| 2 | R2 | △ | `volatile-update` 时运行期起停 provider 注入子 fiber (`:232` ✔)，手工簿记。远端运行由扩展内的引擎跟踪，轮询用进程级计时器 `processTimers` (`:194` ✔，`src/host/timers.ts:29`)，本地 git 操作 `execFile('git', …, { signal })` (`src/host/workspace/local-git.ts:59` ✔)；均随扩展撤销而停止或中止。工具经 `host.registerTool` 交给看板代为登记 (`src/host/extension.ts:284` ✔)。 |
| 2 | R3 | △ | 工具 `task_board_ssh`、`_target`、`_status`、`_follow_up` (`src/host/tools.ts:26` ✔) 带前缀；扩展 id 是通用词 `ssh` (`src/host/extension.ts:38` ✔)。 |
| 2 | R4 | △ | **有意脱离本进程的外部效应**：远端启动脚本用 `setsid nohup sh "$0" __exec …&` 起 agent (`src/core/launcher-script.ts:176-179` ✔)，包描述自称"本地宿主离开后仍存活"；远端状态目录与日志。持久：经 settings 写回的目标/默认值。进程级：`globalThis` 挂载表。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | △ | 登记集合由注入子 fiber 决定；`mountOnce` 见 S3。 |
| 3 | C3 | ✓ | 逆为 disposer。 |
| 3 | C4 | △ | 运行期重配置时自己 `dispose()` provider 注入子 fiber 再重建 (`teardownProvider`)。 |
| 3 | C5 | ✓ | — |

客户端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get("webUiSettings")` (`lib/client.js:4330` ✔)；`taskBoard` 走 `ctx.inject` (`:4049,4064` ✔)。 |
| 0 | S3 | ✓ | 只往看板客户端声明的子槽登记。 |
| 2 | R1 | ✓ | 登记在 `ctx.effect` 内 (`:4399-4405` ✔)。 |
| 3 | C2 | ✗ | 设置表单绑定方式取决于启动时 `webUiSettings` 在不在。 |

**最高层**：宿主 不在模型内 (S3 仅因 `mountOnce`)；客户端 2。
**升级路径**：删 `mountOnce` 后其余各项都没有 ✗，按现写法即可到第 3 层 (R/C 中的 △ 需标注：手工起停子 fiber、进程级计时器、远端脱离进程是有意的外部效应，保证不覆盖)；计时器改用宿主 `timer` 服务、`workspaceRegistry` 声明为可选依赖可再去掉几个 △。扩展 id 改为带前缀。
