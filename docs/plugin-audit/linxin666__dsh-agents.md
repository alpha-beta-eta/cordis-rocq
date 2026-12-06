# @linxin666/dsh-agents 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码随包，`src/index.ts`，与 bundle 对应，如 `lib/index.js:2859` inject、`:3127` 工具 effect)；`inject = ['systemPrompt', 'typertGateway', 'webServer']` (`src/index.ts:35` ✔)；无 provide。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale']` (`src/client/index.ts:39` ✔)。自带 patch 插入行 `dsh-agents` (`cordis.patch.yml:6-8` ✔)；dsh-web-all 另以 `web-ui-agents` 行挂同一个包。**不用** `mountOnce`。
- 一句话功能：智能体小队。账本记录成员定义 (预设、权限、模型、简报)，以真实 DSH 会话启动小队；提供 `/dsh-agents/api/*` 路由、成员简报提示段、`team:squad` 上下文、`squads_*`/`squad_member_*` 工具，并为小队 Lead 打开原生 Team 模式。

## 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 经 `ctx.get` 软读 6 个未注入服务：`workspaceRegistry`、`commands`、`llm`、`agents`、`tools`、`agentTeams` (`src/index.ts:142-233` ✔，读法见 `src/host/services.ts:26-33` ✔)。都有缺省分支，可改为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✓ | 无 `internal/*`、无猴补丁、无 `ctx.plugin`。调用 `agentTeams.setEnabled(agent, true)` 是普通服务调用 (`:328`)。 |
| 1 | L1 | ✓ | apply 同步有界；账本延迟到首次读 `service.state` 才打开 (`src/host/service.ts:111`)。 |
| 1 | L2 | ✓ | 只 inject 3 个宿主服务，无 provide/spawn。 |
| 2 | R1 | ✓ | 路由、简报段、`team:squad` 上下文在同一个 `ctx.effect` 里注册，中途抛错时回滚已注册的部分 (`src/index.ts:343-380` ✔)；`agent/created` 监听、工具注册各有 effect (`:386-412` ✔)。 |
| 2 | R2 | △ | 公告段 `plugin:agents` 在 volatile-update 里增删 (`:416-438` ✔)；disposer 存在闭包里，由工具 effect 的撤销收尾，挂在根 fiber 而不是子 fiber。 |
| 2 | R3 | △ | 路由前缀 `/dsh-agents/api` (`src/protocol.ts:21`)、段名 `dsh-agents:member-brief` 都带前缀。工具名 `squads_list/read/create/update/delete`、`squad_member_*` (`src/host/agent-tools.ts:184-390`) 不带包前缀；上下文名 `team:squad` 占用 `team:` 命名空间 (`src/index.ts:101`)。若 `dsh-agents` 行与 `web-ui-agents` 行同时生效，两个实例会注册同样的路由与工具：本包没有 `mountOnce`，账本锁只能让第二个实例的路由答 `ledger-owned`。 |
| 2 | R4 | △ | 持久：`$DSH_HOME/<dsh-agents>/ledger.json` 及 pid 锁文件 `ledger.json.lock` (`src/host/ledger.ts:39,262-276`)，dispose 时释放锁 (`:312-321`)。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 工具只在 effect 运行时 `ctx.get('tools')` 已经就绪才注册，且 `readService` 对 `tools` 默认 `requireActive = true` (`src/index.ts:194,405-406` ✔)；`tools` 晚到就永远没有工具，结果依赖激活顺序。 |
| 3 | C3 | △ | 公告段由 volatile 配置决定增删，终态只取决于配置值。 |
| 3 | C4 | ✓ | 无子 fiber。 |
| 3 | C5 | ✓ | 不读分发结果。 |

## 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 软读 `webUiSettings`、`configForms` (`src/client/index.ts:76-104` ✔) 及家族组服务 (`src/client/plugin-card-seat.ts:111-121` ✔)；`uiWorkspace`、`sessions` 正确地走 `ctx.inject` 子 fiber (`src/client/session-faces.ts:142-157` ✔)。 |
| 0 | S3 | ✓ | 无猴补丁或全局写入。 |
| 2 | R2 | △ | 设置卡片在 `slots/changed` 时在两个座位之间迁移，先撤后注册 (`src/client/plugin-card-seat.ts:139-201` ✔)；是运行期在根 fiber 上反复登记。 |
| 2 | R3 | △ | 侧栏面板 id `agents` (`src/client/panel.tsx:33`) 是通用名。 |
| 3 | C2 | ✗ | 设置表单走家族 binder 还是 `configForms`，在 apply 时按 `webUiSettings` 是否已在决定，只决定一次 (`src/client/index.ts:96-105,147` ✔)。 |

**最高层**：宿主 2，客户端 2。第 3 层都卡在 C2：宿主是工具注册取决于 `tools` 是否先到，客户端是表单绑定取决于设置组是否先到。
**升级路径**：(1) 6 个软读改为可选依赖。工具注册放进 `ctx.inject(['tools'], …)` 子 fiber，表单绑定同样随 `webUiSettings` 出现或消失而重绑，这样 C2 ✓，两侧都可到 3。(2) 工具名加包前缀。(3) 补上 `mountOnce` 同类的去重，或由 loader 拒绝同一个包的第二行。
