# @linxin666/dsh-agents 0.4.23

上一轮审计的是 0.4.22。宿主 `src/index.ts`、`src/host/services.ts`、`src/host/ledger.ts` 与 0.4.22 逐字相同，宿主行号沿用并重新核对。变化：(1) 客户端新增 `src/client/session-activity.tsx`，把小队运行状态报给可选的 `sessionActivities` 服务并登记会话面板的活动图标；两个服务都经 `ctx.inject` 子 fiber 取用，撤销函数随 `ctx.effect` 登记 (`src/client/index.ts:142-148` ✔，`src/client/session-activity.tsx:236-301` ✔)。(2) 宿主路由全部加 `auth: 'anonymous'` (`src/host/routes.ts:263` ✔)，这是鉴权问题，不影响生命周期检查。(3) 宿主工具加 `environment: 'independent'`；模型目录改调 `models/catalog`；`visibleToolText` 在 PTC 注册表下回退查未限定作用域的工具表 (`src/tool-surface.ts`)。都不改判定。客户端 C4 新出现一个 △，见下。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码随包，`src/index.ts`)；`inject = ['systemPrompt', 'typertGateway', 'webServer']` (`src/index.ts:35` ✔)；无 provide。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale']` (`src/client/index.ts:40` ✔)。自带 patch 插入行 `dsh-agents` (`cordis.patch.yml:6-8` ✔)；dsh-web-all 另以 `web-ui-agents` 行挂同一个包。**不用** `mountOnce` (源码与 bundle 中都没有)，也没有遥测心跳。
- 一句话功能：智能体小队。账本记录成员定义，以真实 DSH 会话启动小队；提供 `/dsh-agents/api/*` 路由、成员简报提示段、`team:squad` 上下文、`squads_*`/`squad_member_*` 工具，为小队 Lead 打开原生 Team 模式；客户端新增会话活动胶囊。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 经 `readService` (`ctx.get` 包装，`src/host/services.ts:26-33` ✔) 软读 6 个未注入服务：`workspaceRegistry` (`src/index.ts:143` ✔)、`commands` (`:152` ✔)、`llm` (`:166` ✔)、`agents` (`:175` ✔)、`tools` (`:194` ✔)、`agentTeams` (`:229` ✔)。都有缺省分支，可改为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无 `internal/*`、无猴补丁、无 `ctx.plugin`、无 globalThis 跨实例状态。`agentTeams.setEnabled` 是普通服务调用。 |
| B | L1 | ✓ | apply 同步有界；账本延迟到首次读 `service.state` 才打开 (`src/index.ts:350` ✔)。 |
| B | L2 | ✓ | 只 inject 3 个宿主服务，无 provide/spawn。 |
| E | R1 | ✓ | 路由、简报段、`team:squad` 上下文在同一个 `ctx.effect` 里注册，中途抛错时回滚已注册的部分 (`src/index.ts:343-380` ✔)；`agent/created` 监听、工具注册各有 effect (`:386-412` ✔)。 |
| E | R2 | △ | 公告段 `plugin:agents` 由 `loader/volatile-update` 触发的 `sync()` 增删 (`:416-439` ✔)；disposer 存在闭包里，由工具 effect 的撤销收尾 (`:408-410` ✔)，挂在根 fiber 而不是子 fiber。 |
| K | R3 | △ | 路由前缀 `/dsh-agents/api` (`src/protocol.ts:21` ✔)、段名带前缀。工具名 `squads_list` … `squads_run_squad` (`src/host/agent-tools.ts:47-56` ✔，旧轮引的 `:184-390` 是各工具定义，本版已移位) 不带包前缀；上下文名 `team:squad` 占用 `team:` 命名空间 (`src/index.ts:101` ✔)。`dsh-agents` 行与 `web-ui-agents` 行同时生效时两个实例注册同样的路由与工具，账本锁只让第二个实例的路由答 `ledger-owned`。 |
| E | R4 | △ | 持久：`$DSH_HOME/<dsh-agents>/ledger.json` 与 pid 锁文件 `ledger.json.lock` (`src/host/ledger.ts:36,39` ✔，加锁 `:264-266` ✔)，`dispose()` 释放锁 (`:313` ✔)。有意持久，需标注。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 工具只在 effect 运行时 `tools` 已经就绪才注册 (`src/index.ts:405-406` ✔)，`readService` 对 `tools` 默认 `requireActive = true` (`:194` ✔)；`tools` 晚到就永远没有工具，结果依赖激活顺序。 |
| V | C3 | △ | 公告段增删只取决于 volatile 配置值；账本写入属外部状态。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 软读 `webUiSettings`、`configForms` (`src/client/index.ts:77-84,98,102` ✔) 与家族组服务 (`src/client/plugin-card-seat.ts:111-121` ✔)。`uiWorkspace`、`sessions` (`src/client/session-faces.ts:145,151` ✔) 与新增的 `sessions`、`sessionActivities` (`src/client/session-activity.tsx:237,251` ✔) 都走 `ctx.inject` 子 fiber，是对的。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无猴补丁、无全局写入、无遥测。 |
| B | L1 | ✓ | apply 同步登记。 |
| B | L2 | ✓ | 只 inject `slots`、`locale`，可选服务都经子 fiber。 |
| E | R1 | ✓ | 词典、面板、活动源、设置卡片各有 `ctx.effect` (`src/client/index.ts:136,142,145,164` ✔)。`registerAgentsSessionActivity` 在 effect 外先执行、随即把撤销函数交给 `ctx.effect` (`:144-145` ✔)；中途抛错时已建的 `ctx.inject` 子 fiber 仍挂在根 fiber 下，会随之撤销。 |
| E | R2 | △ | 设置卡片在 `slots/changed` 时在两个座位之间迁移，先撤后注册 (`src/client/plugin-card-seat.ts:169,196` ✔)，运行期在根 fiber 上反复登记。 |
| K | R3 | △ | 侧栏面板 id `agents` (`src/client/panel.tsx:33` ✔) 是通用名；新的活动源 id `dsh-agents` (`src/client/session-activity.tsx:17` ✔) 带前缀。 |
| E | R4 | ✓ | 无持久状态。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 设置表单走家族 binder 还是 `configForms`，在 apply 时按 `webUiSettings` 是否已在决定，只决定一次 (`src/client/index.ts:97-106` ✔，调用 `:155` ✔)。 |
| V | C3 | ✓ | 只有按句柄撤销的槽位与活动源登记。 |
| D | C4 | △ | 新增：活动模块的撤销函数直接 `dispose` 自己用 `ctx.inject` 建的两个子 fiber (`src/client/session-activity.tsx:243,289` ✔)。只在根 effect 撤销时发生，与根 fiber 撤销时子 fiber 的自然撤销重合，结果相同；但写法上是插件发出的 `O-Dispose`，需标注。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M △ B ✓ E △ K △ T ✓ D ✗ V △。极大点：**活性 + 恢复**。
- 客户端：M △ B ✓ E △ K △ T ✓ D ✗ V ✓。极大点：**活性 + 恢复**。
- 两侧合流都只卡在 C2 (宿主是 `tools` 是否先到，客户端是设置组是否先到)。
- 旧轮最高层："宿主 2，客户端 2"。本轮点相同 (旧的第 2 层即本格的活性 + 恢复)；0.4.23 的新代码 (会话活动) 写法规整，只多出客户端 C4 的一个 △。

## 第一轮审计（按四档的链）：@linxin666/dsh-agents 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码随包，`src/index.ts`，与 bundle 对应，如 `lib/index.js:2859` inject、`:3127` 工具 effect)；`inject = ['systemPrompt', 'typertGateway', 'webServer']` (`src/index.ts:35` ✔)；无 provide。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale']` (`src/client/index.ts:39` ✔)。自带 patch 插入行 `dsh-agents` (`cordis.patch.yml:6-8` ✔)；dsh-web-all 另以 `web-ui-agents` 行挂同一个包。**不用** `mountOnce`。
- 一句话功能：智能体小队。账本记录成员定义 (预设、权限、模型、简报)，以真实 DSH 会话启动小队；提供 `/dsh-agents/api/*` 路由、成员简报提示段、`team:squad` 上下文、`squads_*`/`squad_member_*` 工具，并为小队 Lead 打开原生 Team 模式。

### 宿主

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

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 软读 `webUiSettings`、`configForms` (`src/client/index.ts:76-104` ✔) 及家族组服务 (`src/client/plugin-card-seat.ts:111-121` ✔)；`uiWorkspace`、`sessions` 正确地走 `ctx.inject` 子 fiber (`src/client/session-faces.ts:142-157` ✔)。 |
| 0 | S3 | ✓ | 无猴补丁或全局写入。 |
| 2 | R2 | △ | 设置卡片在 `slots/changed` 时在两个座位之间迁移，先撤后注册 (`src/client/plugin-card-seat.ts:139-201` ✔)；是运行期在根 fiber 上反复登记。 |
| 2 | R3 | △ | 侧栏面板 id `agents` (`src/client/panel.tsx:33`) 是通用名。 |
| 3 | C2 | ✗ | 设置表单走家族 binder 还是 `configForms`，在 apply 时按 `webUiSettings` 是否已在决定，只决定一次 (`src/client/index.ts:96-105,147` ✔)。 |

**最高层**：宿主 2，客户端 2。第 3 层都卡在 C2：宿主是工具注册取决于 `tools` 是否先到，客户端是表单绑定取决于设置组是否先到。
**升级路径**：(1) 6 个软读改为可选依赖。工具注册放进 `ctx.inject(['tools'], …)` 子 fiber，表单绑定同样随 `webUiSettings` 出现或消失而重绑，这样 C2 ✓，两侧都可到 3。(2) 工具名加包前缀。(3) 补上 `mountOnce` 同类的去重，或由 loader 拒绝同一个包的第二行。
