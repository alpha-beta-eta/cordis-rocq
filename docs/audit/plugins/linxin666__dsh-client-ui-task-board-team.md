# @linxin666/dsh-client-ui-task-board-team 0.4.23

上一轮审计的是 0.4.22。0.4.22 → 0.4.23 只有两处改动，都不影响任何检查项：`team_comment` 工具描述多了一个字段 `environment: 'independent'` (`src/host/tools.ts:40` ✔，`lib/index.js:2238`)；客户端源码里 slots 的类型导入路径改为 `@deepseek-ai/dsh-client-ui-slots/client` (仅类型)。`lib/client.js` 与 `cordis.patch.yml` 字节相同；`lib/index.js` 自 2238 行起行号整体后移 1 行。以下行号都在 0.4.23 重新打开核对，核对过的标 ✔。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码 `src/` 随包发布)，**不导出 inject**；`apply = mountOnce(MOUNTED_KEY, applyImpl)`，用的是**本包自带的另一版 `mountOnce`**，不是家族共用的名册加等待队列版 (`src/index.ts:51,244-256,271` ✔，`lib/index.js:2666,2757-2770,2783` ✔)；运行期按设置建 `ctx.inject(['taskBoard'])` (`src/index.ts:376` ✔)；无 provide。客户端 `lib/client.js` **不导出 inject**，`slots`/`locale`/`configForms`/`webUiSettings` 全部经 `optionalService` 探测 (`lib/client.js:1315,1427-1428,1441` ✔)。patch 插入行 `ui-task-board-team` (`cordis.patch.yml:12-14` ✔)，聚合包里另以 `web-ui-task-board-team` 挂同一个包。
- 一句话功能：任务看板的团队扩展：经 WebSocket 连团队 hub，把 hub 上被认领的卡片镜像进本地看板并替 hub 发起运行，把本地 agent 的提问转给团队成员回答，注册工具 `team_comment`。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | `taskBoard` 在注入子 fiber 内读取；`systemPrompt`、`tools` 经 `resolveOptional` 软读 (`src/index.ts:200,217,351` ✔)；`requestRun` 在根 ctx 上取看板的动作接口 (`:324-328` ✔)。都可标为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | **`globalThis` 跨实例标志且永不清除**：`globalThis[Symbol.for('dsh-task-board-team:mounted')] = true` (`src/index.ts:51,246-248` ✔)，只在 `apply` 同步抛错时复位 (`:252` ✔)，fiber 撤销时**不复位**。同进程内卸载后再挂载 (停用再启用、热重载、profile 重载) 时 `apply` 直接返回，插件静默失效。比家族的 `mountOnce` 更糟：后者至少在持有者撤销时释放名字并重放排队的挂载。 |
| B | L1 | ✓ | `apply` 同步，有界。 |
| B | L2 | ✓ | 只等 `taskBoard`，无环。 |
| E | R1 | △ | 总 effect 撤销 provider 注入与提示段 (`src/index.ts:438-446` ✔)；`user-questions/request` 瀑布监听经 `ctx.on` 登记在本 fiber 上 (`:436` ✔，`src/host/waterfall.ts:45-50` ✔)。但 provider 注入与提示段在异步 `sync()` 链中建立 (`:342-358,376,428` ✔)，结果晚于登记落地。 |
| E | R2 | △ | `loader/volatile-update`、`credentials/reference-updated` 时运行期撤销并重建注入子 fiber (`:431-432` ✔，`teardownProvider` 在 `:334-339` ✔)，手工簿记；hub 的 WebSocket 由扩展内服务持有 (`:321` ✔)，随扩展撤销关闭；计时器为进程级 `setInterval` (`src/core/timers.ts:27` ✔)。 |
| K | R3 | △ | 工具名 `team_comment` (`src/index.ts:45` ✔) **不带前缀**；`user-questions/request` 以 `{ prepend: true }` 插到瀑布最前 (`src/host/waterfall.ts:50` ✔)，与其他也 prepend 的提问处理器 (如 dsh-remote-bridge) 相遇时谁先接手取决于激活顺序。扩展 id `task-board-team` (`src/core/identity.ts:19` ✔)、提示段 `plugin:task-board-team` (`src/index.ts:355` ✔) 带前缀。 |
| E | R4 | △ | 外部：hub 侧的认领、评论与问答；由 hub 认领**远程触发**本机看板运行 (`seat.apply('team-run-…', { kind: 'run' }, 'team-hub')`，`src/index.ts:327` ✔)。持久：读 `$DSH_HOME/<agents>/…` 的 agent 账本 (`src/host/bindings.ts:105-107` ✔)。进程级：上述永不清除的 `globalThis` 标志。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 提示段只在 `sync()` 当时 `systemPrompt` 与 `tools` 都在场时登记 (`src/index.ts:351-358` ✔，`resolveAnnouncement` 在 `tools` 缺席时返回 undefined，`:216-224` ✔)，之后不因它们出现而补登；挂载与否取决于进程内是否有过先前实例 (S3)。 |
| V | C3 | ✓ | 逆为 disposer。 |
| D | C4 | △ | 运行期重配置时自己 `dispose()` provider 注入子 fiber 再重建 (`:338` ✔)；不是启动时 spawn 的子 fiber 被直接撤销，但同属插件自撤子 fiber。 |
| D | C5 | △ | `user-questions/request` 是有序瀑布，运行期结果取决于监听者次序 (见 R3)；启动期不读。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 不声明任何 inject，`slots`/`locale`/`configForms`/`webUiSettings` 均为探测 (`lib/client.js:1315,1427-1428,1441` ✔)；`taskBoard` 软读 (`:102` ✔)，另有 `ctx.inject` 子 fiber。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 只往看板客户端声明的子槽登记。 |
| B | L1 | ✓ | 同步登记，有界。 |
| B | L2 | ✓ | 无 provide，无环。 |
| E | R1 | ✓ | 登记在 `ctx.effect` 内 (`:1461` ✔)。 |
| E | R2 | ✓ | 无运行期自起资源。 |
| K | R3 | ✓ | 登记名带 `task-board-team` 前缀。 |
| E | R4 | ✓ | 无持久状态。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动时 `slots` 不在则整个客户端什么也不装且之后不补 (`:1315-1316` ✔)；`locale`、设置表单同理 (`:1427-1428,1441` ✔)。 |
| V | C3 | ✓ | 逆为 disposer。 |
| D | C4 | ✓ | 不撤自己的子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E △ K △ T ✓ D ✗ V ✓。S3 ✗，**不在模型内**。
- 客户端：M △ B ✓ E ✓ K ✓ T ✓ D ✗ V ✓。极大点：**活性 + 恢复**；合流卡在 C2。
- 与旧审计比：旧最高层 "宿主 不在模型内 (S3：永不清除的 `globalThis` 挂载标志，同时是一个真实的重载缺陷)；客户端 2"。本轮相同，客户端在格里写成活性 + 恢复；0.4.23 没有修这个重载缺陷。
- 真实宿主补记 (旧轮 2026-12-06, dsh 0.2.3-alpha.4，对 0.4.22)：停用再启用后 fiber 仍 ACTIVE，但工具 `team_comment` 与 `user-questions/request` 上的处理器都不在。0.4.23 的 `mountOnce` 代码与 0.4.22 相同，预期仍复现，未重跑。

## 第一轮审计（按四档的链）：@linxin666/dsh-client-ui-task-board-team 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码 `src/` 随包发布)，**不导出 inject**；`apply = mountOnce(MOUNTED_KEY, applyImpl)`，用的是**本包自带的另一版 `mountOnce`** (`src/index.ts:51,244-256,271` ✔，`lib/index.js:2665,2759-2764,2782` ✔)；运行期按设置建 `ctx.inject(['taskBoard'])` (`:376` ✔)；无 provide。客户端 `lib/client.js` **不导出 inject**，`slots`/`locale`/`configForms`/`webUiSettings` 全部经 `optionalService` 探测 (`lib/client.js:1315,1427-1428,1441` ✔)。
- 一句话功能：任务看板的团队扩展：经 WebSocket 连团队 hub，把 hub 上被认领的卡片镜像进本地看板并替 hub 发起运行，把本地 agent 的提问转给团队成员回答，注册工具 `team_comment`。

宿主端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | `taskBoard` 在注入子 fiber 内读取；`systemPrompt`、`tools` 为未注入读取 (`src/index.ts:351` ✔，`resolveAnnouncement` 约 `:217`)；`requestRun` 在根 ctx 上取 `taskBoard` 的动作接口 (`:324-328`)。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | **`globalThis` 跨实例标志且永不清除**：`globalThis[Symbol.for('dsh-task-board-team:mounted')] = true` (`src/index.ts:246-248` ✔)，只在 `apply` 同步抛错时复位 (`:252` ✔)，fiber 撤销时**不复位**。同进程内卸载后再挂载 (停用再启用、热重载、profile 重载) 时 `apply` 直接返回，插件静默失效。 |
| 1 | L1 | ✓ | `apply` 同步。 |
| 1 | L2 | ✓ | 只等 `taskBoard`，无环。 |
| 2 | R1 | △ | 总 effect 撤销 provider 注入与提示段 (`:438-446` ✔)；`user-questions/request` 瀑布监听经 `ctx.on` 登记在本 fiber 上 (`:436` ✔，`src/host/waterfall.ts:45-50` ✔)。provider 注入与提示段在异步 `sync()` 中建立 (`:355,376` ✔)。 |
| 2 | R2 | △ | `volatile-update`/`credentials/reference-updated` 时运行期撤销并重建注入子 fiber (`:431-432` ✔)，手工簿记；hub 的 WebSocket 由扩展内服务持有 (`:321` ✔，`src/host/channel.ts:62`)，随扩展撤销关闭；计时器为进程级 (`src/core/timers.ts:27`)。 |
| 2 | R3 | △ | 工具名 `team_comment` (`src/index.ts:45` ✔) **不带前缀**，与其他"团队"类插件易撞；`user-questions/request` 以 `{ prepend: true }` 插到瀑布最前 (`src/host/waterfall.ts:50` ✔)，与其他也 prepend 的提问处理器相遇时谁先接手取决于激活顺序。扩展 id `task-board-team` (`src/core/identity.ts:19` ✔)、提示段 `plugin:task-board-team` 带前缀。 |
| 2 | R4 | △ | 外部：hub 侧的认领、评论与问答；由 hub 认领**远程触发**本机看板运行 (`seat.apply('team-run-…', { kind: 'run' }, 'team-hub')`，`:324-328` ✔)。持久：读 `$DSH_HOME/<agents>/…` 的 agent 账本 (`src/host/bindings.ts:105-107` ✔)；经 settings 写回自己的配置。进程级：上述永不清除的 `globalThis` 标志。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 提示段只在 `sync()` 当时 `systemPrompt` 与 `tools` 在场时登记 (`:351-358`)；挂载与否取决于进程内是否有过先前实例 (S3)。 |
| 3 | C3 | ✓ | 逆为 disposer。 |
| 3 | C4 | △ | 运行期重配置时自己 `dispose()` provider 注入子 fiber 再重建。 |
| 3 | C5 | △ | `user-questions/request` 是有序瀑布，运行期结果取决于监听者次序 (见 R3)；启动期不读。 |

客户端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 不声明任何 inject，`slots`/`locale`/`configForms`/`webUiSettings`/`taskBoard` 均为探测 (`lib/client.js:102,1315,1427-1441` ✔)；`taskBoard` 另有 `ctx.inject` 子 fiber。 |
| 0 | S3 | ✓ | 只往看板客户端声明的子槽登记。 |
| 2 | R1 | ✓ | 登记在 `ctx.effect` 内 (`:1461` ✔)。 |
| 3 | C2 | ✗ | 启动时 `slots` 不在则整个客户端什么也不装且之后不补 (`:1315-1316` ✔)；`locale`、设置表单同理。 |

**最高层**：宿主 不在模型内 (S3：永不清除的 `globalThis` 挂载标志，同时是一个真实的重载缺陷)；客户端 2。
**升级路径**：删自带 `mountOnce` → 第 0 层，可到第 2 层；工具改名 `task_board_team_comment`；`systemPrompt`/`tools` 声明为可选依赖并把提示段放进注入子 fiber → C2 ✓，可望第 3 层 (提问瀑布的次序依赖需标注)。客户端补上 `inject = ["slots","locale","configForms"]`。

- 真实宿主补记 (2026-12-06, dsh 0.2.3-alpha.4, `checker/real/run-newround.sh team`)：停用再启用后 fiber 仍 ACTIVE，但工具 `team_comment` 与 `user-questions/request` 上的处理器都不在；重启看板也不回来。见 checker/FINDINGS.md "第三轮审计在真实宿主上的复现"。
