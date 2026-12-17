# dsh-m 0.12.29

上一轮审计的也是 0.12.29 ([plugin-audit/dsh-m.md](../plugin-audit/dsh-m.md))，本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对，判定不变。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，而且是**编排者**。宿主 `lib/host.js`：`name = 'dshm'`、`inject = ['tools']` (`lib/host.js:12-14` ✔)；`apply` 里开 `ctx.inject(['settings'])`、`ctx.inject(['webServer'])` (`:117` ✔) 与 `ctx.inject(['systemPrompt'])` 三个子 fiber。无 provide。另有独立 CLI `dshm`，不评。客户端 `lib/client.js`，`inject = ["slots"]` (`lib/client.js:7231` ✔)。
- 一句话功能：自定义清单的插件市场：搜索/安装/卸载/升级/开关插件，7 个 `dshm_*` agent 工具、`/dshm` 本地 API、市场面板，必要时重启宿主或自升级。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `pluginManager` (`lib/host.js:55` ✔)、`profileContext`、`appExit`、`connection`；元层读取 `ctx.loader` (`lib/core/settings-compat.js:65-70` ✔，经模块级 `boundHost` 的 `loader.entries()`，`lib/core/live-plugin.js:28-36` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | 编排者：(1) **改别的插件的 loader 条目**：`setLivePluginDisabled` 遍历 `loader.entries()` 对目标条目 `entry.update({ disabled }, false, true)` (`lib/core/live-plugin.js:28-49` ✔)；(2) **装卸插件**：`dsh plugin --profile <p> add/remove` 子进程 (`lib/core/dsh-cli.js:452,596` ✔)；(3) **自升级** `selfUpgrade` (`lib/core/market-mutation.js:773-776` ✔)；(4) **重启宿主**：`appExit(…)` (`lib/core/restart.js:328` ✔) 或 detached 助手 (`:337-347` ✔) 后 `SIGTERM` 自己 (`:378` ✔)。无 `internal/*`、无猴补丁。 |
| B | L1 | ✓ | `apply` 同步、有界；registry 拉取异步进行，属反应。 |
| B | L2 | ✓ | 只 inject 宿主服务，无 provide，无环。 |
| E | R1 | ✗ | `/dshm` 路由在 `webServer` 注入回调里 `server.register({...})`，**返回的 disposer 被丢弃**，回调也不返回它 (`lib/host.js:132-140` ✔)；卸载后路由仍在，重挂时 duplicate (旧证据的真实宿主补记已复现)。`bindLoaderHost(ctx)` 存进模块级变量 (`lib/core/live-plugin.js:5-8` ✔，`lib/host.js:35` ✔)、`serviceCtx = c` (`:119` ✔) 撤销时不清。 |
| E | R2 | ✗ | `ensureService` 每次调用都在根 ctx 上新开 `ctx.inject(['pluginManager'], …)` 子 fiber，disposer 丢弃 (`lib/host.js:62-84` ✔)，由工具/路由在运行期反复触发，只增不减；装卸子进程、`entry.update`、重启与自升级不归任何 fiber。 |
| K | R3 | △ | 登记名都带前缀：`dshm_*`、`/dshm`、`tool:dshm`。但 `entry.update` 与 profile patch 改写直接读写别的插件条目，与宿主 overlay、dshmarket 等互相覆盖。 |
| E | R4 | △ | 持久 (保证不覆盖)：profile `cordis.patch.yml`、`package.json`、`pnpm-workspace.yaml`，各类缓存与 journal。进程级：`SIGTERM` 自己或 `appExit`。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | △ | 启动登记集合固定；`resolveActiveProfile` 在 apply 时读一次 `profileContext` (`lib/host.js:38` ✔)，`ownEntryId` 读 loader 条目决定 settings 命名空间 (`lib/core/settings-compat.js:65-70` ✔)：属时机依赖，只影响运行期分支。 |
| V | C3 | △ | 启动期服务的逆与状态无关；运行期 `entry.update`、patch 改写、settings 回滚是状态相关的逆 (编排者部分)。 |
| D | C4 | ✓ | 不直接 dispose 启动子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用 `slots`，`locale`/`configForms` 走 `ctx.inject`。 |
| M | S3 | ✓ | 模块级 `dshmSlotsRef` 只读。 |
| E | R1 | △ | `configForms` 注入回调里用**外层** `ctx.effect` 而非 `c.effect` (`lib/client.js:1940-1948` ✔)：`configForms` 离开再回来时旧效应留在根上、新效应再挂一份。 |
| K | R3 | △ | `safeRegister` 撞名吞错让位、返回空 disposer (`lib/client.js:7106-7115` ✔)。 |

## 结论

- 各原子最差：M ✗、B ✓、E ✗、K △、T ✓、D △、V △。
- 极大点：**不在模型内 (编排者)**。只看组件部分 (浏览/搜索/工具/路由)，E 的 R1、R2 为 ✗，只到活性。客户端检查过的原子 (M ✓、E △、K △) 都没有 ✗，不改变整体结论。
- 与旧审计：旧最高层"不在模型内 (编排者)"，本轮相同。
