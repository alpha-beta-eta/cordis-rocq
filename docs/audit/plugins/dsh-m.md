# dsh-m 0.12.29

上一轮审计的也是 0.12.29（见本文"第一轮审计"一节），本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对，判定不变。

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

## 第一轮审计（按四档的链）：dsh-m 0.12.29

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，而且是**编排者**。宿主入口 `host.js` 转导出 `lib/host.js` 的 `name = 'dshm'`、`inject = ['tools']`、`Config`、`apply` (`lib/host.js:12-14` ✔)；`apply` 里开三个静态子 fiber：`ctx.inject(['settings'])`、`ctx.inject(['webServer'])` (`lib/host.js:91,117` ✔)，以及 `registerTools` 里的 `ctx.inject(['systemPrompt'])` (`lib/tools.js:489` ✔)。无 provide。另有 bin `dshm` (`lib/cli.js`)，是插件之外的独立 CLI，与工具同核，直接改 profile。客户端 `lib/client.js`，`inject = ["slots"]` (`lib/client.js:7231` ✔)，内部再 `ctx.inject(["locale"])`、`ctx.inject(["configForms"])`。
- 一句话功能：自定义清单的插件市场：精选与社区两份目录，搜索/安装/卸载/升级/开关插件，提供 7 个 `dshm_*` agent 工具、`/dshm` 本地 API、市场面板和 `dshm` CLI，必要时重启宿主或自升级。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取：`pluginManager` (`lib/host.js:55` ✔、`lib/tools.js:105` ✔)、`profileContext` (`lib/core/active-profile.js:122` ✔)、`appExit` (`lib/core/restart.js:185-189` ✔)、`connection` (`lib/core/host-api.js:61` ✔)；元层读取 `ctx.loader` (`lib/core/settings-compat.js:66` ✔，以及经模块级 `boundHost` 的 `loader.entries()`，`lib/core/live-plugin.js:32-36` ✔、`lib/core/market.js:63-67`)。前四个可改为可选依赖；`ctx.loader` 是元层读取。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ (编排者) | (1) **改别的插件的 loader 条目**：`setLivePluginDisabled` 遍历 `loader.entries()` 对目标包的条目 `entry.update({ disabled }, false, true)` (`lib/core/live-plugin.js:28-49` ✔)，开关降级路径先写 profile 的 `cordis.patch.yml` 再翻转活体条目 (`lib/core/toggle.js:208,211` ✔)；(2) **装卸插件**：`dsh plugin --profile <p> add/remove …` 子进程 (`lib/core/dsh-cli.js:452,596` ✔)，desktop profile 改调 `pluginManager.installBundle/removeBundle/setBundleEnabled` (`lib/core/profile-ops.js:361,487`、`lib/core/toggle.js:151`)；直接写 profile 的 `pnpm-workspace.yaml` 放行构建脚本 (`lib/core/dsh-cli.js:365-379` ✔)；(3) **自升级**：`selfUpgrade` 对本包跑安装事务 (`lib/core/market-mutation.js:773-790` ✔，经 `/dshm` 路由触发，`lib/core/host-api.js:435` ✔)；(4) **重启宿主**：`appExit(…)` 或 systemd 临时单元，否则起 detached `node -e` 助手后 SIGTERM 自己进程 (`lib/core/restart.js:328,337-347,378` ✔)，由工具 `dshm_restart` 与路由触发 (`lib/tools.js:461-487` ✔)。未见 `internal/*` 钩子，未见猴补丁。与 dshmarket 同类，但少了 `internal/plugin` 与热挂载。 |
| 1 | L1 | ✓ | `apply` 同步、有界；registry 拉取由 `attachStore` 触发的 `startBootstrap()` 异步进行 (`lib/core/registry-controller.js:237-245` ✔)，属反应。 |
| 1 | L2 | ✓ | 只 inject 宿主服务 (`tools`、`settings`、`webServer`、`systemPrompt`、`pluginManager`)，无 provide，无环。 |
| 2 | R1 | ✗ | `/dshm` 路由在 `webServer` 注入回调里 `server.register({...})`，**返回的 disposer 被丢弃**，回调也不返回它 (`lib/host.js:132-139` ✔)；dsh 的 `webServer.register` 只返回裸 disposer、重名即抛 (`D:\deepseek-harness\packages\host\webserver\src\index.ts:520-527` ✔)，于是卸载后路由仍在，`webServer` 重挂或插件重载时抛 duplicate。另：`bindLoaderHost(ctx)` 把 ctx 存进模块级变量 (`lib/core/live-plugin.js:5-8` ✔，`lib/host.js:35` ✔)、`serviceCtx = c` (`lib/host.js:119` ✔) 都不在撤销时清除。工具与提示段经宿主自动收集 ✓ (`lib/tools.js:10,491`)。 |
| 2 | R2 | ✗ | `ensureService` 每次调用都在根 ctx 上新开 `ctx.inject(['pluginManager'], …)` 子 fiber，disposer 丢弃 (`lib/host.js:62-84` ✔)，由工具/路由在运行期反复触发，子 fiber 只增不减。工具/路由处理器里的装卸子进程、patch 写入、`entry.update`、重启与自升级都不归任何 fiber，也不可能由 fiber 撤销。 |
| 2 | R3 | △ | 登记名都带前缀：工具 `dshm_*` 7 个、路由 `/dshm`、提示段 `tool:dshm` (`lib/core/session-gate.js:1` ✔)、settings 命名空间按自己的 loader 条目 id。但 `entry.update({ disabled })` 与 profile patch 改写直接读写别的插件的条目，与宿主 patch overlay、dshmarket 等同类插件互相覆盖。 |
| 2 | R4 | △ | 持久状态 (保证不覆盖)：profile `cordis.patch.yml`、`package.json` bundles、`pnpm-workspace.yaml`，registry/社区目录/统计缓存，`dshm/` 下的外部操作 journal 与重启状态，`$TMP/dshm-restart-*.log`。外发网络：registry 清单、npm、GitHub。进程级：SIGTERM 自己或 `appExit`。未见 `globalThis` 槽。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | △ | 启动登记集合固定 (7 个工具恒登记，开关只在 `when` 谓词里，`lib/tools.js:8-11` ✔)。但 `resolveActiveProfile` 在 apply 时一次性读 `profileContext` 决定 web/desktop 与 profile 目录 (`lib/host.js:38` ✔)，`ownEntryId` 读 loader 条目决定 settings 命名空间 (`lib/core/settings-compat.js:65-85` ✔)：取决于 launcher 是否先提供 `profileContext`，属时机依赖，但只影响运行期分支。 |
| 3 | C3 | △ | 启动期所用服务 (工具、提示段、settings) 的逆与状态无关；运行期的 `entry.update`、patch 改写、settings 回滚写都是状态相关的逆 (编排者部分，见 S3)。 |
| 3 | C4 | ✓ | 不直接 dispose 启动时开的子 fiber。 |
| 3 | C5 | ✓ | 启动期不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用 `slots`，`locale`/`configForms` 走 `ctx.inject`。 |
| 0 | S3 | ✓ | 未见猴补丁或元层访问；`dshmSlotsRef` 模块级引用 `slots` 用于读 `sidebar.workspaces` 条目 (`lib/client.js:7032-7039,7235` ✔)，只读。 |
| 2 | R1 | △ | 样式、locale、slot 登记都在 effect / `slots.inject` 中 (`lib/client.js:7236-7272` ✔)。但 `configForms` 注入回调里用**外层** `ctx.effect` 而不是 `c.effect` 登记 store 与设置卡座位 (`lib/client.js:1940-1948` ✔)：`configForms` 离开再回来时，旧效应留在根 fiber 上、新效应再挂一份。 |
| 2 | R3 | △ | slot key `dshm-market`、`dshm_search`、`dshm_list` 带前缀；`safeRegister` 遇到撞名吞错让位、返回空 disposer (`lib/client.js:7106-7115` ✔)，谁拿到座位取决于激活顺序。 |

**最高层**：不在模型内 (作为组件，编排者)。决定性证据是 S3：改别的插件的 loader 条目 (`entry.update({ disabled })`)、经 `dsh plugin`/pnpm/`pluginManager` 装卸插件、自升级、SIGTERM 重启宿主。即使只看组件部分，R1 (`/dshm` 路由 disposer 丢弃) 与 R2 (运行期累积的 `pluginManager` inject 子 fiber) 也是 ✗，组件部分最高到第 1 层。客户端可到第 1 层 (R1 △ 修正后可到 2)。
**升级路径**：(1) `server.register` 的返回值交给 `c.effect` 或从回调返回 → R1 修好；(2) `ensureService` 改为启动时一个固定的 `ctx.inject(['pluginManager'])` 子 fiber 里取服务，或把 `pluginManager` 声明为可选依赖 → R2 的累积消失；(3) 模块级 `boundHost`/`serviceCtx` 放进 effect 并在撤销时清空。做完后市场浏览/搜索/工具/路由这一"组件"可到第 2 层。装卸、开关、自升级、重启应收进显式的编排者模块，按编排者义务 (`O-Insert`/`O-Dispose`) 审查；开关已优先委派官方 `pluginManager`，降级路径的直接 `entry.update` 可改为经宿主 `hmr`/`pluginManager` 原语。客户端把 `configForms` 回调中的 `ctx.effect` 改为 `c.effect`。

- 真实宿主补记 (2026-12-06, `checker/real/run-newround.sh residue`)：停用后 `/dshm` 仍登记、旧处理器照常应答；再启用后路由子 fiber FAILED (`webserver: duplicate exact route "/dshm"`)。见 checker/FINDINGS.md "第三轮审计在真实宿主上的复现"。
