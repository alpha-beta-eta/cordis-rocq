# @xmanrui/dsh-im 5.12.0

上一轮审计 5.10.0。之后的变化很小：新增只读的通道目录 RPC `/dsh-im-channels`（`plugin-src/host/channel-list-rpc.mjs`，在 `index.mjs:255-259` ✔ 登记，失败只记日志）；构建期可裁剪通道（`channel-selection.mjs`、`index.mjs:98-105` ✔）；读根 ctx 改走 `rootScope(ctx)`，优先读 `Symbol.for('cordis.root')`（`plugin-src/host/root-scope.mjs:13-32` ✔），用途不变（WeakMap 键、输入归属判断）。判定与旧审计一致。行号引包内源码 `plugin-src/`，bundle `lib/index.js` 未逐行比对。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `lib/index.js`（esbuild bundle，源码在 `plugin-src/host/` 与 `src/channels/`）。`name = 'dsh-im-host'`，`inject = ['connection','credentials','typertGateway']`（`plugin-src/host/index.mjs:36-41` ✔），`ctx.provide('dshIm', …)`（`:149` ✔）。客户端 `lib/client.js`（源 `plugin-src/client/index.js`），effect 内 `ctx.provide('dshImClient', …)`（`plugin-src/client/index.js:705` ✔）。`bin/dsh-im.mjs` 是独立安装 CLI，不属插件。
- 一句话功能：一个插件承载 14 个 IM 通道（飞书、微信、钉钉、企微、QQ、Slack、Telegram、Discord、WhatsApp、iMessage、邮件、Matrix、Office…），每个通道以管理 RPC、生产控制器、连接监督器接到宿主会话 API；另提供投递服务 `dshIm`、文件回传与群历史工具、会话同步、自更新 RPC。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 多数服务经 `ctx.inject([...], cb)` 子 fiber 访问：`sessionController`/`workspaceController`（`index.mjs:175-178` ✔）、`webServer`（`:179` ✔）、`sessions`（`:205` ✔）、`tools`/`systemPrompt`（`:210` ✔）。未注入读取（都 try/降级）：`agents`（`harness-session-coordinator.mjs:12` ✔）、`desktopPnpm`/`desktopPnpmBootstrap`（`update-runtime.mjs:185-186` ✔）、`agentPresets`、`speechToText`；客户端 `uiWorkspace`（`plugin-src/client/index.js:98` ✔）。可改为可选 inject。 |
| M | S2 | ✓ | `dshIm`、`dshImClient` 字面量，带插件前缀。 |
| M | S3 | △ | 无 `internal/*`、无运行期猴补丁。根 ctx 只用作 WeakMap 键与归属判断（`harness-peer.mjs:3-15`、`modern-harness-api.mjs:965`、`session-sync-coordinator.mjs:367` ✔），监听器仍登记在本插件 ctx 上。自更新 RPC 在 profile 里经子进程（`dsh`/`pnpm`）安装新版本本包并要求重启（`update-runtime.mjs:236-244` ✔），用户请求触发，属编排者义务。 |
| B | L1 | ✓ | 启动有界：每个通道先挂管理 RPC，再 `await createProduction()`（`channels/shared/startup.mjs:49-61` ✔），连接监督器不被 await；14 个通道 `Promise.all` 并行（`index.mjs:264-271` ✔）。 |
| B | L2 | ✓ | inject 都是宿主服务；`dshIm` 在等 `sessionController` 子 fiber 之前 provide（`index.mjs:149` 先于 `:175` ✔），无环。 |
| E | R1 | ✓ | 管理 RPC 由宿主登记到调用方 fiber；通道生产控制器 `ctx.effect(() => closeProduction)`，`createProduction` 抛错时立即 `closeProduction()` 回滚（`startup.mjs:61,69` ✔）；会话同步、harness peer、modern API 用 `ctx.on` 加 effect 收尾（`harness-peer.mjs:15` ✔，`modern-harness-api.mjs:292-305` 的 `#disposers` ✔）。 |
| E | R2 | △ | 运行期效应集中在各通道 Runtime/Controller 对象里（每个 bot 一个 runtime），由 `production.close()` 整体关闭，不是每 bot 一个子 fiber。语音转码、iMessage、邮件等是按调用的短命子进程。 |
| K | R3 | △ | 工具名、提示段、管理路由都带前缀（新路由 `/dsh-im-channels` 也是，`channel-list-rpc.mjs:13` ✔）。不受控的相遇：`approval/request` 与 `user-questions/request` 以 `{ global: true, prepend: true }` 抢先拦截（`modern-harness-api.mjs:296-305` ✔），与 @tencent-connect/dsh-qqbot 的同类 prepend 中间件同装时顺序取决于激活顺序。 |
| E | R4 | △ | 持久状态：每通道 `config.json`/`workspaces.json`/`bots/<id>/state.json`、凭据、各设置文档、群历史、自更新的 job/lock/backup 文件。模块级单例跨重载存活（`outboundArtifactRegistry`、以根为键的 WeakMap 等，后者 dispose 时删除）。`process.env` 只读。 |
| T | C1 | ✓ | `dshIm` 在 `apply` 开头无条件 provide；`dshImClient` 在 effect 内无条件 provide。 |
| D | C2 | ✗ | 启动结果依赖环境与子 fiber：(1) 通道"尽力启动"，单个通道失败只记日志、该通道生产控制器不登记，全部失败才整体抛错（`index.mjs:264-274` ✔）；(2) 父 `apply` `await` 子 fiber `ctx.inject(['sessionController','workspaceController'], activate)`（`index.mjs:175-178` ✔），子 fiber 启动失败作为父启动失败重抛。旧审计复核后的结论（`connection` 是必需依赖，`ctx.connection.fetch` 的检查只看形状）仍成立。 |
| V | C3 | ✓ | 启动期服务操作都是按名登记（`ctx.on`、`tools.register`、`fetch.register`、`provide`），逆与状态无关。 |
| D | C4 | ✓ | 不手动 dispose 启动时 spawn 的子 fiber。 |
| D | C5 | △ | 启动期不读分发结果；但 `await hostLanguage?.ready`（`index.mjs:195` ✔）与 `await` 子 fiber 让启动顺序串行依赖异步结果。 |

客户端（`plugin-src/client/index.js`）：样式、词条、slot、服务都在 `ctx.effect` 内登记并返回逆，`dshImClient` 在 effect 内 provide（`:705` ✔）；`uiWorkspace` 未注入读取。客户端不比宿主差。

**结论**：M △，B ✓，E △，K △，T ✓，D ✗，V ✓。到达**活性 + 恢复**；合流卡在 C2（通道尽力启动、父 apply 等子 fiber）。旧最高层 1：旧审计把 R2/R3 的 △ 当作第 2 层的阻碍写在"最高层"里，但它的表中恢复一列没有 ✗，按旧规则本应是 2；按格判定这里写"活性 + 恢复"。实质代码未变。

**补记（2026-12-30）**：checker 发现本插件停用后残留一个 `process` 的 `exit` 监听器（5.10.0 与 5.12.0 都有），来自打包进来的一个依赖，上表的 R2 漏记了。所以"恢复"实际不成立；上表保留源码审计时的判定。

## 第一轮审计（按四档的链）：@xmanrui/dsh-im 5.10.0


- 是否 Cordis 插件：是。宿主入口 `lib/index.js` (10 MB esbuild bundle；包内附带源码 `plugin-src/host/` 与 `src/channels/`，下文行号引源码，bundle 末尾 `lib/index.js:641` 已核对与 `plugin-src/host/index.mjs` 结构一致 ✔)。`name='dsh-im-host'`，`inject=['connection','credentials','typertGateway']` (`plugin-src/host/index.mjs:34-39` ✔)，`ctx.provide('dshIm', …)` (`:138-160` ✔)。客户端 `lib/client.js` (源 `plugin-src/client/index.js`)：`name='im-settings'`，`inject=['slots','connection','locale','workspaces']`，effect 内 `ctx.provide('dshImClient', …)` (`plugin-src/client/index.js:91-92`, `:629-697` ✔)。`bin/dsh-im.mjs` 是独立安装 CLI (`spawnSync('dsh', …)`)，不属插件。
- 一句话功能：一个插件内承载 14 个 IM 通道 (飞书/微信/钉钉/企微/QQ/Slack/Telegram/Discord/WhatsApp/iMessage/邮件/Matrix/Office…)，每个通道以管理 RPC + 生产控制器 + 连接监督器的形式接到宿主会话 API；另提供投递服务 `dshIm`、文件回传与群历史工具、会话同步、自更新 RPC。

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 大部分服务正确地经 `ctx.inject([...], cb)` 子 fiber 访问：`sessionController`/`workspaceController` (`plugin-src/host/index.mjs:165-168` ✔)、`webServer` (`:169`)、`sessions` (`:195`)、`tools`/`systemPrompt` (`:200`)。未注入读取 (均 try/降级，注释说明是有意的可选依赖)：`agents` (`plugin-src/host/harness-session-coordinator.mjs:8-21` ✔)、`agentPresets` (`src/channels/shared/agent-preset.mjs:66`)、`speechToText` (`plugin-src/host/channels/telegram/production.mjs:24`)、`desktopPnpm`/`desktopPnpmBootstrap` (`plugin-src/host/update-runtime.mjs:21-24`, `:185-186` ✔，注释："放进 inject 会让 web 宿主禁用插件")；客户端 `uiWorkspace` (`plugin-src/client/index.js:97`)。可改为可选 inject。 |
| 0 | S2 | ✓ | `dshIm` (宿主) 与 `dshImClient` (客户端) 字面量，带插件前缀；`typeof ctx.provide === 'function'` 的判断在 Cordis 下恒真。 |
| 0 | S3 | △ | 无 `internal/*`、未见猴补丁服务实例 (飞书 SDK 补丁是构建期 esbuild `onLoad` 源码替换，`plugin-src/host/lark-sdk-handshake-patch.mjs:174-182` ✔，非运行期)。`ctx.root` 只用作 WeakMap 键识别同一宿主 (`plugin-src/host/harness-peer.mjs:5`, `modern-harness-api.mjs:961-981`, `session-sync-coordinator.mjs:366` ✔)，监听器仍登记在本插件 ctx 上。编排者行为：自更新 RPC `update.install` 在 profile 里经子进程 (`dsh`/`pnpm`) 安装新版本本包并要求重启 (`plugin-src/host/update-runtime.mjs:236-239`；bundle `lib/index.js:641` 中 `install`/`restart-required` 状态机)——用户请求触发，属编排者义务。 |
| 1 | L1 | ✓ | 启动有界：每个通道 `installProductionChannel` 先挂管理 RPC，再 `await createProduction()` (读本地配置/工作区文件)，连接监督器 `.start()` 立即返回、`ready` 不被 await (`plugin-src/host/channels/shared/startup.mjs:29-80` ✔, `channels/qq/production.mjs:166-176` ✔)；重连退避在 `ConnectionSupervisor` 的定时器里 (`channels/qq/connection-supervisor.mjs:76`, `:104`)，属 Active 期反应。14 个通道 `Promise.all` 并行启动 (`index.mjs:249-256`)。 |
| 1 | L2 | ✓ | inject 全是宿主服务；`dshIm` 在等待 `sessionController` 子 fiber 之前就 provide (`index.mjs:138` 先于 `:165`)，无环；子 fiber 不依赖后代。宿主缺 `sessionController` 时子 fiber 停在 PENDING，`await` 立即返回 (`vendor/cordis/src/fiber.ts:754-760`)，父 fiber 仍 ACTIVE、通道不启动。 |
| 2 | R1 | ✓ | 启动期登记都被 fiber 收集：管理 RPC `connection.fetch.register` 由宿主以 `owner.effect` 登记到调用方 (`D:\deepseek-harness\packages\client\connection\src\rpc-host.ts:234-251` ✔)，通道生产控制器关闭 `ctx.effect(() => closeProduction)`，`createProduction` 抛错时立即 `closeProduction()` 回滚 (`startup.mjs:62-80` ✔)；会话同步、harness peer、modern API、injected-context 都用 `ctx.on` + `ctx.effect` 收尾 (`session-sync-coordinator.mjs:380-405`, `harness-peer.mjs:12-15`, `modern-harness-api.mjs:976-981`, `injected-context.mjs:88-118` ✔)。工具登记 `ctx.tools.register` 返回值被丢弃 (`src/channels/shared/semantic/artifact.mjs:730`, `group-history-access.mjs:124`)，但宿主按调用方 fiber 回收 (同 dsh-qqbot 中引用的 `ToolsService.register`)。 |
| 2 | R2 | △ | 运行期效应集中在各通道 Runtime/Controller 对象 (每个 bot 一个 runtime，`channels/qq/production.mjs:117-146`)，由 `production.close()` 整体关闭，而非每 bot 一个子 fiber；`harness.stopManagedProcess()` 收尾可能存在的托管 `dsh` 子进程 (`src/channels/shared/harness-client.mjs:1169`；本宿主内模式下是否会拉起未确认)。语音转码、iMessage `execFile`、邮件 agently-cli 均为按调用的短命子进程。 |
| 2 | R3 | △ | 工具名 `dsh_im_return_file`/`dsh_im_group_history`/`dsh_im_group_file`、提示词段 `dsh-im:*`、管理路由 `/api/dsh-im/<channel>` 均带前缀 (路由重名时宿主直接抛错，`rpc-host.ts:245-247`)。不受控的相遇：`approval/request` 与 `user-questions/request` 以 `{ global: true, prepend: true }` 抢先拦截 (`plugin-src/host/modern-harness-api.mjs:292-299` ✔)，与 @tencent-connect/dsh-qqbot 的同类 prepend 中间件同装时顺序取决于激活顺序。数据目录 `$DSH_HOME/integrations/dsh-<channel>` (`channels/qq/production.mjs:37-44`) 可能与旧的单通道包 (`@xmanrui/dsh-feishu` 等，见 `bin/dsh-im.mjs:10-14`) 共用，属有意迁移 (未确认)。 |
| 2 | R4 | △ | 持久状态 (保证不覆盖)：每通道 `config.json`/`workspaces.json`/`bots/<id>/state.json` (`channels/qq/production.mjs:37-44`, `:80-87`)、`ctx.credentials` 中的 bot 密钥、投递/入站 TTL/侧栏/图片输入设置文档、群历史、自更新的 job/lock/backup 文件 (bundle `lib/index.js:641`)。进程级：未见改 `process.env`、`dns`、全局 dispatcher；`process.env` 只读 (`DSH_HOME`)。模块级单例跨重载存活：`outboundArtifactRegistry` (`src/channels/shared/semantic/artifact.mjs:637`)、`modernApis`/`peers` WeakMap (以 root 为键，dispose 时删除 ✔)、`imSourceGuidance`、各 settings store 缓存；客户端 `setImTranslator(t)` 写模块级变量 (`plugin-src/client/index.js:477`)。 |
| 3 | C1 | ✓ | `dshIm` 在 `apply` 开头无条件 provide；客户端 `dshImClient` 在 effect 内无条件 provide。 |
| 3 | C2 | ✗ | 启动登记内容依赖环境与时机：(1) 通道是"尽力启动"，单个通道 `createProduction` 失败只记日志、该通道的生产控制器不登记 (只剩返回错误的 RPC)，全部失败才整体抛错 (`index.mjs:246-259` ✔, `startup.mjs:72-80`)；(2) `ctx.connection.fetch` 存在与否决定是否装 5 组管理 RPC (`index.mjs:216-245`)，`installOutboundArtifactTool` 按 `ctx.tools`/`systemPrompt` 是否在位决定登记 (`artifact.mjs:722-725`)；(3) 父 `apply` `await` 子 fiber `ctx.inject(['sessionController','workspaceController'], activate)` 的结果 (`index.mjs:165-168` ✔)，子 fiber 启动失败会作为父启动失败重抛。(1) 是对固定文件环境合流，(3) 是父启动结果依赖子 fiber 结果。 |
| 3 | C3 | ✓ | 启动期服务操作均为按名登记 (`ctx.on`、`tools.register`、`systemPrompt.context`、`fetch.register`、`provide`)，逆与状态无关。设置写入在 RPC 处理器里。 |
| 3 | C4 | ✓ | 不手动 dispose 启动时 spawn 的子 fiber。 |
| 3 | C5 | △ | 启动期不读 emit/waterfall/bail；但 `await hostLanguage?.ready` (`index.mjs:184-185`) 与 `await` 子 fiber 让启动顺序串行依赖异步结果 (未见读有序分发)。 |

客户端 (`plugin-src/client/index.js`)：所有样式、词条、slot、服务都在 `ctx.effect` 内登记并返回逆 (`:464-697` ✔)，侧栏可见性按 RPC 结果在运行期切换 (反应，不在启动)；`uiWorkspace` 未注入读取。客户端可到第 2 层，第 3 层只差 `uiWorkspace` 改可选 inject。

**最高层**：1 (宿主端)。启动/卸载闭合、有界有秩、无猴补丁；但运行期 bot runtime 不是子 fiber，审批/提问中间件 `prepend` 与其他 IM 插件相遇不受控，自更新是编排者行为；启动结果依赖通道是否成功与子 fiber 结果。
**升级路径**：(1) `agents`/`agentPresets`/`speechToText`/`desktopPnpm*` 改为可选 inject；(2) 每个通道 (乃至每个 bot runtime) 用 `ctx.plugin` 子 fiber 承载，通道失败只让自己的子 fiber 失败而不吞错，`approval/request`/`user-questions/request` 去掉 `prepend` 或按会话归属先判定后再决定是否 `next()` (已如此) 并在文档中约定唯一拦截者——R2/R3 满足即到第 2 层 (自更新另记编排者义务)；(3) 第 3 层还需去掉父 `apply` 对子 fiber 的 `await` 与"按服务存在与否登记"的分支。

**复核 (2026-11-24)**：`connection` 在顶层 `inject` 中是必需依赖 (`plugin-src/host/index.mjs:35-39`)，C2 第 (2) 点里 `ctx?.connection?.fetch` (216) 检查的是接口形状而非存在性；`tools`/`systemPrompt` 的登记已在静态 inject 子 fiber 里 (199-207)，`ctx.tools` 分支只是无 `inject` 宿主的退路。C2 剩下第 (1) 点 (外部世界) 与第 (3) 点 (父 fiber `await` 子 fiber)。
