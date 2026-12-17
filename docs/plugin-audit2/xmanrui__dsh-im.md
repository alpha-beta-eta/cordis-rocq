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
