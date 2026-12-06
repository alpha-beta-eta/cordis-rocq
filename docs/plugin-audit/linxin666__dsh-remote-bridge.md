# @linxin666/dsh-remote-bridge 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (打包后 3.5 万行，源 `src/index.ts`)，`name = 'remote-bridge'`，`inject = ['typertGateway', 'webServer', 'tools']` (`src/index.ts:131,140` ✔)；apply 包在 `mountOnce` 里 (`:2057` ✔，`lib/index.js:35467`)；provide `remoteBridge` (`src/index.ts:1646` ✔，`src/core/extension.ts:24`)。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale']` (`src/client/index.ts:49` ✔)。patch 插入行 `remote-bridge`。依赖 npm 包 `cloudflared`。
- 一句话功能：iOS 远程桥。在 `/ios/v1` 提供 WebSocket 协议 v1，并在 loopback 路由 `/remote-bridge/pair/token` 签发配对令牌；内含设备名册、APNs/中继推送、Live Activity、审批与提问代答、`ui_present` 工具；入站侧有 loopback 闸门、局域网转发、Cloudflare 隧道、`dsh-market.com` 中继租约，以及主机防火墙规则。客户端在侧栏底部显示配对二维码。

## 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 经 `ctx.get` 软读 10 多个未注入服务：`workspaceRegistry`、`sessions`、`sessionTitle`、`credentials`、`settings`、`permissionPresets`、`sandboxPolicy`、`approval`、`jobs` (`src/index.ts:246-393` ✔)，以及 `webStartup` (`:1909`)。其中 `credentials` 是凭据库。 |
| 0 | S2 | △ | `remoteBridge` 字面量；清单里没有。provide 写在 `typeof ctx.provide === 'function'` 守卫下 (`:1645-1647`)，真实宿主上恒真。 |
| 0 | S3 | ✗ | (1) `mountOnce` 的 globalThis 跨实例名册加排队重放 (`src/mount-once.ts`，`lib/index.js:11657-11716`)。(2) **改 loader 配置**：挂载时 `cleaner.run()` 在 `setImmediate` 里重写 `$DSH_HOME/profiles/<profile>/cordis.patch.yml`，删掉旧版本写入的 "remote-web-ui lan-bind block" (`src/index.ts:1166-1193,1748,1996` ✔，`src/host/lan-bind.ts:50-58,237-250` ✔)。(3) 系统级改动：按 `lanBind` 配置经 `spawnSync` 增删主机防火墙规则 (`src/index.ts:1891-1899` ✔，`src/host/firewall.ts:32-33,177-190` ✔)。 |
| 1 | L1 | △ | apply 同步部分有界。端口未就绪时 `createPortSettleRetry` 重试 (`:1959-1966`)；cloudflared 管理器"带退避地无限重试"，并可能重新下载二进制，最多 `MAX_BINARY_INSTALL_ATTEMPTS` 次 (`src/host/tunnel.ts:250-266` ✔)。这些都应算作 Active 期的反应。 |
| 1 | L2 | ✓ | inject 3 个宿主服务，provide 1 个，不等待后代。 |
| 2 | R1 | △ | 路由、升级路由、工具、入站栈各有 `ctx.effect` (`src/index.ts:1670-1709,1715-1721,1727-2037` ✔)，撤销顺序写明。但 `roster.load()`、闸门 `start()`、`retireStaleRelayHalf()` 都是 effect 里起的异步链 (`:1694,1995-1997`)，结果晚于登记落地；`approval/request`、`user-questions/request`、`session/event` 监听经 `ctx.on` 随 fiber。 |
| 2 | R2 | △ | 隧道子进程、局域网转发服务器、闸门、中继连接器都由入站栈 effect 的 disposer 统一回收 (`:2003-2036`)，没有子 fiber，靠 `liveIngress` 闭包簿记。 |
| 2 | R3 | △ | 路由 `/ios/v1` (`src/core/protocol.ts:812`) 不带包前缀；工具名 `ui_present` (`src/host/ui-tools.ts:140`) 是通用名，而且落在 dsh-liangshen 默认分页规则的 `ui_*` 里。`approval/request` 中间件与 `user-questions/request` (`{ prepend: true }`) (`src/index.ts:2042,2048` ✔)：与 dsh-im、dsh-qqbot 的同名中间件相遇时，谁先处理取决于激活顺序 (见 PLUGIN-AUDIT.md 第 4 节)。 |
| 2 | R4 | ✗ | 卸载**有意不**撤销中继：注释写明"不撤 Worker 上那行、也不释放租约" (`:2010-2012` ✔)；防火墙规则在卸载时不删；cloudflared 二进制下载到本地，崩溃时由 pid 文件回收孤儿进程 (`src/host/tunnel.ts:28-31`)。持久：设备名册、模型档位偏好 (`src/index.ts:1408-1411`)、中继身份、对 profile patch 文件的改写。 |
| 3 | C1 | ✓ | 成功路径无条件 provide。 |
| 3 | C2 | ✗ | 推送走 APNs 直连还是中继取决于环境变量 (`apnsConfigFromEnv`/`relayUrlFromEnv`，`:1440-1452`)；入站计划取决于 `webServer` 端口何时就绪、局域网 IPv4 地址、是否已有配对设备 (`:1906-1917`)；`mountOnce` 依赖激活顺序。 |
| 3 | C3 | ✗ | 防火墙规则是"删了再加"，逆依赖 `lastFirewall` 状态 (`:1892-1897`)；profile 文件改写没有逆。 |
| 3 | C4/C5 | ✓ | 无子 fiber，不读分发结果。 |

## 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用 `slots`、`locale`。 |
| 0 | S3 | ✓ | 侧栏底部入口经 `slots.inject` 注册 (`src/client/index.ts:69-80` ✔)；`ui_present` 的工具行以工具名为 key 注册，不遮蔽聊天节点 (`src/client/toolview-slot.ts:77-79`)。 |
| 2 | R1 | ✓ | 词典与 slot 都随 fiber。 |
| 2 | R3 | △ | 工具视图以工具名 `ui_present` 为 key；入口 id `remote-bridge` (`src/client/index.ts:46`) 带包名。 |
| 3 | C2 | ✓ | 登记集合固定。 |

**最高层**：宿主不在模型内 (`mountOnce`，加上挂载时改写 profile 的 `cordis.patch.yml`，即改 loader 条目；系统防火墙规则)；客户端 3。
**升级路径**：(1) 旧 profile 块的清理交给宿主的迁移机制，插件不写 loader 配置；去掉 `mountOnce`。(2) 防火墙规则与中继租约要么放进入站 effect 并在卸载时撤销，要么明确标注为"有意持久的外部状态" (R4) 并移出插件生命周期。(3) 10 多个软读改为可选依赖；中间件与工具名加前缀。即便如此，C2 仍受环境变量和端口时机影响，最多到第 2 层。
