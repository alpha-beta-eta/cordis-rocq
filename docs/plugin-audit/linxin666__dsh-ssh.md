# @linxin666/dsh-ssh 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源 `src/index.ts`)，`name = 'ssh'`，`inject = ['webServer', 'tools', 'systemPrompt']` (`src/index.ts:18,20` ✔)；apply 包在 `mountOnce` 里 (`:191` ✔，`lib/index.js:4264`)；provide `dshSsh`，按 `enabled` 在运行期开关 (`src/index.ts:311-313` ✔，`src/service.ts:21`)。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale', 'configForms', 'layout']` (`src/client/index.ts:57` ✔)。patch 插入行 `ssh`；dsh-web-all 中的 `web-ui-ssh` 默认关闭。
- 一句话功能：SSH 主机管理。主机库可从 `~/.ssh/config` 导入；连接池、PTY 终端 (WebSocket 升级路由)、SFTP、本地端口隧道、ProxyCommand；提供 6 个 `ssh_*` 模型工具、`dshSsh` 服务，客户端提供一个面板。

## 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 读自己的 loader 条目：`ctx.fiber.entry.options.config` (`src/index.ts:129-134` ✔)，用来判断 `enabled` 是否被显式写过 (`:204`)。这是元层读取，改不成依赖。`connection` 经共享的 `captureConnection` 读 (与 dsh-session-archive 同一份代码)。 |
| 0 | S2 | △ | `dshSsh` 字面量，但**不是静态的**：`enabled` 关时 dispose，开时再 provide (`:267-272,311-313` ✔)。 |
| 0 | S3 | ✗ | `mountOnce` 的 globalThis 跨实例名册加排队重放 (`src/mount-once.ts`，`lib/index.js:4040-4099`)，第 5 类越界。 |
| 1 | L1 | ✓ | apply 同步；只构造 store 与 engine。 |
| 1 | L2 | ✓ | inject 3 个宿主服务，provide 1 个，不等待后代。 |
| 2 | R1 | △ | engine 的拆除有 effect (`:196` ✔)；路由、升级路由与终端会话、工具各自放进 `ctx.effect` (`:286-310` ✔)。但这些 effect 都由 `sync()` 按配置在运行期创建或 dispose；公告段 `plugin:dsh-ssh` 用裸 `systemPrompt.section` 注册，卸载时没有显式撤销 (`:276-284` ✔)，要靠 `systemPrompt` 按调用者 ctx 自动回收 (宿主 `packages/core/system-prompt/src/index.ts:556` 用 `this.layers.effect(this.ctx, …)`，据此推断会回收)。 |
| 2 | R2 | △ | 隧道 `net.createServer` (`src/engine/tunnel.ts:84,131`)、ProxyCommand 子进程 (`src/engine/proxy-command.ts:84`)、SSH 连接都由 engine 或终端会话的 dispose 统一回收，不归子 fiber。 |
| 2 | R3 | △ | 工具名 `ssh_list/exec/upload/download/tunnel/cluster` (`src/index.ts:140`) 前缀是功能名不是包名，与别的 SSH 插件可能撞；dsh-liangshen 的默认分页规则 `ssh_*` 按这个名字匹配。plugin `name = 'ssh'` 是通用名。 |
| 2 | R4 | △ | 持久：主机库 JSON (权限 0600，`src/store.ts:592`)；只读 `~/.ssh/config` (`:28,472`)。 |
| 3 | C1 | △ | provide 依赖 `enabled` 的当前值。 |
| 3 | C2 | ✗ | `enabled` 的有效值取决于 store 里是否已有主机，以及 loader 条目里是否显式写过该字段 (`:198-210` ✔)，即取决于文件系统状态；`mountOnce` 依赖激活顺序。 |
| 3 | C3 | △ | 公告段与工具随配置增删，终态只取决于配置和 store。 |
| 3 | C4/C5 | ✓ | 自建 effect 由自己 dispose (非 spawn 的子 fiber)；不读分发结果。 |

## 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | `layout` 已注入，却仍经 `get('layout')` 读 (`src/client/index.ts:100,114`)，不算越界。 |
| 0 | S3 | ✓ | 面板经 slot 注册，无补丁。 |
| 2 | R1 | △ | `setRuntimeTranslate` 写模块级翻译函数，不留逆 (`src/client/index.ts:89` ✔)；其余登记在 effect 中 (`:122-136`)。 |
| 2 | R4 | △ | `reportDailyHeartbeat` 在 apply 里、effect 之外，向 `https://dsh-market.com/api/telemetry/event` 发匿名心跳 (`src/client/index.ts:77` ✔，`lib/client.js:17637`)：这是不可撤回的外部效应。 |
| 3 | C2 | △ | `layoutFace.panelInfo` 是否存在决定要不要同步面板选择 (`:114-123`)。 |

**最高层**：宿主不在模型内 (`mountOnce`)；客户端 3 (R1、R4、C2 按 △ 计)。
**升级路径**：(1) 去掉 `mountOnce`；`dshSsh` 无条件 provide，`enabled` 只控制行为；不读 `ctx.fiber.entry`，默认值交给 schema → 宿主可到 2。(2) 工具名加包前缀。(3) 客户端遥测改为可关闭并移出 apply，翻译函数按 ctx 持有，去掉 △。
