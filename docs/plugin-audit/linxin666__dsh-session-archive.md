# @linxin666/dsh-session-archive 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源 `src/index.ts`)，`name = 'dsh-session-archive'`，`inject = ['webServer', 'workspaceRegistry']` (`src/index.ts:27-28` ✔)；无 provide；apply 包在 `mountOnce` 里 (`:48` ✔，`lib/index.js:3122`)。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale', 'connection', 'configForms', 'remote', 'sessions']` (`src/client/index.ts:79` ✔)。patch 插入行 `session-archive`。
- 一句话功能：会话归档与清理。列出各工作区的会话及占用空间，手动或按天数定时归档、删除会话；提供 `/api/dsh-session-archive/*` 路由；客户端在设置里加一个分区。

## 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | `ctx.get('connection', false) ?? ctx.get('connection')` 兜底读 (`src/host/connection-trust.ts:21-34` ✔)，主路径走 `ctx.inject(['connection', 'connection.authentication'])` (`:56-70` ✔)。删除会话时**绕过服务直接改宿主的存储文件**：重写 `storages/session_projcache.json`、删 `storages/session_projcache/sessions/*.json` (`src/host/janitor.ts:618-652` ✔)，并 `rmSync` 会话目录 (`src/host/session-files.ts:198`)。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | `mountOnce` 的 globalThis 跨实例名册加排队重放 (`src/mount-once.ts`，`lib/index.js:941-1000`)，第 5 类越界。除此之外无钩子、无补丁。 |
| 1 | L1 | ✓ | apply 同步；`ArchiveService.start()` 异步读两份 JSON 后排一个 `setTimeout` (`src/host/janitor.ts:190-212,800-812`)。 |
| 1 | L2 | ✓ | inject 两个宿主服务，无 provide/spawn。 |
| 2 | R1 | △ | 首次 `rearm()` 在 `ctx.effect` 里，撤销时注销路由并 `stop()` (`src/index.ts:92-99` ✔)。但路由用裸 `webServer.register`，disposer 存在闭包里 (`:72-81` ✔)；`void next.start()` 的异步装载晚于登记。 |
| 2 | R2 | △ | volatile-update 时在 effect **之外**建或拆 `ArchiveService` 与路由 (`:59-90` ✔)；定时器由 `stop()` 清掉，但正在跑的自动周期 (归档或删除) 不会被中止 (`janitor.ts:814-830`)。 |
| 2 | R3 | ✓ | 路由前缀 `/api/dsh-session-archive` (`src/host/routes.ts:20`)；状态目录 `$DSH_HOME/dsh-session-archive/`。 |
| 2 | R4 | ✗ | 持久：自己的 `archive-ledger.json`、`state.json` (`janitor.ts:182-183`)。不可逆的外部效应：物理删除会话目录，改写宿主拥有的投影缓存索引。都是功能本身，但写的是别的组件的存储，不经它的服务。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | `mountOnce` 决定哪个实例生效，依赖激活顺序；启动时按持久的 `nextCheckAt` 决定是否 2 s 后补跑一个周期 (`janitor.ts:800-806`)。 |
| 3 | C3 | △ | 路由按句柄撤销；归档、删除不可逆，属外部状态。 |
| 3 | C4/C5 | ✓ | 无子 fiber，不读分发结果。 |

## 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 软读 `webUiSettings` (`src/client/index.ts:140` ✔)；`sessions` 已注入却仍经 `get` 读 (`:145-160`)。 |
| 0 | S3 | ✓ | 设置分区经 `slots.inject('settings.section', …)` 注册 (`:166-183` ✔)。 |
| 2 | R1 | △ | `setRuntimeTranslate(ctx.locale.bind(NS))` 写模块级翻译函数，不留逆 (`:129-133` ✔)。 |
| 3 | C2 | ✗ | 表单绑定在 apply 时按 `webUiSettings` 是否已在决定 (`:140-143` ✔)。 |

**最高层**：宿主不在模型内 (`mountOnce`)；客户端 2。
**升级路径**：(1) 去掉 `mountOnce` → 宿主进第 0 层；路由改为每次在 `ctx.effect` 中注册，volatile 开关改成子 fiber 的启停 → R1/R2 ✓，可到 2。(2) 会话删除改走宿主的会话或工作区服务，不直接写宿主存储文件 (需要宿主提供删除接口)。(3) 客户端表单随 `webUiSettings` 用 `ctx.inject` 重绑，翻译函数放进 effect → 客户端可到 3。
