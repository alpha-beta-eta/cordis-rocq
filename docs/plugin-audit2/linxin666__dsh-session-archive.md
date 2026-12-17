# @linxin666/dsh-session-archive 0.4.23

上一轮审计的是 0.4.22。`src/index.ts`、`src/mount-once.ts` 逐字相同，宿主入口的行号沿用并重新核对。变化：(1) 删除会话前，先只读打开官方会话持久化插件的 SQLite 库 `<dshHome>/sessions/.segments/sessions.sqlite`，按 `application_id`/`user_version` 认出它，读出其中的会话 id，并查 `.segments/<sha256>.json` 标记；落在官方 SQLite 里的会话**不再删除**，答 `missing-seam` (`src/host/janitor.ts:563-574` ✔，`src/host/session-files.ts:200,238` ✔)。这收窄了删除的范围，但又多了一处直接读别的组件存储的地方。(2) 信任围栏只认 `connection.admit`，去掉旧的 `requestRejection` 分支 (`src/host/connection-trust.ts`)。(3) 新增 `resolveAgentsHome` (`DSH_AGENTS_HOME`，`src/dsh-home.ts`)；客户端只改类型导入路径。判定与旧轮相同；另补记旧轮漏掉的一处：`deleteRdbSession` 直接对 session-rdb 库执行 `delete from t_sessions` (0.4.22 已有)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源 `src/index.ts`)，`name = 'dsh-session-archive'`，`inject = ['webServer', 'workspaceRegistry']` (`src/index.ts:27-28` ✔)；无 provide；apply 包在 `mountOnce` 里 (`src/index.ts:48` ✔，`lib/index.js:3211` ✔)。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale', 'connection', 'configForms', 'remote', 'sessions']` (`src/client/index.ts:79` ✔)。patch 插入行 `session-archive`。客户端没有遥测心跳。
- 一句话功能：会话归档与清理。列出各工作区的会话及占用空间，手动或按天数定时归档、删除会话；提供 `/api/dsh-session-archive/*` 路由；客户端在设置里加一个分区。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | `ctx.get('connection', false) ?? ctx.get('connection')` 兜底读 (`src/host/connection-trust.ts:21-22` ✔)，主路径走 `ctx.inject(['connection', 'connection.authentication'])` 子 fiber (`:48-60` ✔)。**绕过服务直接动别的组件的存储**：重写宿主的 `storages/session_projcache.json`、删 `storages/session_projcache/sessions/*.json` (`src/host/janitor.ts:663,686,692` ✔)；对 session-rdb 库直接 `delete from t_sessions` (`src/host/session-files.ts:274-279` ✔)；`rmSync` 会话目录 (`:308` ✔)；0.4.23 起还只读打开官方 SQLite 持久化库 (`:183,204` ✔)。按"读未注入服务记 △"的口径记 △，但这是在服务之外直接读写存储，比软读更远。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | `mountOnce` 的 globalThis 跨实例名册 `dsh-web.mounted-plugins` 加等待队列，持有者撤销后在微任务里重放被拒的挂载 (`src/mount-once.ts:49,100-141`，重放 `:137` ✔；bundle `lib/index.js:942,973,1000` ✔)。除此之外无钩子、无补丁。 |
| B | L1 | ✓ | apply 同步；`ArchiveService.start()` 异步读两份 JSON 后排一个 `setTimeout` (`src/host/janitor.ts:202-222,838-852` ✔)。 |
| B | L2 | ✓ | inject 两个宿主服务，无 provide/spawn。 |
| E | R1 | △ | 首次 `rearm()` 在 `ctx.effect` 里，撤销时注销路由并 `stop()` (`src/index.ts:92-99` ✔)。但路由用裸 `webServer.register`，disposer 存在闭包里 (`:72-81` ✔)；`void next.start()` 的异步装载晚于登记。 |
| E | R2 | △ | `loader/volatile-update` 时在 effect **之外**建或拆 `ArchiveService` 与路由 (`src/index.ts:59-90` ✔)；定时器由 `stop()` 清掉 (`src/host/janitor.ts:225-229` ✔)，但正在跑的自动周期不会被中止，`tick` 只在入口查 `disposed` (`:855-856` ✔)。 |
| K | R3 | ✓ | 路由前缀 `/api/dsh-session-archive` (`src/host/routes.ts:18` ✔)；状态目录 `$DSH_HOME/dsh-session-archive/` (`src/host/janitor.ts:194-195` ✔)。 |
| E | R4 | ✗ | 持久：自己的 `archive-ledger.json`、`state.json` (`janitor.ts:194-195` ✔)。不可逆的外部效应：物理删除会话目录、删 session-rdb 行、改写宿主拥有的投影缓存索引 (S1 所列位置)。都是功能本身，但写的是别的组件的存储，不经它的服务，没有逆，也不是"自己有意持久的状态"。0.4.23 对官方 SQLite 会话改为拒删，缩小了范围，不改判定。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | `mountOnce` 决定哪个实例生效，依赖激活顺序；启动时按持久的 `nextCheckAt` 决定是否 2 s 后补跑一个周期 (`janitor.ts:843-847` ✔)。 |
| V | C3 | △ | 路由按句柄撤销；归档、删除不可逆，属外部状态。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 软读 `webUiSettings` (`src/client/index.ts:140` ✔)；`sessions` 已注入却仍经 `get` 读 (`:147` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 设置分区经 `slots.inject('settings.section', …)` 注册 (`:166-184` ✔)，无全局写入。 |
| B | L1 | ✓ | apply 同步。 |
| B | L2 | ✓ | 只 inject 宿主侧服务，无 provide/spawn。 |
| E | R1 | △ | `setRuntimeTranslate(ctx.locale.bind(NS))` 写模块级翻译函数，不留逆 (`:130` ✔)；`slots.inject` 的返回值不交给 `ctx.effect` (`:166` ✔)，依赖槽位服务随调用者 fiber 回收。 |
| E | R2 | ✓ | 无运行期另起的资源。 |
| K | R3 | ✓ | 分区 id `dsh-session-archive` (`:75` ✔) 带包名。 |
| E | R4 | ✓ | 无持久状态。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 表单绑定在 apply 时按 `webUiSettings` 是否已在决定，只决定一次 (`:140-143` ✔)。 |
| V | C3 | ✓ | 只有按句柄撤销的槽位登记。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E ✗ K ✓ T ✓ D ✗ V △。**不在模型内** (`mountOnce`)。去掉 `mountOnce` 后到活性；恢复仍卡在 R4 (直接删改别的组件的存储)。
- 客户端：M △ B ✓ E △ K ✓ T ✓ D ✗ V ✓。极大点：**活性 + 恢复**。
- 旧轮最高层："宿主不在模型内 (`mountOnce`)；客户端 2"。本轮相同 (客户端旧的第 2 层即活性 + 恢复)。0.4.23 拒删官方 SQLite 里的会话，删除面收窄，但为此又直接读了官方持久化插件的库文件。
