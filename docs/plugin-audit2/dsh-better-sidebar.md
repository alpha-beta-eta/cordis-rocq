# dsh-better-sidebar 0.33.0

上一轮审计的也是 0.33.0 ([plugin-audit/dsh-better-sidebar.md](../plugin-audit/dsh-better-sidebar.md))，本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对 (证据引随包发布的 `src/`)，判定不变；bundle patch 的 `disabled` 表达式实际在 `cordis.patch.yml:42` (旧写 `:40`)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (tsdown 打包，源 `src/index.ts`)，`name = 'dsh-better-sidebar'`，`inject = ['webServer', 'sessions', 'connection', 'tools']` (`src/index.ts:100,116` ✔)；`connection.authentication` 与 `settings` 各走一个 `ctx.inject` 子 fiber。宿主无 provide。bundle 层插入行 `better-sidebar`，带 `disabled: !!js` 读 `ctx.loader.entries()`，别的条目已挂同一包就让出 (`cordis.patch.yml:39-42` ✔)。客户端 `lib/client.js` + 5 个分块，`inject = ['slots', 'sessions', 'locale', 'modules', 'connection', 'remote', 'remote.session']` (`src/client/index.tsx:55` ✔)，provide `betterSidebar` (`:177` ✔)。
- 一句话功能：每个会话一列侧栏，含文件树、编辑器、Git 变更、任务/子代理视图、侧聊 (fork 当前会话的独立 agent 线程)；宿主侧提供 `/sidebar/*` HTTP 路由与 3 个 WebSocket，可选登记工具 `sidebar_open`；客户端提供 `betterSidebar` 服务供别的插件登记标签页。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 大量未注入读取：`ctx.get('agents')` (`src/sidechat-routes.ts:837` ✔)，以及 `sessionPersistence`/`workingDirectory`/`agentDefaultModel`/`llm`/`subagents`/`agentTeams`/`attachments` 等，缺服务时降级，可改为可选依赖。 |
| M | S2 | ✓ | 宿主无 provide。 |
| M | S3 | △ | 只读元层，不修改：`ownEntryId` 遍历 `ctx.loader.entries()` 找自己的条目，找不到退回第一个启用的同名条目 (`src/index.ts:1340-1356` ✔)；`ctx.loader.await()` (`:1624` ✔)；`settings.configure({ auto: false }, ctx.fiber)` (`:1526-1529` ✔)；经 `settings.describe()` 读别的插件 `aionui-panel` 的值决定是否让出 (`:1542-1547` ✔)。无猴补丁、无 `internal/*`、不装卸别的插件。 |
| B | L1 | ✓ | `apply` 同步，只建对象、登记路由；遗留配置导入在 loader 稳定后异步做一次。 |
| B | L2 | ✓ | 无 provide；两个子 fiber 只等宿主服务。 |
| E | R1 | △ | 路由、WebSocket、缓冲区都立即包在 `ctx.effect` 里。例外：`settings` 子 fiber 回调里的 `settings.configure` 登记在**父** `ctx` 上而非 `sctx` (`src/index.ts:1526-1529` ✔)；`ctx.loader.await().then(...)` 的导入链不随 fiber 取消 (`:1624-1641` ✔)。 |
| E | R2 | ✗ | 侧聊在路由处理器里 `agents.create(...)`/`resume`，句柄 disposer 存进**模块级** `threadDisposers` (`src/sidechat-routes.ts:164,584-586,837-847` ✔)，只有显式的 `sidechat.dispose` 请求才释放 (`:944-956` ✔)；卸载时 `sidechatLifetime.abort()` 只拒新请求 (`src/index.ts:1658-1659` ✔)，已建的 agent 卸载后继续存活。`sidebar_open` 工具运行期登记在主 `ctx`，手工 disposer (`:1583-1596` ✔)；git 子进程只随请求中止。 |
| K | R3 | △ | 路由 `/sidebar/*`、WebSocket `/sidebar/ws/*`、工具 `sidebar_open` 前缀是通用词而非包名；同包双挂载时撞 `/sidebar/api`，靠 patch 的 `disabled` 表达式让出 (`cordis.patch.yml:42` ✔)。未找到与别的插件撞名。 |
| E | R4 | △ | 持久：遗留 `settings.yaml` 段一次性导入；用户经路由写工作区文件。`open-external` 以 `detached` + `unref()` 起外部编辑器。模块级 `threadDisposers` 等跨实例共享 (`src/sidechat-routes.ts:164` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | `sidebar_open` 登记与否取决于 settings 是否出现、`describe()` 此刻是否列出本行 (只列 ACTIVE 条目，`src/index.ts:1557-1566` ✔)、loader 是否已稳定 (`:1624-1631` ✔)；`ownEntryId` 退回分支与 patch 表达式依赖条目次序。 |
| V | C3 | △ | 工具闸门的逆状态相关 (`openToolsDisposers === null` 守卫，`src/index.ts:1584` ✔)；遗留导入只在用户层为空时写，不撤销。 |
| D | C4 | ✓ | 不直接 dispose 子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `betterLocale`、`uiWorkspace`、`sidebarRight`、`conversation`、`inputTriggers` 等。 |
| M | S2 | ✓ | 只 provide 字面量 `betterSidebar` (`src/client/index.tsx:177` ✔)。 |
| M | S3 | △ | `globalThis.__dshChunks__` 与 `__dshSidebarModuleSystem__` (`src/client/chunk-loader.ts:112-120` ✔) 跨实例保留；是代码缓存而非效应状态。 |
| B | L1/L2 | ✓ | `apply` 同步；provide 不被自己等待。 |
| E | R1 | △ | 多数在 `ctx.effect` 里；`attachLocale`、`setChunkModuleSystem`、`revalidateChunksOnReactivate` 在 effect 之外 (`src/client/index.tsx:74,247,252` ✔)。 |
| E | R2 | ✗ | 引用源的登记状态放在**模块级** `registeredDisposer`/`sourceReady`/`borrowed` (`src/client/selection-quote.ts:270-277` ✔)；`insertQuoteChip` 在运行期重登，注释写明调用者"可能从未经过 apply" (`:382-396` ✔)。`quote-flash` 的 `<style>` 不随 fiber 删除 (`src/client/quote-flash.ts:38-47` ✔)。 |
| K | R3 | △ | `betterSidebarQuote` 撞名时吞掉当作成功 ("borrowed") (`src/client/selection-quote.ts:303-315` ✔)。 |
| E | R4 | △ | `localStorage` 引用记录、`__dshChunks__` 与已执行的分块代码、样式残留。 |
| D | C2 | ✗ | 引用源以 500 ms × 20 次轮询未注入的 `inputTriggers` (`src/client/selection-quote.ts:56-59` ✔)；侧栏挂载取决于远端设置请求与首帧预算竞速 (`src/client/index.tsx:374-380` ✔)。 |

## 结论

- 各原子最差 (宿主)：M △、B ✓、E ✗、K △、T ✓、D ✗、V △。客户端相同 (M △、B ✓、E ✗、K △、D ✗)。
- 极大点：宿主 **活性**，客户端 **活性**。恢复卡在 R2 (侧聊 agent 存模块级 Map、卸载不释放；客户端引用源模块级登记)。
- 与旧审计：旧最高层"宿主 1，客户端 1"，本轮活性，相同。
