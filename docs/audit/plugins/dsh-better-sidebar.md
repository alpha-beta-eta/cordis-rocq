# dsh-better-sidebar 0.33.0

上一轮审计的也是 0.33.0（见本文"第一轮审计"一节），本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对 (证据引随包发布的 `src/`)，判定不变；bundle patch 的 `disabled` 表达式实际在 `cordis.patch.yml:42` (旧写 `:40`)。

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

## 第一轮审计（按四档的链）：dsh-better-sidebar 0.33.0

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (tsdown 打包，10691 行)，源码随包发布在 `src/` (`src/index.ts` 是入口，下文证据引源码，打包产物中对应位置已抽查一致，如 `lib/index.js:10018,10127` ✔)。`name = 'dsh-better-sidebar'`，`inject = ['webServer', 'sessions', 'connection', 'tools']` (`src/index.ts:100,116` ✔)；`connection.authentication` 与 `settings` 各走一个 `ctx.inject` 子 fiber (`src/index.ts:1480,1513` ✔)；宿主无 provide。挂载走 `cordis.patch.yml` 的 bundle 层：插入行 `{ id: better-sidebar, name: dsh-better-sidebar }`，带 `disabled: !!js` 表达式读 `ctx.loader.entries()`，若已有别的条目挂了同一包就让出 (`cordis.patch.yml:37-40` ✔)。客户端 `lib/client.js` + 5 个按需加载分块 (`client-editor/locale/mermaid/registry/terminal.js`)，源码 `src/client/index.tsx`，`inject = ['slots', 'sessions', 'locale', 'modules', 'connection', 'remote', 'remote.session']` (`src/client/index.tsx:55` ✔，与 `package.json` 中 `dsh.client.inject` 列表不同)，provide `betterSidebar` (`src/client/index.tsx:177` ✔)。
- 一句话功能：每个会话一列侧栏，含文件树、编辑器、Git 变更、任务/子代理视图、侧聊 (fork 当前会话的独立 agent 线程)；宿主侧提供 `/sidebar/*` 的 HTTP 路由与 3 个 WebSocket，可选登记模型工具 `sidebar_open`；客户端提供 `betterSidebar` 服务供别的插件登记标签页与文件查看器。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 大量未注入读取：`ctx.get('sessionPersistence'/'workingDirectory'/'agents'/'agentDefaultModel'/'llm')` (`src/index.ts:200,249,263,345,365,414` ✔)，`agentPresets`/`sessionTitle`/`sessionController` (`src/sidechat-routes.ts:222,259,328`)，`subagents` (`src/subagent-live-route.ts:53`、`src/workflow-routes.ts:83`)，`agentTeams` (`src/team-routes.ts:100`)，`attachments` (`src/sidechat-image-admission.ts:13`)。都是缺服务时降级的读取，可改为可选依赖。另读 `ctx.loader` 与 `ctx.profileContext` (见 S3)。 |
| 0 | S2 | ✓ | 宿主无 provide。 |
| 0 | S3 | △ | 只读元层，不修改：`ownEntryId` 遍历 `ctx.loader.entries()`，按 `entry.fiber === ctx.fiber` 找自己的条目 id，找不到时退回"第一个启用的同名条目" (`src/index.ts:1340-1356` ✔)；`ctx.loader.await()` 等 loader 稳定 (`:1624` ✔)；`settings.configure({ auto: false }, ctx.fiber)` 把自己的 fiber 交给 settings (`:1527` ✔)；经 `settings.describe()` 读别的插件 `aionui-panel` 的表单值决定是否让出 (`:1542-1547` ✔)。patch 的 `disabled` 表达式读 loader 条目决定自己挂不挂 (`cordis.patch.yml:40` ✔)。无猴补丁、无 `internal/*`、不装卸别的插件、不挂到别人 ctx 上。 |
| 1 | L1 | ✓ | `apply` 同步，只建对象、登记路由 (`src/index.ts:1462-2104` ✔)；遗留配置导入在 loader 稳定后异步做一次。 |
| 1 | L2 | ✓ | 无 provide；两个子 fiber 只等宿主服务，无环。 |
| 2 | R1 | △ | 主体写法正确：9 条 `webServer.register`、3 条 `registerUpgrade`、bundle 路由、各缓冲区的 dispose 都立即包在 `ctx.effect` 里 (`src/index.ts:1651-1659,1682-2086` ✔)，总拆除关闭全部 WebSocket 客户端 (`:2088-2103` ✔)。例外：`settings` 子 fiber 回调里的 `settings.configure` 效应登记在**父** `ctx` 上而非 `sctx` (`:1526-1529` ✔)，settings 离开时不撤销，重新出现时再叠一条；`ctx.loader.await().then(...)` 的导入链不随 fiber 取消 (`:1624-1641` ✔)，卸载后仍可能 `settings.update` 写配置。 |
| 2 | R2 | ✗ | (1) 侧聊在路由处理器里 `agents.create(...)`/`agents.resume(...)` 起 agent，句柄的 disposer 存进**模块级** `threadDisposers` Map (`src/sidechat-routes.ts:164,584-586,837-847` ✔)，只有显式的 `sidechat.dispose` 请求才释放 (`:944-956` ✔)；插件卸载时 `sidechatLifetime.abort()` 只拒新请求、取消进行中的 resume (`src/index.ts:1658-1659` ✔，`src/sidechat-routes.ts:709-711` ✔)，已建的 agent 不归任何 fiber、卸载后继续存活。(2) `sidebar_open` 工具在运行期由 HTTP 触发的 `settingsFace.get/update` 登记到主 `ctx` (`src/index.ts:1585-1596,1604,1610` ✔，`src/agent-opens.ts:215-216` ✔)，靠手工 disposer 在总拆除里释放 (`src/index.ts:2089` ✔)：可回收，但不是子 fiber。(3) 路由处理器里起的 git 子进程 (`src/git.ts:502-539`) 只随请求中止被杀，不随卸载。归档任务的 zip 子进程与临时文件由 `archiveTasks.dispose()` 回收 (`src/index.ts:1656-1657` ✔)。 |
| 2 | R3 | △ | 路由 `/sidebar/api`、`/sidebar/file`、`/sidebar/html`、`/sidebar/upload`、`/sidebar/write`、`/sidebar/archive`、`/sidebar/sidechat-image`、`/sidebar/bundle`，WebSocket `/sidebar/ws/{agent-opens,fs-watch,sidechat}`，前缀是通用词 `sidebar` 而非包名；工具名 `sidebar_open` 同样通用。真实安装中已出现同包双挂载撞路由：聚合包 (`linxin666__dsh-web-all`) 以别的条目 id 再挂一次时启动失败于 `duplicate prefix route "/sidebar/api"`，本包靠 patch 的 `disabled` 表达式让出 (`cordis.patch.yml:24-40` ✔，自认反向顺序时守不住)，plugin-manager 另写了专门的守卫 (`linxin666__dsh-client-ui-plugin-manager/0.4.22/package/lib/types/host/bundle-guard.d.ts:1-13` ✔)。未在已审插件中找到与别的插件撞名。 |
| 2 | R4 | △ | 持久 (保证不覆盖)：遗留 `settings.yaml(.imported)` 段一次性导入到本插件的设置行 (`src/index.ts:1438-1453` ✔)；用户经路由写工作区文件 (上传、保存)。有意外部：`open-external` 以 `detached` + `unref()` 起外部编辑器 (`src/open-external.ts:299,317` ✔)。跨实例模块级状态：`threadDisposers`、`pendingSnapshots`、`threadModelRefs` (`src/sidechat-routes.ts:164-180` ✔)，两个挂载实例共享。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | `sidebar_open` 登记与否取决于 settings 是否出现、`describe()` 此刻是否已列出本行 (只列 ACTIVE 条目，`src/index.ts:1557-1566` ✔)、loader 是否已稳定 (`:1624-1631` ✔)；又因它登记在主 `ctx`，settings 先出现后离开时工具仍在，从未出现时没有，终态依赖调度。`ownEntryId` 的退回分支与 patch 的 `disabled` 表达式都依赖条目次序 (`cordis.patch.yml:30-36` 自认)。 |
| 3 | C3 | △ | 工具闸门的逆是状态相关的 (`openToolsDisposers === null` 守卫，`src/index.ts:1583-1596` ✔)；遗留导入只在用户层为空时写 (`:1447-1448` ✔)，写入不撤销。 |
| 3 | C4 | ✓ | 不直接 dispose 子 fiber。 |
| 3 | C5 | ✓ | 启动期不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取：`betterLocale` (`src/client/index.tsx:108` ✔)、`uiWorkspace` (`src/client/builtins/tabs.tsx:65`)、`sidebarRight`/`sidebarRightTabs`/`layout` (`src/client/context-diagnostics.ts:96-100`)、`conversation`/`workspaces` (`src/client/conversation-draft.ts:185,380`)、`jobs`、`pluginNavigation`、`inputTriggers` (`src/client/selection-quote.ts:294` ✔)、`configForms`。部分正确地用了 `ctx.inject` 子 fiber (`chatFileMentions`、`sidebarRightTabs`)。 |
| 0 | S2 | ✓ | 只 provide 字面量 `betterSidebar` (`src/client/index.tsx:177` ✔)；同包双挂载时会冲突，由宿主侧 patch 守卫避免。 |
| 0 | S3 | △ | `globalThis.__dshChunks__` 分块注册表 (键 `editor`/`locale`/`mermaid`/`terminal`) 与 `globalThis.__dshSidebarModuleSystem__` 跨实例保留、从不删除，新实例按 ETag 复用或丢弃旧实例加载的分块 (`src/client/chunk-loader.ts:112-142,316-350` ✔)。这是代码缓存而非效应状态，记 △。无猴补丁 (`LocaleRuntime.prototype.lookup` 是 better-locale 插件做的，本包只读它的 store，`src/client/locales.ts:11-21` ✔)，无 `internal/*`。 |
| 1 | L1/L2 | ✓ | `apply` 同步；provide `betterSidebar` 不被自己等待。 |
| 2 | R1 | △ | slot、locale、原生标签页、链接拦截、IME 守卫等都包在 `ctx.effect` 里 (`src/client/index.tsx:75-242,253-492` ✔)。例外：`attachLocale(ctx.locale)`、`setChunkModuleSystem(ctx.modules)` (写 `globalThis`)、`revalidateChunksOnReactivate()` 在 effect 之外 (`:74,247,252` ✔)。 |
| 2 | R2 | ✗ | 引用片段的 input-trigger 源 (`betterSidebarQuote`) 的登记状态放在**模块级** `registeredDisposer`/`sourceReady`/`borrowed` (`src/client/selection-quote.ts:270-277` ✔)；用户提交引用时 `insertQuoteChip` 会在运行期重新登记，且注释写明调用者"可能从未经过 apply" (`:382-396` ✔)，即登记不属于任何 fiber，由哪个实例的 dispose 释放取决于谁先走到 (`:347-355` ✔)。分块以 `<script>` 注入执行 (`src/client/chunk-loader.ts:149-160`)，`quote-flash` 的 `<style>` 不随 fiber 删除 (`src/client/quote-flash.ts:38-47` ✔)。 |
| 2 | R3 | △ | 登记 `betterSidebarQuote` 遇"already registered/duplicate"错误时吞掉并当作成功 ("borrowed")，借用另一个 bundle 实例的登记 (`src/client/selection-quote.ts:303-315` ✔)，与 deep-view 的撞名吞错同型。`__dshChunks__` 的键是通用词，别的插件若用同样约定会撞；未找到实际冲突。原生标签页 id 带前缀 `dsh-better-sidebar:` (`src/client/native/guide-ids.ts:14` ✔)。 |
| 2 | R4 | △ | 持久：引用记录存 `localStorage` (`src/client/selection-quote.ts:23,49`)。进程级残留：`__dshChunks__` 与已执行的分块代码、`quote-flash` 样式。 |
| 3 | C2 | ✗ | 引用源以 500 ms × 20 次轮询未注入的 `inputTriggers` (`src/client/selection-quote.ts:56-59,333-345` ✔)，登记与否取决于宿主服务出现的时机；侧栏是否挂载取决于远端设置请求与首帧预算的竞速 (`src/client/index.tsx:374-407` ✔)；`betterLocale` 在 locale 修订时重读 (`:98-143`)，是反应式的，单独算 △。 |

**最高层**：宿主 1，客户端 1 (两边都在模型内，S3 只有只读元层与代码缓存的 △)。宿主卡在 R2：侧聊 agent 在路由里创建、句柄存模块级 Map、卸载不释放；客户端卡在 R2：引用源登记放在模块级状态、运行期由任意实例重登。两边 C2 也是 ✗。
**升级路径**：宿主 (1) 侧聊 agent 句柄改存在每次挂载的表里，总拆除时逐个 `dispose()` (或每个线程建一个子 fiber 承载)，模块级 Map 收进 `apply` 闭包 → R2 到 △；(2) `settings.configure` 改登记在 `sctx` 上，`sidebar_open` 的登记也挂在 `sctx` 派生的子 fiber 上、以配置值为输入 → R1 ✓，settings 离开即撤销，C2 只剩"配置值"这个固定输入；(3) 把未注入读取声明为可选依赖。做完 (1)(2) 宿主可到第 2 层，路由前缀改为包名或保持 `/sidebar` 并接受"同包只挂一次"的约定后，第 3 层还需 `ownEntryId` 不依赖条目次序 (由宿主把条目 id 交给插件)。客户端：引用源改为 `ctx.inject(['inputTriggers'], ...)` 子 fiber 登记、删去模块级状态与运行期重登、撞名时报错而不是借用 → R2、C2 可到 △/✓，客户端可到第 2 层。
