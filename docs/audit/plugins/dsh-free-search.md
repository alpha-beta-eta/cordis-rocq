# dsh-free-search 0.9.100

上一轮审计 0.9.82。之后的变化：重入保护 `appliedContexts` 改为随 fiber 撤销（`lib/index.js:2068-2075` ✔，issue #173：服务重新提供时 Cordis 在同一 ctx 上重跑 apply，不再被挡）；bridge 里的 `connection.authentication` 子 fiber 改挂在 `sctx` 下而不是插件根上（`lib/index.js:3047-3060` ✔），旧版每次 `webServer`/`settings` 重新提供都多挂一个子 fiber 的泄漏已修；bridge 路由不再走"撞名就复用"的 `registerOnce`（`lib/index.js:3093` 注释 ✔）。决定性的越界写法都还在：启动与运行期 `settings.mutate("web", …)` 接管 `web` 条目的 provider、旧宿主分支直接写 `web.searchProviderId`、`pnpm add` 自升级、provider 撞名时吞错复用。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js`（`main`），函数插件 `apply`（`lib/index.js:2059` ✔），`name = "web-search-free"`、`inject = ["web","settings","tools","systemPrompt"]`（`lib/index.js:1687,1691` ✔）；子 fiber：`webStartup`、`settings`×2、`["webServer","settings"]`（内嵌 `connection.authentication`）、`tools`×6 加 `research.js` 等里的、`systemPrompt`（`lib/index.js:2184-4395` ✔）。不 provide 服务，向 `web` 登记 provider。客户端 `lib/client.js`，`inject = ["slots","commandUi"]`（`lib/client.js:5523` ✔）。另有 stdio MCP 服务器 `bin/mcp.js` 与 `bin/restore.js`，不属于插件生命周期，不打分。
- 一句话功能：给 `web` 服务登记搜索 provider `ddg` 与抓取 provider `fs-quality-fetch`（几十个搜索引擎的路由与回退），登记一批工具、系统提示段、设置页 bridge 路由；启动时改写 `web` 条目的配置，把默认 provider 接管成自己。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | `ctx.get("credentials")` 未注入，运行期每次调用时取（`lib/index.js:2180` ✔，注释说明有意晚取）；bridge 里 `connectionContext.get("connection")`，注入的是 `connection.authentication`（`lib/index.js:3079` ✔）。可改为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | (1) **改别的插件的 loader 条目配置**：启动时在 `settings` 子 fiber 里 `sctx.settings.mutate("web", ops)`，把 `web.searchProvider`/`fetchProvider` 改成 `ddg`/`fs-quality-fetch`（`lib/index.js:3174-3253` ✔，写入在 `:3238`）；运行期在设置变化后再次改写（`reclaimOfficialDefaults`、`retakeFetchIfForced`，`lib/index.js:2956-3005` ✔）。写入会重建 `web` 服务，进而重跑本插件的 apply。(2) 旧宿主分支直接写服务实例属性 `web.searchProviderId = id`（`lib/index.js:3136-3137` ✔），属猴补丁。(3) bridge 路由 `updatePlugin` 执行 `exec("pnpm add dsh-free-search@latest")` 自升级（`lib/index.js:1077` ✔）。→ 它对 `web` 条目承担的是**编排者**行为。 |
| B | L1 | △ | apply 同步部分有界；出口探测 `resolveAutoDefaultProvider()` fire-and-forget（`lib/index.js:2173` ✔）。但"写 web 配置 → web 重建 → 本插件重跑 apply → 再判定要不要写"是一个回路，靠"已经是自己的 id 就不写"（`lib/index.js:2964-2966,3180-3186` ✔）和 `reclaimAttempted` 收敛（`:2974` ✔）；写锁超时时注释说"下一轮 apply 再来"（`lib/index.js:3242-3250` ✔）。有界性依赖这个幂等约定。 |
| B | L2 | ✓ | 只 inject 宿主核心服务，无 provide，无环。 |
| E | R1 | ✓ | `registerSearchProvider`/`registerFetchProvider` 在 apply 顶层调用（`lib/index.js:3140,3169` ✔），登记随调用 fiber 撤销（宿主约定）；工具、bridge 路由、提示段都在子 fiber 的 effect 里（`lib/index.js:4411` ✔ 等）。 |
| E | R2 | △ | 运行期在处理器里重登记而不建子 fiber：`localizedEffect` 在设置更新时撤旧工具再登记新的（`lib/prompt_i18n.js:370` 起 ✔）；`refreshPrompt` 由设置事件和出口探测的 promise 调用（`lib/index.js:2176,3039` ✔），它是外层闭包变量，`systemPrompt` 子 fiber 撤销后探测 promise 仍可能调用它，往已撤销的 `sctx` 上登记（`lib/index.js:4397-4409` ✔）。都有闭包 disposer，属可重构。 |
| K | R3 | ✗ | 搜索 provider id 用通用名 `"ddg"`（`lib/index.js:2637` ✔）；`registerOnce` 遇 `WEB_DUPLICATE_PROVIDER` 时**吞掉错误并复用别人的同名登记**（`lib/index.js:2077-2088` ✔），随后仍把 `web.searchProvider` 指向 `ddg`，相遇结果取决于别人登记的条目。工具名 `weather`、`multi_search`、`research` 等不带前缀（`lib/index.js:4121,4286`，`lib/research.js:825` ✔）。接管判定读 `web` 条目当前值，依赖别的插件或用户是否写过。（R3 的 ✗ 沿用旧审计：`registerOnce` 的吞错复用本身让相遇不受控，不只是"可能撞名"。） |
| E | R4 | △ | 持久状态：`web` 条目的 provider 选择（有意不在 dispose 时还原，设置页提供 `restoreOfficialProvider`，`lib/index.js:1005-1020` ✔）；本条目 config 的旧 settings.yaml 迁移（`lib/index.js:2930` ✔）；`$DSH_HOME/free-search-cooldowns.json`（`lib/index.js:279` ✔）；`~/.cache/dsh-free-search/research.db`，模块 import 时打开、从不关闭（`lib/cache.js:12-17` ✔）；自升级改 profile 的 node_modules。进程级：模块级可变全局 `autoDefaultProvider` 等（`lib/index.js:183-184` ✔），跨重载保留。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动时改不改 `web` 配置取决于 `web` 当前选中的 provider（`lib/index.js:3177-3219` ✔）；系统提示段内容取决于出口地区网络探测（`lib/index.js:179` ✔）何时返回；`registerOnce` 成败取决于别人是否先登记了 `ddg`。 |
| V | C3 | ✗ | 对 `web` 条目的 `settings.mutate` 是"设为 v"型写入，逆依赖旧值，而且没有登记逆。 |
| D | C4 | ✓ | 不直接 dispose 子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入 `ctx.get("layout")`（`lib/client.js:5739` ✔）。 |
| E | R1/R2 | △ | 同旧审计：侧栏入口在 bridge fetch 的回调里用外层 `ctx.slots.register` 登记，靠闭包清理（未逐行重核）。 |
| D | C2 | △ | 侧栏入口是否登记取决于 bridge 返回的配置；对固定配置合流。 |

**结论**：M ✗（S3），B △，E △，K ✗，T ✓，D ✗，V ✗。S3 有 ✗，**不在模型内 (编排者)**，一个点也不到达。即使去掉对 `web` 条目的接管，K 的 ✗（`ddg` 撞名吞错复用）仍挡住恢复，只能到活性。与旧审计相同：旧最高层"不在模型内 (编排者)"。

## 第一轮审计（按四档的链）：dsh-free-search 0.9.82

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (`main`)，函数插件 `apply` (`lib/index.js:1543` ✔)，`name = "web-search-free"`，`inject = ["web","settings","tools","systemPrompt"]` (`lib/index.js:1184-1188` ✔)；静态子 fiber：`webStartup`、`settings`×2、`["webServer","settings"]`、其中再嵌 `connection.authentication`、`tools`×8 (含 `research.js`/`domain_engines.js` 里的)、`systemPrompt`。无 provide (不 provide 服务；向 `web` 登记 provider)。客户端 `lib/client.js`，`inject = ["slots","commandUi"]` (`lib/client.js:3982` ✔)。另有独立 stdio MCP 服务器 `bin/mcp.js` 与 `bin/restore.js` CLI，不属于插件生命周期，未打分。
- 一句话功能：给 dsh 的 `web` 服务登记搜索 provider `ddg` 与抓取 provider `fs-quality-fetch` (42 个搜索引擎的路由/回退)，并登记 9 个工具、系统提示段、设置页 bridge 路由；启动时**改写 `web` 条目的配置**把默认 provider 接管成自己。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | `ctx.get("credentials")` 未注入，运行期每次调用时取 (`lib/index.js:1638` ✔，注释说明是因跨 bundle 顺序有意晚取)；bridge 里 `connectionContext.get("connection")`，而注入的是 `connection.authentication` (`lib/index.js:2450-2474` ✔)。均可改为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | (1) **改别的插件的 loader 条目配置**：启动时在 `ctx.inject(["settings"])` 子 fiber 里 `sctx.settings.mutate("web", ops)` 把 `web.searchProvider`/`fetchProvider` 改成 `ddg`/`fs-quality-fetch` (`lib/index.js:2554-2631` ✔)，运行期设置事件里再次改写 (`lib/index.js:2353-2382,2388-2405` ✔)；注释自认"provider 写入会重建 web 服务并重新 apply 本插件" (`lib/index.js:2421` 附近)。(2) 旧宿主分支直接写服务实例属性 `web.searchProviderId = id` (`lib/index.js:2516-2517` ✔)，属猴补丁。(3) bridge 路由 `updatePlugin` 执行 `exec("pnpm add dsh-free-search@latest")` 自升级 (`lib/index.js:803` ✔)。(4) 模块级 `appliedContexts` WeakSet 重入保护 (`lib/index.js:220,1546` ✔)，承认 Cordis 会在同一 ctx 上重复 apply。→ 它对 `web` 条目承担的是**编排者**行为。 |
| 1 | L1 | △ | apply 同步部分有界；出口探测 `resolveAutoDefaultProvider()` fire-and-forget (`lib/index.js:1631` ✔)。但存在"写 web 配置 → web 重建 → 本插件重新 apply → 再判定是否写"的回路，靠"已经是自己的 id 就不写"(`lib/index.js:2366`、`2391` ✔) 和 `reclaimAttempted` 收敛；有界性依赖这一幂等约定，写锁超时时注释说"下一轮 apply 再来" (`lib/index.js:2620-2628`)。 |
| 1 | L2 | ✓ | 只 inject 宿主核心服务，无 provide，无环。 |
| 2 | R1 | ✓ | `registerSearchProvider`/`registerFetchProvider` 在 apply 顶层调用 (`lib/index.js:2520,2549` ✔)，返回值被丢弃，但 dsh 文档说明登记随调用 fiber 撤销 (`D:\deepseek-harness\packages\extensions\tool-cordis\src\api-catalog.ts:4306`)；工具、bridge 路由、提示段都在 `sctx.effect` 里。 |
| 2 | R2 | △ | 运行期在处理器里重登记而不建子 fiber：`localizedEffect` 在 `settings/document-updated` 里撤旧工具再 `register` 新的 (`lib/prompt_i18n.js:354-391` ✔)；`refreshPrompt` 从设置事件和出口探测的 promise 里重建 `systemPrompt.section` (`lib/index.js:3747-3763` ✔)——`refreshPrompt` 是外层闭包，`systemPrompt` 子 fiber 撤销后探测 promise 仍可能调用它，往已撤销的 `sctx` 上登记。都用闭包 disposer 在 fiber 撤销时清理，属可重构。 |
| 2 | R3 | ✗ | 搜索 provider id 用通用名 `"ddg"` (`lib/index.js:2042` ✔)；`registerOnce` 遇 `WEB_DUPLICATE_PROVIDER` 时**吞掉错误并"复用"别人的同名登记** (`lib/index.js:1552-1563` ✔)，随后仍把 `web.searchProvider` 指向 `ddg`——相遇结果依赖别的插件登记的条目。工具名 `weather`、`research`、`multi_search`、`advanced_search`、`video_search` 等不带前缀 (`lib/index.js:3156-3641`、`lib/research.js:825,1377` ✔)，易与其他插件撞名。接管判定读的是 `web` 条目当前值 (是否为出厂默认)，依赖别的插件/用户是否已写过。 |
| 2 | R4 | △ | 持久状态 (保证不覆盖)：`web` 条目的 provider 选择 (有意不在 dispose 时还原，`lib/index.js:739-741` ✔，改为设置页手动 `restoreOfficialProvider`)；本条目 config (旧 settings.yaml 迁移，`lib/index.js:1669-1686`)；`$DSH_HOME/free-search-cooldowns.json` (`lib/index.js:253`、`lib/cooldown.js:126-128` ✔)；`~/.cache/dsh-free-search/research.db` (`lib/cache.js:15-17` ✔，模块 import 时打开，从不关闭)；自升级改动 profile 的 node_modules。临时资源：浏览器抓取 `spawn` (`lib/fetch_provider.js:90`，有 taskkill)、`execFile` 调外部 CLI (`lib/agy.js:159`、`lib/platform_engines.js:443`，带 timeout)，都是请求内的，未登记到 fiber。进程级：模块级可变全局 (`autoDefaultProvider`、`bridgeTrust`、`setActiveBlockedDomains`/`setActiveAcceptLanguage`，`lib/index.js:171,634`)，跨重载保留。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 启动时是否改写 `web` 配置取决于 `web` 当前选中的 provider (`lib/index.js:2557-2596` ✔)；系统提示段内容取决于出口地区网络探测 (`cloudflare.com/cdn-cgi/trace`，`lib/index.js:167` ✔) 何时返回；`registerOnce` 成败取决于别的插件是否先登记了 `ddg`。 |
| 3 | C3 | ✗ | 对 `web` 条目的 `settings.mutate` 是"设为 v"型写入，逆依赖旧值，且根本没登记逆。 |
| 3 | C4 | ✓ | 不直接 dispose 子 fiber。 |
| 3 | C5 | ✓ | 启动期不读取分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入 `ctx.get("layout")` (`lib/client.js:4198` ✔)；`locale` 经 `ctx.inject(["locale"])` 子 fiber 取，✓。 |
| 2 | R1/R2 | △ | slot 登记都在 `ctx.slots.inject` 里；但侧栏入口在 bridge fetch 的 promise 回调里用**外层** `ctx.slots.register` 登记 (`lib/client.js:4022-4070` ✔)，靠闭包在 slot 撤销时清理。模块级 `localeFace`、`sidebarEntryController` 可变状态。 |
| 3 | C2 | △ | 侧栏入口是否登记取决于 bridge 返回的配置 (网络往返)；对固定配置合流。 |

**最高层**：不在模型内 (照现状)。决定性的是 S3：启动和运行期都改写 `web` 插件的配置条目、触发它重建并重新 apply 自己，还有服务实例属性写入与自升级，这些是编排者行为；R3 的 `ddg` 撞名吞错也直接破坏相遇受控。
**升级路径**：(1) 去掉启动/运行期对 `web` 条目的 `settings.mutate` 与 `web.searchProviderId` 写入，改由 bundle patch 或设置页的显式操作 (已有 `restoreOfficialProvider` 的对称物) 完成；`updatePlugin` 移出插件 (或标为编排者动作)——到第 0 层。(2) provider id 改为带前缀的 `free-search` 类名字、重名时报错而不复用；工具名加前缀；`credentials` 改可选依赖——到第 2 层 (R2 的重登记再挪进子 fiber 更干净)。(3) 出口探测只影响搜索路由、不影响登记内容 (或把提示段作为反应期效应)，即可视为对固定环境合流，到第 3 层。
