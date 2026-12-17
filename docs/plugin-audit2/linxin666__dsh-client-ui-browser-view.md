# @linxin666/dsh-client-ui-browser-view 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。判定与上一轮一致。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (8864 行，内联 dsh-tools、dsh-llm、schemastery 等宿主库)，`name = "browser-view"`、`inject = ["webServer","tools"]` (`lib/index.js:8763-8765` ✔)；无 provide；**不用** `mountOnce`。客户端 `lib/client.js`，`inject = ["slots","locale","sidebarRightTabs","configForms","remote"]` (`lib/client.js:2676-2682` ✔)，客户端也没有遥测心跳。
- 一句话功能：给 agent 一组浏览器工具 (导航、点击、输入、快照、截图、控制台、网络、标签页)。默认按需启动隔离的无头 Chrome，可配置为经 CDP 接管用户自己的 Chrome；右侧栏有实时画面面板。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.get("connection")` (`lib/index.js:8783` ✔)、`ctx.get("attachments")` (截图存图，`:8828` ✔)；`ctx.get("webServer")` 只是已注入服务的回退读法 (`:8767-8775` ✔)。前两项可标为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无猴补丁、无 `internal/*`、无 globalThis 跨实例状态。`ctx.emit(webServer, "webserver/entry-url", url, entries)` 是宿主约定的收集协议 (`:8793-8796` ✔)。内联 dsh-tools 里有一个未命名的 `Service` 子类 (`:7781` ✔)，是打包残留，未实例化、未 provide。 |
| B | L1 | ✓ | Chrome 不在启动时拉起，首次工具调用或面板接入时才启动 (`:2204-2222` 注释 ✔)。apply 同步登记。 |
| B | L2 | ✓ | 只依赖宿主服务，无 provide、无 spawn。 |
| E | R1 | △ | `new BrowserViewService(...)` (`:8809` ✔) 的构造函数立即起 `setInterval` 空闲清扫 (`:2364-2372` ✔，已 `unref`)，而 `service.dispose` 到 apply 末尾才登记 (`:8859-8861` ✔)；中间的路由、工具登记若抛错，计时器泄漏。11 条路由与升级处理器、11 个工具各在一个 effect 里 `.map(register)` (`:8837-8850` ✔)，中途抛错时前面已登记的泄漏。 |
| E | R2 | △ | 运行期资源：Chrome 子进程 (`spawn`，`:457` ✔)、`mkdtemp` 临时 profile (`:447` ✔)、CDP WebSocket、标签页、面板 socket。都归 `BrowserViewService`，由根 fiber 上的一个 effect 统一释放 (`dispose` 清计时器、关 socket、杀浏览器，`:2964-2979` ✔)。是手工簿记，不是子 fiber。设置变更经 `loader/volatile-update` 调 `service.reconfigure()` (`:8851-8857` ✔)。 |
| K | R3 | △ | 工具名 `browser_navigate` … `browser_close` (`:8209`、`:8719` ✔，共 11 个) 不带插件前缀，与常见浏览器自动化工具同名；在已下载的插件中未找到实际撞名。路由 `/api/dsh-browser-view/state` 带前缀 (`:3266` ✔)；另登记一个 WebSocket 升级处理器 (`:8839` ✔)。 |
| E | R4 | △ | 临时 Chrome profile 在 dispose 时删除。CDP 模式下接管用户真实浏览器：接管 (adopted) 的标签页从不关闭 (`:849-856`、`:1073` ✔)。模块级 `new WebSocketServer({ noServer: true })` (`:3270` ✔) 不监听端口。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✓ | 登记集合固定；隔离/CDP 模式在运行期按配置惰性选择。可选读取都在请求时发生，不决定登记什么。 |
| V | C3 | ✓ | 路由与工具注册表，名字固定，逆与状态无关。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | `familyGroupLoaded` 未注入读取 `webUiSettings` (`lib/client.js:2589-2600` ✔)；读 `globalThis.__DSH_TRANSPORT__?.streamBaseUrl` (`:378` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无猴补丁、无全局写入。 |
| B | L1 | ✓ | apply 同步登记。 |
| B | L2 | ✓ | 只依赖注入的服务。 |
| E | R1 | △ | `installPluginCard` (`:2617-2671` ✔，调用于 `:2755-2762` ✔) 把插件卡片登记进 `web-ui.plugin.item` 或 `plugins.bundle.config`，disposer 留在闭包里，没有交给 `ctx.effect`，函数也不返回撤销函数；`ctx.on("slots/changed")` 的返回值同样丢弃 (`:2664-2669` ✔)。若 `slots.register`/`ctx.on` 按调用者 ctx 自动回收 (未核对 slots 实现)，则无泄漏。其余登记都随 fiber。 |
| E | R2 | ✓ | 运行期只有随 `slots/changed` 的卡片迁移，见 R1。 |
| K | R3 | △ | 配置槽 key `@linxin666/dsh-client-ui-browser-view#ui-browser-view` 等带包名 (`:990` ✔)；标签页 id 是包名 (`:887` ✔)。卡片 id `browser-view` 不带作者前缀。 |
| E | R4 | ✓ | 无持久状态。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | △ | 卡片位置取决于 `webUiSettings` 在不在，但随 `slots/changed` 重算 (`:2664-2669` ✔)，终态只取决于最终的服务集合。 |
| V | C3 | ✓ | 槽登记，逆与状态无关。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M △ B ✓ E △ K △ T ✓ D ✓ V ✓。极大点：**合流** (△ 需标注：可选读取、手工簿记的运行期资源、通用工具名)。
- 客户端：M △ B ✓ E △ K △ T ✓ D △ V ✓。极大点：**合流** (前提是 `slots.register` 随调用者 fiber 回收)。
- 与上一轮比：旧最高层 "宿主 3 …；客户端 3 …"，本轮同为合流，无变化。本组唯一不带 `mountOnce` 也不编排别的插件的包。
