# dsh-connect-workbuddy 5.38.2

上一轮审计 5.31.0。之后的变化：主体结构未变（loopback shim 在 apply 早期启动，provider 登记仍在 `shim.ready` 的 promise 回调里）。新增**可选的 WorkBuddy 联网搜索**（issue #332，默认关闭）：开关打开时在 `ctx.inject(["web"])` 子 fiber 里 `web.registerSearchProvider`，并且用 `settings.mutate("web", …)` 把**宿主 `web` 条目的 `searchProvider`** 指向本插件，关掉或卸载时按快照恢复（`lib/index.js:17285-17422,9847-9894` ✔）。这是改写别的插件条目配置的写法，与 dsh-free-search 同类，只是默认关闭并带恢复。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js`（tsdown 打包，19395 行；部分代码在 `lib/host-heartbeat-DGJGeFpj.js`），函数插件 `apply(ctx, config)`（`lib/index.js:16416` ✔），`name = "dsh-connect-workbuddy"`、`inject = ["llm","settings"]`（`lib/index.js:15810,15812` ✔）；动态子 fiber：`tools`、`commands`、`sessionProjections`、`webServer`、`settings`、`web`。无 provide。客户端 `lib/client.js`，`inject = ["slots","locale"]`（`lib/client.js:17506` ✔）。`lib/bin.js` CLI 与 `native/turing-sdk/worker.cjs` 不打分。
- 一句话功能：复用本机 WorkBuddy/CodeBuddy 桌面端的登录凭据，把 WorkBuddy 国内版/国际版模型作为 LLM provider 接入 dsh（经本地 loopback 中转 shim），附带账号池换号、积分签到、图片/视频生成工具、`codebuddy` CLI 桥，以及可选的联网搜索 provider。

## 向 llm 与 web 登记了什么

- 全部 llm 登记都在 `Promise.all(shim.ready).then(...)` 回调里（`lib/index.js:19256-19393` ✔）：`registerAdapter(["workbuddy"])`、`registerAdapter(["workbuddy-global"])`、`registerConfigurableProviders([...])`（`:19307-19322` ✔），撤销在回调里 `ctx.effect` 登记（`:19330-19334` ✔），`registerModelDiscovery(settingsNs, …)`（`:19341` ✔）。之后 `syncRegionRegistration` 用句柄的 `replace` 按区开关增删 provider（`:17181-17190` ✔），在每次 `loader/volatile-update` 时重跑。provider id 仍是裸的 `workbuddy`/`workbuddy-global`，撞名时 finally 回滚半边、catch 记日志后停在"已激活但无 provider"（`:19323-19328,19361-19364` ✔）。
- 联网搜索（默认关）：provider id `dsh-connect-workbuddy-search`（`:9471` ✔），打开时接管 `web.searchProvider`，接管前记快照、关闭或 `web` 子 fiber 撤销时 `restoreHostProvider()`（`:17354-17417` ✔）。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取：`ctx.get("agents")`（`lib/index.js:16818` ✔）、`tokenMeter`/`compaction`/`agents`（`:19259-19264` ✔）、`attachments`（`:19275` ✔）、`settings` 另经 `ctx.get`（`:17344,19226` ✔），都是请求期可选能力。`settingsNamespaceOf` 读 `ctx.fiber.entry.options.id`（`:15836-15839` ✔），只读自己的条目。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | △ / ✗ | 默认配置下 △：无 `internal/*`、无猴补丁；`ctx.inject(["settings"], sctx => ctx.effect(() => settings.configure(…, ctx.fiber)))` 用外层 `ctx.effect` 承载子 fiber 里拿到的服务（`:19198-19202` ✔）；监听 loader 级事件 `loader/volatile-update`（`:19231` ✔）；执行 WorkBuddy 桌面端可执行文件 `-e` 读其本地存储（`lib/host-heartbeat-DGJGeFpj.js:1087` ✔），属读外部应用状态。**开启 `webSearch` 时 ✗**：`applyProviderSetting` 对 `web` 条目 `settings.mutate("web", …)`（`:9891-9894` ✔），由 `syncSearch` 在 `loader/volatile-update` 与 `web` 子 fiber 回调里触发（`:17391-17421` ✔）——改写别的插件的 loader 条目配置，按旧审计对 dsh-free-search 的口径是编排者行为。 |
| B | L1 | ✓ | apply 同步部分只构造对象、登记监听与子 fiber；按区 `for` 有界。登记、目录拉取、旧账号归属判断都在 promise 里（`:19240-19247,19256` ✔）。 |
| B | L2 | ✓ | inject `llm`、`settings`，子 fiber 只等宿主服务，无 provide，无环。 |
| E | R1 | △ | 每区的 shim 在 apply 早期就建 loopback 服务器并 `listen`（`createWorkBuddyShim` 调用点 `:16619` ✔，`listen` 在 `:7536` ✔），关闭它的 `ctx.effect` 到 `:19250-19255` ✔ 才登记；中间任何同步抛错都会泄漏监听端口。 |
| E | R2 | ✗ | 核心服务操作（adapter、目录、模型发现）不在启动程序里，而在 `shim.ready` 的回调中做，并在回调里 `ctx.effect` 登记撤销（`:19330` ✔），运行期效应直接挂在主 fiber 上。`loader/volatile-update` 处理器里按配置 `replace` provider 列表、增删工具、接管或恢复 `web.searchProvider`（`:19231-19238,17181-17190` ✔），靠闭包 disposer。启动后的异步目录拉取写回本条目配置（`repairRegionCatalog`、`healRegionsFieldIfCorrupt`，`:16857,16896,19366,19384` ✔）。 |
| K | R3 | △ | provider id `workbuddy`/`workbuddy-global` 不带前缀，撞名时静默失效；路由都在 `/plugins/dsh-connect-workbuddy/` 前缀下（`:1092-1288` ✔）；工具 `workbuddy_draw_image`/`workbuddy_draw_video` 带前缀（`:8176,8983` ✔），但 `codebuddy_ask` 工具与 `codebuddy` 命令（`:11366,11468` ✔）用另一产品名。搜索 provider id 带包名，✓。 |
| E | R4 | △ | 持久状态：本条目配置；`$DSH_HOME/.workbuddy-host-heartbeat.json`（`lib/host-heartbeat-DGJGeFpj.js:12637` ✔，dispose 时清，`lib/index.js:19253-19254` ✔）；账号池、签到、设备档案等本地存储。开启搜索时 `web` 条目的 `searchProvider`（卸载时恢复，见 C3）。临时资源：loopback 服务器（有 close）、turing SDK 与 `codebuddy` CLI 子进程（`lib/index.js:11739` ✔），由闭包管理。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | apply 返回时 provider 尚未登记；何时、是否登记取决于 loopback 端口何时就绪、同名 provider 是否已被占（`:19256-19393` ✔）；登记的目录随后被网络拉取替换并写回配置（`:19366-19384` ✔）。 |
| V | C3 | △ / ✗ | `registerAdapter`/`registerConfigurableProviders` 按名字登记，逆与状态无关；随后 `replace` 按当前配置改写，`replace` 的逆依赖旧列表（`:17182-17189` ✔）。开启搜索时 ✗：`web.searchProvider` 的逆是"按接管前快照写回"（`restorePlan`，`:9847-9858` ✔），状态相关，且是异步写。 |
| D | C4 | ✓ | 未见直接 dispose 子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | `softGet = name => ctx.get(name)` 读未注入服务（`lib/client.js:17605` ✔）。 |
| E | R1/R3 | ✓ | `locale.register` 在 `ctx.effect` 中，slot 登记在 `ctx.slots.inject` 内（同旧审计，未逐行重核）。 |

**结论**：默认配置（`webSearch` 关）：M △，B ✓，E ✗（R2），K △，T ✓，D ✗，V △；到达**活性**。开启 `webSearch` 时 S3 ✗，**不在模型内**（改写 `web` 条目配置）。与旧审计相比：旧最高层 1（活性），默认配置下不变；新加的可选搜索功能在开启时把它推出模型。
