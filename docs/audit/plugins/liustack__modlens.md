# @liustack/modlens 3.27.6

上一轮审计的也是 3.27.6（见本文"第一轮审计"一节），本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对，判定不变。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `dsh/index.js` (手写未打包)，`name = 'modlens'`，`inject = ['tools', 'agents', 'attachments', 'llm']` (`dsh/index.js:190-191` ✔)；`agents` 声明了但没用。另开 `['llm']`、`['webServer']` (`:253-278` ✔)、`['settings']` 三个子 fiber。无 provide。客户端 `dsh/client.js`，`inject = []` (`dsh/client.js:1204` ✔)。包同时是 CLI，插件每次读图以子进程调用它。
- 一句话功能：登记工具 `modlens_read_image` (调本包 CLI 把图片转成文字证据)，并为纯文本模型自动登记 `modlens-<上游>` 包装 provider，请求时把图片换成证据文本再转发上游；浏览器半边把粘贴的图片改成落盘路径。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用静态 inject 的服务与子 fiber 里的 `webServer`/`settings`；无 `ctx.get`。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无猴补丁、无 `internal/*`、不碰 loader；包装 provider 走公开的 `llm.registerAdapter`，转发用 `llm.stream`，不改上游 adapter。 |
| B | L1 | ✓ | `apply` 同步；provider 探测由事件与有界重试 (5 s/30 s/120 s，`dsh/index.js:1187` ✔) 驱动。 |
| B | L2 | ✓ | 无 provide/spawn，无环。 |
| E | R1 | ✗ | 两条路由 `webServer.register` 的返回值都被丢弃 (`registerPasteRoute` `dsh/index.js:584` ✔、`registerConfigRoute` `:2617` ✔)；dsh 的 `register` 只返回裸 disposer，于是卸载后 `/modlens/paste`、`/modlens/config` 继续服务，重载时 duplicate 被 `:256-276` ✔ 的 try/catch 吞成日志 (旧证据的真实宿主补记已复现)。 |
| E | R2 | △ | (1) 包装 provider 在事件与重试计时器里增删，闭包 Map 手工簿记，用"建空 effect 立即释放"探测 fiber 是否仍活 (`activationCanCommit`，`:838-853` ✔)。(2) `registerPasteRoute` 在 webServer 子 fiber 回调里往**插件根 ctx** 上 `host.on('llm/adapters-updated')` (`:577-583` ✔)，webServer 每重挂一次多一个监听器。(3) 工具每次调用 `spawnHidden` 起 CLI (`:1958-1961` ✔)，显式路径工具不传 signal (`:389` ✔)；"打开配置文件"起 `detached` 子进程并 `unref()` (`:2378` ✔)。 |
| K | R3 | ✓ | 登记名都带前缀：`modlens_read_image`、`/modlens/*`、`modlens-<上游>`/`deepseek-modlens`、settings 命名空间 `modlens`。provider 撞名时当成功、保留别人的 (`:993-999` ✔)，只在两份 modlens 并存时发生。 |
| E | R4 | △ | 持久：`~/.modlens/config.json`、证据库、粘贴目录 (7 天 TTL)。模块级 `lastPasteSweep`、`discoveryCache` 等跨重载保留。未见改 `process.env` 或全局对象。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 登记哪些包装 provider 取决于启动时 `llm.listProviders()` (`:1225` ✔) 里已有哪些别的插件的路由与异步 `listModels` (`:1252` ✔)；没准备好的只重试 3 次；工具撞名吞错继续 (`:406-412` ✔)。终态与激活次序和时机有关。 |
| V | C3 | ✓ | `tools.register`、`registerAdapter` 按名登记，逆与状态无关。 |
| D | C4 | ✓ | `dropWrapper` 调登记句柄，不 dispose 启动子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | `inject = []`，`locale`、`slots` 各在 `ctx.inject` 子 fiber 内使用。 |
| M | S3 | △ | `document` 捕获阶段监听 `paste` (`dsh/client.js:1180` ✔)，接管时 `preventDefault()` + `stopImmediatePropagation()` (`:189-190` ✔)，抢在聊天输入框之前。 |
| E | R1 | △ | 卡片要等 `fetch('/modlens/config')` 返回后才在 `scope` 上登记 (`:1143-1150` ✔)。 |
| K | R3 | △ | slot 键带名；文档级捕获监听与其他拦截粘贴的插件相遇时先登记者先处理。 |
| E | R4 | △ | `routeAvailable`、`verdicts` 是模块工厂变量 (`:128-129` ✔)，跨重载保留到页面刷新。 |
| D | C2 | △ | 是否挂卡片取决于异步探测路由的结果。 |

## 结论

- 各原子最差 (宿主)：M ✓、B ✓、E ✗、K ✓、T ✓、D ✗、V ✓。
- 极大点：宿主 **活性** (恢复卡在 R1 丢弃路由 disposer，合流另卡在 C2)。客户端只有 △，到达合流。
- 与旧审计：旧最高层"宿主 1；客户端 3"，本轮宿主活性、客户端合流，相同。

## 第一轮审计（按四档的链）：@liustack/modlens 3.27.6

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `dsh/index.js` (包根 export，手写未打包)，`name = 'modlens'`，`inject = ['tools', 'agents', 'attachments', 'llm']` (`dsh/index.js:190-191` ✔)；`agents` 声明了但代码里没用 (只出现在注释 `:399`)。另开三个 `ctx.inject` 子 fiber：`['llm']` (`:236-242` ✔，与静态 inject 重复)、`['webServer']` (`:253-278` ✔)、`['settings']` (`:292-306` ✔)。无 provide。`cordis.patch.yml` 只插一行 `modlens`。客户端 `dsh/client.js` (`window.__ModuleLoader__.load` 手写格式，`dsh/client.js:16` ✔)，`inject = []` (`:1204` ✔)，`locale`/`slots` 各走 `ctx.inject` 子 fiber。包同时是 CLI (`dist/main.js`)，本文只审 `dsh/`；插件每次读图都以子进程调用这个 CLI (见 R2/R4)。
- 一句话功能：给只吃文本的模型接上"视觉"：登记工具 `modlens_read_image` (调本包 CLI 把图片转成文字证据)，并为 deepseek/glm/mimo 系的纯文本模型自动登记 `modlens-<上游>` 包装 provider，请求时把消息里的图片换成证据文本再转发给上游；浏览器半边把粘贴的图片改成落盘路径。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用 `ctx.tools`、`ctx.attachments`、`ctx.llm` (静态 inject) 与子 fiber 里的 `webServer`/`settings`；无 `ctx.get`。粘贴路由里读外层 `host.llm` (`:491`)，`llm` 在根 inject 中。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✓ | 无猴补丁、无 `internal/*`、不碰 loader。包装 provider 走公开的 `llm.registerAdapter`，转发用 `llm.stream({...options, provider: upstream, via})` (`:873`、`:976` ✔)，不改上游 adapter。 |
| 1 | L1 | ✓ | `apply` 同步；首轮 provider 探测是 promise 链 (`:1286`)，后续由事件与有界重试 (5 s/30 s/120 s，最多 3 次，`:1187-1198` ✔) 驱动，不在启动里循环。 |
| 1 | L2 | ✓ | 无 provide/spawn；三个 inject 子 fiber 只等宿主服务，无环。 |
| 2 | R1 | ✗ | 两条路由 `webServer.register` 的返回值都被丢弃 (`registerPasteRoute` `:584` ✔、`registerConfigRoute` `:2617` ✔)。dsh 的 `register` 只返回裸 disposer，不挂调用方 fiber (`D:\deepseek-harness\packages\host\webserver\src\index.ts:520-527` ✔)，所以插件卸载而 webServer 仍在时 `/modlens/paste`、`/modlens/config` 继续服务，重载时 duplicate 抛错，被 `:256-276` 的 try/catch 吞成日志，路由不再登记 (与 dsh-windows-mcp 同类)。`tools.register` 由宿主挂 fiber；`registerAdapter` 由 `this.ctx.effect` 挂在调用方 (llm 子 fiber) 上 (`D:\deepseek-harness\packages\llm\llm\src\index.ts:383-399` ✔)；`settings.register` 返回值也丢弃 (`:301`)，但当前 dsh 的 settings 已没有 `register`，该分支直接 return (`:294`)。 |
| 2 | R2 | △ | (1) 运行期在 `llm/adapters-updated` 等 5 个事件 (`:155-161` ✔，`:1311` ✔) 与重试计时器里增删包装 provider，句柄在闭包 Map 里手工簿记，子 fiber 撤销时由返回的 `deactivate` 清计时器 (`:824-830`、`:1166`、`:1313` ✔)，并用"建一个空 effect 立即释放"探测 fiber 是否仍活 (`activationCanCommit`，`:838-853` ✔)——可回收，但不是逐次反应的子 fiber。(2) `registerPasteRoute(scope, ctx, …)` 在 webServer 子 fiber 回调里往**插件根 ctx** 上 `host.on('llm/adapters-updated')` (`:577-583` ✔)：webServer 每重挂一次就在根 fiber 上多一个监听器，webServer 离开时不回收。(3) 子进程：工具每次调用 `spawnHidden(process.execPath, [dist/main.js, …])` (`:1958-1966` ✔)，显式路径工具不传 signal (`:389` ✔)，只靠 CLI 自身 180 s 超时 (`:24`)；卡片的"打开配置文件"起 `detached` 子进程并 `unref()` (`:2378` ✔)；`doctor --json` 探测带 30 s 超时 (`:2333`)。都不归 fiber。 |
| 2 | R3 | ✓ | 登记名都带前缀：工具 `modlens_read_image` (可由配置改名，`:405`)，路由 `/modlens/paste`、`/modlens/config` 与路由名 `modlens-paste`/`modlens-config` (`:585-587`、`:2618-2620` ✔)，provider id `modlens-<上游>`/`deepseek-modlens` (`:1272` ✔)，settings 命名空间 `modlens`。provider id 撞名时把 `DUPLICATE_ADAPTER` 当成功、保留别人的登记 (`:993-999` ✔)，只在两份 modlens 并存时发生。可选的 `agent/pre-step` 自动读图 (默认关，`:218`、`:1585`) 先 `await next()` 再改写，与其他 pre-step 中间件的相对顺序会影响结果。 |
| 2 | R4 | △ | 持久 (保证不覆盖)：`~/.modlens/config.json` (卡片路由写入，与 CLI 共用，`:2306`)，证据库 `~/.modlens/dsh-evidence` (`:1741`)，粘贴目录 `$TMP/modlens-dsh-paste` (7 天 TTL，在下一次粘贴时清扫，`:676`、`:2446-2450`)。临时：每次读图 `mkdtemp` 后 `finally` 删除 (`:1942-1953`)。模块级状态跨重载保留：`lastPasteSweep`、`discoveryCache`、`lastEvidenceSweepAt` (`:2446`、`:2330`、`:1737`)。子进程见 R2。未见改 `process.env` 或全局对象。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 登记哪些包装 provider，取决于启动时 `llm.listProviders()` 里已有哪些别的插件的路由，以及异步 `listModels` 的结果 (`:1225`、`:1252` ✔)；后到的路由靠事件补扫，没准备好的路由只重试 3 次 (`:1187`)，所以终态与激活次序和时机有关。工具登记撞名时吞错继续 (`:406-412` ✔)，provider 撞名时当成功 (`:996`)，部分登记取决于谁先到。 |
| 3 | C3 | ✓ | `tools.register`、`registerAdapter` 按名登记，逆与状态无关；`registration.replace` 只刷新快照 (`:1053`)，disposer 释放当时持有的全部路由。 |
| 3 | C4 | ✓ | `dropWrapper` 调的是登记句柄 (`:1013`)，不 dispose 启动时的子 fiber。 |
| 3 | C5 | ✓ | 启动期不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | `inject = []`，`locale`、`slots` 各在 `ctx.inject` 子 fiber 内使用 (`:1123`、`:1135` ✔)。 |
| 0 | S3 | △ | 在 `document` 上以捕获阶段监听 `paste`，判定接管时 `preventDefault()` + `stopImmediatePropagation()` (`:1180`、`:189-190` ✔)，抢在聊天输入框自己的粘贴处理之前；当前模型靠抓 `button[aria-label]` 的文字识别 (`:107-114`)。都是 DOM 层对别的插件 UI 的拦截，不经注册表。 |
| 2 | R1 | △ | 两个 DOM 监听器由 `ctx.effect` 撤销 (`:1183-1190` ✔)；slot 用 `slots.inject`+`yield register` (`:1166-1175` ✔)。但卡片要等 `fetch('/modlens/config')` 返回后才在 `scope` 上登记 (`:1143-1150` ✔)，推迟到 promise 回调里。 |
| 2 | R3 | △ | slot 键 `settings.plugin.item`/`modlens`、`plugins.bundle.config`/`@liustack/modlens` 带名。文档级捕获监听与其他也拦截粘贴的插件相遇时，先登记者先处理。 |
| 2 | R4 | △ | `routeAvailable`、`verdicts` 是模块工厂里的变量 (`:128-129`)，一旦置为 `false` 跨插件重载保留，直到页面刷新。 |
| 3 | C2 | △ | 是否挂卡片取决于异步探测宿主路由的结果 (404/403 则不挂)。 |

**最高层**：宿主 1；客户端 3 (只有 △，S3 的 DOM 拦截需标注)。宿主卡在 R1：两条路由的裸 disposer 被丢弃。
**升级路径**：(1) 两条路由改成 `scope.effect(() => scope.webServer.register(...))`，`host.on('llm/adapters-updated')` 改挂在 `scope` 上 (或把判定缓存移进 llm 子 fiber)，R1 ✓、R2 的 (2) 消失；工具调用的 CLI 子进程传入一个随 fiber 中止的 signal。做完可到第 2 层。(2) 第 3 层要求包装集合与时机无关：把有界重试换成只由事件驱动 (或接受"对固定的 provider 目录合流")，并让工具/provider 撞名时报错而不是吞掉。去掉多余的 `agents` 依赖可让插件在无 agents 的宿主上不必挂起。

- 真实宿主补记 (2026-12-06, `checker/real/run-newround.sh residue`)：停用后 `/modlens/paste`、`/modlens/config` 仍登记，GET 仍由旧处理器答 200；再启用后新实例的登记撞名被吞成告警，答话的仍是旧处理器。见 checker/FINDINGS.md "第三轮审计在真实宿主上的复现"。
