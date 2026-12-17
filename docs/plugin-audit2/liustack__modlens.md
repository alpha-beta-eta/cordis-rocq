# @liustack/modlens 3.27.6

上一轮审计的也是 3.27.6 ([plugin-audit/liustack__modlens.md](../plugin-audit/liustack__modlens.md))，本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对，判定不变。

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
