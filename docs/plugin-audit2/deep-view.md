# deep-view 0.1.2

上一轮审计的也是 0.1.2，本地没有更新的版本，发布包未变，引用行逐一重开核对过。与上一轮的判定有一处不同：S1 由 ✗ 改为 △。唯一的未注入读取是有意的可选读取，按两轮共同的规则 ("读未注入的服务一律记 △") 应记 △；上一轮表中记 ✗、结论里又按 △ 处理，前后不一。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `index.js`：`name='deep-view'`，`inject=['tools','connection','sessionController','sessions']`，`apply` 只调 `install(ctx, config)` (`index.js:6-11` ✔)；无 provide。客户端 `client.js`：`inject=["slots","uiConversation","locale"]` (`client.js:2744` ✔)。bundle patch 插入条目 `deep-view` ✔。
- 一句话功能：注册 `show_view` 工具，让 agent 在聊天里画图表、表格、表单；交互式视图把待答记录存盘，用户在卡片上作答后经 `/api/deep-view` 路由作为下一条用户消息送回会话。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 1 处未注入读取：工具执行时 `ctx.get('agents')` (`src/host/install.js:36` ✔)，缺失时放行，是有意的可选读取。上一轮记 ✗，本轮按规则改为 △。客户端无未注入读取。 |
| M | S2 | ✓ | 不 provide。 |
| M | S3 | ✓ | 无 `internal/*`、猴补丁、`ctx.plugin`。客户端往 `document.head` 加的 style 在 effect 撤销时移除 (`client.js:2753-2765` ✔)。 |
| B | L1 | ✓ | `install` 同步、无循环；唯一的重试是作答时 `rename` 至多 6 次 (`src/host/files.js`)，在运行期。 |
| B | L2 | ✓ | 只 inject 4 个宿主服务，无 provide、无 spawn。 |
| E | R1 | ✓ | `ctx.tools.register` 由宿主挂到调用者 fiber；`ctx.on('session/event')` 由 Cordis 登记 (`install.js:86-91` ✔)；路由 `connection.fetch.register` 包在 `ctx.effect` 里 (`install.js:136-146` ✔)。注册抛错被吞时没有残留。 |
| E | R2 | ✓ | 处理器只读写 `pending.json`、`followup` 一条用户消息并 `sessions.flush` (`install.js:116-119` ✔)。前者有意持久，后者是功能本身。没有挂在长寿上下文上的计时器或监听器。 |
| E | R4 | △ | 有意持久：`$DSH_HOME/deep-view/pending.json` (或 `config.home`) (`install.js:28` ✔，`src/host/pending.js:1-2,9` ✔)。临时资源：写临时文件成功而替换失败时留下 `pending-<pid>-<ts>.tmp` (`pending.js:25-27` ✔)，小问题。`process.env.DSH_HOME` 只读。 |
| K | R3 | ✗ | 工具名 `show_view` 是通用名，旧版 DS Bot (≤ 0.2.3) 也在全局注册同名工具，撞名时本插件的工具静默不登记 (`install.js:75-82` ✔，`README.md:5,19` ✔)。路由、slot id、事件 kind 带前缀 (`client.js:2378,2647,2769,2775` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | `ctx.tools.register` 包在 try/catch 里 (`install.js:78-82` ✔)：别的插件先登记了全局 `show_view` 时，本插件照常激活但不登记工具，启动结果取决于激活顺序。客户端每步包在 `step` 的 try/catch 里 (`client.js:2746-2752` ✔)，失败只打日志。 |
| D | C4 | ✓ | 不 spawn 子 fiber。 |
| D | C5 | ✓ | 启动期不分发。 |
| V | C3 | ✓ | 工具、监听器、路由、slot、事件定义都按名或句柄撤销，与状态无关。 |

## 结论

- 各原子最差：M △，B ✓，E △，K ✗，T ✓，D ✗，V ✓。
- 极大点：**活性**；不与旧版 DS Bot 同装时 K 为 ✓，到**活性 + 恢复**。合流卡在 D (撞名时静默不登记)。
- 与上一轮比：上一轮"2 (不与旧版 DS Bot 同装时)"，按格的结果相同。
