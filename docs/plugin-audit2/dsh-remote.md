# dsh-remote 1.6.7

上一轮审计 1.3.1。之后的变化：入口多了一层 `lib/boot.js` → `lib/index.js` → `lib/main.js`，自修复导入从 `boot.js` 挪到 `index.js:5` ✔；webServer 路由改成逐条登记，抛错时已登记的部分仍由子 fiber 的 effect 回收（`http-transport.js:212-240` ✔，issue #227）；新增"记忆"模块（`memory-store.js`、`memory-sync.js`），在 `agent/created` 时往 agent 的 inbox 里 `prepend` 一条回忆消息（`main.js:2302-2324,3941,3945` ✔）。决定性的越界写法都还在：`reloadSelf` 自热重载、`internal/service`、在 agent 的 ctx 上 `tools.restrict`、与 ds-harness-remote 抢 `dshRemote`。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：**是**。入口 `lib/boot.js` 顶层 `await import('./index.js')`（`boot.js:4` ✔），`index.js` 再经 `importWithSelfHeal` 导入 `main.js`（`index.js:5` ✔）。`inject = ['tools','systemPrompt']`（`main.js:176` ✔），`apply` 是 async（`main.js:504` ✔）。provide `dshRemote`（`main.js:5228` ✔）。客户端 `lib/client.js`，`inject = ['slots','locale']`（`client.js:8029` ✔）。
- 一句话功能：SSH 远程工作区。多机管理、本地镜像同步、`rw_*` 远程工具、终端、端口转发、Web 面板路由、项目记忆，另有自更新、自修复与自热重载。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入的 `ctx.get`：`logger`（`main.js:595` ✔）、`jobs`（`1222` ✔）、`llm`（`1454` ✔）、`sessions`（`1722` ✔）、`sandboxPolicy`（`2028` ✔）、`agents`（`3938` ✔）、`commands`（`4101` ✔）、`directoryPicker`（`4285` ✔）、`workspaceRegistry`（`4333` ✔）、`connection`（`http-transport.js:215` ✔），另直接读 `ctx.loader`（`main.js:5127,5184` ✔）。按规则读未注入服务记 △，都可改为可选 inject；旧审计记 ✗，这里不同意，`ctx.loader` 的用途（热重载）在 S3 记。客户端未注入读 `ctx.get('betterSidebar')`（`client.js:4910,6717` ✔）。 |
| M | S2 | ✗ | 键名是字面量，但 **`dshRemote` 仍与 ds-harness-remote 冲突**：本地最新的 ds-harness-remote 0.6.9 也 `ctx.provide("dshRemote", …)`（该包 `dist/index.js:121997` ✔）。本插件把 provide 包在 try/catch 里吞掉错误（`main.js:5226-5233` ✔），谁拿到键取决于激活顺序。 |
| M | S3 | ✗ | **自热重载**：`reloadSelf` 找到自己的 loader 条目，清模块缓存，`entry.fiber.dispose()`，删 `entry.options.disabled` 后 `tree.commit`/`tree.write`，再 `entry.init()`（`update.js:697-738` ✔）；由自动更新 `reload: () => scheduleSelfReload(ctx.loader, 500)`（`main.js:5184` ✔）与更新路由（`routes-update.js:100,124` ✔）触发。**`internal/service` 钩子**：`tui/index.js:99` ✔。**在别人的 ctx 上产生效应**：对每个 agent 取 `agent.ctx.get('tools').restrict({deny})`，句柄存私有 Map，`agent/disposed` 时手工撤销（`main.js:3900-3946` ✔）。模块加载期自修复可能下载 tarball 重写本包文件（`index.js:5`、`self-heal.js:58-63,174` ✔）。客户端猴补丁 `sidebarRight.openTab`/`openTabIn`，有还原（`client.js:7020-7046` ✔）。 |
| B | L1 | ✓ | apply 体内没有顶层 await；唯一的顶层循环遍历静态 `tools` 数组（`main.js:3827-3829` ✔）。周期任务（自更新计时器、auto-push watcher）在 effect 或运行期回调里。自修复在 loader 的模块加载阶段，不在 apply 内。 |
| B | L2 | ✓ | inject 的 `tools`、`systemPrompt` 是宿主服务；子 fiber 等 `webServer`、`terminalController`；provide 的 `dshRemote` 本插件不等待。无环。 |
| E | R1 | △ | 多数登记了：工具 `ctx.tools.register`（`main.js:3828` ✔），路由在 `inner.effect` 里回收（`http-transport.js:236,261` ✔），自更新计时器 `ctx.effect`（`main.js:5188` ✔），restrict 的总回收 effect（`main.js:3948-3951` ✔）。没登记的：`setTimeout(publish, 2000)`（`main.js:5152` ✔，只 `unref`）；`import('./tui/index.js').then(installTui(ctx…))` 在 apply 返回之后才往主 ctx 上登记效应（`main.js:5250-5262` ✔）。 |
| E | R2 | △ | 运行期效应（auto-push watcher 与其计时器 `main.js:1391-1397` ✔、各 agent 上的 restrict）放在长寿 ctx 的私有 Map 里统一回收，不是子 fiber。新增的记忆回忆往 agent inbox `prepend` 消息（`main.js:2322` ✔），没有逆；它属于对话内容，算有意的持久输出，但也是写到别的 agent 上。 |
| K | R3 | △ | 命令名 `remote` 较通用（`main.js:4104` ✔）。`dshRemote` 的撞名记在 S2。工具 `rw_*` 前缀、路由 `/dsh-remote/*` 前缀没问题。 |
| E | R4 | △ | 持久状态：机器注册表、凭据、审计日志、镜像目录、记忆库、更新标记与自更新后的包文件，启动时 `migrateLegacyData()`（`main.js:512` ✔）。临时资源：`term-secret.json` 仍只在下次启动时删（`main.js:536` ✔），dispose 时不删；上面的 `setTimeout`。 |
| T | C1 | △ | `dshRemote` 只在 `createHostApi` 成功且 `ctx.provide` 存在时提供，失败只打日志（`main.js:5195-5236` ✔）。实际几乎总会提供，写法是条件 provide。 |
| D | C2 | ✗ | 启动登记取决于未注入服务在不在：有 `commands` 才注册 `/remote`（`main.js:4101-4102` ✔），有 `agents` 才给已有 agent 装 restrict 并投递回忆（`main.js:3938-3942` ✔）。 |
| V | C3 | ✓ | 所用服务操作是按名字登记或注册监听器（tools、commands、路由、`ctx.on`），restrict 按句柄撤销，逆与状态无关。 |
| D | C4 | ✗ | `reloadSelf` 直接 dispose 自己 loader 条目的 fiber（`update.js:724` ✔）。不是子 fiber，但越过编排边界，S3 已记。 |
| D | C5 | ✓ | 启动期不读有序分发的结果；`system-prompt/assemble` 是运行期 waterfall（`main.js:3959` ✔）。 |

**结论**：M ✗（S2、S3），B ✓，E △，K △，T △，D ✗，V ✓。S3 有 ✗，**不在模型内**，一个点也不到达；越界的核心是对自己 loader 条目的热重载编排、`internal/service`、在 agent 的 ctx 上 restrict。去掉这三项并解决 `dshRemote` 撞名后，E、K 无 ✗，可到"活性 + 恢复"；合流还卡在 D（C2、C4）。与旧审计相同：旧最高层"不在模型内"。
