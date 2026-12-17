# dsh-pet 0.4.12

上一轮审计 0.4.9。之后的变化：`apply` 又往模块级注册表里加了几个不留 disposer 的内置实现：4 个余额服务商 `ensureOpencodeGoProvider`/`ensureCommandCodeProvider`/`ensureDeepseekOfficialProvider`/`ensureDeepseekAccountProvider`（`src/host/index.ts:128-131` ✔），以及长期记忆实现 `ensurePowerContextMemory`（`:165` ✔，`src/host/memory/powercontext.ts:201-204` ✔），连同原有的 4 个语音实现（`:135-148` ✔），都是"已有同 id 就跳过"，闭包捕获首次激活的 `ctx`。新增路由（记忆、页面可见性、聚焦浏览器、在文件管理器中显示，后者起一个 opener 子进程，`src/host/reveal.ts:101-105` ✔）。其余结构不变：宿主 inject 列表、`petApi7340`、软读、Helper 在效应外启动、客户端猴补丁 `commandUi.candidates`。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `lib/index.js`（bundle），源码随包发布于 `src/`，下文按源码引用。`inject=['webServer','agentDefaultModel','credentials','llm','commands','connection']`（`src/host/index.ts:49` ✔），`apply`（`:57` ✔）；provide `petApi7340`（`src/host/plugin/setup.ts:212` ✔）。客户端 `src/client/app.ts`：`inject=['slots','locale','connection','remote','remote.commands','commandUi']`（`:73` ✔），页面容器里也 provide `petApi7340`（`:87` ✔）。另有 `bin` 独立模式，不在本次范围。
- 一句话功能：桌宠。宿主侧提供 `/dsh-pet-7340` 前缀路由、`/balance` `/pet` `/chat` 命令、余额/碎碎念/待办轮询、会话事件 → 工作状态与通知、长期记忆，并拉起 Electron 桌面 Helper 子进程；客户端画 overlay、设置页、侧栏对话。

文中路径相对包根。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 宿主 5 个未注入名字，全经软读 `get(name,false)`：`standaloneAi`/`speechToText`/`attachments`/`shutdownApp` 经 `optionalService`（`src/host/plugin/setup.ts:137-141` ✔；用处 `:145,150,157`、`src/host/index.ts:136`、`routes/attachment.ts:25`、`routes/chat.ts:147`、`routes/desktop.ts:32` ✔），`deepseekAccount`（`src/host/plugin/balance-poll.ts:115` ✔）。客户端：`uiWorkspace`、`sessions`（`src/client/app.ts:107,111` ✔）、`shortcuts`（`app-shortcut.ts:115` ✔）、`sidebarRight`/`sidebarRightTabs`（`chat/register.ts:65,82` ✔），`get` 作为函数传出（`baifan.ts:66` ✔）。按本轮规则记 △（旧审计记 ✗）。 |
| M | S2 | △ | `petApi7340` 字面量、无条件，后缀防撞名；清单无 provide 元数据。宿主与客户端同名 provide，分属两个容器（注释 `setup.ts:209` ✔）。 |
| M | S3 | 宿主 ✓ / 客户端 ✗ | 宿主：无 `internal/*`、无猴补丁、无 `ctx.plugin`；`ctx.emit(ctx.webServer,'webserver/entry-url',…)`（`src/host/plugin/desktop/site-url.ts:26` ✔）是普通分发。客户端：猴补丁 `commandUi.candidates`（`src/client/command-faces.ts:32,58,61` ✔），有条件还原；设置页导航图标经 `MutationObserver` 改 DOM（`nav-icon.ts:142` ✔）。 |
| B | L1 | △ | `apply` 同步有界。但末尾 `startHelper()`（`src/host/index.ts:292` ✔）在效应外起了：500ms 端口等待重试，无次数上限、只打日志（`desktop/spawn.ts:85-99` ✔）；Electron 下载（`spawn.ts:195` ✔）；Helper 崩溃重启（`helper/child.ts:189` ✔）。应算 Active 期间的反应。其余轮询都在 `ctx.effect` 内（`loops.ts:79,121,268`、`todo-reminders.ts:142` ✔）。 |
| B | L2 | ✓ | 只 inject 6 个宿主服务，provide 1 个，无 spawn；无环。 |
| E | R1 | ✗ | 已登记：路由（`http-route.ts:73-75` ✔）、3 个命令（`command-*.ts`）、会话监听（`session-watch.ts:180,316` ✔）、轮询、卸载清理（`lifecycle.ts:31-43` ✔）。未登记：`setCityProvider(...)` 改模块级回调（`src/host/index.ts:100` ✔）；`setDefaultLogger(log)`（`setup.ts:117` ✔）；4 个余额、4 个语音、1 个记忆的内置实现写进模块级注册表，不留 disposer（`index.ts:128-148,165` ✔），且见已有就跳过（`balance/providers/deepseek-account.ts:97-99` ✔、`voice/builtin-edge.ts:40-42` ✔、`memory/powercontext.ts:202` ✔）：模块实例跨重载保留时，闭包里是第一次激活的 `ctx`。本版比旧审计多了 5 处同类登记。 |
| E | R2 | △ | 会话监听的计时器按会话存 Map，在效应拆除时清（`session-watch.ts:307,359` ✔）；轮询以 `disposed` 标志收尾。`petApi7340.*.register` 返回裸 disposer（`balance/registry.ts:20-22` ✔），第三方的登记不会自动挂到调用者 fiber 上。新路由的 opener 子进程不挂 fiber（`reveal.ts:105` ✔，用户触发、即时退出）。 |
| K | R3 | △ | 路由前缀 `/dsh-pet-7340`、服务名 `petApi7340` 已防撞。命令名 `chat`、`balance`、`pet`（`command-chat.ts:32`、`command-balance.ts:27`、`command-pet.ts:27` ✔）是通用名，可能撞名，未见实际撞名。余额/语音/记忆注册表按 id 互斥，重复则抛（`balance/registry.ts:22` ✔、`chat-memory-provider.ts:170` ✔）。 |
| E | R4 | △ | 持久状态：`$DSH_HOME/dsh-pet/` 下配置、宠物、日志、待办、对话记忆、语音缓存；启动时把 `main-config.json` 一次性改名为 `.jsonc`（`config/read.ts:25` ✔）。进程级：应用模式下写 `process.env.DSH_PET_PETS` 并调 `globalThis.__dshPetRebuildUi`（`desktop/sync.ts:41-42` ✔，仅独立模式）。外发网络：配置了 PowerContext 时访问用户自建的记忆服务。临时资源泄漏：R1 的模块级注册表与回调；卸载不能中止 Electron 下载。旧审计此格记"—"，这里补判 △。 |
| T | C1 | ✓ | `petApi7340` 在 `createHostSetup` 中无条件 provide（`setup.ts:212` ✔）。 |
| D | C2 | ✗ | `startHelper` 的分支取决于配置文件、`DISPLAY`/`WAYLAND_DISPLAY`（`spawn.ts:177` ✔）、Electron 文件是否存在、`webServer.port` 是否已就绪（时机，`spawn.ts:85-99` ✔），以及 `connection.authenticatedUrl` 是否存在（`site-url.ts:22` ✔）。`ensure*` 是否登记取决于注册表里是否已有同 id（先前激活或第三方先到），与激活顺序有关。 |
| V | C3 | △ | 路由、命令、监听按名字/句柄撤销，与状态无关。`setCityProvider`、`setDefaultLogger` 是"设为 v"且没有逆；补逆只能是"恢复旧值"，状态相关。 |
| D | C4 | ✓ | 不 spawn 子 fiber。 |
| D | C5 | △ | 端口已就绪时 `launchHelper` 同步 `ctx.emit` 并读取收集到的 entries（`site-url.ts:25-27` ✔）；结果只进 Helper 的环境变量，不决定登记内容。 |

**结论**：宿主 M △，B △，E ✗（R1），K △，T ✓，D ✗（C2），V △。宿主到达**活性**；恢复被模块级注册表与回调的未登记挡住（本版又多了 5 处），合流还卡在 Helper 启动分支依赖时机。客户端 S3 ✗（猴补丁 `commandUi.candidates`），**不在模型内**。与旧审计相同：旧最高层"宿主 1；客户端不在模型内"。
