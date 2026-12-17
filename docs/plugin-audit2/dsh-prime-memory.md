# dsh-prime-memory 0.31.0

上一轮审计 0.26.72。0.26.72 → 0.31.0：`dist/index.js` 从 888 行到 955 行，新增房间登记、记忆来源、召回反馈、过时播报、md 投射账本等存储，各自在 `apply` 里 `await init()`。与生命周期有关的写法没有变：两处 `internal/service` 钩子仍在 (`dist/settings.js:273` ✔，`dist/stats.js:402` ✔)；仍直接 `import` collector 包并开它的投影库 (`dist/clients/drsc-inproc.js:23,37,89-90` ✔)；主要资源仍只由 `apply` 末尾的一个 `ctx.effect` 释放 (`dist/index.js:932-954` ✔)。小的改进：图谱预热的延迟定时器现在在末尾 effect 里清掉 (`:935-936` ✔)；上一轮记的 `webStartup`/`webRuntime` 直接属性读取已不在 `index.js` 中。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `dist/index.js`，`name = 'dsh-memory-plugin'`，`inject = ['llm', 'tools', 'systemPrompt', 'connection', 'webServer']` (`dist/index.js:81,92` ✔)；不 provide。`cordis.patch.yml` 插入条目 `dsh-memory` ✔；`dsh.pluginDependencies = ["dsh-reference-session-collector"]` (`package.json:32-34` ✔)。客户端 `dist/client.js` (`__ModuleLoader__` 包装)。
- 一句话功能：L0–L3 分层蒸馏记忆：捕获对话、抽取原子记忆、场景与画像，每步前自动召回注入；本地 SQLite 加本地或远程嵌入 (子进程/Worker)，外部记忆驱动推拉同步，一组 `memory_*` 工具与 `/dsh-memory/rpc` 管理接口。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✗ | 未注入读取 (单看记 △)：`settings` (`dist/settings.js:222` ✔，另有 `ctx.inject(['settings'])` 并存 `:127,197` ✔)、`agents` (`dist/hooks/recall.js:753` ✔)、`agentDefaultModel` (`dist/llm.js:72` ✔，`dist/stats.js:1868,2969` ✔)、`webServer` 的当前实例 (`dist/stats.js:307` ✔)。记 ✗ 的原因是绕过服务模型读别的插件：动态 `import("dsh-reference-session-collector")` 并在模块级打开它的投影库 (`dist/clients/drsc-inproc.js:23,37,89-90` ✔)，不经任何服务键。 |
| M | S2 | ✓ | 不 provide。 |
| M | S3 | ✗ | `internal/*` 钩子两处：`ctx.on('internal/service', …)` 监视 `settings` 上下线后重挂设置 (`dist/settings.js:273-285` ✔)，监视 `webServer` 实例替换后重挂路由 (`dist/stats.js:402-412` ✔)。客户端 `MutationObserver` 改侧栏 (`dist/client.js:40470` ✔)。 |
| B | L1 | △ | 启动是一长串 `await` (建目录、清孤儿 tmp、开库、十余个 store 的 `init`、嵌入源解析、`createMemoryBackend` 起 Worker，`dist/index.js:119-700` ✔)，对固定数据目录有界，耗时随数据量增长；启动尾部的后台重嵌 `void (async …)` (`:468,509` ✔) 只靠 `disposed` 标志取消。 |
| B | L2 | ✓ | inject 只有宿主服务；对 collector 的依赖不经服务键，不造成 PENDING 环。 |
| E | R1 | ✗ | 主要资源 (嵌入管理器、下载器、后端 Worker、外部驱动、L0 冲刷、图谱库) 只由末尾的一个 `ctx.effect` 释放 (`:932-954` ✔)；在它之前有二十余处 `await` (`:601,630,635,638,660,683,687,692,695,700` 等 ✔)，任何一处抛错，已建的 Worker (`:630` ✔)、子进程、计时器都泄漏 (`db.close` 有单独登记 `:194` ✔)。`commands` 子 fiber 里惰性打开的只读 `DatabaseSync` 从不关闭 (`:199-212` ✔)。 |
| E | R2 | △ | 外部驱动子进程、运行时安装、本地嵌入 fork/Worker 都有超时或 dispose，但经插件对象手工回收，不是子 fiber。模块级 `storeHandle` (`dist/clients/drsc-inproc.js:37` ✔) 从不关闭；`initTraceStore` 的模块单例卸载时不 `resetTraceStore` (`dist/index.js:192` ✔，`dist/store/trace.js:135-139` ✔)。 |
| E | R4 | △ | 有意持久：`$DSH_HOME/memory` 下 `memory.db`、场景、画像、追踪、日志、嵌入模型与运行时缓存，外部记忆服务上的推送。临时资源泄漏见 R1、R2。 |
| K | R3 | △ | 工具名 `memory_search`、`memory_add`、`conversation_search` 等通用名 (`dist/tools/index.js:202,583,1060` ✔)，与其他记忆插件撞名的可能高，尚未找到实际撞名；RPC 前缀 `/dsh-memory/rpc` (`dist/stats.js:172` ✔) 不带包名。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动分支依赖文件系统 (`storageOk` 决定是否注册捕获钩子，`dist/index.js:117-128,678-679` ✔) 与网络、模型可用性 (固定环境)；但设置挂接看 `settings` 此刻是否在、是哪一代接口 (`dist/settings.js:197-270` ✔)，路由看 `webServer` 此刻实例 (`dist/stats.js:307` ✔)，再靠 `internal/service` 补挂，依赖时机。 |
| D | C4 | ✓ | 不直接 dispose 子 fiber。 |
| D | C5 | ✓ | 未见启动期读取 emit/waterfall 结果 (`dist/index.js` 无 `emit(`/`waterfall(`/`bail(` ✔)。 |
| V | C3 | △ | 登记类操作逆与状态无关；启动期对数据库的迁移与标记无逆，属持久状态。`settings.installSection(ctx, …)`/`settings.register` 在根 ctx 上调用 (`dist/settings.js:227,251`)，逆看不到。 |

## 结论

- 各原子最差：M ✗，B △，E ✗，K △，T ✓，D ✗，V △。
- 极大点：**不在模型内** (S3 ✗)。
- 与上一轮比：上一轮最高层"不在模型内"，相同。去掉 `internal/service` 与对 collector 的直接 import 后到活性；恢复仍卡在 R1 (末尾统一登记)。
