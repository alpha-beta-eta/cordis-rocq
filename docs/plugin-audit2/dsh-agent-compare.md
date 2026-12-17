# dsh-agent-compare 3.3.0

上一轮审计 3.3.0，本地没有更新的版本。本轮按格重判，并重新核对了行号。判定与旧审计逐项一致，但结论不同：旧审计在各列都只有 △ 的情况下写"最高层 2"，与它自己的链式规则不一致（大概是把 C2 的"启动可能在登记后失败"当成了挡板）；按本轮规则 △ 允许，到达合流。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `lib/host/index.js`（tsc 产物，未打包）；`inject = ['tools', 'agents']`（`:35` ✔）；无 provide；`commands`、`webServer`+`connection` 走静态 `ctx.inject` 子 fiber（`:489`、`:853` ✔）。`apply` 是 async（`:349` ✔）。客户端 `lib/client.js`（压缩），`inject = ["slots","remote","remote.commands"]`（`:994` ✔）。
- 一句话功能：在主对话里让 2–4 个候选 agent（隔离会话 + git worktree/副本）并行实现同一需求，跑预览与检查，盲选或公开对比后把改动采用进项目。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 宿主未注入读取，全用 `?.` 处理缺席：`subagents`（`lib/host/index.js:352` ✔）、`sandbox`/`commands`/`sessionController`（`:369-371` ✔）、`profileContext`（`:397` ✔）、`workingDirectory`（`:438` ✔）、`sessionController`（`:580`、`:666` ✔）、`llm`（`:673` ✔）；在**别的 agent 的 ctx** 上读 `agentPresets`（`:201` ✔）、`approval`（`:218` ✔）。客户端 `Ve?.get?.("sessions")`（`lib/client.js:994` ✔）。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | △ | 无 `internal/*`、无猴补丁。候选会话的 `setup` 回调在子 agent 的 ctx 上做 `systemPrompt.context(...)` 等登记（`:216-228` ✔）：该 ctx 由 `agents.create` 建、本插件 `handle.dispose()` 回收（`:277` ✔），生命期是"本插件运行 ∩ 该候选会话"。客户端绕过事件 API 直接 `Ve.events.dispatch("emit", …)` 取出监听器手工调用（`lib/client.js:994` ✔），等于替宿主伪造一次 `command/executed` 分发。不是编排者。 |
| B | L1 | ✓ | `await comparer.recover()`（`:434` ✔）只遍历运行记录目录（`lib/core/orchestrator.js:1591-1630` ✔），有限。轮询 `settled()`（`lib/host/index.js:175` ✔）与进度 `setInterval`（`:246` ✔）都在运行期。 |
| B | L2 | ✓ | inject 只有宿主服务，无 provide、无 spawn 插件，无环。 |
| E | R1 | ✓ | 两个 `ctx.on` 中间件、两个 `tools.register`、`comparer.dispose` 均包在 `ctx.effect`（`:375`、`:394`、`:433`、`:451`、`:479` ✔）；`commands.register`、`webServer.register` 在子 fiber 的 `effect` 里（`:491`、`:853` ✔）。`comparer.dispose` 在 `await recover()` 之前登记，recover 抛错时已登记部分可回收。 |
| E | R2 | △ | 运行期效应（候选会话、worktree、预览子进程、安装进程）由私有 `Comparer` 管理：每个 run 有 `AbortController`，卸载时 `dispose()` 统一 abort 并停预览（`orchestrator.js:1674-1700` ✔）。可撤销但不是子 fiber；预览进程在非 Windows 上 `detached: true`（`lib/core/proc.js:119,377` ✔）。 |
| K | R3 | △ | 工具名 `agent_compare_*`、路由前缀、slot id 都带前缀；命令名 `ab`（`lib/host/index.js:492` ✔）很短，可能撞名，未见实际撞名。`system-prompt/assemble`、`agent/pre-step` 中间件链与其他插件的相对次序取决于激活顺序。 |
| E | R4 | △ | 持久状态：`~/.dsh/agent-compare` 运行记录与偏好（`lib/core/run-store.js:12` ✔）、用户仓库下的 git worktree（`lib/core/git.js:186` ✔）、采用时写入项目的文件。临时资源（预览/安装子进程、warm 目录）登记在 Comparer 内，非 fiber；启动 recover 删上次残留的 warm 目录（`orchestrator.js:1593-1597` ✔）。未见进程级全局改动。 |
| T | C1 | ✓ | 无 provide（空真）。 |
| D | C2 | △ | 登记集合固定。runner 按 `agents.create` 是否存在、未注入的 `subagents` 是否存在选一次，两者都没有时抛错（`lib/host/index.js:354-362` ✔）；`agents` 已注入，现代宿主上总走第一支，对固定环境合流。`await recover()` 在已取得归属后出错会重新抛出（`orchestrator.js:1621-1622` ✔），启动在已登记 effect 之后失败，"无失败"前提记 △。 |
| V | C3 | ✓ | 所用的逆都是按名字的登记/监听器注销；recover 改写的是持久记录，不是要撤销的效应。 |
| D | C4 | ✓ | 不直接 dispose 启动时的子 fiber（`handle.dispose()` 是运行期候选会话）。 |
| D | C5 | ✓ | 启动期不读分发结果；中间件只在运行期调用 `next`。 |

**结论**：M △，B ✓，E △，K △，T ✓，D △，V ✓。全部原子都没有 ✗，到达**合流**（各 △ 照旧标注：S1 的可选读取、S3 在自建子 agent ctx 上登记的交集生命期、C2 的启动失败路径）。旧审计记最高层 2（恢复），本轮高一档，原因是判定规则（△ 允许），代码没变。
