# @openviking/dsh-memory-plugin 1.0.1

上一轮审计的也是 1.0.1，本地没有更新的版本，发布包未变。本轮重新打开了引用行：内容一致；`resolveConfig` 的范围改正为 `config.mjs:24-46`。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `index.mjs` (未打包)，`name = "openviking-memory"`，`inject = ["agents", "sessions", "tools"]` (`index.mjs:9-10` ✔)；无 provide。启动末尾以 `ctx.plugin` 静态挂两个 dsh 自带包的实例作子插件：`@deepseek-ai/dsh-mcp-client` (stdio，启动本包 `servers/mcp-proxy.mjs`，`mcp.mjs:17-19` ✔，`mcp-env.mjs:19-38` ✔) 与 `@deepseek-ai/dsh-skill-filesystem` (provider 名 `openviking`，`skills.mjs:5,20-22` ✔)。`cordis.patch.yml` 插一行 `openviking-memory-runtime` ✔。无客户端。
- 一句话功能：把 OpenViking 记忆服务接进 dsh：会话开始时注入记忆与档案，每步前召回相关记忆追加到消息里，捕获会话事件提交到 OpenViking 服务器，拦截对 `viking://` URI 的普通文件工具调用，并通过 MCP 桥暴露 `mcp__openviking__*` 工具和一组技能。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 直接用的 `ctx.tools`、`ctx.sessions` 在 inject 中。召回压缩经别的 fiber 读 `llm`：`agent.ctx?.llm` (`compressor.mjs:6` ✔)，`llm` 不在 inject 中 (package.json 把 `@deepseek-ai/dsh-llm` 列为 peer，可改成可选依赖)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | 把效应挂到别人的 ctx 上：`agent/created` 处理器里对每个 agent 执行 `agent.ctx.effect(() => () => end(agent.session))` (`index.mjs:58` ✔)，登记在 agent 的 fiber 上。本插件卸载后这些 effect 仍留在各 agent 上，到 agent 结束才执行 (那时 `open` 已清空，`end` 为空操作，`index.mjs:40` ✔)，所以实际无害，但照规则仍越出模型。 |
| B | L1 | ✓ | `apply` 同步；`resolveConfig` 同步读 `~/.openviking/ovcli.conf`/`ov.conf` (`config.mjs:24-46` ✔，`shared/credentials.mjs:6-7` ✔)，有界。MCP 桥的首个 `tools/list` 在子插件里，注释说明故意不等待 (`index.mjs:99-106` ✔)。 |
| B | L2 | ✓ | spawn 两个子插件，它们只等宿主的 `tools`/`skills`；无 provide，无环。 |
| E | R1 | ✓ | 7 个 `ctx.on` 由 Cordis 收集 (`index.mjs:49-97` ✔)；"结束所有打开的会话"的 effect 在监听器之前登记 (`index.mjs:41` ✔)；两个 `ctx.plugin` 子插件随本 fiber 撤销 (`mcp.mjs:18` ✔，`skills.mjs:21` ✔)。 |
| E | R2 | △ | 每个事件的 `runStage(...)` (HTTP 与本地队列/状态文件写入) 是游离 promise，记在 `inFlight` 里，只由 `session/flush` 等待 (`index.mjs:26-38,88-90` ✔)；卸载时只等各会话的 `session/dispose` 收尾 (预算 3000 ms，`host.mjs:65` ✔)，在途请求不中止。召回压缩的定时器在 `finally` 清除 (`compressor.mjs:16-19,51-55` ✔)。 |
| E | R4 | △ | 持久：OpenViking 服务器上的会话与记忆；本地 `~/.openviking/hook-state` (目录锁加心跳 `setInterval`，`finally` 清除，`shared/agent-hook-runtime.mjs:121,184,193` ✔)、`~/.openviking/pending` 重放队列 (`shared/pending-queue.mjs:34` ✔)、档案注入状态 (`shared/profile-inject.mjs:589-590` ✔)。MCP 代理子进程由 `dsh-mcp-client` 子插件启动，归该子 fiber。模块级 `waiting` Map (`shared/agent-hook-runtime.mjs:130` ✔) 跨重载保留。 |
| K | R3 | △ | MCP 服务名 `openviking` 决定工具名 `mcp__openviking__*` (`config.mjs:11` ✔)，技能 provider 名 `openviking` (`skills.mjs:5` ✔)；用户在 dsh 的 MCP 设置里也配一个叫 `openviking` 的服务器时两边撞名。`agent/pre-step` 以 `{ prepend: true }` 注册、先 `await next()` 再追加 (`index.mjs:69-79` ✔)，追加位置取决于与其他 prepend 中间件的相对顺序；`tools/pre-execute` 拒绝宿主文件工具对 `viking://` 的调用 (`uri-guard.mjs:6-9` ✔，`host.mjs:13-36` ✔)；`tools/execute` 对 `session_history` 绕过 `next` 自己执行 (`mcp.mjs:28-47` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | △ | 启动分支只看配置 `mcpEnabled` (`index.mjs:104` ✔)，配置由 `~/.openviking/*.conf` 与 cwd 合成，属固定环境探测。宿主版本是否受支持在运行期首个 `agent/created` 才判定 (`index.mjs:50-55` ✔)。 |
| D | C4 | ✓ | 不直接 dispose 子插件。 |
| D | C5 | ✓ | 启动期不读分发结果。 |
| V | C3 | ✓ | 监听器、子插件按身份登记，逆与状态无关。 |

## 结论

- 各原子最差：M ✗，B ✓，E △，K △，T ✓，D △，V ✓。
- 极大点：**不在模型内** (S3 ✗，只此一条：`index.mjs:58` 的 `agent.ctx.effect`)。
- 与上一轮比：上一轮最高层"不在模型内"，相同。删掉这一行 (卸载收尾已由根 fiber 上的 `endSessions` 覆盖) 后其余原子都没有 ✗，按格直接到合流。
