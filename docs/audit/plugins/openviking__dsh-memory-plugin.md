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

## 第一轮审计（按四档的链）：@openviking/dsh-memory-plugin 1.0.1

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `index.mjs` (未打包，多文件)，`name = "openviking-memory"`，`inject = ["agents", "sessions", "tools"]` (`index.mjs:9-10` ✔)；无 provide。启动末尾以 `ctx.plugin` 静态挂两个 dsh 自带包的实例作子插件：`@deepseek-ai/dsh-mcp-client` (stdio 传输，启动本包 `servers/mcp-proxy.mjs`，`mcp.mjs:17-19` ✔，配置 `mcp-env.mjs:21-38` ✔) 与 `@deepseek-ai/dsh-skill-filesystem` (provider 名 `openviking`，`skills.mjs:5,20-22` ✔)；两者经 peerDependencies 从宿主安装解析。`cordis.patch.yml` 插一行 `openviking-memory-runtime`。无客户端。
- 一句话功能：把 OpenViking 记忆服务接进 dsh：会话开始时注入记忆/档案，每步前召回相关记忆追加到消息里，捕获会话事件提交到 OpenViking 服务器，拦截对 `viking://` URI 的普通文件工具调用，并通过 MCP 桥暴露 `mcp__openviking__*` 工具和一组技能。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 直接用的 `ctx.tools`、`ctx.sessions` 在 inject 中。但召回压缩经别的 fiber 读 `llm`：`agent.ctx?.llm` (`compressor.mjs:6` ✔)，`llm` 不在本插件 inject 中 (可改成可选依赖)。子插件 `skill-filesystem` 需要 `skills` (宿主 `skill/skill-filesystem/src/index.ts:46` ✔)，它自己 inject，不算本插件越界。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | **把效应挂到别人的 ctx 上**：`agent/created` 处理器里对每个 agent 执行 `agent.ctx.effect(() => () => end(agent.session))` (`index.mjs:58` ✔)，登记在 agent 的 fiber 上而非本插件的。本插件卸载后这些 effect 仍留在各 agent 上，直到 agent 结束才执行 (届时 `open` 已清空，`end` 为空操作，`index.mjs:40`)。另：`agent.inject(message)` 在 agent 启动时往其输入里塞消息 (`:65`)，属数据层动作。 |
| 1 | L1 | ✓ | `apply` 同步；`resolveConfig` 同步读 `~/.openviking/ovcli.conf`/`ov.conf` (`config.mjs:22`、`shared/credentials.mjs:6-7`)，有界。MCP 桥的首个 `tools/list` 在子插件里，注释说明故意不等待 (`index.mjs:99-103` ✔)。 |
| 1 | L2 | ✓ | spawn 两个子插件，它们只等宿主的 `tools`/`skills`；无 provide，无环。 |
| 2 | R1 | ✓ | `ctx.on` 7 个监听器由 Cordis 收集 (`:49-97` ✔)；"结束所有打开的会话"的 effect 在任何监听器之前登记 (`:41` ✔)；两个 `ctx.plugin` 子插件随本 fiber 撤销 (`mcp.mjs:18`、`skills.mjs:21`)。 |
| 2 | R2 | △ | 每个事件的 `runStage(...)` (OpenViking HTTP、本地队列/状态文件写入) 是游离 promise，记在 `inFlight` Map 里，只由 `session/flush` 等待 (`:26-38`、`:88-90` ✔)；卸载时 effect 只等各会话的 `session/dispose` 收尾 (预算 3000 ms，`host.mjs:65`)，已在途的请求不中止。召回压缩的 `setTimeout` 在 `finally` 清除 (`compressor.mjs:16-19,52-56` ✔)。agent 上的残留 effect 见 S3。 |
| 2 | R3 | △ | MCP 服务名 `openviking` 决定工具名 `mcp__openviking__*` (`config.mjs:11`)，技能 provider 名 `openviking` (`skills.mjs:5`)；按产品名取，但若用户在 dsh 的 MCP 设置里也配了名为 `openviking` 的服务器 (OpenViking 其他接入方式的自然取名)，两边撞名。`agent/pre-step` 以 `{ prepend: true }` 注册并先 `await next()` 再追加 (`:69-79` ✔)，追加位置取决于与其他 prepend 中间件 (例如别的记忆插件) 的相对顺序；`tools/pre-execute` 会拒绝 `bash`/`read`/`write` 等宿主工具对 `viking://` 的调用 (`uri-guard.mjs:6-9`、`host.mjs:13-38`)，`tools/execute` 对 `mcp__openviking__session_history` 绕过 `next` 自己 `tool.execute` (`mcp.mjs:28-47` ✔)。 |
| 2 | R4 | △ | 持久 (保证不覆盖)：OpenViking 服务器上的会话与记忆 (捕获/提交)；本地 `~/.openviking/hook-state` (目录锁 + 心跳 `setInterval`，`finally` 清除，`shared/agent-hook-runtime.mjs:121,164-195` ✔)、`~/.openviking/pending` 重放队列 (`shared/pending-queue.mjs:34`)、日志、召回缓存、档案注入状态 (`shared/profile-inject.mjs:589-590`)。进程：MCP 代理子进程由 `dsh-mcp-client` 子插件启动 (`command: process.execPath`，`ELECTRON_RUN_AS_NODE=1`)，归该子 fiber。模块级 `waiting` Map (`shared/agent-hook-runtime.mjs:130`) 跨重载保留。未见改 `process.env`、`globalThis`。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | △ | 启动分支只看配置 `mcpEnabled` (`:104`)；配置由 `~/.openviking/*.conf` 与 cwd 合成 (`config.mjs:22-45`)，属固定环境探测。宿主版本是否受支持在运行期首个 `agent/created` 才判定 (`:50-55`)，不影响启动登记。 |
| 3 | C3 | ✓ | 监听器、子插件按名/按结构登记，逆与状态无关。 |
| 3 | C4 | ✓ | 不直接 dispose 子插件。 |
| 3 | C5 | ✓ | 启动期不读分发结果。 |

**最高层**：不在模型内 (S3 ✗：`agent.ctx.effect` 把效应挂在 agent 的 fiber 上)。除这一条外，其余各层没有 ✗。
**升级路径**：删掉 `agent.ctx.effect`。本插件已有的 `open` Map 加根 fiber 上的 `endSessions` effect 已覆盖卸载收尾；agent 自身结束改为监听 agent/会话的结束事件 (或宿主提供"agent 结束"事件)，在本插件 fiber 上处理。召回压缩把 `llm` 声明为 (可选) 依赖，而不是从 `agent.ctx` 取。做完回到第 0 层，按现状可直接到第 3 层 (R2/R3/R4/C2 只需标注：游离 HTTP promise、`openviking` 服务名与 prepend 顺序、对固定配置文件合流)。
