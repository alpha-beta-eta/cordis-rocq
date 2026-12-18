# dsh-onebot-qq 0.11.2

上一轮审计 0.11.0。0.11.0 → 0.11.2 的差别 (逐文件 diff 过) 都不改变判定：
- 新增消息格式 `promptStyle` (tag/plain) 与 `qq_napcat_api` 的放行规则 `napcatApiAllow`/`napcatApiFileRoots`，后者在 `apply` 时写模块级变量 `rules` (`lib/napcat-api.js:98-102` ✔，`lib/index.js:376` ✔)，与原有的 `setFaceStyle`、`configureSendSegments` 同类。
- 新增 STT 引擎 `dsh`：调用时按名读未注入的 `speechToText` (`lib/index.js:441-451` ✔，`lib/stt.js:263` ✔)，注释说明是有意不放进 inject 的可选服务。
- 删除了语音转写的 `steerTranscript` 路径；`interceptBusyTurn` 多传一个结构化的 `message`。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，两个宿主条目加一个客户端 (`cordis.patch.yml` 插入 `dsh-onebot` 与 `onebot-settings-remote`)。主条目 `lib/index.js`：`inject = [tools, systemPrompt, agents, sessions, agentDefaultModel, agentPresets, sessionPersistence, workspaceRegistry, commands, llm]` (`lib/index.js:58` ✔)，无 provide；启动体是 `apply` (`:366` ✔) 加一个 async `ctx.effect` (`:619-654` ✔)。设置条目 `lib/settings-remote.js`：`TypertRemoteService` 子类，`static inject = ['configEditor','profileContext']`，provide `onebotSettings` (`lib/settings-remote.js:50,577-584` ✔；协议包缺失时降级为同名普通服务 `:606-611` ✔)。客户端 `lib/client.js`：`inject = ['slots','locale','remote']`。
- 一句话功能：经 OneBot 11 (NapCat) 把 QQ 私聊、群聊桥接到 dsh，每个 QQ 会话一个 agent，按 agent scope 注入平台提示词与 `qq_*` 工具；另有可从设置页改写自身 loader 配置的 Remote。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取都是有意的可选依赖、try/catch 归一为 undefined：`sessionTitle` (`lib/index.js:64-72` ✔)、`userQuestions` (`lib/ask-tool.js:21` ✔)、`loader` (`lib/index.js:499` ✔，只 `await loader.await()`)、新增的 `speechToText` (`:446` ✔)、设置条目的 `workspaceRegistry` (`lib/settings-remote.js:355` ✔)。客户端 `ctx.get('remote.onebotSettings')` 读自己刚 `$mount` 的服务 (`lib/client.js:2361` ✔)。 |
| M | S2 | ✓ | 只有 `onebotSettings` 一个 provide，字面量 (`lib/settings-remote.js:50` ✔)。 |
| M | S3 | △ | 无 `internal/*`、无猴补丁。(1) `qq_*` 工具、`channel:dsh-onebot` 提示段、`user-questions/request` 监听器登记在宿主 agents 服务创建的 `agentCtx` 上 (`lib/bridge.js:1440-1466` ✔)，由宿主 setup 回调契约许可，寿命随 agent。(2) 设置 Remote 的 `updateSettings` 经 `configEditor.edit` 改写 `dsh-onebot` 的 loader 条目配置 (`lib/settings-remote.js:527-535` ✔)，只在值不同时写 (`:526` ✔)，由用户请求触发：经 loader 条目的编排，按编排者扩展在模型内。 |
| B | L1 | ✓ | `bridge.start()` 只挂监听并加载映射 (`lib/bridge.js:267-300`)；`connection.start()` 不阻塞；重连 (默认上限 100，`lib/index.js:102` ✔)、心跳、自愈都是定时器驱动，属 Active 期反应。 |
| B | L2 | ✓ | inject 全是宿主服务；`onebotSettings` 只被客户端消费，无环。 |
| E | R1 | ✓ | 启动期副作用集中在一个 async `ctx.effect`，返回 disposer 依次停 inject 通道、bridge、connection；中途抛错时先回滚已启动部分再重抛 (`lib/index.js:619-654` ✔)。 |
| E | R2 | △ | 运行期效应手工簿记：每个 QQ 会话的 agent handle 放进 registry，`stop()` 统一 dispose (`lib/registry.js:220,1324-1334` ✔)；打字指示 `setInterval` 挂在 chat 对象上 (`lib/bridge.js:1507` ✔)。可回收，但单个会话不能经 Cordis 单独撤销。 |
| E | R4 | △ | 有意持久：`$DSH_HOME/media/onebot` (`lib/index.js:75-80` ✔)、会话映射、退役会话、deferred 投递、上下文尾巴、诊断包、loader 配置改写。临时资源：STT 子进程有超时 (`lib/stt.js:83` ✔)；`/version` 同步 `execFileSync('git')` (`lib/commands.js:1354` ✔)。模块级：`setFaceStyle`、`configureSendSegments`、`configureNapcatApi` 在 `apply` 时写模块变量 (`lib/index.js:371-376` ✔)，跨重载残留但每次 apply 覆盖。 |
| K | R3 | △ | `qq_*` 工具带前缀，登记在 agent scope。`ask_user_question` 故意与宿主工具同名，已存在则跳过 (`lib/ask-tool.js:181-188` ✔)，结果取决于 preset 与本插件谁先登记。反向模式监听端口 8643 (`lib/index.js:96` ✔) 是进程外共享资源。 |
| T | C1 | ✓ | 主条目无 provide；设置条目构造即 provide，无条件 (协议在位与否只换基类)。 |
| D | C2 | △ | 宿主：启动分支只依赖配置；`installChannelScope` 在 agent 创建时执行；可选服务按调用惰性读取，不进入启动分支。映射与退役会话从磁盘加载决定恢复哪些 agent (`lib/bridge.js:286-296`)，对固定环境合流。客户端 ✗：侧栏两个 slot 是否注册取决于启动时 `remote.getSettings()` 的网络结果 (`lib/client.js:2370-2387` ✔)。 |
| D | C4 | ✓ | 不 dispose 启动时 spawn 的子 fiber；不调用 `ctx.plugin`。 |
| D | C5 | ✓ | 启动期不读分发结果；`user-questions/request` 只在运行期参与。 |
| V | C3 | ✓ | 所用服务操作按名登记 (tools、提示段、`ctx.on`)，逆与状态无关。`configEditor.edit` 是改值型操作，在请求处理器里，属编排，不属启动程序。 |

## 结论

- 各原子最差 (宿主)：M △，B ✓，E △，K △，T ✓，D △，V ✓。
- 极大点：宿主**合流** (全部带 △：可选依赖、按会话的手工簿记、`ask_user_question` 撞名靠跳过、对固定环境合流；设置条目按编排者扩展计)。客户端 D 为 ✗，到**活性 + 恢复**。
- 与上一轮比：上一轮最高层 1 (当时把设置条目的编排当作卡在第 1 层；按扩展重新分层时已改为 3)。按格判定宿主到合流，与扩展重新分层的结论一致；0.11.2 的改动不影响判定。

## 第一轮审计（按四档的链）：dsh-onebot-qq 0.11.0

- 是否 Cordis 插件：是，两个宿主条目 + 一个客户端 (`cordis.patch.yml` insert `dsh-onebot` 与 `onebot-settings-remote`)。
  - 主条目 `lib/index.js`：`name='dsh-onebot'`，`inject = [tools, systemPrompt, agents, sessions, agentDefaultModel, agentPresets, sessionPersistence, workspaceRegistry, commands, llm]` (`lib/index.js:55` ✔)，无 provide。启动体是 `apply` + 一个 async `ctx.effect` (`lib/index.js:357`, `:592-624` ✔)。
  - 设置条目 `lib/settings-remote.js`：`TypertRemoteService` 子类，`static inject = ['configEditor','profileContext']`，provide `onebotSettings` (`lib/settings-remote.js:569-575` ✔；协议包缺失时降级为同名普通服务 `:600-603`)。
  - 客户端 `lib/client.js`：`inject = ['slots','locale','remote']`，注册设置面板与侧栏入口 (`lib/client.js:2320-2367` ✔)。
- 一句话功能：经 OneBot 11 (NapCat) 正向/反向 WebSocket 把 QQ 私聊/群聊桥接到 dsh，每个 QQ 会话一个 agent，按 agent scope 注入平台提示词与 `qq_*` 工具；外加可从设置页改写自身 loader 配置的 Remote。

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取均为有意的可选依赖且 try/catch 归一为 undefined：`sessionTitle` (`lib/index.js:61-70` ✔)、`userQuestions` (`lib/ask-tool.js:18-27` ✔，在 agent scope 上读)、`loader` (`lib/index.js:474` ✔，只 `await loader.await()`)、设置条目里 `workspaceRegistry` (`lib/settings-remote.js:345` ✔)。客户端 `ctx.get('remote.onebotSettings')` 读自己刚 `$mount` 的动态服务 (`lib/client.js:2338-2339` ✔)。均可改为可选 inject (`inject: { optional: [...] }`)，语义不变。 |
| 0 | S2 | ✓ | 只有 `onebotSettings` 一个 provide，字面量 (`lib/settings-remote.js:50`, `:572` ✔)；主条目不 provide。命名空间带插件前缀，未见冲突。 |
| 0 | S3 | △ | 无 `internal/*`、无猴补丁。两点越界：(1) `qq_*` 工具、`channel:dsh-onebot` 提示词段、`user-questions/request` 监听器登记在宿主 agents 服务创建的 `agentCtx` 上 (`lib/bridge.js:1449-1473` ✔)，由宿主的 setup 回调契约许可，寿命随 agent handle 而非本插件 fiber；(2) 设置 Remote 的 `updateSettings` 经 `configEditor.edit` 改写 `dsh-onebot` 的 loader 条目配置并要求重启 (`lib/settings-remote.js:52`, `:500-535` ✔)——这部分是编排者行为 (改 loader 条目)，属编排者义务，由用户请求触发，不在启动期。 |
| 1 | L1 | ✓ | 启动体有界：`bridge.start()` 只挂监听、把映射加载作为未 await 的 promise (`lib/bridge.js:268-303` ✔)；`connection.start()` 明确"不阻塞"，反向模式开端口、正向模式 `void connectForwardOnce()` (`lib/connection.js:152-164` ✔)；重连 (`reconnectMaxAttempts` 可为 0=无限，`lib/index.js:99`)、心跳、自愈、inject 轮询都是定时器驱动，属 Active 期反应。 |
| 1 | L2 | ✓ | inject 全是宿主服务；主条目不 provide；设置条目 provide `onebotSettings` 只被客户端消费，无环、不依赖后代。 |
| 2 | R1 | ✓ | 启动期副作用集中在一个 async `ctx.effect`，返回 disposer 依次停 inject 通道/bridge/connection；启动中途抛错时手动回滚已启动部分再重抛 (`lib/index.js:592-624` ✔)。`ctx.on('session/event'|'session/flush')` 本身被 fiber 收集，且 `stop()` 再显式 off (`lib/bridge.js:276-281`, `:306-315` ✔)。 |
| 2 | R2 | △ | 运行期效应不走子 fiber，而是手工簿记：每个 QQ 会话 `agents.create/resume` 得到的 handle 放进 registry Map，`bridge.stop()→registry.stop()` 统一 dispose (`lib/registry.js:220`, `:329-343`, `:591` ✔)；打字指示 `setInterval` 挂在 chat 对象上、`.unref()` (`lib/bridge.js:1513` ✔)，撤回/合并/防抖定时器同样手工清理。功能上可回收，但单个会话不能经 Cordis 单独撤销；`ask_user_question` 注册失败时返回 undefined (被宿主同名工具抢先) (`lib/ask-tool.js:180-189` ✔)。改为每会话 `ctx.plugin`/`ctx.effect` 即可满足。 |
| 2 | R3 | △ | 工具名 `qq_send_*`/`qq_napcat_api`/`qq_group_history` 带前缀，登记在 agent scope，冲突面小；`ask_user_question` 故意与宿主工具同名，靠"已存在则跳过"处理 (`lib/ask-tool.js:186-188` ✔)，结果取决于 preset 与本插件谁先登记——相遇不受控。反向模式监听端口 8643 (`lib/index.js:93`) 是进程外共享资源，可能与其他实例撞端口 (有 EADDRINUSE 重试)。 |
| 2 | R4 | △ | 持久状态 (保证不覆盖)：媒体目录 `$DSH_HOME/media/onebot` (`lib/index.js:73-79`)、会话映射/退役/可切换会话 JSON (`lib/registry.js:698`, `:855`, `:917`)、deferred 投递持久化 (`lib/deferred.js:382`)、上下文尾巴 (`lib/chat-tails.js:140`)、trace/inbound 记录、诊断包导出 (`lib/health.js:216`)、loader 配置改写。临时资源：STT 子进程按调用 `spawn` 并有超时 (`lib/stt.js:83-87`)；`/version` 命令同步 `execFileSync('git', ...)` (`lib/commands.js:1336`)；均为运行期短命资源，未见泄漏。进程级/模块级：`setFaceStyle`、`configureSendSegments` 在 `apply` 时写模块级变量 (`lib/index.js:362-365` ✔)，跨重载残留但每次 apply 覆盖；`process.env` 只读 (`DSH_HOME`/`PATH`/`HOME`)。 |
| 3 | C1 | ✓ | 主条目无 provide。设置条目构造即 provide，无条件 (协议在位与否只换基类，名字相同)。 |
| 3 | C2 | △ | 宿主端：启动分支只依赖配置 (mode、traceEnabled、recordInbound、injectEnabled)，`installChannelScope` 在 agent 创建时执行，不在启动期；`sessionTitle`/`userQuestions` 按调用惰性读取，未进入启动分支。但映射/退役会话从磁盘加载决定恢复哪些 agent (`lib/bridge.js:287-299`)——对固定环境合流。客户端 ✗：侧栏两个 slot 是否注册取决于启动时 `remote.getSettings()` 的网络结果 (`lib/client.js:2350-2366` ✔)。 |
| 3 | C3 | ✓ (宿主组件部分) | 所用服务操作是按名登记 (tools、systemPrompt section、`ctx.on`)，逆与状态无关。设置 Remote 的 `configEditor.edit` 是"改值"型状态相关逆，但它在请求处理器里，不属启动程序。 |
| 3 | C4 | ✓ | 不 dispose 启动时 spawn 的子 fiber；不调用 `ctx.plugin`。 |
| 3 | C5 | ✓ | 启动期不读 emit/waterfall/bail 结果；`user-questions/request` 中间件只在运行期参与。 |

**最高层**：1 (宿主主条目接近 2；设置条目因改写 loader 条目带编排者义务)。主条目启动/卸载闭合、有界有秩，但运行期 agent/定时器靠手工簿记而非子 fiber，`ask_user_question` 撞名不受控；客户端启动依赖网络结果。
**升级路径**：(1) 把 `sessionTitle`/`userQuestions`/`loader`/`workspaceRegistry` 改为可选 inject，S1 → ✓；(2) 每个 QQ 会话的 agent handle 与其定时器包进 `ctx.effect` (或 `ctx.plugin` 子 fiber)，并给 QQ 专用的 ask 工具改名 (如 `qq_ask_user_question`)，R2/R3 → ✓，主条目到第 2 层；(3) 第 3 层还需客户端无条件注册侧栏 slot (在组件内按快照隐藏)，并把设置 Remote 的配置改写视作编排者操作排除在组件之外。
