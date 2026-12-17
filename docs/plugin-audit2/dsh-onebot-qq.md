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
