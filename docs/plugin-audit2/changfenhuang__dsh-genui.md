# @changfenhuang/dsh-genui 0.17.0

上一轮审计的也是 0.17.0 ([plugin-audit/changfenhuang__dsh-genui.md](../plugin-audit/changfenhuang__dsh-genui.md))，本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对。判定与旧表相同；结论按格重算，并对旧结论中 R3 的口径提出异议 (见结论)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (打包单文件，源码随包发布在 `src/plugin/`)，`name = '@changfenhuang/dsh-genui'`，`inject = ['systemPrompt']` (`lib/index.js:9248` ✔，`src/plugin/index.ts:190-191` ✔)；`tools`、`skills`、`webServer`、`sessions`、`dshGo` 走 `ctx.inject` 子 fiber (`src/plugin/index.ts:388-394` ✔ 等)。无 provide。客户端 `lib/client.js` (源 `src/client/index.tsx`)，`inject = ['slots', 'sessions']`。bundle patch 插入 loader 条目 `id: genui` (`cordis.patch.yml:8-9` ✔)。
- 一句话功能：向系统提示注入 ```dsh-ui 围栏的写法，注册 `render_ui`/`validate_dsh_ui` 工具和随包的 `genui` skill，在 `llm/stream` 与回合边界上检测围栏没交付或渲染失败并让模型重发；浏览器端把对话里的 `dsh-ui` 代码块换成交互组件。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | `system-prompt/assemble` 处理器里未注入读取 `ctx.reflect.get('skills'/'tools'/'workingDirectory')` (`lib/index.js:9362-9373` ✔)；`restoreSessions(ctx)` 启动时直接读未注入的 `sessions` (`src/plugin/fence-feedback.ts:678-684` ✔)；原生面板 `native.get('agents')` (`lib/index.js:9066` ✔)。都可标成可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无 `internal/*`、无猴补丁、不碰 loader。`agent.steer`/`agent.followup` 是 agents 服务的正常接口。 |
| B | L1 | ✓ | `apply` 同步登记；skill 同步读 SKILL.md，有界。 |
| B | L2 | ✓ | 无 provide，子 fiber 只等宿主服务，无环。 |
| E | R1 | △ | 提示段、工具、skill provider 由宿主挂 fiber；路由 disposer 包进 `webCtx.effect` (`src/plugin/index.ts:388-394` ✔)。缺口：原生面板 `native.effect(async …)` 先 `await import('@deepseek-ai/dsh-session')` 再登记 `bridge.panel`/`bridge.on` (`lib/index.js:8898-8907` ✔)，撤销项要等 await 之后才交回。 |
| E | R2 | ✓ | 运行期只有 `llm/stream` 包装与回合边界的 `agent.steer`，状态是闭包 Map，`session/disposed` 时删项；无计时器、子进程、服务器。 |
| K | R3 | ✗ | 与本地也有的 dsh-genui 0.3.4 同装时 loader 条目 id `genui` 实际相撞 (两边 `cordis.patch.yml` 都 `insert` `id: genui` ✔；真实宿主上只剩后装的一个，见旧证据的补记)。另：`render_ui` 不带前缀；`llm/stream` 以 `{ global: true }` 包装并改写 finish (`src/plugin/fence-feedback.ts:687-692` ✔，`:364-370` ✔)，与其他 `llm/stream` 包装者相遇时结果依赖次序。 |
| E | R4 | △ | 持久：原生面板状态以插件记录追加进会话日志 (`lib/index.js:9078` ✔)；修正提示作为消息写进会话。无进程级全局改动。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | △ | 登记集合只由配置决定。唯一的启动分支是 `restoreSessions(ctx)`：`sessions` 先在则同步回放，不在则等注入后回放，只影响内部 Map，且 `restoreHistory` 幂等 (`src/plugin/fence-feedback.ts:668-677` ✔)。 |
| V | C3 | ✓ | 所用服务操作按名登记，逆与状态无关。 |
| D | C4 | ✓ | 不直接 dispose 子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |

## 客户端 (更差，另写)

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.get('uiConversation', false)` (`src/client/dom-fence.tsx:834-835` ✔)、`sidebarRight`、`sessions.scope(id).get('conversation')`。 |
| M | S3 | △ | 对整个对话流 `MutationObserver`，隐藏宿主代码块并挂自己的 React root。改写 chat 渲染出的 DOM。 |
| E | R1 | ✓ | `apply` 返回的 disposer 撤销 locale 桥、预取监听、DOM 渲染器与 slot。 |
| K | R3 | △ | 依赖宿主代码块的 class 名；与 0.3.4 同装时取决于它替换 `assistant-step` 后的 DOM。 |
| E | R4 | ✗ | 引擎资源以 `<script>` 注入 `document.head` (`src/client/asset-script.ts:6-15` ✔)，在 `window.__GenuiAssets__` 上登记全局，地图样式与 prefetch `<link>` 都不随卸载删除。 |

## 结论

- 各原子最差 (宿主)：M △、B ✓、E △、K ✗、T ✓、D △、V ✓。
- 极大点：宿主 **活性**；不与 dsh-genui 0.3.4 同装时 K 为 △，宿主到达**合流** (其余原子都没有 ✗)。客户端 E ✗，只到活性。
- 与旧审计：旧最高层"宿主 2 (与 0.3.4 同装时 1)；客户端 ≤ 1"。同装的情形一致 (活性 = 旧第 1 层)。不同装时旧审计停在 2，是因为旧表把 R3 ✗ 也算进了第 3 层；本轮把撞名限定在同装情形，其余原子没有 ✗，到达合流。
