# @changfenhuang/dsh-genui 0.17.0

上一轮审计的也是 0.17.0（见本文"第一轮审计"一节），本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对。判定与旧表相同；结论按格重算，并对旧结论中 R3 的口径提出异议 (见结论)。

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

## 第一轮审计（按四档的链）：@changfenhuang/dsh-genui 0.17.0

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (打包单文件，源码随包发布在 `src/plugin/`)，`name = "@changfenhuang/dsh-genui"`，`inject = ["systemPrompt"]` (`lib/index.js:9248` ✔，源 `src/plugin/index.ts:190-191` ✔)；`tools`、`skills`、`webServer`、`sessions`、`dshGo` 都走 `ctx.inject` 子 fiber (`src/plugin/index.ts:373-394` ✔，`src/plugin/dsh-go-native.ts:87,93` ✔)。无 provide。客户端 `lib/client.js` (压缩，源 `src/client/index.tsx`)，`inject = ['slots', 'sessions']` (`src/client/index.tsx:249` ✔；package.json 的 `dsh.client.inject` 写的是 `[]`)。bundle patch 插入 loader 条目 `id: genui` (`cordis.patch.yml` ✔)。
- 一句话功能：向系统提示注入 ```dsh-ui 围栏的写法，注册 `render_ui`/`validate_dsh_ui` 工具和随包的 `genui` skill，在 `llm/stream` 与回合边界上检测围栏没交付或渲染失败并让模型重发；浏览器端监视对话 DOM，把 `dsh-ui` 代码块换成交互组件，另有会话面板与 dsh-go 原生面板。

与已审的 dsh-genui 0.3.4 (lhuans，见 [dsh-genui.md](dsh-genui.md)) 的登记名对照：

| 登记名 | 0.17.0 (本包) | 0.3.4 | 是否相撞 |
|---|---|---|---|
| loader 条目 id (bundle patch) | `genui` | `genui` | **撞** (两个 `cordis.patch.yml` 都 `insert` `id: genui` ✔) |
| 插件 name | `@changfenhuang/dsh-genui` | `dsh-genui` (`lib/index.js:6412` ✔) | 不撞 |
| 系统提示段 | `genui:reference`、`genui:fence`、`genui:native` (`lib/index.js:9350,9356,8892` ✔) | `genui:cards` (配置) | 不撞，同在 `genui:` 前缀下 |
| 工具 | `render_ui`、`validate_dsh_ui` (`lib/index.js:7763,7929` ✔) | 无 | 不撞；`render_ui` 是通用名 |
| 路由 | `/plugins/@changfenhuang/dsh-genui/assets` (前缀，`lib/index.js:9131` ✔) | `/api/dsh-genui/prompt`、`/dsh-genui/runtime.js(.map)` | 不撞 |
| skill / provider | skill `genui`，provider `dsh-genui` (`src/plugin/index.ts:194,262` ✔) | 无 (0.3.4 的 settings 命名空间叫 `dsh-genui`，是另一张表) | 不撞 |
| provide | 无 | 无 | — |
| 客户端 slot | `tool.call.toolview` key `render_ui`；`conversation.input.dock` id `genui-panel` (`src/client/index.tsx:185-206` ✔) | `plugins.bundle.config`、`conversation.chat.node` (遮蔽 `assistant-step`)、`conversation.input.left` | 键不撞，但渲染对象重叠，见客户端 R3 |
| 浏览器全局 | `window.__GenuiAssets__`、document 事件 `genui:fence-mounted` | 自定义元素 `dsh-genui-card`、`globalThis.__dshGenuiCss` | 不撞 |

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | `system-prompt/assemble` 处理器里未注入读取 `ctx.reflect.get('skills'/'tools'/'workingDirectory')` (`lib/index.js:9362-9373` ✔，源 `src/plugin/index.ts:328-339`)；`restoreSessions(ctx)` 在启动时直接读未注入的 `sessions` (`src/plugin/fence-feedback.ts:678-685` ✔，`lib/index.js:8688-8692`)；原生面板里 `native.get('agents')` 未注入 (`lib/index.js:9066` ✔)。都可标成可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✓ | 无 `internal/*`、无猴补丁、不碰 loader。`agent.steer`/`agent.followup` 是 agents 服务的正常接口 (`src/plugin/fence-feedback.ts:728`、`lib/index.js:9068` ✔)。 |
| 1 | L1 | ✓ | `apply` 同步登记；`bundledSkillProvider` 同步读 SKILL.md (`src/plugin/index.ts:252-254`)，有界。 |
| 1 | L2 | ✓ | 无 provide，子 fiber 只等宿主服务，无环。 |
| 2 | R1 | △ | 提示段 `systemPrompt.section`、`tools.register`、`skills.registerProvider` 都由宿主 `layers.effect` 挂到调用者 fiber (dsh `packages/skill/skill/src/index.ts:393-426` ✔)；路由裸 disposer 包进 `webCtx.effect` (`src/plugin/index.ts:388-394` ✔)；工具在 `toolsCtx.effect` 生成器里逐个 `yield` (`:373-380` ✔)。缺口：原生面板的 `native.effect(async …)` 先 `await import('@deepseek-ai/dsh-session')` 再登记 `bridge.panel`/`bridge.on`/`session/event` (`lib/index.js:8898-8907` ✔)，撤销项要等 await 之后才交回。 |
| 2 | R2 | ✓ | 运行期只有 `llm/stream` 包装与回合边界的 `agent.steer`，状态是 `installFenceFeedback` 闭包里的 Map，在 `session/disposed` 时删项 (`src/plugin/fence-feedback.ts:575-577` ✔)；无计时器、子进程、服务器。 |
| 2 | R3 | ✗ | 与 dsh-genui 0.3.4 同装时 loader 条目 id `genui` 实际相撞 (见上表)。另外：`render_ui` 不带前缀；`llm/stream` 以 `{ global: true }` 包装并在"只有 reasoning"时改写 finish 为 `EMPTY_RESPONSE` (`src/plugin/fence-feedback.ts:687-692`、`:364-400` ✔，`lib/index.js:8694-8699` ✔)，与其他 `llm/stream` 包装者 (如自认是链尾的 dsh-cost-meter) 相遇时结果依赖次序。 |
| 2 | R4 | △ | 持久：原生面板状态以 `plugin:dsh-genui/native-state` 记录追加进会话日志 (`lib/index.js:9078` ✔，源 `src/plugin/dsh-go-native.ts:18`)；修正提示与 `[genui-action]` 作为消息写进会话。无进程级全局改动。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | △ | 登记集合只由配置 (`fenceSection`、`renderUiTool`) 决定，可选服务都经 `ctx.inject`。唯一的启动分支是 `restoreSessions(ctx)`：`sessions` 先在则同步回放历史，不在则等注入后回放，只影响插件内部的 Map，且 `restoreHistory` 幂等 (`src/plugin/fence-feedback.ts:668-685` ✔)。 |
| 3 | C3 | ✓ | 所用服务操作都按名登记，逆与状态无关；`genui:reference`/`genui:fence` 的文本在 `assemble` 时按当时的 skills/tools 视图改写，不改登记。 |
| 3 | C4 | ✓ | 不直接 dispose 子 fiber。 |
| 3 | C5 | ✓ | 启动期不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get('uiConversation', false)` (`src/client/dom-fence.tsx:834-835` ✔)、`ctx.get('sidebarRight', false)` (`src/client/file-link-context.tsx:37,81` ✔)、`sessions.scope(id).get('conversation')` (`src/client/index.tsx:92-93` ✔)；`genuiSidechat`/`betterSidebar`/`inputTriggers` 正确地走 `ctx.inject` (`:158-163,221-227` ✔)。 |
| 0 | S3 | △ | DOM 通道：对整个对话流 `MutationObserver` (`childList`+`subtree`+`characterData`)，找到宿主 `md-code-block` 等代码块后隐藏宿主元素、在旁边挂插件自己的 React root，并在宿主重渲染抹掉时"术前修复" (`src/client/dom-fence.tsx:1-50`、`:1909-1918`、`:2047` ✔)。这是改写别的插件 (chat) 渲染出的 DOM，与 0.3.4 遮蔽 slot 条目同类。 |
| 2 | R1 | ✓ | `apply` 返回的 disposer 依次撤销 locale 桥、预取监听、DOM 渲染器、成就提示与两个 slot (`src/client/index.tsx:174-230` ✔)；DOM 渲染器撤销时断开观察器、清掉三个 `setInterval` (`src/client/dom-fence.tsx:2104-2149` ✔)。 |
| 2 | R3 | △ | 依赖宿主代码块的 class 名与语言标签结构；与 0.3.4 同装时，0.3.4 以 `priority: -1` 换掉 `assistant-step` 的渲染，本包能否找到 `dsh-ui` 代码块取决于那个替换组件的 DOM。 |
| 2 | R4 | ✗ | 引擎资源 (mermaid/three/echarts/maplibre/icons) 以 `<script>` 注入 `document.head` (`src/client/asset-script.ts:6-15` ✔)，在 `window.__GenuiAssets__` 上登记全局 (`src/client/asset-mermaid.ts:11-12` 等 ✔)；地图样式标签 (`src/client/map-core.ts:40`)、prefetch `<link>` (`src/client/index.tsx:43-52`) 都不随卸载删除。 |

**最高层**：宿主 2 (按 R3 是整套安装性质的口径；与 dsh-genui 0.3.4 同装时 loader id `genui` 相撞，R3 ✗，只到 1)。客户端 1 (S3 △，R4 ✗)。
**升级路径**：(1) bundle patch 的条目 id 改成带作者前缀的名字 (如 `changfenhuang-genui`)，`render_ui` 改名 (如 `genui_render_ui`)，宿主 R3 → △；(2) `skills`/`tools`/`workingDirectory`/`agents` 声明为可选依赖，`restoreSessions(ctx)` 只留 `ctx.inject(['sessions'])` 那一路，S1 ✓、C2 ✓；(3) 原生面板把 `import('@deepseek-ai/dsh-session')` 提到 effect 之外，每步登记立即交回撤销项，R1 ✓。做完 (2)(3)，第 3 层只差 `llm/stream` 改写 finish 的次序依赖需要标注。客户端的 DOM 改写与脚本全局是设计上的，只能标注为"保证不覆盖"。

- 真实宿主补记 (2026-12-06, `checker/real/run-newround.sh genui`)：与 dsh-genui 0.3.4 同装，两种次序下都只剩一个 `genui` 条目，属于后装的那个；先装的不报错、段与工具都不出现。见 checker/FINDINGS.md "第三轮审计在真实宿主上的复现"。
