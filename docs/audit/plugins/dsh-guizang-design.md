# dsh-guizang-design 0.1.4

上一轮审计的也是 0.1.4（见本文"第一轮审计"一节），本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对，判定不变。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (未打包的 ESM)，`name = 'guizang-design'`，`inject = ['webServer', 'skills', 'tools']` (`lib/index.js:31-32` ✔)；无 provide。客户端 `lib/client.js`，`inject = ['slots', 'uiWorkspace']`，`theme`/`locale` 走 `ctx.inject` (`lib/client.js:30-43` ✔)。bundle patch 插入 `id: guizang-design`。
- 一句话功能：把随包的四个设计 skill 和一个语气档案 skill 注册进 `skills`，给模型两个工具 (登记作品、读写语气档案)，在 `/guizang-design/` 提供展示库页面与作品库接口；浏览器端在侧栏加入口，用 iframe 打开展示库。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用已注入的 `skills`、`tools`、`webServer` (`lib/index.js:122-128` ✔)。另直接读写 `$DSH_HOME/guizang-design/` (`lib/library.js:9` ✔) 与全部宿主会话日志 (`lib/history.js:9` ✔)，不是服务键访问，记入 R4。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无 `internal/*`、无猴补丁、不碰 loader 与别人的 ctx。 |
| B | L1 | ✓ | `apply` 只做三类登记，同步、无循环。 |
| B | L2 | ✓ | 无 provide/spawn，无环。 |
| E | R1 | ✓ | `skills.registerProvider` 包在 `ctx.effect` 里 (`lib/index.js:123` ✔)；工具由宿主挂 fiber (`:124` ✔)；路由裸 disposer 包进 `ctx.effect` (`:126-128` ✔)。 |
| E | R2 | △ | `guizang_library_add` 对 HTML 作品用 playwright 起无头 Chromium 截缩略图 (`lib/tools.js:56-62` ✔ → `lib/thumbs.js:33-51` ✔)，缺浏览器时还会找 `ms-playwright` 缓存里别的版本 (`lib/thumbs.js:9-12` ✔)。`finally` 里 `close`，`goto` 30 s 超时，但不看 abort 信号、不挂 fiber，卸载时正在截图的浏览器要等它走完。 |
| K | R3 | △ | 路由 `/guizang-design`、工具 `guizang_library_add`/`guizang_voice` (`lib/tools.js:43,76` ✔)、provider `guizang-design` (`lib/skills.js:76` ✔) 都带名字。随包 skill `humanizer-zh` 是通用名 (`skills/manifest.json` ✔)，同名时 rank 600 让用户自装的那份优先 (`lib/skills.js:2,7` ✔)，结果由优先级规则而非次序决定。 |
| E | R4 | △ | 有意持久：`$DSH_HOME/guizang-design/` 下的作品库、缩略图、语气档案，以及把所有会话里的用户消息汇总成的 `voice-corpus.md`。临时资源：截图用的 Chromium。无进程级全局改动。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✓ | 登记集合固定，不读未注入服务、不做启动期探测。 |
| V | C3 | ✓ | 所用服务操作都按名登记，逆与状态无关。 |
| D | C4 | ✓ | 不直接 dispose 子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用 `slots`、`uiWorkspace`；`theme`、`locale` 经 `ctx.inject` (`lib/client.js:30-43` ✔)。 |
| M | S3 | ✓ | 只登记自己的 slot (`lib/client.js:69-72` ✔)。 |
| E | R1 | ✓ | `message` 监听在 React effect 里加、清理时删 (`lib/client.js:50-67` ✔)。 |
| K | R3 | ✓ | postMessage 类型带 `guizang-design:` 前缀，并校验 `e.source` 与 `e.origin` (`lib/client.js:55-57` ✔)。 |
| E | R4 | ✓ | 无全局改动。 |

## 结论

- 各原子最差：M ✓、B ✓、E △、K △、T ✓、D ✓、V ✓。
- 极大点：**合流** (蕴含其余三点)，需标注截图浏览器不归 fiber、`humanizer-zh` 通用名、持久文件与会话汇总不在保证内。客户端同为合流。
- 与旧审计：旧最高层"宿主 3，客户端 3"，本轮合流，相同。

## 第一轮审计（按四档的链）：dsh-guizang-design 0.1.4

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (未打包的 ESM，171 行)，`name = 'guizang-design'`，`inject = ['webServer', 'skills', 'tools']` (`lib/index.js:31-32` ✔)；无 provide。客户端 `lib/client.js` (手写 `__ModuleLoader__.load` 模块)，`inject = ['slots', 'uiWorkspace']`，`theme`/`locale` 走 `ctx.inject` (`lib/client.js:30-43,76` ✔)。bundle patch 插入 `id: guizang-design` (`cordis.patch.yml` ✔)。依赖 `playwright`、`puppeteer-core`、`subset-font`。
- 一句话功能：把随包的四个设计 skill (网页 PPT、图文卡片、网页排版、去 AI 味) 和一个语气档案 skill 注册进 `skills`，给模型两个工具 (登记作品、读写语气档案)，在 `/guizang-design/` 提供展示库页面与作品库接口；浏览器端在侧栏加入口，用 iframe 打开展示库。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用已注入的 `skills`、`tools`、`webServer` (`lib/index.js:122-171` ✔)。另直接读写文件：`$DSH_HOME/guizang-design/` (`lib/library.js:9` ✔)，以及语气素材收集时读**全部工作区**的宿主会话日志 `$DSH_HOME/sessions/*/session-*/session.v*.jsonl[.zstd]` (`lib/history.js:9,24-59` ✔)——绕开 `sessions` 服务读宿主的持久存储，不算服务键访问，记入 R4。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✓ | 无 `internal/*`、无猴补丁、不碰 loader 与别人的 ctx。 |
| 1 | L1 | ✓ | `apply` 只做三类登记，同步、无循环。 |
| 1 | L2 | ✓ | 无 provide/spawn，无环。 |
| 2 | R1 | ✓ | `skills.registerProvider` 包在 `ctx.effect` 里 (`lib/index.js:123` ✔；宿主本身也经 `layers.effect` 挂 fiber，dsh `packages/skill/skill/src/index.ts:414` ✔)；两个工具 `ctx.tools.register` 由宿主自动挂 fiber (`:124` ✔)；路由裸 disposer 包进 `ctx.effect` (`:126-170` ✔)。 |
| 2 | R2 | △ | `guizang_library_add` 执行时对 HTML 作品用 playwright 起一个无头 Chromium 截缩略图 (`lib/tools.js:56-62` ✔ → `lib/thumbs.js:33-51` ✔)：本机 playwright 浏览器缺失时还会依次尝试 `~/.cache/ms-playwright` 里别的版本和系统 Chrome (`lib/thumbs.js:9-31` ✔)。浏览器在 `finally` 里 `close`，`page.goto` 有 30 s 超时，但整个过程不看工具的 abort 信号、不挂 fiber，插件卸载时正在截图的浏览器要等它自己走完。`puppeteer-core` 在宿主代码里没有用到，只被 skill 的脚本 (由模型在 bash 里跑) 使用。 |
| 2 | R3 | △ | 路由前缀 `/guizang-design`、工具 `guizang_library_add`/`guizang_voice` (`lib/tools.js:43,76` ✔)、skill provider `guizang-design` (`lib/skills.js:76` ✔)、slot id `guizang-design` 都带名字。随包 skill 里 `humanizer-zh` 是通用 skill 名 (`skills/manifest.json` ✔)，同名时靠 rank 600 让用户自装的那份优先 (`lib/skills.js:2,7` ✔)，结果由 skills 的优先级规则决定而非次序。 |
| 2 | R4 | △ | 有意持久的外部状态：`$DSH_HOME/guizang-design/library.json`、`thumbs/<id>.jpg`、`voice.md`、`voice-corpus.md` (`lib/library.js:9-29`、`lib/voice.js:6-23`、`lib/history.js:62-75` ✔)；`voice-corpus.md` 是把所有会话里用户发过的消息汇总成的一份 Markdown，经 POST `/api/voice/collect` 或工具 `guizang_voice` (`collect`) 生成。临时资源：截图用的 Chromium (见 R2)。无进程级全局改动。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✓ | 登记集合固定，不读未注入服务、不做启动期探测；skill 目录在 `list()`/`get()` 时才读 (`lib/skills.js:77-86`)。 |
| 3 | C3 | ✓ | 所用服务操作都是按名登记，逆与状态无关。 |
| 3 | C4 | ✓ | 不直接 dispose 子 fiber。 |
| 3 | C5 | ✓ | 不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用 `slots`、`uiWorkspace`；`theme`、`locale` 经 `ctx.inject` 可选子 fiber (`lib/client.js:30-43` ✔)。 |
| 0 | S3 | ✓ | 只登记自己的 slot：`sidebar.panellist` id `guizang-design`、`main` key `guizang-design` (`lib/client.js:70-72` ✔)。 |
| 2 | R1 | ✓ | slot 经 `slots.inject` 登记；`message` 监听在 React effect 里加、在清理时删 (`lib/client.js:50-67` ✔)。 |
| 2 | R3 | ✓ | postMessage 类型带 `guizang-design:` 前缀，并校验 `e.source` 与 `e.origin` (`lib/client.js:55-57` ✔)。 |
| 2 | R4 | ✓ | 无全局改动；`startSession` 只把草稿填进新对话，不发送 (`lib/client.js:59` ✔)。 |

**最高层**：宿主 3 (R2/R3/R4 △：截图浏览器不归 fiber、`humanizer-zh` 通用名、持久文件与会话汇总不在保证内)。客户端 3。
**升级路径**：截图改在一个随工具调用的子 fiber 或 `ctx.effect` 里启动，并把工具的 abort 信号传给 `page.goto`/`browser.close`，R2 → ✓；`humanizer-zh` 若要避开同名，可在 provider 内加前缀 (会改变 `/skill` 命令名，属取舍)。会话汇总读宿主存储文件是功能本身，只能标注。
