# @anionex/dsh-vision-toolkit 0.1.54

上一轮审计的也是 0.1.54（见本文"第一轮审计"一节），本地没有更新的版本，代码无变化。下表各项按旧证据在同一个包里重新打开核对，判定不变；只有两处行号小修 (`manager.start` 在 `lib/index.js:87`，补注册在 `:89-94`)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (tsc 产物，`src/` 有 TS 源)，`name = '@anionex/dsh-vision-toolkit'`，`inject = ['tools','skills','subprocess','settings','agents','sessions']` (`lib/index.js:22-24` ✔)；`apply` 是 async，返回一个总 disposer (`lib/index.js:26,141-152` ✔)；`webServer`、`storageDomain` 走 `ctx.inject` 子 fiber。无 provide。客户端 `lib/client.js`，`inject = ['slots','locale','remote','conversation','sessions']`。bundle patch 只插入自己一行。
- 一句话功能：把上游 agent-vision-toolkit (Python 脚本) 接进 dsh：后台准备 Python 运行时，经 skill `vision-skills` 或引导工具 `vision_toolkit_activate` 在 agent 作用域挂出 `vision_*` 视觉工具；为纯文本 provider 自动注册 `vision-toolkit-<上游>` 图像输入变体路由；浏览器端接管粘贴图片、隐藏模型选择器中的孪生条目、提供设置页与自更新。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取：`ctx.get('llm')` (`lib/image-input-variants.js:644,670,725,892` ✔)、`ctx.get('attachments')` (`:285` ✔)、`ctx.get('credentials')`/`ctx.get('launchEnvironment')` (`lib/credentials-compat.js:3,6` ✔)、`ctx.get('storageDomain')` (`lib/storage-history.js:123` ✔)。都可改为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | (1) **把效应挂到别人的 ctx 上**：`agent/created`、`tools/result` 处理器与引导工具里 `agent.ctx.tools.register(definition)` (`lib/exposure.js:226` ✔) 与 `agent.ctx.tools.restrict({ deny: [VISION_TOOLKIT_ACTIVATE] })` (`:258` ✔)；监听在 `:165-186` ✔，卸载时释放 (`:198-205` ✔)。(2) **编排者成分 (自更新 + 自我重启)**：设置路由 `apply-update` (`lib/web.js:296-297` ✔) 调 `installAndRestart` (`lib/plugin-update.js:851-860` ✔)，准备 `detached` 重启助手 (`:405,423` ✔) 后由 `terminateCurrent` 执行 `process.kill(process.pid, 'SIGTERM')` (`:548,918-944` ✔)。无 `internal/*`、无猴补丁。 |
| B | L1 | ✓ | apply 内的 `await` 只有存储恢复与内置上游哈希校验 (`lib/index.js:84-86` ✔)，都有界；Python 准备在后台 (`:87` ✔)，变体扫描靠计时器，属 Active 期。 |
| B | L2 | ✓ | 无 provide，子 fiber 只等宿主服务。 |
| E | R1 | △ | 计时器、运行时准备的取消、`settings.watch` 都只由 apply 末尾**返回的总 disposer** 释放 (`lib/index.js:117-152` ✔)：`manager.start()` (`:87` ✔) 之后到 `return` 之间若同步抛错，已开始的后台准备不会被 abort。 |
| E | R2 | △ | 运行期效应靠手工簿记而非子 fiber：agent 作用域的工具与 restrict (见 S3)；变体路由句柄存 Map、10 s 宽限后释放、卸载时 `releaseAll` (`lib/image-input-variants.js:880-890` ✔)；`preparation.then(() => ensureOperational())` 在 apply 返回之后才往主 ctx 上注册引导工具和 skill (`lib/index.js:89-94` ✔，受 `lifecycle.signal` 守卫)。重启助手 `detached` + `unref`，有意活过本进程。 |
| K | R3 | ✗ | **工具名与 dsh-vision-router 3.5.0 实际撞名 8 个**：`vision_ground`、`vision_detect`、`vision_trace`、`vision_crop`、`vision_pixel_diff`、`vision_long_screenshot_ocr`、`vision_extract_foreground`、`vision_html_screenshot` (`lib/tools.js:21-32` ✔；router 侧见 [dsh-vision-router.md](dsh-vision-router.md))。本包注册在 agent 作用域，会遮住 router 的全局同名工具。skill 名 `vision-skills` 不带前缀，且把 router 的 skill 名 `vision-tools` 当作自己的旧名 (`lib/exposure.js:12-27` ✔)。 |
| E | R4 | △ | 持久 (保证不覆盖)：`$DSH_HOME` 下的 Python 运行时与上游安装、`artifact-access.key`、存储域历史、settings；自更新改写 profile 的 `package.json`/`pnpm-lock.yaml`/`node_modules`。无进程级全局改动 (自更新的 `SIGTERM` 除外)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 变体路由集合取决于扫描时别的插件已登记哪些 provider、哪些模型是纯文本，以及未注入的 `llm` 在不在 (`lib/image-input-variants.js:880-990` ✔)；启动期是否等存储侧车取决于 `storageDomain` 是否已在 (`lib/storage-history.js:119-127` ✔)。 |
| V | C3 | △ | 变体释放带时间宽限 (状态与时间相关)；其余登记按名字，逆与状态无关。 |
| D | C4 | △ | 存储侧车与证据缓存在自己的 dispose 里直接 `fiber.dispose()` 启动时开的子 fiber (`lib/storage-history.js:112-117` ✔，`lib/evidence-cache.js:237` ✔)；只在本插件卸载时发生。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 另未注入 `ctx.get('connection')`、`ctx.get('modelDirectories')` (`lib/client.js:1727,1829` ✔)。 |
| M | S3 | △ | `MutationObserver` 隐藏宿主模型选择器中的孪生条目 (`lib/client.js:1343,1424-1430` ✔)；`document` 捕获阶段 `paste` 监听 `preventDefault` + `stopImmediatePropagation` (`lib/client.js:1978,1980` ✔)。改别人渲染的 DOM/事件流。 |
| E | R1 | ✓ | 样式、locale、选择器整理、粘贴监听、slot 都在 `ctx.effect`/`slots.inject` 里。 |
| K | R3 | ✗ | `tool.call.toolview` 以默认 priority 登记 9 个 `vision_*` key (`lib/client.js:1229-1245` ✔)，与 router 客户端同 key (priority -10) 相遇时被 router 的视图遮蔽。 |
| E | R4 | ✓ | 未见不随 fiber 撤销的页面全局改动。 |

## 结论

- 各原子最差：M ✗、B ✓、E △、K ✗、T ✓、D ✗、V △。
- 极大点：**不在模型内 (编排者)**。S3 ✗ (agent ctx 上注册与 restrict，自更新加 `SIGTERM`)。即使 S3 修好，K (撞名) 与 D (C2) 仍是 ✗，只到活性。
- 与旧审计：旧最高层"不在模型内 (编排者)"，本轮相同。

## 第一轮审计（按四档的链）：@anionex/dsh-vision-toolkit 0.1.54

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (tsc 产物，`src/` 有 TS 源)，`inject = ['tools','skills','subprocess','settings','agents','sessions']`，`name = '@anionex/dsh-vision-toolkit'` (`lib/index.js:22-24` ✔)；`apply` 是 async，返回一个总 disposer 交给 Cordis 收集 (`lib/index.js:26,141-152` ✔)；`webServer`、`storageDomain` 走 `ctx.inject` 子 fiber (`lib/web.js:438` ✔，`lib/storage-history.js:61` ✔)。无 provide。客户端 `lib/client.js` (`./client`)，`inject = ['slots','locale','remote','conversation','sessions']`，`slash`/`inputTriggers` 走 `ctx.inject` (`lib/client.js:1221`、`:2131-2136` ✔)。bundle patch 只插入自己一行 (`cordis.patch.yml` ✔)。
- 一句话功能：把上游 agent-vision-toolkit (Python 脚本) 接进 dsh：后台准备 Python 运行时，经 skill `vision-skills` 或引导工具 `vision_toolkit_activate` 在 agent 作用域挂出 `vision_*` 视觉工具；为纯文本 provider 自动注册 `vision-toolkit-<上游>` 图像输入变体路由；浏览器端接管粘贴图片、隐藏模型选择器中的孪生条目、提供设置页与自更新。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取：`ctx.get('llm')` (`lib/image-input-variants.js:644,670,725,892` ✔)、`ctx.get('attachments')` (`:285` ✔)、`ctx.get('credentials')`/`ctx.get('launchEnvironment')` (`lib/credentials-compat.js:3,6` ✔，`lib/web.js:149,226`)、`ctx.get('storageDomain')` 判断要不要等存储子 fiber (`lib/storage-history.js:123` ✔)。都可改为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | (1) **把效应挂到别人的 ctx 上**：在 `agent/created`、`tools/result` 处理器与引导工具里对每个 agent `agent.ctx.tools.register(definition)` 注册视觉工具，并 `agent.ctx.tools.restrict({ deny: ['vision_toolkit_activate'] })` (`lib/exposure.js:165-186,214-258` ✔)，句柄存私有 Map，`agent/disposed` 与本插件卸载时释放 (`:198-205,260-276` ✔)——与 dsh-windows-mcp、dsh-remote 同一模式，但这里卸载时有回收。(2) **编排者成分 (自更新 + 自我重启)**：设置路由 `apply-update` 在 profile 目录跑 `pnpm add @anionex/dsh-vision-toolkit@<版本>` (`lib/plugin-update.js:851-890` ✔，`lib/web.js:296-297` ✔)；允许时再 spawn 一个 `detached` 的重启助手并 `unref`，随后 `process.kill(process.pid, 'SIGTERM')` 结束整个宿主进程 (`lib/plugin-update.js:365-443,548,918-944` ✔)。无 `internal/*`、无猴补丁。 |
| 1 | L1 | ✓ | apply 内的 `await` 只有：读写 `artifact-access.key` (`lib/artifact-access.js:112-131` ✔)、存储侧车恢复 (若 `storageDomain` 在则等其子 fiber 打开)、按清单校验内置上游文件哈希 (`lib/runtime-install.js:345-370` ✔)，都有界。Python 下载安装在后台 (`lib/index.js:88` ✔)，变体扫描靠 10 s `setInterval` (`lib/image-input-variants.js:26,994` ✔)，均属 Active 期。 |
| 1 | L2 | ✓ | 无 provide，子 fiber 只等宿主服务。 |
| 2 | R1 | △ | 工具、skill、settings 登记由服务随 fiber 收集；存储侧车是 `ctx.inject` 子 fiber。但计时器 (`setInterval`)、运行时准备的取消、`settings.watch` 都只由 apply 末尾**返回的总 disposer** 释放 (`lib/index.js:117-152` ✔)：从 `manager.start()` (`:88`) 到 `return` 之间若同步抛错 (例如 `ensureOperational` 中注册失败，`:76-82`)，已开始的后台准备不会被 abort。 |
| 2 | R2 | △ | 运行期效应靠手工簿记而非子 fiber：agent 作用域的工具与 restrict (见 S3)；变体路由在扫描里 `llm.registerAdapter([`vision-toolkit-${upstream}`])`，句柄存 Map，上游消失满 10 s 宽限期才释放，卸载时 `releaseAll` (`lib/image-input-variants.js:832-1003` ✔)；`preparation.then(() => ensureOperational())` 在 apply 返回**之后**才往主 ctx 上注册引导工具和 skill (`lib/index.js:90-94` ✔，受 `lifecycle.signal` 守卫)。Python 子进程经注入的 `ctx.subprocess.spawn` 并带 abort 信号 (`lib/upstream.js:640-651` ✔，`lib/runtime-install.js:244-262` ✔)。自更新的重启助手是 `detached` + `unref`，有意活过本进程。 |
| 2 | R3 | ✗ | **工具名与 dsh-vision-router 实际撞名 8 个**：`vision_ground`、`vision_detect`、`vision_trace`、`vision_crop`、`vision_pixel_diff`、`vision_long_screenshot_ocr`、`vision_extract_foreground`、`vision_html_screenshot` (`lib/tools.js:21-32` ✔；router `index.js:3955,4037,4945,4107,4257,4715,5016,5057` ✔)。本包把它们注册在 agent 作用域，会遮住 router 的全局同名工具；router 按名字在 agent 作用域 deny 自己的工具时，又会把本包的同名工具一并遮掉。skill 名 `vision-skills` 不带前缀，且把 router 的 skill 名 `vision-tools` 当成自己的旧名识别 (`lib/exposure.js:12-27` ✔，另加内容标记校验)。带前缀的：`vision_toolkit_activate`、provider id `vision-toolkit-*` (`lib/image-input-variants.js:20,60-62` ✔)、路由 `/_dsh/vision-toolkit/*` (`lib/artifact-access.js:15`、`lib/paste-images.js:10,16` ✔)、settings 命名空间 `vision-toolkit` (`lib/config.js:23` ✔)、存储域 `vision_toolkit_storage`。与 liustack__modlens (`modlens_read_image`、`modlens-*`/`deepseek-modlens`) 未见撞名，但三者都会按"别的 provider 是否纯文本"去包装别人的路由。 |
| 2 | R4 | △ | 持久 (保证不覆盖)：`$DSH_HOME` 下的 Python 运行时与上游安装 (`lib/runtime-install.js:723-724` ✔)、`artifact-access.key`、存储域中的历史根目录、settings；自更新改写 profile 的 `package.json`/`pnpm-lock.yaml` 与 `node_modules`。无进程级全局改动 (自更新的 `SIGTERM` 除外)。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 变体路由集合取决于扫描时别的插件已登记哪些 provider、哪些模型是纯文本，以及未注入的 `llm` 在不在 (`lib/image-input-variants.js:880-990` ✔)；启动期是否等存储侧车取决于 `storageDomain` 是否已在 (`lib/storage-history.js:119-127` ✔)；运行时就绪后才补注册工具，时机取决于后台准备。 |
| 3 | C3 | △ | 变体释放带时间宽限 (状态与时间相关)；其余登记按名字，逆与状态无关。 |
| 3 | C4 | △ | 存储侧车与证据缓存在自己的 dispose 里直接 `fiber.dispose()` 启动时 `ctx.inject` 出的子 fiber (`lib/storage-history.js:112-117` ✔，`lib/evidence-cache.js:237` ✔)；只发生在本插件卸载时，与级联撤销效果相同。 |
| 3 | C5 | ✓ | 不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 另未注入 `ctx.get('connection')`、`ctx.get('modelDirectories')` (`lib/client.js:1727,1829,1839` ✔)。 |
| 0 | S3 | △ | 用 `MutationObserver` 监视 `document.body`，把宿主模型选择器中有变体孪生的条目 `style.display` 隐藏，卸载时还原 (`lib/client.js:1343,1424-1452` ✔)，模块级单例 `observer`；`document` 捕获阶段的 `paste` 监听对接管的粘贴 `preventDefault` + `stopImmediatePropagation` (`lib/client.js:1955-1980,2137-2150` ✔)，截在宿主自己的粘贴处理之前。都是改别人渲染的 DOM/事件流，而非改注册表。 |
| 2 | R1 | ✓ | 样式、locale、选择器整理、粘贴监听、slot 登记都在 `ctx.effect`/`slots.inject` 里，样式标签卸载时删除 (`lib/client.js:1208-1227,1283-1290` ✔)。 |
| 2 | R3 | ✗ | `tool.call.toolview` 以默认 priority 登记 `vision_ground`、`vision_detect`、`vision_trace`、`vision_pixel_diff`、`vision_crop`、`vision_long_screenshot_ocr`、`vision_extract_foreground`、`vision_html_screenshot`、`vision_dominant_colors` (`lib/client.js:1229-1245` ✔)，与 router 客户端同 key (priority -10) 相遇时被 router 的视图遮蔽，本包工具结果由 router 的视图渲染 (宿主 ui-slots 按 priority 升序遮蔽，最低者渲染；2026-12-06 更正，原写反)。 |
| 2 | R4 | ✓ | 未见不随 fiber 撤销的页面全局改动。 |

**最高层**：不在模型内 (编排者)。决定性证据是 S3：在别的 agent 的 ctx 上注册工具与 restrict，以及路由触发的 `pnpm add` 自更新加 `SIGTERM` 自我重启。即使去掉这两项，R3 也因 8 个工具名与 dsh-vision-router 撞名而不成立。
**升级路径**：(1) 自更新交给插件管理器，去掉重启助手与 `process.kill`；(2) 渐进暴露改用宿主若提供的"在 agent 作用域开子 fiber"原语 (模型扩展：agent 与本插件两条生命周期的交集)，否则 agent 作用域注册只能标注。做完 (1) 后，若模型有交集效应，可进第 0 层。(3) 工具名改带前缀 (如 `vtk_*`)，客户端 toolview key 同步；把总 disposer 拆成"做一件登记一件"；声明 `llm`、`attachments`、`credentials`、`storageDomain` 为可选依赖，可到第 2 层。第 3 层受限于变体路由随别的插件的 provider 集合变化 (功能本身)。

- 真实宿主补记 (2026-12-06, `checker/real/run-newround.sh vision`)：与 vision-router 同装；驱动以 agent 身份调 `vision_toolkit_activate` 后，这个 agent 里的同名工具是本插件的定义，遮住 router 的全局登记；router 停用、再启用都不影响，本插件停用后这个 agent 里的 vision 工具全没了 (router 的又被它自己隐藏)。见 checker/FINDINGS.md "第三轮审计在真实宿主上的复现"。
