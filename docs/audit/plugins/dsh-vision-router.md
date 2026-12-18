# dsh-vision-router 3.5.0

上一轮审计的也是 3.5.0（见本文"第一轮审计"一节），本地没有更新的版本，代码无变化。包很大 (`lib/` 下 210 个模块)，同旧审计一样按风险模式检索后抽查；下表各 ✗ 的证据在同一个包里重新打开核对，判定不变。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `lib/public-entry.js`，套一串 ctx 代理层后转调 `index.js` 的核心 `apply`；`name = 'vision-router'`，`inject = ['tools', 'llm']` (`index.js:219-220` ✔)。无静态 provide；子 fiber 内动态 provide `dvrNativeVision`。客户端 `lib/client.js`，另有十余段前置脚本经 `webserver/index-inject` 注入首页。包自带 `cordis.patch.yml` 改写别的行 (见 S3)。
- 一句话功能：给纯文本模型补视觉：注册 `deepseek-vision` 包装路由、`vision-chain` 链式路由、按上游自动生成 `<provider>-vision` 孪生路由，提供 `vision_*` 像素级视觉工具、本地 OCR/Ollama 后端、能力基准与大量设置 UI。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✗ | 顶层只注入 `tools`、`llm`；大量 `ctx.get` (`settings`、`attachments` (`lib/dsh-contract-compat.js:49` ✔)、`skills` (`index.js:5257` ✔) 等)，这些本身记 △；记 ✗ 是因为 `ctx.root` (`lib/web/dsh-settings-017-root-transport.js:35-39` ✔) 是元层读取，改不成依赖。 |
| M | S2 | △ | `dvrNativeVision` 在子 fiber 内按 `typert` 可用与否动态提供，带 `dvr` 前缀，未见撞名。 |
| M | S3 | ✗ | (1) **进程级猴补丁 `globalThis.fetch`**：经 `installFetchWrapper` 用 `Object.defineProperty(target, 'fetch', …)` 安装 (`lib/fetch-wrapper-lifecycle.js:36-54` ✔)，调用点 `lib/legacy-global-proxy-boundary.js:266` ✔、`lib/pi-ai-bridge-wire-compat.js:338` ✔、`lib/runtime-i18n-boundary.js:552-556` ✔ (按请求体改写任意 fetch 的 body)。(2) **进程级补丁 `child_process.execFile`**：改 `promisify.custom` 并 `syncBuiltinESMExports` (`lib/tesseract-exec-compat.js:4,163-172,226-230` ✔)。(3) 模块求值时给全局 `AbortSignal` 补静态方法 (`lib/abort-signal-compat.js:117,191` ✔)，永不移除。(4) **改别的插件的服务实例**：对 `ctx.get('attachments')` 的存储 `Reflect.set(store, 'imageLimits'/'normalizationPolicy', …)` (`lib/dsh-contract-compat.js:159,230` ✔)。(5) **挂到根 ctx 上**：`root.inject(['webServer','connection'], …)`，注释明说独立于插件 fiber、"Keep the owner reachable for the process life" (`lib/web/dsh-settings-017-root-transport.js:273,291-293` ✔)。(6) 在每个 agent 作用域上 `tools.restrict` (`lib/session-vision-mode-boundary.js:197-215` ✔)。(7) **编排者成分**：bundle patch 给 `modules`、`connection` 行加 inject、替换 `attachment-local` 的 config、把自己的行重设 `disabled: false` (`cordis.patch.yml:18-31,50-52,80` ✔)；路由 `/_dsh/vision-router/self-update` 触发自更新 (`lib/maintenance-routes.js:86-88` ✔)。无 `internal/*`。 |
| B | L1 | ✓ | 组装同步；模型发现、背景基准、Ollama 预热都是 Active 期的反应。抽查未见启动内循环。 |
| B | L2 | ✓ | `dvrNativeVision` 只给客户端 remote 用，自己不等待；子 fiber 只等宿主服务。 |
| E | R1 | ✗ | 根 fiber 上的设置路由不归插件 fiber，卸载不撤 (见 S3(5))；AbortSignal 补丁在 `import` 时装上 (`lib/abort-signal-compat.js:191` ✔)；模块级 `sharpWarningHook`、`defaultHtmlScreenshotGovernor` 跨实例共享。 |
| E | R2 | △ | 孪生路由句柄存私有 Map，agent 作用域 restrict 手工簿记；puppeteer 浏览器归工具调用而不归插件 fiber，卸载时调用仍在则活到调用结束；OCR/vtracer 子进程每调用起。 |
| K | R3 | ✗ | **工具名与 @anionex/dsh-vision-toolkit 0.1.54 实际撞名 8 个**：`vision_ground`、`vision_detect`、`vision_trace`、`vision_crop`、`vision_pixel_diff`、`vision_long_screenshot_ocr`、`vision_extract_foreground`、`vision_html_screenshot` (`index.js:3955,4037,4945,4107,4257,4715,5016,5057` ✔；toolkit 侧见 [anionex__dsh-vision-toolkit.md](anionex__dsh-vision-toolkit.md))。另有通用名 `vision_describe`/`vision_ocr`、skill `vision-tools`、provider `deepseek-vision`/`<provider>-vision`；三层 fetch 包装与别的 fetch 包装者相遇时依赖次序。 |
| E | R4 | △ | 持久 (保证不覆盖)：日志、能力档案、OCR 下载、artifacts、自更新改 profile 依赖。进程级全局改动 (`fetch`、`execFile`、`AbortSignal`、`globalThis` 符号键、附件策略) 已在 S3 计入。 |
| T | C1 | ✓ | `dvrNativeVision` 在依赖齐备时无条件提供。 |
| D | C2 | ✗ | 启动时读未注入的 `attachments`，按 `hasBatchAttachmentContract` (`lib/dsh-contract-compat.js:118-121` ✔) 决定是否修附件策略、走哪套设置；`skills` 启动时在才登记 skill (`index.js:5257-5258` ✔)；孪生路由集合取决于别的插件已登记的 provider。 |
| V | C3 | ✗ | fetch 包装的逆"沿链跳过已撤者" (`lib/fetch-wrapper-lifecycle.js:5-13,48-54` ✔)，状态相关；附件策略改写无逆。 |
| D | C4 | ✓ | 未见直接 dispose 启动子 fiber。 |
| D | C5 | ✓ | 未见启动期读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 另未注入 `ctx.get('connection')`。 |
| M | S3 | ✗ | 前置脚本重定义 `window.__ModuleLoader__`，改写宿主客户端模块 `@deepseek-ai/dsh-client-ui-model-selection` 的插件对象 (追加 inject、替换 `apply`) (`lib/vision-model-visibility-boundary-main.js:446-463` ✔)。 |
| E | R1 | △ | `client.js` 内的登记都在 `ctx.effect` 里；前置脚本不属于任何客户端 fiber。 |
| K | R3 | ✗ | `tool.call.toolview` 以 `priority: -10` 登记与 toolkit 同名的 key (`lib/client.js:4906-4911` ✔)，接管 toolkit 工具结果的渲染。 |
| E | R4 | ✗ | 前置脚本对 `__ModuleLoader__` 与宿主模块工厂的改写持续到页面刷新。 |

## 结论

- 各原子最差：M ✗、B ✓、E ✗、K ✗、T ✓、D ✗、V ✗。
- 极大点：**不在模型内 (编排者)**。即使 S3 全部去掉，E (R1)、K、D、V 仍有 ✗，只到活性。
- 与旧审计：旧最高层"不在模型内 (编排者)"，本轮相同。

## 第一轮审计（按四档的链）：dsh-vision-router 3.5.0

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `lib/public-entry.js` (`main`)，`apply` 先套一串 ctx 代理层再转调 `entry.js` → `lib/runtime-composition.js` → `index.js` 的核心 `apply` (`lib/public-entry.js:36-90` ✔，`entry.js` ✔)。`inject = ['tools', 'llm']`，`name = 'vision-router'` (`index.js:219-220` ✔)。无静态 provide；在 `inject(['typert','agents','llm'])` 子 fiber 里动态 `provide('dvrNativeVision')` (`lib/native-vision-control-remote.js:112` ✔)。客户端 `lib/client.js`，`inject = ['settingsScope','slots','locale','sessions','remote']` (`lib/client.js:4921` ✔)；另有十余段浏览器前置脚本经 `webserver/index-inject` 与 `tapIndex` 注入首页 HTML (`lib/client-script-carrier.js:67-91` ✔)。依赖 `puppeteer-core`。包自带 `cordis.patch.yml` 除插入自己一行外还改写别的行 (见 S3)。包很大 (`lib/` 下 210 个模块)，以下按风险模式 Grep 后抽查核对，未逐个通读。
- 一句话功能：给纯文本模型补视觉：注册 `deepseek-vision` 包装路由、`vision-chain` 链式路由、按上游自动生成 `<provider>-vision` 孪生路由，提供 `vision_*` 像素级视觉工具 (定位、裁剪、OCR、像素对比、HTML 截图等)、本地 OCR/Ollama 后端、能力基准与大量设置 UI。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✗ | 顶层只注入 `tools`、`llm`。全包 `ctx.get` 计数：`settings` 28、`attachments` 12、`credentials` 7、`fs` 5、`storageDomain` 2、`sessionProjections` 2、`connection` 2、`systemPrompt`/`skills`/`launchEnvironment`/`configEditor`/`agents` 各 1；另直接读 `ctx.agents` (`lib/session-vision-delegation-boundary.js:11-29` ✔)、`ctx.settings`、`ctx.sessions`、`ctx.fs`。这些可改可选依赖；但 `ctx.root` (`lib/web/dsh-settings-017-root-transport.js:35-39` ✔) 是元层读取，改不成依赖。 |
| 0 | S2 | △ | 无静态 provide；`dvrNativeVision` 在子 fiber 内按 `typert` 可用与否动态提供并向 typert 登记清单 (`lib/native-vision-control-remote.js:105-121` ✔)。名字带 `dvr` 前缀，未见撞名。 |
| 0 | S3 | ✗ | (1) **进程级猴补丁 `globalThis.fetch`**，三处：遗留代理边界 (`lib/legacy-global-proxy-boundary.js:266` ✔)、pi-ai 桥兼容 (`lib/pi-ai-bridge-wire-compat.js:338` ✔)、i18n 边界——按请求体里是否含特定中文提示词改写**任意** fetch 的 JSON body (`lib/runtime-i18n-boundary.js:552-577` ✔)；安装/还原机制见 `lib/fetch-wrapper-lifecycle.js:35-55` ✔。(2) **进程级猴补丁 `child_process.execFile`**：改 `execFile[promisify.custom]`，不可写时直接替换模块导出 `execFile`，再 `syncBuiltinESMExports()` (`lib/tesseract-exec-compat.js:226-299` ✔)，引用计数 + `ctx.effect` 还原 (`:303`、`:339-341` ✔)。(3) 模块求值时给全局 `AbortSignal` 补 `any`/`timeout` 静态方法，永不移除，注释自认 process-global (`lib/abort-signal-compat.js:100-191` ✔)。(4) **改别的插件的服务实例**：对 `ctx.get('attachments')` 得到的附件存储 `Reflect.set(store, 'imageLimits' / 'normalizationPolicy', …)` (`lib/dsh-contract-compat.js:43-54,153-160,193-` ✔)，在 `inject(['attachments'])` 中每次重做 (`:301-314` ✔)，无还原。(5) **挂到根 ctx 上**：`root.inject(['webServer','connection'], …)` 在根上开子 fiber 承载设置路由，注释明说独立于插件 fiber、"Keep the owner reachable for the process life" (`lib/web/dsh-settings-017-root-transport.js:263-299` ✔)，状态存 `globalThis[Symbol.for('dsh-vision-router.…')]` 的 WeakMap (`:22-33` ✔；另 `lib/dsh-settings-017-compat.js:5-18` ✔)。(6) 在每个 agent 作用域上 `tools.restrict({deny})` (`lib/session-vision-mode-boundary.js:197-260` ✔)，卸载时统一释放 (`:385-396` ✔)。(7) **编排者成分**：bundle patch 改写别的 loader 行——给 `modules` 加 `inject: [webServer]`、给 `connection` 加 `inject: [webStartup, webServer]`、整段替换 `attachment-local` 的 config，并按 id 把自己的行重设 `disabled: false` (`cordis.patch.yml` ✔)；路由 `/_dsh/vision-router/self-update` 触发自更新，以子进程跑 `dsh plugin --profile <p> add|update dsh-vision-router` (`lib/maintenance-routes.js:86-88` ✔，`lib/self-update.js:383-436` ✔，要求手动重启)。无 `internal/*` 钩子。 |
| 1 | L1 | ✓ | 组装同步；核心 apply 若返回 promise 由 `runCoreApplyLifecycle` 接住 (`lib/core-apply-lifecycle.js:1-31` ✔)。模型发现延迟 750 ms 用计时器触发 (`lib/live-model-discovery.js:790-800` ✔)，背景基准、Ollama 预热都是 Active 期的反应。抽查未见启动内循环。 |
| 1 | L2 | ✓ | `dvrNativeVision` 只给客户端 remote 用，自己不等待；子 fiber 只等宿主服务。 |
| 2 | R1 | ✗ | 多数模块是"先 `ctx.effect` 登记再动手"，失败即回滚 (`lib/public-entry.js:66-89` ✔、`lib/live-model-discovery.js:836-845` ✔)。但：根 fiber 上的设置路由不归插件 fiber，卸载不撤 (见 S3(5))；AbortSignal 补丁在 `import` 时装上；模块级 `sharpWarningHook` 每个实例覆盖、从不清除 (`lib/sharp-runtime.js:80-83` ✔，`index.js:631` ✔)；`defaultHtmlScreenshotGovernor` 是模块级单例，跨实例共享浏览器槽位 (`lib/adversarial-hardening.js:289` ✔)。 |
| 2 | R2 | △ | 孪生路由在 `llm/adapters-updated` 处理器里 `ctx.llm.registerAdapter([`${provider}-vision`])`，句柄存私有 Map (`index.js:1579-1612` ✔)；agent 作用域 restrict 同样手工簿记。**puppeteer 浏览器**：每次 `vision_html_screenshot` 调用 `launch` 一个 Chrome，`finally` 中关闭，并在工具调用的 `exec.signal` abort 时关闭 (`lib/adversarial-hardening.js:351-415` ✔)；它归工具调用而不归插件 fiber，卸载时若调用仍在进行，浏览器活到调用结束 (核心里另有一份不监听 abort 的旧实现，`index.js:5100-5147` ✔)。本地 OCR 子进程每次调用 spawn，超时 `SIGKILL` (`lib/native-ocr-supervisor.js:157,182` ✔)；vtracer 用 `fork`/`Worker` (`lib/trace-vtracer-process-runtime.js:83`、`lib/trace-vtracer-process.js:26`，未核对回收)。 |
| 2 | R3 | ✗ | **工具名与 @anionex/dsh-vision-toolkit 实际撞名 8 个**：`vision_ground`、`vision_detect`、`vision_trace`、`vision_crop`、`vision_pixel_diff`、`vision_long_screenshot_ocr`、`vision_extract_foreground`、`vision_html_screenshot` (本包 `index.js:3955,4037,4945,4107,4257,4715,5016,5057` ✔；toolkit `lib/tools.js:21-32` ✔)。本包按名字在 agent 作用域 deny 自己的工具 (`lib/session-vision-mode-boundary.js:212-232` ✔)，同名的 toolkit 工具会一并被遮。其余通用名：`vision_describe`/`vision_ocr`/`vision_colors`/`vision_activate`/`vision_bootstrap`/`vision_present`/`vision_materialize`，skill `vision-tools` (`index.js:5262` ✔，toolkit 把它当作自己的旧 skill 名，`lib/exposure.js:14` ✔)，provider id `deepseek-vision`、`vision-chain`、`vision-http` (`index.js:255-256,947` ✔) 和 `<provider>-vision` (可与真实名为 `*-vision` 的 provider 撞)，命令 `vision-cache`、`vision-router`、`vision-history-stabilize`。路由 `/_dsh/vision-router/*` 带前缀。另有多处 `{ global: true }` 监听 (`lib/session-vision-mode-boundary.js:517-576`)；三层 fetch 包装与别的插件的 fetch 包装相遇时结果依赖次序。 |
| 2 | R4 | △ | 持久 (保证不覆盖)：`$DSH_HOME` 下日志、能力档案、原生 OCR 下载与安装、工作区 artifacts；自更新改 profile 依赖。进程级全局改动 (不该存在)：`globalThis.fetch`、`child_process.execFile`、`AbortSignal` 静态方法、`globalThis` 符号键、附件存储策略对象。临时资源：每调用的 Chrome、OCR/vtracer 子进程。 |
| 3 | C1 | ✓ | `dvrNativeVision` 在其依赖齐备时无条件提供。 |
| 3 | C2 | ✗ | 启动时读未注入的 `attachments`，按 `hasBatchAttachmentContract` 决定是否修附件策略、是否套 provider 所有权代理、走哪套设置 (`lib/dsh-contract-compat.js:118-132` ✔，`lib/runtime-composition.js:172-185` ✔)；`skills` 在启动时存在才登记 skill (`index.js:5257-5258` ✔)；孪生路由集合取决于每次 `llm/adapters-updated` 时别的插件已登记哪些 provider。 |
| 3 | C3 | ✗ | fetch 包装的逆"若当前仍是我的包装才恢复，否则沿链跳过已撤者" (`lib/fetch-wrapper-lifecycle.js:5-13,45-55` ✔) 状态相关；附件策略改写无逆。 |
| 3 | C4 | ✓ | 未见直接 dispose 启动子 fiber。 |
| 3 | C5 | ✓ | 未见启动期读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 另未注入 `ctx.get('connection')` (`lib/client.js:4817` ✔)。 |
| 0 | S3 | ✗ | 宿主经 `webserver/index-inject`/`tapIndex` 往首页注入十余段前置脚本 (`lib/client-script-carrier.js:67-91` ✔)。它们重定义 `window.__ModuleLoader__` 访问器，包装 `load`/`create` (`lib/vision-model-visibility-boundary-main.js:466-518` ✔；`lib/local-remote-settings-permission.js:395-461` ✔ 等)；其中模型选择那段**改写宿主客户端模块 `@deepseek-ai/dsh-client-ui-model-selection` 的插件对象**：往 `inject` 追加 `settingsScope`，并替换 `apply` 给它代理过的 ctx (`lib/vision-model-visibility-boundary-main.js:4,446-463` ✔)。其余几段包装本包自己的 `apply`。 |
| 2 | R1 | △ | `client.js` 内的 slot/locale 登记都在 `ctx.effect` 里 (`lib/client.js:4734,4902-4917` ✔)；前置脚本不属于任何客户端 fiber。 |
| 2 | R3 | ✗ | `tool.call.toolview` 以 `priority: -10` 登记 `vision_crop`、`vision_pixel_diff`、`vision_trace`、`vision_extract_foreground`、`vision_html_screenshot`、`vision_long_screenshot_ocr`、`vision_ground` 等 key (`lib/client.js:4394-4403,4902-4915` ✔)，与 toolkit 客户端同 key 的视图 (默认 priority) 相遇，本包的视图 (-10) 会接管 toolkit 同名工具结果的渲染 (宿主 ui-slots 按 priority 升序遮蔽，最低者渲染；2026-12-06 更正，原写反)。 |
| 2 | R4 | ✗ | 前置脚本对 `window.__ModuleLoader__` 与宿主模块工厂的改写持续到页面刷新，无撤销。 |

**最高层**：不在模型内 (编排者)。决定性证据是 S3：三处进程级 `globalThis.fetch` 补丁、`child_process.execFile` 补丁、改写附件服务实例的策略对象、在根 ctx 上开不随插件卸载的子 fiber 并用 `globalThis` 跨实例存状态、bundle patch 改写别的 loader 行与自更新；客户端前置脚本改写宿主模块的插件对象。
**升级路径**：(1) 去掉全局 fetch 包装，代理与 i18n 改为只在自己发出的请求上做 (自带 dispatcher)；tesseract 兼容改为直接调用 `spawn` 而不补 `execFile`；(2) 附件上限交给用户配置，不再改服务实例；(3) 设置路由放回插件 fiber，接受重配时中断的代价，删去 `globalThis` 注册表；(4) bundle patch 只插自己的行，别的行的依赖修正交给宿主；自更新交给插件管理器；(5) 客户端前置脚本改为宿主提供的扩展点。做完 (1)–(5) 才进第 0 层。第 2 层还要把工具名改带前缀 (至少与 toolkit 错开)、provider id 改成 `vision-router-*`；第 3 层要把 `attachments`、`skills` 声明为可选依赖，并接受孪生路由集合随别的插件变化 (这是功能本身，只能标注)。

- 真实宿主补记 (2026-12-06, `checker/real/run-newround.sh vision`)：与 vision-toolkit 同装；agent 里激活 toolkit 后，那个 agent 用的 `vision_ground` 等是 toolkit 的定义，全局仍是本插件的。审计说本插件按名字隐藏会连带隐藏 toolkit 的同名工具，没有出现 (激活后 11 个都看得见)。见 checker/FINDINGS.md "第三轮审计在真实宿主上的复现"。
