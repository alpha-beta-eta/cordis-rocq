# dsh-vision-router 3.5.0

上一轮审计的也是 3.5.0 ([plugin-audit/dsh-vision-router.md](../plugin-audit/dsh-vision-router.md))，本地没有更新的版本，代码无变化。包很大 (`lib/` 下 210 个模块)，同旧审计一样按风险模式检索后抽查；下表各 ✗ 的证据在同一个包里重新打开核对，判定不变。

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
