# dsh-image-gen 0.12.6

上一轮审计 0.11.4。0.11.4 → 0.12.6 与判定有关的差别：
- **修好**：systemPrompt 子 fiber 里的嵌套 `inject(["credentials"])` 改挂在 `promptCtx` 上 (`lib/index.js:33148` ✔)，不再每次重载在根 fiber 上多一个子 fiber。上一轮 R1 的主要缺陷消失。
- **仍在**：`settings.installSection(ctx, …)` 仍把根 `ctx` 交出去 (`lib/index.js:34503` ✔)；订阅登录的 OAuth 回调服务器仍不登记 (`:12760` → `:11889` ✔)。
- **新增**：按供应商的代理设置，模块级的 undici `Agent` 与至多 32 个代理连接池 (`lib/index.js:6453-6480` ✔)，卸载时不关闭；新工具 `decompose_image_layers` (`:34000` ✔)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (打包单文件，34511 行，内含 vendored 的 dsh 库代码)，`inject = ["tools", "attachments", "credentials"]` (`lib/index.js:32759-32763` ✔)，`apply` 在 `:32933` ✔；`connection`、`webServer` (两处)、`systemPrompt`、`settings` 走 `ctx.inject` 子 fiber (`:32991,32998,33146,33172,34498` ✔)；无 provide。`cordis.patch.yml` 插入条目 `image-gen`。客户端 `lib/client.js`，`inject = ["slots","connection","remote","locale"]` (`lib/client.js:125812-125817` ✔)。
- 一句话功能：给 DSH 加图像生成与编辑工具 (Gemini、OpenAI 兼容、Seedream、DashScope、ComfyUI、订阅 OAuth 通道等)，外加画廊、无限画布、灵感库与一组宿主 HTTP 路由。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 插件自身代码无未注入的 `ctx.get`；可选服务都用 `ctx.inject`。bundle 中 `this.ctx.get("approval"/"ptcRuntime"/…)` (`:1768,4668-4674` ✔) 属 vendored 库代码。绕过服务直接读 `~/.dsh/storages/workspace.json` (`:8474,8493` ✔)，不经任何键。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | △ | settings 子 fiber 里把根 `ctx` 交给 `settings.installSection(ctx, …)` (`:34503` ✔)，登记落在根 fiber 而不是 settingsCtx 上。无元层钩子、无猴补丁。上一轮的另一处 (根 ctx 上的嵌套 inject) 已修。 |
| B | L1 | ✓ | 启动同步、无循环；缓存清理是 30 s 一次加每日 `setInterval`，在 `ctx.effect` 中并 `unref` (`:32964-32988` ✔)。 |
| B | L2 | ✓ | 无 provide/spawn。 |
| E | R1 | △ | 路由在 `webCtx.effect` 里，提示上下文在 `promptCtx.effect` 里 (`:33155-33164` ✔)，`tools.register` 由宿主挂到调用者 fiber (`:4767` ✔)。剩下的缺口：`installSection(ctx, …)` 的登记在 settings 离开时不随之撤销 (installSection 内部是否另行处理看不到)。 |
| E | R2 | ✗ | 订阅登录 `beginLogin` 在 HTTP 处理器里 (`:13477` ✔) 起 OAuth 回调服务器，固定端口 `server.listen(port)`，最长 10 分钟 (`:12752-12764` ✔，`:11843-11889` ✔)，不登记到任何 fiber，插件卸载后仍监听。ZIP 导出任务表是模块级状态 (`:9445,9489` ✔)。 |
| E | R4 | △ | 有意持久：凭据库中的 API key 与订阅 OAuth token (`:12778,12783` ✔)、原图 vault、请求图片缓存、保存进工作区的图片、settings。新增的模块级连接池 `direct`/`proxyAgents` 卸载时不关 (`:6453-6480` ✔)，跨重载留在模块里；超出 32 个时会关最旧的，所以有上界。 |
| K | R3 | △ | 工具名 `generate_image`、`generate_images`、`edit_image`、`decompose_image_layers`、`canvas_state`、`view_canvas`、`find_inspiration` (`:33375,33463,33715,34000,7202,7249,34100` ✔) 无前缀，可能与其他图像插件撞名，尚未找到实际撞名；路由都在 `pluginRoute(...)` 下 (`:5712-5747` ✔)；提示段名带前缀 (`:33156,33161` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✓ | 根 fiber 的登记集合固定；可选服务都经静态 `ctx.inject` 子 fiber。`refreshImageToolContext()` 的异步结果只影响惰性的提示文本。 |
| D | C4 | ✓ | 不 dispose 启动子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |
| V | C3 | △ | 工具、路由、提示段、监听器都按名登记；`settings.installSection` 的逆是否状态相关看不到 (在宿主 settings 服务里)，上一轮记"未确认"，这里记 △。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `configForms`、`settingsScope` (`lib/client.js:125832-125833` ✔)；`locale` 已注入却用 `ctx.get` 读 (`:125835`)。 |
| E | R1 | ✓ | 样式、监听、slot 登记在 effect/`slots.inject` 中 (`:125847-125856` ✔)；`indexedDB.deleteDatabase("dsh_image_gen_canvas")` (`:125859` ✔) 是启动期一次性清旧库。 |
| D | C2 | ✗ | 启动时按 `configForms` 是否存在选设置作用域 (`:125832-125834` ✔)；`uiConversation` 子 fiber 置 `promotion.enabled = true` 后不复位 (`:125867` ✔)。 |

## 结论

- 各原子最差 (宿主)：M △，B ✓，E ✗，K △，T ✓，D ✓，V △。
- 极大点：宿主**活性**；恢复只差 E (OAuth 回调服务器不登记)。客户端也是活性 (D ✗ 不影响活性)。
- 与上一轮比：上一轮最高层 1 (宿主与客户端)，按格的结果相同。0.12.6 修好了嵌套 inject 挂错 ctx，但 R2 未动；把回调服务器的 `close` 登记到 fiber 上即可到合流 (C3 的 △ 需确认)。

## 第一轮审计（按四档的链）：dsh-image-gen 0.11.4

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (打包单文件，33802 行，内含 vendored 的 dsh-llm/dsh-tools/dsh-sandbox/dsh-credentials 等库代码)，`inject = ["tools", "attachments", "credentials"]`(`lib/index.js:32263` ✔)，`apply` 在 `:32390`；`connection`、`webServer`(两处)、`systemPrompt`、`settings` 走 `ctx.inject` 子 fiber；无 provide。客户端 `lib/client.js` (134503 行)，`inject = ["slots","connection","remote","locale"]`(`lib/client.js:132072` ✔)，`apply` 在 `:132091`。
- 一句话功能：给 DSH 加图像生成/编辑工具 (Gemini、OpenAI 兼容、Seedream、DashScope、ComfyUI、订阅 OAuth 通道等)，外加画廊、无限画布工作台、灵感库与一组宿主 HTTP 路由。

宿主端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 插件自身代码无 `ctx.get`；可选服务都用 `ctx.inject` (`:32448`、`:32455`、`:32603`、`:32629`、`:33789` ✔)。bundle 中的 `this.ctx.get("approval"/"ptcRuntime"/…)`(`:1762`、`:4662` 等) 属 vendored dsh 库代码，未见被本插件实例化为服务。另：绕过服务直接读 DSH 自己的存储文件 `~/.dsh/storages/workspace.json`(`:8355-8370` ✔)，不经过任何键。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | △ | settings 子 fiber 里把**根** `ctx` 交给 `settings.installSection(ctx, …)`(`:33794` ✔)，登记落在根 fiber 而不是 settingsCtx 上；systemPrompt 子 fiber 里又在**根** `ctx` 上 `ctx.inject(["credentials"], …)`(`:32605` ✔，见 R1)。无元层钩子、无猴补丁。 |
| 1 | L1 | ✓ | 启动同步、无循环；缓存清理是 30s 一次性 + 每日 `setInterval`，在 `ctx.effect` 中并 `unref` (`:32437-32446` ✔)。 |
| 1 | L2 | ✓ | 无 provide/spawn，无环。 |
| 2 | R1 | △ | 路由都在 `webCtx.effect` 里 (`:32458` 起 ✔)，`systemPrompt.context` 在 `promptCtx.effect` 里 (`:32613-32622` ✔)，`tools.register` 直接调用 (`:7094`、`:32815` 等，依赖 dsh 自动挂 fiber)。缺陷：`:32605` 的嵌套 `ctx.inject(["credentials"])` 挂在根 fiber 上，systemPrompt 每重载一次就多一个 credentials 子 fiber 和两份 `credentials/*` 监听器，systemPrompt 离开时不回收；`credentials` 本已在根 inject 中，这层 inject 多余。`installSection(ctx…)` 同理，settings 离开时登记不随之撤销 (未确认 installSection 内部是否另行处理)。 |
| 2 | R2 | ✗ | 订阅登录 `beginLogin` 在 HTTP 处理器里起 OAuth 回调服务器，固定端口 `server.listen(port)`，最长 10 分钟超时 (`:11548-11594` ✔、`:12456` ✔)，未登记到任何 fiber，插件卸载后仍监听。ZIP 导出任务表是模块级状态 (`ensureJob`/`cancelZipJob`，`:9389`、`:9425`)。生成请求的心跳 `setInterval` 在 `finally` 中清除 (`:32040-32053` ✔)。 |
| 2 | R3 | △ | 工具名 `generate_image`、`generate_images`、`edit_image`、`canvas_state`、`view_canvas`、`find_inspiration`(`:7095`、`:7142`、`:32816`、`:32895`、`:33137`、`:33397` ✔) 无前缀，与其他图像插件可能撞名；路由全部在 `/plugins/dsh-image-gen/` 下 (`:5702-5747` ✔)；systemPrompt 段名带前缀。 |
| 2 | R4 | △ | 持久 (保证不覆盖)：凭据库中的 API key 与订阅 OAuth token (`:12474-12479` ✔)、原图 vault、请求图片缓存、保存进工作区的图片、settings。delete 路由会删工作区内文件 (`:32539` ✔)。进程级：未见改 `process.env`、全局 fetch/agent。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✓ | 根 fiber 的登记集合固定；可选服务全部经 `ctx.inject` 静态子 fiber。`refreshImageToolContext()` 的异步结果只影响提示文本 (惰性 `text` 函数)，不影响登记。 |
| 3 | C3 | 未确认 | 工具/路由/提示段/监听器都是按名字登记；`settings.installSection` 的逆是否状态相关看不到 (在宿主 settings 服务里)。 |
| 3 | C4 | ✓ | 不直接 dispose 启动子 fiber。 |
| 3 | C5 | ✓ | 启动期不读分发结果。 |

客户端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `configForms`、`settingsScope`(`lib/client.js:132092-132093` ✔)、`remote.credentials`(`:132186` ✔)；`locale`/`remote`/`connection` 已注入。`sessions`、`uiSession`、`uiConversation`、`sidebarRightTabs`、`remote.credentials` 另有 `ctx.inject` 子 fiber。 |
| 2 | R1 | ✓ | 样式、监听、slot 登记在 effect/`slots.inject` 中；`indexedDB.deleteDatabase("dsh_image_gen_canvas")`(`:132119` ✔) 是启动期一次性清旧库，属持久外部状态。 |
| 3 | C2 | ✗ | 启动时按 `configForms` 是否存在决定用哪套设置作用域 (`:132092-132094` ✔)，`credentialsRef` 初值也看未注入服务是否已在；`uiConversation` 子 fiber 置 `promotion.enabled = true` 后不复位 (`:132127` ✔)。 |

**最高层**：宿主 1；客户端 1 (S1 △ 需标注)。宿主卡在 R2 (OAuth 回调服务器不登记) 与 R1 (嵌套 inject 挂错 ctx)。
**升级路径**：(1) `:32605` 改为 `promptCtx.inject` 或直接删掉 (credentials 已注入)；`installSection` 传 `settingsCtx` → R1 ✓；(2) OAuth 回调服务器的 `close` 用 `ctx.effect` 登记 (或接一个随 fiber abort 的 signal) → R2 ✓，宿主到 2；(3) 工具名加前缀 → R3 ✓。若 `installSection` 的逆与状态无关，宿主可到 3。客户端把 `configForms`/`settingsScope` 的二选一改成两个静态 `ctx.inject` 子 fiber，可去掉 C2 ✗。

**EDSL 改写** (edsl/PROTOTYPE.md 10.46)：宿主半侧按升级路径 (1)(2) 改写，不改原插件：回调重放时对根 ctx 的 inject 落在那个子 fiber 上 (R1)，订阅登录的回调服务器记在外层资源上、卸载时按原插件自己的协议关掉 (R2)。R2 在真实宿主上复现；R1 在桩宿主上复现，真实宿主上被 tools 对 systemPrompt 的依赖盖住 (checker/FINDINGS.md)。
