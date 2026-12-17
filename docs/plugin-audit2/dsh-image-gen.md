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
