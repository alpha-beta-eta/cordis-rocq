# @michengai/dsh-codex-ui 2.4.3

首次审计。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，而且是**编排者**。`cordis.patch.yml` 一次插入 7 个宿主条目 ✔，每个对应一个子路径导出：
  - `codex-ui` → `lib/index.mjs`，`inject = ["webServer", "profileContext", "pluginManager"]` (`lib/index.mjs:753-757` ✔)：依赖管理 (经宿主 `pluginManager` 安装、更新同作者的 11 个插件与 dshmarket) 与工作区分区存储两条路由，外加 composer 停用时的兜底路由。
  - `codex-ui-session-title` → `lib/session-title-plugin.mjs`，`inject = ["sessionTitle", "llm", "loader"]` (`:2429-2434` ✔)：接管会话标题生成。
  - `codex-ui-composer` → `lib/composer-plugin.mjs`，`inject = ["webServer", "llm"]` (`:859-860` ✔)：输入框的下一句预测与模型目录路由。
  - `codex-ui-desktop-menu` → `lib/desktop-menu-plugin.mjs`，`inject = ["webServer"]` (`:545-546` ✔)：桌面版标题栏菜单，含"重启应用"。
  - `codex-ui-settings-skin`、`codex-ui-sidebar`、`codex-ui-theme` → 各一条 `webServer` 状态路由 (`lib/settings-skin-plugin.mjs:3-4`、`lib/sidebar-plugin.mjs:3-4`、`lib/theme-plugin.mjs:3-4` ✔)。
  - 无 provide。客户端 `lib/client.js` (打包，16884 行)，`inject = ["slots", "locale", "sessions", "conversation", "inputTriggers", "layout", "uiWorkspace", "workspaces", "remote"]` (`lib/client.js:16777-16787` ✔)。
- 一句话功能：把 dsh 的 Web/桌面界面换成 Codex 风格：输入框增强与预测补全、设置页皮肤、毛玻璃主题、侧栏分区与未读、桌面标题栏菜单与一键重启，另接管会话标题，并在关于页里一键安装、更新同作者的插件套件。

## 宿主

7 个条目合并打分，证据注明出自哪个文件。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取：`profileContext` 在共用的 `resolveCurrentProfile` 里经 `ctx.get` 读 (`lib/profile-resolver-DSHfL3KW.mjs:36` ✔)，除主条目外的 6 个条目都不注入它；composer 读 `connection`、`sessions`、`agentDefaultModel` (`lib/composer-plugin.mjs:247,291,498` ✔)；主条目读 `desktopProfiles`、`connection` (`lib/index.mjs:188,739` ✔)；session-title 读 `settings`、`locale` (`lib/session-title-plugin.mjs:2195-2196` ✔)。都带判空。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | (1) **编排别的插件**：session-title 注入 `loader`，在 `loader.entries()` 里找官方标题插件 (`@deepseek-ai/dsh-session-title-first-prompt-llm` 等)，`entry.update({ disabled: true })` 再 `entry.fiber.dispose()`，卸载时 `entry.update({ disabled: original })` 还原 (`lib/session-title-plugin.mjs:2288-2294,2347-2378,2363-2367` ✔)。主条目的 POST 路由经 `pluginManager.installBundle`/`updateBundle` 安装或更新 12 个包 (`lib/index.mjs:92-141,430-474,798-800` ✔)。(2) **猴补丁服务**：把 `sessionTitle` 服务**原型**上的 `register` 换成包装，id 不是 `codex-ui-session-title` 的 provider 一律静默返回空逆 (`lib/session-title-plugin.mjs:2300-2331` ✔)；卸载时直接删服务实例的 `registration` 字段 (`:2407-2408,2414` ✔)。(3) **自我重启**：desktop-menu 的 `?action=restart` 写一个助手脚本到临时目录并 detached 运行，助手 `taskkill /PID <Electron 主进程> /F`，3 s 后再强杀宿主进程，然后重新拉起应用 (`lib/desktop-menu-plugin.mjs:216-237,288-297,319-334,509-515` ✔)。另：各条目读 profile 的 `cordis.patch.yml` 判断自己是否被停用 (`lib/profile-resolver-DSHfL3KW.mjs:71-88` ✔)，只读，单看算 △。 |
| B | L1 | △ | session-title 的 `apply` 返回 `lifecycle.ready` (`lib/session-title-plugin.mjs:2439` ✔)，它要等另一个插件的 `entry.update` 与 `fiber.dispose()` 完成 (`:2350-2378` ✔)，本插件的启动步何时结束取决于别的 fiber 的卸载。其余条目的 `apply` 同步、有界。 |
| B | L2 | ✓ | 只 inject 宿主服务，无 provide、无 spawn；7 个条目互不依赖。 |
| E | R1 | △ | 路由都在 `ctx.effect` 里注册并返回 disposer (`lib/index.mjs:761-772,773-913` ✔，`lib/composer-plugin.mjs:882-930` ✔，`lib/desktop-menu-plugin.mjs:568-579` ✔)。但：模块级状态跨重载保留，`cache`/`pending`/`progressState`/`installing` (`lib/index.mjs:8-9,346,399` ✔)、`catalogCache` (`lib/composer-plugin.mjs:775` ✔)；composer 在一个 effect 的执行体里调用 `apply$1`，后者再登记 3 个 `ctx.effect`，外层返回空逆 (`lib/composer-plugin.mjs:877-881,87-109` ✔)，内层仍挂在同一 fiber 上，能撤销但写法依赖这一点；desktop-menu 在 `apply` 时就 `mkdirSync` 临时目录 (`lib/desktop-menu-plugin.mjs:410-413` ✔)，不撤销。 |
| E | R2 | ✗ | 重启助手在路由处理器里 detached + `unref()` 启动 (`lib/desktop-menu-plugin.mjs:323-334` ✔)，不归任何 fiber：请求重启后立刻停用本插件，助手照样杀掉并重开应用。依赖安装在请求处理器里 `await pluginManager.installBundle` (`lib/index.mjs:465-474` ✔)，卸载时不取消。 |
| E | R4 | △ | 有意持久：`<profile>/plugin-data/michengai.dsh-codex-ui/workspace-sections.json` (`lib/index.mjs:581-584,643-658` ✔)；装进 profile 的插件。临时：`$TMP/dsh-codex-ui-restart/` 的日志与状态 (`lib/desktop-menu-plugin.mjs:347-353` ✔)，助手脚本执行完自删 (`:314` ✔)。改了别的插件的配置：官方标题插件 loader 条目的 `disabled`，正常卸载时还原，但源码注释自承"共享 options 仍可能被其他配置写入持久化" (`lib/session-title-plugin.mjs:2340` ✔)，进程中途退出时停用状态可能留在盘上。 |
| K | R3 | △ | 路由都在 `/api/michengai/dsh-codex-ui/` 下 (`lib/profile-resolver-DSHfL3KW.mjs:5-19` ✔)。但主条目会在磁盘配置说 composer 已停用时注册**同一路径** `/composer` (`lib/index.mjs:672-676` ✔，composer 自己在 `lib/composer-plugin.mjs:885-887` ✔)，两者互斥靠"磁盘配置与实际加载一致"；经插件管理在运行期停用而不写盘时，两边可能都不注册或都注册。原型上的 `register` 包装会挡掉任何别的标题 provider (`lib/session-title-plugin.mjs:2311-2315` ✔)，不只是官方那个；尚未找到与具体热门插件撞上的实例，故不记 ✗。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | session-title 是否接管取决于启动时 loader 条目的状态：恰有一个启用的官方条目才接管，零个或多个就跳过 (`lib/session-title-plugin.mjs:2353-2390` ✔)，这个状态别的插件或用户可在并发中改；原型包装是否新装取决于先前是否已有实例装过 (`:2305-2319` ✔)。主条目与 composer 的分支看磁盘配置 (`lib/index.mjs:673` ✔，`lib/composer-plugin.mjs:878` ✔)，属环境探测，单看是 △。 |
| D | C4 | △ | 不 dispose 自己 spawn 的子 fiber；dispose 的是官方标题插件的根 fiber (`lib/session-title-plugin.mjs:2372,2378` ✔)。对根 fiber 用 `O-Dispose` 在演算里本身合规，越界之处已记在 S3。 |
| D | C5 | ✓ | 启动期不读分发结果。 |
| V | C3 | ✗ | 原型包装的逆是"守卫集合空了就把 `register` 恢复为首次安装时保存的原值" (`lib/session-title-plugin.mjs:2323-2330` ✔)，其间别人对原型的修改会被冲掉；loader 条目的逆只在 `ownsDisabledState()` 时才执行 (`:2361-2366` ✔)。两者都与状态相关。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.get("theme")` (`lib/client.js:3900,3930` ✔)；读 `globalThis.__DSH_DIRECTORY_PICKER__` (`:11916` ✔)。 |
| M | S3 | △ | 不改服务实例；用 14 个 `MutationObserver` 与注入的样式改写官方组件渲染出的 DOM (例如 `lib/client.js:405,9735,16155` ✔)，与 dsh-archive-manager 客户端同类。 |
| E | R1 | △ | 各观察者都在 `ctx.effect` 里并返回清理 (`lib/client.js:16795-16860` ✔)；模块级 `clientContext` 不随卸载清除 (`:16788-16794` ✔)。 |
| E | R4 | △ | 写宿主自己的 localStorage 键 `dsh.conversation.contentWidth`：加载时若无有效值就写 640 (`lib/client.js:10767-10773` ✔)，拖拽时再写 (`:10800` ✔)，卸载不还原。 |
| K | R3 | ✓ | slot id、样式 id、属性名带 `codex-ui`/`dcu` 前缀。 |

客户端不比宿主差。

## 结论

- 各原子最差 (宿主)：M ✗，B △，E ✗，K △，T ✓，D ✗，V ✗。
- 极大点：**不在模型内 (编排者)** (S3 ✗：用 `loader` 停用并卸载官方标题插件、经 `pluginManager` 装卸插件、猴补丁 `sessionTitle` 原型、强杀并重启宿主)。
- 与上一轮比：上一轮未审。越界集中在三个条目 (主条目、session-title、desktop-menu)。settings-skin、sidebar、theme、composer 四个条目单独看没有 ✗ (只有 S1 读未注入的 `profileContext` 等、读 profile 配置、composer 的模块缓存与 C2 磁盘配置分支这些 △)，可到合流。
