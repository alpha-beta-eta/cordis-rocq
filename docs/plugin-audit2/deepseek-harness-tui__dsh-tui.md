# @deepseek-harness-tui/dsh-tui 0.20.2

上一轮审计的也是 0.20.2 ([plugin-audit/deepseek-harness-tui__dsh-tui.md](../plugin-audit/deepseek-harness-tui__dsh-tui.md))，本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对，判定不变。旧证据里的路径省略了目录前缀，这里写全 (`D` = `lib/types/dsh-adapter`)。

> 定位同旧审计：它主要是一个独立的终端前端程序 (`bin/dsh-tui.js`)，装进 dsh 的身份是一个 bundle (`package.json` 的 `dsh.bundle.patch = ./cordis.patch.yml`)。这里只审以 Cordis 身份装进 dsh 的部分：bundle 补丁、主行 `dsh-tui` 与补丁插入的 `dsh-tui-*` 服务行。自建宿主路径与启动器不评。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是 bundle，带一组 Cordis 插件。补丁 `disabled: true` 关掉 dsh-base 的 21 行 (`cordis.patch.yml:71-170` ✔)，覆盖若干行的 config，再插入 19 行。主行 `name = 'dsh-tui'`、`inject = ['agents']` (`D/index.js:11,21` ✔)，等 Loader 安定后再 `ctx.plugin({ name: 'dsh-tui-runtime' })` (`D/index.js:196-203` ✔)。服务行 provide `tuiWorkspaces`、`tuiCommandTrees`、`tuiSettingsSections`、`tuiScenes`、`tuiPanels`、`tuiPluginHost` 等、`tuiDialogs` 等七个扩展服务、`dshAuth`；另转导出 `dsh-working-activity`。无浏览器客户端。
- 一句话功能：DeepSeek Harness 的交互式终端界面 (Ink/React)，在运行期创建或恢复 agent 会话，并给其他插件开放场景、侧栏、对话框、状态栏、快捷键、主题、OAuth 登录等 UI 扩展面；退出界面时销毁整棵应用树并结束进程。

## 宿主 (bundle 补丁 + 主行 + 服务行)

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✗ | 主行读 `ctx.get('loader')` 并等整个 Loader (`D/index.js:196-197` ✔)；运行体 `ctx.get` 大量未注入服务，如 `userQuestions` (`D/plugin.js:1048` ✔)、`tuiWorkspaces` (`D/plugin.js:1144` ✔)；`dsh-auth` 的 `inject = []`，`dshAuth` 等全部 `ctx.get` (`D/oauth/index.js:168` ✔)。未注入读取本身记 △，记 ✗ 是因为 `ctx.root` 与 `registry._internal` 的元层读取 (`D/host-access.js:314-330` ✔) 改不成依赖。 |
| M | S2 | △ | provide 键都是带前缀的字面量；但 `dshAuth` 用 `ctx.get('dshAuth') ?? new DshAuthService(ctx)` (`D/oauth/index.js:168` ✔)、`userQuestions` 同样 (`D/plugin.js:1048` ✔)：键被占用就复用别人的实例，provide 集合随别的行而变。 |
| M | S3 | ✗ | (1) 模块求值时猴补丁 Cordis 核心原型：`installGlobalFiberInstrumentation()` (`D/host-access.js:35` ✔) 替换 `Fiber.prototype._execute` (`:285-292` ✔)；(2) 把根 fiber、registry、events、reflect 的方法换成守卫 (`guardFiberMethod`，`:610-615` ✔)；(3) `internal/plugin`、`internal/status` 全局监听挂在根上 (`:158-159` ✔)，准入加载器再挂一个 `internal/status` (`D/admission-loader.js:173` ✔)，`internal/listener` 裁决别的插件的订阅 (`D/decision-guard.js:459` ✔)；(4) 编排者：补丁关掉 dsh-base 行并按 `ctx.loader.entries()` 条件插入官方行 (`cordis.patch.yml:220-379` ✔)，退出时 `ctx.root.fiber.dispose()` (`D/plugin.js:4245` ✔) 后 `process.exit` (`:4207-4209` ✔)；(5) `globalThis` 跨实例入口槽，第二个 `dsh-tui` 行闲置 (`D/index.js:221-224` ✔)。 |
| B | L1 | △ | `apply` 本身有界，准入重试有上限。但主行把运行体推迟到 `loader.await()` 之后 (`D/index.js:197` ✔)：启动依赖整棵树先安定。 |
| B | L2 | ✓ | 代码层 inject 只有 `agents`；服务行互不 inject，主行只等服务行，无环。 |
| E | R1 | ✗ | `dsh-tui-runtime` 子 fiber 在 `loader.await().then(...)` 回调里才 `ctx.plugin` (`D/index.js:197-203` ✔)，`disposed` 标志挡不住回调与卸载交错；原型补丁在 `import` 时打上，不在任何 fiber 上；根上的 `internal/*` 监听从不撤销 (`D/host-access.js:158-159` ✔)。 |
| E | R2 | ✗ | 运行期经 `pluginManager` 装卸插件；退出、`/update`、重启时 dispose 根 fiber 再 `process.exit` (`D/plugin.js:4207-4245` ✔)，5 s 兜底计时器直接 `process.exit(fallback)` (`:4232-4237` ✔)。 |
| K | R3 | ✗ | `dsh-auth` 对 `openai`、`openai-codex`、`anthropic`、`xai`、`meta` (`D/oauth/profiles.js:20` ✔) 逐个 `llm.registerAdapter([id])`，冲突只打日志 (`D/oauth/index.js:236-245` ✔)，与 dsh-llm-pi-ai 的同名路由相撞；命令名 `auth` (`:256` ✔)、bundle 行 id `working-activity` (`cordis.patch.yml:495` ✔) 不带前缀；入口槽先到先得。 |
| E | R4 | ✗ | 进程级不该存在的改动：`Fiber.prototype._execute` 补丁、根上方法替换、`globalThis` 符号槽。持久 (保证不覆盖)：`~/.dsh-tui/*.json` 偏好、OAuth 凭据、扩展授权文件、Windows 注册表键。 |
| T | C1 | △ | 服务行无条件 provide；`dshAuth`/`userQuestions` 只在缺席时 provide (见 S2)。 |
| D | C2 | ✗ | 补丁里 10 处 `disabled: !!js` 读 `ctx.loader.entries()` 判断官方行在不在 (`cordis.patch.yml:220-379` ✔)；运行体按 `tuiWorkspaces` 等在不在走退化路径 (`D/plugin.js:1144-1150` ✔)，按入口槽走两条 `apply` 分支；读 `process.env`/`platform`/`cwd()`。 |
| V | C3 | △ | 运行期 `/permission`、`/model` 写持久偏好，下次启动盖过行配置；外部状态，不是服务的逆。 |
| D | C4 | ✗ | dispose 的是**根 fiber** (`D/plugin.js:4245` ✔)。 |
| D | C5 | ✓ | 启动期不读有序分发的结果。 |

## 结论

- 各原子最差：M ✗、B △、E ✗、K ✗、T △、D ✗、V △。
- 极大点：**不在模型内 (编排者)**。五类越界占全 (核心原型补丁、根上不可撤销的方法替换、`internal/*`、编排别的行并 dispose 根、`globalThis` 入口槽)。
- 与旧审计：旧最高层"不在模型内 (编排者)"，本轮相同。
