# @deepseek-harness-tui/dsh-tui 0.20.2

上一轮审计的也是 0.20.2（见本文"第一轮审计"一节），本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对，判定不变。旧证据里的路径省略了目录前缀，这里写全 (`D` = `lib/types/dsh-adapter`)。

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

## 第一轮审计（按四档的链）：@deepseek-harness-tui/dsh-tui 0.20.2

> **先说明定位**：它主要是一个**独立的终端前端程序**，不是普通插件。`bin/dsh-tui.js` (`dsh-tui`/`dst`) 是双态启动器：全局副本只负责首次运行时执行 `dsh plugin --profile dsh-tui add <本包>`，再转交 profile 内的副本；profile 副本要么启动 `dsh --profile dsh-tui`，要么经 `lib/types/dsh-adapter/host-entry.js` 自己加载已安装 dsh 的宿主模块、**自建 Cordis 根**并挂载界面 (`host-dsh.js:1-7` ✔，`host-entry.js:1-6` ✔)。peerDependencies 列的 40 个 `@deepseek-ai/*` 包 (dsh-app-boot、dsh-cordis-host-runner 等) 就是为这条自建宿主的路准备的。它装进 dsh 的身份是一个 **bundle**：`package.json` 的 `dsh.bundle.patch = ./cordis.patch.yml` ✔，在 dsh-base 之上叠一层 profile。下文只审计以 Cordis 身份装进 dsh 的那部分，即 bundle 补丁、主行 `dsh-tui`，以及补丁插入的 `dsh-tui-*` 服务行。`host-entry`/`host-dsh` 的自建宿主路径与启动器只作背景，不评。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是 bundle，带一组 Cordis 插件。
  - **bundle 补丁** `cordis.patch.yml`：`disabled: true` 关掉 dsh-base 的 21 行 (`tool-bash`、`tool-fs`、`tool-subagent`、`plan-mode` 等，`cordis.patch.yml:71-170` ✔)，覆盖 `system-prompt`/`llm-deepseek`/`sandbox-policy`/`approval` 等行的 config，再 `insert` 19 行 (`:207-499` ✔)。
  - **主行** `dsh-tui` → `lib/types/index.js` → `dsh-adapter/index.js`：`name = 'dsh-tui'`，代码层 `inject = ['agents']` (`dsh-adapter/index.js:11,21` ✔)；行级 inject 另加 `workspaceRegistry` 与 8 个 `tui*` 服务 (`cordis.patch.yml:412` ✔)。`apply` 不直接干活，等 Loader 安定后再 `ctx.plugin({ name: 'dsh-tui-runtime' })`，真正的运行体是 `dsh-adapter/plugin.js` 的 `apply` (4254 行)。
  - **服务行**及其 provide：
    - `dsh-tui-workspaces` → `tuiWorkspaces`。
    - `dsh-tui-command-trees` → `tuiCommandTrees`。
    - `dsh-tui-settings-sections` → `tuiSettingsSections`。
    - `dsh-tui-scenes` → `tuiScenes`。
    - `dsh-tui-panels` → `tuiPanels`。
    - `dsh-tui-plugin-host` → `tuiPluginHost`、`tuiEffectLedger`、`tuiPluginStorage`、`tuiMessageObserver` (`plugin-host.js:775-787` ✔)。
    - `dsh-tui-extensions` → `tuiDialogs`、`tuiStatus`、`tuiShortcuts`、`tuiRenderers`、`tuiToast`、`tuiThemes`、`tuiMentions` (`extensions.js:45-54` ✔)。
    - `dsh-tui-auth` → `oauth/index.js`，插件名 `dsh-auth`，provide `dshAuth` (`oauth/service.js:35`)。
    - `working-activity` → 转导出第三方包 `dsh-working-activity`，强制 `publish: false` (`working-activity.js:28-38` ✔)。
    - 另有 9 行条件插入官方包：storage、workspace、code-runtime、agent-presets、cordis-host-runner、host-webserver 等。
  - 无浏览器客户端。
- 一句话功能：DeepSeek Harness 的交互式终端界面 (Ink/React)，在运行期创建或恢复 agent 会话，并给其他插件开放场景、侧栏、对话框、状态栏、快捷键、主题、OAuth 登录等 UI 扩展面；退出界面时销毁整棵应用树并结束进程。

### 宿主 (bundle 补丁 + 主行 + 服务行)

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✗ | 主行读 `ctx.get('loader')` 并 `await` 整个 Loader (`dsh-adapter/index.js:196-197` ✔)。运行体 `ctx.get` 了大量未注入服务：`settings` (`plugin.js:900`)、`tuiPluginHost`/`tuiToast`/`tuiMentions`/`dshAuth` (`:1182,1762,3122,3130` ✔)、`llm` (`:3730`)、`agentDefaultModel` (`:3589`)、`userQuestions` (`:1048` ✔)，`tuiWorkspaces` 等只在行级 inject 中。`ctx.root` 与 `registry._internal` 是元层读取 (`host-access.js:314-330` ✔)，改不成依赖。`dsh-auth` 的 `inject = []`，`llm`/`commands`/`attachments`/`userQuestions` 全部 `ctx.get` (`oauth/index.js:160,168,177,224-225` ✔)。 |
| 0 | S2 | △ | provide 的键都是字面量，并且带 `tui`/`dsh` 前缀。但 `dshAuth` 用 `ctx.get('dshAuth') ?? new DshAuthService(ctx)` (`oauth/index.js:168` ✔)，`userQuestions` 用 `dshCtx.get('userQuestions') ?? new UserQuestionService(dshCtx)` (`plugin.js:1048` ✔)：键已被占用就复用别人的实例，否则自己 provide，provide 集合随别的行而变。 |
| 0 | S3 | ✗ | 详见下方"S3 越界清单"。概括：(1) 模块求值时猴补丁 Cordis 核心原型 `Fiber.prototype._execute`；(2) 把根 fiber、registry、events、reflect 的方法换成不可撤销的守卫，并改写 `sessionProjections.register` 服务实例；(3) 三个 `internal/*` 元层钩子 + 遍历 Loader 条目给别的插件发身份；(4) bundle 层面编排别的插件，主行销毁根 fiber 并退出进程；(5) `globalThis` 跨实例槽。 |
| 1 | L1 | △ | `apply` 本身有界。准入重试计时器限 100 次 × 200 ms (`admission-loader.js:19-20` ✔)。但主行把运行体推迟到 `loader.await()` 之后 (`dsh-adapter/index.js:197` ✔)：自身的启动依赖整棵树先安定，这不在单个插件的启动程序里。 |
| 1 | L2 | ✓ | 代码层 inject 只有 `agents`。服务行互不 inject；主行的行级 inject 只等服务行，不成环。 |
| 2 | R1 | ✗ | (1) `dsh-tui-runtime` 子 fiber 在 `loader.await().then(...)` 回调里才 `ctx.plugin` (`dsh-adapter/index.js:197-203` ✔)，与 dsh-connect-workbuddy 同型。`disposed` 标志只能挡住卸载之后的插入，挡不住 then 回调与卸载交错。(2) `Fiber.prototype._execute` 补丁在 `import` 时打上，不在任何 fiber 上。(3) `internal/plugin`/`internal/status` 两个全局监听挂在根上 (`host-access.js:158-159` ✔)，从不撤销。 |
| 2 | R2 | ✗ | 运行体在运行期通过 `pluginManager` 装卸插件 (`plugin-install.js:634`、`plugin-manage.js:553`)。退出、`/update`、重启时 `ctx.root.fiber.dispose()`，随后 `process.exit` (`plugin.js:4206-4252` ✔)，5 s 兜底计时器也会直接 `process.exit(fallback)` (`:4232-4237` ✔)。准入监听在 `ctx.effect` 里 (`admission-loader.js:156-178` ✔)，可以撤销，但它给别的插件 fiber 记下的身份放在 WeakMap 里，不随那些 fiber 撤销。 |
| 2 | R3 | ✗ | (1) `dsh-auth` 对 `openai`、`openai-codex`、`anthropic`、`xai`、`meta` (`oauth/profiles.js:20` ✔) 逐个 `llm.registerAdapter([id])`，冲突时只打日志、继续运行 (`oauth/index.js:236-245` ✔)。错误信息自承"another adapter family may own it"，与 dsh-llm-pi-ai 的同名路由正面相撞。(2) 命令名 `auth` 不带前缀 (`oauth/index.js:256` ✔)。(3) bundle 行 id `working-activity` 不带前缀 (`cordis.patch.yml:495` ✔)，与直接装 `dsh-working-activity` 的行同名。(4) `globalThis` 入口槽先到先得，第二个 `dsh-tui` 行静默闲置 (`dsh-adapter/index.js:221-224` ✔)。(5) `tui/input` 等决策事件名是共享总线上的通用前缀 `tui/`。 |
| 2 | R4 | ✗ | 不该存在的进程级改动：`Fiber.prototype._execute` 补丁；根 fiber、registry、events、reflect 的方法替换 (`configurable: false, writable: false`，`host-access.js:610-640` ✔)；`globalThis[Symbol.for('@deepseek-harness-tui/dsh-tui:host-entry')]`。持久状态 (保证不覆盖)：`~/.dsh-tui/*.json` 偏好 (model/effort/permission/agent-preset/working-activity)、OAuth 凭据文件、扩展授权文件，以及 Windows 上首次通知时写入的 HKCU 注册表键 (`cordis.patch.yml:444-446` 注释)。 |
| 3 | C1 | △ | 服务行无条件 provide。`dshAuth`/`userQuestions` 只在缺席时 provide (见 S2)。 |
| 3 | C2 | ✗ | bundle 补丁里 10 处 `disabled: !!js` 读 `ctx.loader.entries()` 判断官方行在不在，并 `require.resolve` 已安装包的版本 (`cordis.patch.yml:220-387` ✔)。注释自承它们在同一次 include 更新中求值，结果取决于树里已有什么。运行体按 `tuiScenes`/`tuiPanels`/`tuiPluginHost` 在不在决定退化路径 (`plugin.js:1144-1186` ✔)，按 `globalThis` 入口槽在不在走两条完全不同的 `apply` 分支 (`dsh-adapter/index.js:178-183` ✔)。另读 `process.env`、`process.platform`、`process.cwd()` 决定 config (环境探测)。 |
| 3 | C3 | △ | 运行期 `/permission`、`/model`、`/preset` 写持久偏好，下次启动时盖过行配置；这是外部状态，不是服务的逆。 |
| 3 | C4 | ✗ | 不只是 dispose 自己的子 fiber，而是 dispose **根 fiber** (`plugin.js:4245` ✔)。 |
| 3 | C5 | ✓ | 启动期不读有序分发的结果。`internal/listener` 守卫在订阅时裁决 (运行期)。 |

#### S3 越界清单 (逐条证据)

1. **猴补丁 Cordis 核心原型**：`host-access.js` 在模块顶层调用 `installGlobalFiberInstrumentation()` (`host-access.js:35` ✔)，把 `Fiber.prototype._execute` 换成包装，并对每个 fiber 的私有 `_runner.execute` 打上不可写的包装 (`:285-310` ✔，`:90-99` ✔)，还替换各 fiber 的 `restart` (`:101-120` ✔)。所有 `dsh-tui-*` 服务行都 import `host-access.js`，所以只要任何一行被加载，整个进程的 Cordis 就被改了。
2. **猴补丁根上的服务实例**：`guardRootCapabilities` 把根 fiber 的 `effect`/`restart`/`dispose`/`update`、registry 的 `inject`/`plugin`/`delete`、events 的 `on`/`once`/`register`/`unregister`、reflect 的 `set` 都换成守卫 (`host-access.js:375-430` ✔)，属性设为不可配置、不可写 (`:610-640` ✔)，无法还原。另把根上 `sessionProjections` 服务实例的 `register` 换掉 (`:479-520` ✔)，并以宿主身份在根上装 `invocation` 访问器 (`:449-462` ✔)。
3. **`internal/*` 钩子**：
   - `internal/plugin`、`internal/status` 两个 `{ global: true }` 监听挂在根上 (`host-access.js:158-159` ✔)。
   - 准入加载器另挂一个 `internal/status` 监听 (`admission-loader.js:171` ✔)，用 `loader.entries()`/`locate`/`resolve` 找每个第三方插件的 `dsh-plugin.json`，给它们的 fiber 记身份 (`:146-150,188-200` ✔)。
   - `internal/listener` bail 钩子拦截所有 `ctx.on` 订阅，按授权文件决定放行与否 (`decision-guard.js:459` ✔)，裁决的是别的插件的订阅。
4. **编排者**：
   - bundle 补丁关掉 21 行 dsh-base 条目，再按 `ctx.loader.entries()` 有条件地插入或关闭官方服务行 (`cordis.patch.yml:71-170,207-387` ✔)。
   - 运行体读 `registry._internal` 判断某 fiber 是否属于本组合 (`host-access.js:314-330` ✔)，经 `pluginManager` 装卸插件。
   - 退出时 `ctx.root.fiber.dispose()`，随后 `process.exit` (`plugin.js:4206-4252` ✔)，并以 `withHostRootCapability` 给自己放行这一步。
5. **`globalThis` 跨实例**：入口槽存在 `globalThis[Symbol.for(...)]`，目的就是让"另一份副本加载的行"也能遇到入口 (`entry-slot.js:1-28` ✔)；第一行取走 `attachDsh`，其余行闲置 (`dsh-adapter/index.js:221-224` ✔)。

**最高层**：不在模型内 (编排者)。决定性证据是 S3，五类越界占全：模块求值时猴补丁 `Fiber.prototype._execute`；对根 fiber、registry、events、reflect 做不可撤销的方法替换；`internal/plugin`/`internal/status`/`internal/listener` 元层钩子；bundle 补丁按 Loader 条目编排别的行，运行体 dispose 根 fiber 并退出进程；`globalThis` 跨实例入口槽。它实质上是"宿主的另一个前端"，把一套插件准入、授权与能力守卫系统叠在 Cordis 之上。
**升级路径**：作为插件进模型的空间很小。合适的定位是**宿主扩展 / 编排者**：(1) 守卫、准入与授权 (`host-access.js`、`admission-loader.js`、`decision-guard.js`) 若要保留，应由宿主 (dsh 或 Cordis) 提供原语，而不是在 import 时补丁核心原型；(2) bundle 补丁的 `disabled: !!js` 条件改为由宿主解析的可选依赖或声明式"让位"规则；(3) 退出路径交给宿主的进程关闭协议，而不是由插件 dispose 根；(4) 去掉 `globalThis` 入口槽，由入口直接把会话交给行 (例如作为服务 provide)。只看叶子服务行 (`tuiScenes`、`tuiPanels`、`tuiCommandTrees` 等注册表)：它们本身是带前缀、随 fiber 登记的普通服务，若剥离对 `host-access.js` 的依赖，可望到第 2 层。`dsh-auth` 还需给 LLM 路由 id 和 `auth` 命令加前缀，冲突时拒绝而不是吞错。
