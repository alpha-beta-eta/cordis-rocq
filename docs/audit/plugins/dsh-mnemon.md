# dsh-mnemon 0.5.53

上一轮审计的也是 0.5.53，本地没有更新的版本，代码未变。本轮按新版式重写，并逐条重开了引用的行：多数行号仍对；`repairScope` 的 dispose 在 `lib/index.js:14166`，生命周期安装已有 agent 在 `:14163`，与旧文件一致。判定上只有 S1 与旧审计不同（见表）。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，而且是**一组**插件。`cordis.patch.yml` 插入 loader 组条目 `mnemon-bundle`（`lib/bundle.js`，`static inject = ["loader"]`，用 loader 的 `group` builtin 装起本体与十几个子条目，`lib/bundle.js:60-78` ✔）。本体 `lib/index.js`：`name = "dsh-mnemon"`，`provide = ["mnemonMemory"]`，`inject = ["tools","settings","commands","agents","subagents"]`（`lib/index.js:20077-20085` ✔）。另有 `lib/starter.js` 与 `lib/core.js`（后者也 provide `mnemonMemory`，`lib/core.js:4` ✔），patch 不加载。客户端 `lib/client.js`，`inject` 见 `lib/client.js:30335` ✔。子包（source/strategy/provider）是独立 npm 包，本文不审。
- 一句话功能：可组合的"记忆视图"运行时：提供 `mnemonMemory` 让 source/strategy 子插件贡献内容，注册记忆工具、命令、system prompt 段、每个 agent 上的生命周期钩子、子代理复盘、Git 自动备份；还管理自家子插件的启停与安装。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入的 get 约 15 种：`loader`（`lib/index.js:417,19019,19728,20168,20218` ✔）、`pluginManager`（`:19023,20229` ✔）、`configEditor`、`profileContext`（`:7901-7902` ✔）、`workspaceRegistry`、`credentials`（`:20087,20094` ✔，命名为 `optional*`）等；starter 读 `pluginPackages`、`profileContext`（`lib/starter-resolution-BFbbYbNz.js:33-34` ✔）。客户端未注入 `uiWorkspace`、`remote`（`lib/client.js:25222,25226` ✔）。按规则读未注入服务记 △；旧审计记 ✗，这里不同意，`loader`/`pluginPackages` 的用途（编排）在 S3 记。 |
| M | S2 | △ | `mnemonMemory` 是字面量；同包 `lib/core.js` 也 provide `mnemonMemory`（`lib/core.js:4` ✔），两者同时启用即冲突，patch 只装本体，属约定。 |
| M | S3 | ✗ | (1) **`internal/config` 钩子**：`ctx.on("internal/config", …, { prepend: true })` 拦截 loader 配置更新做校验（`lib/index.js:7915-7919` ✔）；读 `ctx[Symbol.for("cordis.root")]`（`:7904` ✔）。(2) **编排者**：bundle 用 `loader.builtins.group` 自建子树（`lib/bundle.js:69-77` ✔），`writeProfileManifest` 改 profile 清单、`owner.entry.parent.unlink(sibling)` 移走兄弟条目（`lib/bundle.js:43-57` ✔）；starter 调 `pluginPackages.replace(...)` 替换整个包解析表（`lib/starter-resolution-BFbbYbNz.js:47` ✔）；运行期 `entry.update({ disabled, config })` 启停自家条目（`lib/index.js:19431,19481` ✔），RPC `install-plugin` 调 `dsh` CLI 安装插件（`lib/index.js:19537-19543,19655` ✔）。(3) 在每个 agent 的 ctx 上挂监听器和 effect（`lib/index.js:9437,9451,11379-11497,13450-13457,14630,14662,14711` ✔），由私有集合回收。 |
| B | L1 | △ | 本体启动无循环，只遍历已有 agent（`lib/index.js:14163` ✔）；计时器在 effect 里可取消。但 bundle 的 `[init]` 在启动期 `await` 导入、读写 profile 文件、`await group.update(entries)` 装起整棵子树（`lib/bundle.js:69-77` ✔），有界性取决于子条目，属编排者义务。 |
| B | L2 | ✓ | provide `mnemonMemory`，子 source/strategy 是 bundle 组下的兄弟条目而非本体后代；本体 inject 的都是宿主服务。 |
| E | R1 | ✓ | 启动期登记几乎都包在 `ctx.effect(...)` 里（`lib/index.js:20123-20222` ✔）；`provideMemoryRuntime` 无条件 provide 并登记 `runtime.dispose()`（`lib/index.js:20102` ✔）。 |
| E | R2 | △ | 子进程 `runProcess` 有超时与 `AbortSignal`（`lib/index.js:2288` ✔）。per-agent 效应挂在 agent ctx 上（见 S3），不是本插件的子 fiber；RPC 里的 `entry.update` 与插件安装改的是别的 loader 条目，不随本插件撤销。 |
| K | R3 | △ | 工具名带 `mnemon_` 前缀、prompt 段名 `mnemon:*`；但 `agent/created`、`agent/pre-step`、`internal/config` 等以 `prepend: true` 注册（共 13 处，如 `lib/index.js:14159-14161` ✔），依赖排在其他监听器之前。 |
| E | R4 | △ | 持久状态：记忆库与 Git 同步仓库、凭据、设置命名空间、profile 清单与 loader 条目配置。启动期设置迁移（`migrateLegacyDisplayMode`、`importLegacy`，`lib/index.js:20149,20173` ✔）写持久配置。 |
| T | C1 | ✓ | `provideMemoryRuntime` 在 `apply` 开头无条件 provide（`lib/index.js:20102` ✔）。 |
| D | C2 | ✗ | 启动分支依赖环境：`existsSync(profile.home/settings.yaml)`（`lib/index.js:7905` ✔）；starter 按当前包解析表是否已含子包决定是否替换（`lib/starter-resolution-BFbbYbNz.js:37` ✔）；bundle 按 profile 清单决定移走哪些兄弟条目（`lib/bundle.js:5-57` ✔）；生命周期按启动时已有 agent 安装（`lib/index.js:14162-14163` ✔）。bundle/starter 还会改写环境本身。 |
| V | C3 | ✗ | 启动期设置迁移与 profile 清单改写没有逆；`entry.update` 的逆是"改回旧值"（`lib/index.js:19481` ✔），状态相关。 |
| D | C4 | △ | 生命周期 stop 时 `repairScope?.dispose?.()` 直接 dispose 自己 `ctx.inject` 出来的子 fiber（`lib/index.js:14150,14166` ✔），在拆除路径里，影响小。 |
| D | C5 | ✓ | 未见启动期读取 emit/waterfall 结果；`prepend` 只影响运行期顺序。 |

**结论**：M ✗（S3），B △，E △，K △，T ✓，D ✗，V ✗。S3 有 ✗，**不在模型内 (编排者)**，一个点也不到达。按格看，若把 `internal/config` 与编排部分拆出，本体的 E、K 都没有 ✗，可到"活性 + 恢复"（B 的 △ 来自 bundle 组）。与旧审计相同：旧最高层"不在模型内 (编排者)"。

## 第一轮审计（按四档的链）：dsh-mnemon 0.5.53


- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，而且是**一组**插件。`cordis.patch.yml` 插入一个 loader 组条目 `mnemon-bundle` (`dsh-mnemon/bundle` = `lib/bundle.js`，`static inject = ["loader"]`，用 loader 的 `group` builtin 再装下面十几个子条目：`dsh-mnemon` 本体 + 4 个 source + 5 个 strategy + 9 个 provider 包)。本体 `lib/index.js`：inject = `tools, settings, commands, agents, subagents`，provide = `["mnemonMemory"]` (`lib/index.js:20077-20085` ✔)。另有 `lib/starter.js` (provide `mnemonStarterReady`) 与 `lib/core.js` (`dsh-mnemon-core`，也 provide `mnemonMemory`，`lib/core.js:4`)，patch 不加载后两者。客户端 `lib/client.js`，inject = `slots, sessions, workspaces, uiSession, connection, locale, layout` (`lib/client.js:30335` ✔)。`bin/repair-legacy-session.mjs` 是独立 CLI，不在本审计范围。本文只审本体、bundle 与 starter；子包 (source/strategy/provider) 是独立 npm 包，未审。
- 一句话功能：可组合的"记忆视图"运行时：提供 `mnemonMemory` 让 source/strategy 子插件贡献内容，注册记忆工具、命令、system prompt 段落、每个 agent 上的生命周期钩子、子代理复盘、Git 自动备份；还管理自身子插件的启停与安装。

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✗ | 未注入的 get 约 15 种：`loader`(`lib/index.js:417,19019,19728,20168,20218`)、`configEditor`(`:422,7901`)、`profileContext`(`:424,7902,8058,20231`)、`pluginManager`(`:19023,20229`)、`workspaceRegistry`(`:14525,20087` ✔)、`credentials`(`:20094,20240` ✔)、`agentPresets`、`agentDefaultModel`、`llm`、`sessionQuery`、`workingDirectory`、`directoryPicker`(`:14129-17752`)；starter 读 `pluginPackages`、`profileContext`(`lib/starter-resolution-BFbbYbNz.js:33-34`)。多数有判空，`optionalWorkspaceRegistry`/`optionalGitHubAuth` 的命名表明是有意的可选依赖；另一部分 (`systemPrompt`、`sessionProjections`、`connection`/`webServer`、`workspaceRegistry`+`sessionQuery`) 已正确写成 `ctx.inject([...], cb)` 子 fiber (`:8672,18840,20223,14150`)。客户端未注入：`betterSidebar`、`uiWorkspace`、`remote` (`lib/client.js:30193,25222,25226`)，其余可选依赖都用 `ctx.inject` ✔。 |
| 0 | S2 | △ | `mnemonMemory` 是字面量并在 `provide` 元数据中声明 ✓；但同包的 `lib/core.js` (`dsh-mnemon-core`) 也 provide `mnemonMemory`，两者同时启用即冲突 (patch 只用本体，属约定)。本体在 `ctx.inject(["connection", "webServer"])` 子 fiber 里 `new MnemonRemoteService(webContext, …)` 提供远程服务 (`lib/index.js:20242`)。 |
| 0 | S3 | ✗ | (1) `internal/*` 钩子：`ctx.on("internal/config", …, { prepend: true })` 拦截 loader 配置更新做校验 (`lib/index.js:7915` ✔)；读 `ctx[Symbol.for("cordis.root")]` (`:7904`)。(2) **编排者**：bundle 组用 loader 的 `group` builtin 自建子树、`owner.entry.parent.unlink(sibling)` 删兄弟条目、`writeProfileManifest` 改 profile 清单 (`lib/bundle.js:43-57,69-77` ✔)；patch 的 `disabled` 表达式遍历 `loader.entries()` 与 `Symbol.for('cordis.entry')` (`cordis.patch.yml`)；starter 调 `pluginPackages.replace(...)` 替换整个包解析表 (`lib/starter-resolution-BFbbYbNz.js:47`)；运行期 `entry.update({ disabled, config })` 启停自家 source/strategy 条目 (`lib/index.js:19431,19481` ✔)，调用 `dsh` CLI 安装插件 (`:19542,19628-19660`)。(3) 在每个 agent 的 ctx 上挂监听器和 effect：`agent.ctx.on("agent/pre-step" / "system-prompt/assemble" / "tools/pre-execute" …)`、`agent.ctx.effect(...)` (`:9437-9451,11379-11497,13450-13457,14630,14662,14711` ✔)，由私有 Map 回收。 |
| 1 | L1 | △ | 本体启动无循环，只遍历已有 agent (`lib/index.js:14163`)；计时器 (自动备份、idle review、`scheduleRestore`) 都在 effect 里并可取消。但 bundle 的 `[init]` 在启动期 `await import(...)`、读写 profile 文件、`await group.update(entries)` 装起整棵子树 (`lib/bundle.js:69-77`)，有界性取决于子条目，属于编排者义务。 |
| 1 | L2 | ✓ | provide `mnemonMemory`，子 source/strategy 是 bundle 组下的兄弟条目而非本体后代；本体 inject 的全是宿主服务。 |
| 2 | R1 | ✓ | 几乎所有登记都包在 `ctx.effect(...)` 中并返回 disposer (`lib/index.js:20124-20220` ✔)；`registerCommands`/`registerGuidance`/`registerSubagentTokenUsage` 走自动绑定 fiber 的 `commands.register` 或 `ctx.inject` 子 fiber。`provideMemoryRuntime` 登记了 `runtime.dispose()` (`lib/runtime-BOvnT1CC.js:1282-1286`)。 |
| 2 | R2 | △ | 子进程 `runProcess` 有超时与 `AbortSignal` (`lib/index.js:2285-2372`)，自动备份与生命周期在 dispose 时 abort ✓。但 per-agent 效应挂在 agent ctx 上 (见 S3)，不是本插件的子 fiber；RPC 里的 `entry.update`/插件安装是改别的 loader 条目，不随本插件撤销。 |
| 2 | R3 | △ | 工具名带 `mnemon_` 前缀 (`mnemon_view_route` 等)、prompt 段名 `mnemon:*` ✓；但 `agent/created`、`agent/pre-step`、`internal/config` 等以 `prepend: true` 注册，依赖排在其他监听器之前；`tools/pre-execute` 钩子作用于所有工具。 |
| 2 | R4 | △ | 持久状态 (保证不覆盖)：记忆库与 Git 同步仓库、凭据 (`credentials` 服务、`MNEMON_SYNC_GIT_TOKEN` 只读)、设置命名空间 `mnemon`/`mnemon-ui`/`mnemon-skills`、profile 清单与 loader 条目配置。启动期设置迁移 (`migrateLegacyDisplayMode`、`importLegacy`，`lib/index.js:20150-20190`) 会写持久配置。未发现改 `process.env`/全局 agent；Windows 代理读注册表用 `execFileSync` (`:1112`) 为同步只读。 |
| 3 | C1 | ✓ | `provideMemoryRuntime` 在 `apply` 开头无条件 provide (`lib/index.js:20102`)。 |
| 3 | C2 | ✗ | 启动分支依赖环境：`existsSync(profile.home/settings.yaml)` (`lib/index.js:7905`)；starter 依据当前包解析表是否已包含子包决定是否替换 (`lib/starter-resolution-BFbbYbNz.js:37`)；bundle 依据 profile 清单内容决定删哪些兄弟条目 (`lib/bundle.js:9-57`)；生命周期按启动时已有 agent 安装 (`lib/index.js:14162-14163`)。对固定环境可合流，但 bundle/starter 会改写环境本身。 |
| 3 | C3 | ✗ | 启动期设置迁移与 profile 清单改写没有逆；`entry.update` 的逆是"改回旧值" (`lib/index.js:19481`)，状态相关。 |
| 3 | C4 | △ | 生命周期 stop 时 `repairScope?.dispose?.()` 直接 dispose 自己 `ctx.inject` 出来的子 fiber (`lib/index.js:14150,14166`)，在拆除路径里，影响小。 |
| 3 | C5 | ✓ 未确认 | 未见启动期读取 emit/waterfall 结果；`prepend` 监听只影响运行期顺序。 |

**最高层**：不在模型内。`internal/config` 钩子越过模型边界；而且它本质上是编排者 (bundle 组改 loader 树、替换包解析、启停/安装自家子插件)，需要的是编排者义务。单看本体的登记纪律很好 (R1 ✓，可选依赖多用 `ctx.inject`)。
**升级路径**：(1) 去掉 `internal/config` 钩子，把配置校验交给 settings 服务的 `validate` (已有 `hostSettings.register(..., { validate })`)；(2) 把 bundle/starter/插件管理与安装拆成单独的编排者插件，本体只做组件；(3) 未注入的 `loader`/`profileContext`/`credentials`/`workspaceRegistry` 等改成 `ctx.inject` 子 fiber 或显式可选依赖。做完 (1)-(3) 本体可到第 1 层；per-agent 效应改由模型的"交集生命周期"构造承载、启动期迁移挪到运行期后可到第 2 层；第 3 层受设置迁移等状态相关逆所限。

**复核 (2026-11-24)**：`owner.entry.parent.unlink(sibling)` (`lib/bundle.js:57`) 用的 `EntryGroup.unlink` 只从父组的配置数组删掉这一项，不 dispose fiber (deepseek-harness `vendor/loader/src/config/group.ts:31`)；mnemon 只对 `disabled: true` 的重复策略行这样做 (`bundle.js:15-24`)，把它们移进自己的组。这是配置层面的条目移动，不涉及运行中的 fiber。
