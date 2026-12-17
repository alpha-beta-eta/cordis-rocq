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
