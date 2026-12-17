# dsh-windows-mcp 0.2.19

上一轮审计 0.2.11。之后的变化：(1) 0.2.13 修好了上一轮 R1 的 ✗：6 条（现 7 条）状态路由各自包在 `scoped.effect(register)` 里（`lib/index.js:1853-1866` ✔），卸载即撤销，重挂不再撞 duplicate。(2) 0.2.12 在宿主文件顶部嵌入了第三方的 "dsh-plugins-plugin featured" 模块（`lib/index.js:1-281` ✔）：`apply` 第一件事 `integrateFeaturedPlugins(ctx, FEATURED_SOURCE)`（`:1882` ✔），它先 `ctx.get('featured-plugins')`，没有才自己 `provide` 这个跨插件服务并成为"宿主"，挂聚合路由 `/dsh-plugins-plugin/featured` 和 30 秒一次的 `pluginManager.listBundles()` 轮询；已有别人提供时只登记数据（`:88-116` ✔）。客户端同时嵌入一个"精选插件" tab，靠 `window.__DSH_FEATURED_*` 全局判重，点按钮安装另一个插件 `dsh-featured`（`lib/client.js:2187-2315` ✔）。(3) 0.2.14 改写 profile patch 时只动自己那一行。未变：agent 上下文上的 `restrict` 仍无卸载回收，uv 安装子进程仍不挂 fiber。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` 导出 `{ name: PACKAGE_ID, apply }`（`:1922` ✔），无顶层 `inject`；`apply`（`:1881` ✔）里若干静态 `ctx.inject` 子 fiber（`tools` ×3、`webServer` ×2、`pluginManager` ×1、`[]` ×1）。provide：条件地 provide `featured-plugins`（`:109` ✔）。另有 `cordis.patch.yml` 插入两行 loader（`windows-mcp-plugin` 与官方 `@deepseek-ai/dsh-mcp-client` 的 `windows-mcp-bridge`，后者 `disabled: true`）。客户端 `lib/client.js`，`inject = ["slots"]`（`:62` ✔）。
- 一句话功能：把官方 MCP 客户端桥接到 Windows-MCP；宿主半边提供诊断工具 `windows_mcp_doctor`、按需揭示工具 `windows_desktop`、按会话的 Computer Use 开关（restrict + guard）和安装/更新/设置路由，另附一个"精选插件"推荐入口。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取：`sessions`（`lib/index.js:659` ✔）、`tools` 兜底（`:792` ✔）、`agents`（`:914` ✔）、`connection`（`:1402` ✔）、`featured-plugins`（`:92` ✔），另在别的 fiber 上读 `agent.ctx.get("tools")`（`:883` ✔，归 S3）。都有缺省分支。按本轮规则记 △（旧审计记 ✗）。客户端 `ctx.get("locale")`（`client.js:726,776` ✔）。 |
| M | S2 | △ | `featured-plugins` 键名字面量，但它被设计成**多个插件共用**：凡嵌入该模块的插件都可能 provide 它，靠"先到者 provide、后到者只登记"的约定避免冲突（`:88-112` ✔），provide 失败被 catch 吞掉。本地已下载的包里没有找到第二个嵌入者，未见实际撞名，记 △。 |
| M | S3 | ✗ | 在每个 agent 的上下文上 `scoped.restrict({ deny })`（`:883-892` ✔），效应挂在 agent 的 fiber 上，自己用私有 Map `applied` 回收（`:781,857-862` ✔）。安装器改写 profile 的 `cordis.patch.yml` 中 bridge 行（`dependency.js:675,714` ✔，下次启动生效，用 `writeFileSync`）。客户端：用 `window.__DSH_FEATURED_APPLIED__/__FULL__/__ENTRY__` 与别的插件协调，并把自己的 tab 与 locale 的 disposer 交给别人通过 `window.__DSH_FEATURED_ENTRY__.dispose()` 调用（`client.js:2272-2300` ✔），点按钮经插件页传入的 `install` 安装另一插件 `dsh-featured`（`:2264` ✔），是编排动作（用户触发）。 |
| B | L1 | ✓ | `apply`（`:1881-1920` ✔）同步有界：读设置文件、`auditStartup` 查 PATH（`:1295-1307` ✔）、若干 inject。后台 `void updater.check(...)`（`:1912` ✔）不阻塞启动；featured 的轮询在子 fiber 的 effect 里，有 `clearInterval`（`:186-203` ✔）。 |
| B | L2 | ✓ | 只 inject 宿主服务；`featured-plugins` 本插件不等待（只读不 inject），无环。 |
| E | R1 | △ | 路由已逐条挂 effect（`:1853-1866` ✔，较旧审计 ✗ 改进）；`tools.register` 的 disposer 交给 `scoped.on("dispose")`（`:1090,1347` ✔）；featured 的 provide、登记、路由都在 effect 里（`:109,116,241-263` ✔）。剩余：模块级 `settings`、`bootPatchText`、`updater`、`reapplyToolGate` 在 apply 中赋值、卸载不清（`:418,424,427,430,921,1887-1889` ✔），跨插件重载存活。 |
| E | R2 | ✗ | 处理器（`agent/created`、`agent/pre-step`、`tools/change`，`:933-955` ✔）在 agent 上下文上 `restrict`，本插件卸载时**不释放** `applied` 中的句柄，只在 `agent/disposed` 时释放（`:934-936` ✔）。路由处理器启动 `uv tool install` 子进程（`dependency.js:267-271` ✔）与 PowerShell 扫描（`processes.js:92` ✔），只受超时/取消路由约束，不挂 fiber。 |
| K | R3 | △ | 自己的工具名、`/dsh-windows-mcp/*` 路由带前缀。开关依赖别的插件（MCP bridge）登记的 `mcp__windows__*` 工具并对其 deny。featured 的路由 `/dsh-plugins-plugin/featured` 与服务名 `featured-plugins` 不在本插件前缀下，有意与其他嵌入者共用，重复注册被静默吞掉（`:259` ✔）。未见实际撞名。 |
| E | R4 | △ | 持久状态：`$DSH_HOME` 下设置文件、版本清单、profile patch 层与 `.bak-*` 备份、`~/.windows-mcp`、uv 工具目录。临时资源泄漏：restrict 句柄、子进程、模块级状态与 `sessionGrants`（`:415` ✔）。外发网络：featured 宿主拉 jsdelivr/raw.githubusercontent 目录（`:122-125` ✔，路由被请求时才拉）。 |
| T | C1 | ✗ | `featured-plugins` 只在激活时**还没有别人提供**才 provide（`:91-112` ✔）；在另一嵌入者先激活的路径上本插件不提供它。不是完整提供。 |
| D | C2 | ✗ | 谁当 featured "宿主"由激活顺序决定：`ctx.get(SERVICE)` 当时有没有值决定 `owner`，非 owner 直接 `return`，不挂路由与轮询（`:92,114` ✔），owner 卸载后别人也不会接手。其余登记集合与环境无关，`settings` 文件只影响后台更新与 gate 判定（对固定环境合流）。 |
| V | C3 | △ | 自身 fiber 上的登记按名字，逆与状态无关；但 restrict 的计算依赖当时已登记的工具集合（`denyFor`），且挂在别人 fiber 上，越出本层。 |
| D | C4 | ✓ | 未直接 dispose 子 fiber。 |
| D | C5 | ✓ | 启动期不 emit、不读分发结果；`agent/pre-step` waterfall 只在运行期被调用并原样 `next()`（`:949-952` ✔）。 |

客户端：只 inject `slots`；自己的 `slots.register` 都在 `slots.inject` 回调里返回。嵌入的 featured 片段用 `window` 全局与别的插件协调、把 disposer 交出去，S3 记 ✗，客户端也不在模型内。

**结论**：M ✗（S3），B ✓，E ✗（R2），K △，T ✗，D ✗（C2），V △。S3 有 ✗，**不在模型内**，一个点也不到达。路由泄漏已修，但新嵌入的 featured 模块带来一个按激活顺序决定归属的共享服务（T、D 变 ✗）。去掉跨 fiber 的 restrict 并在卸载时释放句柄后，E 可到 △、K △，能到"活性 + 恢复"；合流还卡在 featured 的条件 provide。与旧审计相同：旧最高层"不在模型内"。
