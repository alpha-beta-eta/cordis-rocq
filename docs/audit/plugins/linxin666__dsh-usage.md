# @linxin666/dsh-usage 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。与上一轮无分歧。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码 `src/` 随包发布)，`name = 'dsh-usage'`，`inject = ['webServer']` (`src/index.ts:24-25` ✔)，`apply = mountOnce('@linxin666/dsh-usage', …)` (`src/index.ts:139` ✔，`lib/index.js:2577` ✔)；无 provide。客户端 `lib/client.js`，`inject = ['slots','locale','connection','configForms','remote']` (`lib/client.js:4293-4299` ✔)。
- 一句话功能：轮询各模型供应商的余额与 Coding Plan 额度，按 `session/event` 记本地 token 用量账本，提供 `/api/dsh-usage/*` 路由；客户端在侧边栏设置行上方插一张用量卡，并注册设置页。

家族共有的 `mountOnce`：`globalThis[Symbol.for('dsh-web.mounted-plugins')]` 跨实例名册加等待队列，被拒的 apply 由持有者的 disposer 在微任务里重放 (`src/mount-once.ts:49,52,100-141` ✔)。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✗ | 只注入 `webServer`，却大量未注入读取：`settings`、`configEditor` (`src/host/usage-service.ts:207,258` ✔)、`llm` (`:760` ✔)、`credentials` 并读 `llm-pi-ai` 的凭据记录与 OAuth token (`:856-870` ✔)、`deepseekAccount` (`:915` ✔)、`remoteWebUiPairing` (`src/host/pair-access.ts:56-58` ✔)。这些单独算 △；记 ✗ 的是**元层读取** `ctx.root.loader.entries()` 取别的插件条目的 `fiber.config` (`src/host/usage-service.ts:231-252` ✔，`lib/index.js:1631` ✔)，改不成依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | `mountOnce` (`src/index.ts:139` ✔，机制见上)，第 5 类越界。 |
| B | L1 | ✓ | apply 同步；首轮探测 2 s 后由计时器触发 (`src/host/usage-service.ts:333,703` ✔)。 |
| B | L2 | ✓ | 无 provide，无环。 |
| E | R1 | △ | 唯一的 `ctx.effect` 包住 `rearm()`，disposer `stop()` 撤销路由、计时器与 `session/event` 监听 (`src/index.ts:217-224` ✔，`src/host/usage-service.ts:331` ✔)。但：(1) 上一实例的最后一次落盘还在进行时，本实例的启动 (含路由登记) 被链到模块级 `pendingStop` 之后 (`src/index.ts:129,177-180,200-210` ✔)，登记推迟到别的实例的 promise 之后；(2) `stop()` 的落盘在 fiber 撤销后继续异步进行 (`src/host/usage-service.ts:347` ✔)。 |
| E | R2 | △ | `loader/volatile-update` 时在运行期起停整个 `UsageService` 与三条路由 (`src/index.ts:187-215` ✔)，不建子 fiber，靠闭包变量手工簿记；都可从同一 effect 的 disposer 达到。轮询与落盘计时器手工清理 (`src/host/usage-service.ts:639,703` ✔)。 |
| K | R3 | ✓ | 路由 `/api/dsh-usage/*` 带前缀 (`src/host/routes.ts`)；`session/event` 非 global 监听。 |
| E | R4 | △ | 持久：`$DSH_HOME/dsh-usage/usage-ledger.json`、`provider-snapshots.json` (`src/host/usage-service.ts:324-326` ✔)。外部：带凭据向各供应商余额接口发请求 (`:812` ✔)。进程级：`globalThis` 挂载表、模块级 `pendingStop`。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动与否取决于 `globalThis` 挂载表与模块级 `pendingStop` 是否有前任在落盘；探测哪些供应商取决于 `settings`/loader 条目/`configEditor` 此刻的内容 (`src/host/usage-service.ts:204-283` ✔)。 |
| V | C3 | ✓ | 逆是路由 disposer 与计时器清除，与状态无关。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 软读 `ctx.get('webUiSettings')` (`lib/client.js:4317` ✔)、`ctx.get('webUiExtensions')` (`:4046,4142` ✔)，二者由 dsh-client-ui-web-ui-settings 提供。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | △ | 直接改宿主 DOM：在侧边栏 foot 区的设置行前插一个 React 根 (`:4014-4037` ✔)，靠 `globalThis[Symbol.for('dsh-web.body-mutation-hub')]` 上全家桶共享的 `MutationObserver` 维持位置 (`:3451-3511` ✔)；打开设置时 `querySelector` 宿主菜单与对话框并模拟点击 (`:3975-4005` ✔)。共享枢纽按订阅者计数回收，不越出 fiber。 |
| B | L1 | ✓ | apply 同步。 |
| B | L2 | ✓ | 无环。 |
| E | R1 | △ | `mountUsageFootCard(...)` 在 apply 里直接执行，之后才把 disposer 包进 `ctx.effect` (`:4359-4372` ✔)；其余都在 effect 内。本包客户端无遥测心跳。 |
| E | R2 | △ | `installWebExtensionPage` 在 `slots/changed` 时于集成页与独立分区之间改挂 (`:4063-4127`，监听 `:4117` ✔)，手工簿记。 |
| K | R3 | ✓ | 键与选择器带 `dsh-usage` 前缀。 |
| E | R4 | △ | `localStorage` 键 `dsh-usage.foot-card.collapsed` (`:3565` ✔)；DOM 容器随 disposer 删除。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 设置表单走哪条路取决于启动时 `webUiSettings` 在不在 (`:4317-4321` ✔)；设置页挂集成页还是独立分区取决于 `webUiExtensions` 在不在 (`:4091` ✔)。 |
| V | C3 | ✓ | 逆按句柄撤销。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E △ K ✓ T ✓ D ✗ V ✓。S3 ✗ (`mountOnce`)，S1 另有 loader 元层读取，**不在模型内**。
- 客户端：M △ B ✓ E △ K ✓ T ✓ D ✗ V ✓。到达**活性 + 恢复**，合流卡在 C2。
- 与上一轮比：上一轮最高层"宿主 不在模型内 (S1 读 loader 条目、S3 `mountOnce`)；客户端 2"，本轮相同。

## 第一轮审计（按四档的链）：@linxin666/dsh-usage 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源码 `src/` 随包发布)，`name = "dsh-usage"`，`inject = ["webServer"]` (`src/index.ts:24-25` ✔)，`apply = mountOnce('@linxin666/dsh-usage', …)` (`src/index.ts:139` ✔，`lib/index.js:2577` ✔)；无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","connection","configForms","remote"]` (`lib/client.js:4293-4299` ✔)。
- 一句话功能：轮询各模型供应商的余额与 Coding Plan 额度，按 `session/event` 记本地 token 用量账本，提供 `/api/dsh-usage/*` 路由；客户端在侧边栏设置行上方插一张用量卡，并注册设置页。

宿主端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✗ | 只注入 `webServer`，却大量未注入读取：`settings`、`configEditor` (`src/host/usage-service.ts:207,258`)、`llm` (`:760` ✔)、`credentials` 并读 `llm-pi-ai` 的凭据记录与 OAuth token (`:856-870` ✔)、`deepseekAccount` (`:915` ✔)、`remoteWebUiPairing` (`src/host/pair-access.ts:56-61` ✔)。另有**元层读取** `ctx.root.loader.entries()` 取别的插件条目的 `fiber.config` (`src/host/usage-service.ts:231-252` ✔，`lib/index.js:1631` ✔)——这条改不成依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | `mountOnce` 在 `globalThis[Symbol.for("dsh-web.mounted-plugins")]` 上做跨实例去重与排队，持有者撤销时在微任务里替等待实例执行 `apply` (`src/mount-once.ts:77-142` ✔，机制同 dsh-client-ui-web-ui-settings)。读 loader 条目见 S1。 |
| 1 | L1 | ✓ | `apply` 同步；首轮探测 2 s 后由计时器触发 (`src/host/usage-service.ts:331-333,703` ✔)。 |
| 1 | L2 | ✓ | 无 provide，无环。 |
| 2 | R1 | △ | 唯一的 `ctx.effect` 包住 `rearm()`，其 disposer `stop()` 撤销路由、计时器与 `session/event` 监听 (`src/index.ts:174-180,217-224` ✔，`src/host/usage-service.ts:341-347` ✔)。但：(1) 上一实例的最后一次落盘还在进行时，本实例的启动 (含路由登记) 被链到模块级 `pendingStop` 之后 (`src/index.ts:129,200-210` ✔)，登记推迟到别的实例的 promise 之后；(2) `stop()` 的落盘在 fiber 撤销后继续异步进行 (`:179`)。 |
| 2 | R2 | △ | `loader/volatile-update` 时在运行期起停整个 `UsageService` 与三条路由 (`src/index.ts:187-215` ✔)，不建子 fiber，靠闭包变量 `service`/`disposeRoutes` 手工簿记；全部可从同一 effect 的 disposer 达到。轮询与落盘计时器同样手工清理 (`src/host/usage-service.ts:639,703`)。 |
| 2 | R3 | ✓ | 路由 `/api/dsh-usage/overview`、`/day`、`/refresh` 带前缀 (`src/host/routes.ts:10,27,54,82` ✔)；`session/event` 非 global 监听。 |
| 2 | R4 | △ | 持久：`$DSH_HOME/dsh-usage/usage-ledger.json`、`provider-snapshots.json` (`src/host/usage-service.ts:324-326` ✔)。外部：带凭据向各供应商余额接口发请求 (`:812`)。进程级：`globalThis` 挂载表、模块级 `pendingStop`。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 启动与否取决于 `globalThis` 挂载表 (见 S3) 与模块级 `pendingStop` 是否有前任在落盘；探测哪些供应商取决于 `settings`/loader 条目/`configEditor` 此刻的内容 (`src/host/usage-service.ts:204-283`)。 |
| 3 | C3 | ✓ | 逆是路由 disposer 与计时器清除。 |
| 3 | C4 | ✓ | — |
| 3 | C5 | ✓ | — |

客户端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get("webUiSettings")` (`lib/client.js:4317` ✔)、`ctx.get("webUiExtensions")` (`:4046,4142` ✔)，二者由 dsh-client-ui-web-ui-settings 提供。 |
| 0 | S3 | △ | 直接改宿主 DOM：在侧边栏 foot 区的设置行前 `insertBefore` 一个 React 根 (`:4014-4037` ✔)，靠 `globalThis[Symbol.for("dsh-web.body-mutation-hub")]` 上全家桶共享的 `MutationObserver` 维持位置 (`:3451-3511` ✔)；打开设置时 `querySelector` 宿主菜单与 `[role=dialog]` 并模拟点击 (`:3975-4005`)。 |
| 2 | R1 | △ | `mountUsageFootCard(...)` 在 `apply` 里直接执行，之后才把 disposer 包进 `ctx.effect` (`:4359-4372` ✔)；其余都在 effect 内。 |
| 2 | R2 | △ | `installWebExtensionPage` 在 `slots/changed` 时于集成页与独立分区之间改挂 (`:4063-4127`，监听 `:4117` ✔)，手工簿记。 |
| 2 | R4 | △ | `localStorage` 键 `dsh-usage.foot-card.collapsed` (`:3565` ✔)。DOM 容器随 disposer 删除。 |
| 3 | C2 | ✗ | 设置表单走哪条路取决于启动时 `webUiSettings` 在不在 (`:4317-4321` ✔)；设置页挂集成页还是独立分区取决于 `webUiExtensions` 在不在 (`:4091`)。 |

**最高层**：宿主 不在模型内 (S1 读 loader 条目、S3 `mountOnce`)；客户端 2。
**升级路径**：(1) 删去 `mountOnce` 与模块级 `pendingStop` 链 (改为每次加载前读入、写入用原子替换即可)；(2) 不再遍历 `ctx.root.loader` 读别人的配置，改为声明 `llm`、`credentials`、`settings` 为 (可选) 依赖并只走服务接口；做完进第 0 层，R2 的手工起停改成按 `enabled` 起子 fiber 后可到第 2 层；C2 剩下的"读其他插件当前配置"若视为外部输入，可望第 3 层。客户端：用量卡改走槽位而非插 DOM，`webUiSettings`/`webUiExtensions` 标可选依赖并在其出现/消失时重载。
