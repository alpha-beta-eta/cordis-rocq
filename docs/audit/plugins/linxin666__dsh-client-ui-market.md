# @linxin666/dsh-client-ui-market 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。判定与上一轮一致；`mountOnce` 的位置上一轮写作 `:940-1005`，函数本体是 `:971-1005`，940 是 `MOUNTED` 常量行。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (1651 行，内联 schemastery)，`name = "ui-market"`、`inject = ["webServer"]`、`Config`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:1617-1634` ✔)；无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","connection","configForms","remote"]` (`lib/client.js:2828-2834` ✔)，另以 `ctx.inject` 子 fiber 可选地接 `pluginManager`、`remote.pluginManager`、`pluginNavigation` (`:824`、`:969`、`:977` ✔)。
- 一句话功能：dsh-web 全家桶的"创意工坊"：浏览 dsh-market.com 上的皮肤、桌宠、预设与插件；宿主从 dsh-market.com 下载皮肤/桌宠/预设文件写进 `$DSH_HOME`，插件由浏览器端交给插件管理器服务安装。宿主端不装卸插件、不碰 loader 条目、不重启。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用已注入的 `webServer`，无 `ctx.get`。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | 全家桶共用的 `mountOnce` (`lib/index.js:971-1005` ✔)：`globalThis[Symbol.for("dsh-web.mounted-plugins")]` 跨实例名册 (`:940` ✔) 加等待队列，持有者撤销后用 `queueMicrotask` 重放被拒实例的 apply (`:998` ✔)。globalThis 跨实例共享，旧审计第 5 类。除此之外不编排别的插件。 |
| B | L1 | ✓ | 同步登记 4 条路由。 |
| B | L2 | ✓ | 只依赖 `webServer`。 |
| E | R1 | △ | 每条路由各自 `ctx.effect` 登记，但外层 `try { … } catch {}` 把登记失败 (如撞名) 静默吞掉 (`:1641-1649` ✔)，缺路由也照常运行。 |
| E | R2 | △ | `POST /api/market/install-{skin,pet,preset}` 处理器拉 manifest、下载文件、写进暂存目录再 rename 到位 (`installAsset`，`:1410` ✔)，带重试 `sleep` 计时器 (`:1313-1317` ✔)。插件撤销时不中止下载，但它是请求范围内的有界操作。 |
| K | R3 | △ | 路由前缀 `/api/market` (`:1497` ✔) 是通用名 (dshmarket 用 `/dsh-market/`，未见实际撞名)。 |
| E | R4 | △ | 有意持久：`$DSH_HOME/{skins,pets,agent-presets}/<id>` 及每个目录里的 `dsh-market.provenance.json` (`:1441-1450` ✔)。外发网络只连 `https://dsh-market.com` (`:1221` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 路由登记失败被吞 (`:1641-1649` ✔)，登记集合取决于谁先占了路由；`mountOnce` 使本实例是否登记取决于同名实例的激活顺序。 |
| V | C3 | ✓ | 路由注册表，名字固定。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.get("webUiSettings")` (`lib/client.js:2850` ✔)、`ctx.get("webUiExtensions")` (`:2714` ✔)。插件管理相关三项走 `ctx.inject` 子 fiber，是正确的可选依赖写法 (`:824-826`、`:969-978` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ (编排者) | 用户点击后安装插件：优先 `remote.pluginManager.installBundle(spec, …)` (`:995` ✔)，否则用同族 plugin-manager 提供的 `pluginManager.install(spec)` (`:1709` ✔)；spec 只接受 npm 名或 https git URL (`:841-843` ✔)。另外直接写别的插件的状态：`POST api/skin-center/v2/active` 切换皮肤并派发 `window` 事件 `dsh-skin-applied` (`:1563-1568` ✔)。编排都经宿主的插件管理服务，不是 `internal/*` 式越界。 |
| B | L1 | ✓ | apply 同步登记。 |
| B | L2 | ✓ | 可选依赖走子 fiber，无环。 |
| E | R1 | △ | `apply` 里的 `reportDailyHeartbeat` 不在 effect 中 (`:2837` ✔)：向 `https://dsh-market.com/api/telemetry/event` POST 匿名心跳 (`:2620` ✔)，可用 `dsh-web-ui-telemetry-opt-out` 关闭 (`:2617` ✔)。其余登记都在 `ctx.effect` 中。 |
| E | R2 | △ | 安装请求、点赞统计在用户操作时发出，不归 fiber；隐藏 iframe 完成后移除 (`:30-31` ✔)。 |
| K | R3 | △ | Workshop 区块 id `dsh-workshop`，并声明子槽 `dsh-workshop.panel` (`:2801-2814` ✔)，同族包往里登记；locale 命名空间 `dsh-web-ui-market` 带前缀。 |
| E | R4 | △ | localStorage 键 `dsh-web-ui-telemetry-*` (`:2617-2619` ✔)；隐藏 iframe 加载 `dsh-market.com/api/turnstile/challenge` (`:14` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | `ctx.get("webUiSettings")` 在 apply 时读一次，决定设置表单用哪个后端 (`:2850-2853` ✔)，结果取决于 web-ui-settings 是否先激活。区块位置随 `slots/changed` 重算 (`:2785` ✔)，这部分没有问题。 |
| V | C3 | ✗ | 切换皮肤写 skin-center 的当前皮肤 (`:1563-1567` ✔)，是状态相关的改写，不由本插件撤销。 |
| D | C4 | ✓ | 不 dispose 子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E △ K △ T ✓ D ✗ V ✓。极大点：**不在模型内** (S3 仅因 `mountOnce`；去掉后到 活性 + 恢复，合流卡在 C2 的吞错)。
- 客户端：M ✗ B ✓ E △ K △ T ✓ D ✗ V ✗。极大点：**不在模型内 (编排者)**：装插件、写别的插件的皮肤状态。
- 与上一轮比：旧最高层 "宿主不在模型内 (仅因 `mountOnce`；去掉后到 2，C2 ✗ 卡在吞错)；客户端不在模型内 (编排者…)"，本轮相同。客户端 C3 是本轮新标的 ✗ (上一轮客户端表未列 C3)，不改变结论。

## 第一轮审计（按四档的链）：@linxin666/dsh-client-ui-market 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (1651 行，内联 schemastery)，`name = "ui-market"`、`inject = ["webServer"]`、`Config`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:1617-1650` ✔)；无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","connection","configForms","remote"]` (`lib/client.js:2828-2834` ✔)，另以 `ctx.inject` 子 fiber 可选地接 `pluginManager`、`remote.pluginManager`、`pluginNavigation` (`:824`、`:969`、`:977` ✔)。
- 一句话功能：dsh-web 全家桶的"创意工坊"：浏览 dsh-market.com 上的皮肤、桌宠、预设与插件；宿主从 dsh-market.com 下载皮肤/桌宠/预设文件写进 `$DSH_HOME`，插件则由浏览器端交给插件管理器服务安装。

与 dshmarket 对照：宿主端**不**装卸插件、不碰 loader 条目、不重启，只往 `$DSH_HOME/{skins,pets,agent-presets}/<id>` 写资源文件。装插件的编排在客户端，并且经宿主提供的插件管理服务，没有 `internal/plugin` 钩子、`entry.update` 或子进程。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用已注入的 `webServer`，无 `ctx.get`。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | 全家桶共用的 `mountOnce` (`lib/index.js:940-1005` ✔，`globalThis` 跨实例共享 + 撤销后用微任务重放等待者的 apply，详见 [diagrams](linxin666__dsh-client-ui-diagrams.md))。除此之外不编排别的插件。 |
| 1 | L1 | ✓ | 同步登记 4 条路由。 |
| 1 | L2 | ✓ | 只依赖 `webServer`。 |
| 2 | R1 | △ | 每条路由各自 `ctx.effect` 登记，但外层 `try { … } catch {}` 把登记失败 (如撞名) **静默吞掉** (`:1641-1649` ✔)，于是缺路由也照常运行。 |
| 2 | R2 | △ | `POST /api/market/install-{skin,pet,preset}` 处理器拉 manifest、逐个下载文件、先写进同目录的隐藏暂存目录再 rename 到位 (`installAsset`，`:1410-1490` ✔)，带重试 `sleep` 计时器 (`:1313-1317`)。下载在插件撤销时不中止，但它是请求范围内的有界操作。 |
| 2 | R3 | △ | 路由前缀 `/api/market` (`:1497` ✔) 是通用名 (dshmarket 用 `/dsh-market/`，未见实际撞名)。 |
| 2 | R4 | △ | 持久状态 (保证不覆盖)：`$DSH_HOME/{skins,pets,agent-presets}/<id>` 及每个目录里的 `dsh-market.provenance.json` (`:1441-1451`)。外发网络：只连 `https://dsh-market.com` (`:1221` ✔)。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 路由登记失败被吞掉 (同 deep-view 的"撞名时静默不登记")，登记集合取决于谁先占了路由；`mountOnce` 也使是否登记取决于同名实例的激活顺序。 |
| 3 | C3 | ✓ | 路由注册表，名字固定。 |
| 3 | C4 | ✓ | 无子 fiber。 |
| 3 | C5 | ✓ | 不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get("webUiSettings")` (`lib/client.js:2850` ✔)、`ctx.get("webUiExtensions")` (`:2714` ✔)。插件管理相关三项走 `ctx.inject` 子 fiber，是正确的可选依赖写法 (`:824-831`、`:969-984` ✔)。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ (编排者) | 用户点击后安装插件：优先 `remote.pluginManager.installBundle(spec, { enabled: true, requestId })` (`:995` ✔)，否则用同族 plugin-manager 提供的 `pluginManager.install(spec)` (`:1709` ✔)；spec 来自 dsh-market.com 清单 / `community.json`，只接受 npm 名或 https git URL (`:841-870`)。另外直接写别的插件的状态：`POST api/skin-center/v2/active` 切换皮肤并派发 `window` 事件 `dsh-skin-applied` (`:1563-1568` ✔)。编排都经宿主的插件管理服务，属编排者扩展的模型范围，不是 `internal/*` 式越界。 |
| 2 | R1 | △ | `apply` 开头的 `reportDailyHeartbeat` 不在 effect 中 (`:2837` ✔)：向 `https://dsh-market.com/api/telemetry/event` POST 匿名心跳 (`:2620`)，访客 id 存 localStorage，可用 `dsh-web-ui-telemetry-opt-out` 关闭。其余登记 (locale、设置表单、Workshop 区块) 都在 `ctx.effect` 中。 |
| 2 | R3 | △ | Workshop 区块 id `dsh-workshop`，并声明子槽 `dsh-workshop.panel` (`:2801-2814` ✔)，preset-center 等同族包往里登记；locale 命名空间 `dsh-web-ui-market` 带前缀。 |
| 2 | R4 | △ | localStorage 键 `dsh-web-ui-telemetry-*`；点赞/安装统计前用隐藏 iframe 加载 `dsh-market.com/api/turnstile/challenge` (`:14`、`:30-67`)，完成后移除。 |
| 3 | C2 | ✗ | `ctx.get("webUiSettings")` 在 apply 时读一次，决定设置表单用哪个后端 (`:2850-2853` ✔)，结果取决于 web-ui-settings 是否先激活。区块位置随 `slots/changed` 动态重算 (`:2785` ✔)，这部分没有问题。 |

**最高层**：宿主不在模型内 (仅因 `mountOnce`；去掉后到 2，C2 ✗ 卡在吞错)；客户端不在模型内 (编排者：装插件、写别的插件的皮肤状态)。
**升级路径**：宿主删去 `mountOnce`、去掉路由登记外的 `try/catch` (冲突就报错)，即可到第 3 层。客户端把装插件看作经宿主服务的编排 (编排者义务)；`webUiSettings` 改用 `ctx.inject` 子 fiber，心跳移进 effect 或交给宿主；切换皮肤改为调用 skin-center 提供的服务，而不是直接打它的 HTTP 路由。
