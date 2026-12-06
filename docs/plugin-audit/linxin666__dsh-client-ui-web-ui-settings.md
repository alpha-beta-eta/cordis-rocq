# @linxin666/dsh-client-ui-web-ui-settings 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (打包产物，包内无 `src`)，`inject = ["webServer"]` (`lib/index.js:757` ✔)，`settings` 走 `ctx.inject` 子 fiber (`:844` ✔)；`apply = mountOnce(...)` (`:841` ✔)；宿主无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","connection","configForms","remote"]` (`lib/client.js:1316-1322` ✔)，经 `cordis.Service` 构造器 provide `webUiSettings` 与 `webUiExtensions` (`lib/client.js:550,1213` ✔；`Service` 构造器内 `ctx.reflect.provide`)。
- 一句话功能：dsh-web 全家桶的设置分组。宿主挂一对仅回环可达的 HTTP 路由，按 `settings.yaml` 中的允许表代读代写全家桶各插件的 settings 命名空间；客户端注册"Web 插件"设置分区，并提供 `webUiExtensions` 供其他家族插件把自己的设置页挂进来。

宿主端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get('configEditor')` 并调用其 `entries()` 列出 profile 条目 (`lib/index.js:820` ✔)，用于把命名空间映射到条目 id；只读，可标为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | **`globalThis` 跨实例状态**：`mountOnce` 以 `Symbol.for("dsh-web.mounted-plugins")` 与 `…waiters` 在 `globalThis` 上登记"已挂载包名"(`lib/index.js:652-675` ✔)；同包第二个实例的 `apply` 不执行，而是排队，等持有者的 fiber 释放时由**持有者的 disposer** 在微任务里替等待者调用 `mount(...)` (`:683-714`，`waiter.run()` 在 `:711` ✔)。一个 fiber 的撤销触发另一个 fiber 的启动，且登记与否取决于进程级共享表。注释自认这是跨仓库契约 (`:631-646`)。另：`mutate` 路由经 `settings.mutate(entryId, …)` 改写**别的插件**的配置条目 (`:520-538` ✔，命名空间表 `:55` ✔)，走官方 settings 服务、由用户发起，记为说明而非越界。 |
| 1 | L1 | ✓ | 启动只读环境变量、建路由。 |
| 1 | L2 | ✓ | 无 provide，无环。 |
| 2 | R1 | △ | 两条路由在 `sctx.effect` 内登记并成对撤销 (`:852-863` ✔)。但被排队的实例其登记推迟到别人撤销之后的微任务里 (`:711`)。 |
| 2 | R2 | ✓ | 运行期无资源；读 `settings.yaml` 是同步只读。 |
| 2 | R3 | ✓ | 路由 `/api/dsh-web-ui-settings/describe`、`/mutate` 带前缀 (`:581,588` ✔)。`globalThis` 键 `dsh-web.mounted-plugins` 由全家桶约 17 个包共用 (见下"升级路径")。 |
| 2 | R4 | △ | 持久：经 settings 服务写入的各家族插件配置 (有意持久，保证不覆盖)。进程级：`globalThis` 上的挂载表与等待队列。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 同包两个实例同时在场时 (例如单装与全家桶并存，注释 `:606-612`)，哪个实例真正登记取决于激活顺序与 `globalThis` 表。单装时休眠。 |
| 3 | C3 | ✓ | 路由 disposer，与状态无关。 |
| 3 | C4 | ✓ | — |
| 3 | C5 | ✓ | — |

客户端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用已注入的 `slots`/`locale`/`configForms`/`remote`。 |
| 0 | S2 | △ | provide `webUiSettings`、`webUiExtensions` (`:550,1213` ✔)，名字静态，但不带包前缀；其他家族插件 (dsh-usage、task-board 一族) 都按这两个名字做可选探测。 |
| 0 | S3 | △ | `open()` 取 `slots.entries("sidebar.settings")[0].store` 并调用别的插件条目上 store 的 `create().actions.openSection(...)` (`:1305-1307` ✔)，借用宿主设置壳的内部 store。 |
| 2 | R1 | △ | **启动期外发遥测**：`apply` 第一行 `reportDailyHeartbeat(...)` (`:1324` ✔)，向 `https://dsh-market.com/api/telemetry/event` POST 匿名访客 id 与包名、版本 (`:935`，`fetch` 在 `:1019` ✔)，不在 effect 内；访客 id 与当日去重键写 `localStorage` (`:974-988`)。可由 `localStorage` 键或浏览器 DNT 关闭。其余登记都在 `ctx.effect`/`slots.inject` 内。 |
| 2 | R4 | △ | `localStorage`：`dsh-web-ui-telemetry-visitor`、`dsh-web-ui-telemetry-day:*`、退出键 (`:931-933` ✔)；外部：遥测服务器上的记录。 |
| 3 | C2 | ✓ | 登记集合固定；子页面随 `web-ui.extension` 槽出现与否同步 (`syncPages`)，是对槽表的反应。 |

**最高层**：宿主 不在模型内 (S3 ✗，唯一原因是 `mountOnce` 的 `globalThis` 跨实例队列)；客户端 2 (S2/S3/R1 为 △)。
**升级路径**：删去 `mountOnce` (loader 本已按条目 id 去重；同包两份同时激活应在插入时被拒，而不是由插件私下排队) → 宿主 S3 ✓、C2 ✓，可到 3。`configEditor` 标可选依赖。客户端把遥测移入 `ctx.effect` 并默认关闭；`webUiSettings`/`webUiExtensions` 加前缀；不再取设置壳 store。注意 `mountOnce` 同样出现在本全家桶的 dsh-usage、dsh-client-ui-task-board、-github、-ssh 以及 market、plugin-manager、preset-center、skill-explorer、skin-center、community-plugins、diagrams、liangshen、pet、remote-bridge、session-archive、ssh 的宿主产物中，定性应一致。
