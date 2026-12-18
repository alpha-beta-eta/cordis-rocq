# @linxin666/dsh-client-ui-skin-center 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。与上一轮的分歧：路由前缀的行号应是 `lib/index.js:2616` (上一轮写 `:2615`，那是注释行)；其余判定照旧。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js`，`name = "ui-skin-center"`、`inject = ["webServer"]` (`lib/index.js:3706-3708` ✔)，`apply = mountOnce("@linxin666/dsh-client-ui-skin-center", applyImpl)` (`:3804` ✔)；无 provide。另有 `lib/css-safety-worker.js`，由宿主按请求 `fork` 出来清洗皮肤 CSS (`:1894` ✔)。客户端 `lib/client.js`，`inject = ["slots","locale","theme","configForms"]` (`lib/client.js:5972-5977` ✔)，另以 `ctx.inject` 子 fiber 可选地接 `remote.pluginManager`、`pluginManager`、`pluginNavigation` (`:1980`、`:1988`、`:1996` ✔)。
- 一句话功能：dsh-web 的皮肤中心。宿主扫描内置与用户皮肤目录，经 CSS 安全管线 (强制作用域、白名单) 下发样式、资源和可选的 `hooks.mjs`，并在首页 HTML 上预先打皮肤属性；浏览器端原子切换皮肤、背景层与主题色，激活的样式、背景层、`<html>` 属性都记进自己的效应账本 (`lib/client.js:10`、`:1360`、`:1407` ✔)。皮肤自带的 `hooks.mjs` 由客户端动态 `import()` 执行 (`:1424-1426` ✔)，宿主只为内置或带 dsh-market 来源证明的皮肤提供 (`lib/index.js:1342-1345` ✔)，其行为不在本审计范围。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用已注入的 `webServer`，无 `ctx.get`。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ (编排者) | (1) **启动期改 loader 配置**：旧版桥接 (`lib/index.js:3332` 起 ✔) 读当前 profile 的 `cordis.patch.yml`，剔除旧版 dsh-skin 写入的托管皮肤行后原子覆写 (`:3553-3558` ✔)，调用在 apply 中 (`:3858` ✔)。改的是别的条目，属编排。(2) 进程级 `process.on("exit", killLiveSchedulers)`，按模块级集合装卸 (`:1836-1849` ✔)。(3) `mountOnce`：`globalThis` 上的 `dsh-web.mounted-plugins` 名册加等待队列 (`:3617-3619` ✔)，被拒的实例由持有者的 disposer 在微任务里重放 (`:3648` 起，`queueMicrotask` 在 `:3675` ✔)，属跨实例 `globalThis` 状态。 |
| B | L1 | ✓ | 启动只做有界的文件读写与登记。 |
| B | L2 | ✓ | 只依赖 `webServer`，无 provide。 |
| E | R1 | △ | 路由、`webserver/index-inject` 监听与 `tapIndex` 在同一个 effect 里登记，抛错时回滚已登记项 (`:3824-3846` ✔，注入两项见 `:3834-3837` ✔)；但外层 `catch` 只打日志 (`:3847-3850` ✔)，路由缺失时照常运行。启动期写文件都在 effect 外：背景设置迁移 (`:3812` ✔)、`seedDefaultActiveSkin` (`:3852` ✔)、旧补丁剔除 (`:3858` ✔)。 |
| E | R2 | △ | 每个样式请求 `fork` 一个清洗子进程 (`:1894` ✔)，调度器限并发、超时强杀 (`:1917` ✔)；调度器在路由 effect 的撤销中 `await cssScheduler.dispose()` (`:3844` ✔)。是手工簿记，不是子 fiber。 |
| K | R3 | △ | 路由前缀 `/api/skin-center/v2` (`:2616` ✔) 不带作者前缀；首页注入与其他也改首页 `<html>` 的插件 (如 wallpaper-engine，本包专门探测它，`:2376-2378` ✔) 相遇时，结果取决于注入顺序。 |
| E | R4 | ✗ | 启动期覆写 `cordis.patch.yml` (`:3556` ✔) 是对不属于自己的 loader 配置的不可撤销改动，不能算本插件有意持久的状态；另有 `skin-center-active.json`、用户皮肤目录、来源证明文件等有意持久状态，与进程级 `exit` 监听。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动行为取决于磁盘上的旧补丁与选择文件 (迁移与否、写不写补丁)，路由登记失败被吞 (`:3847-3850` ✔)；`mountOnce` 使登记与否取决于同名实例的激活顺序。 |
| V | C3 | △ | 首页注入的行由当时的选择文件算出，不是服务状态，但要标注。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.get("webUiSettings")` (`lib/client.js:5958` ✔)、`ctx.get("webUiExtensions")` (`:5835` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ (编排者) | 用户点击后安装接管某些皮肤的主题插件：优先 `remote.pluginManager.installBundle(spec, { enabled: true })`，否则用同族的 `pluginManager.install(spec)` (`:2016-2040` ✔)。另执行皮肤自带 `hooks.mjs`，并用 MutationObserver 给宿主 DOM 打语义属性 (`createSemanticAdapter`，`:292` ✔，在 `runtime.shutdown()` 中停止，`:1739-1742` ✔)。 |
| B | L1 | ✓ | apply 有界。 |
| B | L2 | ✓ | 无 provide；可选依赖走 `ctx.inject` 子 fiber。 |
| E | R1 | △ | `beatHeartbeat()` 在 apply 中、effect 外 (`:6007` ✔)，外发 dsh-market.com，附带已装皮肤清单，不可撤回；`bootSkinRuntime` 直接调用，紧接着登记 `runtime.shutdown` (`:6108-6112` ✔)；模块求值时插入的 `<style>` 不删除 (`:2050-2052` ✔)。 |
| E | R2 | ✓ | 皮肤切换的效应经账本按激活回滚 (`:1360`、`:1407` ✔)。 |
| K | R3 | △ | 与其他改 `<html>` 属性、背景的插件共用页面全局样式空间。 |
| E | R4 | △ | `hooks.mjs` 的副作用只能靠它自己的 cleanup 回滚 (`:1446-1448` ✔)；localStorage 心跳键。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | `ctx.get("webUiSettings")` 在 apply 时读一次决定设置后端 (`:5958` ✔)，结果取决于 web-ui-settings 是否先激活。 |
| V | C3 | ✓ | 逆为账本记录的 disposer。 |
| D | C4 | ✓ | 不直接 dispose 子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E ✗ K △ T ✓ D ✗ V △。S3 ✗，**不在模型内 (编排者)**。
- 客户端：M ✗ B ✓ E △ K △ T ✓ D ✗ V ✓。S3 ✗，**不在模型内 (编排者)**。
- 与旧审计比：旧最高层"宿主不在模型内 (编排者：启动期一次性改写 `cordis.patch.yml`；另有 `mountOnce`)。客户端不在模型内 (编排者：装主题插件)"；本轮相同。

## 第一轮审计（按四档的链）：@linxin666/dsh-client-ui-skin-center 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (3869 行)，`name = "ui-skin-center"`、`inject = ["webServer"]`、`Config`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:3706-3804` ✔)；无 provide。另有 `lib/css-safety-worker.js`，由宿主按请求 `fork` 出来清洗皮肤 CSS。客户端 `lib/client.js` (6205 行)，`inject = ["slots","locale","theme","configForms"]` (`lib/client.js:5972-5977` ✔)，另以 `ctx.inject` 子 fiber 可选地接 `remote.pluginManager`、`pluginManager`、`pluginNavigation` (`:1979-2003`)。
- 一句话功能：dsh-web 的皮肤中心：宿主扫描内置与用户皮肤目录，经 CSS 安全管线 (强制作用域 `html[data-dsh-skin="<id>"]`、白名单) 下发样式、资源和可选的 `hooks.mjs`，并在首页 HTML 里预先打上皮肤属性；浏览器端原子切换皮肤、背景层与自定义主题色。

**是否改全局样式 / 猴补丁客户端**：改全局样式，这正是它的功能。皮肤 CSS 由宿主强制加作用域，客户端每次激活的样式标签、背景层、`<html>` 属性都记进自己的效应账本 (`createEffectLedger`，`lib/client.js:10`；`:1360`、`:1407` ✔)，切换或卸载时回滚。宿主经 `webServer.tapIndex` 与 `webserver/index-inject` 在首页 `<html>` 上打 `data-dsh-skin` 并插 `<link>` (`lib/index.js:3170-3260`、`:3834-3840` ✔)。**未见**猴补丁客户端服务或原型。例外是皮肤可带 `hooks.mjs`，客户端动态 `import()` 后执行其 `apply` (`lib/client.js:1424-1460` ✔)；宿主只为内置皮肤或带 dsh-market 来源证明的皮肤提供它 (`canServeSkinHooks`，`lib/index.js:1342-1345` ✔)，其行为不在本审计范围。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用已注入的 `webServer`，无 `ctx.get`。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ (编排者) | (1) **启动期改 loader 配置**：`migrateLegacySelection` 读 harness home 与当前 profile 的 `cordis.patch.yml`，剔除旧版 dsh-skin 写入的托管皮肤行并原子覆写，"so the config watcher's next reload boots without the old bundle" (`:3332-3372`、`:3553-3558` ✔，调用于 `:3858` ✔)。这是一次性迁移，只在存在旧状态时发生，但它改的是别的条目。(2) 进程级 `process.on("exit", killLiveSchedulers)`，按模块级计数安装与移除 (`:1836-1849` ✔)。(3) `mountOnce` (`:3617-3682`，见 [diagrams](linxin666__dsh-client-ui-diagrams.md))。 |
| 1 | L1 | ✓ | 启动只做有界的文件读写与登记。 |
| 1 | L2 | ✓ | 只依赖 `webServer`。 |
| 2 | R1 | △ | 路由、`index-inject` 监听与 `tapIndex` 在同一个 effect 里登记，抛错时回滚已登记项 ✓ (`:3824-3846` ✔)；但外层 `try/catch` 只打日志 (`:3847-3850`)，路由缺失时照常运行。启动期写文件都在 effect 外：背景设置迁移 (`:3812`)、`seedDefaultActiveSkin` 写 `skin-center-active.json` (`:3852`)、旧补丁剔除 (`:3858`)，均不可撤销 (有意持久)。 |
| 2 | R2 | △ | 每个样式请求 `fork` 一个 CSS 清洗子进程 (`:1894`)，由调度器限并发、超时强杀 (`:1917`、`:2078`、`:2158`)；调度器属于本次挂载，在路由 effect 的撤销中 `await cssScheduler.dispose()` (`:3843` ✔)。是手工簿记，不是子 fiber。 |
| 2 | R3 | △ | 路由前缀 `/api/skin-center/v2/` (`:2615` ✔) 不带作者前缀；首页注入与其他也改 `<html>` / 首页的插件 (如 dsh-plugin-wallpaper-engine，本包专门探测它，`:2376-2430`) 相遇时，结果取决于注入顺序。 |
| 2 | R4 | ✗ | 持久状态：`skin-center-active.json`、用户皮肤目录 (修复/卸载路由会改动)、市场来源证明文件。不可撤销的外部改动：启动期覆写 `cordis.patch.yml`。进程级：`exit` 监听。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 启动行为取决于磁盘上的旧版补丁与选择文件 (迁移与否、写不写补丁)，且路由登记失败被吞；`mountOnce` 也使是否登记取决于同名实例的激活顺序。 |
| 3 | C3 | △ | 首页注入的行由当时的选择文件算出 (`readActiveId`)，不是服务状态，但要标注。 |
| 3 | C4 | ✓ | 无子 fiber。 |
| 3 | C5 | ✓ | 不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get("webUiSettings")` (`lib/client.js:5958` ✔)、`ctx.get("webUiExtensions")` (`:5835`)；`ctx.get("theme")` 是已注入的 (`:6024`)。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ (编排者) | 用户点击后安装接管某些皮肤的主题插件：优先 `remote.pluginManager.installBundle(spec, { enabled: true })`，否则用同族的 `pluginManager.install(spec)` (`:2016-2040` ✔)。另外执行皮肤自带的 `hooks.mjs` (见上)，并用多个 MutationObserver 给宿主 DOM 打语义属性 (`createSemanticAdapter`，`:292`，在 `runtime.shutdown()` 中停止，`:1739-1742` ✔)。无服务猴补丁。 |
| 2 | R1 | △ | `beatHeartbeat()` 不在 effect 中 (`:6007` ✔，外发 dsh-market.com，附带已装皮肤清单)；`bootSkinRuntime` 在 apply 中直接调用，紧接着登记 `runtime.shutdown` (`:6108-6112`)；`document.body.dataset.dshSkinCenter` 在 effect 中 (`:6017-6023` ✔)。模块求值时插入的 `<style>` 不删除 (`:2050-2058`)。 |
| 2 | R4 | △ | `hooks.mjs` 的副作用只能靠它自己的 `dispose`/`onCleanup` 回滚 (`:1446-1458`)；localStorage 心跳键。 |
| 3 | C2 | ✗ | `ctx.get("webUiSettings")` 在 apply 时读一次决定设置后端 (`bindConfigForm`，`:5958`)，结果取决于 web-ui-settings 是否先激活。 |

**最高层**：宿主不在模型内 (编排者：启动期一次性改写 `cordis.patch.yml`；另有 `mountOnce`)。客户端不在模型内 (编排者：装主题插件)。
**升级路径**：宿主把旧版补丁迁移移出插件 (交给 CLI 的一次性迁移命令，或只提示用户)，删去 `mountOnce` 与路由外的 `try/catch`，`exit` 钩子改为在路由 effect 的撤销里杀子进程；做完可到第 2 层，C2 剩下"按选择文件决定首页注入"，若视为固定环境可望第 3 层。客户端：装插件看作经宿主服务的编排 (编排者义务)，`webUiSettings` 改为 `ctx.inject` 子 fiber，心跳与样式注入放进 effect。
