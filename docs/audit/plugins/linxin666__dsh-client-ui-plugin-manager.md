# @linxin666/dsh-client-ui-plugin-manager 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。判定与上一轮一致；补上客户端表里上一轮未列的 C1 (有条件 provide，记 ✗)。`AsyncResource` 实例的确切位置是 `lib/index.js:3733`。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，而且是**编排者**。宿主 `lib/index.js` (4900 行)，`name = "ui-plugin-manager-update-check"`、`inject = ["webServer"]`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:4825-4829` ✔)；无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","connection"]` (`lib/client.js:2290-2294` ✔)，**有条件地** provide `pluginManager` (`:2543` ✔)。
- 一句话功能：给官方"插件"页加上检查更新、批量更新、启停与重启：宿主开一组 `/api/plugin-manager/*` 网关路由，经 `dsh plugin` CLI 子进程或官方 `pluginManager` 服务装、删、更新插件，直接改 profile 的 `cordis.patch.yml` 与 `package.json`，并能重启宿主进程；浏览器端把工具栏和"内置插件"分组嫁接进官方插件页的 DOM。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.get("profileContext")` (`lib/index.js:4842` ✔，注释自称可选读取 `:4830-4841` ✔) 与 `ctx.get("pluginManager")` (官方插件管理服务，`:4858` ✔)。可改为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ (编排者) | (1) 改别的插件的 loader 条目：`setRowEnabled` 后 `writePatchAtomic` 覆写 `cordis.patch.yml` (`:4637-4646`、`:196-200` ✔)。(2) 装卸插件：路由处理器里起 `dsh plugin … add/remove` 子进程 (`spawnDsh` `:1757` ✔，`runCli` `:2024` ✔)，或调官方 `pluginManager.installBundle/removeBundle` (`:2449`、`:2745` ✔)。(3) 改 profile `package.json` 的 `dsh.profile.bundles` (`stripProfileBundles` `:861-870` ✔，`bundle-guard` 自 `:914` ✔)。(4) 重启宿主：`process.exit(0)` (`:4127-4129` ✔)；脱离进程树的 `node -e` 助手重新执行同一命令行 (`RELAUNCH_HELPER` `:3961` ✔，`startRelaunchHelper` `:3996` ✔)；`systemctl --user restart` (`:4070` ✔)。(5) 绕开宿主 HMR 事务守卫：模块级 `new AsyncResource("dsh-web:detached-work", { triggerAsyncId: 0 })` (`:3733` ✔)，`runDetached` (`:3745-3747` ✔) 让写补丁逃出 `hmr.runExclusive` 的 AsyncLocalStorage 标记 (用于 `:4642` ✔)。(6) `mountOnce` (`:88-121`，`MOUNTED` 在 `:57` ✔)，globalThis 跨实例名册加微任务重放。 |
| B | L1 | △ | apply 同步部分有界；但启动 1.5 s 后用计时器调 `repairProfileRowNames()`，在启动期改写 profile 补丁 (`:4885-4897` ✔，`:3184` ✔)。计时器登记了撤销，写文件本身不可撤销。 |
| B | L2 | ✓ | 只依赖 `webServer`。 |
| E | R1 | △ | 11 条路由在一个 effect 里 `.map(register)` (`:4874-4883` ✔)，中途抛错时前面已登记的泄漏。`resolveProfile` 抛错或 profile 目录不存在时静默 `return`，什么也不登记 (`:4862-4871` ✔)。 |
| E | R2 | ✗ | 处理器里的 CLI 子进程与更新作业 (模块内 job 表)、脱离进程树的重启助手、`process.exit`，都不归任何 fiber，也不可能由 fiber 撤销。 |
| K | R3 | △ | 路由前缀 `/api/plugin-manager` (`:4140` ✔)，与官方 `@deepseek-ai/dsh-plugin-manager` 同名但不带作者前缀；行 id 特意取 `ui-plugin-manager-update-check` 以免撞 id (`:4819-4825` ✔)。改补丁行时与 dshmarket、官方插件管理器写同一文件，后写者覆盖前者。 |
| E | R4 | ✗ | 持久且不可撤销：profile `cordis.patch.yml`、`package.json` 及其 `.bak-plugin-manager` 备份 (`:197`、`:867` ✔)、重启日志 `$DSH_HOME/logs/plugin-manager-restart.log` (`:3953-3955` ✔)。进程级：自我退出与重启、systemd 单元重启、脱离进程树的助手。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动分支取决于 `profileContext` 当时是否存在 (`:4830-4842` ✔)、argv/环境变量、profile 目录是否存在 (`:4862-4871` ✔)；启动期修行名的写入取决于磁盘上的补丁与 bundle 声明；`mountOnce` 使是否登记取决于激活顺序。 |
| V | C3 | ✗ | 补丁行的启停、`bundles` 列表剔除都是状态相关的改写 (`:4637-4646`、`:861-870` ✔)。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 启动期不 emit。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | `ctx.get("pluginManager")` 未注入 (`lib/client.js:2543` ✔)；官方 `remote.pluginInventory`、`remote.pluginManager` 走 `ctx.inject` 子 fiber (`:1210-1212` ✔)。 |
| M | S2 | ✗ | `if (!ctx.get("pluginManager")) ctx.provide("pluginManager", face)`，外包 `try {} catch {}` (`:2543` ✔，键名 `:2176` ✔)：provide 与否取决于别人是否先提供；键名是通用的 `pluginManager` (与官方宿主服务同名)，冲突时吞错。 |
| M | S3 | ✗ (编排者) | 共享的 face 调宿主网关做安装、更新、批量更新、启停与重启 (`createPluginManagerFace`，`:2308` ✔)。往官方插件页嫁接 React 根，按官方页面的 data 属性和 DOM 位置找座位 (`:1118-1120`、`:1700-1702` ✔)。用全族共享的 `globalThis[Symbol.for("dsh-web.body-mutation-hub")]` 观察 `document.body` (`:445-447` ✔)，按引用计数共用一个 MutationObserver。 |
| B | L1 | ✓ | apply 同步登记。 |
| B | L2 | ✓ | 可选依赖走子 fiber。 |
| E | R1 | △ | `reportDailyHeartbeat` 不在 effect 中 (`:2530` ✔，外发 dsh-market.com，可退出)；嫁接的 DOM 与 React 根在 `ctx.effect` 中撤销 (`:2556-2588` ✔)。 |
| E | R2 | △ | 运行期安装、更新、重启经宿主网关发出，对应的宿主效应见宿主 R2。 |
| K | R3 | △ | provide 键 `pluginManager` 不带前缀；`plugins.detail.section` 条目 id `family-update-check` (`:2594` ✔)。 |
| E | R4 | △ | 遥测 localStorage 键与服务器记录。 |
| T | C1 | ✗ | 是否提供 `pluginManager` 取决于 apply 时别的提供者在不在 (`:2543` ✔)，不完整提供。 |
| D | C2 | ✗ | 同上，provide 分支依赖激活顺序。 |
| V | C3 | ✗ | 经网关发出的装卸、启停是状态相关的改写 (同宿主 C3)。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B △ E ✗ K △ T ✓ D ✗ V ✗。极大点：**不在模型内 (编排者)**。
- 客户端：M ✗ B ✓ E △ K △ T ✗ D ✗ V ✗。极大点：**不在模型内 (编排者)**。
- 与上一轮比：旧最高层 "不在模型内 (编排者)。宿主改 profile 补丁与 `package.json`、经 CLI 子进程或官方服务装卸插件、自我退出并重启，还绕开 HMR 事务守卫；客户端有条件地 provide 通用键 `pluginManager`"，本轮相同。

## 第一轮审计（按四档的链）：@linxin666/dsh-client-ui-plugin-manager 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，而且是**编排者**。宿主 `lib/index.js` (4900 行)，`name = "ui-plugin-manager-update-check"`、`inject = ["webServer"]`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:4825-4829` ✔)；无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","connection"]` (`lib/client.js:2290-2294` ✔)，**有条件地** provide `pluginManager` (`:2543` ✔)。
- 一句话功能：给官方"插件"页加上检查更新、批量更新、启停与重启：宿主开一组 `/api/plugin-manager/*` 网关路由，经 `dsh plugin` CLI 子进程或官方 `pluginManager` 服务装、删、更新插件，直接改 profile 的 `cordis.patch.yml` 与 `package.json`，并能重启宿主进程；浏览器端把工具栏和"内置插件"分组嫁接进官方插件页的 DOM。

与 dshmarket 对照：同属"改 loader 条目、装卸插件、自我重启"的编排者，没有 `internal/plugin` 钩子，但多了一处绕开宿主 HMR 事务守卫的手段 (见 S3)。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get("profileContext")` (`lib/index.js:4842` ✔) 与 `ctx.get("pluginManager")` (官方插件管理服务，`:4858` ✔)，注释自称"可选读取"。可改为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ (编排者) | (1) 改 profile 补丁行：`setRowEnabled` 后 `writePatchAtomic` 覆写 `cordis.patch.yml` (`:4637-4646`、`:196-200` ✔)，即改别的插件的 loader 条目 (下次启动或配置监视器重载时生效)。(2) 装卸插件：在路由处理器里起 `dsh plugin --profile <p> add/remove …` 子进程 (`spawnDsh` `:1757-1780` ✔，`runCli` `:2024`)；或调官方服务 `pluginManager.installBundle/removeBundle` (`:2449`、`:2745`)。(3) 改 profile `package.json` 的 `dsh.profile.bundles`，剔除重复挂载 (`stripProfileBundles` `:861-870` ✔，`bundle-guard` `:914-1020`)。(4) 重启宿主：`process.exit(0)` (`:4127-4129` ✔)；起脱离进程树的 `node -e` 助手，等本进程退出后重新执行同一命令行 (`RELAUNCH_HELPER` `:3961-3988` ✔，`startRelaunchHelper` `:3996-4026`)；或 `systemctl --user restart --no-block <unit>` (`:4070` ✔)。(5) **绕开宿主的 HMR 事务守卫**：模块级 `new AsyncResource(…, { triggerAsyncId: 0 })`，让写补丁文件逃出 `hmr.runExclusive` 的 AsyncLocalStorage 标记 (`:3694-3747` ✔，用于 `:4642`)，注释说明是为避免"HMR transactions cannot be nested"。(6) `mountOnce` (`:57-121`，见 [diagrams](linxin666__dsh-client-ui-diagrams.md))。 |
| 1 | L1 | △ | apply 同步部分有界；但启动 1.5 s 后用计时器调 `repairProfileRowNames()`，**在启动期改写 profile 补丁** (把失效的行名修成 bundle 声明的包名，`:4885-4897` ✔，`:3184-3201`)。计时器登记了撤销，写文件本身不可撤销。 |
| 1 | L2 | ✓ | 只依赖 `webServer`。 |
| 2 | R1 | △ | 11 条路由在一个 effect 里 `.map(register)` 登记 (`:4874-4883` ✔)，中途某条抛错时前面已登记的泄漏。`resolveProfile` 抛错时只打日志就 `return`，profile 目录不存在时静默 `return` (`:4862-4871`)，两种情况都什么也不登记。 |
| 2 | R2 | ✗ | 处理器里的 CLI 子进程与更新作业 (模块内 job 表，`/api/plugin-manager/status?job=` 轮询)、脱离进程树的重启助手、`process.exit`，都不归任何 fiber，也不可能由 fiber 撤销。 |
| 2 | R3 | △ | 路由前缀 `/api/plugin-manager` (`:4140` ✔)，与官方 `@deepseek-ai/dsh-plugin-manager` 同名但不带作者前缀；补丁行 id 与插件名特意取 `ui-plugin-manager-update-check`，以免与别的 bundle 撞 id (`:4819-4825` ✔)。改补丁行时与 dshmarket、官方插件管理器写同一文件，后写者覆盖前者。 |
| 2 | R4 | ✗ | 持久状态 (保证不覆盖)：profile `cordis.patch.yml`、`package.json` 及其 `.bak-plugin-manager` 备份 (`:197`、`:867`)、重启日志 `$DSH_HOME/logs/plugin-manager-restart.log` (`:3953-3955`)。进程级：自我退出与重启、systemd 单元重启、脱离进程树的助手。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 启动分支取决于 `profileContext` 当时是否存在 (注释说明 Desktop 启动时它是唯一的 profile 来源，`:4830-4841`)、argv/环境变量、profile 目录是否存在；启动期修行名的写入取决于磁盘上的补丁与 bundle 声明。 |
| 3 | C3 | ✗ | 补丁行的启停、`bundles` 列表剔除都是状态相关的改写。 |
| 3 | C4 | ✓ | 无子 fiber。 |
| 3 | C5 | ✓ | 启动期不 emit。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | `ctx.get("pluginManager")` 未注入 (`lib/client.js:2543` ✔)；官方 `remote.pluginInventory`、`remote.pluginManager`、`remote` 都走 `ctx.inject` 子 fiber (`:1210-1232` ✔)。 |
| 0 | S2 | ✗ | `if (!ctx.get("pluginManager")) ctx.provide("pluginManager", face)`，外包 `try {} catch {}` (`:2543` ✔，键名 `:2176`)：provide 与否取决于别人是否先提供；键名是通用的 `pluginManager` (与官方宿主服务同名)，冲突时吞错。同族的 market、skin-center 客户端按这个键接它。 |
| 0 | S3 | ✗ (编排者) | 共享的 face 调宿主网关做安装、更新、批量更新、启停与重启 (`createPluginManagerFace`，`:2308-2527`)。往官方插件页嫁接 React 根：按 `[data-plugin-panel] [data-plugin-group="bundles"]` 找位置，插入工具栏和"内置插件"分组 (`:1118-1164`、`:1700-1742` ✔)。用全族共享的 `globalThis[Symbol.for("dsh-web.body-mutation-hub")]` 观察 `document.body`，按引用计数共用一个 MutationObserver，最后一个订阅者退出时删除 (`:445-526` ✔)。 |
| 2 | R1 | △ | `reportDailyHeartbeat` 不在 effect 中 (`:2530` ✔，外发 dsh-market.com)；嫁接的 DOM 与 React 根都在 `ctx.effect` 中撤销 (`:2556-2588`)；`slots.inject` 登记 ✓。 |
| 2 | R3 | △ | provide 键 `pluginManager` 不带前缀；`plugins.detail.section` 条目 id `family-update-check`。 |
| 3 | C2 | ✗ | 是否 provide `pluginManager` 取决于 apply 时别的提供者在不在 (见 S2)。 |

**最高层**：不在模型内 (编排者)。宿主改 profile 补丁与 `package.json`、经 CLI 子进程或官方服务装卸插件、自我退出并重启，还绕开 HMR 事务守卫；客户端有条件地 provide 通用键 `pluginManager`。
**升级路径**：作为组件无法小改进入模型。它本身就是"插件管理器"，应按编排者义务审查：写补丁、装卸、重启都交给宿主的受控编排原语 (官方 `pluginManager`、`hmr`)，不再自己写 `cordis.patch.yml`，不再用 `AsyncResource` 逃出事务。启动期修行名改为只提示不写入。客户端 provide 改用带前缀的键并无条件提供 (或干脆不 provide，由消费者 `ctx.inject` 官方服务)。
