# @liustack/modsearch 5.10.17

上一轮审计的也是 5.10.17（见本文"第一轮审计"一节），本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对，判定不变；工具名撞名重新在本地全部插件里检索过，仍未找到。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `dsh/index.js` (手写未打包)，`name = 'modsearch'`，`inject = ['tools', 'web']` (`dsh/index.js:70-71` ✔)；`webServer`、`settings` 各走 `ctx.inject` 子 fiber。无 provide。`cordis.patch.yml` 除插入 `modsearch` 一行外还**改写 `web` 条目的配置** (`searchProvider: modsearch`、`fetchProvider: http`，✔)。客户端 `dsh/client.js`，`inject = []` (`dsh/client.js:1350` ✔)。包同时是 CLI，每次搜索/读页以子进程调用它。
- 一句话功能：给 dsh 的 `web` 接缝登记搜索与抓取 provider `modsearch` (由本包 CLI 走多个搜索引擎链)，另登记 `x_search` 与 `read_page` 两个工具，并提供一张编辑 `~/.modsearch/config.json` 的设置卡片。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用 `ctx.tools`、`ctx.web` 与子 fiber 里的 `webServer`/`settings`；无 `ctx.get`。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | △ | 运行期无猴补丁、无 `internal/*`、不碰 loader。但随包 `cordis.patch.yml` 在安装时改写 `web` 条目的配置，让它选用本插件的 provider (✔)：声明式安装动作，结果是 `web` 的配置按名字依赖本插件。 |
| B | L1 | ✓ | `apply` 同步，无循环。 |
| B | L2 | ✓ | 无 provide/spawn，无环。 |
| E | R1 | ✓ | `web.registerSearchProvider`/`registerFetchProvider` (`dsh/index.js:158,210` ✔) 由宿主挂在调用方 fiber 上；路由显式 `ctx.effect(() => ctx.webServer.register(route))` (`:1128` ✔)。 |
| E | R2 | △ | 每次搜索、抓取、工具调用都 `spawnHidden` 起 CLI (`:1137-1140` ✔)，以调用方 `signal` 中止、自带 deadline；请求内资源，不归 fiber。 |
| K | R3 | △ | provider、路由、settings 命名空间都带名。工具名 `x_search`、`read_page` (`:239,313` ✔) 不带前缀；在本地全部插件中未找到同名工具登记。provider 撞名时宿主抛错，本插件不吞。 |
| E | R4 | △ | 持久：`~/.modsearch/config.json`；`web` 条目的 provider 选择 (patch 写入)。模块级 `readinessCache` 跨重载保留。另：配置路由自己不做 Host/Origin 校验，交给部署层 (`:1067-1069` ✔)，而它能写引擎密钥 (不是生命周期问题，顺带记下)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✓ | 启动分支只看配置开关与 `web` 接口形状，属固定环境；登记失败直接抛出。 |
| V | C3 | ✓ | provider、工具、路由都按名登记，逆与状态无关。 |
| D | C4 | ✓ | 无子 fiber 的直接 dispose。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | `inject = []`，`locale`、`configForms`、`slots` 各在子 fiber 内使用。 |
| M | S3 | △ | 卡片拿 `configForms.get('web')` (`dsh/client.js:1277` ✔)，用户勾选时直接 `form.set/unset('fetchProvider')` 改写 `web` 条目 (`:876-883` ✔)；用户触发、走公开表单 API，但写的是别的插件的条目。 |
| E | R1 | △ | 要等 `fetch('/modsearch/config')` 返回后才在 `scope` 上登记 slot (`:1289-1298` ✔)。 |
| K | R3 | ✓ | slot 键带名。 |
| D | C2 | △ | 是否挂卡片取决于异步探测路由的结果。 |

## 结论

- 各原子最差：M △、B ✓、E △、K △、T ✓、D ✓、V ✓。
- 极大点：**合流** (需标注通用工具名、请求内子进程、patch 改写 `web` 条目)。客户端同为合流。
- 与旧审计：旧最高层"宿主 3；客户端 3"，本轮合流，相同。

## 第一轮审计（按四档的链）：@liustack/modsearch 5.10.17

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `dsh/index.js` (包根 export，手写未打包)，`name = 'modsearch'`，`inject = ['tools', 'web']` (`dsh/index.js:70-71` ✔)；`webServer`、`settings` 各走 `ctx.inject` 子 fiber (`:100-136` ✔)。无 provide。`cordis.patch.yml` 除插入 `modsearch` 一行外，还**改写 `web` 条目的配置**：`searchProvider: modsearch`、`fetchProvider: http` (patch 行替换目标行的整个 config)。客户端 `dsh/client.js` (`window.__ModuleLoader__.load` 手写格式)，`inject = []` (`dsh/client.js:1350` ✔)，`locale`/`configForms`/`slots` 各走 `ctx.inject`。包同时是 CLI (`dist/main.js`)，本文只审 `dsh/`；每次搜索/读页都以子进程调用这个 CLI。与 modlens 同一作者，结构几乎相同。
- 一句话功能：给 dsh 的 `web` 接缝登记搜索与抓取 provider `modsearch` (由本包 CLI 走 Firecrawl/agy/Tavily/Exa 等引擎链)，另登记 `x_search` 与 `read_page` 两个工具，并提供一张编辑 `~/.modsearch/config.json` 的设置卡片。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用 `ctx.tools`、`ctx.web` 与子 fiber 里的 `webServer`/`settings`；无 `ctx.get`。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | △ | 运行期无猴补丁、无 `internal/*`、不碰 loader。但随包的 `cordis.patch.yml` 在安装时改写别的插件 (`web`) 的条目配置，让它选用本插件的 provider。这是声明式的 bundle 安装动作，不是插件运行期行为，但结果是 `web` 条目的配置按名字依赖本插件。 |
| 1 | L1 | ✓ | `apply` 同步，无循环。 |
| 1 | L2 | ✓ | 无 provide/spawn，无环。 |
| 2 | R1 | ✓ | `web.registerSearchProvider`/`registerFetchProvider` (`:158`、`:210` ✔) 由宿主 `this.ctx.effect` 挂在调用方 fiber 上 (`D:\deepseek-harness\packages\web\web\src\index.ts:135-160` ✔)；`tools.register` 同样由宿主收集；路由显式 `ctx.effect(() => ctx.webServer.register(route))` (`:1128` ✔，注释说明了裸 disposer 的问题)。`settings.register` 返回值被丢弃 (`:132`)，但当前 dsh 已无此方法，分支直接 return (`:123`)。 |
| 2 | R2 | △ | 每次搜索、抓取、工具调用都 `spawnHidden(process.execPath, [dist/main.js, …])` (`:1137-1155` ✔)，以调用方的 `signal` 中止，自带 deadline (工具 180 s + 20 s 兜底，`:52-53`)；卡片路由的 `doctor --json` 带 20 s 超时 (`:1023-1028`)。都是请求内的，不归 fiber。无计时器、无 watcher。 |
| 2 | R3 | △ | provider id `modsearch`、路由 `/modsearch/config` 与路由名 `modsearch-config` (`:1079-1081`)、settings 命名空间 `modsearch` 都带名。工具名 `x_search`、`read_page` (`:239`、`:313` ✔) 不带前缀，是同类搜索插件容易取的通用名；在本地语料 (`D:\dsh-plugins`) 与 dsh 源码里没找到同名工具。provider 撞名时宿主抛 `WEB_DUPLICATE_PROVIDER`，本插件不吞错。 |
| 2 | R4 | △ | 持久 (保证不覆盖)：`~/.modsearch/config.json` (卡片 POST 写入，与 CLI 共用，`:711`、`:981`)；`web` 条目的 provider 选择 (patch 写入)。模块级 `readinessCache` 跨重载保留 (`:1011`)。未见改 `process.env` 或全局对象。另：此路由没有自己的 Host/Origin 校验，注释说交给部署层认证 (`:1067-1069`)，而它能写引擎密钥 (不是生命周期问题，顺带记下)。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✓ | 启动分支只看配置开关与 `web` 接口形状 (`typeof ctx.web?.registerSearchProvider`，`:150`、`:204`)，属固定环境；可选服务都走 `ctx.inject`，不按"在不在"分支。登记失败直接抛出，不吞错。 |
| 3 | C3 | ✓ | provider、工具、路由都按名登记，逆与状态无关。 |
| 3 | C4 | ✓ | 无子 fiber 的直接 dispose。 |
| 3 | C5 | ✓ | 不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | `inject = []`，`locale`、`configForms`、`slots` 各在子 fiber 内使用 (`:1266`、`:1276`、`:1283` ✔)。 |
| 0 | S3 | △ | 卡片拿 `configForms.get('web')` (`:1277` ✔)，用户勾选开关时直接 `form.set/unset('fetchProvider')` 改写 `web` 条目的配置 (`:876-883` ✔)，会触发 `web` 重载。由用户点击触发、走宿主公开的表单 API，但写的是别的插件的条目。 |
| 2 | R1 | △ | 两个 slot 用 `slots.inject`+`yield register` (`:1318-1327` ✔)；但要等 `fetch('/modsearch/config')` 返回后才在 `scope` 上登记 (`:1289-1298` ✔)，推迟到 promise 回调里。 |
| 2 | R3 | ✓ | slot 键 `plugins.bundle.config`/`@liustack/modsearch`、`settings.plugin.item`/`modsearch`。 |
| 3 | C2 | △ | 是否挂卡片取决于异步探测宿主路由的结果 (404 则不挂)。 |

**最高层**：宿主 3 (只有 △：通用工具名、请求内子进程、patch 改写 `web` 条目需标注)；客户端 3 (△)。
**升级路径**：工具改名为 `modsearch_x_search`/`modsearch_read_page`，R3 ✓；CLI 子进程的 signal 再并上一个随 fiber 中止的 signal，R2 ✓。`web` 的 provider 选择若改由用户在设置页显式选择 (而不是 patch 整行覆盖)，S3 的标注也可去掉。
