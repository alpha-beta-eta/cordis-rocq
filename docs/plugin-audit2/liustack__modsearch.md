# @liustack/modsearch 5.10.17

上一轮审计的也是 5.10.17 ([plugin-audit/liustack__modsearch.md](../plugin-audit/liustack__modsearch.md))，本地没有更新的版本，代码无变化。下表按旧证据在同一个包里重新打开核对，判定不变；工具名撞名重新在本地全部插件里检索过，仍未找到。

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
