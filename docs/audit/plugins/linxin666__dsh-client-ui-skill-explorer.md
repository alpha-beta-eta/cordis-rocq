# @linxin666/dsh-client-ui-skill-explorer 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。与上一轮的一处分歧：宿主 C2 上一轮记 △，本轮按家族统一口径记 ✗ (`mountOnce` 使哪个实例登记路由取决于激活顺序)，不影响结论。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (2119 行)，`name = "skill-explorer"`、`inject = ["webServer","skills","sessions"]`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:2048-2054` ✔)；另以 `ctx.inject(["connection","connection.authentication"])` 子 fiber 捕获连接服务 (`:164-176` ✔)。无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","layout"]` (`lib/client.js:2263-2267` ✔)。
- 一句话功能：技能中心面板：按来源列出所有 skill，支持新建、编辑、导入、启停、删除 (删除即移到 `.trash`)；宿主提供 `/api/dsh-skill-explorer/*` 路由并直接读写磁盘上的 `SKILL.md`。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✗ | 遍历 Cordis 内部注册表：写盘后经 `ctx.reflect.store` 的 `Object.getOwnPropertySymbols` 找出所有名为 `skills` 的服务实例，逐个调 `invalidateCache()` (`lib/index.js:1524-1528` ✔)，属元层读取，改不成依赖。另有未注入读取：`ctx.get("loader", false)` 读 loader 全部条目，解析别的插件 (`skill-filesystem`) 的配置 (`:2077-2078` ✔，`customSkillDirsFromLoader` `:476` ✔)；`ctx.get("connection")`、`ctx.get("remoteWebUiPairing", false)` (`:113`、`:91` ✔)，后几项可改为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | `mountOnce` (`:2000-2035`，`MOUNTED` 在 `:1969` ✔，微任务重放 `:2027` ✔)：globalThis 跨实例名册加等待队列，旧审计第 5 类。另外以宿主插件管理器的事件名 `ctx.emit("plugin-manager/changed", { reason: "plugin" })` 广播 (`:1534` ✔)，借别人的事件让监听者刷新，单看记 △。 |
| B | L1 | ✓ | 同步登记。 |
| B | L2 | ✓ | 只依赖宿主服务；连接服务走子 fiber。 |
| E | R1 | △ | 9 条路由在一个 effect 里 `.map(register)` (`:2104-2110` ✔)，中途抛错时前面已登记的泄漏；`config.enabled === false` 时直接 `return` (`:2061` ✔)。连接捕获在子 fiber 的 effect 中 ✓。 |
| E | R2 | △ | 处理器写、改、删 `SKILL.md` (`writeSkillFile` `:712-714` ✔)，导入压缩包；面板开关写 `$DSH_HOME/dsh-skill-explorer/` 下的 JSON (`provider-toggles` 自 `:1179` ✔)。都是有意持久的用户数据，在请求范围内完成。 |
| K | R3 | ✓ | 路由前缀 `/api/dsh-skill-explorer/` (`:1377-1387` ✔)。 |
| E | R4 | △ | 有意持久：用户技能目录 (`$DSH_HOME`、`~/.agents`、项目目录、loader 条目里的自定义目录) 中的 `SKILL.md` 及 `.trash/`，开关 JSON。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 登记集合本身固定，loader 条目与会话列表只在请求时读；但 `mountOnce` 使本实例是否登记取决于同名实例的激活顺序 (上一轮记 △)。 |
| V | C3 | ✓ | 路由注册表，名字固定。 |
| D | C4 | ✓ | 不直接 dispose 子 fiber。 |
| D | C5 | ✓ | 启动期不 emit。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | `ctx.get?.("layout")` 读的是已注入的服务 (`lib/client.js:2289`、`:2294` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无。 |
| B | L1 | ✓ | 同步登记。 |
| B | L2 | ✓ | 无环。 |
| E | R1 | △ | `reportDailyHeartbeat` 不在 effect 中 (`:2273` ✔，外发 dsh-market.com，可退出)；面板登记先收集进数组，随后同步交给 `ctx.effect` (`:2291-2308` ✔)，中途抛错时只打警告，已收集的仍交给 effect。 |
| E | R2 | ✓ | `panelInfo.subscribe` 的退订也进了数组 (`:2301` ✔)。 |
| K | R3 | △ | 侧栏面板 id / `main` 槽 key 都是 `skill-explorer` (`:136` ✔)，不带作者前缀。 |
| E | R4 | △ | 遥测 localStorage 键与服务器记录。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✓ | 两个槽都用 `slots.inject` 等槽位出现 (`:2147-2160` ✔)。 |
| V | C3 | ✓ | 槽登记，逆与状态无关。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E △ K ✓ T ✓ D ✗ V ✓。极大点：**不在模型内** (`mountOnce`；S1 还有 `ctx.reflect.store` 元层遍历，单这一条也使生命周期点不到达)。
- 客户端：M ✓ B ✓ E △ K △ T ✓ D ✓ V ✓。极大点：合流 (△ 需标注)。
- 与上一轮比：旧最高层 "宿主不在模型内 (`mountOnce`；S1 还有 `ctx.reflect.store` 元层遍历)。客户端 3 (△ 需标注)"，本轮相同。

## 第一轮审计（按四档的链）：@linxin666/dsh-client-ui-skill-explorer 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (2119 行)，`name = "skill-explorer"`、`inject = ["webServer","skills","sessions"]`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:2048-2117` ✔)；另以 `ctx.inject(["connection","connection.authentication"])` 子 fiber 捕获连接服务 (`:164-176` ✔)。无 provide。客户端 `lib/client.js`，`inject = ["slots","locale","layout"]` (`lib/client.js:2263-2267` ✔)。
- 一句话功能：技能中心面板：按来源列出所有 skill，支持新建、编辑、导入、启停、删除 (删除即移到 `.trash`)；宿主提供 `/api/dsh-skill-explorer/*` 路由并直接读写磁盘上的 `SKILL.md`。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✗ | **遍历 Cordis 内部注册表**：写盘后经 `ctx.reflect.store` 的 `Object.getOwnPropertySymbols` 找出所有名为 `skills` 的服务实例，逐个调 `invalidateCache()` (`:1524-1528` ✔)，属元层读取，改不成依赖。另有未注入读取：`ctx.get("loader", false)` 读 loader 全部条目，解析别的插件 (`skill-filesystem`) 的配置 (`:2077-2078` ✔，`customSkillDirsFromLoader` `:476`)；`ctx.get("connection")`、`ctx.get("remoteWebUiPairing", false)` (`:113`、`:91` ✔)。后几项可改为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | `mountOnce` (`:1969-2035`，见 [diagrams](linxin666__dsh-client-ui-diagrams.md))。另外以宿主插件管理器的事件名 `ctx.emit("plugin-manager/changed", { reason: "plugin" })` 广播 (`:1534` ✔)，借别人的事件让客户端斜杠菜单等监听者刷新，记 △。 |
| 1 | L1 | ✓ | 同步登记。 |
| 1 | L2 | ✓ | 只依赖宿主服务。 |
| 2 | R1 | △ | 9 条路由在一个 effect 里 `.map(register)` (`:2104-2110` ✔)，中途抛错时前面已登记的泄漏；`config.enabled === false` 时直接 `return` (`:2061`)。连接捕获在子 fiber 的 effect 中 ✓。 |
| 2 | R2 | △ | 处理器写、改、删 `SKILL.md` (`:712-738`)，导入压缩包；面板本地开关写 `$DSH_HOME/dsh-skill-explorer/` 下的 JSON (原子写，`:1179-1200`)。都是有意持久的用户数据，请求范围内完成。 |
| 2 | R3 | ✓ | 路由前缀 `/api/dsh-skill-explorer/` (`:1377-1387` ✔)。 |
| 2 | R4 | △ | 持久状态 (保证不覆盖)：用户技能目录 (`$DSH_HOME`、`~/.agents`、项目目录、loader 条目里的自定义目录) 中的 `SKILL.md` 及 `.trash/`，开关 JSON。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | △ | 登记集合固定；loader 条目与会话列表只在请求时读。`mountOnce` 使是否登记取决于同名实例的激活顺序。 |
| 3 | C3 | ✓ | 路由注册表，名字固定。 |
| 3 | C4 | ✓ | 不直接 dispose 子 fiber。 |
| 3 | C5 | ✓ | 启动期不 emit。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | `ctx.get?.("layout")` 读的是已注入的服务 (`lib/client.js:2289`、`:2294` ✔)。 |
| 0 | S3 | ✓ | 无。 |
| 2 | R1 | △ | `reportDailyHeartbeat` 不在 effect 中 (`:2273` ✔，外发 dsh-market.com)；面板登记先收集进数组，随后同步交给 `ctx.effect` (`:2289-2305` ✔)。 |
| 2 | R3 | △ | 侧栏面板 id / `main` 槽 key 都是 `skill-explorer` (`:136` ✔)，不带作者前缀。 |
| 3 | C2 | ✓ | 两个槽都用 `slots.inject` 等槽位出现 (`:2147-2160` ✔)。 |

**最高层**：宿主不在模型内 (`mountOnce`；S1 还有 `ctx.reflect.store` 元层遍历)。客户端 3 (△ 需标注)。
**升级路径**：删去 `mountOnce`；缓存失效改为调用已注入的 `skills` 服务 (或由宿主在 skill 根目录变化时自行失效)，删去 `ctx.reflect.store` 遍历和借用的 `plugin-manager/changed` 事件 (改为发本插件自己命名空间下的事件)；`loader`、`connection` 标为可选依赖；路由逐条登记。做完可到第 3 层。
