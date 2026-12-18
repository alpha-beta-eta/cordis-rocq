# @linxin666/dsh-client-ui-preset-center 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。判定与上一轮一致；上一轮把 `registry.register` 记在 `:1310`，那一行是 `declarations.declare(definition)`，真正调用注册表在 `:164`。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (1451 行)，`name = "ui-preset-center"`、`inject = ["webServer"]`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:1429-1433` ✔)；无 provide。客户端 `lib/client.js`，`inject = ["slots","locale"]` (`lib/client.js:703` ✔)，无遥测心跳。
- 一句话功能：管理 `$DSH_HOME/agent-presets/<id>` 里由 market 下载的 agent 预设：查看组合文件 (`agent.cordis.yml`，`:405` ✔)，启用时登记进宿主的 `agentPresets` 注册表，停用、卸载。预设可以列出 npm 插件、本地 `.js` 与 `!!js` 表达式 (`profileComposition`，`:947` ✔)，但本包只把它交给注册表，不改 loader 条目，只算间接编排，不记编排者。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取 `ctx.get("agentPresets")`，在请求时读 (`lib/index.js:1435`、`:1169` ✔)，注释称"opportunistically" (`:1430` ✔)。可标为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | 仅 `mountOnce` (`:85-119`，`MOUNTED` 在 `:54` ✔，微任务重放 `:112` ✔)：globalThis 跨实例名册加等待队列，旧审计第 5 类。 |
| B | L1 | ✓ | 同步登记。 |
| B | L2 | ✓ | 只依赖 `webServer`。 |
| E | R1 | △ | 每条路由各自 `ctx.effect`，外层 `try {} catch {}` 静默吞掉登记失败 (`:1441-1449` ✔)。 |
| E | R2 | △ | `POST /api/preset-center/install` 在处理器里 `declarations.declare(definition)` (`:1310` ✔)，内部 `registry.register(definition)` (`:163-166` ✔)，disposer 存在插件自己的 `PresetDeclarations` Map 里 (`:134-136` ✔)，由根 fiber 上的 `ctx.effect(() => () => declarations.release())` 统一释放 (`:1436` ✔)。是手工簿记，不是子 fiber；若 `agentPresets` 先于本插件离开，Map 里的 disposer 指向已撤销的注册表。 |
| K | R3 | △ | 路由 `/api/preset-center/*` (`:1087` ✔) 不带作者前缀，但名字具体；预设 id 撞名由注册表拒绝 (`:131` ✔)，不吞。 |
| E | R4 | △ | 有意持久：`$DSH_HOME/agent-presets/<id>` (卸载路由删除目录)。登记只在内存，宿主重启后不重放。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 路由登记失败被吞 (`:1441-1449` ✔)，登记集合取决于谁先占了路由；`mountOnce` 使是否登记取决于同名实例的激活顺序。启动时不读磁盘决定登记什么。 |
| V | C3 | ✓ | 预设登记的逆是注册表的 disposer，与状态无关。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用 `slots`、`locale`。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无。 |
| B | L1 | ✓ | 同步登记。 |
| B | L2 | ✓ | 无环。 |
| E | R1 | △ | 模块求值时往 `document.head` 插 `<style data-plugin-css=…>`，不随 fiber 删除 (`lib/client.js:12-19` ✔)。面板经 `slots.inject("dsh-workshop.panel", …)` 等 market 声明槽位后登记，返回撤销函数 (`:716-731` ✔)。 |
| E | R2 | ✓ | 无运行期效应。 |
| K | R3 | △ | 往 market 声明的 `dsh-workshop.panel` 槽登记 key `preset` (`:719-720` ✔)，依赖同族约定。 |
| E | R4 | ✓ | 无持久状态。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✓ | `slots.inject` 等槽位出现，无启动分支。 |
| V | C3 | ✓ | 槽登记，逆与状态无关。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E △ K △ T ✓ D ✗ V ✓。极大点：**不在模型内** (仅因 `mountOnce`；去掉后到 活性 + 恢复，合流卡在 C2 的吞错)。
- 客户端：M ✓ B ✓ E △ K △ T ✓ D ✓ V ✓。极大点：合流 (△ 需标注)。
- 与上一轮比：旧最高层 "宿主不在模型内 (仅因 `mountOnce`；去掉后到 2，C2 ✗ 卡在吞错)。客户端 3 (△ 需标注)"，本轮相同。

## 第一轮审计（按四档的链）：@linxin666/dsh-client-ui-preset-center 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (1451 行)，`name = "ui-preset-center"`、`inject = ["webServer"]`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:1429-1450` ✔)；无 provide。客户端 `lib/client.js`，`inject = ["slots","locale"]` (`lib/client.js:703` ✔)。
- 一句话功能：管理 `$DSH_HOME/agent-presets/<id>` 里下载的 agent 预设 (由 market 安装)：查看组合文件，启用时登记进宿主的 `agentPresets` 注册表，停用、卸载。

预设是一份 cordis 组合 (`agent.cordis.yml`，`:405` ✔)，可以列出 npm 插件、预设目录里的本地 `.js` 文件和 `!!js` 内联表达式 (`profileComposition`，`:947-973` ✔)。本包只把它登记进宿主的注册表，真正挂载由注册表负责；本包不改 loader 条目，所以只算间接编排，不记编排者。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 未注入读取 `ctx.get("agentPresets")`，在请求时读 (`:1435`、`:1169` ✔)，注释称"opportunistically"。可标为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | 仅 `mountOnce` (`:54-119`，见 [diagrams](linxin666__dsh-client-ui-diagrams.md))。 |
| 1 | L1 | ✓ | 同步登记。 |
| 1 | L2 | ✓ | 只依赖 `webServer`。 |
| 2 | R1 | △ | 每条路由各自 `ctx.effect`，外层 `try {} catch {}` 静默吞掉登记失败 (`:1441-1449` ✔)。 |
| 2 | R2 | △ | `POST /api/preset-center/install` 在处理器里 `registry.register(definition)` 登记预设 (`:1310` ✔)，disposer 存在插件自己的 `PresetDeclarations` Map 里 (`:134-187` ✔)，插件撤销时由根 fiber 上的 `ctx.effect(() => () => declarations.release())` 统一释放 (`:1436` ✔)。这是手工簿记，不是子 fiber；若 `agentPresets` 先于本插件离开，Map 里的 disposer 指向已撤销的注册表。 |
| 2 | R3 | △ | 路由 `/api/preset-center/*` (`:1087` ✔) 不带作者前缀，但名字具体；预设 id 撞名由注册表拒绝 (`shadowed`，`:131`、`:163-166` ✔)，不吞。 |
| 2 | R4 | △ | 持久状态：`$DSH_HOME/agent-presets/<id>` (卸载路由删除目录)。登记只在内存，宿主重启后不恢复 (启动时不重放)。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 路由登记失败被吞，登记集合取决于谁先占了路由；`mountOnce` 也使是否登记取决于同名实例的激活顺序。启动时不读磁盘决定登记什么 ✓。 |
| 3 | C3 | ✓ | 预设登记的逆是注册表的 disposer，与状态无关。 |
| 3 | C4 | ✓ | 无子 fiber。 |
| 3 | C5 | ✓ | 不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 只用 `slots`、`locale`。 |
| 0 | S3 | ✓ | 无。 |
| 2 | R1 | △ | 模块求值时往 `document.head` 插 `<style data-plugin-css=…>`，不随 fiber 删除 (`lib/client.js:12-19` ✔)。locale 在 effect 中，面板经 `slots.inject("dsh-workshop.panel", …)` 等 market 声明槽位后再登记 (`:716-731` ✔)。 |
| 2 | R3 | △ | 往 market 声明的 `dsh-workshop.panel` 槽登记 key `preset`，依赖同族约定。 |
| 3 | C2 | ✓ | `slots.inject` 等槽位出现，无启动分支。 |

**最高层**：宿主不在模型内 (仅因 `mountOnce`；去掉后到 2，C2 ✗ 卡在吞错)。客户端 3 (△ 需标注)。
**升级路径**：删去 `mountOnce` 与路由外的 `try/catch`；把 `agentPresets` 标为可选依赖，并让每个预设登记成为 `ctx.inject(['agentPresets'])` 下的子 fiber (`O-React`)，注册表离开时自动收回。做完可到第 3 层。客户端把样式注入放进 effect。
