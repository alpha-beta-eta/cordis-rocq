# @linxin666/dsh-pet 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。与上一轮的分歧：客户端 R1 从 ✗ 改为 △ (渲染器注册写的是本包自己的模块级表，幂等，别的组件看不到)；客户端轮询 effect 的行号更正为 `:465-507`。不影响结论。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源 `src/index.ts`)，`name = 'pet'`，`inject = ['webServer']` (`src/index.ts:127,130` ✔)；apply 是 `mountOnce('@linxin666/dsh-pet', applyImpl)` (`src/index.ts:359` ✔)。provide：`PetService extends Service`，`super(ctx, 'pet')` (`src/service.ts:329,390` ✔)，即服务名 `pet`。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale', 'connection', 'configForms', 'remote', 'sessions', 'uiWorkspace']` (`src/client/index.ts:108` ✔)。patch 插入行 `pet` (`cordis.patch.yml:9-10` ✔)，dsh-web-all 另以 `web-ui-pet` 挂同一个包。与 PC2005-cloud 的 `dsh-pet` 不是同一个包。
- 一句话功能：多宠物桌宠。宿主维护宠物注册表、状态机、好感度与零食账本，监听会话事件驱动动画，提供 `pet` 服务和 `/api/pet/*`、`/pet/*` 路由；客户端每 2 s 轮询 (`src/client/index.ts:102,480`)，在 `document.body` 上挂浮动宠物，并提供设置页。

家族共有的 `mountOnce`：`globalThis[Symbol.for('dsh-web.mounted-plugins')]` 是跨实例、跨仓库的已挂载包名集合，另有 `…waiters` 等待队列 (`src/mount-once.ts:49,52` ✔)；第二个实例的 apply 不执行而是排队，持有者撤销时在微任务里替它重放 (`src/mount-once.ts:100-141` ✔)。下文记作"`mountOnce`"。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | `ctx.get('settings', false)` 后调 `settings.describe()` 读**所有行**的设置描述找自己的行 (`src/index.ts:343-356` ✔)；`settings.update` 同样软读 (`src/service.ts:1033` ✔)；`ctx.get('remoteWebUiPairing', false)` (`src/pair-access.ts:57` ✔)。 |
| M | S2 | △ | 服务名 `pet` 是裸通用名，清单无 provide 元数据，只能从 `super(ctx, 'pet')` 推出 (`src/service.ts:390` ✔)。 |
| M | S3 | ✗ | `mountOnce` (`src/index.ts:359` ✔，机制见上)，别的实例的拆除触发本实例的启动，第 5 类越界。另外 `settings.configure({ auto: false }, ctx.fiber)` 把自己的 fiber 交给别的服务 (`src/index.ts:436` ✔)。 |
| B | L1 | ✓ | apply 同步：加载注册表与持久文件，有界。 |
| B | L2 | ✓ | 只 inject `webServer`；`settings` 走 `ctx.inject` 子 fiber (`src/index.ts:430-441` ✔)。 |
| E | R1 | △ | 路由在 `ctx.effect` 里注册，但这个 effect 由 `syncRoutes` 按 `enabled` 在运行期开关 (`src/index.ts:400-414` ✔)；会话监听在 `PetService.syncActivity` 里注册，开关时手工 dispose (`src/service.ts:633-701` ✔)。 |
| E | R2 | △ | `loader/volatile-update` 时同步路由与监听 (`src/index.ts:420-429` ✔)，挂在根 fiber 上，不建子 fiber。 |
| K | R3 | △ | 路由 `/api/pet`、`/pet` (`src/routes.ts:29,32` ✔)、服务名 `pet`、设置命名空间 `pet` (`src/service.ts:164` ✔)、plugin `name` `pet` 全是通用名。与 PC2005-cloud dsh-pet 逐项对照未撞 (见上一轮证据)，本轮未发现实际撞名。 |
| E | R4 | △ | 持久：`$DSH_HOME` 下的 pet 目录；还读用户的 `~/.codex/pets` (`src/registry.ts:84` ✔)；`setPetId` 等写持久账本 (`src/service.ts:616-624` ✔)。 |
| T | C1 | △ | 服务随构造无条件提供，但只有拿到 `mountOnce` 名额的实例才会构造。 |
| D | C2 | ✗ | 哪个实例生效取决于激活顺序 (`mountOnce`)；设置值由 `settings.describe()` 按行 id `web-ui-pet`/`ui-pet`/`pet` 依次查找 (`src/index.ts:317,348-351` ✔)，结果取决于当时装了哪些行。 |
| V | C3 | △ | 路由与监听按句柄撤销；但账本写入 (`src/service.ts:616-624` ✔) 撤销时不恢复，属外部状态。 |
| D | C4 | ✓ | 无 spawn 的子 fiber；路由 effect 由自己创建、自己 dispose。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 软读 `webUiSettings` (`src/client/index.ts:232` ✔)，且最多 24 次、每 250 ms **轮询**等它出现 (`src/client/index.ts:140-141,267-287` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | `globalThis[Symbol.for('dsh-pet.client-ui-teardown')]` 跨实例槽 (`src/client/ui-teardown.ts:16,29-47` ✔)：新实例挂 UI 前先执行旧实例留下的 teardown (`src/client/index.ts:625` ✔)，并删除页面上所有 `div[data-dsh-pet-root]` (`:626-628` ✔)。"新实例清理旧实例"，第 5 类越界。 |
| B | L1 | ✓ | apply 同步；轮询在 effect 内。 |
| B | L2 | ✓ | 无 provide，无环。 |
| E | R1 | △ | `reportDailyHeartbeat` 在 apply 里、effect 之外，向 `https://dsh-market.com/api/telemetry/event` 发匿名心跳 (`src/client/index.ts:362` ✔，`src/client/telemetry.ts:27` ✔)。`defaultPetRendererRegistry.register(...)` 写模块级表，不留 disposer (`src/client/index.ts:374-375` ✔，`src/client/renderers/registry.ts:58` ✔)；上一轮记 ✗，本轮记 △：这张表是本包私有的模块状态，按 id 幂等，别的组件看不到。轮询和会话订阅都在 `ctx.effect` 里 (`:465-507` ✔)。 |
| E | R2 | ✓ | 轮询计时器与会话订阅随 effect 撤销。 |
| K | R3 | △ | 页面全局的 `div[data-dsh-pet-root]` 由各实例共享一个选择器 (见 S3)。 |
| E | R4 | △ | 宠物容器 `div` 直接挂在 `document.body` 上，由 teardown 移除；遥测是不可撤回的外部效应。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 表单来源 (家族 binder 还是 `configForms` 回退) 取决于 `webUiSettings` 在 6 s 内是否出现，是一场计时竞赛 (`src/client/index.ts:184,267-287` ✔)。 |
| V | C3 | ✓ | 逆按句柄撤销。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E △ K △ T △ D ✗ V △。S3 ✗ (`mountOnce`)，**不在模型内**，一个点也不到达。
- 客户端：M ✗ B ✓ E △ K △ T ✓ D ✗ V ✓。S3 ✗ (globalThis teardown 槽)，**不在模型内**。
- 与上一轮比：上一轮最高层"宿主不在模型内 (`mountOnce`)；客户端不在模型内 (globalThis teardown 槽，新实例拆旧实例的 UI)"，本轮相同。去掉 `mountOnce` 后宿主到达活性 + 恢复，C2 仍卡合流。

## 第一轮审计（按四档的链）：@linxin666/dsh-pet 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源 `src/index.ts`)，`name = 'pet'`，`inject = ['webServer']` (`src/index.ts:127,130` ✔)。apply 包在 `mountOnce('@linxin666/dsh-pet', …)` 里 (`:359` ✔，`lib/index.js:7145`)。provide：`PetService extends Service`，构造时 `super(ctx, 'pet')`，即服务名 `pet` (`src/service.ts:329,390` ✔，`lib/index.js:5389`)。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale', 'connection', 'configForms', 'remote', 'sessions', 'uiWorkspace']` (`src/client/index.ts:108` ✔)。patch 插入行 `pet` (`cordis.patch.yml:9-10` ✔)，dsh-web-all 另以 `web-ui-pet` 挂同一个包。
- 一句话功能：多宠物桌宠。宿主维护宠物注册表、状态机、好感度与零食账本，监听会话事件驱动动画，提供 `pet` 服务和 `/api/pet/*`、`/pet/*` 路由；客户端每 2 s 轮询，在 `document.body` 上挂浮动宠物，并提供设置页。
- 与已审的 PC2005-cloud `dsh-pet` 0.4.9 ([dsh-pet.md](dsh-pet.md)) **不是同一个包**。登记名对照见 R3。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | `ctx.get('settings', false)`，并调 `settings.describe()` 读**所有行**的设置描述来找自己的行 (`src/index.ts:343-356` ✔)；`settings.update` (`src/service.ts:1033`)；`ctx.get('remoteWebUiPairing', false)` (`src/pair-access.ts:57`)。 |
| 0 | S2 | △ | 服务名 `pet` 是裸通用名，清单无 provide 元数据，只能从 `super(ctx, 'pet')` 推出。 |
| 0 | S3 | ✗ | `mountOnce`：globalThis 名册 `dsh-web.mounted-plugins` 加等待队列 `…waiters`；被拒的实例由持有者的 disposer 在微任务里重放 (`src/mount-once.ts:49-52,100-141` ✔)，第 5 类越界。另外 `settings.configure({ auto: false }, ctx.fiber)` 把自己的 fiber 交给别的服务 (`src/index.ts:436` ✔)。 |
| 1 | L1 | ✓ | apply 同步：加载注册表与持久文件，有界。 |
| 1 | L2 | ✓ | 只 inject `webServer`；`settings` 走 `ctx.inject` 子 fiber (`:430-441` ✔)。 |
| 2 | R1 | △ | 路由在 `ctx.effect` 里注册，但这个 effect 由 `syncRoutes` 按 `enabled` 在运行期开关 (`:400-414` ✔)；会话监听在 `PetService` 构造函数里经 `this.ctx.on` 注册，开关时手工 dispose (`src/service.ts:633-701` ✔)。 |
| 2 | R2 | △ | volatile-update 时同步路由与监听 (`src/index.ts:420-429` ✔)，挂在根 fiber 上。 |
| 2 | R3 | △ | 路由 `/api/pet`、`/pet` (`src/routes.ts:29,32`)，服务名 `pet`，设置命名空间 `pet` (`src/service.ts:164`)，plugin `name` `pet`，全是通用名。**与 PC2005-cloud dsh-pet 对照**：行 id `pet`/`web-ui-pet` 对 `dsh-pet`，不撞；服务 `pet` 对 `petApi7340`，不撞；路由 `/api/pet`、`/pet` 对 `/dsh-pet-7340`，不撞；locale 命名空间 `pet` 对 `pet.config`/`pet.chat`，字面不同；PC2005 的命令 `/pet`、`/chat`、`/balance` 本包没有。**唯一相同的是 plugin `name = 'pet'`** (本包 `src/index.ts:127`，PC2005 `src/host/index.ts:37` ✔)，它只用于日志和显示，不是注册表键。两者可以同时装，只是界面上会有两只宠物。 |
| 2 | R4 | △ | 持久：`$DSH_HOME` 下的 pet 目录 (`persist.ts`)；还读用户的 `~/.codex/pets` (`src/registry.ts:84`)。 |
| 3 | C1 | △ | 服务随构造无条件提供，但只有拿到 `mountOnce` 名额的实例才会构造。 |
| 3 | C2 | ✗ | 哪个实例生效取决于激活顺序 (`mountOnce`)；设置值由 `settings.describe()` 按行 id `web-ui-pet`/`ui-pet`/`pet` 依次查找 (`src/index.ts:317,348-351`)，结果取决于当时装了哪些行。 |
| 3 | C3 | △ | 路由与监听按句柄撤销；`setPetId` 等写持久账本 (`src/service.ts:616-624`)，属于外部状态。 |
| 3 | C4/C5 | ✓ | 无子 fiber，不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 软读 `webUiSettings`，且最多 24 次每 250 ms **轮询**等它出现 (`src/client/index.ts:140-141,228-287` ✔)。 |
| 0 | S3 | ✗ | `globalThis[Symbol.for('dsh-pet.client-ui-teardown')]` 跨实例槽：新实例挂 UI 前先执行旧实例留下的 teardown (`src/client/ui-teardown.ts:16,29-47` ✔，调用处 `src/client/index.ts:625` ✔)，并删除页面上所有 `div[data-dsh-pet-root]` (`:626-628` ✔)。这是"新实例清理旧实例"，与 dsh-session-superagent 同类。 |
| 2 | R1 | ✗ | `defaultPetRendererRegistry.register(live2dRenderer/frames2dRenderer)` 写模块级注册表，不留 disposer (`src/client/index.ts:374-375` ✔，`src/client/renderers/registry.ts:58`)；`reportDailyHeartbeat` 在 apply 里向 `https://dsh-market.com/api/telemetry/event` 发匿名心跳 (`src/client/index.ts:362` ✔，`src/client/telemetry.ts:27` ✔)。轮询和会话订阅都在 `ctx.effect` 里 (`:458-507` ✔)。 |
| 2 | R4 | △ | 宠物容器 `div` 直接挂在 `document.body` 上，由 teardown 移除；遥测是不可撤回的外部效应。 |
| 3 | C2 | ✗ | 表单来源 (家族 binder 还是 `configForms` 回退) 取决于 `webUiSettings` 在 6 s 内是否出现，是一场计时竞赛 (`:184,267-287`)。 |

**最高层**：宿主不在模型内 (`mountOnce`)；客户端不在模型内 (globalThis teardown 槽，新实例拆旧实例的 UI)。
**升级路径**：(1) 宿主去掉 `mountOnce`，由 loader 拒绝同一个包的第二行；`settings.describe()` 扫描改为宿主直接告诉插件自己的命名空间 → 宿主可到 2。(2) 服务名、路由、命名空间改成带前缀的名字。(3) 客户端去掉 globalThis teardown 槽 (依赖 fiber 正常拆除，或由宿主保证旧实例先卸)；渲染器注册放进 `ctx.effect`；遥测移出 apply 或放进 effect 并可关闭；`webUiSettings` 改用 `ctx.inject` → 客户端可到 2 乃至 3。
