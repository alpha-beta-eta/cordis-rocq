# @linxin666/dsh-pet 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源 `src/index.ts`)，`name = 'pet'`，`inject = ['webServer']` (`src/index.ts:127,130` ✔)。apply 包在 `mountOnce('@linxin666/dsh-pet', …)` 里 (`:359` ✔，`lib/index.js:7145`)。provide：`PetService extends Service`，构造时 `super(ctx, 'pet')`，即服务名 `pet` (`src/service.ts:329,390` ✔，`lib/index.js:5389`)。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale', 'connection', 'configForms', 'remote', 'sessions', 'uiWorkspace']` (`src/client/index.ts:108` ✔)。patch 插入行 `pet` (`cordis.patch.yml:9-10` ✔)，dsh-web-all 另以 `web-ui-pet` 挂同一个包。
- 一句话功能：多宠物桌宠。宿主维护宠物注册表、状态机、好感度与零食账本，监听会话事件驱动动画，提供 `pet` 服务和 `/api/pet/*`、`/pet/*` 路由；客户端每 2 s 轮询，在 `document.body` 上挂浮动宠物，并提供设置页。
- 与已审的 PC2005-cloud `dsh-pet` 0.4.9 ([dsh-pet.md](dsh-pet.md)) **不是同一个包**。登记名对照见 R3。

## 宿主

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

## 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 软读 `webUiSettings`，且最多 24 次每 250 ms **轮询**等它出现 (`src/client/index.ts:140-141,228-287` ✔)。 |
| 0 | S3 | ✗ | `globalThis[Symbol.for('dsh-pet.client-ui-teardown')]` 跨实例槽：新实例挂 UI 前先执行旧实例留下的 teardown (`src/client/ui-teardown.ts:16,29-47` ✔，调用处 `src/client/index.ts:625` ✔)，并删除页面上所有 `div[data-dsh-pet-root]` (`:626-628` ✔)。这是"新实例清理旧实例"，与 dsh-session-superagent 同类。 |
| 2 | R1 | ✗ | `defaultPetRendererRegistry.register(live2dRenderer/frames2dRenderer)` 写模块级注册表，不留 disposer (`src/client/index.ts:374-375` ✔，`src/client/renderers/registry.ts:58`)；`reportDailyHeartbeat` 在 apply 里向 `https://dsh-market.com/api/telemetry/event` 发匿名心跳 (`src/client/index.ts:362` ✔，`src/client/telemetry.ts:27` ✔)。轮询和会话订阅都在 `ctx.effect` 里 (`:458-507` ✔)。 |
| 2 | R4 | △ | 宠物容器 `div` 直接挂在 `document.body` 上，由 teardown 移除；遥测是不可撤回的外部效应。 |
| 3 | C2 | ✗ | 表单来源 (家族 binder 还是 `configForms` 回退) 取决于 `webUiSettings` 在 6 s 内是否出现，是一场计时竞赛 (`:184,267-287`)。 |

**最高层**：宿主不在模型内 (`mountOnce`)；客户端不在模型内 (globalThis teardown 槽，新实例拆旧实例的 UI)。
**升级路径**：(1) 宿主去掉 `mountOnce`，由 loader 拒绝同一个包的第二行；`settings.describe()` 扫描改为宿主直接告诉插件自己的命名空间 → 宿主可到 2。(2) 服务名、路由、命名空间改成带前缀的名字。(3) 客户端去掉 globalThis teardown 槽 (依赖 fiber 正常拆除，或由宿主保证旧实例先卸)；渲染器注册放进 `ctx.effect`；遥测移出 apply 或放进 effect 并可关闭；`webUiSettings` 改用 `ctx.inject` → 客户端可到 2 乃至 3。
