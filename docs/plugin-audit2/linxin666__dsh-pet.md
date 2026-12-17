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
