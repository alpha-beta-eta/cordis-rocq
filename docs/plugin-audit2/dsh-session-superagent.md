# dsh-session-superagent 2.0.117

上一轮审计 0.10.12。0.10.12 → 2.0.117 跨了一个大版本：`lib/index.js` 从约 3200 行涨到 7709 行，新增"模块化房间" (`lib/rooms/`，水位、投递、出件箱、执行指派、建会话等)、`hub_route`/`sat_presets` 等工具，以及 bundle patch 里的第二行 `preset-hub` (一个 agent 预设声明)。与生命周期有关的写法没有变：
- globalThis 上跨实例共享的定时器表、in-flight 集、路由表与路由代号仍在 (`lib/index.js:379-389` ✔)，新实例启动时仍先 dispose 全局表里的全部路由、清掉全部定时器 (`:4440-4448` ✔；注释承认"改成只清自己的……暂缓")。
- **新增**两个 globalThis 槽：按状态文件共享的出件箱宿主，热重载时把新 ctx 写进旧槽 (`lib/index.js:1100-1124` ✔)；自更新锁 (`lib/update.js:15,350-361` ✔)。
- **新增**运行期建会话：经 `workspaceRegistry.create`、`sessionController.create` 为分派任务建工作区与会话 (`lib/rooms/session-create.js:11-13,160-177` ✔)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。入口 `lib/index.js`，`inject = ['tools','agents','webServer']` (`lib/index.js:85` ✔)，`apply` 同步 (`:4198` ✔)，无 provide。`cordis.patch.yml` 插入 `session-superagent` 与 `preset-hub` 两行，后者是 `@deepseek-ai/dsh-agent-preset` 的配置，`disabled` 用 `!!js` 读 `profileContext` 决定 ✔。客户端 `client.js` 返回 `inject: ['slots']` (`client.js:5838` ✔)。`bin/check.mjs` 是自检 CLI。
- 一句话功能：盯 GitHub 或 Gitee 仓库，有新 issue 或 PR 时唤醒绑定的会话或分派给新会话；提供 `watch_*`、`github`、`repo_here`、`hub_route` 等工具与面板路由，能自更新。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取：`goals` (`lib/index.js:1555,5529` ✔)、`gate` (`:4433` ✔)、`sessionQuery`/`sessions` (`:1766-1767` ✔)、`profileContext` (`:6580` ✔)、建会话用的 `workspaceRegistry`/`sessionController` (`lib/rooms/session-create.js:160-176` ✔)。都有回退，是有意的可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | 跨重载的 globalThis 状态，并清理别的实例的资源：`sharedTimers`、`sharedInFlight`、`activeRoutes` 挂在 `globalThis[Symbol.for(...)]` 上 (`:379-389` ✔)；新实例启动时 dispose 旧实例的全部路由、清掉旧实例的定时器 (`:4440-4448` ✔)，即对另一个 fiber 的效应动手；路由代号 `globalThis[ROUTE_GEN_KEY]` (`:5557-5558` ✔)；出件箱宿主槽把新 ctx 写进旧实例建的对象 (`:1100-1124` ✔)。自更新调 CLI `dsh plugin --profile <p> add …` (`lib/update.js:54` ✔)，由人从面板触发，属编排 (改 profile 的 bundle，经 loader)。 |
| B | L1 | ✓ | 启动遍历状态文件里的 watcher (有限)，每个开 `setInterval`，首轮错峰 (`:4300-4330`，`:5626-5638` ✔)；轮询失败有退避；之后都在 Active 期。 |
| B | L2 | ✓ | 只 inject 宿主服务，无 provide、无 spawn。 |
| E | R1 | ✗ | 工具用 `ctx.tools.register`，由服务收集 (`:5645` 起 ✔)。路由、watcher 定时器与 5 秒扫描的 `setInterval` 都由手写的 `teardown` 收尾，`teardown` 只在 `registerRoutes` 走到尾部时登记 (`:5576-5590` ✔)；`webServer.register` 不是函数时提前 return (`:4440` ✔)，扫描句柄 (`:5623` ✔) 与随后启动的 watcher 定时器 (`:5626-5638` ✔) 就不登记。 |
| E | R2 | ✗ | 运行期 `watch_start` 与面板路由新开的 watcher 定时器存在全局 Map 里，不在子 fiber 上。唤醒会往别的会话投消息 (`:2325-2330` ✔)，分派会新建工作区与会话 (`lib/rooms/session-create.js`)，都是有意的外部效应。 |
| E | R4 | △ | 有意持久：`state.json`、`secrets.json` (`:354` ✔，Windows 上 `icacls` 改 ACL，`:2376` ✔)、各 watcher 水位、出件箱，以及仓库上的标签与评论。临时资源泄漏见 R1。`process.env.DSH_SUPERAGENT_*` 只读。 |
| K | R3 | △ | 工具名 `github`、`repo_here` 太通用 (`:6827,6858` ✔)，尚未找到实际撞名；`watch_*`、`hub_route` 与路由前缀没问题。撞名时换前缀 `/r<N>` 重放 (`:5555-5567` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动登记取决于全局注册表：旧实例的路由还在就换前缀重放并改写全局代号 (`:5555-5567` ✔)。启动哪些 watcher 由 `state.json` 决定 (固定环境)。 |
| D | C4 | ✓ | 不 spawn、不 dispose fiber。 |
| D | C5 | ✓ | 启动期不读有序分发结果。 |
| V | C3 | △ | tools 与路由按名登记；但 `teardown` 把全局 `activeRoutes.length = 0` (`:5579` ✔)，逆依赖全局状态。 |

## 结论

- 各原子最差：M ✗，B ✓，E ✗，K △，T ✓，D ✗，V △。
- 极大点：**不在模型内** (S3 ✗)。
- 与上一轮比：上一轮最高层"不在模型内"，相同。大版本没有去掉 globalThis 跨实例共享，反而多了两个槽；去掉它们使 M 成立后到活性，恢复还要先修 R1、R2。
