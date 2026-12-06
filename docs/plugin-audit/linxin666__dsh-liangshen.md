# @linxin666/dsh-liangshen 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源 `src/index.ts`)，`name = 'liangshen'`，`inject = ['systemPrompt']` (`src/index.ts:48,60` ✔)；无 provide；apply 包在家族的 `mountOnce` 里 (`src/index.ts:228` ✔，`lib/index.js:738`)。另随包带一个 agent 预设 `presets/liangshen/` (`agent.cordis.yml` 加 9 个 `.mjs` 预设本地插件)，由宿主插件声明给 `agentPresets` 注册表，再由宿主按会话挂载。客户端 `lib/client.js`，`inject = ['slots', 'locale', 'sessions', 'configForms', 'remote', 'remote.agentPresets']` (`src/client/index.ts:159` ✔)。patch 插入行 `liangshen`。
- 一句话功能："梁神模式" agent 预设：极简 persona、按会话声明 ptc/native 工具呈现、高扇出工具族按需分页 (`tool_activate`)、事实登记簿 `fact_register`。宿主插件在激活时把预设注册进 `agentPresets`，客户端在新会话输入栏放一个切换拉杆和一张设置卡片。

## 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | `ctx.get('agentPresets')` 软读 (`src/index.ts:232-238` ✔)；另有 `ctx.inject(['agentPresets'], …)`，只在先前缺失时补声明 (`:371-373` ✔)。 |
| 0 | S2 | ✓ | 无 provide。向 `agentPresets` 注册的预设 id 是字面量 `liangshen` (`src/core/lever.ts:17`)。 |
| 0 | S3 | ✗ | (1) `mountOnce`：`globalThis[Symbol.for('dsh-web.mounted-plugins')]` 是跨实例、跨仓库共享的名册；第二个实例的 apply 不执行而是**排队**，等第一个实例的 disposer 在微任务里替它重放 (`src/mount-once.ts:49,100-141` ✔)。别的实例的拆除触发本实例的启动，属第 5 类越界。(2) 随包预设插件 `tool-catalog.mjs` 在 `agent/created` 时对**该 agent 的 ctx** 调 `agent.ctx.tools.restrict({ deny })` (`presets/liangshen/tool-catalog.mjs:754,796,924` ✔)，与 dsh-windows-mcp、dsh-remote 同类 (第 4 类)；这部分代码由宿主的预设机制挂载，不在本插件 fiber 内。 |
| 1 | L1 | ✓ | apply 同步；声明走串行 promise 队列，每次配置变更只排一次。 |
| 1 | L2 | ✓ | 只 inject `systemPrompt`。 |
| 2 | R1 | △ | 公告段和预设声明都在一个 `ctx.effect` 里起，撤销时先 `await queue` 再释放声明 (`src/index.ts:375-387` ✔)。但预设注册是 `await registry.register(...)` 之后才把 `release` 存进闭包 (`:293-319` ✔)，登记推迟到 apply 之后。 |
| 2 | R2 | △ | volatile-update 时 `rearm()` 重建公告段和预设声明 (`:330-344` ✔)，挂在根 fiber 上。 |
| 2 | R3 | △ | 段名 `plugin:dsh-liangshen` (`:336`) 带前缀。预设插件里的工具名 `tool_activate`、`fact_register` (`presets/liangshen/tool-activate.mjs:131`、`fact-ledger.mjs:49`) 不带前缀。默认分页规则按名字模式 `ssh_*`、`ui_*`、`squad*`、`task_board_*` 匹配别的插件的工具 (`package.json` description)，与家族其他包按名字隐式耦合。 |
| 2 | R4 | ✓ | 预设直接注册进内存注册表，不写预设目录。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 是否声明预设，取决于 effect 运行时 `agentPresets` 在不在 (`registryMissing` 分支，`:303-307` ✔)；它先到会声明，晚到靠 inject 回调补声明，中途离开时则不撤销 (`release` 仍指向旧注册表)。另外由 `mountOnce` 决定哪个实例真正跑起来，依赖激活顺序。 |
| 3 | C3 | △ | 预设声明按配置值重建，"先撤后注册"，终态只取决于配置值。 |
| 3 | C4/C5 | ✓ | 无子 fiber，不读分发结果。 |

## 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 软读 `webUiSettings` (`src/client/index.ts:101` ✔)。 |
| 0 | S3 | ✓ | 拉杆经 `slots.inject('conversation.input.right', …)` 注册 (`:216-231` ✔)，无补丁。 |
| 2 | R2 | △ | 设置卡片经 `installPluginCard` 在两个座位之间迁移 (与 dsh-agents 同一份共享代码)。 |
| 3 | C2 | ✗ | 表单绑定在 apply 时按 `webUiSettings` 是否已在决定 (`:100-109,201` ✔)。 |

**最高层**：宿主不在模型内 (`mountOnce` 的 globalThis 跨实例名册加排队重放；随包预设对 agent ctx 做 `tools.restrict`)；客户端 2。
**升级路径**：(1) 去掉 `mountOnce`，"同一个包只挂一次"交给 loader 在插入时拒绝，那样 S3 只剩预设插件那一项。(2) 预设插件的分页改用宿主为预设提供的按作用域限制入口，或把它标注为"由宿主挂载的预设层"，另行审计。(3) 预设注册放进 `ctx.inject(['agentPresets'], …)` 子 fiber，让注册表离开时自动撤销 → C2 ✓。做完 (1) 与 (3)，宿主可到 2，C2 修好后可到 3。
