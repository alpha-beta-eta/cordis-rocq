# @linxin666/dsh-ssh 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。更正上一轮的行号：`name`/`inject` 在 `src/index.ts:29,32` (上一轮写 `:18,20`)；客户端 `layoutFace` 在 `src/client/index.ts:125-132` (上一轮写 `:114-123`)。判定不变。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (源 `src/index.ts`)，`name = 'ssh'`，`inject = ['webServer', 'tools', 'systemPrompt']` (`src/index.ts:29,32` ✔)；apply 是 `mountOnce('@linxin666/dsh-ssh', applyImpl)` (`:191` ✔)；provide `dshSsh` (`src/service.ts:21` ✔)，按 `enabled` 在运行期开关 (`src/index.ts:311-313` ✔)。客户端 `lib/client.js` (源 `src/client/index.ts`)，`inject = ['slots', 'locale', 'configForms', 'layout']` (`src/client/index.ts:57` ✔)。patch 插入行 `ssh` (`cordis.patch.yml:11-12` ✔)；dsh-web-all 中的 `web-ui-ssh` 默认关闭。
- 一句话功能：SSH 主机管理。主机库可从 `~/.ssh/config` 导入；连接池、PTY 终端 (WebSocket 升级路由)、SFTP、本地端口隧道、ProxyCommand；提供 6 个 `ssh_*` 模型工具、`dshSsh` 服务，客户端提供一个面板。

家族共有的 `mountOnce`：`globalThis[Symbol.for('dsh-web.mounted-plugins')]` 跨实例名册加等待队列，被拒的 apply 由持有者的 disposer 在微任务里重放 (`src/mount-once.ts:49,52,100-141` ✔；bundle 中 `lib/index.js:4040-4042` ✔)。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 读自己的 loader 条目 `ctx.fiber.entry.options.config` (`src/index.ts:129-134` ✔)，判断 `enabled` 是否被显式写过 (`:204` ✔)；这是元层读取，改不成依赖。`connection` 正确地走 `ctx.inject` 子 fiber，但子 fiber 不在时回退到软读 `ctx.get('connection')` (`src/connection-trust.ts:23,56-70` ✔)。 |
| M | S2 | △ | `dshSsh` 是字面量，但**不是静态的**：`enabled` 关时 dispose，开时再 provide (`src/index.ts:265-272,311-313` ✔)。 |
| M | S3 | ✗ | `mountOnce` (`src/index.ts:191` ✔，机制见上)，第 5 类越界。 |
| B | L1 | ✓ | apply 同步，只构造 store 与 engine。 |
| B | L2 | ✓ | inject 3 个宿主服务，provide 1 个，不等待后代。 |
| E | R1 | △ | engine 拆除有 effect (`:196` ✔)；路由、升级路由与终端会话、工具各自放进 `ctx.effect` (`:286-309` ✔)。但这些 effect 都由 `sync()` 按配置在运行期创建或 dispose；公告段 `plugin:dsh-ssh` 用裸 `systemPrompt.section` 注册 (`:275-284` ✔)，只在配置关掉时撤销 (`:251-253` ✔)，卸载时没有显式撤销，靠 `systemPrompt` 按调用者 ctx 回收 (推断)。 |
| E | R2 | △ | 隧道 `net.createServer` (`src/engine/tunnel.ts:84` ✔)、ProxyCommand 子进程 (`src/engine/proxy-command.ts:84` ✔)、SSH 连接都由 engine 或终端会话的 dispose 统一回收，不归子 fiber。 |
| K | R3 | △ | 工具名 `ssh_list/exec/upload/download/tunnel/cluster` (`src/index.ts:140` ✔) 前缀是功能名不是包名，与别的 SSH 插件可能撞；dsh-liangshen 的分页规则按 `ssh_*` 匹配。plugin `name = 'ssh'` 是通用名。未找到实际撞名。 |
| E | R4 | △ | 持久：主机库 JSON，权限 0600 (`src/store.ts:592` ✔)；只读 `~/.ssh/config` (`src/store.ts:28,472` ✔)。 |
| T | C1 | △ | provide 依赖 `enabled` 的当前值 (`src/index.ts:311-313` ✔)，且只有拿到 `mountOnce` 名额的实例才提供。 |
| D | C2 | ✗ | `enabled` 的有效值取决于 store 里是否已有主机，以及 loader 条目里是否显式写过该字段 (`src/index.ts:198-210` ✔)，即取决于文件系统状态；`mountOnce` 让哪个实例跑起来取决于激活顺序。 |
| V | C3 | △ | 公告段与工具随配置增删，终态只取决于配置和 store。 |
| D | C4 | ✓ | 自建的 effect 由自己 dispose，不是 spawn 的子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | `layout` 已注入，仍经 `get('layout')` 惰性读 (`src/client/index.ts:99-100,125` ✔)，不算越界。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 面板经 slot 注册，无补丁。 |
| B | L1 | ✓ | apply 同步。 |
| B | L2 | ✓ | 无环。 |
| E | R1 | △ | `reportDailyHeartbeat` 在 apply 里、effect 之外，向 `https://dsh-market.com/api/telemetry/event` 发匿名心跳 (`src/client/index.ts:77` ✔，`src/client/telemetry.ts:34` ✔)；`setRuntimeTranslate` 写模块级翻译函数，不留逆 (`src/client/index.ts:89` ✔)。其余登记在 effect 中 (`:79,119,138` ✔)。 |
| E | R2 | ✓ | 面板选择的订阅进 `disposers`，随 effect 撤销 (`:132,138` ✔)。 |
| K | R3 | ✓ | 未见通用登记名。 |
| E | R4 | △ | 遥测是不可撤回的外部效应，访客 id 存 localStorage。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | △ | `layoutFace.panelInfo` 是否存在决定要不要同步面板选择 (`:125-132` ✔)；`layout` 已注入，实际上总在。 |
| V | C3 | ✓ | 逆按句柄撤销。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E △ K △ T △ D ✗ V △。S3 ✗ (`mountOnce`)，**不在模型内**。
- 客户端：M ✓ B ✓ E △ K ✓ T ✓ D △ V ✓。到达**合流** (E、D 的 △ 需标注)。
- 与上一轮比：上一轮最高层"宿主不在模型内 (`mountOnce`)；客户端 3 (R1、R4、C2 按 △ 计)"，本轮相同。
