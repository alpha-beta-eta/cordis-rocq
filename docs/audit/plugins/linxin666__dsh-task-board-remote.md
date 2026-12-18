# @linxin666/dsh-task-board-remote 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。判定与上一轮一致。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。只有宿主半侧 `lib/index.js` (源码 `src/index.ts` 随包)，`name = "dsh-task-board-remote"`，**不导出 inject** (`src/index.ts:16-19,30` ✔)；两个 `ctx.inject` 子 fiber：`["remoteBridge"]` 与 `["remoteBridge", "taskBoard"]` (`src/index.ts:48,60` ✔，`lib/index.js:413,425` ✔)。无 provide，无客户端。`taskBoard` 由 @linxin666/dsh-client-ui-task-board 宿主半侧 provide，`remoteBridge` 由 @linxin666/dsh-remote-bridge 提供 (`src/core/seam.ts:13,16` ✔)。不用 `mountOnce`。
- 一句话功能：把任务看板宿主的能力面 (`snapshot`/`apply`/`subscribe`/模型目录) 挂到 remote bridge 的扩展接缝上，让配对手机读写同一账本，并按波合并推送 `board.changed`。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 方法表经 `board = () => boardFaceOf(ctx)` 在**根 ctx** 上按次读 `taskBoard` (`src/index.ts:41` ✔，`src/core/seam.ts:116-124,131` ✔)，而方法表只登记在 `["remoteBridge"]` 子 fiber 里；对这条登记 `taskBoard` 是未注入读取，标成可选依赖即可。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无元层钩子、无猴补丁、无 `globalThis`；只经 `remoteBridge.registerMethods`/`broadcast` 与 `taskBoard.subscribe` 交互。 |
| B | L1 | ✓ | `apply` 同步，只建两个注入回调。 |
| B | L2 | ✓ | 无 provide，两个依赖都由别的插件提供，无环。 |
| E | R1 | ✓ | 方法表登记与变更订阅都在 `scope.effect` 内，返回的 disposer 即逆 (`src/index.ts:49-55,61-74` ✔)。 |
| E | R2 | ✓ | 运行期只有微任务合并 (`src/core/changes.ts:45` ✔)，随 `feed.dispose()` 失效；幂等重放表是闭包内有界 Map (`src/core/methods.ts:281` ✔，上限 128，`src/protocol.ts:77` ✔)。 |
| K | R3 | △ | 在 bridge 上登记的能力名 `board.v1`、方法名 `board.snapshot`/`board.options`/`board.apply`、主题 `board.changed` (`src/protocol.ts:14-24` ✔) 不带插件前缀；另一个看板类插件接同一接缝即会相撞，撞名时的行为由 remote-bridge 决定。 |
| E | R4 | ✓ | 无持久状态、无进程级改动。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✓ | 两个子 fiber 的登记集合固定；`seat === undefined` 只在服务形状不符时为空 (`src/index.ts:51,64` ✔)，与调度无关。`taskBoard` 是否在场只影响每次调用的答复，不改登记。 |
| V | C3 | ✓ | 逆是 `registerMethods`/`subscribe` 返回的 disposer，与状态无关。 |
| D | C4 | ✓ | 不直接 dispose 子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M △ B ✓ E ✓ K △ T ✓ D ✓ V ✓，到达**合流** (△ 需标注：S1 根 ctx 上读 `taskBoard`，R3 通用的 `board.*` 名字)。
- 与旧审计比：旧最高层"3 (S1、R3 为 △)"；本轮相同。

## 第一轮审计（按四档的链）：@linxin666/dsh-task-board-remote 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。只有宿主半侧 `lib/index.js` (源码 `src/index.ts` 随包发布)，`name = "dsh-task-board-remote"`，**不导出 inject** (`src/index.ts:16-19,30` ✔)；两个 `ctx.inject` 子 fiber：`["remoteBridge"]` 与 `["remoteBridge", "taskBoard"]` (`src/index.ts:48,60` ✔，`lib/index.js:413,425` ✔)。无 provide，无客户端。`taskBoard` 由 @linxin666/dsh-client-ui-task-board 宿主半侧 provide，`remoteBridge` 由 @linxin666/dsh-remote-bridge 提供 (`src/core/seam.ts:13,16` ✔)。
- 一句话功能：把任务看板宿主的能力面 (`snapshot`/`apply`/`subscribe`/`modelCatalogOptions`) 挂到 remote bridge 的扩展接缝上，让配对手机读写同一账本，并按波合并推送 `board.changed`。

宿主端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 方法表经 `board = () => boardFaceOf(ctx)` 在**根 ctx** 上按次 `ctx.get('taskBoard')` (`src/index.ts:41` ✔，`src/core/seam.ts:116-124,131` ✔)，而方法表只登记在 `remoteBridge` 子 fiber 里；`taskBoard` 对这条登记是未注入读取，标成可选依赖即可。两个子 fiber 内的 `scope.get` 都是已注入服务。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✓ | 无元层钩子、无猴补丁、无 `globalThis`；只经 `remoteBridge.registerMethods`/`broadcast` 与 `taskBoard.subscribe` 这两个服务接口交互。 |
| 1 | L1 | ✓ | `apply` 同步、只建两个注入回调。 |
| 1 | L2 | ✓ | 无 provide，两个依赖都由别的插件提供，无环。 |
| 2 | R1 | ✓ | 方法表登记与变更订阅都在 `scope.effect` 内，返回的 disposer 即逆 (`src/index.ts:49-55,61-74` ✔)。 |
| 2 | R2 | ✓ | 运行期只有微任务合并 (`src/core/changes.ts:45` ✔)，随 `feed.dispose()` 失效；`board.apply` 的幂等重放表是闭包内有界 Map (`src/core/methods.ts:281`，上限 128，`src/protocol.ts:77` ✔)，不涉外部资源。 |
| 2 | R3 | △ | 在 bridge 上登记的能力名 `board.v1`、方法名 `board.snapshot`/`board.options`/`board.apply`、主题 `board.changed` (`src/protocol.ts:14-24` ✔) 不带插件前缀，"board" 是通用词，另一个看板类插件接同一接缝即会相撞；撞名时的行为由 remote-bridge 决定。 |
| 2 | R4 | ✓ | 无持久状态、无进程级改动。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✓ | 两个子 fiber 的登记集合固定；`seat === undefined` 只在服务接口形状不符时为空 (`src/index.ts:51,64` ✔)，与调度无关。`taskBoard` 是否在场只影响运行期每次调用的答复 (`board-unavailable`)，不改登记。 |
| 3 | C3 | ✓ | 逆是 `registerMethods`/`subscribe` 返回的 disposer，与状态无关。 |
| 3 | C4 | ✓ | 不直接 dispose 子 fiber。 |
| 3 | C5 | ✓ | 不读分发结果。 |

**最高层**：3 (S1、R3 为 △)。
**升级路径**：把方法表也放进 `["remoteBridge", "taskBoard"]` 子 fiber，或把 `taskBoard` 标为可选依赖 → S1 ✓；能力名与方法名加包前缀 (例如 `task-board.v1`) → R3 ✓。
