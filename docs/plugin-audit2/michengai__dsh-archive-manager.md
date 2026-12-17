# @michengai/dsh-archive-manager 1.4.1

上一轮审计的也是 1.4.1，本地没有更新的版本，发布包未变。本轮重新打开了全部引用行：内容与上一轮一致，只有两处行号改正 (路由注册在 `lib/index.js:94,134,174`，`apply` 在 `:220-240`；`spawn` 在 `lib/native-explorer.js:12-30`，上一轮写的 55-73 不存在)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `lib/index.js`，`inject = ["webServer", ...hostInject]`，`hostInject = ["workspaceRegistry", "sessionPersistence", "typert"]` (`lib/index.js:6` ✔，`lib/host-install.js:2` ✔)；`cordis.patch.yml` 强制启用 `ui-workspace` 并插入条目 `ui-workspace-archive-manager` ✔。不 provide (导出的 `ArchiveWorkspaceRegistry` 未用来替换官方服务)。客户端 `lib/client.js` (单行压缩 bundle)，inject = `slots, sessions, workspaces, locale, remote, typert` (`lib/client.js:27`)。
- 一句话功能：给会话侧栏加归档、恢复、收藏、永久删除、移动工作区与缓存诊断；做法是把自己的方法覆盖到官方 `workspaceRegistry` 实例上，另注册 3 条设置路由。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✗ | 宿主自己的 `ctx.get("workspaceRegistry")` (`lib/index.js:189` ✔) 已在 inject 中。问题在覆盖到 registry 上的方法：它们以 `this.ctx` 运行，即官方 workspace 插件的 ctx，在那里读 `sessions`、`sessionPersistence`、`sessionProjectionCache`、`spillStore`、`agents`、`storageDomain` (`lib/workspace.js:454,456,499,606,1073,1193` ✔)。这是借别人的上下文访问，不是读未注入服务，所以不按 △ 计。客户端另有未注入的 `remote.workspaceRegistry`、`layout`、`uiWorkspace`、`contextMenus` (`lib/client.js:27`)，都带判空，单看可记 △。 |
| M | S2 | ✓ | 不 provide。 |
| M | S3 | ✗ | (1) 猴补丁服务实例：`installArchiveWorkspace` 把 `ArchiveWorkspaceRegistry.prototype` 的方法逐个拷到官方 registry 实例上，重写 `unarchiveSession`，改写其原型上的 typert remote-methods 描述符，设置 `typertRemote` (`lib/workspace.js:1202-1277` ✔)。(2) 穿过服务代理 (`symbols.original`) 直接删 webServer 内部表 `exact`/`prefixes` 中同路径的路由，并在 server 对象上挂 `Symbol.for` 袋 (`lib/index.js:41-61,91-93` ✔)。(3) 覆盖方法里 `this.ctx.effect(() => () => domain.close())` 把效应挂到 workspace 插件的 fiber 上 (`lib/workspace.js:499-500` ✔)。客户端用 `MutationObserver` 往宿主渲染的侧栏插按钮 (`lib/client.js:25,27`)，React 挂在 `globalThis.__dshArchive*` 上不清除 (`lib/client.js:4-7` ✔)。 |
| B | L1 | ✓ | 启动同步、无循环；客户端缓存重建的重试有上界 (`lib/cache-rebuild-client.js:4`)。 |
| B | L2 | ✓ | 只 inject 宿主内置服务，无 provide、无 spawn。 |
| E | R1 | △ | 3 条 `webServer.register` 的裸 disposer 汇总成 `registerSettingsRoutes` 的返回值 (`lib/index.js:94,134,174,204-218` ✔)。但第 2、3 次 register 抛错时，外层 `try/catch` 吞掉错误、`disposeSettingsRoutes` 仍是空函数，已注册的路由泄漏 (`lib/index.js:221-227` ✔)。猴补丁有逆。 |
| E | R2 | ✗ | 收藏存储域的关闭登记在 workspace 插件的 fiber 上 (`lib/workspace.js:499-500` ✔)，本插件卸载时不关，`favoriteDomainPromise` 留在 registry 实例上。路由处理器里 `spawn(..., {detached: true})` 打开资源管理器 (`lib/native-explorer.js:12-30` ✔)，用户触发、一次性，可接受。 |
| E | R4 | △ | 有意持久：`$DSH_HOME/archive-manager/settings.json` (`lib/plugin-settings.js:12,37`)、storage domain 中的收藏、永久删除会话目录与 spill 目录 (`lib/workspace.js:990,1075` ✔)，都是用户操作。临时资源泄漏见 R1、R2 与客户端的 `globalThis.__dshArchive*`。 |
| K | R3 | ✗ | 路由带包名前缀 ✓；但 `releaseManagedRoute` 不论归属删掉同路径的已有路由 (`lib/index.js:50-61` ✔)，且覆盖的是共享的 `workspaceRegistry` 实例方法：与任何同样修补该实例的插件相遇时谁覆盖谁取决于顺序，卸载按快照恢复会冲掉后来者的修改 (`lib/workspace.js:1266-1276` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动分支依赖共享状态与先前实例：`overlay[workspaceOverlay] === true` 则跳过 (`lib/workspace.js:1236` ✔)，`raw.typertRemote` 已存在则跳过 (`:1225` ✔)，typert `register` 报 "already registered" 时吞掉并返回空逆 (`:410-414` ✔)，逆取决于谁先注册。 |
| D | C4 | ✓ | 不 spawn 子 fiber。 |
| D | C5 | ✓ | 启动期无分发；`waterfall("workspace/session-activity")` 只在运行期 (`lib/workspace.js:645` ✔)。 |
| V | C3 | ✗ | 猴补丁的逆是"恢复安装时的快照" (`lib/workspace.js:1210-1220,1266-1276` ✔)，与状态相关。 |

## 结论

- 各原子最差：M ✗，B ✓，E ✗，K ✗，T ✓，D ✗，V ✗。
- 极大点：**不在模型内** (S3 ✗)。
- 与上一轮比：上一轮最高层"不在模型内"，相同。即使去掉猴补丁使 M 成立，E、K 的 ✗ 仍挡住恢复，只到活性。
