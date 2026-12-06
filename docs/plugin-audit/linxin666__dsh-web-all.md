# @linxin666/dsh-web-all 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，而且两者兼有：**bundle**，同时是**运行期编排者**。`cordis.patch.yml` (由 `scripts/aggregate.mjs` 生成) 插入 24 行：自身一行 `web-ui-compat`，加 23 行 `web-ui-*`，每行直接以真实包名挂载一个家族插件 (`cordis.patch.yml:9-142` ✔)。其中 `web-ui-win-bash` 带 `disabled: !!js process.platform !== 'win32'` (`:92` ✔)，`web-ui-ssh` 与 `web-ui-skill-explorer` 再以覆盖行默认关闭 (`:111-114` ✔)。宿主入口 `lib/index.js` 是一个 "shell"，`inject = []` (`lib/index.js:1200` ✔)，无 provide。`package.json` 把 `./pet`、`./ssh` 等 20 个子路径导出都指向同一个 shell (`lib/shells/shell.js`)。客户端 `lib/client.js`，`inject = []` (`lib/client.js:591` ✔)。
- 一句话功能：全家桶入口。patch 把整个家族装进 web profile；shell 按行配置里的 `plugin` 字段动态 `import` 一个包并在自己下面 `ctx.plugin` 挂上 (旧版 profile 行走这条路)，同时提供 `/api/dsh-web-all/degraded` 健康路由。客户端给官方壳层 DOM 打 `data-pane`/`data-dsh-frame` 等属性，并注入响应式样式。

## 宿主 (shell)

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 无 `ctx.get`；`webServer` 经 `ctx.inject(["webServer"], …)` 子 fiber 使用 (`lib/index.js:976-1006` ✔)。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | (1) **编排**：`sync()` 读当前行配置的 `plugin` 字段，`await import(spec)` 后 `ctx.plugin(plugin, family)` 挂载 (`lib/index.js:1155-1169` ✔)；`loader/volatile-update` 时重新挂载，并先 `await previous.dispose()` 卸掉上一个 (`:1144-1150`、`:1187` ✔)。(2) `internal/status` 元层钩子，用来追踪子 fiber 的延迟失败 (`:1190` ✔)。(3) `globalThis[Symbol.for("dsh-web-all.shell-state")]` 存放跨实例共享的 degraded 账本和路由引用计数 (`:889-896` ✔)。(4) bundle patch 本身就是一次装配 24 个插件的 `O-Insert`，其中一行按 `process.platform` 求值。 |
| 1 | L1 | ✓ | apply 只排一次 `schedule()`，且串行化；没有循环。 |
| 1 | L2 | ✓ | `inject = []`；子插件由 shell 挂在自己下面，不回头等待 shell。 |
| 2 | R1 | △ | 健康路由在注入子 fiber 的 `scoped.effect` 里撤销 (`:997` ✔)，但注册放在 globalThis 引用计数下：路由由**第一个**实例的 `webServer` 注册，由**最后一个**离开的实例注销 (`:981-1004` ✔)，不归某一条 fiber。 |
| 2 | R2 | △ | 子插件挂载发生在运行期 (volatile-update)，挂成子 fiber 是对的；但换挂时由 shell 直接 dispose 旧的子 fiber。 |
| 2 | R3 | △ | 行 id 全带 `web-ui-` 前缀，路由带 `/api/dsh-web-all` 前缀 ✓。但同一批包各自另带一行独立 patch (如 dsh-agents 的 `dsh-agents`、dsh-pet 的 `pet`)；用户再单独装一次时会出现同一个包的两个实例。家族里有 5 个包靠 `mountOnce` 的 globalThis 名册去重 (见各包审计)，dsh-agents 没有。 |
| 2 | R4 | △ | degraded 账本存在 globalThis 上，跨重载保留，是有意为之的诊断状态；不写盘。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 挂载什么取决于行配置和动态 `import` 能否成功 (`:1155-1161`)；patch 行按 `process.platform` 启停；去重名册使哪一个实例真正跑起来取决于激活顺序。 |
| 3 | C4 | ✗ | `await previous.dispose?.()` 直接 dispose 自己 `ctx.plugin` 出来的子 fiber (`:1148` ✔)。 |
| 3 | C5 | ✓ | 启动期不读分发结果。 |

## 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | `inject = []`，不读服务。 |
| 0 | S3 | △ | 对别的组件的 DOM 做 shim：按 `[class*="sidebarCol"]` 等选择器给官方壳层元素写 `data-pane`、`data-dsh-frame`、`data-dsh-responsive-part`，给 `<html>` 写 `data-dsh-frame-active`，并在侧栏外点击时代点切换按钮 (`lib/client.js:451-583` ✔)。`globalThis[Symbol.for("dsh-web.body-mutation-hub")]` 是跨 bundle 共享的 `MutationObserver` 枢纽，按订阅者计数回收 (`lib/client.js:9-90` ✔)。 |
| 2 | R1 | ✓ | 全部在一个 `ctx.effect` 里，撤销时退订、删样式与启动遮罩 (`lib/client.js:596-628` ✔)。 |
| 2 | R4 | △ | 写到别的组件 DOM 上的 `data-*` 属性在撤销时不移除，只有 `<html>` 上的锁属性随框架消失而去掉。 |
| 3 | C2 | △ | shim 结果取决于官方 DOM 何时出现 (经 mutation 回调补打)，结果收敛，但不在模型之内。 |

**最高层**：不在模型内 (编排者)。shell 动态 `import` 并 `ctx.plugin` 挂别的包，换挂时直接 dispose，还用 `internal/status` 钩子和 globalThis 跨实例状态；bundle patch 一次插入 24 行。客户端单看可到 2。
**升级路径**：(1) 删去 shell 的动态挂载路径：旧 profile 行交给宿主做一次性迁移，不由插件在运行期 `ctx.plugin`。剩下的就是纯 bundle，按编排者义务 (关于自己发出的 `O-Insert`) 处理。(2) 延迟失败改为订阅宿主公开的状态事件，不用 `internal/status`。(3) 健康路由按实例注册，不放 globalThis 引用计数。(4) 家族子包的独立 patch 与聚合 patch 二选一，或由 loader 在插入时拒绝同一个包出现两次，不靠 `mountOnce`。做完 (1)-(3)，shell 本身可到第 2 层。
