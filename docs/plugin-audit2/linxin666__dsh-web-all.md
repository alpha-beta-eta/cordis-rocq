# @linxin666/dsh-web-all 0.4.22

上一轮审计的也是 0.4.22，本地没有更新的版本，代码相同；证据行号已在本版重新打开核对，核对过的标 ✔。判定与上一轮一致；只把 L1 的说明补全 (apply 末尾 `await schedule()`，等一次动态 `import` 与挂载)，并改正"5 个包靠 `mountOnce` 去重"的数字 (见 R3)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，而且两者兼有：**bundle**，同时是**运行期编排者**。`cordis.patch.yml` (由 `scripts/aggregate.mjs` 生成) 插入 24 行：自身一行 `web-ui-compat` (`cordis.patch.yml:9-11` ✔)，加 23 行 `web-ui-*`，每行直接以真实包名挂一个家族插件 (`:9-142` ✔)。其中 `web-ui-win-bash` 带 `disabled: !!js process.platform !== 'win32'` (`:92` ✔)，`web-ui-ssh` 与 `web-ui-skill-explorer` 再以覆盖行默认关闭 (`:111-114` ✔)。宿主入口 `lib/index.js` 是一个 shell，`inject = []` (`lib/index.js:1200` ✔)，无 provide。`package.json` 把 `./pet`、`./ssh` 等 20 个子路径都指向同一个 shell `lib/shells/shell.js` (`package.json:16-36` ✔)。客户端 `lib/client.js`，`inject = []` (`lib/client.js:591` ✔)。
- 一句话功能：全家桶入口。patch 把整个家族装进 web profile；shell 按行配置里的 `plugin` 字段动态 `import` 一个包并在自己下面 `ctx.plugin` 挂上 (旧版 profile 行走这条路)，同时提供 `/api/dsh-web-all/degraded` 健康路由。客户端给官方壳层 DOM 打 `data-pane`/`data-dsh-frame` 等属性，并注入响应式样式。

## 宿主 (shell)

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 无 `ctx.get`；`webServer` 经 `ctx.inject(["webServer"], …)` 子 fiber 使用 (`lib/index.js:976-1001` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | (1) **编排**：`sync()` 读当前行配置的 `plugin` 字段 (`:1135` ✔)，`await import(spec)` 后 `ctx.plugin(plugin, family)` 挂载 (`:1155-1169` ✔)；`loader/volatile-update` 时重新同步 (`:1187-1189` ✔)，换挂前先 `await previous.dispose?.()` 卸掉上一个 (`:1144-1148` ✔)。(2) `internal/status` 元层钩子，用来追踪子 fiber 的延迟失败 (`:1190-1194` ✔)。(3) `globalThis[Symbol.for("dsh-web-all.shell-state")]` 存放跨实例共享的 degraded 账本、活动行集合与路由引用计数 (`:889-896` ✔)。(4) bundle patch 本身就是一次装配 24 个插件的 `O-Insert`，其中一行按 `process.platform` 求值 (`cordis.patch.yml:92` ✔)。 |
| B | L1 | ✓ | apply 只排一次 `schedule()` 并 `await` 它 (`lib/index.js:1195` ✔)：一次动态 `import` 加一次 `ctx.plugin`，之后的同步经 `tail` 串行化 (`:1180-1185` ✔)；没有循环。 |
| B | L2 | ✓ | `inject = []`；子插件由 shell 挂在自己下面，不回头等待 shell。 |
| E | R1 | △ | 健康路由在注入子 fiber 的 `scoped.effect` 里撤销 (`:990-999` ✔)，但注册放在 globalThis 引用计数下：路由由**第一个**实例的 `webServer` 注册，由**最后一个**离开的实例注销 (`:981-998` ✔)，不归某一条 fiber。 |
| E | R2 | △ | 子插件挂载发生在运行期 (volatile-update)，挂成子 fiber 是对的；但换挂时由 shell 直接 dispose 旧的子 fiber (`:1148` ✔)。 |
| K | R3 | △ | 行 id 全带 `web-ui-` 前缀，路由带 `/api/dsh-web-all` 前缀 ✓。但家族各包又各带一行独立 patch (如 dsh-agents 的 `dsh-agents`、dsh-pet 的 `pet`)，用户再单独装一次时同一个包有两个实例。家族里多数宿主 (task-board 系列、pet、liangshen、ssh、usage、session-archive、remote-bridge 等) 靠 `mountOnce` 的 globalThis 名册去重，dsh-agents 不带；上一轮写的"5 个包"偏少。 |
| E | R4 | △ | degraded 账本存在 globalThis 上，跨重载保留，是有意为之的诊断状态；不写盘。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 挂载什么取决于行配置和动态 `import` 能否成功 (`:1155-1161` ✔)；patch 行按 `process.platform` 启停；家族的去重名册使哪一个实例真正跑起来取决于激活顺序。 |
| V | C3 | ✓ | 自己只登记健康路由，按句柄撤销；子插件的服务不由 shell 选用。 |
| D | C4 | ✗ | `await previous.dispose?.()` 直接 dispose 自己 `ctx.plugin` 出来的子 fiber (`:1148` ✔，`dispose: fiber.dispose` 存于 `:1173` ✔)。 |
| D | C5 | ✓ | 启动期不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | `inject = []`，不读服务。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | △ | 对别的组件的 DOM 做 shim：按 `[class*="sidebarCol"]` 等选择器给官方壳层元素写 `data-pane` (`lib/client.js:98-100` ✔)、`data-dsh-frame`、`data-dsh-responsive-part` (`:455`、`:525-539` ✔)，给 `<html>` 写 `data-dsh-frame-active` (`:555-556` ✔)，并在侧栏外点击时代点切换按钮 (`:485-513` ✔)。`globalThis[Symbol.for("dsh-web.body-mutation-hub")]` 是跨 bundle 共享的 `MutationObserver` 枢纽，按订阅者计数回收 (`:9-90` ✔，最后一个订阅者离开时 `disconnect`，`:84-85` ✔)。共享而不互相清理，算作约定，记 △。 |
| B | L1 | ✓ | apply 只登记一个 effect，同步有界。 |
| B | L2 | ✓ | 无 inject/provide。 |
| E | R1 | ✓ | 全部在一个 `ctx.effect` 里，撤销时退订、删样式与启动遮罩 (`:596-628` ✔)。 |
| E | R2 | ✓ | 运行期只有 mutation 回调重打属性，订阅本身随 effect 撤销。 |
| K | R3 | ✓ | 属性名带 `data-dsh-` 前缀；hub 的键为家族共享，按计数回收。 |
| E | R4 | △ | 写到别的组件 DOM 上的 `data-*` 属性在撤销时不移除，只有 `<html>` 上的锁属性随框架消失而去掉 (`:556` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | △ | shim 结果取决于官方 DOM 何时出现 (经 mutation 回调补打)，结果收敛，但不在模型之内。 |
| V | C3 | ✓ | 不用服务。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E △ K △ T ✓ D ✗ V ✓。S3 ✗，**不在模型内 (编排者)**。
- 客户端：M △ B ✓ E △ K ✓ T ✓ D △ V ✓。到达**合流** (△ 需标注：shim 别的组件的 DOM、属性不撤销、共享 hub)。
- 按宿主打分：不在模型内 (编排者)。
- 与上一轮比：上一轮最高层"不在模型内 (编排者) …… 客户端单看可到 2"。宿主结论不变；客户端上一轮只给到 2，但它的第 3 层检查项里没有 ✗ (C2 为 △)，按格判定到合流。
