# dsh-token-diet 0.1.0

上一轮审计的也是 0.1.0，本地没有更新的版本，发布包未变。引用行逐一重开核对过，判定与上一轮相同；只有 `sessionPersistence` 缺席的分支实际在 `lib/host/index-store.js:87,212` (上一轮只写 212)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js`，函数插件 `apply(ctx, config)`，`inject = []` (`lib/index.js:39` ✔)，另有静态子 fiber `ctx.inject(['connection'], …)` (`:157` ✔)；无 provide。客户端 `lib/client.js`，`inject = ['slots','locale']` (`lib/client.js:3176`)。
- 一句话功能：汇总所有会话与子智能体的 token 用量与成本 (价格取 models.dev，汇率在线取)，按会话树设预算，在 `agent/pre-step` 上拦截超预算的模型请求并挂起等待用户决定。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 未注入读取，都是有意的软依赖：`ctx.get('sessionPersistence')`、`ctx.get('agents')` (`lib/index.js:107-108` ✔，apply 时读一次)；`connection` (`lib/host/rpc.js:290,296` ✔)；`webServer` 经 `softService` (`lib/host/rpc.js:319,394` ✔)。都可声明成可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无 `internal/*`、猴补丁、改 loader。`connection` 子 fiber 回调用的是外层 ctx (`lib/index.js:150-161` ✔)，仍在本插件内部。 |
| B | L1 | ✓ | apply 同步部分只构造对象、登记监听器；初始化在 `ctx.effect` 里 fire-and-forget (`:116-126` ✔)；`resolveRoot` 的 `for(;;)` 有 visited 集合 (`lib/host/index-store.js:650-658` ✔)。 |
| B | L2 | ✓ | 顶层 inject 为空，子 fiber 只等 `connection`，无 provide。 |
| E | R1 | ✓ | 三个监听器都包在 `ctx.effect(() => ctx.on(...))` 中 (`lib/index.js:172-218` ✔)；RPC 的 disposer 由 `ctx.effect` 收尾 (`:162-168` ✔)；`installRpc` 失败返回空 disposer，无半途残留 (`lib/host/rpc.js:266-272` ✔)。 |
| E | R2 | △ | (1) `connection` 子 fiber 回调不返回 disposer：connection 离开后 `disposeChannel` 仍指向失效的句柄，也不回退到 webServer 路由 (`lib/index.js:157-161` ✔)。(2) 服务 effect 的 disposer 只置 `disposed` 标志，已开始的扫描与 fetch 不取消 (`:116-126` ✔)。(3) `liveSaveTimer` (`lib/host/index-store.js:553` ✔) 与预算挂起计时器 (`lib/host/budget.js:448` ✔，注释说"每个出口都清它"，但插件卸载不是它的出口) 卸载时不清。 |
| E | R4 | △ | 有意持久：`$DSH_HOME/token-diet/` 下的索引、价格、汇率、预算文件；网络取价与汇率。临时资源泄漏见 R2。`process.env.DSH_HOME` 只读 (`lib/index.js:53` ✔)。 |
| K | R3 | △ | 登记名带前缀：RPC 通道与 webServer 前缀路由 `/token-diet` (`lib/host/rpc.js:33` ✔)。但 `agent/pre-step` 是带 `next` 的中间件：超预算时返回 `{kind:'reject'}` 不调 `next()` (`lib/index.js:203-216` ✔)，截断后面的监听器，挂起最长 300 s；与其他 pre-step 插件相遇依赖顺序。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 启动登记什么取决于 apply 时未注入服务是否已在：`connection` 在就登记 connection RPC，否则登记 webServer 路由 (`lib/host/rpc.js:255-272` ✔)；`sessionPersistence` 在 apply 时缺席则索引永不扫描 (`lib/host/index-store.js:87,212` ✔)。依赖激活顺序。 |
| D | C4 | ✓ | 不 dispose 子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |
| V | C3 | ✓ | 所用服务操作是按名登记的监听器、路由、RPC handler，逆与状态无关。 |

## 客户端

渲染期 `ctx.get('connection')` 未注入 (`lib/client.js:124` ✔，S1 △)；5 个 slot 登记都经 `slots.inject`，id 带前缀 (`:3115-3170` ✔)；`TD.ctx = ctx` 只供本模块 (`:3098` ✔)。启动登记固定。客户端不比宿主差。

## 结论

- 各原子最差：M △，B ✓，E △，K △，T ✓，D ✗，V ✓。
- 极大点：**活性 + 恢复**。合流只卡在 D (C2)。
- 与上一轮比：上一轮最高层 2，按格的结果相同。可选依赖扩展正好表达"有 `connection` 走 RPC、否则走路由"的二选一。
