# Cordis 插件生命周期 issue 报告

2026-12-04

## 概览

2026-11-26 至 11-28，我们一共给 9 个 dsh 插件各提了 1 个 issue。到 2026-12-04，8 个已经修好并关闭，只有 DeepSeek-Balance-Whale-Widget 那一个还开着，没有回复。这些问题都是 checker 在真实宿主 (dsh 0.2.2-rc.5) 上复现的生命周期泄漏：插件停用或服务重启后，路由、监听器或 fiber 没有撤销干净。

| # | issue | 问题 | 状态 | 怎么修的 | 修复版本 |
| --- | --- | --- | --- | --- | --- |
| 1 | [dsh-windows-mcp#19](https://github.com/helloHub1212/dsh-windows-mcp/issues/19) | 停用后 6 条路由不撤销，再启用全部撞名 | 已关闭 (11-26) | 每条路由经 `scoped.effect` 登记 | 0.2.13 |
| 2 | [dsh-prime-memory#51](https://github.com/drscrewdriver/dsh-prime-memory/issues/51) | 每次 apply 多一个 `beforeExit` 监听器和 500ms 计时器 | 已关闭 (12-02) | `withFileLog` 返回 `close()`，在 apply 里登记 | 0.29.5 |
| 3 | [dsh-market#1309](https://github.com/dsh-market/dsh-market/issues/1309) | 批量登记路由中途失败，前面的路由泄漏 | 已关闭 (11-26) | PR #1311：失败时撤销已登记的路由 | 1.85.0 |
| 4 | [dsh-remote#227](https://github.com/flymysql/dsh-remote/issues/227) | 同上 | 已关闭 (11-27) | PR #232：逐条 try/catch，一个 effect 收全部已登记的 | 合并后的版本 (现在最新是 1.6.7) |
| 5 | [Whale-Widget#358](https://github.com/MeteorNOX/DeepSeek-Balance-Whale-Widget/issues/358) | 同上 | **开着，无回复** | 未修；仓库自 2026-10-11 没有新提交 | — |
| 7 | [dsh-connect-workbuddy#323](https://github.com/dingminhua/dsh-connect-workbuddy/issues/323) | 同上 | 已关闭 (11-27) | 每条路由经 `ctx.effect` 登记 | 5.32.0 |
| 8 | [dsh-image-gen#169](https://github.com/shanliuling/dsh-image-gen/issues/169) | `systemPrompt` 回调里的嵌套 inject 用了外层 `ctx` | 已关闭 (11-29) | PR #178：改用 `promptCtx` | main (现在最新 tag 是 v0.12.5) |
| 9 | [dsh-mobile-plugin#47](https://github.com/WNLUO/dsh-mobile-plugin/issues/47) | 停用后 286 条路由和 2 条升级路由仍由旧实例应答 | 已关闭 (11-28) | 卸载时撤掉全部分派器、清空分发表 | 0.5.135 |
| 10 | [dsh-free-search#173](https://github.com/DDDMUC/dsh-free-search/issues/173) | 服务重启后插件只剩空壳，另有两个问题 | 已关闭 (11-28) | 三处问题各自修了 | 未核对 |

编号沿用 [ISSUES-DRAFT.md](ISSUES-DRAFT.md) 里的编号。6 号没有提，所以编号从 5 跳到 7。

## 第一批 (2026-11-26 提交)

这一批 7 个 issue 里，6 个已经修好，作者给出的修法基本就是我们建议的写法。共同的根源是：dsh 的 `webServer.register` 返回一个裸 disposer，不归调用它的 fiber 管，撞名时还会抛错。插件要是把返回值丢掉，或者等登记完一整批再统一撤销，就会留下残余。

### 1. dsh-windows-mcp#19：停用后 6 条路由不撤销

- **问题**：插件 fiber 已经是 DISPOSED，`/dsh-windows-mcp/state` 等 6 条路由却仍由旧实例应答 (HTTP 200)。再启用时，新实例的 6 次 `register` 全部撞名，被 `catch` 吞成一条警告。这种状态一直持续到宿主重启。
- **原因**：`lib/index.js:1691-1696` 把 `register` 的返回值丢掉了。
- **修复**：作者 11-26 确认是 bug，在提交 `a9435c7` 里加了一个 `registerRoute` 辅助函数，每条路由都经 `scoped.effect(...)` 登记；没有 `effect` 时 (测试桩) 才退回直接注册。补了回归测试，模拟 apply → 撤销 → 再 apply，全套测试 90/90 通过。随 **0.2.13** 发布。

### 2. dsh-prime-memory#51：每次 apply 都多一个监听器和计时器

- **问题**：`withFileLog` 每调用一次，就加一个 `setInterval(flushNow, 500)` 和一个 `process.once('beforeExit')`，两者都从不移除。插件 inject 了 `webServer`、`tools`，这两个服务任何一个重启都会让 apply 重跑。真实宿主上的 `beforeExit` 监听器数随重启次数单调增长：0 → 1 → 2 → … → 7。
- **修复**：提交 `f3b4cb8`。`beforeExit` 的处理器原本是匿名函数，没法 `off`；作者把它提成具名的 `onBeforeExit`。`withFileLog` 改为返回 `FileLogHandle = MemoryLogger & { close() }`，`close()` 做三件事：`clearInterval`、`process.off`、最后 `flushNow()`，重复调用无副作用。apply 里用 `ctx.effect(() => () => fileLogger.close())` 登记。补了两个测试：一是开 12 份句柄、全部 close 后监听器数回到基线，二是 close 前写入的日志行仍然落盘。随 **0.29.5** 发布，12-02 关闭 (现在最新版是 0.29.10)。

### 3–7. 批量登记路由：中途一条失败，前面的就泄漏

这几个插件是同一种写法：先把一批 `register` 的返回值收进数组，最后统一撤销。第 k 条抛错时 (多半是路径已被占用)，前 k−1 条就没人撤销了。插件停用后，这些路由仍由旧实例应答；再启用时，又撞在自己留下的路由上，从此装不回去，直到宿主重启。我们在真实宿主上用真实的撞名复现过：先让另一个插件占住其中一条路由。

- **3. [dsh-market#1309](https://github.com/dsh-market/dsh-market/issues/1309)** (`src/routes.ts`，1.80.0 时一个数组字面量里有 63 条路由)：修在 PR #1311 ("market: undo the routes a failed registration left live on the host")，11-26 合进 `nightly1014`。`registerRoute` 把每个 disposer 记进 `settledRoutes`，登记失败时撤销前面已登记的。随 **1.85.0** 发布。
- **4. [dsh-remote#227](https://github.com/flymysql/dsh-remote/issues/227)** (`lib/http-transport.js:171`，`guarded.map(register)` 之后才调 `inner.effect`)：修在 PR #232，11-26 合并。webServer 分支改成同文件里 `connection.fetch` 分支的写法：每条路由各包一层 try/catch，失败的只记一条警告、不中断其余，所有登记成功的路由由一个 effect 交给子 fiber 撤销。作者加了测试，覆盖 k = 2…44 各种中途失败的情况。11-27 关闭时还没发布；之后已经出到 v1.6.7 (12-03)。
- **5. [Whale-Widget#358](https://github.com/MeteorNOX/DeepSeek-Balance-Whale-Widget/issues/358)** (`lib/index.js:884` 的 `registerRoute`，26 处 `disposers.push`)：**未修**。issue 没有任何回复；仓库最后一次提交是 2026-10-11，比 issue 还早。
- **7. [dsh-connect-workbuddy#323](https://github.com/dingminhua/dsh-connect-workbuddy/issues/323)** (`src/web-status.ts`，效应体到最后才 `return` 清理函数)：作者 11-26 确认，提交 `0e750b6` 改为 `disposers.push(ctx.effect(() => ctx.webServer.register(entry)))`。随 **5.32.0** 发布，11-27 因 24 小时没有进一步反馈而关闭。

### 8. dsh-image-gen#169：嵌套 inject 用了外层 ctx

- **问题**：`ctx.inject(['systemPrompt'], (promptCtx) => { ctx.inject(['credentials'], …) })` 里，内层用的是外层 `ctx`，所以 credentials 的子 fiber 挂在插件根上。systemPrompt 每重启一次，`credentials/*` 监听器就多一份。当前的宿主不会触发：`tools` 依赖 `systemPrompt`，systemPrompt 一重启，整个插件会跟着重来。所以这是个潜在问题，我们当时标了低优先级。
- **修复**：作者 11-27 回了"收到"，11-29 在 PR #178 里修好并合进 main：credentials 的监听改为挂在 `promptCtx` 上，跟着这个 fiber 一起撤销和重建。正是我们建议的一个词的改法。之后 tag 已经出到 v0.12.5。

## 第二批 (2026-11-28 提交)

两个都在提交当天就修好并关闭了。

### 9. dsh-mobile-plugin#47：停用后 286 条路由和 2 条升级路由仍由旧实例应答

- **问题**：插件用蓝绿换代，每个路径挂一个稳定分派器，裸 disposer 存在 `httpDispatchers`、`upDispatchers` 里。卸载走的 `detach()` (`lib/shell/runtime.js:621`) 只卸掉当前这一代的 fiber，既不撤分派器，也不清空分发表。停用后只少了外壳自己的 2 条路由，`/api/mobile/*`、`/api/relay/*`、`/api/cloudflare/*` 下其余 286 条路由和 2 条升级路由都还在，请求转给已经卸载的那一代。再启用时，新分派器全部撞名，没有挂上。
- **顺带提的一点**：外壳自己的两条 `/api/relay/host-half*` 写在一个数组字面量里，第 2 条失败时第 1 条会残留。
- **修复**：随 **0.5.135** 发布到 npm。卸载时先排空正在处理的请求，再撤掉全部稳定分派器和分发表，清空 live 表；外壳的两条自检路由改成逐条登记，后一条失败时先撤掉已经挂上的那条。作者说，`globalThis` 上的 Symbol 槽和 `__dshZeroNewsCurrent` 属于实现侧的清理，这次没动。

### 10. dsh-free-search#173：服务重启后插件只剩空壳 (三个问题合成一个 issue)

1. **重入保护挡掉了正常重跑**：`appliedContexts` 是一个只增不减的 WeakSet。被 inject 的服务 (`web`、`settings`、`tools`、`systemPrompt`) 重新提供时，Cordis 先撤销效应，再在同一个 ctx 上重跑 apply，这一次被当成异常重入挡掉了。结果是 fiber 仍是 ACTIVE，但设置页和全部工具都消失了。**修复**：用 `ctx.effect(() => () => appliedContexts.delete(ctx))` 让保护随效应撤销一起解除。这样正常重跑能通过，没有撤销就重入的情况仍会被挡住。
2. **撞名时复用了别人的设置接口**：设置桥的路由经 `registerOnce` 登记，撞名时返回空 disposer。真实宿主上，`/mutate` 被另一个插件占着时，设置写入请求交给了占位的那个插件。**修复**：设置桥的路由改为直接 `register`，撞名就抛错，fiber 失败，用户能在插件列表里看到。
3. **嵌套 inject 挂在插件根上**：设置桥回调里的 `ctx.inject(["connection.authentication"], …)` 用了外层 `ctx`。webServer 或 settings 每重新提供一次，插件根上就多一个 fiber。**修复**：子 fiber 改挂在 `sctx` 上 (这一段我们只看到评论的前半部分，具体写法没有核对)。

作者 11-28 在 issue 里贴了修复说明后关闭。发布到哪个版本，我们没有核对。

## 没提的候选与我们的更正

草稿里还有 3 个候选没有提：

| 插件 | 问题 | 为什么没提 |
| --- | --- | --- |
| @tencent-connect/dsh-qqbot (6 号) | 同 3–7：5 条绑定路由批量登记 | 源码 HEAD 已改用 `connection.fetch.register`，不再调 `webServer.register` |
| dsh-token-diet (11 号) | webServer 重启一次后，`/token-diet` RPC 就再也不登记了 | 草稿写好了，标着暂不提；仓库自 2026-10-24 没有更新，别人提的 #1 也一直没人回 |
| ds-harness-remote | 前缀路由没有随 webServer 重启换挂 | 上游已经在 #542 修好，并随 v0.6.8 发布 |

**我们这边的更正。** workbuddy 的作者在 #323 里指出，我们对 Cordis 机制有一处说错了：嵌套的 `ctx.effect` 并不由外层 effect 收集，外层效应体抛错时也不会撤销它。内层 effect 挂在 fiber 上，要等 fiber 卸载才撤销。修法的结论不受影响 (照样不再泄漏)，只是撤销发生在停用插件时。#47 里同一处说法，以及另外两处不准确的地方，我们在 11-28 补了一条更正评论。

## 核对口径

- issue 的状态和评论是 2026-12-04 用 `gh` 从 GitHub 读的。
- "怎么修的"取自作者在 issue 里的回复，以及 PR 标题和合并时间。修复的代码和 npm 发布包，我们这次没有逐一核对。11-28 回访时核对过源码的是 1、2、3、7 四个，看过发布包的是 1、2、3。
- dsh-remote (4 号)、dsh-image-gen (8 号)：修复合并后都出过新 tag，但新包里带没带上修复没有核对。dsh-free-search (10 号)：发布版本没有核对。
- 问题描述来自 [ISSUES-DRAFT.md](ISSUES-DRAFT.md)，复现环境是 dsh 发布版 0.2.2-rc.5、Node 24、web 宿主。
