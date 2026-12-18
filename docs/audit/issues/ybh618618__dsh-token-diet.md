# ybh618618/dsh-token-diet

- 包：dsh-token-diet 0.1.0 (仓库内 `packages/token-diet`)
- 提交到：https://github.com/ybh618618/dsh-token-diet/issues
- 最新核对 (2026-12-06)：npm 0.1.0 (没有新版)；源码 ybh618618/dsh-token-diet@5f3a243 (2026-10-24)，`packages/token-diet/lib` 与 npm 0.1.0 一致。下文路径都相对 `packages/token-diet/`。

---

## Issue 1：webServer 重启一次 (或晚于插件启动) 后，`/token-diet` 通道就没了，直到重启插件

> 最新版核对：仍存在 (npm 0.1.0，源码 5f3a243)。

**现象**

dsh 的 `webserver` 条目被停用再启用 (配置变更、热重载都会这样) 之后，token-diet 的 `/token-diet` 路由不再存在，客户端面板从此连不上宿主端；插件的所有 fiber 仍显示 ACTIVE，日志里也没有报错。`webServer` 比 token-diet 晚激活时同样如此。只有重启 token-diet 才恢复。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现：

1. 装上 token-diet，确认 `/token-diet` 前缀路由已登记。
2. 插件管理里停用 `webserver` 条目，再启用。
3. 再看路由表：`/token-diet` 不在了。
4. 另一种：先停用 `webserver`，启用 token-diet，再启用 `webserver`：同样不在。
5. 停用再启用 token-diet：路由回来。

```
route  装上后            /token-diet 已登记, handler#1
route  webServer 重启后   未登记
route  webServer 晚到     未登记
route  插件重启后         已登记, handler#2
```

**原因**

插件的 `inject` 是空的 (`lib/index.js:39`)，`installRpc` 在 apply 时只调用一次 (`lib/index.js:150-155`)。`connection.rpc.handle` 不可用时，它退回 `installWebRoute` (`lib/host/rpc.js:318-388`)，在那里用 `softService(ctx, 'webServer')` 读一次当前的 webServer 并登记：

```js
function installWebRoute(ctx, handler, log) {
  const webServer = softService(ctx, 'webServer')
  if (webServer === null || typeof webServer.register !== 'function') return null
  ...
  try {
    return webServer.register(route)
  } catch (error) { ... return null }
}
```

webServer 重启时，它的路由表随旧实例一起丢掉；token-diet 没有 inject webServer，不会跟着重跑，也没有别的地方再登记一次。webServer 晚到时，apply 那一刻读到的是 `null`，直接放弃 (`log.warn('... /token-diet RPC not registered')`)。`ctx.inject(['connection'], ...)` (`lib/index.js:157-161`) 只在 connection 出现时重装，不响应 webServer。

另外，在 dsh 0.2.2-rc.5 上首选的 `connection.rpc.handle` 对第三方插件总是抛 `cannot get property "webServer" without inject`，与调用方有没有 inject webServer 无关 (它在 connection 插件自己的 fiber 上解析 webServer)，所以 token-diet 实际上总在走这条退路。同一个服务上的 `register(ctx, channel, handler)` (`rpc.handle` 本来就转给它) 用调用方自己的 ctx，可以正常登记与释放，可以作为首选。

**建议修法**

把路由放进 inject 了 webServer 的子 fiber，由子 fiber 持有它的 disposer，webServer 每换一次实例就自动重新登记：

```js
ctx.inject(['webServer'], (webCtx) => {
  webCtx.effect(() => webCtx.webServer.register(createWebRoute(handler, log)))
})
```

若要保留"有 connection 就用 connection 通道"的选择，可以把两种通道分别放进 `ctx.inject(['connection'], ...)` 和 `ctx.inject(['webServer'], ...)` 两个子 fiber，各自用子 ctx 登记、返回 disposer，而不是在根上维护一个 `disposeChannel` 变量。

---

## Issue 2：停用插件时，正在等待预算决定的回合不会放行，最多再卡 5 分钟后被拒

> 最新版核对：仍存在 (npm 0.1.0，源码 5f3a243)。

**现象**

某个会话超出预算后，token-diet 在 `agent/pre-step` 上挂起这一步，等用户在面板上加预算或关掉提示。这时如果用户停用 token-diet (例如想直接放行)，挂起的那一步不会结束：面板的路由已经撤掉，用户没法再做决定，这一步要等到 `budgetHoldMs` (默认 300 秒) 超时，然后按 `reject` 结束这一回合。

读源码发现，未实际运行。

**复现**

1. 给一个会话设一个很小的预算，让下一步触发挂起。
2. 在插件管理里停用 token-diet。
3. 观察该会话：仍停在等待中，约 5 分钟后这一步被拒。

**原因**

`agent/pre-step` 监听器 (`lib/index.js:201-217`) 等 `guard.beforeStep`，后者等 `budgets.waitForDecision(root, signal, settings.budgetHoldMs)` (`lib/index.js:351`)，超时以外的结束方式只有 `settle` (面板的加预算或关闭提示) 和回合本身的 `signal` 中止。挂起记录在 `holds` (`lib/host/budget.js:196`)，插件卸载时没有任何 disposer 去结算它们；`ctx.effect` 里那个服务 effect 的 disposer 只置了 `disposed = true` (`lib/index.js:116-126`)。

监听器本身会随 fiber 撤掉，但已经在执行中的那次调用不会被中断。

**建议修法**

给 budget 服务加一个结算全部挂起项的方法，卸载时以"放行"结算 (插件已经不在了，不应再拦这一步)：

```js
// lib/host/budget.js
settleAll(outcome) {
  for (const id of [...holds.keys()]) service.settle(id, outcome)
},

// lib/index.js
ctx.effect(() => () => budgets.settleAll('raised'), 'token-diet: release held steps')
```

`beforeStep` 里 `outcome === 'raised'` 会返回 `proceed`。如果更想保守地拒绝，也可以结算为 `dismissed`，关键是不要让回合在插件停用后继续空等。类似地，`index` 的 `liveSaveTimer` (`lib/host/index-store.js:553`) 卸载时也没有清，可以给 index 加一个 `dispose` 一并处理。

---

未写成 issue 的观察：`sessionPersistence` 与 `agents` 在 apply 时用 `ctx.get` 读一次 (`lib/index.js:107-108`)，若它们晚于本插件激活，索引就不会扫描历史；可以改成可选 inject 的子 fiber。
