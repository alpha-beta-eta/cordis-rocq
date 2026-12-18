# dsh-market/dsh-market

- 包：dshmarket 1.80.0
- 提交到：https://github.com/dsh-market/dsh-market/issues
- 最新核对 (2026-12-06)：npm 1.86.1；源码 dsh-market/dsh-market@ffda1ce (2026-12-06)

---

## Issue 1：#1309 的后续：路由登记中途失败时，已开启的后台更新检查计时器和持久日志不撤销，停用后仍在跑

> 最新版核对：部分修复 (路由部分已修：`src/routes.ts:3596-3610` 的 `registerRoute` 每登记一条就把 disposer 推进 `settledRoutes`，路由表改由 `buildRouteTable()` 构造，`:10474-10485` 抛错时倒序撤掉已登记的路由再抛出 (#1309)，npm 1.86.1 已发布。仍在的部分：这条失败路径只撤路由，前面已经做过的 `configurePersistentLog(...)` (`:700`)、`setBuildEnvSource(...)` (`:803`) 不还原，`createUpdateNotificationMonitor` (`:3388`) 在开启后台检查时已排上的计时器也不停；这些只在正常返回的那个清理函数 (`:10490-10506`) 里处理)。
> 已有相关 issue：#1309 (closed，就是本条的路由泄漏部分，由 PR #1311 修复；本条只讲剩下的部分)。
> 最新版复现：在 dsh 0.2.2-rc.5 上用 1.86.1 复现 (2026-12-06)。
> 已提交：https://github.com/dsh-market/dsh-market/issues/1364 (2026-12-06)。
>
> 回复 (2026-12-07 核对)：已修复关闭 (12-06)：PR #1365 合入主分支，登记失败时由 `releasePreamble()` 一并撤销更新检查与持久日志；随下个版本发布。

**现象**

#1309 修好之后 (1.86.1)，路由登记中途失败时路由会全部回滚，这部分已经没问题了。但同一条失败路径上，前面已经启动的两件事没有撤销：后台更新检查的计时器，和指向 profile 下 `log.ndjson` 的持久日志。结果是市场已经失败、再被停用之后，失败那个实例的更新检查仍按时触发、真的去查更新，并把告警写进持久日志；之后按退避间隔反复进行，直到宿主退出。`setBuildEnvSource(...)` 也没有还原，但它只在构建或安装时起作用，市场停用时观察不到 (读源码)。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile，网络只有回环) 上用 1.86.1 复现：

1. 经市场自己的接口打开后台更新检查：`POST /dsh-market/update-notifications {"enabled":true}` (200，`.dsh-market/state.json` 里记下 `backgroundUpdateChecks: true`)。
2. 正常停用市场一次；然后用另一个插件先登记市场的最后一条路由 `/dsh-market/install`，再启用市场。
3. 市场失败后再停用，等 40 秒左右。

```
/dsh-market/install 被占时启用   dsh-market FAILED: webserver: duplicate exact route "/dsh-market/install"
                                /dsh-market* 路由 1 条 (只剩占位者的；#1309 的回滚生效)
再停用后                         dsh-market DISPOSED
最后一次停用                     12:00:13.138Z (启用在 12:00:10.634Z)
log.ndjson 停用之后写入的行：
{"at":"2026-12-06T12:00:40.648Z","level":"warn","event":"registry","detail":"catalog: url:https://awesome-dsh-plugin.com/plugins.json failed, reading from a later source — fetch failed"}
{"at":"2026-12-06T12:00:40.669Z","level":"warn","event":"updates","detail":"package source lookup failed — fetch failed (0s, 4 attempts) ..."}
```

第一次写入正好在失败的那次启用之后 30.0 秒 (`UPDATE_CHECK_START_DELAY_MS`)，此时市场已经 DISPOSED 27.5 秒。之后 12:01:40、12:03:40 又各写一对，对应 60 秒、120 秒的退避。(宿主在隔离网络里，所以查询都失败；有网络时这些检查会真的发出请求。)

对照 (同样的步骤，不占路由)：两次停用都干净，路由 64 条 → 0 条，`log.ndjson` 在停用之后 42 秒内没有新行。

**原因**

`src/routes.ts:10474-10485` 在路由登记失败时撤掉已登记的路由 (#1309 的修复)：

```ts
let disposers: (() => void)[]
try {
  disposers = buildRouteTable()
} catch (error) {
  // …
  for (const dispose of [...settledRoutes].reverse()) dispose()
  throw error
}
```

但 `mountMarketRoutes` 前面已经做过的 `configurePersistentLog(persistentLogFile)` (`src/routes.ts:700`)、`setBuildEnvSource(...)` (`:803`) 仍只在正常返回的清理函数 (`:10503-10504`) 里还原；`updateNotifications` (`:3388`) 在 `backgroundUpdateChecks` 打开时创建即排上计时器 (`src/update-notifications.ts:183`)，它的 `dispose()` 同样只在那个清理函数里调用。路由登记失败时这几项都留在原处。

**建议修法**

让 `catch` 分支把路由之前做过的其他设置也一并还原，例如：

```ts
} catch (error) {
  for (const dispose of [...settledRoutes].reverse()) {
    try { dispose() } catch { /* keep unwinding */ }
  }
  updateNotifications.dispose()
  drainCoordinator.dispose()
  setBuildEnvSource(previousBuildEnvSource)
  configurePersistentLog(null)
  throw error
}
```

更彻底的做法是把路由放进一个独立的 `ctx.inject(['webServer'], …)` 子 fiber，每条写成 `routesCtx.effect(() => registerRoute(route))`，由 Cordis 负责撤销已登记的部分。`configurePersistentLog`、`setBuildEnvSource` 这类模块级 setter 也建议各自在设置的同时登记还原。

---

## Issue 2：webServer 每重启一次，市场就多出一个不会撤销的 settings 子 fiber

> 最新版核对：仍存在 (npm 1.86.1，源码 ffda1ce)。
> 暂不提交：在当前 dsh 上多出的 fiber 是空的，影响很小。

**现象**

webServer 服务重启 (以及连带它重启的 webStartup) 时，dsh-market 的 fiber 数逐次累加，一直保持 ACTIVE，不会回落，直到插件本身被重启。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web 宿主) 上，在插件管理里连续停用再启用 `webserver` 条目，每次之后数 dsh-market 的 fiber：

```
装上后               4 个
webServer 重启 1 次   5 个
webServer 重启 2 次   6 个
webServer 重启 3 次   7 个
webStartup 重启 1 次  +1 (它会连带 webServer 重启)
```

**原因**

读源码看，最可能的来源如下 (只观察到 fiber 数的累加，没有单独验证是哪一个 fiber)。`src/index.ts:505` (1.80.0 打包产物 `lib/index.js:375`) 在 `ctx.inject(['webServer', 'loader'], (hostCtx) => …)` (`:352`) 的回调里调用：

```js
installMarketSettings(ctx, resolved);   // 用的是外层的 ctx，不是 hostCtx
```

而 `installMarketSettings` (`src/settings.ts:184` 起) 在传入的 ctx 上开 `ctx.inject(['settings'], …)` (`:198`)。外层 `ctx` 是插件根，所以每次 webServer 换实例、回调重跑时，都会在插件根上再开一个 settings 子 fiber，旧的那个不会随 `hostCtx` 撤销。在 dsh 0.2.x 上 `settings` 服务没有 `register()`，回调在 `canRegister()` 处就返回 (每次都打一条 "has no register()" 的 warn)，所以多出来的是空的子 fiber：不改行为，但只增不减，settings 每重启一次它们全部重跑一遍 (warn 也跟着多打一遍)。在提供 `settings.register()` 的宿主上，旧的那个还会占着 `MARKET_SETTINGS_NS` 并留着 `scope.watch(apply)`，往上一轮的 `resolved` 对象里写。官方 Desktop 分支的 `installDesktopMarketSettings(ctx)` (`src/index.ts:447`) 是同样的写法；第三方 Desktop 分支 (`:551`) 用的是 `desktopCtx`，没有这个问题。

**建议修法**

和第三方 Desktop 分支一样，传入当前回调的上下文：

```js
installMarketSettings(hostCtx, resolved);        // src/index.ts:505
installDesktopMarketSettings(hostCtx);           // src/index.ts:447
```

这样 settings 子 fiber 挂在 `hostCtx` 下，webServer 换实例时随旧的 `hostCtx` 一起撤销，再由新一轮回调重新登记。
