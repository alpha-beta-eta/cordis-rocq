# dsh-market/dsh-market

- 包：dshmarket 1.80.0
- 提交到：https://github.com/dsh-market/dsh-market/issues
- 最新核对 (2026-12-06)：npm 1.86.1；源码 dsh-market/dsh-market@ffda1ce (2026-12-06)

---

## Issue 1：某条 `/dsh-market/*` 路由登记失败一次后，前面的路由泄漏，市场在宿主重启前再也装不回去

> 最新版核对：部分修复 (路由部分已修：`src/routes.ts:3596-3610` 的 `registerRoute` 每登记一条就把 disposer 推进 `settledRoutes`，路由表改由 `buildRouteTable()` 构造，`:10474-10485` 抛错时倒序撤掉已登记的路由再抛出 (#1309)，npm 1.86.1 已发布。仍在的部分：这条失败路径只撤路由，前面已经做过的 `configurePersistentLog(...)` (`:700`)、`setBuildEnvSource(...)` (`:803`) 不还原，`createUpdateNotificationMonitor` (`:3388`) 在开启后台检查时已排上的计时器也不停；这些只在正常返回的那个清理函数 (`:10490-10506`) 里处理)。
> 已有相关 issue：#1309 (closed，就是本条的路由泄漏部分，由 PR #1311 修复；剩下的部分 #1309 里没有提到，适合作为它的后续单独提交，标题需改成只讲剩下的部分)。
> 待定：该仓库的 issue 模板要求在最新版上实际复现 (或截图、冒烟测试、导出日志)，本条目前只在旧版上复现或只读了源码，不能如实勾选。

**现象**

`mountMarketRoutes` 把 63 条路由写在一个数组字面量里依次登记。只要其中第 k 条登记失败 (例如路径已被别的插件占用，`webServer.register` 抛 `duplicate exact route`)，前 k−1 条就没有人撤销：市场被停用后它们仍由旧实例应答；之后即使占用者已经走了，再启用市场也会撞在自己留下的路由上，fiber 进入 FAILED，要重启宿主才能恢复。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web 宿主，网络隔离) 上复现 (复现在 1.80.0 上做；按 1.86.1 的代码，下面路由泄漏的部分已不会出现)。用另一个插件先占住第 2 条路由 `/dsh-market/telemetry`：

1. 停用 dsh-market，另一个插件登记 `/dsh-market/telemetry`。
2. 启用 dsh-market，再停用。
3. 撤掉占位，再启用 dsh-market。

```
撞名后启用        内层 fiber FAILED (duplicate exact route "/dsh-market/telemetry")
再停用后          /dsh-market/telemetry/opened 仍登记，旧处理器应答 HTTP 401
撤掉占位再启用    FAILED: duplicate exact route "/dsh-market/telemetry/opened"
```

另外，在第 2 步之后重启 webServer：泄漏的那条随旧路由表消失，但失败的 fiber 不会自己重跑，结果市场一条路由都没有，插件表上停着一条已经过时的撞名错误，要再重启一次插件才恢复。

**原因**

以下是 1.80.0 时的写法 (`lib/routes.js:3271` 起)：

```js
const disposers = [
    registerRoute({ kind: 'exact', path: '/dsh-market/telemetry/opened', … }),
    registerRoute({ kind: 'exact', path: '/dsh-market/telemetry', … }),
    // … 共 63 个 registerRoute(…)
];
// …
return async () => {            // :9628 起，由 index.js 里的 host.effect 调用
    // …
    for (const dispose of disposers) dispose();
};
```

数组字面量求值到一半抛错时，`disposers` 根本没有赋值，`mountMarketRoutes` 也不会返回清理函数，所以外面的 `host.effect` 拿不到任何撤销函数。`webServer.register` 返回的是普通函数，不会随 fiber 自动撤销。

现在的 `src/routes.ts:10474-10485` 已经在这条路径上撤掉路由：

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

原则是每登记一条就记下它的撤销函数，不依赖最后的统一返回。路由这部分现在已经这样做了；剩下的是让 `catch` 分支把路由之前做过的其他设置也一并还原，例如：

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
