# iasiv5/dsh-m

- 包：dsh-m 0.12.29
- 提交到：https://github.com/iasiv5/dsh-m/issues
- 最新核对 (2026-12-06)：npm 0.12.29；源码 iasiv5/dsh-m@23de747 (2026-12-03)

---

## Issue 1：停用后 /dshm 路由仍由旧实例应答，再启用时路由注册失败 (duplicate exact route)

> 最新版核对：仍存在 (npm 0.12.29，源码 23de747)。
> 已提交：https://github.com/iasiv5/dsh-m/issues/93 (2026-12-06)。
>
> 回复 (2026-12-08 核对)：已修复关闭 (12-07)：0.12.30，路由改经 inject 子 fiber 的 `effect` 挂接，子 fiber 撤销时清 `serviceCtx`。维护者在隔离宿主 (0.2.2-rc.5) 上做了修复前后对照。

**现象**

在插件管理里停用 dsh-m 后，`/dshm` 路由没有撤掉，旧实例的处理器照常应答。再启用时，新实例注册 `/dshm` 撞上 duplicate，承载路由的 webServer 子 fiber 停在 FAILED，市场面板访问的 `/dshm` 仍是停用前那个实例 (旧的 controller、旧的配置)，直到重启宿主。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现：

1. 装上 dsh-m，`/dshm` 已登记 (GET 返回 401：路由要求认证，说明路由在)。
2. 插件管理里停用 dsh-m：插件 fiber 已 DISPOSED，但 `/dshm` 仍登记，仍是同一个处理器，GET 仍是 401 而不是 404。
3. 再启用 dsh-m：

```
webServer 子 fiber: FAILED
webserver: duplicate exact route "/dshm"
/dshm 的处理器仍是第 1 步登记的那一个
```

**原因**

dsh 的 `webServer.register(route)` 返回裸的 disposer，不会自动挂到调用方 fiber 上，路径重复时抛错。`src/host.ts:144-178` (打包产物 `lib/host.js:117-139`) 里返回值被丢弃，回调也没有返回它：

```ts
ctx.inject(['webServer'], (c) => {
  const server = (c as unknown as { webServer: { register: (route: ...) => void } }).webServer
  serviceCtx = c
  ...
  server.register({
    kind: 'exact',
    path: '/dshm',
    auth: 'required',
    handler: (req, res, peer) => {
      void handleApi(req, res, peer)
    },
  })
})
```

所以插件卸载 (或 webServer 子 fiber 重启) 时没人删掉这条路由。

**建议修法**

把 disposer 交给子 fiber：

```js
ctx.inject(['webServer'], (c) => {
    const server = c.webServer;
    serviceCtx = c;
    c.effect(() => () => { if (serviceCtx === c) serviceCtx = undefined; });
    ...
    c.effect(() => server.register({
        kind: 'exact',
        path: '/dshm',
        auth: 'required',
        handler: (req, res, peer) => { void handleApi(req, res, peer); },
    }));
});
```

顺带在撤销时清掉 `serviceCtx` (`src/host.ts:157`)，避免 webServer 离开后 `getService()` 还去读一个已撤销的 ctx。

---

## Issue 2：`ensureService` 每次调用都在插件根上新开一个 `ctx.inject(['pluginManager'])` 子 fiber，只增不减

> 最新版核对：仍存在 (npm 0.12.29，源码 23de747)。
> 暂不提交：只在 pluginManager 缺席时累积，读源码发现，影响很小。

**现象**

读源码发现，未实际运行。`pluginManager` 暂时拿不到时，每次走到 `ensureService` (经 `/dshm` 的安装、卸载、升级等操作) 都会在插件根 fiber 上多出一个等待 `pluginManager` 的子 fiber。这些子 fiber 在 `finish()` 之后也不撤销，直到插件卸载；`pluginManager` 每重启一次，它们的回调全部重跑一遍。

**原因**

`src/host.ts:88-108` (打包产物 `lib/host.js:62-84`)：

```ts
const ensureService = (timeoutMs = 5_000): Promise<PluginManagerLike | undefined> =>
  new Promise((resolve) => {
    const immediate = getService()
    if (immediate !== undefined) {
      resolve(immediate)
      return
    }
    ...
    const timer = setTimeout(finish, timeoutMs)
    try {
      ;(ctx as unknown as { inject?: (deps: string[], cb: (c: unknown) => void) => unknown }).inject?.(['pluginManager'], () => finish())
    } catch {
      finish()
    }
  })
```

`ctx.inject` 返回的 fiber 被丢弃；调用方是 `src/core/profile-ops.ts:124`、`src/core/host-api.ts` 里安装/卸载/升级的分支等运行期路径，因此随使用次数累积。

**建议修法**

启动时开一个固定的子 fiber 记住服务，`ensureService` 只等它：

```js
let pluginManager
const waiters = new Set()
ctx.inject(['pluginManager'], (c) => {
    pluginManager = c.pluginManager
    for (const wake of waiters) wake()
    waiters.clear()
    c.effect(() => () => { if (pluginManager === c.pluginManager) pluginManager = undefined })
})
const ensureService = (timeoutMs = 5_000) => new Promise((resolve) => {
    const now = getService() ?? pluginManager
    if (now !== undefined) return resolve(now)
    const wake = () => { clearTimeout(timer); resolve(getService() ?? pluginManager) }
    const timer = setTimeout(() => { waiters.delete(wake); wake() }, timeoutMs)
    waiters.add(wake)
})
```

若担心这会让宿主提前拉起惰性的 `pluginManager`，也可以保留现在的按需 inject，但在 `finish()` 里把这次 `ctx.inject` 返回的 fiber dispose 掉。

---

未写成 issue 的观察：客户端 `src/client/agent-integration-card.jsx:93-103` (打包产物 `lib/client.js:1940-1948`) 在 `configForms` 的注入回调里用外层 `ctx.effect` 而不是 `c.effect` 登记 store 与设置卡座位，`configForms` 重启时旧的不撤、新的再挂一份；对用户的具体影响未核实，修法是改成 `c.effect`。
