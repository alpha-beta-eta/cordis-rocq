# WNLUO/dsh-mobile-plugin

- 包：dsh-mobile-plugin 0.5.97
- 提交到：https://github.com/WNLUO/dsh-mobile-plugin/issues
- 最新核对 (2026-12-06)：npm 0.5.164；源码 WNLUO/dsh-mobile-plugin@6027e3d (2026-12-06)
- 结论：都已修复，不必提交。

---

## Issue 1：停用插件后 286 条路由和 2 条升级路由仍在，由已卸载实例的分派器转给旧一代处理；再启用时新实例的分派器全部撞名

> 最新版核对：已修复 (npm 0.5.164 已含：`lib/shell/runtime.js:641-664` 的 `detach()` 先 `drain()` 等在飞请求、停当前代，再在 `finally` 里逐个调用 `httpDispatchers` / `upDispatchers` 里的撤销函数并清空，`liveHttp` / `liveUp` 换成空表；卸载时由 `lib/index.js:184-188` 的清理调用。文末提到的 `host-half` 两条路由也已改为逐条登记、第二条失败时先撤掉第一条再抛出，见 `lib/shell/half-route.js:71-82`)。不必提交。

**现象**

在插件管理里停用 dsh-mobile-plugin 后，`/api/mobile/*`、`/api/relay/*`、`/api/cloudflare/*` 下除外壳自己的两条 `/api/relay/host-half*` 以外，其余路由和升级 (WebSocket) 路由都没有撤掉，继续以插件自己的格式应答。再启用后，新外壳的分派器登记全部撞名，宿主日志里没有报错，fiber 却显示 ACTIVE；请求一直由停用前那批分派器转给旧一代的处理器，直到宿主重启。手机端连上来时，实际服务它的是一个已经卸载的实例。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web 宿主) 上，停用再启用 `dsh-mobile` 条目，统计各前缀下的路由条数与处理器：

| 时刻 | fiber | `/api/mobile/*` | `/api/relay/*` | `/api/cloudflare/*` | 升级路由 | `/api/mobile/v1/commands` | 不属于插件的路径 |
|---|---|---|---|---|---|---|---|
| 装上后 | ACTIVE ×2 | 214 | 72 | 2 | 3 | 处理器 #33，HTTP 401 | 404 |
| 停用后 | DISPOSED | 214 | 70 | 2 | 2 | 处理器 #33，HTTP 401 | 404 |
| 再启用后 | ACTIVE ×2 | 214 | 72 | 2 | 3 | 处理器 #33，HTTP 401 | 404 |

停用后少的只有 `/api/relay/host-half*` 两条。`/api/mobile/v1/commands` 停用后仍回 `{"ok":false,"error":{"code":"unauthorized",…}}`，而宿主对不存在的路径回 404。再启用后，除 `host-half` 换成新处理器外，其余路径上挂的仍是停用前的同一批分派器函数。

**原因**

外壳在 `lib/index.js:156` 的 `ctx.effect` 里把 `webServer.register` 换成自己的包装，装载期登记的路由进分发表，每个路径用原始的 `register` 挂一个稳定分派器 (`lib/shell/runtime.js:112`、`:131`)，disposer 存进 `httpDispatchers` / `upDispatchers`：

```js
const unregister = dispatchOuter.call(dispatchServer, wrapInFlight(dispatcher))
httpDispatchers.set(path, typeof unregister === 'function' ? unregister : () => {})
```

换代 (`commitActivation`) 与回滚 (`rollbackActivation`) 会撤掉多余的分派器，但卸载时 `index.js` 的清理调用的 `detach()` (`runtime.js:599-606`) 只卸掉当前代的 fiber：

```js
async function detach() {
  detached = true
  clearBacklogRetry()
  const oldFiber = fiber
  fiber = null
  current = null
  if (oldFiber) await oldFiber.dispose()
}
```

`httpDispatchers`、`upDispatchers` 里的分派器从未调用，`liveHttp` / `liveUp` 也没有清空，所以分派器继续把请求转给旧一代的处理器。下次加载时，新的 runtime 有自己的空 Map，`ensureHttpDispatcher` 对每个路径调用原始 `register` 都撞名；这些错误没有让任何 fiber 失败，真实宿主的日志里也没有看到报错。

**建议修法**

在 `detach()` 里撤掉所有分派器，并清空分发表：

```js
async function detach() {
  detached = true
  clearBacklogRetry()
  const oldFiber = fiber
  fiber = null
  current = null
  if (oldFiber) await oldFiber.dispose()
  for (const off of httpDispatchers.values()) { try { off() } catch { /* ignore */ } }
  httpDispatchers.clear()
  for (const off of upDispatchers.values()) { try { off() } catch { /* ignore */ } }
  upDispatchers.clear()
  liveHttp = new Map()
  liveUp = new Map()
  dispatchServer = null
  dispatchOuter = null
  dispatchOuterUpgrade = null
}
```

外壳自己的两条 `host-half` 路由 (`lib/shell/half-route.js:45-69`) 也是写在一个数组字面量里依次登记的，第 2 条失败时第 1 条不会撤销；可以改成每条登记后立即交给 `ctx.effect`。

---

未写成 issue 的观察：停用后 `globalThis` 上还留着 3 个槽：`__dshZeroNewsCurrent` (`lib/zeronews/wiring.cjs:145`，持有上一实例的 start/stop 闭包)，以及 `lib/mobile/inbox-clean.js:295`、`lib/session-cleanup.cjs:399` 的"每进程只跑一次"标记。前者是为跨代换代有意放在全局的，后两者也是有意的；在上面的路由修好之后，留下的闭包不再能经路由触达，所以没有单独成条，可以考虑在外壳卸载时把 `__dshZeroNewsCurrent` 一并删掉。
