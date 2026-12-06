# MeteorNOX/DeepSeek-Balance-Whale-Widget

- 包：dsh-whale-widget 0.4.2
- 提交到：https://github.com/MeteorNOX/DeepSeek-Balance-Whale-Widget/issues
- 最新核对 (2026-12-06)：npm 0.4.2；源码 MeteorNOX/DeepSeek-Balance-Whale-Widget@5247dd6 (2026-10-11)

---

## Issue 1：某条 `/dsh-whale/*` 路由登记失败一次后，前面的路由泄漏，插件在宿主重启前再也装不回去

> 最新版核对：仍存在 (npm 0.4.2，源码 5247dd6)。

**现象**

插件启动时依次登记 26 条路由和一个 `tapIndex`。只要其中第 k 条登记失败 (最常见的是路径已被占用，`webServer.register` 抛 `duplicate exact route`)，前 k−1 条路由就没有任何人负责撤销：插件停用后它们仍由旧实例的处理器应答。之后即使占用者已经走了，再启用插件也会撞在自己留下的路由上，进入 FAILED，只有重启宿主才能恢复。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web 宿主) 上复现。用另一个插件先占住第 2 条路由 `/dsh-whale/rua.gif`：

1. 停用 dsh-whale-widget (正常停用是干净的，路由全部撤掉)。
2. 另一个插件登记 `/dsh-whale/rua.gif`。
3. 启用 dsh-whale-widget，再停用。
4. 撤掉占位，再启用。

```
撞名后启用        内层 fiber FAILED: webserver: duplicate exact route "/dsh-whale/rua.gif"
                  /dsh-whale/image.png 已登记 (新实例的处理器)
再停用后          fiber DISPOSED；/dsh-whale/image.png 仍登记，GET → 401 (旧实例的信任栅栏在应答，不是 404)
撤掉占位再启用    FAILED: webserver: duplicate exact route "/dsh-whale/image.png"
```

第 4 步撞的是插件自己在第 3 步留下的那条路由。另外，在第 3 步之后重启 webServer，泄漏的路由会随旧路由表消失，但失败的 fiber 不会自己重跑，结果是 26 条路由一条都不在 (`/dsh-whale/image.png` 返回 404)，要再重启一次插件才恢复。

**原因**

`lib/index.js:895` 起，disposer 先收进局部数组，直到回调末尾 (`:4919`) 才用一个 `ctx.effect` 统一登记：

```js
const disposers = []                                   // :895
// …
disposers.push(registerRoute({ path: '/dsh-whale/image.png', … }))   // :3548
disposers.push(registerRoute({ path: '/dsh-whale/rua.gif', … }))     // :3567
// … 共 26 条，再加 tapIndex (:4903)
ctx.effect(() => () => {                               // :4919
  for (const d of disposers) { try { d() } catch (err) {} }
})
```

第 k 次 `registerRoute` 抛错时，回调直接中断，走不到 `:4919`，数组里已有的 disposer 就丢了。dsh 的 `webServer.register` 返回的是普通函数，不会随 fiber 自动撤销。同一个数组里还有 Codex 预热计时器的 disarm (`:2134`)，配置了 Codex 时它也会一起漏掉。

**建议修法**

让 `registerRoute` 在登记的同时把逆交给 fiber，调用处就不用再收集了：

```js
function registerRoute(route) {
  const inner = route && route.handler
  const wrapped = Object.assign({}, route, {
    handler: async (req, res) => {
      if (rejected(req, res)) return
      return inner(req, res)
    },
  })
  ctx.effect(() => ctx.webServer.register(wrapped))
}
```

`tapIndex`、`codexDisarmPrewarm` 同样各自 `ctx.effect(() => …)`。`disposers` 数组和末尾那个 `ctx.effect` 就可以去掉了。这样无论哪一条失败，已登记的部分都会随这个 `inject` 子 fiber 撤销，撤掉占位后再启用也能正常装上。

---

## Issue 2：模块加载时 `dns.setDefaultResultOrder('ipv4first')` 改了整个宿主进程的解析顺序，停用后也不还原

> 最新版核对：仍存在 (npm 0.4.2，源码 5247dd6)。

**现象**

`dns.setDefaultResultOrder` 是进程级设置。插件一加载，宿主以及同进程里所有插件的 DNS 解析顺序都从默认的 `verbatim` 变成 `ipv4first`，停用或卸载插件之后也不会改回去。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5) 上，读 `dns.getDefaultResultOrder()`：

```
只装驱动的空宿主     verbatim
装上 whale-widget    ipv4first
停用 whale-widget    ipv4first   (不变)
```

对插件作者来说这可能看不出问题，但对同进程的其他代码，这是一项它们没有选择的改动：例如只有 IPv6 可达的地址、或依赖系统返回顺序的连接逻辑，行为会因为装没装这个挂件而不同，排查时很难想到原因在这里。

**原因**

`lib/index.js:14-16`：

```js
// Node 的 fetch(undici) 可能优先 IPv6：个别域名(如 open.bigmodel.cn)有 AAAA 记录但本机 IPv6 不通，
// 会直接报 "fetch failed"…… 统一改为 IPv4 优先。
try { dns.setDefaultResultOrder('ipv4first') } catch (err) {}
```

**建议修法**

把 IPv4 优先限制在插件自己的请求上，不动进程设置。插件里用到的是 `fetch` (`:1323`、`:2403`) 和 `node:https`，可以分别这样做：

```js
// node:https：按请求指定
https.request(url, { family: 4, … })

// fetch：用只属于插件的 dispatcher (undici 需作为依赖)
import { Agent } from 'undici'
const ipv4Agent = new Agent({ connect: { family: 4 } })
await fetch(u, { ...init, dispatcher: ipv4Agent })
```

如果暂时只能保留全局设置，至少在插件 dispose 时恢复原值 (`dns.getDefaultResultOrder()` 在 Node 20.1+ 可用)，并把设置挪进 `apply` 里的 `ctx.effect`，而不是模块顶层：

```js
ctx.effect(() => {
  const previous = dns.getDefaultResultOrder?.()
  dns.setDefaultResultOrder('ipv4first')
  return () => { if (previous) dns.setDefaultResultOrder(previous) }
})
```
