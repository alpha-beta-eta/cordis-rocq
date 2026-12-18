# shaobeichen/dsh-pocket

- 包：dsh-pocket 2.13.2
- 提交到：https://github.com/shaobeichen/dsh-pocket/issues
- 最新核对 (2026-12-06)：npm 2.13.2；源码 shaobeichen/dsh-pocket@8953775 (2026-11-22)

---

## Issue 1：代理还没监听完成时卸载插件，0.0.0.0 上的代理会留下来，之后还可能自动拉起公网隧道

> 最新版核对：仍存在 (npm 2.13.2，源码 8953775；仓库里的 `lib/` 与 npm 包除换行符 (仓库是 CRLF) 外相同，下文行号两边通用)。
> 已提交：https://github.com/shaobeichen/dsh-pocket/issues/254 (2026-12-06)。
>
> 回复 (2026-12-07 核对)：已修复关闭 (12-06)：提交 `5e5c6d8`，按建议加 `disposed` 栅栏；随下次发版。

**现象**

读源码发现，未实际运行。插件启动时异步起局域网代理。如果插件在代理 `listen` 完成之前被停用 (例如刚装上就关掉、启动时连续热重载、改配置触发重载)，`dispose()` 看不到代理，什么都不关；随后代理照常在 `0.0.0.0:3081` 上起来，并接着执行"自动恢复公网隧道"，可能再拉起 cloudflared。这个代理和隧道不再归任何插件实例管，只能重启宿主才会消失；新启用的实例发现 3081 被占，会顺延到 3082。

同样的问题也出现在稍晚一点的窗口：代理已起来、`restoreTunnelIfNeeded()` 还在读 `tunnel-auto.json` 时卸载，读完后仍会 `startTunnel()`。

**复现**

窗口很短，手动不易稳定触发。可以在 `lib/service.mjs` 的 `createProxy` 之前临时加一个 `await new Promise(r => setTimeout(r, 3000))`，然后：

1. 启用 dsh-pocket，3 秒内在插件管理里停用它。
2. 3 秒后 `netstat`/`lsof` 查看：3081 仍在监听，手机仍能扫码访问；若之前开过公网隧道，cloudflared 进程也会出现。
3. 再启用插件，日志显示 `port 3081 busy, proxy on 3082`。

**原因**

`lib/index.js:406-417`：代理是游离的 promise，卸载的 effect 和它之间没有栅栏：

```js
void service.startProxy().then((proxy) => {
  ...
  void service.restoreTunnelIfNeeded?.().catch(() => {});
})
...
ctx.effect(() => async () => {
  for (const d of disposers.reverse()) { try { d(); } catch {} }
  await service.dispose();
}, 'dsh-pocket: stop proxy and tunnel');
```

`lib/service.mjs:744-752` 的 `dispose()` 只在 `proxy` 已赋值时关闭它；而 `startProxy()` (`lib/service.mjs:456-482`) 要等 `await createProxy(...)` 返回后才给 `proxy` 赋值。`restoreTunnelIfNeeded()` (`lib/service.mjs:690-702`) 只检查 `tunnel || tunnelPromise`，不知道 service 已经 dispose。

**建议修法**

在 service 里加一个"已卸载"标志，并让 `dispose()` 等在途的启动完成后再关：

```js
let disposed = false
let starting = null

async startProxy() {
  if (proxy) return proxy
  starting ??= (async () => { /* 原来的端口循环，给 proxy 赋值 */ })()
  try { await starting } finally { starting = null }
  if (disposed) { const p = proxy; proxy = null; await p?.close(); throw new Error('disposed') }
  return proxy
},

async restoreTunnelIfNeeded() {
  if (disposed || !autoStatePath || tunnel || tunnelPromise) return
  ...
  if (disposed) return
  await api.startTunnel()
},

async dispose() {
  disposed = true
  clearHealthTimer()
  api.stopTunnel({ keepAutoMarker: true })
  try { await starting } catch {}
  if (proxy) { const p = proxy; proxy = null; try { await p.close() } catch {} }
},
```

`lib/index.js` 里 `.then` 回调开头也可以先判断 `disposed` 再去恢复隧道。

---

## Issue 2：清空 cloudflaredPath 设置后，插件仍用旧路径，直到重启宿主

> 最新版核对：仍存在 (npm 2.13.2，源码 8953775)。
> 复核 (2026-12-06)：不建议提交。`cloudflaredPath` 没有设置页入口 (`setCloudflaredPath` 无人调用)，只能手改 `$DSH_HOME/dsh-pocket/settings.json`，README 里给的步骤就是改完"重启 `dsh web`"，重启后环境变量自然消失；只有改完不重启宿主、只重载插件才会碰到，影响很小。
> 不提交：复核驳倒，见上。

**现象**

读源码发现，未实际运行。设置了 `cloudflaredPath` 后，插件把它写进 `process.env.DSH_POCKET_CLOUDFLARED`；之后用户把它从 `settings.json` 里删掉并重载插件 (不重启宿主)，环境变量不会被删掉，`resolveCloudflared` 仍优先读到旧路径。如果旧路径已经不存在，隧道启动会报"`DSH_POCKET_CLOUDFLARED 指向的路径不可执行`"，而 `settings.json` 里明明已经没有这个值。

**原因**

`lib/index.js:269-273`：

```js
const cfPath = cloudflaredPath();
if (cfPath) {
  process.env.DSH_POCKET_CLOUDFLARED = cfPath;
  ...
}
```

只写不还原；`lib/tunnel.mjs:448-457` 读这个环境变量时优先于自动下载的路径。

**建议修法**

不经 `process.env`，直接把路径传给 service/`resolveCloudflared`。如果要保留环境变量这条通道 (给外部手动设置用)，至少在卸载时恢复原值：

```js
const cfPath = cloudflaredPath();
if (cfPath) {
  const previous = process.env.DSH_POCKET_CLOUDFLARED;
  process.env.DSH_POCKET_CLOUDFLARED = cfPath;
  ctx.effect(() => () => {
    if (previous === undefined) delete process.env.DSH_POCKET_CLOUDFLARED;
    else process.env.DSH_POCKET_CLOUDFLARED = previous;
  });
}
```

---

## Issue 3：客户端把 `connection.isLoopback` 改成 true，作用于所有页面而不只是经代理打开的页面，停用后也不还原

> 最新版核对：仍存在 (npm 2.13.2，源码 8953775)。
> 已有相关 issue：#58、#100 (closed，这段改写的来历：远程浏览器打不开设置页；#100 之后改由页内脚本补 `ownsHost`)。不是重复，正文已引用 #58、#100。
> 已提交：https://github.com/shaobeichen/dsh-pocket/issues/255 (2026-12-06)。
>
> 回复 (2026-12-07 核对)：已修复关闭 (12-06)：提交 `5e5c6d8`，比建议更收：只改经代理打开的页面，卸载时还原原描述符；随下次发版。

**现象**

读源码发现，未实际运行。客户端 `apply` 一开始就把宿主 `connection` 服务实例的 `isLoopback` 改成 `true`。这不只作用于经 dsh-pocket 代理打开的手机页面：任何从非本机地址打开的 dsh web 页面 (例如用户自己把 dsh web 绑在局域网地址上、或经别的反向代理访问)，只要装了 dsh-pocket，此后别的插件读到的 `ctx.connection.isLoopback` 都是 `true`，会把它当成本机页面，显示只对本机开放的功能。停用插件后这个值也不还原，要刷新页面才恢复。

**原因**

`client/index.jsx:704-715` (打包产物 `client/client.js:2996-3006`)：

```js
export function apply(ctx) {
  // 兜底：确保 connection.isLoopback 为 true（issue #58）。
  ...
  if (ctx?.connection) {
    try {
      Object.defineProperty(ctx.connection, 'isLoopback', { value: true, writable: true, configurable: true });
    } catch {
      try { ctx.connection.isLoopback = true; } catch { /* 忽略 */ }
    }
  }
  ...
```

宿主的 `isLoopback` 由页面地址 (或 transport 的 `ownsHost`) 决定、整页生命周期固定，别的插件会把它当作"这是本机页面"的事实来用。

另一方面，`lib/proxy.mjs:65-75` 的注释已经说明：经代理的页面由页内脚本 `TRANSPORT_API_CLIENT_SHIM` 补上 `ownsHost: true`，宿主据此自己算出 `isLoopback`，而且比客户端插件 apply 得早 (#100)。也就是说，经代理的页面已经不需要客户端这段改写，它剩下的效果只落在没经代理的页面上。

**建议修法**

删掉客户端 `apply` 开头这段改写，经代理的页面交给现有的页内脚本处理。若某些旧版宿主上仍需要它，至少只在经代理的页面上改 (页内脚本已有 `data-dsh-pocket-transport-shim` 标记可供判断)，并在卸载时还原：

```js
function apply(ctx) {
  const conn = ctx?.connection
  const proxied = document.querySelector('script[data-dsh-pocket-transport-shim]') !== null
  if (conn && proxied && conn.isLoopback !== true) {
    const own = Object.getOwnPropertyDescriptor(conn, 'isLoopback')
    Object.defineProperty(conn, 'isLoopback', { value: true, writable: true, configurable: true })
    ctx.effect(() => () => {
      if (own) Object.defineProperty(conn, 'isLoopback', own)
      else delete conn.isLoopback
    })
  }
  ...
```

---

未写成 issue 的观察：cloudflared 从 GitHub 及几个代理镜像下载后，只以"文件不小于 1 MB"判断下载成功 (`lib/tunnel.mjs:349-350`)，没有校验哈希就执行；这是完整性问题，与上面几条无关，可酌情另提。
