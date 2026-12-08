# bowenliang123/dsh-context

- 包：dsh-context 0.87.1
- 提交到：https://github.com/bowenliang123/dsh-context/issues
- 最新核对 (2026-12-06)：npm 0.91.0；源码 bowenliang123/dsh-context@91149d4 (2026-12-06)

---

## Issue 1：`/api/dsh-context/*` 路由登记失败时异常被吞掉，那条接口悄悄缺席，插件仍显示正常

> 最新版核对：仍存在 (npm 0.91.0，源码 91149d4)。
> 已提交：https://github.com/bowenliang123/dsh-context/issues/291 (2026-12-06)。
>
> 回复 (2026-12-08 核对)：**按 not planned 关闭** (12-07)。作者 12-06 回复：承认 catch 会静默吞错，但认为 `/api/dsh-context/*` 是本插件专属命名空间，只靠别的插件抢注才会触发；要求给出不依赖抢注、写明可观察现象的复现，否则关闭，有真实触发就加带路径的 warn 日志。我们没有回复。

**现象**

15 条 `/api/dsh-context/*` 接口里，任何一条登记失败 (例如路径已被别的插件占用，或宿主的 `connection.fetch.register` 因别的原因抛错)，插件都照常进入 ACTIVE，日志里也没有任何记录，只是那条接口不在了：请求由占用方应答，或者 404。之后占用方撤走、webServer 重启，这条接口都不会回来，只有重启 dsh-context 才恢复。

路径都带 `/api/dsh-context/` 前缀，与别的插件撞上的可能不大；但 catch 吞掉的是所有错误，不只是撞名，出问题时很难排查。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现 (复现在 0.87.1 上做)：用一个小插件先登记 `POST /api/dsh-context/facts` (应答 418)，再启用 dsh-context：

```
/facts 被占时启用     全部 fiber ACTIVE；POST /api/dsh-context/facts 由占位者应答 (418)；其余 14 条照常
撤掉占位后           /facts 不在 (404)，dsh-context 仍全部 ACTIVE
重启 webServer 后    /facts 仍不在
重启 dsh-context 后  /facts 回来
```

**原因**

`src/host/connection.ts:22-37`：

```ts
export function registerPostRoute(c, connection, path, fetch, label): boolean {
  const register = fetchRouteRegistrar(connection)
  if (register === undefined) return false
  try {
    c.effect(() => register({ path, methods: ['POST'], requestBody: 'buffered', fetch }), label)
  } catch {
    return false
  }
  return true
}
```

每条路由由 `mountPostRoute({ctx, deps, path, label, gate})` (`src/host/postRoute.ts:61-72`) 在一个 `ctx.inject(deps, …)` 子 fiber 里调用它。(打包产物里是 `lib/index.js:25` 的压缩函数，0.87.1 里名为 `oo`。) 登记抛错时 `registerPostRoute` 返回 `false`，调用方只是不设置 `gate.live`，子 fiber 照常 ACTIVE，没有日志。这个子 fiber 只在它的 deps 换实例时重跑，所以失败之后不会再试。

**建议修法**

不吞异常，让登记失败成为这个子 fiber 的失败；这样插件管理里能看到是哪一条接口出了问题，其余 14 条不受影响 (它们在各自的子 fiber 里)：

```js
function registerPostRoute(ctx, connection, path, fetch, label) {
  const register = fetchRouteRegistrar(connection)
  if (register === undefined) return false
  ctx.effect(() => register({ path, methods: ['POST'], requestBody: 'buffered', fetch }), label)
  return true
}
```

如果有意要容忍某种已知的失败，至少按错误类型区分并打一条 warn，带上路径。

---

未写成 issue 的观察：插件把 `tools` 服务实例上的 `register` 换成带归因的包装 (`src/host/attribution.ts:114-158`；0.87.1 `lib/index.js:26`，函数 `qo`)，卸载时只在"当前值仍是自己的包装"时还原；若之后另有插件再包装 `tools.register`，dsh-context 卸载后它的包装会留在调用链里。目前没有看到别的插件这样做。
