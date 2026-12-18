# elysia395/dsh-wallpaper-engine

- 包：dsh-plugin-wallpaper-engine 1.4.3
- 提交到：https://github.com/elysia395/dsh-wallpaper-engine/issues
- 最新核对 (2026-12-06)：npm 1.5.2；源码 elysia395/dsh-wallpaper-engine@c0e5e69 (2026-12-06)

---

## Issue 1：根路径 `/diag` 已被别的插件占用时，渲染页的诊断上报悄悄交给对方，插件仍显示正常

> 最新版核对：仍存在 (npm 1.5.2，源码 c0e5e69)。
> 最新版复现：在 dsh 0.2.2-rc.5 上用 1.5.2 复现 (2026-12-06)。
> 已提交：https://github.com/elysia395/dsh-wallpaper-engine/issues/507 (2026-12-06)。
>
> 回复 (2026-12-07 核对)：已修复关闭 (12-06)：PR #510 合入，诊断改走插件自己的 `/diag`；作者没有留言。

**现象**

主包除了 `/wallpaper-engine/diag` 之外，还在根路径注册了一条 `/diag` (渲染页按媒体源 origin 上报的通道)。`/diag` 是很通用的路径。如果别的插件先注册了 `/diag`，壁纸插件不会报错：撞名被当成"自己旧版本的残留路由"跳过，只在日志里留一行 `skip stale route /diag`。之后，凡是媒体源 origin 就是 dsh 应用源的壁纸 (没有走插件自己的独立媒体源服务器的那些)，渲染页往 `/diag` 发的诊断都由另一个插件的处理器接收 (壁纸黑屏时最关键的那些告警就丢了)，而另一个插件也会收到它不认识的请求。占用方撤走后 `/diag` 也不会补登记，要重启插件。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile，网络隔离) 上用 1.5.2 复现 (1.4.3 上结果相同)：用一个小插件先注册 exact 路由 `/diag` (应答 418)，再启用 wallpaper-engine。每次用像素式的 `GET /diag?msg=<探针>` 上报，再读 `/wallpaper-engine/diag-log`：

```
装上后 (对照)       ACTIVE；路由 52 条；GET /diag?msg=rl-probe-root-ctl → 204；diag-log 里有这条
/diag 被占时启用    ACTIVE；路由 52 条；/diag 归占位者
                   根路径上报 → 418 (占位者应答)；diag-log 读回 {"entries":[]}
                   前缀路径上报 (对照) /wallpaper-engine/diag?msg=rl-probe-base → 204，diag-log 里有
占位撤走后          ACTIVE；/diag 未登记；根路径上报 → 404
插件重启后          /diag 重新登记；根路径上报 → 204
宿主日志            [wallpaper-engine] skip stale route /diag: webserver: duplicate exact route "/diag" (仅此一行)
```

插件写在磁盘上的诊断文件 (`~/.dsh-wallpaper-engine/diag/http.jsonl`) 里只有对照、前缀与重启后的三条探针，`/diag` 被占和占位撤走期间的上报整个丢了。

**原因**

`lib/routes/diag.js:151`：

```js
disposers.push(webServer.register({ kind: 'exact', path: '/diag', handler: handleDiag }));
```

这里的 `webServer` 是 `tolerantWebServer` 包过的 (`lib/index.js:189`)。它把 `/diag` 和 `/api/local-assets` 列为"本插件的根路径" (`lib/host-boot.js:254`，`OWN_ROOT_PATHS`)，凡是这些路径上的 duplicate 错误一律视为 1.3.3 留下的残留，返回空 disposer 吞掉 (`:259-272`)：

```js
if (duplicateRoute && inNamespace(path)) {
  warn(route, error);
  return () => {};
}
```

但根路径上的重复不一定来自本插件的旧版本。对 `/wallpaper-engine/...` 前缀下的路径，这个推断基本可靠；对 `/diag` 这种通用名，就会把别的插件的路由当成自己的残留。

**建议修法**

两条可以一起做：

1. 让渲染页只用 `${BASE}/diag` 上报，去掉根路径 `/diag` (源码注释里提到两条通道其实是同一个 handler 的镜像)。若因为渲染页按 `{mediaBase origin}/diag` 拼地址而必须保留，可以考虑让媒体源 origin 的路径也带上 `/wallpaper-engine` 前缀。
2. 1.4.x 的路由都已经经 `handOffTeardown` 交给 `ctx.effect` 撤销，停用时不会再留残留；`tolerantWebServer` 的容忍范围可以收窄到 `BASE` 前缀之内，根路径上的撞名照常抛出，让插件 (或至少这一族路由) 失败，用户能看到原因。

---

未写成 issue 的观察：`/api/local-assets` (媒体桥子包注册，`packages/media-bridge/lib/routes/we-assets.js`，`OWN_ROOT_PATHS` 里的另一条) 是同样的情况，路径相对少见一些；子包不在本次审计的发布包内，没有核对。
