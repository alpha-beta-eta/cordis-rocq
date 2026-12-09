# liustack/modlens

- 包：@liustack/modlens 3.27.6
- 提交到：https://github.com/liustack/modlens/issues
- 最新核对 (2026-12-06)：npm 3.27.6；源码 liustack/modlens@f5d3d0d (2026-11-26)

---

## Issue 1：停用插件后 /modlens/paste、/modlens/config 仍由旧实例应答，再启用时新路由注册不上

> 最新版核对：仍存在 (npm 3.27.6，源码 f5d3d0d；仓库里的 `dsh/index.js` 与 npm 包里的逐字相同，下文行号两边通用)。
> 已提交：https://github.com/liustack/modlens/issues/136 (2026-12-06)。
>
> 回复 (2026-12-09 核对)：已修复关闭 (12-08)：3.28.0，三条路由 (`/modlens/paste`、`/modlens/config`、新加的 `/modlens/sponsor.jpg`) 改经 `ctx.effect(() => ctx.webServer.register(route))` 登记，`llm/adapters-updated` 监听从根 ctx 挪到同一层 scope；外层 try/catch 保留，撞名降级为日志。维护者在 0.2.2-rc.5 web profile 上照我们的步骤复测：停用后 404，再启用 200，日志无 duplicate；加了回归测试。

**现象**

在插件管理里停用 modlens 后，`/modlens/paste` 与 `/modlens/config` 两条路由没有撤掉，仍由已停用实例的处理器答话。再启用时，新实例注册同一路径撞上 duplicate，错误被 try/catch 吞成一条日志，于是此后答话的一直是旧实例 (旧配置、旧闭包)，直到重启宿主。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现：

1. 装上 modlens，确认两条路由在。
2. 插件管理里停用 modlens。`curl` `GET /modlens/config` (带宿主认证) 仍返回 200；作为对照，一个不存在的路径返回 404。
3. 再启用 modlens。日志里是 "route skipped" 告警，形如：

```
[modlens] paste-to-path route skipped: Error: webserver: duplicate exact route "/modlens/paste"
[modlens] settings card route skipped: Error: webserver: duplicate exact route "/modlens/config"
```

插件状态显示 ACTIVE，但两条路由仍是停用前登记的那一份处理器。

**原因**

dsh 的 `webServer.register(route)` 返回一个裸的 disposer，不会自动挂到调用方的 fiber 上；路径重复时直接抛错。modlens 两处都丢弃了这个返回值：

- `dsh/index.js:584` (`registerPasteRoute`)：

  ```js
  ctx.webServer.register({
    name: 'modlens-paste',
    kind: 'exact',
    path: '/modlens/paste',
    ...
  ```

- `dsh/index.js:2617` (`registerConfigRoute`，函数从 `:2616` 起)：同样直接 `ctx.webServer.register({ name: 'modlens-config', ... })`。

调用方在 `dsh/index.js:254-277` 的 `ctx.inject(['webServer'], (scope) => { try { ... } catch (error) { console.error(...) } })` 里，所以撞名错误只留下日志。

另外，`registerPasteRoute` 在 `dsh/index.js:578-583` 往插件根 ctx (`host`) 上 `host.on('llm/adapters-updated', ...)`，而这段代码在 webServer 的子 fiber 回调里执行：webServer 每重启一次，根 fiber 上就多一个监听器，旧的不会随 webServer 离开而撤掉。

**建议修法**

把路由的 disposer 交给 webServer 子 fiber (`scope`) 管理，监听器也挂在 `scope` 上：

```js
function registerPasteRoute(scope, host, ownProviders, config = {}) {
  ...
  scope.on('llm/adapters-updated', () => {
    topologyEpoch += 1
    verdicts.clear()
  })
  scope.effect(() => scope.webServer.register({
    name: 'modlens-paste',
    kind: 'exact',
    path: '/modlens/paste',
    handler: ...,
  }))
}

function registerConfigRoute(scope) {
  scope.effect(() => scope.webServer.register({
    name: 'modlens-config',
    ...
  }))
}
```

这样停用插件或 webServer 重启时路由随之撤掉，再启用时能正常登记。外层的 try/catch 也可以考虑去掉，让真正的撞名使子 fiber 失败，而不是只留一条日志。同作者的 modsearch 在 `dsh/index.js:1128` 已经是 `ctx.effect(() => ctx.webServer.register(route))` 的写法，可以直接照搬。
