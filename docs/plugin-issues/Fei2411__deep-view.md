# Fei2411/deep-view

- 包：deep-view 0.1.2
- 提交到：https://github.com/Fei2411/deep-view/issues
- 最新核对 (2026-12-06)：npm 0.1.2 (没有新版)；源码 Fei2411/deep-view@4c8bc4a (2026-11-04)

---

## Issue 1：`show_view` 被占时插件显示正常但没有工具；占用方离开后也不会补登记

> 最新版核对：仍存在 (npm 0.1.2，源码 4c8bc4a)。

**现象**

README 已经说明：与旧版 DS Bot 同装时，`show_view` 被它先登记，Deep View 的工具不生效。实际使用中还有两点不太容易察觉：

1. 插件在插件管理里仍是正常 (ACTIVE) 状态，只有日志里一条 warn，用户看不出 Deep View 缺了工具。
2. 之后把旧版 DS Bot 停用或升级，`show_view` 空出来了，Deep View 也不会自己登记上，要手动重启 deep-view 才恢复。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现，用一个占位插件先登记全局 `show_view`：

```
装上后                 工具 1/1，/api/deep-view 路由 1，session/event 监听器 1，ACTIVE
show_view 被占时启用    ACTIVE；工具是占位插件的那个 (撞名被 try/catch 吞掉，只有 warn)
占位插件停用后          工具 0/1，deep-view 仍 ACTIVE
重启 deep-view 后       工具 1/1
```

照做：装上旧版 DS Bot (0.2.3 及以前) 与 deep-view，再停用 DS Bot，看 agent 的工具列表里有没有 `show_view`。

**原因**

`src/host/install.js:78-82`：

```js
try {
  ctx.tools.register(showViewTool)
} catch (error) {
  ctx.logger?.warn('deep-view: another plugin already provides show_view globally; Deep View\'s tool is off. (%s)', error?.message ?? error)
}
```

撞名的异常被吞掉，`apply` 照常完成，插件状态看起来与正常时一样。这次登记只在 `apply` 时做一次，之后没有任何东西会让它重试。

**建议修法**

把工具单独放进一个子插件，撞名时只让这个子 fiber 失败，路由和监听器照常工作，失败本身在插件管理里看得见：

```js
export function install(ctx, config) {
  ctx.plugin({
    name: 'deep-view-tool',
    apply(toolCtx) {
      toolCtx.tools.register(showViewTool)   // 撞名直接抛，由这个子 fiber 承担
    },
  })
  ctx.on('session/event', ...)
  ...
}
```

这样做不会让工具在占用方离开后自动回来 (Cordis 不重试失败的 fiber)，但用户至少能在插件管理里看到 deep-view 有一部分失败，知道需要重启它。若要自动恢复，可以在 `tools` 的变更事件上检查 `show_view` 是否空出来，再在子插件里重新登记。

---

未写成 issue 的观察：工具执行时 `ctx.get('agents')` 读的是未 inject 的服务 (`src/host/install.js:36`)，有空值兜底，可以考虑改成可选 inject。
