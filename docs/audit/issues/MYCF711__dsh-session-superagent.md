# MYCF711/dsh-session-superagent

- 包：dsh-session-superagent 0.10.12
- 提交到：https://github.com/MYCF711/dsh-session-superagent/issues
- 最新核对 (2026-12-06)：npm 2.0.117；源码 MYCF711/dsh-session-superagent@102000c (2026-12-06)

---

## Issue 1：停用插件后 globalThis 上留下 3 个 Symbol 槽；路由表与定时器表跨实例共享

> 最新版核对：仍存在 (npm 2.0.117，源码 102000c)。另外新增了第四个常驻槽 `Symbol.for('dsh-session-superagent.modularOutboxHosts')` (`lib/index.js:1100-1101`)。

**现象**

在插件管理里停用 dsh-session-superagent 之后，进程的 `globalThis` 上仍留着插件建的三个槽：

- `Symbol.for('dsh-session-superagent.timers')`
- `Symbol.for('dsh-session-superagent.inFlight')`
- `Symbol.for('dsh-session-superagent.activeRoutes')`

如果启动时发生过路由撞名，还会多一个 `Symbol.for('dsh-session-superagent.routeGeneration')`。槽里的内容在停用时被清空了，但槽本身一直留到宿主进程退出。2.0.117 起模块顶层还会再建一个 `Symbol.for('dsh-session-superagent.modularOutboxHosts')`。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现 (复现在 0.10.12 上做)：装上插件，记下 `Object.getOwnPropertySymbols(globalThis)`；在插件管理里停用，再看一次。三个槽在停用前后都在；对照的空宿主 (不装本插件) 里没有这三个键。

**原因**

`lib/index.js:379-389` 在模块顶层把三张表挂到 `globalThis` 上 (`lib/index.js:1100-1101` 另挂一张 `runtimeOutboxHosts`)：

```js
const sharedTimers = (globalThis[TIMERS_KEY] ||= new Map())
const sharedInFlight = (globalThis[INFLIGHT_KEY] ||= new Set())
...
const activeRoutes = (globalThis[ROUTES_KEY] ||= [])
```

注释说明这是为了让新实例能清掉旧实例没撤掉的路由和定时器 (`lib/index.js:4438-4447`，新实例在 `registerRoutes` 开头把 `activeRoutes` 里所有 disposer 都调一遍、把共享的 `timers` 全部清掉)。但同一个文件里，`teardown` 已经同时经 `ctx.effect` 和 `ctx.on('dispose')` 登记 (`lib/index.js:5576-5590`)，停用时路由、定时器都会被撤掉，跨实例的接力已经没有必要。

共享的代价是两个实例会互相影响：旧实例的 `teardown` 如果晚于新实例的启动执行 (源码里 W5 的注释已经提到这个情况，`lib/index.js:4444-4445` 写明"暂缓")，`activeRoutes.length = 0` 和清 `timers` 清的是新实例的东西，因为两边拿到的是同一张表。

**建议修法**

既然撤销已经挂在 fiber 上，可以把这三张表改回每个实例自己的局部变量，不再挂到 `globalThis`：

```js
export function apply(ctx, config) {
  const timers = new Map()
  const inFlight = new Set()
  const routes = []
  ...
  ctx.effect(() => () => {
    for (const dispose of routes.splice(0)) { try { dispose() } catch {} }
    for (const handle of timers.values()) clearInterval(handle)
    timers.clear()
  })
}
```

每条路由也可以直接写成 `ctx.effect(() => httpServer.register(options))`，由 fiber 负责撤销。路由撞名换前缀重放的逻辑 (`routeGeneration`) 在这种写法下也不再需要：停用时路由一定被撤掉，再启用不会撞上自己。如果确实要保留跨实例的状态，至少在最后一个实例的 disposer 里 `delete globalThis[KEY]`。

---

## Issue 2：停用插件后，首轮错峰的一次性定时器仍会触发一次轮询

> 最新版核对：仍存在 (npm 2.0.117，源码 102000c)。

**现象**

启用插件 (或宿主启动) 后的头几秒内停用插件，已启用的 watcher 仍会在停用之后各跑一轮 `pollOnce`，用的是已经 dispose 的 `ctx`。

读源码发现，未实际运行。

**复现**

1. 准备至少一个 enabled 的 watcher。
2. 启用插件，在 5 秒内到插件管理里停用。
3. 观察：停用之后该 watcher 仍会请求一次仓库 API，`tick` 的 `finally` 里 `persistEntry(entry)` 也会再写一次 `state.json`。

**原因**

`startWatcher` 给每个 watcher 先排一个 0~5 秒的一次性定时器，存在每实例的 `bootTimers` 里 (`lib/index.js:4333-4336`)：

```js
const boot = setTimeout(() => { bootTimers.delete(entry.id); bootArmed.delete(entry.id); tick() }, firstDelay)
boot.unref?.()
bootTimers.set(entry.id, boot)
bootArmed.set(entry.id, boot)
```

`stopWatcher` 会清 `bootTimers` (`:4346-4347`)，`registerRoutes` 开头也会清本实例的 (`:4448-4449`)，但停用时执行的 `teardown` (`lib/index.js:5576-5585`) 只清了 `timers`、路由、唤醒队列和 `sweepHandle`，没有清 `bootTimers`。`tick` 开头的 `isEnabled(entry)` 看的是 watcher 自己的开关，停用插件不会改它，挡不住这一轮。

**建议修法**

在 `teardown` 里补上：

```js
for (const handle of bootTimers.values()) { try { clearTimeout(handle) } catch {} }
bootTimers.clear()
```

---

未写成 issue 的观察：工具名 `github`、`repo_here` 是通用名，与别的插件同装时有撞名的可能，可以考虑加前缀。
