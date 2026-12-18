# Han-1413141/dsh-cost-meter

- 包：dsh-cost-meter 1.9.85
- 提交到：https://github.com/Han-1413141/dsh-cost-meter/issues
- 最新核对 (2026-12-06)：npm 1.9.104；源码 Han-1413141/dsh-cost-meter@15a54e1 (2026-12-04)

---

## Issue 1：每次重载 cost-meter，web 服务提供者的 fiber 上都多留两个还原 effect

> 最新版核对：仍存在 (npm 1.9.104，源码 15a54e1)。代码从 `lib/native-search-billing.js` 挪到了 `lib/native-search-hooks.js`，写法不变。
> 已提交：https://github.com/Han-1413141/dsh-cost-meter/issues/643 (2026-12-06)。
>
> 回复 (2026-12-08 核对)：已修复关闭 (12-07)，没有留言。由 PR #646 (v1.9.105，多项合并) 关闭，PR 描述写了"卸载费用插件时释放原生网页搜索和抓取在服务提供者上登记的 Cordis effect"。

**现象**

cost-meter 每启用一次 (包括停用再启用、配置变更重载、被它依赖的服务重启引起的重跑)，提供 `web` 服务的那个插件的 fiber 上就多出两个 effect (`search`、`fetch` 各一个)。这些 effect 要等 web 服务的提供者自己卸载时才执行，在那之前一直持有旧 cost-meter 实例的闭包 (包装函数、`monitor`、账本引用)。cost-meter 重载越多，留下的越多。

读源码发现，未实际运行。

**复现**

1. 装上 cost-meter 和任一提供 `web` 服务的插件。
2. 在插件管理里把 cost-meter 停用再启用若干次 (web 插件不动)。
3. 查看 web 提供者 fiber 上的 effect 数：每次 cost-meter 启用都多 2 个，标签是 `cost-meter: web search observation`。

**原因**

`lib/native-search-hooks.js` 的 `observe` 包装 `web.search` / `web.fetch` 之后，把还原登记在传进来的 `webCtx` 上 (`:49-50`；1.9.85 打包产物里是 `lib/native-search-billing.js:422`)：

```js
methods.set(method, restore)
webCtx.effect(() => restore, 'cost-meter: web search observation')
```

`webCtx` 有三个来源，其中两个不是 cost-meter 自己的 ctx：`ctx.registry` 遍历得到的 `provision.ctx` (`:62-71`)，以及 `internal/service` 处理器里的 `this` (`:59-61`)。这两种情况下，effect 落在 web 提供者的 fiber 上。

cost-meter 自己卸载时，`:53-56` 的 effect 已经会把所有包装还原，所以挂在对方 fiber 上的那份是多余的：它在 cost-meter 卸载时不执行，执行时 (web 提供者卸载) 只是一个空操作，但在那之前一直占着内存。`webCtx.effect(...)` 的返回值也被丢弃了，没有机会提前撤掉。

**建议修法**

还原只挂在 cost-meter 自己的 ctx 上，已有的 `:53` 那个 effect 足够：

```js
const observe = (service, method = 'search') => {
  ...
  Object.defineProperty(web, method, { configurable: true, writable: true, value: wrapped })
  methods.set(method, restore)
  // 不再 webCtx.effect(...)：cost-meter 卸载时由下面统一还原
}
```

如果那个 effect 是为了在 web 提供者先卸载时清掉 `observations` 里对旧实例的记录，也可以保留它，但记下 `webCtx.effect(...)` 返回的 disposer，在 `:53` 的清理里一并调用。这样 cost-meter 卸载时挂在对方 fiber 上的那份也随之撤掉，不再累积：

```js
const undo = webCtx.effect(() => restore, 'cost-meter: web search observation')
methods.set(method, () => { undo() })   // undo 会执行 restore
```

---

## Issue 2：停用插件后 globalThis 上留下 `Symbol(dsh-cost-meter.billion-context.peers.v1)`

> 最新版核对：仍存在 (npm 1.9.104，源码 15a54e1)。
> 复核 (2026-12-06)：不建议提交。`peersKey` 单独放在 globalThis 上，正是为了在引用计数归零 (停用再启用、配置变更重载时旧实例先卸载) 之后保留握手记录，代码注释也这么写；下面的修法会让这些情形下的记录一并丢掉，与作者的意图冲突。而插件真正卸载后，留下的只是一个 Map，其中由本插件拉起的子进程的条目在子进程退出时由 `child.once('exit', done)` (`:104-106`) 删去，影响很小。
> 不提交：复核驳倒，见上。

**现象**

停用 cost-meter 后，`globalThis` 上的 `…billion-context.auto.v1` 与 `…billion-context.v1` 都被撤掉了，`…billion-context.peers.v1` 留了下来，里面是 billion-context 子进程的 origin → pid 表 (最多 128 项)。插件卸载后它一直留到宿主进程退出。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web profile) 上复现 (复现在 1.9.85 上做)：装上 cost-meter，记下 `Object.getOwnPropertySymbols(globalThis)`；在插件管理里停用，再看一次。`auto.v1` 与 `v1` 两个键消失，`peers.v1` 仍在。

**原因**

`lib/billion-context-auto.js:80-81` (`lib/bootstrap.js` 由 `src/bootstrap.js` 打包，含同一份代码)：

```js
// Keep only local handshake metadata across a cost-meter hot reload. No active hook survives disposal.
const origins = globalThis[peersKey] ??= new Map()
```

注释说明这是有意跨热重载保留的。但 `release` (`:157-162`) 在引用计数归零时只 `delete globalThis[key]`，没有处理 `peersKey`，所以插件真正卸载 (而不是重载) 时它也留下了。

**建议修法**

热重载时新实例会先加引用 (bootstrap 的 `setTimeout(release, 0)` 保证了这一点)，引用计数真正归零就说明没有实例在用了，可以一并清掉：

```js
function release(state) {
  if (--state.references > 0 || globalThis[key] !== state) return
  for (const dispose of state.subscriptions) dispose()
  if (state.prototype.spawn === state.wrapped) state.prototype.spawn = state.original
  delete globalThis[key]
  delete globalThis[peersKey]
}
```

---

未写成 issue 的观察：`web.search`/`fetch` 的还原只在"当前值仍是自己的包装"时才执行 (`lib/native-search-hooks.js:43-48`)，若之后另有插件再包装同一方法，cost-meter 卸载后它的包装会留在调用链里；目前没有看到别的插件这样做。
