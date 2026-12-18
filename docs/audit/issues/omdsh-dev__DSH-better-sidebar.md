# omdsh-dev/DSH-better-sidebar

- 包：dsh-better-sidebar 0.33.0
- 提交到：https://github.com/omdsh-dev/DSH-better-sidebar/issues
- 最新核对 (2026-12-06)：npm 0.33.0；源码 omdsh-dev/DSH-better-sidebar@f035f4b (2026-12-04，`package.json` 已是 0.34.0-alpha.3，未发布到 npm)

---

## Issue 1：停用或卸载插件后，侧聊创建/恢复的 agent 仍在宿主里存活，直到进程退出

> 最新版核对：仍存在 (npm 0.33.0，源码 f035f4b)。

**现象**

读源码发现，未实际运行。侧聊每开一个线程，就在宿主里 `agents.create` 或 `agents.resume` 一个 agent。这些 agent 只有收到浏览器发来的 `sidechat.dispose` 请求才会释放。插件被停用、卸载或热重载时，已开的侧聊 agent 不会被释放：它们仍以活的 agent 留在宿主里、占着各自的会话，直到宿主进程退出。插件卸载后浏览器端的侧聊面板也没了，用户没有办法再关掉它们。

**复现**

1. 在 dsh web 里打开侧栏，开一两个侧聊线程，发一条消息让它开始回答。
2. 在插件管理里停用 dsh-better-sidebar。
3. 在宿主里查看 agent 列表：按源码，侧聊的 agent 应当仍在。

**原因**

`src/sidechat-routes.ts:164`，句柄的 disposer 存在模块级 Map 里：

```ts
/** Per-activation disposers of created thread agents (the dispose route
 *  releases them; the session and its history always stay persisted). */
const threadDisposers = new Map<string, () => Promise<void>>()
```

创建与恢复时登记 (`src/sidechat-routes.ts:852`、`:586`)：

```ts
handle = await agents.create(options)
threadDisposers.set(childId, () => handle.dispose())
```

唯一的释放点是 `sidechat.dispose` 路由 (`src/sidechat-routes.ts:949-964`)。插件卸载时，`src/index.ts:1492-1493` 只 `sidechatLifetime.abort()`，这会拒绝新请求、取消进行中的 resume，但不碰 `threadDisposers` 里已建好的 agent；除了 `sidechat.dispose` 之外没有别的地方调用这些 disposer。

**建议修法**

在插件的总拆除里释放本次挂载建出的侧聊 agent，并把 Map 收进 `buildSidechatApi` 的闭包 (每次挂载一张表)：

```ts
export function buildSidechatApi(ctx, live, resolved, signal) {
  const threadDisposers = new Map<string, () => Promise<void>>()
  signal?.addEventListener('abort', () => {
    for (const flight of resuming.get(ctx)?.values() ?? []) flight.cancel()
    const pending = [...threadDisposers.values()]
    threadDisposers.clear()
    void Promise.allSettled(pending.map(dispose => dispose()))
  }, { once: true })
  ...
}
```

会话与历史本来就持久化，下次启用时 `resumeThread` 会从日志冷恢复 (`src/sidechat-routes.ts:570`)，所以卸载时释放 agent 不丢数据。若希望 `ctx.effect` 能等释放完成，也可以让 `src/index.ts` 里那条 effect 的 disposer 返回上面这个 `Promise.allSettled`。`pendingSnapshots`、`threadModelRefs` 两个模块级 Map (`src/sidechat-routes.ts:169,178`) 同理可以收进闭包。(行号取自源码 f035f4b；npm 0.33.0 打包后在 `lib/index.js:7408,7736,7922,7995,10212-10216` 一带。)

---

未写成 issue 的观察：`settings` 子 fiber 回调里的 `settings.configure` 效应登记在父 `ctx` 上而非子 ctx (`src/index.ts:1357-1360`)，settings 重启时会叠一份；客户端引用片段源的登记状态在模块级 (`src/client/selection-quote.ts:270-277`)。两者对用户的具体影响未核实。
