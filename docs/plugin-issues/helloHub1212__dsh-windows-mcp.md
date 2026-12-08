# helloHub1212/dsh-windows-mcp

- 包：dsh-windows-mcp 0.2.11
- 提交到：https://github.com/helloHub1212/dsh-windows-mcp/issues
- 最新核对 (2026-12-06)：npm 0.2.19；源码 helloHub1212/dsh-windows-mcp@334506b (2026-12-05)

---

## Issue 1：停用插件后 6 条 `/dsh-windows-mcp/*` 路由仍由旧实例应答，再启用时新实例一条也登记不上

> 最新版核对：已修复 (0.2.13 起，`lib/index.js:1853-1858` 的 `registerRoute` 把每条路由的登记交给 `scoped.effect(register, ...)`，停用时随 fiber 撤销；新增的 `/welcome` 也走这条路)。不必提交。

**现象**

在插件管理里停用 dsh-windows-mcp 之后，`/dsh-windows-mcp/state`、`/prepare`、`/prepare/cancel`、`/bridge`、`/update`、`/settings` 这 6 条路由没有撤掉，仍由已经卸载的那个实例的处理器应答。再启用时，新实例登记这 6 条路由全部撞名 (`duplicate exact route`)，错误被插件 catch 成一条警告，fiber 却显示 ACTIVE。之后请求一直由旧实例的闭包处理 (旧的 `settings`、`updater`、授权表)，直到宿主重启。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web 宿主) 上复现：

1. 装上 dsh-windows-mcp，GET `/dsh-windows-mcp/state`。
2. 在插件管理里停用 `windows-mcp-plugin`，再 GET 同一路由。
3. 再启用，看路由上挂的处理器。

```
装上后       fibers ACTIVE ×5；/dsh-windows-mcp/state 已登记 (处理器 #1)，GET → 200 {"enabled":null,"scope":"session",…}
停用后       fibers DISPOSED；/dsh-windows-mcp/state 仍登记 (处理器 #1)，GET → 200 {"enabled":null,…}
对照         一个不存在的路由 GET → 404
再启用后     fibers ACTIVE ×5；/dsh-windows-mcp/state 仍是处理器 #1 (同一个函数对象)
```

正确撤掉的路由在停用后应当像对照那样返回 404。

**原因**

`lib/index.js:1409-1414`，`registerStateRoute` 里 6 次 `register` 的返回值都被丢弃：

```js
scoped.webServer.register({ kind: "exact", path: STATE_ROUTE, handler: guarded(handler) });
scoped.webServer.register({ kind: "exact", path: PREPARE_ROUTE, handler: guarded(prepareHandler) });
// … BRIDGE_ROUTE、UPDATE_ROUTE、SETTINGS_ROUTE 同样
```

dsh 的 `webServer.register` 返回一个普通的 disposer 函数，不会随调用方的 fiber 自动撤销 (与 `tools.register`、`ctx.on` 不同)，只有调用它才会撤掉路由。外层的 `try { … } catch (error) { warn(...) }` (`:1415-1417`) 又把再启用时的撞名错误变成了警告。

**建议修法**

每登记一条就把它的 disposer 交给 fiber。插件里展开工具那一段 (`:722`、`:958`) 已经是这样写的，路由照做即可：

```js
const routes = [
  { kind: "exact", path: STATE_ROUTE, handler: guarded(handler) },
  { kind: "exact", path: PREPARE_ROUTE, handler: guarded(prepareHandler) },
  { kind: "exact", path: PREPARE_CANCEL_ROUTE, handler: guarded(cancelHandler) },
  { kind: "exact", path: BRIDGE_ROUTE, handler: guarded(bridgeHandler) },
  { kind: "exact", path: UPDATE_ROUTE, handler: guarded(updateHandler) },
  { kind: "exact", path: SETTINGS_ROUTE, handler: guarded(settingsHandler) },
];
for (const route of routes) {
  scoped.effect(() => scoped.webServer.register(route));
}
```

`ctx.effect(() => dispose)` 在登记的同时就记下了逆操作，所以中途某一条失败时，前面已登记的也会随 fiber 撤销。另外建议不要把撞名错误 catch 成警告：让这个 `inject` 子 fiber 失败，插件管理里就能看到原因，而不是显示 ACTIVE 却没有路由。

---

## Issue 2：停用插件后，它挂在各个 agent 上的 `tools.restrict` 不撤

> 最新版核对：仍存在 (npm 0.2.19，源码 334506b)。
> 已有相关 issue：#7 / #10 (closed，`tools/change` 自触发递归留下孤儿 deny 掩码，已由 PR #6 修复；来源不同，不是重复)。
> 已提交：https://github.com/helloHub1212/dsh-windows-mcp/issues/26 (2026-12-06)。
>
> 回复 (2026-12-08 核对)：已修复关闭 (12-07)：0.2.20，`registerToolGate()` 登记一个插件级 effect，先置 `disposed` 再逐个撤销各 agent 的限制。维护者确认分析与修法次序都对。

**现象**

插件对每个 agent 调 `tools.restrict({ deny })` 隐藏桌面工具，句柄存在 `registerToolGate` 的私有 Map `applied` 里，只在 `agent/disposed` 时释放。插件本身被停用或卸载时，没有任何地方释放这些句柄，所以已有会话的 agent 上的限制一直留着。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5) 上复现：

1. 装上插件，新建一个 agent a1 (默认未授权 Computer Use，a1 中看不见 `windows_desktop`，这是预期的)。
2. 在插件管理里停用 `windows-mcp-plugin`。
3. 另登记一个同名的 `windows_desktop` 工具 (模拟之后任何同名工具出现)，看 a1 的工具视图。

```
a1 出现后                    a1 看不见 windows_desktop   (预期)
停用插件，再登记同名工具后    a1 仍看不见 windows_desktop (限制还在 a1 上)
```

读源码推断 (未实际运行) 的后果：停用再启用插件后，新实例的 `applied` 是空的，会在同一个 agent 上再叠一层限制，而旧的那层没人能撤。这样即使在这个会话里打开 Computer Use 开关，旧的那层仍然把 `mcp__windows__*` 工具挡着，要新开会话才行。这和 `lib/index.js:866-874` 注释里描述的"孤儿 deny mask 让工具回不来"是同一类现象，只是来源不同。

**原因**

`lib/index.js:779-981` (`registerToolGate`；0.2.11 打包产物里是 `:442-566`)：

```js
const applied = new Map();                                       // :781
// …
applied.set(agent, { key, dispose: scoped.restrict({ deny }) }); // :892
// …
hook("agent/disposed", (payload) => {                            // :934
  release(payload?.agent);
  live.delete(payload?.agent);
});
```

限制挂在 agent 的上下文上，不在本插件的 fiber 上，所以插件卸载时 Cordis 不会替你撤；`registerToolGate` 也没有登记自己的清理。

**建议修法**

在 `registerToolGate` 里登记一个插件级的清理，卸载时释放所有句柄。要先关掉门控本身：`release()` 撤销限制时宿主会同步发出 `tools/change`，而本插件的 `tools/change` 监听 (`:955`) 在这时未必已经撤掉，它会调 `reapply()` 把限制重新加回去：

```js
let disposed = false;
// applyToAgent() 开头加一行：if (disposed) return;
ctx.effect(() => () => {
  disposed = true;
  reapplyToolGate = null;
  for (const agent of [...applied.keys()]) release(agent);
  live.clear();
});
```

---

未写成 issue 的观察：路由处理器里起的 `uv tool install` 子进程与 PowerShell 进程扫描只受超时约束，不随插件卸载结束；安装器用 `writeFileSync` 直接改写 profile 的 `cordis.patch.yml`。这两点没有在真实宿主上看到具体后果，未单独成条。
