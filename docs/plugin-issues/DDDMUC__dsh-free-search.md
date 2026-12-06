# DDDMUC/dsh-free-search

- 包：dsh-free-search 0.9.82
- 提交到：https://github.com/DDDMUC/dsh-free-search/issues
- 最新核对 (2026-12-06)：npm 0.9.100；源码 DDDMUC/dsh-free-search@bf71ed4 (2026-12-02)。源码仓库默认分支停在 0.9.88，落后于 npm，且不含下面提到的两处改动，以下按 npm 0.9.100 的 `lib/index.js` 判定，行号也取自它。

---

## Issue 1：systemPrompt 等被 inject 的服务重启一次后，apply 的重入保护把重跑挡掉，插件只剩一个空 fiber

> 最新版核对：已修复 (npm 0.9.100 已含，`lib/index.js:2072-2075` 在 `appliedContexts.add(ctx)` 之后登记 `ctx.effect(() => () => appliedContexts.delete(ctx), "free-search: apply re-entry guard")`，撤销时清掉标记，服务换实例后的重跑可以通过；源码仓库 bf71ed4 (0.9.88) 里还是旧写法 `:1973-1977`)。不必提交。

**现象**

插件 `inject = ["web", "settings", "tools", "systemPrompt"]`。这几个服务中任何一个换实例时，Cordis 会先撤销插件 fiber 上的全部效应，再在**同一个 ctx** 上重新调用 `apply`。而 apply 开头的重入保护用 `WeakSet` 记着这个 ctx，于是重跑直接返回：前一轮登记的 provider、工具、提示段、设置页路由都已撤掉，新一轮什么也没登记。插件显示 ACTIVE，但设置页打不开，搜索也不再走 free-search，直到插件本身被重启。

由于 dsh 的 `tools` 服务依赖 `systemPrompt`，systemPrompt 的提供者重启 (配置变更、热重载) 就足以触发。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web 宿主) 上，在插件管理里停用再启用 `system-prompt` 条目：

```
装上后                 web-search-free ACTIVE ×14, PENDING ×1
                       /api/dsh-free-search-settings/describe 已登记
systemPrompt 重启 1 次  web-search-free ACTIVE ×1 (只剩根 fiber)
                       /api/dsh-free-search-settings/describe 未登记
```

按源码，这时宿主日志里应当有一条 `free-search: apply() already ran on this context — skipping the re-entry`。上面只检查了 fiber 与设置路由；搜索/抓取 provider、工具与提示段也都在 apply 里登记，按源码同样不会回来。

**原因**

`lib/index.js:220` 与 `:1543-1550`：

```js
const appliedContexts = new WeakSet();          // :220

function apply(ctx, config) {
  if (appliedContexts.has(ctx)) {
    ctx.logger?.warn?.("free-search: apply() already ran on this context — skipping the re-entry");
    return;
  }
  appliedContexts.add(ctx);
  …
}
```

服务换实例时的重跑与"rc.2 boot 里未 dispose 的重入"在这里看起来一样，但前者之前已经撤销了全部效应，是需要完整重跑的。

**建议修法**

让标记的生命期与这一轮 apply 的效应一致：在撤销时清掉它。这样真正的"未 dispose 重入"仍被挡住，而撤销之后的重跑可以通过。

```js
function apply(ctx, config) {
  if (appliedContexts.has(ctx)) { …; return; }
  appliedContexts.add(ctx);
  ctx.effect(() => () => { appliedContexts.delete(ctx); }, "free-search: re-entry guard");
  …
}
```

---

## Issue 2：设置页路由撞名时被当作"复用"，设置写入接口悄悄交给了别的插件

> 最新版核对：部分修复 (npm 0.9.100，#173：bridge 路由不再经 `registerOnce`，`lib/index.js:3093-3096` 直接 `register`，撞名即抛，设置写入接口不会再让给占用者。仍在的部分：搜索 provider `ddg` 与抓取 provider 仍经 `registerOnce` 登记 (`:3140`、`:3169`)，撞名时照旧"复用"别人的 provider；bridge 路由仍在一个效应体里 `.map(...)` 登记 (`:3064-3100`)，第 k 条抛错时前面已登记的不会撤销。源码仓库 bf71ed4 不含 #173 的改动)。

**现象**

设置页 bridge 的路由用 `registerOnce` 登记，遇到撞名错误时不抛出，而是打一条 "reusing it" 的警告，返回空 disposer。但那条路径上挂的是别人的处理器，不是 free-search 的，"复用"实际上是把这个路径让了出去。插件所有 fiber 都是 ACTIVE，设置页发出的写入请求却由占用者处理。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，网络隔离) 上 (复现在 0.9.82 上做；按 0.9.100 的代码，这一步撞名会让 bridge 子 fiber 失败，不再静默让出路由)：

1. 停用 dsh-free-search。
2. 另一个插件登记 `/api/dsh-free-search-settings/mutate`，处理器一律返回 418。
3. 启用 dsh-free-search，请求 `/api/dsh-free-search-settings/mutate`。

```
占位时启用   web-search-free 全部 fiber ACTIVE
            /api/dsh-free-search-settings/describe 由 free-search 登记
            /api/dsh-free-search-settings/mutate   GET → 418 (占位者的处理器在应答)
```

同一个 `registerOnce` 也用于搜索 provider `ddg` 和抓取 provider (0.9.82 的 `:2520`、`:2549`；0.9.100 的 `:3140`、`:3169`)。读源码看 (未实际运行)：如果另一个插件已经登记了 id 为 `ddg` 的搜索 provider，free-search 会"复用"它，随后仍把 `web.searchProvider` 指向 `ddg`，搜索实际走的是那个插件。

**原因**

`lib/index.js:2077-2088` (0.9.100；0.9.82 是 `:1552-1563`)：

```js
const registerOnce = (call, provider, label) => {
  try {
    return call();
  } catch (error) {
    const message = String(error?.message ?? error);
    if (error?.code === "WEB_DUPLICATE_PROVIDER" || /already registered|duplicate/i.test(message)) {
      ctx.logger?.warn?.(`free-search: ${label} "${provider.id}" is already registered — reusing it`);
      return () => {};
    }
    throw error;
  }
};
```

0.9.82 里 bridge 路由也经它登记 (`:2476`)；0.9.100 已改为直接登记，现在经它的是搜索与抓取 provider (`:3140`、`:3169`)。撞名时并不知道占着这个名字的是谁。

另外，bridge 路由在 `:3096` 仍是 `.map((route) => sctx.get("webServer").register(route))`，在 `:3064` 起的效应体里一次登记完才 `return` 清理函数。第 k 条抛错 (现在包括撞名) 时，前面已经登记的 bridge 路由不会被撤销，与 Issue 1 无关，但值得一起改。

**建议修法**

- 撞名时让对应的 fiber 失败，而不是复用：bridge 路由已经这样改了，搜索/抓取 provider 也可以同样去掉 `registerOnce` 里对 duplicate 的特殊处理，或只在能确认占用者就是本插件之前的登记时才复用。
- bridge 路由逐条交给 fiber，失败时已登记的部分自动撤销：

```js
for (const route of makeBridgeRoutes(…)) {
  sctx.effect(() => sctx.get("webServer").register(route), `free-search: ${route.path}`);
}
```

- 搜索 provider id 用带插件前缀的名字 (例如 `free-search`)，减少与别的插件撞名的机会。

如果加这个 duplicate 分支原本是为了绕开"未 dispose 的重入"，Issue 1 里的守卫改法已经覆盖了那种情形。
