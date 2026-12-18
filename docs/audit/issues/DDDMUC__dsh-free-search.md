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

## Issue 2：#173 的遗留：bridge 路由中途抛错时前面已登记的不撤销；搜索/抓取 provider 撞名仍被当作"复用"

> 最新版核对：部分修复 (npm 0.9.100，#173：bridge 路由不再经 `registerOnce`，`lib/index.js:3093-3096` 直接 `register`，撞名即抛，设置写入接口不会再让给占用者。仍在的部分：bridge 路由仍在一个效应体里 `.map(...)` 登记 (`:3064-3100`)，第 k 条抛错时前面已登记的不会撤销；搜索 provider `ddg` 与抓取 provider 仍经 `registerOnce` 登记 (`:3140`、`:3169`)。源码仓库 bf71ed4 不含 #173 的改动)。
> 已有相关 issue：#173 (closed，本条是它的遗留：#173 第二节的第二条建议 (逐条 `sctx.effect` 登记) 没有落实；provider 的"复用"维护者在 #173 的回复里认为可接受，理由是"撞名通常是自己上一轮的登记"，下面说明为什么这个情形不会出现)。提交时宜作为 #173 的跟进，正文开头引用 #173。
> 已提交：https://github.com/DDDMUC/dsh-free-search/issues/194 (2026-12-06)。
>
> 回复 (2026-12-09 核对)：**已修复关闭** (12-08)。维护者 12-08 回复：前两项在 1.0.0 修了 (bridge 路由逐条经 `sctx.effect` 登记；provider 撞名不再 warn-and-reuse，改为直接抛错)，附 `tools/assert-registration-atomicity.mjs` 与破坏性验证；第三项 provider id 改名没做，因为 `searchProvider: ddg` 已写进用户的 `cordis.patch.yml`，改名要迁移。问我们要不要一起做。12-08 我们回复：同意不改名，可以关闭 (https://github.com/DDDMUC/dsh-free-search/issues/194#issuecomment-7512964407)。

#173 修好之后 (0.9.92 起)，还剩两处。

**一、bridge 路由中途抛错时，前面已登记的路由不会撤销**

`lib/index.js:3064-3100` (0.9.100)：

```js
sctx.effect(() => {
  const disposers = makeBridgeRoutes(…).map((route) => sctx.get("webServer").register(route));   // :3096
  return () => {
    for (const dispose of disposers) dispose();
  };
}, "free-search: settings bridge");
```

dsh 的 `webServer.register` 是一个普通的表操作，返回 disposer，不挂在调用者的 fiber 上 (`packages/host/webserver/src/index.ts` 的 `register`)。现在撞名会抛错 (这正是 #173 想要的)，但第 k 条抛错时，`.map` 中断，清理函数没有返回，前 k-1 条路由就留在 webServer 上，没有人撤销。之后 free-search 再启用 (例如占用者让出了路径)，这 k-1 条会和自己上一轮留下的登记撞名，bridge 再也起不来，直到宿主重启。

建议逐条交给 fiber，失败时已登记的部分随 fiber 一起撤销：

```js
for (const route of makeBridgeRoutes(…)) {
  sctx.effect(() => sctx.get("webServer").register(route), `free-search: ${route.path}`);
}
```

**二、搜索/抓取 provider 撞名仍被当作"复用"**

`:3140`、`:3169` 仍经 `registerOnce` (`:2077-2088`) 登记，撞名时打一条 "reusing it" 的警告，返回空 disposer。

#173 里的理由是：撞名通常是自己上一轮的登记。但 dsh 的 `ctx.web.registerSearchProvider` / `registerFetchProvider` 是经调用者的 `ctx.effect` 登记的，随调用者的 fiber 一起撤销 (`packages/web/web/src/index.ts` 的 `registerProvider`)。所以：

- 正常重跑 (服务换实例、插件重载) 前，上一轮的 provider 已经撤销，不会撞名；
- 没撤销就重入的情形，已经被 apply 开头的守卫挡住，走不到这里。

剩下能撞上的，只有另一个插件登记了同名的 provider。读源码看 (未实际运行)：如果另一个插件已经登记了 id 为 `ddg` 的搜索 provider，free-search 会"复用"它，随后的接管 (`:3213` 起) 仍把 `web.searchProvider` 设成 `ddg`，搜索实际走的是那个插件，free-search 的设置页和引擎配置都不起作用，用户看到的只有一条警告。

建议：

- 去掉 `registerOnce` 里对 duplicate 的特殊处理，撞名就让 apply 失败，和 bridge 路由一样在插件列表里可见；
- 搜索 provider 的 id 换成带插件前缀的名字 (例如 `free-search`)，减少与别的插件撞名的机会 (已经写进用户配置的 `searchProvider: ddg` 要一并迁移，`:1015` 处按 `ddg` 判断的清理逻辑也要跟着改)。
