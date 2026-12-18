# liguobao/ds-harness-remote

- 包：ds-harness-remote 0.6.7
- 提交到：https://github.com/liguobao/ds-harness-remote/issues
- 最新核对 (2026-12-06)：npm 0.6.9；源码 liguobao/ds-harness-remote@175c14a (2026-12-06，`packages/plugin` 为 0.6.10，尚未发布)

---

## Issue 1：webServer 晚于插件出现时插件整体激活失败；webServer 重启一次后 `/ds-harness-remote` 控制接口消失

> 最新版核对：已修复 (npm 0.6.9 已含；控制路由改由 `packages/plugin/src/index.ts:600-669` 的 `mountControlRoute` 挂载：webServer 不在时先登记仅 RPC 的路由，`ctx.inject(['webServer'], …)` 子 fiber 在 webServer 出现、换实例时随之撤换 HTTP 前缀路由；激活流程里对 webServer 的直接读取改成了不抛错的 `safeGetService(ctx, 'webServer')`)。不必提交。另：`src/index.ts:394` 仍有一处 `ctx.get('webServer')`，是在转发请求时才读端口，webServer 不在时这一次转发会抛错而不是走 `:50` 的 503 分支，影响很小，未单独成条。

**现象**

插件在激活时 `ctx.get("webServer")` 读一次，但 `webServer` 不在任何 `inject` 列表里。由此有两种情况：

- **webServer 晚到** (例如它的条目在插件之后才启用)：`activateWhenCarrierReady` 直接以 `cannot get property "webServer" without inject` 失败，13 个 `remote_*` 工具、`dshRemote` 服务和控制路由都不登记；webServer 出现之后也不会恢复。
- **webServer 重启一次** (配置变更、热重载、或连带 webStartup 重启)：旧路由随旧的 webServer 一起没了，插件不会重新登记 `/ds-harness-remote` 前缀路由。Web 面板里的 Remote 入口读状态、改服务器等都走这个前缀，于是全部 404；插件所有 fiber 仍是 ACTIVE，看不出异常。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，网络隔离) 上，在插件管理里停用再启用 `webserver` 条目：

| 时刻 | fiber | `/ds-harness-remote` 前缀路由 | remote_* 工具 | `dshRemote` |
|---|---|---|---|---|
| 装上后 | 5 个 ACTIVE | 1 条 | 13/13 | 有 |
| webServer 重启后 | 5 个 ACTIVE | **0 条** | 13/13 | 有 |
| webServer 停用期间启用插件 | `activateWhenCarrierReady` FAILED: `cannot get property "webServer" without inject` | — | **0/13** | **无** |
| 再启用 webServer | 同上，不恢复 | **0 条** | **0/13** | **无** |
| 重启插件后 | 5 个 ACTIVE | 1 条 | 13/13 | 有 |

**原因**

`dist/index.js:112813` 的 `ctx.inject(["settings", "connection", "typertGateway"], activateWhenCarrierReady)` 不含 webServer，但回调里 (`:112769`) 和 `activate` 里 (`:112830`) 都直接读它：

```js
const activateWhenCarrierReady = async (runtimeContext) => {
  const gateway = runtimeContext.get("typertGateway");
  const connection = runtimeContext.get("connection");
  const webServer = runtimeContext.get("webServer");      // :112769
  …
};
// activate(ctx, …)
const webServer = ctx.get("webServer");                   // :112830
// …
const disposeControl = controlRuntime?.register(connection, webServer);   // :113086
```

webServer 不在时 Cordis 对未声明的服务访问直接抛错；webServer 在时能读到，但它换实例不会让这个 fiber 重跑，`registerControlRoute` (`:84785`) 登记在旧实例上的路由随之消失。

**建议修法**

控制路由单独放进一个依赖 webServer 的子 fiber，主激活流程不读 webServer。这样 webServer 晚到、重启都只影响这条路由，不会让远程运行时整个重启：

```js
// activate 里，controlRuntime 建好之后
if (controlRuntime !== undefined) {
  ctx.inject(["webServer"], (webCtx) => {
    webCtx.effect(() => controlRuntime.register(connection, webCtx.get("webServer")),
      "ds-harness-remote control route");
  });
}
```

`activateWhenCarrierReady` 里给 pending control 用的那一处也同样处理；`:112769`、`:112830` 两处直接读取去掉，或改为 `ctx.get("webServer", false)` 这种不抛错的可选读取 (插件在 `:112965` 已经这样用过)。

---

## Issue 2：与 dsh-remote 同装时 `dshRemote` 总是拿不到，冲突只记一条警告；dsh-remote 停用后也不会接手

> 最新版核对：已在源码修复，尚未发布 (源码 175c14a 把服务名改为 `dsHarnessRemote` / `dsHarnessRemoteClient`，见 `packages/plugin/src/index.ts:434-456`、`:484`、`:513`；npm 最新 0.6.9 仍 `ctx.provide("dshRemote", …)`，`dist/index.js:121995-121997`)。冲突时仍只记一条 warn，但改名后不再与 dsh-remote 撞名。

**现象**

dsh-remote (flymysql/dsh-remote 1.3.1) 也 `ctx.provide('dshRemote', …)`，提供的是它自己的 apiVersion 1 接口，与本插件的运行时对象形状不同。两者同装时：

- 本插件的 provide 排在一段异步激活之后，在我们的环境里两种安装次序下都比 dsh-remote 慢，于是总是收到 `SERVICE_PROVIDE_CONFLICT`，只记一条 warn，然后照常运行；
- 用户之后停用 dsh-remote，`dshRemote` 变成无人提供，本插件所有 fiber 仍是 ACTIVE，但不会补上，直到本插件重启。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，网络隔离) 上，先装 ds-harness-remote 再装 dsh-remote (反过来的次序结果相同)：

| 时刻 | `dshRemote` 的提供者 | ds-harness-remote |
|---|---|---|
| 同装落定后 | dsh-remote (本插件日志一条 `SERVICE_PROVIDE_CONFLICT`) | 5 个 fiber ACTIVE |
| 停用 dsh-remote 后 | **无** | 5 个 fiber 仍 ACTIVE |
| 再重启 ds-harness-remote 后 | ds-harness-remote | — |

**原因**

`dist/index.js:113009-113026`：

```js
const syncOptionalService = (serviceName, value, owned) => {
  try {
    if (serviceName === "dshRemote") {
      if (owned) ctx.dshRemote = value;
      else ctx.provide("dshRemote", value);
    } …
    return true;
  } catch {
    logger2.warn("failed to provide remote service", { service: serviceName, code: "SERVICE_PROVIDE_CONFLICT" });
    return false;
  }
};
```

失败后只在 `replaceServer` 里再试一次 (`:113054`)，名字空出来时没有任何东西触发重试。

**建议修法**

- 最直接的是换一个带本项目前缀的服务名 (例如 `dsHarnessRemote`)，两个接口本来就不兼容，共用一个名字时消费者拿到哪一个取决于时序；
- 如果确实想沿用 `dshRemote` (例如与 dsh-remote 约定兼容的接口)，请与对方协调由谁提供；
- 冲突时不要只记 warn：把 provide 放进单独的子 fiber、冲突时让它失败，插件管理里就能看到原因。

我们也在 dsh-remote 那边提了对应的 issue。

---

未写成 issue 的观察：`globalThis[Symbol.for("ds-harness-remote.hmr-safe-settings-pump")]` (`dist/index.js:112000-112033`) 在插件停用后仍在 (真实宿主上确认)，它是为跨热重载保留设置写入顺序而有意放在全局的，只有一个空闲的 Promise 循环，没有计时器或句柄，所以没有单独成条。插件默认连接外部服务器并注册设备是功能本身，不在此列。
