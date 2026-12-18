# dingminhua/dsh-connect-workbuddy

- 包：dsh-connect-workbuddy 5.31.0
- 提交到：https://github.com/dingminhua/dsh-connect-workbuddy/issues
- 最新核对 (2026-12-06)：npm 5.38.2；源码 dingminhua/dsh-connect-workbuddy@25fb845 (2026-12-05)
- 结论：都已修复，不必提交。

---

## Issue 1：Web 状态路由登记到一半失败时，前面的路由泄漏，插件在宿主重启前再也装不回去 (#86 的另一半)

> 最新版核对：已修复 (5.32.0 起，#323：`src/web-status.ts:2081-2114` 的 `route` 把每条路由各自交给 `ctx.effect(() => ctx.webServer.register(entry))`，挂在 webServer 子 fiber 上，第 k 条抛错时前面的路由随该 fiber 卸载而撤销；调用处 `src/index.ts:3482` 没有把异常 catch 掉)。不必提交。

**现象**

#86 修掉了"漏写某一行 dispose"，但同一处还有一个缺口：16 条 `/plugins/dsh-connect-workbuddy/*` 路由是在一个 `ctx.effect` 的效应体里逐条登记的，清理函数要等效应体跑完才返回。只要第 k 条登记失败 (例如路径已被占用，`webServer.register` 抛 `duplicate exact route`)，效应体在 `return` 之前就中断了，前 k−1 条没有人撤销。插件停用后它们仍由旧实例应答；撤掉占用者再启用，又会撞在自己留下的路由上，卡片的状态路由全部不可用，直到宿主重启。也就是说，#86 描述的"热重载时重复注册同一路径，后面的路由全部注册不上"在这条路径上仍然可能出现。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web 宿主，网络隔离) 上复现。用另一个插件先占住第 2 条路由 `/plugins/dsh-connect-workbuddy/account-credits`：

1. 停用 dsh-connect-workbuddy，另一个插件登记 `…/account-credits`。
2. 启用 dsh-connect-workbuddy，再停用。
3. 撤掉占位，再启用。

```
撞名后启用        webServer 子 fiber FAILED (duplicate exact route ".../account-credits")
再停用后          /plugins/dsh-connect-workbuddy/usage 仍登记，HTTP 200 {"status":"signed-out",…} (旧实例在应答)
撤掉占位再启用    FAILED: duplicate exact route "/plugins/dsh-connect-workbuddy/usage"
```

另外，在第 2 步之后重启 webServer：泄漏的那条随旧路由表消失，但失败的子 fiber 不会自己重跑，结果 16 条一条都不在，要再重启一次插件才恢复。

**原因**

`lib/index.js:13225-13890`，`registerWorkBuddyStatusRoute`：

```js
ctx.effect(() => {
  const disposers = [];
  const route = (entry) => {
    disposers.push(ctx.webServer.register(entry));   // 第 k 次在这里抛错
  };
  // … endpointRegion(...) / raw(...) 共 16 次
  return () => {                                      // :13886，抛错时走不到
    for (const dispose of disposers) dispose();
  };
}, "dsh-connect-workbuddy: Web status route");
```

Cordis 要拿到效应体的返回值才知道怎么撤销；效应体中途抛错，它什么也拿不到。`webServer.register` 返回的是普通函数，不会随 fiber 自动撤销。

**建议修法**

保留"注册时自动收好 disposer"的思路，只是把每条路由各自交给 `ctx.effect`，而不是在一个效应体里收集。`ctx` 这里是 `ctx.inject(["webServer"], (webCtx) => …)` (`:15272`) 传进来的 `webCtx`，可以直接这样写：

```js
function registerWorkBuddyStatusRoute(ctx, deps) {
  const route = (entry) => {
    ctx.effect(() => ctx.webServer.register(entry), `dsh-connect-workbuddy: ${entry.path}`);
  };
  // raw / endpointRegion / 各条路由的定义不变
}
```

这样第 k 条失败时，前面已经登记的路由随这个 `webServer` 子 fiber 一起撤销；失败本身仍让子 fiber 进入 FAILED，看得到原因。"新加路由忘了加卸载"这一类错误同样不可能再发生。

如果希望在 `ctx.effect` 外层保留一个统一的效应体，也可以在里面用 `try/catch`：抛错时先把 `disposers` 里已有的逐个调用掉，再重新抛出。
