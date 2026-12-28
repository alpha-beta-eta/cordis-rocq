# flymysql/dsh-remote

- 包：dsh-remote 1.3.1
- 提交到：https://github.com/flymysql/dsh-remote/issues
- 最新核对 (2026-12-06)：npm 1.6.7；源码 flymysql/dsh-remote@bc5bfb9 (2026-12-06，含 1.6.7 之后未发布的改动)

---

## Issue 1：某条 `/dsh-remote/*` 路由登记失败一次后，前面的路由泄漏，插件在宿主重启前再也装不回去

> 最新版核对：已修复 (1.6.0 起，#227：`lib/http-transport.js:227-239` 改为逐条 `register`，单条失败只记入 `failed` 并跳过，已登记的 disposer 全部交给随后的 `inner.effect(...)`，停用时一并撤销)。不必提交。

**现象**

`registerHttpTransports` 用 `.map` 一次性登记 44 条 `/dsh-remote/*` 路由，最后才登记"全部撤销"。只要第 k 条登记失败 (例如路径已被别的插件占用，`webServer.register` 抛 `duplicate exact route`)，前 k−1 条就没人撤销：插件停用后它们仍由旧实例应答；撤掉占用者再启用，插件会撞在自己留下的路由上，webServer 那个子 fiber 进入 FAILED，Web 面板的旧路由全部不可用，直到宿主重启。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，web 宿主，网络隔离) 上复现。用另一个插件先占住第 2 条路由 `/dsh-remote/status`：

1. 停用 dsh-remote，另一个插件登记 `/dsh-remote/status`。
2. 启用 dsh-remote，再停用。
3. 撤掉占位，再启用 dsh-remote。

```
撞名后启用        webServer 子 fiber FAILED (duplicate exact route "/dsh-remote/status")
再停用后          第 1 条路由仍登记，HTTP 401 (旧实例的处理器在应答)
撤掉占位再启用    FAILED: duplicate exact route "/dsh-remote/workspace-context"
```

另外，在第 2 步之后重启 webServer：泄漏的那条随旧路由表消失，但失败的子 fiber 不会自己重跑，结果 44 条一条都不在，要再重启一次插件才恢复。

**原因**

`lib/http-transport.js:167-172`：

```js
ctx.inject(['webServer'], (inner) => {
  const guarded = routes.map((route) => guardRoute(route, () => ctx.get('connection')))
  const disposers = guarded.map((route) => inner.get('webServer').register(route))
  inner.effect(() => () => disposers.forEach((dispose) => dispose()), 'dsh-remote.web-routes')
})
```

`.map` 中途抛错时 `disposers` 没有赋值，`inner.effect` 也没有执行。`webServer.register` 返回的是普通函数，不会随子 fiber 自动撤销。

紧挨着的 `connection.fetch.register` 那一段 (`:174-194`) 已经按"逐条登记、单条失败不泄漏"写好了，注释里也说明了原因；webServer 这一段还没有。

**建议修法**

每条路由在登记的同时把逆交给子 fiber：

```js
ctx.inject(['webServer'], (inner) => {
  const webServer = inner.get('webServer')
  for (const route of routes) {
    const guarded = guardRoute(route, () => ctx.get('connection'))
    inner.effect(() => webServer.register(guarded), `dsh-remote.web-route ${route.path}`)
  }
})
```

这样某一条失败时，已登记的部分随这个子 fiber 撤销，撤掉占位后再启用即可正常装上；失败本身仍然让子 fiber 进入 FAILED，看得到原因。如果更想要 fetch 那一段的"跳过失败的那条、其余照常"，也可以照搬它的写法，但要把已成功的 disposer 在失败前就交给 `inner.effect`。

---

## Issue 2：`skills` 服务晚于插件出现或重启过一次之后，远端 skill provider (#120) 不再登记，直到插件重启

> 最新版核对：仍存在 (npm 1.6.7，源码 bc5bfb9)。
> 已提交：https://github.com/flymysql/dsh-remote/issues/386 (2026-12-06)。
>
> 回复 (2026-12-28 核对)：12-09 修复关闭，PR #391 把 skill provider 改由 `ctx.inject(['skills'])` 子 fiber 登记，附生命周期测试。

**现象**

dsh-remote 在 apply 时读一次 `ctx.get('skills')`，在就登记远端 skill provider，不在就跳过，之后不再响应 skills 服务的出现。所以 skills 服务重启一次 (例如它的配置变更、热重载)，或者启动时比 dsh-remote 晚激活，远端工作区的项目 skill 就再也发现不了。插件所有 fiber 一直是 ACTIVE，日志里没有任何报错。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5) 上，在插件管理里停用再启用提供 `skills` 的条目，看 skills 服务上登记的 provider：

```
装上后                         dsh-office, dsh-remote
skills 停用再启用后             dsh-office              (dsh-remote 的 provider 没回来)
skills 停用期间启用 dsh-remote，
  再启用 skills                 dsh-office              (同上；dsh-remote 全部 fiber ACTIVE)
重启 dsh-remote 后              dsh-office, dsh-remote  (对照：重启插件才恢复)
```

**原因**

`lib/remote-skills.js:397-410` (1.3.1 是 `:299-311`)：

```js
export function registerRemoteSkills(ctx, dependencies) {
  const skills = typeof ctx.get === 'function' ? ctx.get('skills') : undefined
  if (!skills || typeof skills.registerProvider !== 'function') return null
  let provider
  const unregister = skills.registerProvider((control) => {
    provider = createRemoteSkillProvider(control, dependencies)
    return provider
  })
  …
}
```

由 `lib/main.js:1485` 在 apply 里调用一次。`skills` 不在 `inject` 里，所以它换实例时插件不会重跑，新实例上也就没有这个 provider。

**建议修法**

把登记放进一个以 `skills` 为依赖的子 fiber，服务每出现一次就登记一次、消失时随之撤销：

```js
let remoteSkills = null
ctx.inject(['skills'], (skillsCtx) => {
  const skills = skillsCtx.get('skills')
  if (typeof skills?.registerProvider !== 'function') return
  let provider
  // registerProvider 本身就绑在调用方的 fiber (这里是 skillsCtx) 上，
  // skills 离开或插件停用时由宿主注销，不需要再包一层 effect
  skills.registerProvider((control) => {
    provider = createRemoteSkillProvider(control, dependencies)
    return provider
  })
  remoteSkills = { invalidate: () => provider?.invalidate() }
  skillsCtx.effect(() => () => { remoteSkills = null })
})
```

没有 skills 服务的宿主上，这个子 fiber 只是停在 PENDING，不影响插件其余部分。`main.js` 里几处 `remoteSkills.invalidate()` 改为读这个可变引用即可；注意 `:3990` 的 `tools/result` 监听现在是 `if (remoteSkills && …)` 时才挂，改成可变引用后要无条件挂上、在回调里再判断。

读源码看，`/remote` 命令 (`main.js:4043`，`ctx.get('commands')`) 和给已有 agent 装 restrict (`:3880`，`ctx.get('agents')`) 也是 apply 时读一次的写法，commands 晚到或重启后 `/remote` 命令同样会消失 (这两处没有在真实宿主上运行)，可以一并改成 `ctx.inject` 子 fiber。

---

## Issue 3：`dshRemote` 服务名与 ds-harness-remote 冲突，冲突错误被吞成警告

> 最新版核对：仍存在 (npm 1.6.7，源码 bc5bfb9)。本插件这边写法未变；另一方 ds-harness-remote 已在源码里把服务名改为 `dsHarnessRemote` (liguobao/ds-harness-remote@175c14a，尚未发布，npm 0.6.9 仍用 `dshRemote`)，发布后两者不再撞名，剩下的只是冲突被吞成警告这一点。
> 已有相关 issue：#369 (closed，就是这次撞名：用户报 `SERVICE_PROVIDE_CONFLICT`，维护者答复为两个插件抢同一服务名，ds-harness-remote 作者回复下个版本改注册键，随后关闭)。撞名本身作者已知且已由对方改名解决，剩下的"冲突只打警告"单独不足以成条，不必提交。
> 不提交：与 #369 重复，对方 ds-harness-remote 已在源码改名。

**现象**

ds-harness-remote (liguobao/ds-harness-remote 0.6.7) 也 `ctx.provide('dshRemote', …)`，但提供的是它自己的运行时对象，与本插件的 apiVersion 1 接口形状完全不同。两个插件同装时，后 provide 的一方收到 `SERVICE_PROVIDE_CONFLICT`，两边都只打一条警告继续运行。

**复现**

在真实的 dsh 宿主 (0.2.2-rc.5，网络隔离) 上同装两个插件，两种安装次序都试过：`dshRemote` 都归 dsh-remote，ds-harness-remote 的日志里一条 `SERVICE_PROVIDE_CONFLICT`。原因是 ds-harness-remote 的 provide 排在一段异步激活之后，在这个环境里总比 dsh-remote 慢；这是时序造成的结果，不是约定，换一个环境或版本可能反过来，那时依赖 `ctx.dshRemote` (apiVersion 1) 的消费者拿到的就是另一个插件的对象。另一面是：dsh-remote 被停用后，`dshRemote` 空着，ds-harness-remote 也不会接手。

**原因**

`lib/main.js:5177-5184` (1.3.1 是 `:4655-4662`)：

```js
try {
  ctx.provide('dshRemote', hostApi)
  hostLog('info', '[dsh-remote] in-process API available as ctx.dshRemote (apiVersion 1)')
} catch (err) {
  hostLog('warn', `[dsh-remote] could not register ctx.dshRemote: …`)
}
```

**建议修法**

这个需要两个项目协调。可行的方向：

- 与 ds-harness-remote 约定由谁使用 `dshRemote` 这个名字，另一方改用带自己前缀的名字；
- 冲突时不要只打警告：至少用 error 级别并在设置面板上显示，或者让提供服务的那一段放在单独的子 fiber 里、冲突时让它失败，这样插件管理里能看到。

我们也在 ds-harness-remote 那边提了对应的 issue。
