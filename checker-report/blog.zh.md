# 停用了还在跑，热重载变空壳：63 个热门 DSH 插件的生命周期体检

在 DSH 里装卸插件时，你可能遇到过这两种怪事：

- 明明在界面里点掉了某个插件，它注册的 HTTP 接口居然还在返回 `200`，或者后台进程根本没退；
- 宿主重启了一下底层服务，插件状态灯依然亮着，但工具列表、侧边栏或设置页全空了，不重启整个应用就再也救不回来。

过去两周，我们对 **63 个热门 DSH 插件**（覆盖三轮社区榜单）做了系统排查，并在真实 DSH 宿主上复现了主要问题。截至 **2026 年 12 月 9 日**，我们一共向活跃插件仓库提交了 **32 个 Issue**（25 个经真实宿主复现、7 个由只读源码提出），其中 **21 个已经修复并关闭**；Cordis 框架上游关于异步清理竞态的 [cordis#305](https://github.com/cordiverse/cordis/issues/305) 也于 12 月 6 日关闭。

这篇文章讲三件事：我们在真实宿主上看到了哪些高频坑、社区修完之后真机效果如何，以及写插件和改宿主时怎么一劳永逸地避开它们。

![63 个热门 DSH 插件排查现状与社区修复进展](assets/fig-overview.png)

63 个热门插件的整体体检结果并不乐观：只有 **6 个**在卸载、重载和换顺序加载下完全过关；**7 个**基本能清理干净；**10 个**在卸载或中途报错后会留下残余；剩下 **40 个（超过六成）**直接绕开了插件框架的生命周期管理——比如往 `globalThis` 写全局开关、给核心运行方法打猴子补丁、替换全局 `fetch`，甚至直接改配置文件并给自己发 `SIGTERM`。

---

## 一、真实宿主上最常见的四种故障

DSH 底层基于 Cordis 插件框架。框架的承诺很朴素：**插件通过上下文（`ctx`）申请的所有资源，在插件停用、报错或底层依赖重启时，都应该被干净回收；依赖回来时，插件再完整重建。**

但真实世界里，大多数问题都出在下面四类写法上。

### 1. 停用之后，路由和后台进程还在跑

最常见的一类 bug 是：**调用了 `webServer.register(...)`，却把返回的清理函数扔了。**

`dsh-windows-mcp`（`0.2.11`）是最直观的例子：它注册了 6 条 `/api/windows-mcp/*` 路由，但没有把清理函数交给 `ctx.effect` 或 `ctx.on('dispose', ...)`。我们在真实宿主里走完一整圈“启用 → 停用 → 再启用”的生命周期，看到的结果如下：

![dsh-windows-mcp 在真实宿主里的生命周期实测](assets/lifecycle.png)

插件停用之后，旧路由依然返回 `200`；等再启用时，新实例想注册同名路径，反被自己留下的“幽灵路由”撞成 `409` 报错。同类问题并不少见：

- `dsh-mobile-plugin` 停用后直接在宿主的 Web 服务里留下 **286 条**僵尸路由；
- 第三轮排查里的 `@liustack/modlens` 和 `dsh-m` 也丢弃了路由清理函数，停用后接口照常应答；
- `@vectorize-io/hindsight-coding-agents`（`0.9.1`）用 `detached: true` 加 `unref()` 启动后台子进程，停用插件甚至杀掉整个宿主进程树之后，这个子进程依然活着；
- `dsh-prime-memory` 没清理事件监听器和后台引擎，底层服务多重启几次，同一条事件上就叠出 **7 个重复监听器**。

### 2. 注册到一半撞名，重启宿主前再也装不回去

很多人已经知道要保存清理函数，于是习惯这样写：先把几条路由都注册完，放到一个数组里，最后统一挂一个 `ctx.on('dispose', ...)`。

```js
// ❌ 常见错误：第 2 条抛错时，根本走不到末尾的 dispose 注册
const stops = []
stops.push(webServer.register('/a', handlerA)) // 第 1 条注册成功
stops.push(webServer.register('/b', handlerB)) // 如果这里撞名抛错……
ctx.on('dispose', () => stops.forEach(fn => fn())) // 这行永远不会执行！
```

只要第 2 条恰好撞名或初始化失败，启动就会在中途抛出异常，末尾的清理登记根本没机会运行。结果第 1 条路由永远留在了宿主里——**即使你把撞名的那个插件卸载掉，重新启用这个插件，它也会撞在自己刚才留下的第 1 条路由上**，直到重启整个 DSH。

我们在 `dshmarket`、`dsh-remote`、`dsh-connect-workbuddy`、`dsh-whale-widget` 里都复现了这条故障链。类似的还有 `task-board`（`0.4.23`）：它在登记清理前先拿文件锁并启动心跳，中途失败后文件锁泄漏，再启用直接报错“账本已被占用”；`dshmarket` 修好路由回滚后，中途失败依然会漏掉一个后台更新定时器。

```js
// ✅ 正确做法：每注册一条，立刻交给 ctx.effect 托管
ctx.effect(() => webServer.register('/a', handlerA))
ctx.effect(() => webServer.register('/b', handlerB))
```

> **顺便记一个我们自己踩过的坑**：给 `workbuddy#323` 提修复建议时，我们一度以为“在一个外层 `ctx.effect` 里再套多个 `ctx.effect`”就能在中途抛错时立刻回滚。后来在真机里核实，嵌套的 `ctx.effect` 实际挂在当前插件实例上，而不是挂在外层 `effect` 上——外层中途抛错不会立刻触发里层的清理，要等到插件真正停用才回收。所以最稳妥的写法就是像上面那样平铺，或者在 `try / catch` 里手动回滚已成功的那几条。

![为什么热重载总出怪事：最常见的三种写法陷阱](assets/fig-three-traps.png)

### 3. 依赖服务重启或热重载后，插件静默变空壳

另一类反直觉的现象是“状态正常，功能全无”，通常有两个根因：

- **防重入标记没有随卸载一起清空**：当依赖服务（比如 `webServer`、`systemPrompt`）重启时，Cordis 会先撤销插件所有已注册的资源，然后在**同一个 `ctx` 对象**上重跑插件的 `apply`。`dsh-free-search`（`0.9.82`）用了一个 `WeakSet` 记录“这个 `ctx` 是否初始化过”，结果服务一重启，防重入检查把正常的恢复执行直接拦掉了；第三轮里的 `@linxin666/dsh-client-ui-task-board-team` 则在 `globalThis` 上挂了全局 mounted 标记且卸载不复位，停用再启用后工具和接口全部归零。
- **只在启动时读了一次服务，没声明依赖**：`dsh-token-diet`、`dsh-remote` 等插件在启动时直接调用 `ctx.get('webServer')` 或 `ctx.get('skills')`，而没把它写进 `inject`。如果依赖加载得比它晚，或者中途重启过，插件既收不到通知，也不会重新注册。

此外还有一种很隐蔽的写法：`dsh-image-gen` 在 `ctx.inject(['systemPrompt'], (promptCtx) => ...)` 回调里误用了外层的 `ctx` 去挂 `credentials` 监听。平时因为 `tools` 依赖 `systemPrompt` 带动整个插件级联重启，问题被掩盖了；一旦依赖关系拆开，每次服务重启就会多出一份重复监听器。

### 4. 遇到重名吞掉错误，把流量悄悄让给别人

有些插件在注册路由时包了一层 `try { ... } catch {}`，觉得“撞名就忽略，别影响主功能”。真实宿主上的后果比直接报错糟糕得多：

- `dsh-free-search` 的配置接口被占位后吞错继续跑，用户在界面里改配置时，POST 请求悄悄发给了占位插件；`dsh-plugin-wallpaper-engine` 的 `/diag` 诊断接口也一样。
- 第三轮排查里，工具和插件入口的重名更常见：`@anionex/dsh-vision-toolkit` 与 `dsh-vision-router` 注册了 **8 个完全同名的视觉工具**，互相遮蔽；两个不同的 `dsh-genui` 包共用入口 id `genui`，后装的静默覆盖先装的；两个同时提供 `dshRemote` 服务的插件撞名后，哪怕赢家被停用，另一方也不会自动接手。

---

## 二、社区修复进展、翻车更正与真机复验

我们分两批向活跃插件仓库提交了 **32 个 Issue**（11 月底第一批 9 个，12 月 6 日第二批 23 个；其中 25 个在真实宿主上复现过，7 个由只读源码提出）。截至 **2026 年 12 月 9 日**（完整台账见 [plugin-issues/README.md](../docs/plugin-issues/README.md)）：

- **已修复关闭 21 个**：
  - 第一批 9 个里 **8 个修复关闭**（唯一未闭的 `Whale-Widget#358` 仓库自 10 月后已停更）；
  - 第二批 23 个里 **13 个修复关闭**（`dshmarket#1364`、`wallpaper-engine#507`、`onebot#72`、`dsh-pocket#254/#255`、`skills-manager#106`、`cost-meter#643`、`prime-memory#65`、`windows-mcp#26`、`dsh-m#93`、`image-gen#191`，以及 12 月 8 日新关闭的 `dsh-free-search#194` 和 `modlens#136`——其中 `modlens` 维护者在 `0.2.2-rc.5` 上照着我们的步骤复测并在 `3.28.0` 修复）。
- **不修关闭（`not planned`）6 个**：4 个因未使用仓库表单模板被机器人直接秒关（`dsh-web#2113–#2116`）；1 个维护者质疑抢注触发后关闭（`dsh-context#291`）；1 个纯读源码提出、维护者无留言关闭（`dsh-pet#457`）。这几条已于 12 月 8 日决定不再跟进。
- **开着、无回复 5 个**：`Whale-Widget#358`、`dsh-vision-toolkit#208`、`dsh-remote#386`，以及两个互链的 `dsh-genui`（`#32`、`#490`）。

> **也如实记一下提 Issue 时的纠偏与观察**：
> 1. **3 位维护者纠偏 + 1 条自纠**：`workbuddy#323` 维护者查 Cordis 4.1.0 源码指正了我们对嵌套 `ctx.effect` 撤销时机的错误说法；`dsh-context#291` 维护者指出 `/api/dsh-context/*` 是本插件专属前缀、靠抢注触发不够现实；`dsh-free-search#194` 维护者修完前两项后说明第 3 项改名 `ddg` 会影响既有用户配置（我们随后同意不改名并关闭）；`mobile-plugin#47` 则是我们自己发评论更正了“日志无报错”、嵌套 effect 机制及两处并非泄漏的全局槽位。
> 2. **只读源码提交的命中率**：7 条未实际运行、只读源码提出的 Issue（第一批 `image-gen#169` + 第二批 6 条）里有 **6 条已修**，只有 `dsh-pet#457` 被不留言关闭。
> 3. **修得最快的往往不留言**：`wallpaper-engine#507`、`onebot#72`、`cost-meter#643` 都是通过合并多项改动的 PR 或提交直接关掉，需要从 PR 描述里核对具体修法。

12 月 4 日，我们对第一批里已发布新版的 4 个代表插件做了**真实宿主新旧版本对照**（每个版本在 3 套独立配置目录里跑满全流程，共 24 组断言），全部通过：

| 插件 | 旧版 → 修复版 | 旧版真实宿主表现 | 修复版实测表现 |
| --- | --- | --- | --- |
| `dsh-windows-mcp` | `0.2.11` → `0.2.13` | 停用后 6 条路由仍回 `200`，再启用报 `409` | 停用后全部回 `404`，再启用全部恢复 `200` |
| `dsh-connect-workbuddy` | `5.31.0` → `5.32.0` | 第 2 条路由撞名后泄漏第 1 条，重装持续失败 | 撞名回滚干净，撤掉占位后顺利重新启用 |
| `dsh-free-search` | `0.9.82` → `0.9.92` | 底层服务重启后被 `WeakSet` 拦截，彻底变空壳 | 服务重启后路由与工具自动重建 |
| `dsh-prime-memory` | `0.26.72` → `0.29.5` | 多次重启后重复挂出 7 个监听器与多份引擎 | 停用与重启后监听器归零，不再叠加 |

---

## 三、怎么根治：插件、宿主和工具三条路

排查完 63 个插件之后，我们越来越清楚一件事：靠每个插件作者自己记住所有边界条件，成本太高了。真正有效的解法分三层。

### 1. 插件侧：四条立刻能用的写法

如果你正在写或维护一个 DSH 插件，把下面这 4 条落到代码里，就能避开 90% 的热重载故障：

```ts
export const inject = ['webServer'] // ① 用到的服务写进 inject，别只在启动时 ctx.get 一次

export function apply(ctx: Context) {
  // ② 每注册一条资源就立刻挂进 ctx.effect，不在末尾批量登记
  ctx.effect(() => ctx.webServer.register('/api/my-plugin/status', handleStatus))
  ctx.effect(() => ctx.webServer.register('/api/my-plugin/action', handleAction))

  // ③ 定时器、文件锁、子进程全部纳入 ctx.effect，停用时同步清理
  ctx.effect(() => {
    const timer = setInterval(refresh, 30_000)
    return () => clearInterval(timer)
  })

  // ④ 如果真需要防重入标记，卸载时顺手删掉；遇到撞名不要 catch 吞掉假装正常
}
```

### 2. 宿主侧：改动最小、收益最大的杠杆

为什么超过一半的路由泄漏都长一个样？因为 `webServer.register(path, handler)` 目前返回一个“裸函数”，调用方只要忘了接、或者注册到一半抛了错，路由就永远挂在宿主上。

我们做了一个宿主侧验证补丁（[contrib-host.mjs](../checker/real/contrib-host.mjs#L29-L103)）：只修改 `@deepseek-ai/dsh-host-webserver/lib/index.js` 这 **1 个文件（59 行代码）**——

1. 让路由注册自动绑定到调用插件的生命周期上下文，插件停用或启动中途失败时由宿主自动撤销；
2. 遇到路径撞名时，宿主直接返回 `409 Conflict`，不再让后装的静默失败或把请求交给占位者。

在真实宿主上重跑全部失败案例的结果很直接：**不改一行插件代码，前面遇到的路由泄漏和半初始化卡死全部消失。** 这类生命周期约束，放在宿主接口里做一次，远比给几十个插件逐个提 PR 划算得多。

### 3. 更进一步：用更约束的写法从源头避免

在更底层的实验里，我们还验证了两条思路：

- **把插件声明成“依赖 + 资源列表”而不是手写清理步骤**：我们已经把 **15 个真实 DSH 插件**的宿主侧生命周期按声明式方式重写（代码见 [edsl/dsh/](../edsl/dsh/)，DSH 适配层见 [edsl/runtime/dsh.js](../edsl/runtime/dsh.js)），并通过 [checker/real/](../checker/real/) 下的真机脚本与原版逐项对照跑通——例如重写后的 `dsh-prime-memory`（[edsl/dsh/memory/](../edsl/dsh/memory/)、[make-memory.mjs](../checker/real/make-memory.mjs)）在连续多次服务重启里，后台引擎只启动 1 次，而不是原版的 7 次。
- **在 TypeScript 开发阶段提前拦截**：配合静态检查规则（[eslint-plugin-cordis](https://github.com/Wybxc/cordis-lint/tree/main/packages/eslint-plugin-cordis)）和受管包装层（[cordis-safe](https://github.com/Wybxc/cordis-lint/tree/main/packages/cordis-safe)），以及轻量扫描脚本（[checker/scan.mjs](../checker/scan.mjs)），在写代码和 CI 阶段就能把“丢弃清理函数”“漏写 `inject`”“`WeakSet` 锁死重跑”直接标红（我们已用这套工具完整迁移并验证了 `dsh-free-search` 的[缓存模块](https://github.com/Wybxc/cordis-lint/tree/main/examples/dsh-free-search-cache)与[设置模块](https://github.com/Wybxc/cordis-lint/tree/main/examples/dsh-free-search-settings)）。

---

## 四、发版前 2 分钟自查清单

发布 DSH 插件前，建议在本地走完这四步：

1. **停用检查**：停用插件后，访问你注册的 HTTP 接口应返回 `404`，后台定时器和子进程应全部退出。
2. **开关两轮**：连续“停用 → 再启用”两次，确认没有全局标记把第二次启动拦掉，也没有事件监听器翻倍。
3. **依赖重启**：在插件启用状态下重启它依赖的服务（或调整加载顺序让依赖晚于插件启动），确认功能自动恢复而非变成空壳。
4. **冲突测试**：故意让某个路由或服务名被占，确认插件会干净回滚并给出清晰报错，而不是悄悄把流量让给别人。

---

### 参考资料

- 63 个插件三轮审计明细：[PLUGIN-AUDIT.md](../docs/PLUGIN-AUDIT.md)
- 真实宿主复现记录与细节：[FINDINGS.md](../checker/FINDINGS.md)
- 32 个社区 Issue 追踪台账：[plugin-issues/README.md](../docs/plugin-issues/README.md)
- 宿主侧路由修复补丁与设计说明：[contrib-host.mjs](../checker/real/contrib-host.mjs)、[CONTRIB.md](../docs/CONTRIB.md)、[ROUTES.md](../docs/ROUTES.md)
- 15 个声明式重写代码与对照记录：[edsl/dsh/](../edsl/dsh/)、[checker/real/](../checker/real/)、[EDSL.md](../docs/EDSL.md)
- TypeScript 静态检查与自动化检测：[cordis-lint](https://github.com/Wybxc/cordis-lint)、[checker/cli.mjs](../checker/cli.mjs)、[checker/README.md](../checker/README.md)
