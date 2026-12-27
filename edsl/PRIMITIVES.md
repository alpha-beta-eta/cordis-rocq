# 外部资源原语清单(2026-11-29)

目的:EDSL 的 `resource` 现在是不透明的 acquire/release 模块,"`release` 确实是 `acquire` 的逆"整块是载荷义务
(EDSL.md 5.2)。如果 `resource` 只能由宿主提供的成对原语组合而成,这条义务就缩到"每个原语的逆是真的逆",
审一次、所有插件共用;组合的部分(顺序组合逆序撤销、失败撤前缀)已经是撤销栈的定理,#11 又证明了每次获取
恰好一个结局。本文从审计里统计插件实际碰到的外部资源,判断哪些能做成这样的原语。

**来源**:[PLUGIN-AUDIT.md](../docs/audit/PLUGIN-AUDIT.md) 的 26 个插件及 [audit/plugins/](../docs/audit/plugins/) 的逐条证据(文中位置
都出自那里,✔ 是审计时人工核对过的)。另对 `D:\dsh-plugins` 下各插件最新发布包做了一遍调用点扫描,只用来
确认审计没有漏掉整类资源;发布包多半打包了依赖,扫描的计数不能归到插件自己,所以不列。宿主一侧查的是
deepseek-harness 源码。

**判据**:能做成原语的必须是**贡献式**的逆:acquire 产生一个新的、只属于自己的东西,逆只销毁这个东西,
与别人同时做什么无关。**覆盖式**的逆(读旧值、写新值、撤销时写回旧值)在中间有别人写过时会冲掉别人的改动,
不满足演算对独立性的要求(`CoPair`;审计的 C3"所用服务的逆与状态无关"),不收进原语库。

## 1. 贡献式:可以做成原语

| 原语 | 插件(审计记录) | 审计发现的问题 | 宿主现状 |
|---|---|---|---|
| **计时器**:单次、周期、轮询、节流/防抖 | 几乎全部。有问题的:token-diet (0.1.0 的 `lib/host/budget.js:448` 卸载不清)、mobile-plugin (两个不登记的 `setTimeout` kick、Active 后才登记的 `setInterval`)、ops (模块级 3 秒清扫)、session-superagent (手写 `teardown`,先清旧实例)、whale-widget (disposer 延后登记)、wallpaper-engine (失败时已建的清扫计时器不清)、prime-memory (`apply` 末尾才登记)、onebot-qq 与 dsh-im (按会话手工簿记)、dsh-remote (`setTimeout(publish,2000)`) | 延后登记、中途抛错泄漏、手工簿记 | **已有**:`@deepseek-ai/cordis-plugin-timer`(`vendor/timer`),`ctx.setTimeout`/`setInterval`/`timeout`/`interval`/`throttle`/`debounce` 都经 `ctx.effect` 挂在调用者 fiber 上 |
| **长寿子进程** | ds-harness-remote (codex/ACP 后端)、connect-workbuddy (turing SDK、`codebuddy` CLI)、mobile-plugin (隧道)、dsh-pet (Electron Helper)、prime-memory (嵌入 fork、外部驱动)、wallpaper-engine (ffmpeg,可能 `detached`)、dsh-im (托管 `dsh`) | 登记晚于启动 (prime-memory 中间十余处 `await`);由外壳或模块级对象持有,不归 fiber | **半有**:`ctx.subprocess.spawn` 受管,但进程随**提供者**撤销(`subprocess-local` 的 `disposeManagedProcesses`),不随调用者;调用者只能自己传 abort signal |
| **按调用的短命子进程** | skills-manager (`git`)、windows-mcp (`uv tool install`、PowerShell)、onebot-qq (STT)、free-search (`execFile` 外部 CLI)、whale-widget (`npm view`)、ops (Windows ACL)、mnemon (`runProcess`)、agent-compare (预览、安装)、session-superagent | 路由或工具处理器里起的,不随卸载停止 (skills-manager 默认超时 900 s) | 同上 |
| **Worker 线程** | dsh-context (worker 池,✓ 已登记)、cost-meter (账本写入)、prime-memory (`stores.backend`) | prime-memory 登记延后 | 无 |
| **监听端口的服务器** | image-gen (OAuth 回调,固定端口 `server.listen(port)`,不登记)、connect-workbuddy (loopback shim,构造即 `listen`)、wallpaper-engine (媒体源 HTTP,1.4.3 的 `lib/media-origin.js:140-184`)、onebot-qq (反向 WS,端口 8643) | 不登记;**端口号是登记名**,固定端口与登记名一样会撞 (审计第 4 节 R3) | 无。能走宿主 `webServer` 的路由就不必自己 listen |
| **出站连接** | onebot-qq (正向 WS)、qqbot (官方 SDK)、dsh-im (各通道)、ds-harness-remote (P2P/中转) | 多数在 `ctx.effect` 里,重连逻辑在 SDK 内部 | 无 |
| **文件或 DOM 监视** | dsh-remote (auto-push watcher,放在私有 Map 里统一回收)、archive-manager 与 skills-manager 客户端 (监视 `document.body`)、prime-memory 客户端 (`body[data-mem-icon-bodywatch]` 防重复) | 统一回收,不能单独撤 | 无 |
| **客户端 DOM 节点** | deep-view (`<style>`,✓ 拆除时移除)、qqbot (`<style>`,按 id 幂等,不移除)、genui (`<script type=module>`) | 不移除 | 无 |
| **客户端全局监听** | prime-memory (`window.addEventListener(OPEN_EXPLORER_EVENT)`,不移除) | 不移除 | 无 |
| **宿主里没有 disposer 的表** | whale-widget (往 `webserver/index-inject` push 一行)、dsh-pet (4 个内置语音、`setCityProvider` 写模块级注册表) | 没有逆 | 应由宿主改成登记接口 (端口),不是插件的原语 |

几点说明:

- 计时器的原语**宿主已经有**,审计里的计时器问题全是没用它。对 EDSL 来说只差把它接成端口或资源。
- 子进程的缺口是**所有者**:`subprocess` 服务管住了进程(Job、scope),但它的生命期跟提供者走。要的原语是
  "随调用者 fiber 撤销而终止"的 spawn,即在调用者的 `ctx.effect` 里建一个 AbortController、把它的 signal 传给
  `spawn`。dsh 的 Cordis 核心不给 fiber 一个 abort signal(dsh 的 `vendor/cordis/src` 里没有,到 `9e7a095` 即 0.3.0-rc.4 仍没有),只能这样拼。(上游 #441 起
  有了 `fiber.signal`,fiber 开始卸载即 abort,上游 `8dece7f` 的 `fiber.ts:1192`;dsh 的 Cordis 同步之后可以直接传它。)
- 监听端口的原语有登记名问题:端口号由插件选,与工具名、provider id 一样需要相遇受控,冲突应在获取时拒绝。
- 短命子进程的逆是"终止",但它通常是工具或路由**调用期**的效应,属于 5.2 所说"闭包的作用域"那一类:要的是
  调用期也有一个随插件卸载而关闭的作用域,原语在那里获取。现在有了:原语 `calls`(PROTOTYPE.md 10.13)。

## 2. 覆盖式:不收进原语库,要宿主换成贡献式接口

| 写法 | 插件 | 宿主该提供的替代 |
|---|---|---|
| 猴补丁服务实例 | dsh-context (`tools.register`)、qqbot (`userQuestions.ask`)、archive-manager (`workspaceRegistry` 及原型、webServer 内部路由表)、mobile-plugin (`webServer.register`)、cost-meter (`web` 的方法) | 工具所有者查询、`user-questions/request` 中间件 (onebot-qq 已在用)、自己 provide 一个服务、路由分发与换代、计费事件 (审计 C 类已列) |
| 猴补丁进程全局或客户端全局 | cost-meter (`ChildProcess.prototype.spawn`)、ds-harness-remote 客户端 (`window.fetch`)、dsh-pet 客户端 (`commandUi.candidates`)、dsh-remote 客户端 (`sidebarRight.openTab`) | 计量钩子、上传服务的扩展点、命令面孔入口 |
| 进程级设置 | whale-widget (`dns.setDefaultResultOrder`)、dshmarket (undici `globalDispatcher`) | 按请求传参 |
| 写 `process.env` | dsh-pet (`DSH_PET_PETS`)、qqbot (解绑时 `delete process.env.QQBOT_*`) | 把环境放进子进程的 spawn 规格;凭据经 `credentials` |
| `globalThis` 槽、模块级 setter | session-superagent、ds-harness-remote、cost-meter、mobile-plugin、dshmarket、archive-manager、genui (`__dshGenuiCss`);onebot-qq (`configureSendSegments`)、dsh-im (`setImTranslator`)、dsh-pet (`setDefaultLogger`)、dshmarket (`setModelAccess`) | 跨实例共享改为服务;模块级配置改为闭包内状态 |
| "设为 v" 的配置写 | free-search (`settings.mutate("web")`、`web.searchProviderId = id`)、genui (提示档位) | 贡献一个带标记的候选,由宿主按规则选 (CONTRIB.md 的贡献键);genui 改为登记固定名的提示段、按档位惰性求值 |

有所有者的目标可以用分层改写成贡献,拿回合流,设计见 [LAYERS.md](../docs/extensions/LAYERS.md)。
这些都是审计里 S3 或 C3 的项。它们的逆依赖当时的状态,原语库收不进来;问题要靠宿主换接口解决,不是插件侧
能组合好的。

## 3. 不是资源:没有逆,也不该有

- **有意持久的外部状态**(审计 R4):待答记录、设置、账本、缓存、入站附件、凭据、`cordis.patch.yml`。
  它们属于"外部持久世界",恢复精确性本来不对它陈述。
- **一次性外部动作**:打开资源管理器 (archive-manager 的 `spawn(..., {detached}).unref()`)、向会话投递消息、
  装包。效应本身就是功能;要管的只是它运行期间占用的东西(如装包子进程),那属于上面的短命子进程。
- **客户端自定义元素**(genui 的 `dsh-genui-card`):`customElements.define` 没有逆。审计已经把它列为
  "保证不覆盖"。

## 4. 对 EDSL 的建议次序

1. **计时器**:宿主已有,影响面最大。接成 `resource` 可用的原语即可,不需要宿主改动。**已完成**(PROTOTYPE.md 10.11):
   `(resource interval ms f)`、`(resource timeout ms f)`。
2. **随所有者撤销的子进程**:长寿和短命两种都在用,影响 16 个插件左右。
   短命的那种要先有"调用期作用域",**已完成**(PROTOTYPE.md 10.13):`(c <- resource calls)`,载荷在调用期经
   `c.within((k) => k.run(cmd, args))` 起,调用结束或插件卸载即终止。长寿的**已完成**(PROTOTYPE.md 10.12):`(resource process cmd args [opts])`,
   释放即终止整棵进程树(POSIX 进程组 / Windows `taskkill /T`)。没有在 `subprocess` 之上包,
   而是由运行时直接起:那个服务的进程跟提供者走,还要 inject 宿主服务。
3. **监听端口的服务器、出站连接、Worker**:上表里各 3 到 4 个插件,都要新原语。服务器还要把端口号纳入相遇受控。
   服务器与出站连接**已完成**(PROTOTYPE.md 10.14):`(resource listen port handler [opts])`,端口被占即获取被拒;
   `(resource connect url [opts])`,WebSocket,有获取超时。两者都是异步获取:加载要被放弃时先让在途的获取
   落地、提交进撤销栈,再照常卸载,所以每个物理获取都由撤销栈释放。Worker **已完成**(PROTOTYPE.md 10.17):
   `(resource worker path [opts])`,释放即 terminate,线程里的句柄随线程拆除;线程里起的子进程逃得出去,lint 禁止。
   2026-12-22(PROTOTYPE.md 10.56)补上了几处空缺:裸 TCP 服务器 `(resource tcp port handler [opts])`;`connect` 的内置重连策略
   (`reconnect`);Worker 的 `limits`(resourceLimits);线程里起的子进程登记给主线程、释放时一并终止;以及 `process`、`worker`、
   `connect` 的 `crash`:资源自己结束即所在 fiber 外部失败,"后端挂了"由生命周期处理。
4. **客户端的 DOM 节点、全局监听、监视器**:~~等 EDSL 覆盖客户端时再做~~ 原语已有(PROTOTYPE.md 10.60):`dom-node`、`dom-listen`、
   `dom-watch`,各是撤销栈上的一项,在假 DOM 上测过;生成的模块还不能直接在浏览器里跑。服务端的文件监视器**已完成**
   (PROTOTYPE.md 10.16):`(resource watch path handler [opts])`,释放即关闭,每个监视器各是撤销栈上的一项。

第 2 节的覆盖式写法不进原语库,作为对宿主的建议,与 PLUGIN-AUDIT.md 末尾的建议合并。

做法上,原语按端口的方式进宿主表(`hosts/dsh.json`):每个原语声明 acquire 的参数形状,前端在展开期检查;
`resource` 的体从一个载荷模块改为原语的顺序组合,由 `rt.js` 记日志、逆序释放。载荷模块形式可以保留作逃生口,
但它的义务照旧写在 5.2。
