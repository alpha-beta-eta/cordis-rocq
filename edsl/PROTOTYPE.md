# EDSL 原型记录

本文件是 [EDSL.md](EDSL.md) 的第 10 节,2026-12-25 从那里挪出来,小节号 10.N 不变。不带文件名的节号:10.N 指本文件,
第 21–37 节指 [FREER.md](FREER.md),其余(第 5 节、15.1 等)指 EDSL.md。

## 10. 原型(2026-11-19)

代码在 `edsl/`,`sh edsl/check.sh` 在 WSL 中跑全部检查。Racket 与 OCaml 各实现了原定的签名、
三个解释(初始 AST、JS 生成、静态分析)和链接期检查,垫片 `rt` 是手写的。示例是 7 个插件,覆盖
贡献、冻结的 F、可选依赖、资源、反应、spawn、有条件生效的贡献(由 view 判断)和同名冲突。

### 10.1 结果

- **两版输出逐字相同**:同一组插件的 AST、JS 和分析报告逐字节相同。签名确实与宿主语言无关;
  迁移的成本只在表层语法和检查方式上。
- **生成的 JS 满足生命周期性质**:在 `rt` 上测试通过以下几项:200 个随机调度(随机安装顺序、
  安装之间随机走若干步)到达同一终态;卸载 pet 等于没装过 pet;可选依赖出现和消失时重新加载;
  反应的效应随父 fiber 撤销;撤走提供者时依赖者级联卸载;全部卸载后资源计数归零;
  加载期间(包括 200 次随机装卸)载荷工厂一次也没被调用;卸载后宿主缓存的闭包调用即抛错(见 5.2)。
- **JS 中程序的形状**:插件体是生成器,每个 `yield` 是一个原子操作,放弃加载就是 `gen.return()`。
  生成器就是 JS 中的 free monad,与 `Prog` 一一对应。`seq` 编译成带标签的块,`done` 编译成 `break`。

### 10.2 两个宿主的比较(实测)

| | Racket | OCaml |
|---|---|---|
| 未声明的键 | 展开期报错,中文信息,指向源码位置 | 类型错误:"does not allow tag(s) `Agents" |
| 反应中 provide | 展开期报错 | 类型错误:反应的 `'p` 是 `no_provide` |
| 宿主层面检查结果 | 写不出来,但报错是 syntax-parse 的通用信息 | 模式匹配写不出来;**多态相等 `=` 能通过类型检查**,只在生成时因比较函数值而抛异常 |
| 完整提供、有秩、provide 之前不用自己的键 | 分析器 | 分析器(与 Racket 相同的报告) |
| 声明列表 ⊆ 键集 | 展开期 | 类型(列表中的键必须在标注里) |
| 键集 ⊆ 声明列表 | 展开期 | 只能靠分析器 |
| 作者的负担 | 无标注 | 每个插件要写键集标注;插件名与键名会互相遮蔽 |

两点是实现时才发现的:

1. **Racket 的解释必须在渲染的整个动态范围内生效。** 续延在渲染时才被调用,如果只在构造 repr 时
   `parameterize` 解释,就会在调用续延时丢掉它。用 parameter 实现字典传递很脆弱;OCaml 的 functor
   在静态上确定了解释,没有这个问题。
2. **OCaml 的参数性有漏洞。** 多态相等、`compare`、`Hashtbl.hash`、`Obj.magic` 对抽象类型都能用,
   所以"程序检查不了结果"不是 free theorem 给出的保证,而是"不用这几个函数"时才成立。目前 repr 恰好是函数,
   误用会在生成时抛异常,但换一种表示(比如字符串)就会悄悄通过。补救办法:在插件模块中遮蔽这几个函数,
   或者用 lint 检查。第 4.2 节表中"程序检查不了结果"一行已按这一点修正。

另外,OCaml 键的定义需要协变的 `type +'k t`,否则在值限制下 `Key.v "tools"` 不能多态。
dune 在 `/mnt/d` 上建不了 socket,构建目录要放在 Linux 文件系统中。

### 10.3 垫片

写测试时在 `rt` 里发现了一个 bug:`emit` 一边遍历累加器一边往表头插入,于是无限循环。
这说明手写的垫片本身就需要验证,支持第 4.2 节中把运行时改为从 Rocq 抽取的方向。

### 10.4 没有做的

- 垫片不在真实的 Cordis 上运行,`rt` 是一个独立的演算实现。(2026-11-29 已有 Cordis 适配层,见 10.5。)
- 没有和演算做差分测试,测试直接检查 `rt` 上的性质。(2026-11-29 已补上:对照物是 `difftest/` 抽取的 `step`,
  而不是 proto 的解释器,见第 8 节。)
- 带谓词的贡献没有进语言,示例中的条件生效靠的是 view 解释贡献中的数据(`when` 字段)。(已进推导函数,10.33。)
- 异步初始化、载荷 lint、source map 没有做。载荷义务(5.2)目前没有任何检查(2026-11-30 有了载荷 lint,见 10.15)。异步初始化的语义已定(6.2 第 4 条)。source map 见 10.30。
- 载荷闭包调用期的作用域(卸载时停止它发起的异步工作、释放它获取的资源)没有做。(2026-11-30 已有,见 10.13。)
- Rocq → OCaml → JS 的运行时抽取没有尝试(js_of_ocaml 已装好)。

以上截至 2026-11-22 原型提交时;此后的改动见 10.5 起各节,演算一侧的进展对它的要求见第 12 节。

### 10.5 Cordis 适配层(2026-11-29)

`runtime/cordis.js` 把生成的插件变成真实 Cordis 的插件:`toCordis(plugin)` 返回 `{ name, inject, apply }`,
只用 `apply` 收到的 `ctx`,不引用 Cordis 本身。第 2 节表中的四处差别这样处理:

| Cordis | 适配层 |
|---|---|
| `Promise.all` 并发执行 fiber 上的 disposer(差异 e) | `apply` 交出的第一项是唯一的 fiber 级 disposer,它按逆序逐项 `await` 适配层自己的撤销栈。`ctx.provide`、`ctx.plugin`、`ctx.on` 的 disposer 一登记就从 fiber 上摘下,放进撤销栈。这是唯一碰 Cordis 内部(`fiber._disposables`)的地方 |
| 启动函数中可以任意 `await` | `apply` 返回 async 生成器,一条指令一次迭代;Cordis 在两次迭代之间检查 epoch,变了就放弃加载 |
| 按回调身份注销(上游 #242 之前,dsh `87fda08` 之前;上游 `8dece7f` 与 dsh `9e7a095` 带的 Cordis 都已按 hook 身份) | 贡献是条目对象,撤销时按身份删掉这一项,值经 `seal` 包装、撤销即作废 |
| `ctx.get` 可读任意服务 | 读写只按声明的 inject/optional/provide 解析;服务名是 `edsl_<键>` |

守卫不用另做:Cordis 卸载提供者之前本来就先等全部依赖者卸载(dsh `fiber.ts:734-740` 的 `_unload`)。

**可选依赖。** Cordis 没有可选依赖。有可选依赖的插件变成外壳 fiber:只 inject 必需依赖,监视可选依赖的
提供者是否 Active,按在场集 S spawn 内层 fiber(inject 必需依赖 ∪ S),S 变了就卸载内层、按新的 S 重新
spawn。语义就是 Ext/Optional.v 的"在场集变化时一律重载",区别在于重载的是内层,外壳的状态只反映必需依赖。

**测试**(`test/cordis.mjs`,`check.sh` 的最后一步)。在 dsh 的 Cordis 上跑 `test/run.js` 的各项:
静态组装、50 个随机安装顺序(安装之间随机让出事件循环)终态相同、卸载 pet 等于没装过、可选依赖出现和消失时
重载、反应随父 fiber 撤销、撤走提供者时级联卸载、卸载后闭包作废、释放失败记为泄漏、程序失败时已登记的
效应撤销;外加一项 Cordis 本身不保证的:父 fiber 等子 fiber 移除之后,才撤销 spawn 之前的效应。12 项全部通过。
最后这一项做过变异检查:把子 fiber 的 disposer 留在 Cordis 的 fiber 上(即用 Cordis 自己的并发卸载),
子 fiber 释放资源时父 fiber 更早的贡献已经被撤掉,测试失败,即差异 e 在生成的插件上复现。

写的时候遇到的两处:

1. **`apply` 必须是箭头函数。** 普通 `function` 会被 Cordis 当成类,用 `new` 调用,返回的生成器被当作实例,
   插件体一次也不运行,fiber 却照样 ACTIVE。difftest 的注释里记过同一件事。
2. **外壳的换代任务要由外壳的 disposer 收尾。** 换内层是一串异步动作;最初内层的 disposer 留在外壳 fiber 上,
   外壳卸载时排队的任务还可能再 spawn 一个内层,它的 disposer 登记在外壳已经清空的列表之后,永远不会执行,
   每次装卸泄漏一个资源。现在外壳的 disposer 先停队列,再卸载当前内层,内层的 disposer 只由它负责。

**之后补上的。**

- dsh 服务端口与真实宿主见 10.6。
- **对拍。** 适配层已接进 `difftest/`(`DIFFTEST_STYLE=edsl`,同日):组件库写成 EDSL 程序,经适配层
  在 Cordis 上运行,事件序列在以贡献多重集为服务的演算实例上重放。长度不超过 4 的 269 799 个用例中,
  除了宿主层的差异 c(插入时不检查提供冲突,1 452 个,与其他写法相同),全部与演算一致;差异 e 在 fn、gen
  写法下有 5 000 多个,这里为 0。变异检查见 difftest/README.md "EDSL 写法"。对拍用的插件是手写的 EDSL 程序
  对象,不是 Racket/OCaml 前端生成的 JS,但两者形状相同,都经 `toCordis`。
- **失败按视图记录**(`ViewFail.v`)。Cordis 里失败的 fiber
  只能经 `update()` 恢复,依赖换了实例也不重跑(`Fiber._setEpoch` 见 `_error` 即返回)。Cordis 的 epoch 是
  "修订号 + 每个依赖实例的 uid",去掉修订号正是演算的视图,所以适配层接住每个 fiber 的 `_setEpoch`:
  记下失败那次加载的视图,新视图与它不同就清除 `_error`(VClear),再交给原来的 `_setEpoch`。新视图非空
  就重新加载;为空(依赖消失)就停在 PENDING,并补发一次状态事件。不看修订号,是因为 `restart()` 只加
  修订号,而 ORestart 对失败的 fiber 不起作用;已 dispose 的 fiber 走 Cordis 自己的卸载路径,不清除。
  VClear 只作用于 Inactive 的失败 fiber:失败的加载还在卸载时视图就变了,要等卸载完再用 `_refresh()` 按当前
  的提供者重算视图。第一版没有这一条,在卸载中途就清除,长度 4 的对拍查出 32 个分歧(Cordis 报 PENDING,
  演算还在 Unloading),长度 3 的用例覆盖不到。
  这是适配层碰 Cordis 内部的第二处(`_setEpoch`、`_error`、`_runner`、`_updateState`)。
  检查:`edsl/test/cordis.mjs` 一项(同一视图下停在 FAILED、restart 不清除、提供者消失即 PENDING、换了提供者
  即 ACTIVE;去掉这层即失败);difftest 的 edsl 写法改用 `ViewFail.v` 重放(difftest/README.md "EDSL 写法");
  真实宿主上无可选依赖的演示插件重跑 P2,撞名失败后重启 webServer 即恢复(10.6)。
  (以上是 dsh 的 Cordis。上游 #419 起 `restart()` 也清除失败(上游 `fiber.ts:569-576`),
  与演算的 ORestart 对失败的 fiber 不起作用不同;依赖换了实例仍不重跑。上游 `8dece7f` 已没有 `_setEpoch`、`_error`,
  适配层碰的这些内部要改过才能放到上游上,见 REFERENCE.md 9.2。)

### 10.6 dsh 服务端口(2026-11-29)

端口让 EDSL 的键直接对应宿主已有的服务(`cordis.js` 的 `definePort`;dsh 的端口在 `runtime/dsh.js`):

| 键 | put 的值 | 落到 | 宿主的登记 |
|---|---|---|---|
| `tools` | `{ name, description, parameters, output, execute, when? }` | `tools.register(def, { when })` | owned:经调用者的 `ctx.effect`,同层重名抛错 |
| `webServer` | `{ kind?, path, handler }` | `webServer.register(route)`,`kind` 默认 `exact` | bare:只返回裸 disposer,重名抛错 |
| | `{ upgrade: path, handler }` | `webServer.registerUpgrade` | bare |
| | `{ tapIndex: transform }` | `webServer.tapIndex` | bare |

两种登记在适配层里一样处理:登记返回的 disposer 放进撤销栈,owned 的同时从 fiber 上摘下。于是 bare 登记
也随卸载、中途失败和放弃加载按 LIFO 撤销。checker 的 A 类见证(先登记一批路由、最后才统一登记撤销,中途
撞名就泄漏)和 R1(先做效应、后登记逆)在这种写法下写不出来。宿主拒绝登记时抛错,即演算中被拒的操作,
加载失败并撤销已经登记的部分。端口没有冻结部分,不能 `read`;EDSL 插件也不能 `provide` 端口键。
`tools.restrict` 要 agent 的作用域,属于交集生命期,是 agent 作用域的端口(10.9)。

改写 whale-widget 时(10.7)又加了两种端口:

| 键 | 用法 | 说明 |
|---|---|---|
| `events` | put `{ event, handler }` → `ctx.on(event, handler)`,owned | 环境端口:不是服务,不进 Cordis 的 inject,总在场。监听器是对事件总线的贡献(OPLIB 第 5 节),随卸载撤销。与 `I.on` 不同:`I.on` 的反应是子 fiber,效应入栈;这里的 handler 是载荷,只在调用期运行 |
| `credentials`、`connection`、`deepseekAccount`、`sessionTitle` | `read` 得到宿主服务本身 | 只读端口:服务作为能力交给载荷。服务换了实例,Cordis 按 inject 重载依赖者,与读一个 EDSL 提供者的 F 相同。老宿主上没有的写进 `optional`,出现或消失时重载 |

**在真实宿主上的结果**(`edsl/dsh/demo/`,场景 `checker/real/scenarios/edsl-demo.json`,npm 发布版 dsh
0.2.2-rc.5)。演示插件用 EDSL 写,登记两条路由和一个工具,载荷经 `I.lazy` 惰性构造:

| 步骤 | 结果 |
|---|---|
| 装上 | ACTIVE;`/edsl-demo/*` 两条路由,GET 200;工具已登记 |
| 停用 | 路由 0 条,GET 404;工具消失 |
| 驱动占住第 2 条路由,再启用 | FAILED(`duplicate exact route "/edsl-demo/b"`);第 1 条路由已撤销,GET 404,表上只剩驱动的占位;工具未登记 |
| 撤掉占位,停用再启用 | ACTIVE;两条路由,工具已登记 |
| 停用 webServer | 插件 PENDING,工具随之撤销 |
| 重新启用 webServer | 插件重新 ACTIVE;两条路由重新登记(新的处理器),GET 200;工具已登记 |
| 最后停用 | 路由 0 条,工具 0 个 |

适配层跟上 ViewFail 之后(10.5),又用它重跑了 checker 的 P2 序列(`scenarios/p2-edsl-demo.json`,由
`make-fault-restart.mjs` 生成):占住第 2 条路由后启用,FAILED,第 1 条已撤销;接着重启 webServer,
**ACTIVE,两条路由,GET 200**。原插件在同一序列下内层一直 FAILED,只有重启插件才恢复(checker/FINDINGS.md P2)。
演示插件没有可选依赖,是单个 fiber,所以这里的恢复来自适配层,不是来自外壳结构。

(2026-12-27 在 `b81529f`(当天的提交)上重跑 `edsl-demo` 与 `p2-edsl-demo`,表与上一段逐格一致;输出在 WSL 的
`/root/real-audit-1227/b81529f-edsl-demo`、`b81529f-p2-edsl-demo`。今天的 `8ba761b` 在这个宿主上装不上:适配层自 `862e74c`
起只认版本表里的 Cordis,0.2.2-rc.5 带的 `@deepseek-ai/cordis@4.1.0` 不在表里,加载即拒绝,见 `HEAD-edsl-demo/edsl-demo/host.log`;
换到 0.3.0-rc.4(带的是表里的 `4.2.1`)上,`8ba761b` 的 `edsl-demo` 与上表逐格相同,见 `HEAD-03-edsl-demo`。)

第三行是与 checker 的 A 类插件(dshmarket、dsh-remote、dsh-whale-widget 等)对照的那一步:它们在同样的
撞名下留着第 1 条路由,由已经失败的旧实例应答,直到宿主重启。

写的时候遇到一处:演示插件的 `package.json` 声明了 `"type": "module"`,同目录下 CommonJS 写的载荷要用
`.cjs` 扩展名,否则路由一被调用处理器就抛错(宿主答 400)。

演示插件与 whale 都由前端生成(10.8)。

### 10.7 改写 dsh-whale-widget(2026-11-29)

`edsl/dsh/whale/` 是 dsh-whale-widget 0.4.2 的改写。原插件 4926 行,生命周期只占几十行,所以只改写生命周期,业务逻辑
作为载荷原样取自发布包,不复制、不改动。`engine.cjs` 把原插件的 `apply` 放在一个只记录的假 ctx 上运行:登记一律只记下、
返回空的 disposer,真正的登记由 EDSL 程序经端口完成(`edsl/racket/dsh.rkt`,OCaml 版 `edsl/ocaml/dsh_plugins.ml`,前端生成,10.8)。
记下的状态是资源(5.2 的句柄):获取时运行 `apply`,释放时运行它 `ctx.effect` 里的清理;路由处理器、监听器、`tapIndex` 都是
`I.lazy(载荷, [句柄, …])`。原插件的业务闭包共享一大块可变状态,5.1 的纪律下写不出来,资源句柄给了它合法的位置。记下的路由、
事件必须与程序声明的清单逐项相同,否则获取失败,以免原插件换了版本而程序还按旧清单登记。为此补了资源句柄(5.2)、`events`
环境端口和四个只读端口(10.6)。

程序结构与原插件相同:外层 `edsl-whale` put `dnsOrder {set: ipv4first}`(原插件在模块顶层设置、从不恢复,checker B 类;
现在是层,LAYERS.md L4),获取 root 资源,put `webserver/index-inject` 行(原插件特意不等服务),再 spawn 内层 `edsl-whale-core`
(inject webServer credentials connection events,optional deepseekAccount sessionTitle),内层获取 core 资源,put 4 个监听器、
26 条路由与 `tapIndex`。spawn 不带参数,内层自己再跑一遍 root 部分(只做登记,跑两遍无害)。与原插件的差别都在生命周期上:
路由撞名时已登记的部分撤销(A 类);dns 解析序随外层卸载恢复(B 类);`deepseekAccount`、`sessionTitle` 是可选依赖,变化时内层重载。

**在真实宿主上**(`checker/real/scenarios/edsl-whale.json`,dsh 0.2.2-rc.5;原插件的对照是 `whale.json`、`p2-whale.json`、
`whale-index-inject.json` 与 `process-state.json`,见 `checker/FINDINGS.md`):装上时两边都是 26 条路由、index-inject 1 行、dns
`ipv4first`;停用后改写不剩路由与 index-inject 行,dns 恢复 `verbatim`,原插件 dns 不恢复;驱动占住 `/dsh-whale/rua.gif` 再启用,
改写的内层 FAILED、已登记的 `image.png` 撤销,原插件把 `image.png` 留在表上由失败的实例应答;接着重启 webServer(P2),改写的
内层重新 ACTIVE,原插件仍 FAILED,只有重启插件才恢复。撤掉占位后停用再启用:改写 ACTIVE,原插件撞在自己留下的 `image.png` 上,要重启宿主。
停用、重新启用 webServer 时改写的内层 PENDING 再 ACTIVE。已登记的路由 GET 得
401(原插件的信任栅栏),说明应答的是原插件的处理器。P2 一行是 `errors/ViewFail.v` 的 VClear;当时适配层还没跟上 ViewFail,
恢复来自结构(内层有可选依赖,是外壳,webServer 换实例时 Cordis 重载外壳),之后适配层对所有插件都按 ViewFail 处理(10.5)。
(2026-12-27 在 `b81529f`(适配层已跟上 ViewFail)上重跑 `edsl-whale` 与四个对照场景,上面每一项都一致;输出在 WSL 的 `/root/real-audit-1227/b81529f-edsl-whale`、
`b81529f-whale`、`b81529f-p2-whale`、`b81529f-whale-index-inject`、`b81529f-proc-state`。)
本地 `edsl/test/whale.mjs`(真实 Cordis,宿主服务是桩,7 项)检查同样的几步,外加宿主缓存的旧处理器在重载后调用即抛错。

没有覆盖的:假 ctx 要求原插件的 apply 只做登记、不依赖登记的返回值,whale 满足,一般插件不一定;业务闭包在调用期做什么
(读写 `$DSH_HOME`、请求余额接口)不归演算管(5.2)。

### 10.8 前端认端口(2026-11-29)

10.6、10.7 的插件起初是手写的程序对象,前端不知道端口:Racket 与 OCaml 的键只有一种,`read webServer`、
`provide tools`、缺 `handler` 的路由都要到运行时才出错,环境端口 `events` 也没有合适的位置。现在两个前端都
认端口,演示插件与 whale 由前端生成(`racket/dsh.rkt`、`ocaml/dsh_plugins.ml`),两边的 AST、JS、分析报告
逐字相同,`edsl/dsh/*/index.mjs` 只是把生成的插件交给 `toCordis`。

**端口表只有一份**:`edsl/hosts/dsh.json`,列出每个端口的服务名(环境端口为 null)、能否 read、put 值的
形状(必需字段与可选字段,可有几种)。Racket 在展开期读它;`runtime/dsh.js` 读它并核对每个可 put 的端口都有
登记 API;OCaml 的 `ocaml/dsh.ml` 按它手写(不一致时运行时的形状检查在 put 时抛错)。

**端口跟宿主走,不跟名字走。** 示例里的 `tools` 是普通 EDSL 键(tools-host 提供),dsh 也有一个叫 `tools`
的端口。所以插件要声明宿主:Racket 写 `#:host dsh`,OCaml 由插件用到的端口决定(端口值带宿主名);生成的
插件对象带 `host: "dsh"`,适配层只对声明了这个宿主的插件把这些键当端口(`definePort(host, key, port)`)。
没有宿主的插件,同名键照旧。

| 检查 | Racket(展开期,`lang.rkt`) | OCaml(类型,`sym.ml`、`dsh.ml`) | 运行时(`cordis.js`) |
|---|---|---|---|
| 端口只能 inject 或 optional | `#:provide` 里写端口即报错 | 端口是 `('k, 'cap) Port.t`,不是 `Key.t`,进不了 `~provide`;用 `?ports`、`?optional_ports` 声明 | provide 端口键即 `EConflict` |
| 不能 provide | `provide` 端口即报错 | `provide` 只收 `Key.t` | 同上 |
| 只有只读端口能 read | 端口表没有 `read` 时报错 | `read_port` 只收 `read_cap` 的端口 | 端口没有 `read` 即抛错 |
| put 值符合形状 | 值必须是 `record` 字面量,字段集合要符合某一种形状 | `put_port` 只收 `'sh arg`,只能由 `Dsh.Make` 的构造子(`route`、`tool`、`listener`…)造出,字段即带标签参数;把路由交给 `tools` 是类型错误 | `checkShape`:手写对象也逃不过 |
| 用到未声明的端口 | 同普通键 | 端口的 `'k` 与普通键共用 `'a`/`'o` | 同普通键 |

反例:`racket/bad/port-{read,provide,shape,literal}.rkt`、`ocaml/bad/port_{read,provide,shape}.ml`,
`check.sh` 确认它们都被拒绝,报错指向源码位置。

为了写出 whale,语言还加了两样:`(x <- resource path e …)` 绑定资源句柄(5.2),OCaml 的 `resource` 相应地
收一个续延;以及 `list` 表达式(资源参数里的路由清单)。`resource` 原来的语句形式照用,只是生成的 JS 多绑
一个变量。

验证:`check.sh` 全过(两版输出逐字相同、反例全被拒、rt.js 与真实 Cordis 上的测试、whale 测试换成生成的
插件后 7 项照过);真实宿主上用生成的插件重跑 `edsl-demo`、`p2-edsl-demo`、`edsl-whale` 三个场景,结果与
手写版相同(10.6、10.7 的表)。

### 10.9 交集生命期(2026-11-29)

插件 P 给 agent A 挂的效应(如 `tools.restrict`)要在 P 与 A 任一方结束时撤销,生命期是两者的交集。
演算的编码(EXTENSIONS.md 第 3 节,`Ext/Intersect.v`,安全、包含、活性、恢复已证):效应是 P 的反应子 fiber,
处理器按事件载荷实例化(`I-React n i e`),子 fiber 依赖 A 的条目键;P 卸载时等子 fiber 退出,A 离开时子 fiber
的目标变为 ⊥,而守卫 `held` 保证在效应撤销之前 A 一项也不撤销。

**语言。** `on` 可以带作用域:

```racket
(define-plugin edsl-dsh-gate
  #:host dsh
  (on "agent/created" (ev) #:scope agent (field ev agent)
    (put restrict (record [deny (list "edsl_demo_echo")]))))
```

`#:scope s e`:反应子 fiber 依赖作用域 `s` 的实例 `e`(`e` 可以用载荷 `ev`)。作用域及其端口在宿主的端口表里
声明(`hosts/dsh.json` 的 `scopes`;dsh 的 `agent` 作用域有一个端口 `restrict`,形状 `{deny, allow?}` 或
`{allow}`)。作用域端口只能在这样的反应里 put。OCaml 版是 `on_scoped ev agent (fun ev -> field ev "agent")
(fun _ here -> put_scoped here restrict (D.deny …) done_)`:处理器收到见证 `'s here`,`put_scoped` 要它,所以
作用域端口在反应之外用不了;`Scope.port` 也不是 `Port.t`,`put_port` 不收。插件只用作用域、不用端口时,OCaml
用 `~host` 写明宿主。两版输出逐字相同。反例 `racket/bad/scope-{outside,unknown,shape}.rkt`、
`ocaml/bad/scope_outside.ml` 都被拒绝。

生成的 JS 是 `I.on(ev, handler, { name, of, ports })`,`of` 由载荷算出作用域实例。

**rt.js。** 照演算的编码实现:子 fiber 另外 inject 键 `agent#<id>`(agent 提供它),`restrict` 的 put 是这个
绑定上的一条贡献。`test/scope.js`(5 项)检查两个方向的撤销,以及守卫:agent 卸载时,在限制撤销之前它连
比 provide 更晚的资源都不释放(50 个随机调度);把 `held` 去掉,这一项即失败。

**Cordis 适配层。** 作用域由宿主声明(`defineScope`,dsh 的在 `runtime/dsh.js`):如何从实例取上下文
(`agent.ctx`)、实例是否还在、怎样观察它结束(`agent/disposed`,载荷的 agent 是同一个对象)。反应子 fiber 是
P 的子 fiber,P 卸载时随撤销栈撤销;同时监视实例结束,结束即 dispose 子 fiber。子 fiber 里 put 到 `restrict`,
落到 `agent.ctx` 的 `tools.restrict(filter)`,返回的 disposer 进撤销栈。宿主插件的事件载荷是宿主的对象,
不冻结。`test/scope.mjs`(真实 Cordis,agent 是一个 fiber,7 项,含前端生成的 gate):两个方向的撤销、两个
agent 互不影响、宿主拒绝(空过滤器)时反应子 fiber 失败而插件与 agent 照常、形状不符在运行时拒绝;不监视
`agent/disposed` 时,agent 先结束那一项即失败。

与演算差的一点:演算保证效应撤销之前 agent 一项也不撤销;Cordis 上 agent 不是 EDSL 的 fiber,它的卸载
不等我们的子 fiber。好在 dsh 的限制登记在 agent 自己的作用域上,agent 结束时宿主连同作用域一起拆掉,
不会残留;剩下的只是次序,不是泄漏。演算里 agent 结束后子 fiber 停在 Inactive,直到 P 卸载才移除;适配层
直接 dispose 它(EXTENSIONS.md 3.2 的"一次性"语义),dsh 的 agent id 不复用,两者没有区别。

**在真实宿主上的结果**(`edsl/dsh/gate/`,场景 `checker/real/scenarios/edsl-gate.json`,先装演示插件;
驱动新增 `agentCreate`、`agentDispose`、`agentTool`:在一个属主 fiber 里 `agentLoop.create(id)` 建 agent,
dispose 属主即结束 agent,`tools.get(name, agent)` 看 agent 作用域里的工具):

| 步骤 | 结果 |
|---|---|
| 建 a1、a2 | 演示插件的工具在 a1、a2 中都看不见,全局仍在;每个 agent 一个反应子 fiber |
| a1 结束 | 它的反应子 fiber 移除;a2 仍受限 |
| 停用插件 | a2 中重新看得见;`agent/created` 上没有它的监听器 |
| 再启用 | a2(早于插件)不受限:反应只对之后的事件;新建的 a3 受限 |
| agent 都结束 | 没有残留的反应子 fiber |

(2026-12-27 在 `b81529f` 上重跑,逐格一致;输出在 WSL 的 `/root/real-audit-1227/b81529f-edsl-gate`。今天的提交在 0.2.2-rc.5 上跑不起来,原因见 10.6 末。)

对照 dsh-windows-mcp:它的限制只在 `agent/disposed` 时释放,插件卸载时不释放(PLUGIN-AUDIT,`lib/index.js`
515–566);"停用插件"那一行就是它漏掉的方向。windows-mcp 还会在启用时对已有的 agent 补上限制(经
`agents.list()`);EDSL 的反应只回应事件,这一点要另加一个"对已有实例"的入口,还没有做(后来的 `each` 即是,10.34)。

**对拍(同日)。** rt.js 的带作用域的反应已与 `Ext/Intersect.v` 逐步对拍(difftest/README.md "rt.js 对拍"末段):
`ExtractRt.v` 抽取带处理器族的组件表与 `I-React`(放在 `ViewFail` 的 `vstep` 下),驱动的脚本多了 `emit e`。
长度 4 的 182 856 次运行全部一致;反应子 fiber 不依赖作用域键、或去掉守卫 `held`,都会被查出。

挂子插件见 `mount`(10.59),对已有实例补做见 `each`(10.34)。

### 10.10 改写 dsh-windows-mcp(2026-11-29)

`edsl/dsh/wmcp/` 是 dsh-windows-mcp 0.2.11 的改写,程序在 `racket/dsh.rkt`(OCaml 版 `ocaml/dsh_plugins.ml`),做法与 whale
相同(`engine.cjs`,假 ctx)。原插件做五件事:诊断工具、6 条路由、调度守卫(`tools.guard`)、展开工具,以及按 agent 限制工具的
"门"。它的业务状态在模块顶层,`apply` 只能跑一次,所以外层 `edsl-wmcp` 获取 `root` 资源,经键 `wmcp` 把句柄提供给两个子 fiber
`edsl-wmcp-tools`(工具与守卫)与 `edsl-wmcp-web`(6 条路由),各用 `part` 资源调用原插件对应的 `inject` 回调;webServer 重启
只重载路由那一支。为此 `seal` 改为让资源句柄原样通过。经提供的键把数据交给子 fiber 正是演算的写法;键是全局的,后来由键卫生
(10.18)改为私有名,子插件用 `#:local`。工具的描述与 schema 是 put 的数据,程序照原插件实际登记的定义重述,`test/wmcp.mjs`
核对一致。端口表补了 `tools`、`webServer` 可 read,`tools` 的形状 `{guard}`,只读端口 `sessions`、`agents`(OCaml 另起 `tools_view`)。

**门是资源而不是 `restrict` 的 put。** deny 集合随授权、展开与工具表变,put 是一次静态的数据,写不出"随外部状态变化的贡献"。
所以每个 agent 的门是带作用域的反应(`on agent/created #:scope agent`)里获取的资源:获取时调用原插件的 `agent/created` 监听器,
释放时调用 `agent/disposed` 监听器;交集生命期由语言保证,限制的内容归载荷。启用前就在的 agent 由 pre-step 监听器补上,`root`
释放时撤掉见过的每个 agent 上的限制。这是语言的一个缺口:状态相关的贡献只能写成资源。`observe`(10.58)补上了它,门改为经
`observe` 读到 deny 集合后自己 `put restrict`(10.61)。

`test/wmcp.mjs`(真实 Cordis,宿主服务与 agent 是桩,7 项)查装上、元数据一致、agent 出现即受限、webServer 重启时门不受影响、
agent 结束即撤、卸载全撤、再装。真实宿主上(`checker/real/scenarios/edsl-wmcp.json` 与 `wmcp-lifecycle.json`;原插件是 npm 的
`dsh-windows-mcp@0.2.11`):

| 步骤 | 改写 | 原插件 |
|---|---|---|
| 装上 | 6 条路由;a1 中看不见展开工具 | 同 |
| 停用 | 路由、工具 0 | 路由 6 条残留(旧处理器) |
| 停用后驱动登记同名 `windows_desktop` | a1 中看得见 | 看不见:限制留在 agent 上 |
| 再启用 | 6 条新处理器 | 仍是旧的 6 个 |
| 重启 webServer | 重新登记;a2 仍受限 | 这时才登记上新的 6 条 |
| 最后停用 | 路由 0 | 路由 6 条残留 |

(2026-12-27 在 `b81529f` 上重跑两个场景,逐格一致;输出在 WSL 的 `/root/real-audit-1227/b81529f-edsl-wmcp`、`b81529f-wmcp-lifecycle`。)

第三行是 PLUGIN-AUDIT 记的"插件卸载时 restrict 泄漏",第一次在真实宿主上看到。不在 EDSL 里的:安装器改写补丁文件、后台的
版本检查(调用期之外的异步工作)。

### 10.11 运行时的原语:计时器(2026-11-29)

`resource` 原来只接载荷模块,`release` 是不是 `acquire` 的逆整块是载荷义务(5.2)。现在它也接**原语**:以名字
写,逆由运行时给出、审一次(清单与判据见 [PRIMITIVES.md](PRIMITIVES.md))。先做的是计时器:

```
(resource interval 1000 (js "payload/tick.js" "beat"))   ; 每秒一次,卸载即停
(resource timeout 50 (js "payload/tick.js" "once"))      ; 50 毫秒后一次,卸载时没到就取消
```

OCaml 里是 `interval ms f k`、`timeout ms f k`。两种写法生成同一行 `I.resource(prim("interval"), [1000, …])`,
与载荷模块的 resource 走同一条路:入撤销栈、交回不透明句柄、释放失败记为泄漏。所以**组合不需要新东西**:程序里
相继的几个 resource 就是顺序组合,撤销栈逆序释放,中途获取失败时已获取的前缀照常释放,这些都是撤销栈已有的
性质(#11 证明了每次获取恰好一个结局)。新增的只是"原语的逆是真的逆"这一条,由 `rt.js` 的 `prims` 一处承担。

- **实现**:`rt.js` 的 `prims`,rt 与 Cordis 适配层共用(适配层不用改:它本来就调 `mod.acquire`/`mod.release`)。
  没有用 dsh 的 `TimerService`(`ctx.interval` 等):那样插件要 inject `timer`,而计时器与宿主无关。两者语义
  相同,只差一处:dsh 的 `ctx.timeout` 到时即从 fiber 上摘下,这里到时后撤销栈上那一项照旧留着,release 什么也
  不做。回调抛错不捕获,与 `TimerService` 相同。
- **回调随释放作废**:release 先作废、再清除计时器,所以宿主已经排进队列的回调在 release 之后也不会运行。回调
  通常是载荷闭包,第一次到时才构造,加载期间载荷效应仍然为零。
- **检查**:原语名与参数个数在展开期(Racket)或类型上(OCaml)检查;毫秒数写成字面量时展开期检查
  (interval 要大于 0,timeout 不小于 0),不是字面量的由 acquire 在运行时检查,不合法即获取失败。
  反例:`racket/bad/prim-unknown.rkt`、`prim-arity.rkt`、`prim-delay.rkt`,`ocaml/bad/prim_arity.ml`。
- **测试**:`examples` 加了插件 `ticker`(两版前端输出逐字相同)。`test/prim.js` 在 rt.js 上用假时钟查 7 项:
  装上时载荷未构造、按时调用、卸载即清除且不再调用、已排进队列的回调在释放后不运行、restart 换新计时器、
  获取失败时前缀照常释放、未知原语。`test/prim.mjs` 在真实 Cordis 上查 3 项,含依赖离开时计时器随插件撤回、
  回来后重新排上。都已接进 `check.sh`。

计时器属于贡献式的逆:每次获取一个新的计时器,释放只清它自己,与别人做什么无关。按 `Services/Tiers.v`,这样的
服务既可撤销又可合流;合流仍只覆盖启动时获取的计时器,反应里获取的只有恢复精确。

### 10.12 运行时的原语:长寿子进程(2026-11-30)

PRIMITIVES.md 第 4 节的第二项。审计里子进程的问题不在"会不会杀",而在**所有者**:进程由外壳或模块级对象持有、
登记晚于启动、只杀直接子进程。原语把启动与终止交给撤销栈上的同一项:

```
(p <- resource process "node" (list "-e" "...") (record [env (record [EDSL_TAG "daemon:"])]))
(put tools (record [name "daemon"] [prio 0] [exec (js "payload/pipe.js" p)]))
```

OCaml 里是 `process ?opts cmd args k`。选项可省,只有 `cwd` 与 `env`;`env` 叠在宿主的环境之上,只进子进程,
不写 `process.env`(PRIMITIVES.md 第 2 节"写 `process.env`"那一行的替代)。

- **逆**:POSIX 上子进程以 detached 启动,自成进程组,release 向整组发 SIGKILL;组长先退出、孙进程还在时组仍在,
  照样杀掉。Windows 上没有进程组,用 `taskkill /T /F` 按父子关系终止进程树,子进程已经退出时什么也不做(父子
  关系已断,pid 也可能被重用)。不在逆之内的:POSIX 上主动 `setsid` 脱离进程组的孙进程,Windows 上父进程先死
  的孙进程。要连这些也兜住,得用 Job 对象(dsh 的 `subprocess` 服务用的就是它)或 cgroup,不是 Node 能单独做的。
- **获取失败**:命令不存在或没有权限时 Node 同步给出 `pid === undefined`,acquire 即抛错,与其余获取失败一样:
  fiber 失败,已获取的前缀照常释放。
- **强制终止**:没有"先请求退出、超时再杀"的体面关闭。那要异步的 release,而演算里释放是一个原子步。要体面
  关闭,由载荷在调用期自己关;release 是兜底。
- **自行退出**:撤销栈上的那一项照旧留着(与 `timeout` 到时相同),不触发重载:进程退出不是演算里的事件。
  载荷经 `exited` 得知;要让它驱动生命周期,用外部失败的选项 `crash`(10.56)。
- **载荷拿到什么**:句柄交给载荷时换成 `{ pid, stdin, stdout, stderr, exited }`,拿不到 `ChildProcess`,
  所以载荷 kill 不了、unref 不了它,也不会让它脱离所有者。管道在载荷取用之前不流动。
- **没有用 dsh 的 `subprocess` 服务**:它的进程随**提供者**撤销,不随调用者(PRIMITIVES.md 第 1 节),
  且要 inject 宿主服务;与计时器一样,这个原语与宿主无关。

**检查**:命令、参数、选项写成字面量时展开期检查(命令是非空字符串、参数是字符串、选项只有 `cwd` 与 `env`),
其余由 acquire 在运行时检查;参数个数在展开期或类型上检查。反例:`racket/bad/prim-process.rkt`、`prim-args.rkt`。

**测试**:`examples` 加了插件 `daemon`(两版前端输出逐字相同)。`test/proc.js` 在 rt.js 上起真实的进程查 8 项:
装上时载荷未构造、环境只进子进程、工具经子进程的管道回显、卸载即 SIGKILL 且旧闭包作废、restart 换新进程、
卸载时孙进程一并终止、子进程自己退出后组里残留的孙进程照样终止且不记泄漏、命令不存在时获取失败而前缀照常释放、
运行时的参数检查。`test/proc.mjs` 在真实 Cordis 上查 3 项,含依赖离开时子进程随插件终止、回来后起新的。
变异检查:只杀组长时"孙进程一并终止"失败;不以 detached 启动时卸载那一项失败(进程没有退出)。
这些测试只在 POSIX 上跑(`check.sh` 在 WSL 中)。Windows 分支另用一个一次性脚本在 Windows 的 Node 24 上手工跑过:
进程树、自行退出后 release、启动失败、env 都与 POSIX 一致,只是被 `taskkill /F` 终止的进程退出码是 1、没有信号。

按调用的短命子进程经调用期作用域获取(10.13 的 `c.run`)。

### 10.13 调用期作用域(2026-11-30)

载荷闭包在调用期(工具执行、路由处理器)发起的工作原先不归任何人:插件卸载后,工具里起的子进程照跑,计时器照响,
请求照发(5.2 末尾、PRIMITIVES.md 第 1 节的"按调用的短命子进程")。闭包随撤销作废(`seal`)只挡住新的调用,
挡不住在途的。

**做法:作用域本身是一个原语。**

```racket
(define-plugin runner
  #:inject (tools)
  (c <- resource calls)
  (put tools (record [name "run"] [prio 0] [exec (js "payload/run.js" c)])))
```

OCaml 里是 `calls (fun c -> ...)`。`calls` 不要参数,句柄交给载荷后换成作用域对象,载荷在调用期经它获取:

| 方法 | 作用 |
|---|---|
| `c.process(cmd, args, opts)` | 同 `process` 原语(10.12);进程退出时即运行它的逆(POSIX 上清理组里残余的孙进程)并移出作用域 |
| `c.run(cmd, args, opts)` | 短命子进程:关掉 stdin,收集输出,兑现 `{ code, signal, stdout, stderr }` |
| `c.timeout(ms, f)`、`c.interval(ms, f)` | 同计时器原语(10.11);单次的到时即移出 |
| `c.release(x)` | 提前释放上面任一项获取的东西 |
| `c.within(async (k) => …)` | 开一个子作用域,函数兑现或拒绝时关闭:一次调用里获取的东西随调用结束释放 |
| `c.signal` | 作用域关闭时中止的 `AbortSignal`,交给 `fetch` 之类 |

示例的载荷每次调用都写成 `c.within((k) => k.run(...))`:调用结束即释放,插件卸载时也释放。

**逆。** 关闭作用域就是先中止 `signal`,再把仍持有的项按获取的逆序各自释放。用的是已经审过的原语的逆,子作用域
是父作用域里的一项,随父作用域关闭。关闭之后再获取即抛错。新增的只有"作用域"这一层簿记,外部世界的逆一个也没有
新增,所以 PRIMITIVES.md 的判据(贡献式的逆)照旧成立:作用域只销毁自己获取的东西。某一项释放失败时,其余照常
释放,关闭最后抛出汇总的错误,撤销栈据此记为泄漏(`errors/Resource.v`)。

**次序。** 闭包要用句柄,所以把闭包贡献出去的 put 必然在 `resource calls` 之后入栈、先撤销。卸载时先作废闭包,
不再有新调用;再关作用域,在途调用获取的东西全部释放。两步之间在途调用还能获取,关闭时一并释放。这是 5.2
"资源句柄"那段的次序论证,换了一种资源而已,不需要新的机制,也不碰适配层(它本来就调 `acquire`/`release`)。

**语言的边界。** 作用域只管经它获取的东西。载荷绕开它(直接 `require("child_process")`、直接 `setTimeout`)
仍然漏,这与载荷义务的其余部分(5.1)相同,要靠载荷 lint(10.15)。`signal` 只是请求:收到中止的 `fetch`
会拒绝,不理它的代码照跑。调用本身不会因作用域关闭而被打断,它只会看到自己获取的东西被释放(子进程以 SIGKILL
结束、计时器不再响、再获取抛错)。

**检查**:参数个数在展开期或类型上检查,反例 `racket/bad/prim-calls.rkt`。

**测试**:`examples` 加了插件 `runner`(两版前端输出逐字相同)。`test/calls.js` 在 rt.js 上起真实的进程,查 10 项:
- 装上时作用域为空、载荷未构造;
- 一次调用的子进程在调用结束时移出;
- 命令退出时留下的孙进程在调用结束前终止;
- 插件卸载时有在途调用:一步一步撤,撤到 put 时工具已作废,作用域还开着,在途进程还在;再撤一步作用域关闭,
  在途的子进程和孙进程终止,调用以 SIGKILL 结束,没有泄漏;
- restart 换新作用域;
- 计时器在作用域里:单次的到时移出,周期的随关闭清除,可以提前释放;
- 关闭之后 `signal` 已中止,再获取抛错;
- 子作用域在调用兑现或拒绝时关闭,父作用域关闭时在途的子作用域一并关闭;
- 不经 `within` 直接起的进程退出即运行逆;
- 某一项释放失败时其余照常释放,关闭抛出汇总的错误。

`test/calls.mjs` 在真实 Cordis 上查 3 项,含依赖离开与插件卸载时有在途调用。

变异检查:关闭时不释放持有的项,在途调用不结束;`within` 不关子作用域,调用结束后作用域不空;进程退出时
不运行逆,直接起的进程留下孙进程(这一项起初没被抓到,因为 `within` 在调用结束时也会关子作用域,把它遮住了,
所以补了"不经 `within`"那一项)。Windows 上用一次性脚本手工跑过短命调用与关闭时终止在途调用,结果一致。

载荷 lint 见 10.15;作用域里的服务器与出站连接见 10.14,Worker 见 10.17。

### 10.14 运行时的原语:监听端口的服务器、出站连接;异步获取(2026-11-30)

PRIMITIVES.md 第 4 节第 3 项里的前两样。

```racket
(s <- resource listen 0 (js "payload/hello.js" "hello"))    ; 端口 0 由系统选;处理器是载荷闭包
(w <- resource connect "ws://127.0.0.1:18644/edsl")          ; 连上才算获取到
```

OCaml 里是 `listen ?opts port handler k` 与 `connect ?opts url k`。调用期作用域里对应 `c.listen`、`c.connect`。

**listen**:在 `host:port` 上起一个 HTTP 服务器。`host` 只收 IP 字面量,默认 127.0.0.1,不经 DNS,默认也不对
局域网开放。释放时停止监听,并销毁所有还开着的连接,包括在途的请求和升级过的连接。只调 `server.close()` 不够:
它只停止接受新连接,Node 19 起再加上关掉空闲的 keep-alive 连接;在途请求和升级过的连接还会把数据交给已经卸载的
插件。载荷拿到 `{ port, host, upgrade(fn) }`:实际端口(回调 URL 要用),和登记升级处理器的入口(只能登记一次)。
释放之后到达的请求不再交给处理器。

**端口号是登记名**(PRIMITIVES.md 第 1 节、审计第 4 节 R3)。两个插件要同一个固定端口时,由操作系统裁决:后来的
获取被拒(EADDRINUSE),即演算里被拒的操作,fiber 失败,已获取的前缀照常释放。这就是端口上的相遇受控,不需要在
语言里另记一张端口表。

**connect**:出站的 WebSocket 连接,用运行时自带的 `WebSocket`(Node 22 起是全局的;没有它的运行时获取即失败)。
连上(open)才算获取到,连不上即获取被拒。释放时由客户端发起关闭。载荷拿到 `{ url, protocol, send, on, closed }`,
拿不到 WebSocket 对象本身。释放之后不再有消息交给载荷,`send` 即抛错。对端断开时,撤销栈上的那一项照旧留着,
与子进程自行退出相同,不触发重载。重连是载荷的事,在调用期作用域里用 `c.connect` 与 `c.timeout` 写:断开的连接
即移出作用域。只做了 WebSocket:审计里的出站连接(onebot-qq 正向 WS、dsh-im 的各通道、ds-harness-remote 中转)
多半是它;裸 TCP 没有插件直接用,官方 SDK 内部建的连接(qqbot)碰不到。

`connect` 有获取超时:`(resource connect url (record [timeout 5000]))`,默认 10 000 毫秒。超时之内没连上,
就放弃这次连接,获取被拒。下面会看到,在途的获取会挡住卸载,超时给这段等待一个上界。

**异步获取。** 这两个原语都得等外部世界的回答:绑没绑上,连没连上。Node 的 `listen` 带 host 时先走 `dns.lookup`,
同步时还不知道结果。所以 `acquire` 可以交回 promise:
- 这时 fiber 记下 `pending`,回答到来之前什么也不做;
- 回答到来后的那一步提交(入撤销栈,交回句柄)或失败(与同步获取失败相同)。

这就是演算里那一个原子的 `LStep`,只是它在宿主里要花时间。

**等回答期间加载要被放弃时(依赖离开、dispose、restart),先让在途的获取落地,再照常卸载。** 转去卸载(divert)
和 restart 都等回答:获取成功就照常提交进撤销栈,接着由卸载按 LIFO 释放;失败就什么也没有。这正是核心演算本来
的规定:`may_step` 让在途的一步在目标变了之后落地(论文的 inertial host)。dsh 的 Cordis 也是这样做的,它卸载
时先等在途的那次迭代。于是每个物理获取都进过撤销栈,#11 的精确结局(`all_unloaded_exact`)直接适用,
errors/RESOURCE-EXACTNESS.md 末段说的"放弃的加载里从未提交的物理获取"在我们的运行时里不会出现。
- rt.js:`Manager.step` 在 loading 时先看 `pending`,再看要不要转去卸载;restart 遇到在途的获取时推迟到提交之后
  (`restartAfter`)。
- 适配层:Cordis 在这次迭代落地之前不跑 disposer。假如这个前提不成立,适配层就大声报错,而不是悄悄兜底。

代价是卸载要等外部世界回答。`listen` 绑定几乎是瞬时的;`connect` 遇到不回握手的对端时,卸载最多等到获取超时。

这一版起初用的是补偿:等回答时就转去卸载,回答晚到时由运行时立即释放,不进撤销栈。这多了一样机制,也多了一条
没有证明的义务(#11 只覆盖已提交的获取),而且在 Cordis 上那条路根本走不到。所以同日改成了现在的做法,补偿已经删掉。

调用期作用域里的 `c.listen`、`c.connect` 不同:作用域关闭(释放)是撤销栈上的一个原子步,等不了回答。所以作用域
关闭后才兑现的请求立即释放,并拒绝调用者。这是作用域这个资源自己的逆的一部分(它要释放经它获取的一切,包括在途
的),不涉及演算的撤销栈。

改 `step` 之后重跑了 rt.js 与抽取的 `step` 的对拍(`difftest/rt/run.sh 3`,核心库与交集库),仍然 0 分歧。
对拍的组件库里没有异步获取,所以这只说明同步的那部分没有变,没有覆盖异步获取本身。

**检查**:端口写成字面量时要在 0..65535,选项字段只能是 `host`;URL 写成字面量时要以 `ws://` 或 `wss://` 开头,
选项字段只能是 `timeout`,写成字面量时要是正整数。反例:`racket/bad/prim-listen.rkt`、`prim-connect.rkt`、
`prim-connect-timeout.rkt`。

**测试**:`examples` 加了插件 `web`、`link`(两版前端输出逐字相同)。

`test/net.js` 在 rt.js 上查 17 项(WebSocket 对端由 `test/wsserver.js` 提供,不引外部库):
- 等回答时 fiber 不走、回答到来后提交;
- 处理器第一个请求到来时才构造;
- 卸载时 keep-alive 的连接销毁;卸载时在途的请求和升级过的连接也销毁;
- 固定端口被占时后来的获取被拒、前缀照常释放;固定端口上 restart 立刻能重新绑定;
- 等回答时 dispose:回答到来之前还在加载,之后先提交、再经撤销栈释放;等回答时 restart:推迟到提交之后;
- 运行时的参数检查;
- connect:收发,卸载时由客户端发起关闭,之后 `send` 抛错;对端断开不触发重载;连不上即获取被拒;
- connect 的超时:对端不回握手时超时即被拒,半开的连接关掉;等握手时 dispose,卸载等到超时为止;选项检查;
- 调用期作用域里的两个原语:断开即移出,关闭作用域时停止监听、关闭连接;`listen` 等回答时作用域关闭,兑现即释放并拒绝。

`test/net.mjs` 在真实 Cordis 上查 7 项,含依赖离开、端口冲突时 FAILED、连不上时 FAILED、等回答时卸载(先提交、
再经撤销栈释放)。

变异检查:
- 释放时不销毁连接:起初没被抓到,因为 Node 自己会关空闲的 keep-alive 连接,所以补了在途请求与升级连接那一项;
- 等回答期间 fiber 照走、释放时不关 WebSocket:都会失败;
- 先转去卸载、丢下在途的获取(没有补偿时就是泄漏)、restart 不等在途的获取、`connect` 不设超时:都会失败
  (最后一个表现为测试挂住)。

Windows 上用一次性脚本跑过:端口冲突被拒、释放后立刻重新绑定、在途请求被重置、WebSocket 收发与由客户端关闭、
连不上被拒,都与 POSIX 一致。

三处写测试时才知道的:
1. 关闭后紧接着的连接得到的是 ECONNRESET 而不是 ECONNREFUSED:监听套接字到这一轮事件循环结束才真正关掉,
   其间到达的连接会被内核重置。两种情况下处理器都收不到请求。
2. 全局 http agent 默认 keep-alive,复用已被我们销毁的连接时会 "socket hang up"。这正是释放的效果,测试里的
   请求因此不复用连接。
3. 测 `connect` 超时时,不回握手的那个对端起初像是一直留着一个半开的连接。其实客户端早关了:服务端的
   套接字没有读数据,处于暂停状态,读不到对端的 FIN,也就永远不会触发 `close`。服务端加上 `resume()` 之后,
   超时那一刻连接就关掉了。

还没有做的:`listen` 没有获取超时(绑定不经
DNS,几乎是瞬时的)。

### 10.15 载荷 lint(2026-11-30)

EDSL 的保证有一部分写的是"载荷满足纪律时成立"(5.1、5.2):载荷是不透明的 JS,演算看不见。原语和调用期作用域
给了载荷一条合法的通道,但拦不住它绕开:直接 `require("child_process")`、直接 `setInterval`、往 `globalThis`
上挂缓存。这些正是审计里最常见的 bug。`edsl/lint.js` 静态检查这条纪律,把保证的措辞从"载荷满足纪律时"收紧到
"载荷通过 lint 时"。

```sh
node lint.js out/racket/examples.js out/racket/dsh.js
```

**查哪些文件。** 从生成的插件出发:`I.lazy("p", …)` 引用的是**闭包载荷**,`payload("p")` 引用的是**资源模块**。
再顺着相对的 `require` 传递,被引用的模块继承引用者的角色(两种都有时按闭包算)。所以 lint 查的正是插件实际会
运行的载荷,不多也不少。

**规则。**

| id | 查什么 | 该怎么写 |
|---|---|---|
| `effect-module` | `require` 会直接作用于外部世界的模块:`child_process`、`net`、`http(s)`、`worker_threads`、`timers`、`vm`… | 经句柄或调用期作用域获取(`c.run`、`c.listen`…) |
| `effect-api` | 引用 `setTimeout`/`setInterval`/`setImmediate`、`WebSocket`、`Worker`(起别名也算),`fs.watch`/`watchFile` | `c.timeout`、`connect` 原语、`watch` 原语(`c.watch`) |
| `global` | `globalThis`、`global`、`window`;`process` 上除只读常量(`execPath`、`platform`…)以外的东西,包括 `process.env` | 跨实例的共享改为服务,环境放进子进程的 `env` |
| `module-state` | 顶层的 `let`/`var`、顶层的可变容器(`new …`、数组或对象字面量)、顶层给属性赋值 | 状态放进资源(10.7 的资源句柄);不可变的用 `Object.freeze` |
| `top-level` | 模块顶层的调用与语句(`require`、`Object.freeze`、`Symbol` 除外) | 模块顶层不能有外部效应(5.2) |
| `dynamic` | `require`/`import` 的参数不是字面量、`import()`、`eval`、`Function` | lint 追不到,报出来而不是放过 |
| `opaque-module` | `require` 了 npm 包 | lint 看不到里面 |
| `unresolved` | 相对的 `require` 找不到文件 | — |

**资源模块是逃生口。** 它的 acquire/release 本来就直接作用于外部世界,逆是载荷义务(5.2),所以不查前两条。
其余照查:模块顶层仍不能有效应,模块级状态仍是跨实例共享的。汇总里把逃生口逐个列出:它们是可信基里 lint
不担保的部分。原语(10.11–10.14)出现之后,大部分资源都能写成原语,逃生口应当越来越少。

**Worker 脚本是第三种角色**(10.17 加的):`prim("worker"), ["p", …]` 引用的脚本跑在自己的线程里,线程
terminate 时它的句柄一并关掉。所以计时器、线程自己的全局、模块级状态、顶层效应都不查;`effect-module` 只查
逃出线程的(`child_process`、`cluster`,以及追不到的 `vm`、`inspector`)。同一个模块被不同角色引用时,按最严的
闭包查。

**例外。** 在那一行行尾,或者单独一行写在它上面:`// payload-lint-allow 规则[,规则]: 理由`。理由必填,规则名要
存在,没用上的 allow 也报错,免得例外清单烂掉。汇总列出全部例外。现有的 14 条例外是两类:
- 测试载荷的计数器(`echo.made` 等),只供测试检查;
- whale、wmcp 的 `engine.cjs` 从 `process.env` 定位原插件的发布包,再动态 `require` 它。

后者正是上次提到的"包进资源里的原插件代码":lint 看不到里面,例外的理由写明它的效应由所在资源的释放兜底。
这样它在报告里是看得见的,不是悄悄放过的。

**为此改的代码。** 三个载荷的分派表 `factories` 与两个 `engine.cjs` 里的 `{ acquire, release }` 对象包上了
`Object.freeze`,如实声明它们不可变。行为不变,whale、wmcp 的测试照过。

**是近似,不是证明。** 追不全的写法(动态 `require`、`eval`)报 `dynamic`,不放过。但 lint 不做数据流:
- 经第三方库间接起进程、经参数传进来的 `setTimeout`、把可变状态藏在闭包外层的函数里,都看不出来;
- 同名的局部变量会被当成全局的计时器而误报,这种保守的误报用 allow 说明。

运行时隔离见第 11 节第 2 条:不用 `vm`、ShadowRealm,SES 的试验见 10.24、10.54。`effect-module` 一条在运行时的对应见 10.22。

**测试**(`test/lint.js`,接进 `check.sh`,14 项):
- `test/lint/` 下 13 个反例:每条规则一个、例外的写法(没写理由、规则名写错、没用上)、写对了的例外、守纪律的
  载荷、资源模块只报后几条、角色沿 `require` 传递(同一个辅助模块被闭包引用时报,被资源模块引用时不报)。每个
  反例的文件头写明角色与期望的规则(按出现次数)。
- 生成的插件引用的 19 个载荷模块全部通过。

变异检查:资源模块也查效应、不查计时器、不报没用上的 allow、角色不传递,都会失败。起初 `effect-api` 只查对
`setTimeout` 的调用,`const t = setTimeout` 起个别名就绕过去了;改成只要引用到这个名字就报,反例里加了这一行。

作为参考,对两个原插件的入口文件跑一遍(不进测试,按闭包查):
- dsh-whale-widget 0.4.2 报 60 处:模块级状态 30、全局 13、计时器等 9、顶层效应 6、效应模块 2;
- dsh-windows-mcp 0.2.11 报 38 处:入口文件 13 处,其余 25 处在它相对 `require` 的 6 个模块里(lint 顺着 `require` 查)。

还没有做的:没有数据流,见上。客户端(DOM)的原语见 10.60。

### 10.16 运行时的原语:文件监视器(2026-11-30)

```racket
(resource watch "/tmp/edsl-watch" (js "payload/seen.js" "watcher") (record [recursive #t]))
```

OCaml 里是 `watch ?opts path handler k`,调用期作用域里是 `c.watch(path, handler, opts)`。

- **获取**:`fs.watch(path)`。路径不存在时 Node 同步抛 ENOENT,即获取被拒:fiber 失败,已获取的前缀照常释放。
  获取是同步的,不需要 10.14 的异步那一套。
- **释放**:先作废、再关闭监视器。所以宿主已经排进队列的事件在释放之后也不交给处理器,与计时器(10.11)相同。
- **处理器**:收到 `(eventType, filename)`,`eventType` 是 `"rename"` 或 `"change"`,`filename` 是相对被监视
  路径的相对路径,用平台的分隔符(Windows 上是 `sub\b.txt`)。处理器通常是载荷闭包,第一个事件到来时才构造。
- **选项**:只有 `recursive`(布尔,默认 false),连子目录一起监视。
- **被监视的路径消失**(目录删掉):监视器只是不再有事件。撤销栈上的那一项照旧留着,与子进程自行退出相同,
  不触发重载。监视器自己的错误被吞掉(Node 不挂 error 监听会抛)。
- **不收 `fs.watchFile`**:它按间隔 stat 轮询,同样的事可以用 `watch` 或计时器写。

审计里的监视器问题(PRIMITIVES.md 第 1 节,dsh-remote 的 auto-push)是"放在私有 Map 里统一回收,不能单独撤"。
这里每个监视器各是撤销栈上的一项,随所在 fiber 撤销;在调用期作用域里获取的,可以用 `c.release` 单独撤。
监视器的逆是贡献式的:每次获取一个新的监视器,释放只关它自己。

载荷 lint(10.15)的 `effect-api` 对 `fs.watch` 的提示改为指向这个原语。

**检查**:路径写成字面量时要是非空字符串,选项字段只能是 `recursive`,写成字面量时要是布尔。反例:
`racket/bad/prim-watch.rkt`(想用轮询的 `interval`)、`prim-watch-recursive.rkt`。

**测试**:`examples` 加了插件 `watcher`(监视 `/tmp/edsl-watch`,两版前端输出逐字相同)。

`test/watch.js` 在 rt.js 上,用真实的文件系统,查 9 项:
- 装上时处理器未构造;文件变化交给处理器,递归时子目录里的也算;
- 卸载后不再有事件,而且操作系统里的监视器真的关了:用 `process.getActiveResourcesInfo()` 数 `FSEventWrap`,
  不只是不交事件;
- 宿主已把事件排进队列、随后释放,处理器收不到:临时截住 `fs.watch` 收到的回调,释放后再调用它;
- 依赖离开时随插件关闭,回来后重新获取;
- 路径不存在时获取被拒、前缀照常释放;被监视的目录消失不触发重载、不记泄漏;
- 运行时的参数检查;
- 调用期作用域里的 `c.watch`:可以提前释放,关闭作用域即关闭(监视器同样数到零)。

`test/watch.mjs` 在真实 Cordis 上查 3 项,含依赖离开、插件卸载后不再有事件、没有泄漏。

变异检查:不作废(排进队列的事件照交)、释放时只作废不关闭、`c.watch` 不登记进作用域,都会失败。第二个变异
起初看不出来:只作废不关闭时事件同样收不到,监视器却还开着。所以才加了数 `FSEventWrap` 那一条。

Windows 上用一次性脚本跑过:路径不存在被拒,递归事件收到,释放后没有新事件、监视器句柄归零。

客户端(DOM)的监视器是 `dom-watch`(10.60)。

### 10.17 运行时的原语:Worker 线程(2026-11-30)

```racket
(w <- resource worker "payload/square.js" (record [data (record [factor 3])]))
(put tools (record [name "square"] [prio 0] [exec (js "payload/ask.js" w)]))
```

OCaml 里是 `worker ?opts path k`,调用期作用域里是 `c.worker(path, opts)`。脚本与载荷一样相对 `edsl/` 解析;
`data` 交给线程的 `workerData`(程序里的数据,结构化克隆)。

- **获取是同步的**:脚本不存在时当场被拒,fiber 失败,前缀照常释放。不等 `online`:实测脚本不存在时 Node 也先发
  `online`、再报 MODULE_NOT_FOUND,`online` 当不了"获取成功"的信号。
- **脚本顶层抛错**(线程起来之后才知道):线程退出,撤销栈上的那一项照旧留着,与子进程自行退出相同,不触发重载。
  载荷经 `on("error")` 与 `exited` 得知。
- **逆是 `terminate()`**:线程尽快停下。线程拆除时,它自己的事件循环上的句柄(计时器、服务器与套接字、监视器、
  嵌套的 Worker)一并关掉,所以线程里的效应不需要逐个登记。实测线程里起的 HTTP 服务器在 terminate 之后即
  ECONNREFUSED。终止是请求,线程在下一个机会停下、句柄在拆除时关掉。这与 `process` 原语的 SIGKILL
  同理,release 不等。
- **逃出线程的不在逆之内**:线程里起的子进程是操作系统进程,terminate 之后照样活着(实测,测试里有这一项)。
  所以载荷 lint 给 Worker 脚本单独一个角色(10.15):随线程拆除的东西都放行,`child_process`、`cluster` 照禁。
- **载荷拿到什么**:`{ postMessage, on, exited }`,`on` 的事件是 `message`、`error`、`exit`。拿不到 Worker 对象本身。
  释放之后不再有消息交给载荷,`postMessage` 即抛错。

审计里的 Worker(dsh-context 的 worker 池、cost-meter 的账本写入、prime-memory 的 `stores.backend`)问题在于登记
延后。这里获取即入撤销栈,没有"先起线程、后登记"的窗口。

**检查**:路径写成字面量时要是非空字符串,选项字段只能是 `data`。反例:`racket/bad/prim-worker.rkt`(想设
`resourceLimits`)。lint 的反例:`test/lint/worker-ok.js`(随线程拆除的都不报)、`worker-escape.js`(子进程、
cluster、动态 require 照报)。

**测试**:`examples` 加了插件 `pool`(线程脚本 `payload/square.js`,两版前端输出逐字相同)。

`test/worker.js` 在 rt.js 上查 10 项,测试用的线程脚本在 `test/workers/`:
- 装上时 `data` 交到线程里,工具经消息往返;卸载即 terminate,之后 `postMessage` 抛错;
- terminate 拆掉线程里的句柄:线程起的 HTTP 服务器随之关闭,释放之后线程的消息不再交给载荷;
- 宿主已把消息排进队列、随后释放,载荷收不到(测试临时换掉 `worker_threads.Worker`,记下实例,释放后直接 emit);
- 逃出线程的子进程在 terminate 之后还活着;
- 脚本不存在时获取被拒、前缀照常释放;脚本顶层抛错时错误交给载荷、不触发重载、不记泄漏;
- restart 换新线程;运行时的参数检查;
- 调用期作用域里的 `c.worker`:线程自己退出即移出,关闭作用域即 terminate。

`test/worker.mjs` 在真实 Cordis 上查 3 项,含依赖离开时 terminate、回来后起新线程、没有泄漏。

变异检查:释放时不 terminate、释放后照交消息、不查脚本是否存在、`c.worker` 退出不移出,都会失败。"释放后照交
消息"起初没被抓到:Node 在 terminate 之后本来就不再投递排队的消息,闸门的作用被遮住了。所以 rt.js 改为调用时才取
`worker_threads.Worker`,让测试能换成记下实例的子类,释放后直接 emit。

Windows 上用一次性脚本跑过:脚本不存在被拒、消息往返、terminate 后退出、线程里的服务器随之关闭。

Worker 的 `limits` 与线程里的子进程见 10.56。

### 10.18 键卫生(2026-11-30)

跟上 keys/(K1–K6,`keys/theories/Scoped.v` 及其后各文件):插件提供的名字默认只给自己的子树用,要给别的插件用
必须显式导出;导出名有多个提供者时,冲突是一个确定的值,不是失败。

**语言。**

```racket
(define-plugin vault                 ; 私有地提供 secret:只有它 spawn 出的子孙看得见
  #:provide (secret)
  (provide secret (record [kind "vault"]))
  (spawn vault-reader))

(define-plugin vault-reader          ; 私有依赖:沿父链找最近的、私有地提供 secret 的祖先
  #:local (secret)
  (s <- read secret)
  (put secret (record [reader (field s kind)])))

(define-plugin tools-mirror          ; 导出 tools,优先级 1
  #:export ([tools 1])
  (provide tools (record [kind "mirror"])))
```

- `#:provide` 里的名字是私有的(K1),`#:export` 里的是导出的(K2),可以写 `[名字 n]` 带优先级(默认 0)。一个名字
  只能是私有或导出之一(keys/DESIGN.md 待定问题 4 倾向的那种)。
- 依赖分两种:`#:inject`、`#:optional` 是导出名(`Global`),`#:local` 是祖先私有地提供的名字(`Local`)。一个名字
  只能是一种依赖。端口不能写进 `#:local`、`#:export`。
- OCaml 版:`~provide` 是私有的名字,`?export:[(tools, 1)]`,`?local:[secret]`(与 `~inject` 共用键集 `'a`)。
- 生成的插件对象多了 `local` 与 `exports`(导出名 → 优先级);`provide` 仍是全部提供的名字。

示例里 `tools-host`、`config` 改为 `#:export`;wmcp 外层私有地提供 `wmcp`,两个子插件改用 `#:local`,10.10 说的
"这个键是全局的"就此解决。新加的示例:`vault`、`vault-reader`、`tools-mirror`。

**链接期检查。**
- 有秩:名字带来的边只有"导出者 → 依赖这个导出名的插件"。私有依赖只能指向祖先,秩由 spawn 边给出。只按原始
  名字匹配,会在同名私有提供者分属不同分支时造出假环(`ScopedLexicalRank.v` 指出的问题)。
- 私有依赖有祖先(keys/DESIGN.md 1.4):每条 spawn 路径上都有祖先私有地提供它。报 `local x of q: ...`。
- kSub(`ScopedSpawn.v`):子插件依赖的导出名(端口除外),父插件也要声明。子 fiber 不自己选,继承父 fiber 的选择,
  父插件没声明的话子 fiber 永远加载不了。报 `ksub q: ...`。
- 导出名有多个导出者时列出来作为诊断(`export tools: tools-host 0, tools-mirror 1`),最高优先级并列时加注
  "(tie at top priority)"。不是错误。

两版前端的输出(AST、JS、分析报告)仍逐字相同。反例:`racket/bad/local-root.rkt`、`ksub.rkt`(链接期拒绝,OCaml
版是 `negative.ml` 的 `Local_root`、`Ksub`,`check.sh` 现在也检查 OCaml 版的分析反例)、`export-port.rkt`、
`dup-dep.rkt`(展开期拒绝)。`cycle.rkt` 改为经导出名成环:私有名不再产生名字边。

**rt.js**(默认 `keys: "scoped"`,照 `Scoped.v`):
- 键带作用域:fiber 提供名字 `x` 写的是键 `${scope}::${x}`,绑定永远不冲突。作用域是规范路径:根是安装时给的实例 id
  (`install(plugin, { instance })`,默认插件名),同一实例在旧 fiber 移除之前再装即拒绝;第 j 次 spawn 是
  `${scope}/${j}`;反应子 fiber 是 `${scope}/on:${事件}#${名字}`。插入、spawn 不再检查冲突,provide 只剩"同一 fiber
  重复提供"。
- `Local x`:沿父链找最近的、私有地提供 `x` 的祖先。`Global x`:根 fiber 选,候选是导出 `x` 且键可见的 fiber,
  优先级唯一最高者胜出,没有或并列都未解析;`conflicts()` 报告并列。子 fiber 继承父 fiber 当前视图里的选择。
- 选择变了,target 就变,fiber 经 divert / leave 重新加载,即 `X-Divert` / `X-Leave`。
- 没有 `exports` 字段的手写程序对象按"全部导出、优先级 0"读(K6 的保守读法),原有的测试与对拍程序因此不用改。
- `keys: "core"` 保留原来的核心语义(键是全局名字,插入、spawn、provide 时检查冲突),只给与核心演算的逐步对拍用
  (`difftest/rt/run.mjs`)。两种模式在核心报冲突处分开,正是 `ScopedCons.v` 的三处。

**组合**,rt.js 先按最直接的读法做了,之后在 keys/DESIGN.md 第 7 节形式化(`KeysOptional.v`、`KeysIntersect.v`,
安全性与对键扩展的保守性;终止与合流当时没有重证,后来已证,10.36、13.6):
- 可选依赖与键卫生:可选依赖按导出名解析,没有唯一候选时读作缺席;子 fiber 取父 fiber 的选择,过时的选择让它等,而不是
  读作缺席(与 `KeysOptional.v` 对拍查出,已改 `staleInherited`);
- 交集生命期与键卫生:带作用域的反应依赖的作用域实例键,由反应子 fiber 自己选,不继承(形式化里放宽为反应子 fiber
  没继承到的任何导出依赖,多出来的部分链接期检查本来就禁止)。
- `resolved_reachable` 的前提 `Linked`(子组件与处理器在任何载荷下经导出名依赖的名字,父组件都声明)就是链接期的 kSub:
  分析器把反应处理器里的 `spawn` 也记进 spawn 列表(`interp.ml` 的 `On` 分支),kSub 对它们同样检查。所以 EDSL 程序过了
  链接期检查就满足 `Linked`。`kirun_conservative_init` 还要求处理器不看载荷,带作用域的 `on` 按载荷实例化,不在它的范围内。

**适配层**(Cordis):私有名落到按作用域区分的服务名上(`svcPrivate(scope, k)`,逐字符编码,不会撞名),每个实例
一个。子 fiber 在 spawn 时拿到祖先私有名的环境,`#:local` 依赖就 inject 那个服务;环境里没有的,inject 一个永远不会
出现的服务名,fiber 停在 PENDING。Cordis 本来就让提供者等依赖者卸载,私有依赖在依赖者集合里,所以差异 e 在私有依赖上
自然消失。根插件的实例 id 由 `toCordis(plugin, { instance })` 给出。

**适配层的 K4(同日补上)。** 起初导出名仍是一个 Cordis 服务名,第二个导出者照 Cordis 的方式冲突(FAILED)。现在
每个导出名配一个选择器,依赖者一行不用改:
- 每个导出者把服务提供在自己作用域的服务名 `svcExport(scope, k)` 上,互不冲突,并在登记表里记下优先级;
- 每个导出名一个选择器:根上下文下的一个插件,第一次有人导出这个名字时建,监视候选,选出优先级唯一最高的
  可见候选。实测 Cordis 只在提供者 ACTIVE 之后才让 `ctx.get` 看到服务,正是演算的可见性;
- 选择器 spawn 一个别名 fiber:它 inject 胜出者的服务,把同一个 `Binding` 以原来的名字 `svc(k)` 提供出去。依赖者
  照旧 inject `svc(k)`,贡献落在胜出者的 `Binding` 上;
- 选择变了(更好的候选出现、出现并列、胜出者离开),选择器先撤掉旧别名、再按新的胜出者起一个,依赖者随之卸载、
  重新加载,即 `X-Divert` / `X-Leave`。没有候选或最高优先级并列时不起别名,依赖者停在 PENDING;`conflicts(root)`
  报告并列;
- 守卫顺着这条链:胜出者卸载时,Cordis 先等别名 fiber(它 inject 了胜出者的服务),别名 fiber 又先等依赖者,与演算
  的 `held` 相同。子 fiber 也 inject `svc(k)`,拿到的是同一个选择,即 `Scoped.inherit`。

起初考虑过像可选依赖那样给依赖者套外壳。没有采用:外壳本身一直 ACTIVE,依赖者在 Cordis 里的状态就不再反映"target
为 ⊥";别名 fiber 的做法让依赖者的状态照旧是 PENDING / ACTIVE,也不用改依赖者。代价是每个导出名多一个选择器 fiber
和一个别名 fiber,选择器一直挂在根上下文下。

`useKeys("core")` 换回原来的做法(导出名直接提供在 `svc(k)` 上),只给 Cordis 一侧的对拍用(`difftest/cordis/run.mjs`)。

**对拍。**
- rt.js 与核心演算的逐步对拍改用 `keys: "core"`,核心库与交集库(长度 3)仍然 0 分歧。
- Cordis 一侧的 edsl 写法:适配层 spawn 时每次新建插件对象(作用域不同),对拍框架原来按 `apply` 的身份认子 fiber,
  认不出来了。现在 `apply.edsl` 指回 EDSL 程序,框架按程序认。改完之后长度 4 的 269 799 个用例里,分歧仍只有差异 c
  的 1 452 个,与改动前的数字相同。
- rt.js 键卫生模式与 `keys/Scoped.v` 的逐步对拍(同日,`difftest/keys/`,difftest/README.md "rt.js 键卫生对拍"):从 `Scoped.v` 抽取
  `kstep`,每个 rt 步对一个 `kstep`,put 与 provide 的完整键也要对上。起初长度 3 有 56 次分歧,都是同一处:更好的导出者
  出现之后,子 fiber 继承来的选择已经过时,`Scoped.v` 不让它开始、不让它走(`fresh`),rt.js 却只查继承来的键仍可见,
  照走。rt.js 改为继承来的选择要等于现在选会选出的那个,之后长度 3 的 62 804 次运行全部一致。变异检查见那一节。

**测试**:`test/keys.js` 在 rt.js 上查 11 项:
- 两个 vault 实例各有各的 secret;同一实例再装被拒;
- vault-reader 单独装上不加载;最近的祖先遮蔽更远的;
- 父 fiber 卸载时等子 fiber 退出才撤销私有服务(差异 e);
- tools-mirror 出现后依赖者改绑、离开后改回;同优先级并列时双方都装得上、依赖者等待、`conflicts()` 报告;
- 子 fiber 继承父 fiber 的选择;继承来的选择过时时子 fiber 的 target 即为 ⊥(对拍查出的那一处);父插件没声明时子 fiber 不加载;
- `keys: "core"` 仍是原来的语义。

`test/keys.mjs` 在真实 Cordis 上查 7 项:
- 两个实例;私有依赖只能由祖先满足;私有服务撤销时 reader 已经退出;
- K4:tools-mirror 出现后两个导出者都 ACTIVE、依赖者改绑、离开后改回;同优先级并列时双方都 ACTIVE、依赖者停在
  PENDING、`conflicts` 报告、一方离开即解析;胜出者的服务撤掉之前依赖者已经退出(守卫顺着选择器链);pet 与
  pet-helper 一起改绑。

变异检查:
- rt.js:键不带作用域、并列时随便挑一个、子 fiber 自己选不继承、私有依赖取最远的祖先,都会失败;
- 适配层:并列时不检查、别名不 inject 胜出者(守卫链断掉)、选择器不看优先级,都会失败。

适配层其余的测试(`cordis.mjs` 的 50 个随机安装顺序、whale、wmcp 等)经选择器链照过。Cordis 一侧的对拍用
`useKeys("core")`,长度 4 的 269 799 个用例里分歧仍只有差异 c 的 1 452 个,与改动前相同。

可选依赖、交集生命期与键卫生的组合已形式化(keys/DESIGN.md 第 7 节,10.36、13.6)。还没有做的:真实宿主上的 wmcp
场景没有用新版重跑(本地的桩测试 `test/wmcp.mjs` 照过)。

长度 4 的键卫生逐步对拍(`difftest/keys/run.sh 4`)跑完:1 325 588 次运行全部一致。

### 10.19 贡献键(2026-11-30)

跟上 CONTRIB.md(E6a–E6d:`Services/Contrib.v`、`ContribOrder.v`、`Ext/Hygiene.v`):EDSL 键上的贡献不再是无标记的
多重集,而是 `(标记, 名字, 值)`;表与链是存活贡献的函数,与贡献的先后无关。

**标记。** 由运行时按贡献者填:贡献者 fiber 的作用域(10.18 的规范路径)。它不随调度变化,所以合流可以按它陈述
(`Hygiene.v` 用组件 `c` 是同一个道理);同一组件的两个实例作用域不同,标记也就不同,补上了 `Hygiene.v` 自己记下的
局限("同一个组件的两个 fiber 标记相同,彼此的贡献会出现在对方的私有名里")。插件伪造不了标记(CONTRIB.md 的 H3):
值里写 `tag` 字段,展开期就报错,运行时也拒绝。

**名字写在值里。**

```racket
(put tools (record [name "ls"] [public #t] [prio 5] [exec (js "payload/echo.js" "ls --color")]))
```

- `name` 是字符串,`public` 是布尔(默认 `#f`,即私有,与 CONTRIB.md 草拟的宿主 API 相同),`prio` 是非负整数(默认 0)。
- 公开与否是名字的一部分:私有的 `ls` 与公开的 `ls` 是两个名字。于是 `public` 真是名字的函数(`Contrib.v` 的
  `public : Name -> bool`),几个贡献者之间不会对同一个名字说法不一。
- 没有 `name` 的贡献照旧只进多重集与链,不参与表的解析(如 pet 反应里的限制、vault-reader 的回执)。
- 示例里给 LLM 看的工具名(`ls`、`cat`、`dir`、`pet-help`……)都标成公开的。

**推导**(rt.js 与适配层共用一份实现;rt.js 是 `Manager.resolve(键, 名字, { public, tag })`、`Manager.chain`,适配层是
`Binding` 上的同名方法):
- `resolve`:私有名只看读者标记 `tag` 的贡献,公开名看全部;取优先级最高的那些条目,去重后没有即 absent,恰好一个
  即 one,否则 conflict。冲突是值,不让任何 fiber 失败;冲突各方按全序排好(`parties`)。
- `chain`:这个名字下的全部贡献按全序排好:优先级高者在前(`prio_le`),同优先级按标记、再按值的规范序列化决胜。
  值里的函数都序列化成同一个占位,所以只差函数体的两份同标记贡献之间次序不定:这正是 CONTRIB.md 未决问题 3 说的
  "处理器函数本身不可比较",要靠登记时给的名字区分。
- `contributions` 照旧给出多重集,原有的视图与测试不受影响。(2026-12-28 起 `resolve`、`chain`、`contributions` 只看 Active 的 fiber 的贡献与读者自己的,rt.js 与适配层相同,见 docs/extensions/PUBLISH.md。)

**启动程序读不到贡献。** 语言里的 `read` 只读冻结部分 F,没有读贡献的操作,所以 `Covers contrib_meet`(启动期不在
贡献键上 `Read`)按构造成立,即 `covers_no_read`,不用逐对检查名字。解析发生在宿主的分派里(处理请求、调用中间件),
不在启动程序中。

**静态检查。**
- 展开期(Racket):put 到 EDSL 键、值写成 record 字面量时,`tag` 字段报错,`name`、`public`、`prio` 写成字面量时查
  类型。反例 `racket/bad/contrib-tag.rkt`、`contrib-prio.rkt`。OCaml 版的 record 是字符串字段的列表,类型上查不了,
  由分析器查(分析解释保留了字面量与 record 的结构;查对 EDSL 键的 put,端口与作用域端口除外):`contribution to K carries tag`、`name is not a string`、`public is not a boolean`、`prio is not a
  non-negative integer`,分析不通过即不生成 JS。反例 `ocaml/negative.ml` 的 `Contrib_tag`、`Contrib_prio`(`gen.exe
  contrib-tag`、`contrib-prio`)。Racket 版在展开期就拒绝,到不了分析,所以两版的报告行不会因此不同。
- 链接期:同一个公开名有多个插件贡献时列出来作为诊断(`contrib tools ls (public): shell 0, shell-plus 5`),最高优先级
  并列时加注。为此分析解释保留了字面量与 record 的结构(两版一样,每次 put 仍只记一个事件,分析报告里的路径长度
  不变)。端口与作用域端口不是 EDSL 键,不算。两版输出仍逐字相同。

**不覆盖的。** 端口上的登记(webServer、tools 等宿主服务)不经这层:它们的冲突策略是宿主的事(CONTRIB.md 的 E6f 在
dsh 的 webServer 上做过 H1、H2)。谓词贡献(6.2 第 3 条)见 10.33。分层(LAYERS.md)建在这一层之上,演算一侧已证(L1,`Services/Layer.v`),运行时与语言已实现(L2,`runtime/layers.js`,LAYERS.md 第 5 节末尾),所有者已与抽取的 `eff` 逐步对拍(L3,difftest/README.md "分层的对拍"),whale 改写的 dns 已换成层并在真实宿主上对照过(L4,LAYERS.md 第 8 节末尾)。

**测试。**
- `test/contrib.js`(rt.js,8 项):
  - 公开名按优先级解析、链高者在前;
  - 各种安装次序与随机调度下解析和链都相同;
  - 同优先级冲突是值、双方都 ACTIVE、各方按标记排好;
  - 私有名按标记隔离;同一程序的两个实例标记不同,子 fiber 的标记是子 fiber 的作用域;
  - 同一标记的同一份贡献去重;胜出者卸载后解析落到下一个;
  - 带 tag、字段类型不对的贡献被拒。
- `test/contrib.mjs`(真实 Cordis,5 项,fork 线上 7 项):同样的解析、链、标记、冲突、隔离与拒绝,经 `Binding`;以及贡献何时可见、何时通知。

**与 Rocq 对拍。** `difftest/ExtractContrib.v` 抽取 `resolve`、`parties`、`chain`(标记、值是自然数,名字是
`(公开?, 编号)`,全序是 `prio_le` 加字典序决胜),`difftest/contrib/run.sh` 在随机多重集上比较 rt.js 的
`resolveContrib`、`chainContrib`:20 000 个多重集、72 万次查询(每个名字、每个读者标记的解析,外加每个名字的链)
全部一致。变异检查:私有名不隔离、top 不去重、决胜时标记倒序、冲突各方不排序,分别有 26 093、757、5 246、2 431 处
不一致。这查的是推导函数本身;贡献随 fiber 存亡的部分由原有的两个逐步对拍(核心与键卫生)覆盖,加了标记之后两者仍然
全部一致。


### 10.20 外部读取(2026-11-30)

跟上 `errors/theories/Async.v`(`EExt`)与 `AsyncKind.v`:程序可以向外部世界问一个请求,按回答走不同的分支。

```racket
(define-plugin greeter
  #:inject (tools)
  (g <- ext (record [kind "setting"] [key "greeting"]))
  (if (eq? (field g mode) "loud")
      ((put tools (record [name "greet"] [public #t] [prio 0] [exec (js "payload/echo.js" "HELLO")])))
      ((put tools (record [name "greet"] [public #t] [prio 0] [exec (js "payload/echo.js" "hello")])))))
```

OCaml 里是 `ext req (fun g -> ...)`。请求是值(程序里的数据);回答与 `read` 的结果一样只能交给对象语言的组合子,宿主
层面检查不了。生成的 JS 是 `const x = yield I.ext(请求);`。

**世界是确定的输入。** `Async.v` 把外部世界当成输入 `world c : 请求 → option 回答`,一次运行里同一个请求同一个回答;
按世界展开每个 `EExt`,就是核心程序,核心的定理原样适用,不用重证。运行时这样落实:
- 世界由宿主给出:rt.js 是 `new Manager({ world })`,适配层是 `useWorld(world)`。`world(组件名, 请求)` 返回回答,可以是
  promise;返回 `undefined`、抛错或 promise 拒绝都是外部拒绝;
- 运行时按(组件,请求的规范序列化)记住回答,拒绝也记住。所以"同一个请求同一个回答"按构造成立,不靠世界自觉。restart
  之后仍是同一个回答;
- 重新读世界是编排者替换组件的事(`Async.v` 末段):`forgetWorld(组件名)` 让这个组件下次重新问,再 restart;
- 回答经结构化克隆后深冻结:世界事后改动它的对象影响不了程序,程序也改不了回答;回答不是数据(如含函数)即拒绝;
- 回答是 promise 时复用异步获取的做法(10.14):在途的读取先落地,等回答期间 fiber 不走、也不转去卸载。读取不碰托管
  状态,不进撤销栈,所以没有要释放的东西。

**失败的种类**(`AsyncKind.v`:同一个世界下每个失败的 fiber 恰好一种,与调度无关,运行时可以报告):
- `external`:外部拒绝;
- `program`:程序自己失败(`fail`、程序体抛错);
- `operation`:操作失败(操作被拒、贡献不合格、获取失败、解析不了)。

rt.js 是 `failure(id)`,返回 `{ kind, why }`;适配层把种类记在 Error 上,`failureKind(fiber)` 读出来。种类按最里面的那次
分类算(`fail` 在 exec 里抛出,仍是 program)。

**分析器对任意世界检查**(`ebounded_unfold`、`eadp_unfold`):回答取符号值,`if` 两边都走,所以有界与完整提供不依赖
回答是什么;每个 `ext` 另加一条"拒绝即失败"的路径(`Async.unfold` 把拒绝读成 `PFail`),完整提供只看到达 done 的路径,
不受影响。`greeter` 因此有 3 条路径。两版前端输出逐字相同。

**测试。**
- `test/ext.js`(rt.js,8 项):
  - 按回答分支;
  - 同一个请求只问一次、restart 后仍是同一个回答、`forgetWorld` 后重新问;
  - 世界按组件问;
  - 三种失败的种类;
  - 没有世界与回答不是数据都是外部拒绝;
  - 回答克隆后冻结;
  - promise 回答:等回答时不走,dispose 时在途的读取先落地,再装时直接用记住的回答;
  - promise 拒绝是外部拒绝。
- `test/ext.mjs`(真实 Cordis,3 项):同样的分支与确定性、三种种类(fiber 都停在 FAILED)、promise 回答时停在 LOADING。

变异检查:不记住回答、拒绝报成程序失败、回答不克隆、等回答期间照走,都会失败。加了外部读取之后,rt.js 与核心演算、
与 `keys/Scoped.v` 的两个逐步对拍(长度 3)仍然全部一致(它们的组件库里没有外部读取)。

**逐步对拍(同日)。** 外部读取已进 rt.js 与核心演算的逐步对拍(`RT_LIB=ext sh rt/run.sh`,difftest/README.md "外部读取"):
`ExtractRt.v` 多抽取了扩展程序与 `unfold`,回放用用例的世界展开之后的核心表,回答了的读取检查核心状态不变,并按 `AsyncKind.v`
核对 rt 报的失败种类。带读取的组件库(8 个组件,每个脚本四种世界)长度 3 的 74 352 次、长度 4 的 1 147 280 次运行全部一致;三个变异(拒绝报成程序
失败、不看回答、拒绝时不失败)都会被查出。失败种类的核对对原组件库与交集库同样生效,两者照样全部一致。

dsh 宿主上的世界见 10.21、10.57;世界由谁给、给什么,是宿主的设计。与键卫生的组合见 `keys/theories/KeysAsync.v` 与 10.32。

### 10.21 改写 dsh-pet(2026-11-30)

`edsl/dsh/pet/` 是 dsh-pet 0.4.9 宿主半侧的改写。业务逻辑取的不是打包后的 `lib/index.js`,而是包里随附的 TypeScript 源码
(`src/host/`),原样、不改动:桌面 Helper 要不要拉起全在 `apply` 里面决定,打包后的模块只导出 `apply`,外部读取没有位置;
按源码逐步装配,`createDesktopHelper` 交出的 `startHelper` 就到了程序手里。程序(`racket/dsh.rkt` 的 `edsl-pet`,OCaml 版
`ocaml/dsh_plugins.ml`)照 `src/host/index.ts`:core 资源(各工厂、四个内置语音实现、两个模块级设定;路由、监听、命令在假 ctx
上记下),provide `petApi7340`,put 1 条前缀路由、3 个监听、3 个命令,轮询是资源;再经外部读取 `{kind display}` 与
`{kind env, name DSH_PET_DESKTOP_FORCE}` 决定要不要获取 Helper 资源(`startHelper`/`stopHelper`),分支在分析报告里看得见。
原插件在调用期软读的 `deepseekAccount`、`speechToText`、`attachments` 是可选依赖。

宿主一侧补了端口 `commands`(put `{name, description, handler, input?}` → `commands.register`,owned)、四个只读端口,以及 dsh 的
世界(`runtime/dsh.js`,10.20 的接口在 dsh 上的第一个世界):只回答 `{kind: "display"}`(非 Linux 恒为真,Linux 看 `DISPLAY`/`WAYLAND_DISPLAY`)
与 `{kind: "env", name}`,别的请求一律拒绝。

与原插件的差别都在生命周期上:四个内置语音实现原插件用 `ensure*Provider` 写进模块级注册表,不留 disposer,闭包捕获第一次激活的
ctx(审计 R1 ✗),改写直接 `register*Provider`,随卸载注销;`setCityProvider`、`setDefaultLogger` 获取时设定、释放时复位成初始值
(覆盖式,只在进程里没有别的写者时正确;值是函数,没有做成层,LAYERS.md 第 7 节也把模块级 setter 排除在外);Helper 的启动从
`apply` 末尾的裸调用变成撤销栈上的一项;中途撞名时已登记的部分按 LIFO 撤销。加载源码时 `engine.cjs` 的加载钩子
(`module.registerHooks`)处理了三处:`node_modules` 下的 `.ts` 不剥类型,钩子调 `stripTypeScriptTypes`;宿主只为原插件解析
`@deepseek-ai/dsh-credentials`,改为 import 一个位于原插件源码目录的虚拟模块转出 `credentialRef`;`paths.ts` 按"构建产物在
`lib/`"算包根,源码在 `src/host/` 下时素材全部找不到(路由照样 200、体是 `{ok: false}`,本地测试只看状态码而漏过,第一次真实
宿主运行才发现),改为把它加载在 `lib/` 下的虚拟路径上。

**测试**:`edsl/test/pet.mjs`(真实 Cordis,宿主服务是桩,7 项,`check.sh` 在找得到原插件源码时跑;设 `DSH_PET_IN_PROCESS=1`
不下载 Electron):装上、业务照常、卸载无残留(旧处理器调用即抛 revoked)、再装时语音实现是新闭包、中途撞名回滚、外部读取决定
Helper、可选依赖变化时重载。变异检查:轮询不清理、语音实现改回 `ensure*`,都让"卸载"一项失败。真实宿主上(`checker/real/run-pet.sh`,
dsh 0.2.2-rc.5)装上、停用、`/chat` 被占时启用、撤掉占位再启用、webServer 重启、最后停用,两边 Cordis 看得到的登记都一样
(原插件的登记都经 `ctx.effect`);改写改掉的是驱动看不到的部分,由本地测试检查。

没有覆盖的:`petApi7340` 在 Cordis 里叫 `edsl_petApi7340`,第三方插件按原名找不到;Electron 下载在 `startHelper` 里异步发起,
卸载中止不了(原插件同样);浏览器半侧不在范围内;原插件 `apply` 里 `ctx.emit` 收集入口 URL,在假 ctx 上什么也收不到,Helper
的"打开"菜单退回已鉴权的站点地址(后来 `events` 能 read,得到发射器,见 10.42)。

### 10.22 运行时的模块闸门(2026-12-01)

lint 只看得到写在载荷里的 `require`(10.15 "是近似"):npm 包里面、运行时才发生的 `require` 都看不到。`edsl/runtime/gate.js`
在 Node 的模块解析上装一个同步钩子(`module.registerHooks` 的 `resolve`),导入者是载荷时按它的角色拒绝 `effect-module` 禁止的
内建模块。这是 docs/research/isolation.md 课题 1 的做法,那里比较过的其余机制(SES、Worker 加权限模型等)都没有做。

**查什么。** 表与 lint 是同一张(`runtime/roles.js`,lint.js 与闸门都从这里取):

| 角色 | 被拒的模块 |
|---|---|
| 闭包载荷(`I.lazy`) | 整张效应模块表:`child_process`、`net`、`dgram`、`http(s)`、`http2`、`tls`、`worker_threads`、`cluster`、`timers`(含 `timers/promises`)、`inspector`、`vm`,带不带 `node:` 前缀都算 |
| 资源模块(`payload("p")`) | 不拒绝(逃生口,5.2) |
| Worker 脚本(`prim("worker")`) | 只拒逃出线程的:`child_process`、`cluster`、`vm`、`inspector` |

角色怎样来也与 lint 相同:rt.js 加载载荷前告诉闸门入口的角色;被载荷 `require` 的模块(相对路径的帮手模块、npm 包,以及它们再
`require` 的)继承导入者的角色,两种角色都引用时按闭包算。和 lint 不同的是这里跟到 npm 包里面:载荷 `require("lib")`,`lib`
里 `require("child_process")` 同样被拒。角色变严时(资源模块先加载的帮手模块又被闭包载荷引用)重查它此前 `require` 过的东西:
模块缓存里的模块不再运行顶层,不重查就漏了。`import()` 与 `require` 经同一个钩子,一样拒绝(Node 22.22.1 实测;研究报告原以为
管不到)。被拒的 `require` 抛 `code` 为 `ERR_EDSL_GATE` 的错误,载荷闭包的构造或调用随之失败,和别的载荷错误一样处理。

Worker 脚本在自己的线程里查:同步钩子不被线程继承,闸门开着时 worker 原语开线程以 `--require runtime/gate-worker.js` 预加载,
线程的入口脚本按 Worker 脚本的角色查。线程不继承 `--import`/`--loader` 一类预加载:Node 22 上线程里同时有 `module.register` 的
异步钩子与同步钩子时,之后的每个 `import` 都抛 `ERR_METHOD_NOT_IMPLEMENTED`(实测,主线程没有这个问题;`edsl/register.mjs`
就是这样一个预加载,`test/gate.mjs` 的 Worker 一项查的正是它)。

**宿主不受影响。** 导入者不是载荷时钩子什么也不做:rt.js、cordis.js、dsh.js、Cordis、测试自己照样 `require("child_process")`
(真实的 dsh 宿主上没有跑过)。
载荷 `require` 到宿主已经加载过的模块(在 `require.cache` 里、没有角色)时不给它角色,宿主的模块不会因为载荷碰过它而被拒。

**开关。** 默认不开。`useGate()` 打开(rt.js 与 cordis.js 都转出它),环境变量 `EDSL_GATE=1` 让 rt.js 加载时就打开。钩子是整个
进程的,而且每次解析都多一次函数调用,所以留给宿主选择,不做成总开着;`check.sh` 在闸门测试之后 `export EDSL_GATE=1`,其后的
全部运行时测试(rt.js 与真实的 Cordis,包括 whale、wmcp、pet 的改写)都在闸门下跑,照过。唯一要改的是 `test/worker.js`
"逃出线程的子进程"一项:它演示的正是闸门要挡的东西,这一项里暂时关掉闸门。

**管不到的**(`test/gate.js` 把 `getBuiltinModule`、`process.mainModule`、`require.main`、`module.parent` 四种作为已知漏洞,断言它们照样拿到 `child_process`;`require("module")._load` 与 `createRequire` 不在测试里):
- `process.getBuiltinModule("child_process")`:不经模块解析。lint 的 `global` 报(碰了 `process`)。
- 借宿主的 `require`:`process.mainModule.require`(lint 报 `global`)、`require.main.require`、`module.parent.require`、
  `require("module")._load`、`createRequire(宿主的路径)`。导入者是宿主模块。后四种 lint 也看不到,见下面"还没有做的"。
- Node 的相对解析缓存:同一目录、同一请求字符串再 `require` 时,`Module._load` 直接命中缓存,不再解析,钩子不运行。所以与资源
  模块同一目录的闭包载荷 `require` 同一个帮手模块时,闸门看不到这次引用,角色不会变严(lint 在这种情况下按闭包查,会报)。
- 宿主已缓存的模块里的 `require`(见上,这是"宿主不受影响"的另一面)。
- 原生插件里的代码,以及一切不经模块的效应:全局的 `setTimeout`、`WebSocket`、`fetch`、`fs.watch`。这些是 lint 的 `effect-api`。
- lint 其余几条(`global`、`module-state`、`top-level`、`dynamic` 里的 `eval`)闸门都不管,仍只靠 lint。

**保证的措辞。** 前提仍是"载荷通过 lint"(其余规则只有 lint 查)。闸门开着时,`effect-module` 一条从"lint 看到的写法"扩到
"运行时真的发生的 `require`":载荷及其依赖(npm 包在内)真的 `require` 了被禁的模块,得到的是一次失败,而不是悄悄生效。
措辞写成"载荷通过 lint,且运行时闸门没有拒绝时成立",除去上面的漏洞清单。仍是"诚实但出错的作者"级,不是安全边界:
漏洞清单里每一条都是有意绕开时一行就做得到的。

**测试**(都接进 `check.sh`,紧跟 lint):
- `test/gate.js`(rt.js 上,13 项):闸门默认不开;闭包载荷直接 `require`(含 `node:` 前缀)、经帮手模块、模块顶层、`import()`
  都被拒;效应模块表逐个核对(运行时与 lint 同一张表),`fs`、`path`、`crypto` 放行;资源模块直接与经帮手模块都放行;角色变严时
  重查;Worker 脚本 `worker_threads`、计时器放行,`child_process` 在线程里被拒,顶层起子进程的 `test/workers/spawn.js` 报错退出;
  宿主(测试自己、process 原语、宿主先加载的模块)不受影响;已知漏洞两项(`getBuiltinModule` 等四种写法、相对解析缓存)。
- `test/gate.mjs`(真实的 Cordis,经适配层,4 项):适配层加载载荷用的是同一份 `I.lazy`/`payload`,不同的是环境(checker 的异步
  钩子、打过补丁的 `Module._resolveFilename`、线程里的两种钩子)。闭包载荷被拒、资源模块放行、Worker 脚本在线程里查、卸载无泄漏。
- 夹具在 `test/gate/`,不进 lint(它们故意违规)。

变异检查,都让测试失败:不拒绝(两个测试都失败)、角色不沿 `require` 传递、角色变严不重查、宿主已缓存的模块也给角色("宿主不受
影响"一项失败)、线程不预加载闸门、线程照传 `--import`(只有 `gate.mjs` 失败,`gate.js` 不带 `--import` 跑)、`roles.js` 的 Worker
表去掉 `child_process`(闸门两个测试与 `test/lint.js` 一起失败,说明两边确实共用一张表)、`I.lazy` 按资源模块登记。

**还没有做的**:`require.main`、`module.parent`、`require("module")` 这几种借宿主 `require` 的写法 lint 也报不出来,可以加进
`dynamic`;相对解析缓存那一条要么接受,要么在 rt.js 里按载荷目录检查(把资源模块与闭包载荷放在不同目录就不会碰上);SES
Compartment(isolation.md 课题 2)才能把全局一类也管起来。

### 10.23 provide 之前不用自己的键(2026-12-01)

分析器原来查三项与提供有关的事:未声明的 provide、反应中的 provide、每条到 `done` 的路径恰好提供每个声明的键一次。
`theories/ProvCheck.v` 的 `ProvOK` 还要求第四项:启动路径上对自己提供的键(不是依赖)的 `read`/`put` 要在同一路径上的
`provide` 之后,否则演算里这一步以 `EUnresolved` 失败。两版分析器都补上了这一项(报告为 `use of k before provide`),
反应不查(反应在 Active 之后运行,自己的键都已提供)。反例 `racket/bad/early.rkt` 与 OCaml 的 `Negative.Early`
由分析器拒绝;examples、dsh、layers 三组的分析输出不变,两版仍逐字相同。

分析器对续延取符号值、对 `if` 取两支,是 `ProvOK` 对全部操作结果量化的保守近似:展开得到的每条路径都过了检查,
Rocq 一侧的判断就成立。`ProvOK` 带来的结论(`provok_total`、`checked_no_self_fail`)见 README 的 Metatheory map。

### 10.24 SES:lockdown 与 Compartment 里的闭包载荷(2026-12-01)

docs/research/isolation.md 课题 2。`test/ses/trial.sh` 对 check.sh 的 29 条运行时测试(rt.js 13 条、真实的 Cordis 13 条,以及 whale、
wmcp、pet 三个改写)各跑三遍,装 ses 1.15.0:

| 运行方式 | 结果 |
|---|---|
| 原样 | 全部通过 |
| 先 `lockdown()`(`test/ses/lockdown.cjs`:`errorTaming: "unsafe"` 保留 `error.stack`,`errorTrapping`、`unhandledRejectionTrapping` 设为 `"none"`;`overrideTaming` 取 `moderate` 或 `severe` 结果相同) | 全部通过,代码不改。默认的 `errorTrapping` 会把 Worker 里的未捕获异常变成线程退出,等 `error` 事件的测试因此失败,关掉它即可 |
| 再加 `EDSL_SES=1`:闭包载荷(`I.lazy`)在 Compartment 里加载(`runtime/compartment.js`) | 18 条通过,其中有三个 dsh 插件的改写与 Cordis 一侧的 cordis、keys、contrib、ext、proc、net、worker、scope、layers;11 条失败,原因见下 |

失败的 11 条:
- prim、watch(rt.js 与 Cordis 各一)、proc、net、layers(rt.js)共 7 条:测试自己 `require` 载荷模块,读它的计数(如
  `tick.calls`);Compartment 另起一份模块实例,测试读到的那份没有动。是测试的观察方式,不是载荷的问题;
- calls 2 条(rt.js、Cordis 各一):`payload/run.js` 在闭包里读 `process.execPath`。Compartment 里没有 `process`,这个载荷
  要改成从参数或作用域拿到;
- gate 2 条(rt.js、Cordis 各一):闸门的反例是闭包载荷 `require("child_process")`,Compartment 先以自己的错误拒绝,
  测试等的是闸门的错误信息。

Compartment 里给什么:全局只有 harden 过的 `console` 包装;`require` 只给 lint 允许闭包用的内建模块,给的是 harden 过的
浅包装,宿主的模块对象不被冻结;相对路径的帮手模块在同一个 Compartment 里求值;npm 包拒绝(课题 2 第 5 步没有做)。
反例 `test/ses/compartment.js` 的 8 项都成立:改 `Object.prototype` 抛 TypeError;`require("child_process")` 被拒;
`process.getBuiltinModule`(闸门补不上的口子)与 `setTimeout` 读到 `undefined`;写 `globalThis` 只写到自己的全局;间接 `eval`
与 `Function` 也看不到宿主的全局;帮手模块与包装后的 `path` 照常可用,给包装赋值抛错,宿主的 `path.join` 不变。

没有做的:交给载荷的对象(`c`、句柄、`seal` 出的函数)当时还没有 harden(第 3 步,后已做,10.31);npm 依赖的策略(第 5 步,
已做,10.31);资源模块与 Worker 脚本仍由 Node 加载;dsh 宿主本身在 lockdown 下能否运行。所以 5.1 的措辞只能升到"闭包载荷在 `EDSL_SES=1` 下拿不到宿主的
全局与被禁的内建模块,前提是 realm 已 lockdown";默认仍是 lint 加闸门。

### 10.25 诊断:为什么没在运行(2026-12-02)

`theories/Structured.v` 的 `blame_chain` 证明:落定的状态里,每个停在 Inactive 而没有失败的 fiber 都有一条有限的原因链,
末端是没有提供者的键或失败的提供者,中间是同样停着、秩更低的提供者。rt.js 的 `Manager.why(id)` 按这个形状给出原因树,
`explain(id)` 给出文字:

```
C is not running
  needs k2, provided by:
    B is not running
      needs k0: no fiber provides it
```

状态有 `active`、`failed` (带失败的种类与原因,errors/AsyncKind.v)、`disposed`、`blocked` (带原因)、`ready` (可以开始,
只是还没走到)、`transient` (正在加载或卸载)。键卫生之下原因多三种:导出名的最高优先级并列 (`tie`,K4,列出并列的各方)、
子 fiber 继承的选择过时 (`stale`)、父 fiber 没有声明 (`undeclared`);私有依赖没有祖先提供时是 `missing`,标为 private。
`test/why.js` 逐种检查,另对 300 个随机插件表检查完整性:落定之后每个停着的 fiber 都是 `blocked`,原因链的末端只有上面
几种,即定理在运行时上的样子。

真实 Cordis 上的插件没有静态的提供声明 (PENDING 的 fiber 还没提供过任何东西),同样的原因链由 `checker/predict.mjs`
在启动之前静态给出 (checker/README.md)。

### 10.26 改写 dsh-context(2026-12-04)

`edsl/dsh/context/` 是 dsh-context 0.87.1 宿主半侧的改写,6.4 表里"可选依赖过多"的那个(审计第 0 层:S1 大量未注入读取,S3 猴补丁)。
业务逻辑取自发布包的 `lib/index.js`(压缩 bundle),原样、不改动;浏览器半侧 `lib/client.js` 不在范围内。原插件的 `apply` 在 root
上做十几个 `ctx.effect`、6 个监听器、3 次 `sessionProjections.register`,以及 18 次 `ctx.inject`(15 条 POST 路由经
`connection.fetch.register`、一个行压缩遍历、一个回填执行者、一个登记两段系统提示);回调共享 `apply` 建的状态,所以与 windows-mcp 一样 `apply` 只跑一次。

程序(`racket/dsh.rkt` 的 `edsl-context` 与十八个子插件,OCaml 版 `ocaml/dsh_plugins.ml`,两版由同一张表写出):外层 inject
sessionProjections events,把原插件在调用期从 root ctx 读的服务写成可选依赖,获取 root 资源(效应当场运行,清理在释放时逆序
运行),私有地 provide `dshctx`,put 3 个投影、6 个监听器,再 spawn 十八个子插件:第 i 个(`#:local dshctx`)用 part 资源调用原插件的
第 i 个 inject 回调,依赖与它相同,part 资源核对依赖就是程序写的那一组。起初按依赖分成 7 组,真实宿主上显出这比原插件粗,之后改成
每个回调一个子插件,与原插件的每回调一个 fiber 对齐。每个可选依赖写在实际读它的那一层:读了却没声明的名字读作缺席并记进诊断
`undeclared()`,测试把每条路由各调两次之后检查它为空;这一步查出外层在调用期还读 `sessionPersistence`,已补上。

端口表补的(`hosts/dsh.json`、`runtime/dsh.js`、`ocaml/dsh.ml`):`connection` 能 put `{path, methods, fetch, requestBody?}`
(owned,重名抛错;OCaml 的只读一面另起 `connection_view`);`sessionProjections` put `{key, stateVersion, define, onHandle?}`,宿主
对同一 key 按引用计数共享,所以不是冲突,投影定义做成 thunk `define`,端口核对 `key`、`stateVersion`,异步交出的句柄经载荷 `onHandle`
兑现原插件 `register` 拿到的 promise,程序里看得见的只是 key 与版本;`systemPrompt` put `{name, define}`;`events` 加可选的
`prepend`(`agent/pre-step` 是 waterfall,要排在已有监听器之前;OCaml 是构造子 `D.prepended`);十个只读端口(`sessionQuery`、
`sessionProjectionCache`、`sessionPersistence`、`storageDomain`、`appReady`、`settings`、`agentPresets`、`skills`、`workspaceRegistry`、
`dshHomePath`),端口不归 kSub 管,外层不必为子插件重复声明。

与原插件的差别:工具归因不运行。原插件替换 `tools` 实例上的 `register`、监听 `internal/get`,推断工具属于哪个插件(审计 S3 ✗);
假 root 上 `tools` 读作缺席,包装不装,`contextHeaders` 里别的插件登记的工具算作未知来源。这是审计的升级路径 (1)"接受归因缺失";
要找回它,得由宿主提供"工具所有者"查询,或把 `tools.register` 做成包装层的目标(LAYERS.md 第 2 节)。调用期读的服务都是可选依赖,
变化时重载对应的 fiber,外层重载连十八个子插件一起(宿主启动期间陆续出现的情形没在真实宿主上测)。版本探测(审计 C2)照旧在
`apply` 里,老宿主上的兜底分支与清单不同,获取失败而不是悄悄换一套登记。

**测试**:`edsl/test/context.mjs`(真实 Cordis,宿主服务是桩,8 项,`check.sh` 在找得到原插件时跑):装上、没有读作缺席的名字、
归因不运行、业务照常(`agent/pre-step` 排在宿主的监听器之前并补上 id)、可选依赖出现时重载且投影引用计数仍是 1、卸载无残留、再装、
facts 被占时只有 facts 的子插件 FAILED。变异检查:端口丢掉 prepend 或 onHandle,测试都失败。root 资源的清理在桩宿主上看不出来
(把释放改成什么也不做,测试照样通过);行压缩不可中止(审计 R2 △),原插件同样。

**在真实宿主上**(`checker/real/run-context.sh`,dsh 0.2.2-rc.5):正常路径上两边的登记、监听器与进程句柄完全一样,只是改写没有
`internal/get` 监听器。`/facts` 被占时启用,原插件全部 ACTIVE,`registerPostRoute` 吞掉撞名的异常,那条路由悄悄缺席,撤掉占位、
重启 webServer 都不回来;改写是 `edsl-context-facts` FAILED 并带着原因,其余 14 条照常,重启 webServer 没有换掉 connection 的实例,
同一视图下失败不清除(ViewFail)。两边每一步的路由条数相同,都要重启插件才恢复;差别只是改写把缺席变成看得见的失败。

### 10.27 改写 dsh-ops(2026-12-04)

`edsl/dsh/ops/` 是 dsh-ops 0.5.5 宿主半侧的改写(浏览器半侧不在范围内),业务逻辑原样取自发布包的 `lib/`。它是 6.4 表里"交集
生命周期"的那个,审计结论不在模型内(S3:元层监听 `internal/dispatch`,5 处 `agent.ctx.plugin` 把子 fiber 挂进 agent 的上下文)。
结构在真实宿主上量(驱动新增 `hooksOf`、`toolNames`、`agentPreset`、`diag`):默认配置、Linux 上,async 的 `apply` 挂 runtime-settings
与五个 consumer,consumer 加入模式表(发自己的事件 `dsh-ops/modes`),runtime-settings 与各 consumer 再 inject 回调,连同 root 上的一个共 11 个;每个 agent 的
`ops_*` 工具由回调对覆盖到的 agent 调 `agent.ctx.plugin({inject:['tools']})` 登记在子 fiber 里。

**程序**(`racket/dsh.rkt` 的 `edsl-ops`,OCaml 版 `ocaml/dsh_plugins.ml`,输出逐字相同)的层次是 root 与 11 个回调:外层的资源在
只记录的假 ctx 上跑原插件与它的六个子插件的 apply,句柄提供到私有键 `opsctx`;改写的第 i 个子插件以 part 资源调用第 i 个回调,登记由程序经
端口 put。记下的清单(inject 的次序与依赖、监听器、段、provide、typert、dispatch 个数)与程序写的不同即获取失败。端口表为此补了
`agentPresets` 的 put(OCaml 版只读的一面另起 `agentPresets_view`)、`typert`、段名 `name:n`(dsh-ops 按族编号段,程序写族名)、
十二个只读端口,以及 `hostServices`(put `{name, define}` → `ctx.provide`):EDSL 的 `provide` 把值包成绑定,宿主的非 EDSL 依赖者
(浏览器半侧的 `opsSettings` remote)读不懂,所以给它们提供 Cordis 服务要另开这个端口。

**与原插件的差别**:`dsh-ops/modes` 换成引擎里的一条总线;`internal/dispatch` 换成外层一个公开的 `tools/change` 监听器(prepend),
把同一个 args 数组依次交给各回调记下的函数,这是审计升级路径 (1) 的前半(宿主 0.2.2 的 `tools/change` 本来就不带载荷)。每个 agent
的子 fiber 仍是载荷,挂进别人的上下文没有端口,反应也给不出 attach 要的保证;它的生命由 part 兜住,part 释放时运行原插件的清理。
这是 10.10 那个缺口("状态相关的贡献只能写成资源")的第二个例子,要放进语言,至少要"对某个作用域的实例集合,按谓词维持一个子 fiber"(10.34)。原插件拿 `ctx.root`
当模块级 WeakMap 的键(`registrar.js`),所以引擎从声明了的 `tools` 服务上取真实的 Cordis 根(`tools.ctx.root`),这是能力上的一个
口子,写在引擎的文件头里。consumer 的门(判断 agent 的预设,决定挂不挂工具)在调用期读的 `agentPresets`、`sessionProjections` 是外层的可选依赖,第一次在真实宿主上漏了声明,由
诊断 `undeclared()` 报出。程序只是默认配置下的静态图,平台或开关改变回调时获取失败;平台见 10.28,开关见 10.53。

**测试**:`edsl/test/ops.mjs`(真实 Cordis,宿主服务是桩,进了 `check.sh`)用同形的替身 `test/fixtures/ops-shape.mjs`(10.53 起是
目录 `test/fixtures/ops-shape/`),查诊断 `undeclared()`、`stray()` 为空,子 fiber 随 agent 挂撤,卸载无残留,段族被占时只有那个
子插件 FAILED。变异检查:part 的释放不运行清理、`toolChange` 给每个回调一个新数组,都让测试失败。**在真实宿主上**
(`checker/real/run-ops.sh life`,dsh 0.2.2-rc.5,场景 `make-ops-life.mjs`)正常路径上每个 agent 的工具逐个相同,监听器数相同(改写多一个 `tools/change`,没有 `internal/dispatch`,`dsh-ops/modes`
不经宿主);停用后监听器、段、`ops_*` 都为 0。段名 `mode-ptc`
被占时查出原插件的泄漏:dsh-ops 0.5.5 的 `lib/publication/ptc.js` 里提示段的 effect(第 374 行)在注册清理的 effect(第 375 行)之前,回调的 fiber 失败
而它在共享 ownership 表里的行留下,照样 attach agent,ptc 预设的 a5 仍挂着 `ops_*` 且无人维护,重启后段名序号爬到 `mode-ptc:3`、
`:4`。改写在回调完成之后才 put 段,put 失败时 part 释放、原插件的清理照常运行,a5 的工具收回。Windows 上(`checker/real/run.ps1`)同样复现。

### 10.28 嵌套部件与平台参数(2026-12-04)

10.27 的改写只覆盖默认配置在 Linux 上的那一张图。原生 Windows 宿主上量出来的结构(`checker/real/run.ps1`)多出两样
现在表达不了的东西:回调里再 inject(会话 Bash 的 `[tools]` 回调里并列地 inject `[sandbox]`、`[jobs]`、
`[sandboxPolicy subprocess]`),以及随平台变的图(Bash 一组只在 Windows 上挂)。两件事分开做,先嵌套,再平台。

**嵌套部件。** 语言里已经能写:部件可以私有地 `provide` 自己的句柄,再 `spawn` 孙插件,孙插件把它写进 `#:local`、
把嵌套的依赖写进 `#:inject`。孙插件是部件的子 fiber,只在部件活着且自己的依赖在场时运行,正是原插件里嵌套 fiber
的生命期(外层回调的依赖与内层依赖的交集)。缺的是引擎:回调里的 `inject` 现在被追加到 root 的全局清单上,之后
没有人运行它,也没有人核对它。改成:

- 每个节点(root 或部件)有自己的 inject 清单;回调运行期间的 `inject` 记在这个回调的节点上,回调结束之后的
  inject 记进诊断 `stray()`。
- 部件的资源多一个参数:父资源。父是 root 时取 root 的清单,父是部件时取那个部件的清单;序号在父的清单里计。
  部件的 `want` 多一项 `injects`,记下的嵌套 inject 的依赖要与它逐项相同,否则获取失败,同 root。
- 嵌套部件的清理在它自己的释放里运行;父部件释放之前,孙插件先卸载(子 fiber 先于父),次序由运行时保证,
  引擎不用管。

挂进别人上下文的那一层(`agent.ctx.plugin` 建的子 fiber 里的 `inject(['tools'])`)仍是载荷,不在此列:它的父
不是本插件的 fiber。

**平台参数。** 平台在进程启动时就定了,整个生命期不变,所以不进演算,放在生成那一层:程序是"给定平台,产出一张图"。

- Racket 版加语句 `(platform-case [(win32) s ...] ... [else s ...])`。选择在解释运行时做(生成器把平台设好再跑三个解释),
  输出里没有分支节点:每张图仍是静态的,分析、两版逐字比较照旧逐张做。
- 生成器多一个平台参数:`racket gen.rkt dsh.rkt win32` 写出 `out/racket/dsh.win32.{ast,analysis,js}`;
  不给平台时是 `linux`,输出文件名不变。
- 加载时按 `process.platform` 选对应的那份;没有生成过的平台(例如 darwin,没量过)加载失败,而不是套用别的平台的图。
- 引擎本来就按程序的清单核对原插件实际做的事,图选错了也会在获取时失败;选择只是让失败更早、更明白。

不在这里解决的:运行期会改的配置(模式开关)。它改了要重载,属于重载的粒度,不能当生成参数(那等于整体重载)。
原插件在 apply 时探测的环境事实(pwsh7 伴侣插件装没装)介于两者之间,先当配置看,出现了再说。

**实现。**

- 语言:Racket 版多了 `platform-case` 与 `define-plugin` 的 `#:platform (平台 ...)`(插件只在列出的平台上生成),
  平台名只能是 linux、win32、darwin;没有匹配的子句也没有 else 时生成失败。OCaml 版没有新语法:平台是宿主层面的
  常量 `Sym.platform`(不是 value),插件用普通的 OCaml 条件选语句、选进 `plugins` 的插件,同样只有选中的进入输出。
- 链接期:spawn 了这个平台上没有生成的插件是错误(`spawn X of P: not generated for this platform`),两版逐行相同。
  反例 `bad/platform-name.rkt`(展开期)、`bad/platform-absent.rkt`(链接期,OCaml 版 `Negative.Platform_absent`)、
  `bad/platform-none.rkt`(生成失败)进了 `check.sh`。
- 引擎:每个部件有自己的 inject 清单;部件按"所在子插件、依赖、第几个"认领回调,不再按全局序号(Windows 上序号整体
  错位,同一个部件在两个平台上应该写成同一个)。替换官方工具的 `[tools]` 回调在 Linux 上是该 consumer 的第 0 个 `[tools]`,
  在 Windows 上是第 1 个(第 0 个是会话 Bash),这一处在程序里写成 `platform-case`。核对失败时,报错带上记下的全部清单,
  换版本或平台时照它改程序;量 Windows 结构就是这样做的。
- 程序:Linux 11 个部件,Windows 46 个(多出每个 consumer 的工作区准备、会话 Bash 与它的三个嵌套部件、Bash 提示,
  ptc 与 ops-ptc 各自的第二个工作区准备,三个只在 Windows 上替换官方工具的部件)。会话 Bash 在调用期读 `sandboxPolicy`、`sandbox`、
  `subprocess`,第一次在 Windows 宿主上跑时没声明,`ops_bash` 没发布,诊断 `undeclared()` 报出名字之后补成可选依赖。
  加载时 `edsl/dsh/ops/index.mjs` 按 `process.platform` 选 `dsh.js` 或 `dsh.win32.js`。

**对照。** 原生 Windows 宿主上(`checker/real/run.ps1`,同一个 ops-life 场景)原插件与改写:每个 agent 的工具逐个相同
(含 `ops_bash`);各事件的监听器数相同(模式表的总线、元层 `internal/dispatch` 换成 `tools/change` 的差别同
Linux);12 个提示段相同;停用后什么都不剩;诊断为空。段名被占时原插件的 a5 工具仍在(泄漏),改写的 a5 只剩
`ops_bash`(独立的会话 Bash 部件照常,失败的 ptc 部件看得见地缺席),与 Linux 上的结论一致。Linux 宿主上重跑,结果与
10.27 相同。

**测试**:`edsl/test/ops-win.mjs`(4 项,进了 `check.sh`)在真实 Cordis 上装 Windows 图,"原插件"是
`test/fixtures/ops-shape/` 的 Windows 形状(`OPS_SHAPE=win32`)。各项:46 个部件 ACTIVE、12 个段、十五个嵌套回调都在
运行;读到的服务都声明了;`jobs` 换实例只有五个 `[jobs]` 嵌套部件重载,外层的会话 Bash 与别的部件不动;卸载时嵌套部件
先于外层清理,无残留。两个测试共用的桩宿主抽到 `test/fixtures/ops-host.mjs`。

**程序由数据生成。**(2026-12-08 起不再生成:Racket 版改用插件模板写,OCaml 版本来就是函数加数据,两个生成器退役并删去,
见 10.50 的第 3 步。下面是当时的做法。)两个改写的部件几乎一样,只差依赖、登记的东西与平台:dsh-context 18 个,dsh-ops 在 Windows 上 46 个,
两版前端各写一遍。这些程序由 `edsl/dsh/context/gen-program.rkt` 与 `edsl/dsh/ops/gen-program.rkt` 生成,数据是量出来的
结构(每个部件的所在子插件、依赖、第几个、可选依赖、登记的事件与段、平台,外层的 inject 清单),写成 S 表达式。生成的
段落在 `racket/dsh.rkt` 与 `ocaml/dsh_plugins.ml` 里用整行的标记圈出,标记之间整段属于生成器(共用部分在
`edsl/dsh/gen-region.rkt`)。换版本或平台时,照引擎核对失败时报出的清单改数据,再运行生成器。`check.sh` 先跑两个生成器的
`--check`,段落与数据不符(被手改过)即失败。这些生成器起初是一次性的 Python 脚本,改成 Racket 之后进了仓库,重新生成的
两段与原来逐字相同(只修了一处过时的注释),`out/` 下的输出没有变化。两版输出逐字相同查的是两个前端的解释一致;数据
记得对不对,要靠引擎的核对清单与真实宿主上的对照。

### 10.29 Cordis 一侧的交集对拍(2026-12-04)

10.9 的带作用域的反应原来只有 rt.js 对拍(`Intersect.v`),Cordis 一侧的 difftest 没有带载荷的事件。现在有了:
`DIFFTEST_LIB=intersect sh difftest/run.sh` 用 edsl 写法,组件库取 rt.js 对拍的那套(`difftest/cordis/gen-intersect.mjs`,
滤掉会撞上已知差异 c 的插入冲突),脚本里多一种动作 `emit`;适配层在 Cordis 上跑,`internal/plugin` 认出反应子 fiber,
记成事件 `react <父> 0 <事件> <组件>`。`Extract.v` 多抽取了 `Intersect` 的程序与 `lvreact`(`vstep` 上的 `OReact`),
`calc/replay.ml` 逐个事件核对,反应在演算里不可走就报分歧。

结果:长度 3 的 2 599 个用例(其中 312 次 I-React)、长度 4 的 39 637 个全部一致。变异检查:反应子 fiber 不依赖作用域
实例的条目键时 270 处分歧。

对拍先查出适配层的一个真 bug:fiber 还在加载时,`ctx.on` 已经挂上,事件来了就起反应子 fiber;演算的 `O-React` 只从 Active
的 fiber 出发。修法是加载完成之前处理器直接返回(`runtime/cordis.js` 的 `loaded`)。

### 10.30 source map 与作者的话(2026-12-04)

Racket 前端知道每条语句在源码里的位置,所以它生成的 JS 带 source map(v3,`out/racket/*.js.map`,JS 末尾一行
`sourceMappingURL`):`stmts` 给每条语句的生成行记下 `define-plugin` 里的位置,前端自己重建的语句(位置在 `lang.rkt` 里)
不记。插件对象的头指向 `define-plugin`。`node --enable-source-maps` 下,载荷里抛出的错误的栈指回 EDSL 源码:
`test/sourcemap.js` 查每个映射行的语句种类与源码一致、每个指令行都有映射,并查一个具体的栈帧(`examples.rkt:34`,
pet 的配置缺席时)。两版输出的比较去掉这一行;OCaml 版不生成 source map(它的位置是 OCaml 源码,签名里没有)。

分析报告(`.analysis`)原来是给 check.sh 比较用的行,作者看不懂。`racket/explain.rkt` 把它写成作者的话,带
`文件:行`(`define-plugin` 的位置):

```
bad/early.rkt:3: 错误: 插件 early 在提供 api 之前就读写了它: 自己提供的键要先 provide 再用, 否则这一步找不到 api, 加载失败.
```

覆盖分析的全部种类(provide 之前使用、未声明的键、反应里 provide、缺 provide 或重复 provide、环、私有依赖没有祖先、
spawn 这个平台上没有的插件、kSub、导出名多个提供者与并列、公开贡献的冲突与不确定的优先级)。`gen.rkt` 写出 `.report`,
分析失败时把错误行打到 stderr。check.sh 查两件事:OCaml 版的 `.analysis` 经 `explain.rkt` 得到的报告与 Racket 版去掉位置
之后逐字相同;六个分析期的反例都以"`文件:行: 错误: `"报出(platform-none 在解释运行时就失败,不经分析)。

### 10.31 SES:harden 交出的参数,npm 包按策略(2026-12-04)

10.24 没有做的两步(docs/research/isolation.md 课题 2 第 3、5 步)。

**harden 交给闭包载荷构造的参数。** 参数来自程序:字面量、F 里的值、事件载荷、原语的资源。`EDSL_SES=1` 时 rt.js
把它们 harden 之后再交出,于是一个载荷改不了别的载荷也拿到的对象,包括函数对象上的属性。范围是运行时自己的对象图:
原型是 `null` 或已被 lockdown 冻结的对象与函数,传递地冻结。两类不碰:
- 原型没有冻结的对象是宿主或 Node 的(子进程的流、宿主插件的事件载荷)。冻结它们会连带冻结 Node 的原型
  (`Writable.prototype`),宿主自己就坏了。这是剩下的口子,由这些对象自己的接口兜着;
- 资源模块给出的资源(逃生口自己的有状态对象,如 pet 的 engine)原样交出。冻结它等于冻结逃生口的内部状态,载荷义务
  5.2 管它。句柄记下获取它的模块,原语的资源照样 harden。

反例 `test/ses/payload/mutate.js`:给参数、嵌套对象、函数加属性,改原型,往数组里 push,都抛 TypeError;拿到的流
仍可写,Node 的流原型没有被冻结。

**npm 包按策略。** LavaMoat 的做法缩到最小:`EDSL_SES_POLICY` 指向一个 JSON,

```json
{ "paths": [解析包的额外目录], "packages": { "包名": { "builtins": [...], "globals": [...] } } }
```

每个包在自己的 Compartment 里求值,全局只有 `console` 与它的 `globals`(给宿主的那个对象本身,如 `Buffer`,要保持
`instanceof`);`require` 只给它的 `builtins`、自己包里的相对路径(走出包即拒绝)和同样列在策略里的包;原生扩展(`.node`)
一律拒绝,包常在 `try` 里试着加载它,拒绝就退回纯 JS 的实现。包拿到的内建模块是模块本身而不是浅包装:浅包装装不下
`class extends require("events")`。代价是包能改那个内建模块对象与它没冻结的原型(`EventEmitter.prototype`),授予即信任,
策略是作者的决定。闭包载荷自己的纪律不变(lint 的效应模块表),不在策略里的包照旧拒绝。

拿 dsh-remote 的依赖试(`test/ses/npm.js`,`test/ses/npm/policy.json`;依赖目录不在时跳过):tweetnacl(要 `crypto`)、asn1(经
safer-buffer 要 `buffer`、`assert`)、ssh2(15 个内建模块,`Buffer`、`process`、计时器与 `WebAssembly` 几个全局;原生的
`sshcrypto.node` 与 cpu-features 被拒,退回纯 JS)都在各自的 Compartment 里加载并工作:nacl 算哈希、取随机数,asn1 编解码,
ssh2 生成 ed25519 密钥。策略缺一项就以"`package ssh2 may not require "dns"`"这样的错误停下。没列的包
(cpu-features)与走出包的相对路径都被拒。

SES 试验全量重跑:lockdown 一列仍全部通过;Compartment 一列仍是 10.24 的那 11 条失败,没有新增(pet 起初因 engine 被冻结
失败一次,即上面资源模块的那一条)。

### 10.32 键卫生 × 外部读取的对拍(2026-12-04)

`keys/theories/KeysAsync.v` 说展开与提升可交换(`ka_tables`),组合的步就是展开之后那张核心表上键的步(`ka_step`),
所以 rt.js 的这个组合不必另外抽取:`ExtractKeys.v` 多抽取了扩展程序与 `kunfold`,replay 先按用例的世界展开每个组件体,
再建键的组件表(difftest/README.md "键卫生 × 外部读取")。组件库 10 个组件,覆盖导出者的出现由世界决定、按回答登记
不同东西、私有名由世界决定、按回答 spawn 继承选择的子 fiber、读取在中途;三种世界。长度 3 的 82 752 次、长度 4 的
1 399 200 次运行全部一致;rt 不看回答、总走回答 0 的分支时 34 534 次分歧。世界不拒绝:拒绝即失败,`Scoped.v` 没有与
errors/ 合起来,外部拒绝已由 `RT_LIB=ext` 在核心上对拍。

### 10.33 带谓词的贡献(2026-12-04)

6.2 第 3 条与第 11 节的"已定的问题"。"有 `ls` 才起别名"原来由 view 解释贡献里的 `when` 字段(10.4),view 由服务作者写,
插件要新的条件时服务未必支持。现在条件进了贡献键的推导函数,不另开机制。

**语义。** 守卫是值的一部分(同 `prio`),是同一个键上名字出现与否的纯谓词:

```
when ::= true | "名字" | { has: 名字, public?: 布尔 } | { not: g } | { all: [g...] } | { any: [g...] }
```

`has x` 对贡献者的标记求值:公开名看全部生效的贡献,私有名只看本标记的。表是 `resolve ∘ effective`:先求生效的贡献,
再照旧解析、排链。

**否定:分层,在存活多重集上现算。** 只允许正条件不够用:"没有 exa 时 ls 用 plain"是常见的写法,同名的默认值可以靠
优先级,跨名字的不行。分层照 Datalog:节点是(名字,私有名时的标记),一份贡献依赖守卫里的各个原子,奇数个 `not` 之下
是负边。秩 `r(n)` 是 n 处各原子 `r(m) + (负 ? 1 : 0)` 的最大值,封顶 N(节点数加一),从 0 迭代到不动点;到顶的节点
在经过负边的环上或依赖这样的环,是坏的:它的贡献都不生效,读它得 `unstratified`。这是值,与 `conflict` 同类,不让任何
fiber 失败(`Contribute` 从不失败的性质保住了)。好的节点按秩逐层求最小不动点,同层只有正依赖,负依赖指向已定的低层。

**证明**(`theories/Services/ContribGuard.v`,不依赖任何公理,CONTRIB.md 第 4 节的表):推导对置换不变;守卫都是
`true` 时就是原来的推导;只有正条件时没有坏节点、结果是最小不动点、对多重集单调(多一份贡献不会让别的失效);好节点上
生效当且仅当守卫成立;有分层函数时没有坏节点;互相否定的一对有两个不动点、没有最小的,所以坏节点是必要的;读取换成
`gresolve` 的服务满足合流与恢复层的服务假设,汇总定理照旧适用。迭代的燃料(秩 N²+1 步、层内 |s|+1 步)够用,且提前在
不动点停下结果相同,所以 rt.js 迭代到不变即可。

**实现与对拍。** `rt.js` 的 `effective` 照同一个算法,`resolveContrib`、`chainContrib` 在生效的贡献上算,适配层共用;
`checkContribution` 检查守卫的形状。`test/contrib.js` 多 6 项:正条件随 ls 生效与失效、正条件的链(最小不动点)、
分层的否定(exa 出现前后 ls 换值)、经过否定的环是 unstratified 且依赖它的也是、私有名的守卫看本标记、与次序和调度
无关。`CONTRIB_GUARDS=1 sh difftest/contrib/run.sh` 对照抽取的 `cgresolve`、`cgparties`、`cgchain`:720 000 次查询全部
一致(其中 9 874 次 unstratified),变异(负边不加一)15 536 处不一致。

分析器报经过否定的环见 10.51;`GContrib` 的键卫生一层是 `Ext/GHygiene.v`(CONTRIB.md 第 4 节),分析器的检查见 10.52。

### 10.34 按实例集合挂子 fiber(2026-12-04)

10.27 记下的缺口:dsh-ops 把子插件挂进每个 agent 的上下文(`agent.ctx.plugin`),内容全在载荷里。要放进语言,至少要
"对某个作用域的实例集合,按谓词维持一个子 fiber"。

**语义。** `each s h`:作用域 `s` 的每个实例 `i` 一个成员,程序是 `h i`,与 `on` 的作用域子 fiber 一样依赖条目键
`s#i`,put 到作用域端口的落在那个条目上。演算里它就是 `Intersect.v` 的组件族 `i ↦ h i` 全体装上:实例不在的成员依赖
缺席,停在 Inactive,看不见。运行时只在实例出现时把成员实化出来,与全体装上不可区分;成员之后一直留着,实例再出现时
重新加载。与 `on` 的区别是按电平而不是按边沿:插件之后才装、`agent/created` 早已发过的实例也有成员(dsh-ops 的"再启用,
已有的 agent 也重新有了 `ops_*`"不再靠载荷)。

**谓词。** 不另开机制,写在成员的程序里:成员读条目键的冻结值,条件不满足就什么也不做(Active,没有贡献)。实例的
数据变了是条目键重新提供,成员随之重新加载,重新判断。所以"按谓词维持"仍由 `target` 驱动,合流与恢复照旧。

**实现。**
- `rt.js`:指令 `I.each({ name, ports }, h)`。Active 的 fiber 每步检查它的 `each`:导出名 `s#i` 有可见提供者而还没有成员的,
  实化一个(一步一个,日志 `each s#i#<id>`)。`instances(s)` 列出现有实例。
- 语言:Racket `(each s (x) body ...)`,OCaml `each_scoped s (fun x here -> ...) rest`,作用域与端口的检查同 `on #:scope`;
  两版的 AST、分析、JS 逐字相同。`racket/dsh.rkt` 的 `edsl-dsh-each` 是 gate 的按电平版本。
- `test/each.js`:先装的 agent 也有成员;只有 ptc 模式的 agent 拿到工具;三种安装次序、50 个随机调度终态相同;
  实例的数据变了成员按新模式挂或不挂;实例结束工具撤销、同名实例再出现同一个成员重新加载;插件结束全部撤销。

演算里的检验见 10.37(`Ext/Each.v`);当时成员在语言里读不到条目的冻结值(条目键运行时才知道,声明表里没有),谓词只能写在手写程序或载荷里;
后来有了 `entry`(10.49)。适配层见 10.44。

### 10.35 运行期会改的配置(2026-12-04)

第 11 节原第 7 条(已定)。平台在进程启动时就定了,是生成参数(10.28);模式开关在运行期会变,不能当生成参数,那等于整体重载。

**配置是外部世界的一部分。** 读配置是外部读取(`EExt`,10.20),改了配置就是换了世界;`Async.v` 的合流说的是同一个
世界下的执行,重新读世界是编排者替换组件的事。所以不需要新的演算,要定的是重载的粒度:

- 粒度是键。每个独立变化的开关由一个组件读、提供一个键;随开关变的结构(多出或少掉的子插件)放进只依赖那个键的
  包装里,包装按读到的值 spawn。一个开关变了,只有读它的组件与依赖它所提供的键的子树重载。
- `Manager.reconfigure(names?)` 把记住的每个回答重新问一遍,回答变了的组件才 `forgetWorld` 并 restart(失败停着的,比如
  原来的回答是拒绝,清掉失败按新世界重来);回答没变的不动,它重载了也得到同一个状态(在重命名意义下)。返回重载了
  的组件名。
- `test/config.js`:三个模式开关;改一个开关只有那个模式的 fiber 走了步,别的模式的贡献连令牌都没变;回答没变时
  一步也不走;关掉即撤下,原来拒绝的项有了回答即重来;同一串变化在 50 个随机调度下终态相同。

适配层的 `reconfigure` 见 10.44,dsh-ops 按模式开关拆开见 10.53。原插件在 apply 时探测的环境事实(pwsh7 伴侣插件装没装)照 10.28 先当配置看。

### 10.36 键卫生组合的尾巴(2026-12-04)

keys/DESIGN.md 第 7 节。安全性、对键的保守性与沿执行的不变式之前已证,rt.js 已与 `kostep`、`kistep` 逐步对拍。

- **终止与进展。** 键 × 外部读取的终止、进展与合流,键 × 交集的终止与进展已证(`KeysAsyncLive.v`、`KeysIntersectLive.v`;交集的合流本来就不覆盖)。这次补上键 ×
  可选(`KeysOptionalLive.v`,不依赖任何公理):`kotermination_reachable`、`koquiet_settled_reachable`,前提是可选名不同时是
  必需名(`OptNotReq`)、秩沿提供与依赖与 spawn 递增(`OAbove`),静止即落定还要父插件声明子插件的必需导出名(`OSub`)。三者
  同时组合(`KeysTripleLive.v`,只用 `functional_extensionality_dep`):`kttermination_reachable`、`ktquiet_settled_reachable`。
- **没有做的:** 键 × 可选与三者组合的合流。`ScopedConf` 的论证让每个 fiber 的基不变,`orecomp` 却改在场的那一部分,两个终态
  的在场集要在秩的归纳里证相等,是与 `ScopedConf` 同量级的改写。可选一侧的保守性同样没有做。(两者后来都已证,见 13.3、13.6。)
- **适配层一侧。** `test/keys.mjs` 多两项,同一串事件在 rt.js 与适配层上走,每步之后的观察相同:可选依赖 × 键卫生(父子 fiber
  读到同一个胜出者,更好的出现即改读,并列读作缺席而不停住),带作用域的反应 × 键卫生(反应子 fiber 自己选作用域实例,
  更好的实例出现限制即改登记,并列时不登记)。适配层原有的选择器与别名 fiber 已经给出这两种组合,没有改代码。
- **键 × 外部读取的 rt.js 对拍** 见 10.32。

### 10.37 语言特性在演算里的检验(2026-12-05)

原型里有三样东西只在 rt.js 与适配层上测过,演算没有说过它们。

- **按实例集合挂子 fiber(10.34)。** `Ext/Each.v`(不依赖任何公理)。`each` 的一步 `EEach n i e` 就是 `Intersect.v` 的
  `IReact n i e`,只是多一个守卫 `EGuard`:实例的条目键 `ent e` 有可见的提供者,且 `n` 还没有 `e` 的成员。所以带 `each`
  的执行都是 `Intersect.v` 的执行(`ereach_ireach`),安全、包含、终止、不死锁原样成立(`ewf_reachable`、`einv_reachable`、
  `equiet_settled`)。守卫给出的是电平(`each_level`):静止且没有 `each` 步可走时,每个带处理器族 `h` 的 Active fiber,
  对每个条目可见的实例 `e` 都有一个成员子 fiber `h e`,而且它已落定(target 有定义时恰好 Active)。这正是"全族装上"
  在这样的状态下给出的,10.34 的读法因此成立。成员不提供键(`NoProv`,语言本来就拒绝反应里的 `provide`),所以实化
  成员不会冲突(`no_conflict`);守卫不会造第二个成员(`each_once`)。
- **资源句柄经私有键交给子 fiber。** 改写 dsh-context、dsh-ops、dsh-token-diet 都用这个模式:外层获取资源,把句柄
  `provide` 到私有键上,子 fiber 声明这个键并在载荷里用句柄。运行时在资源释放时作废句柄,所以要保证有 fiber 还在解析
  这个提供时,提供者不会释放提供之前获取的东西。`errors/theories/HandleScope.v`(不依赖任何公理)在核心演算上证了它:
  一步对一个 fiber 的累加器只有三种改法,不变、压一项、弹掉栈顶,被弹掉的 `UProv k p` 一定没人依赖(`acc_move`);
  所以只要别的已装上的 fiber 还解析 `p`,累加器里 `UProv k p` 之下的部分(提供之前获取的一切)一步不变(`below_kept`),
  沿整段执行也不变(`below_kept_run`),其中的资源项保持 `Live`(`handle_live`,用 `Resource.v` 的 `Live`)。视图把 `k`
  解析到 `p` 的已装上 fiber 就是这样的 fiber(`dependent_relies`),所以声明了这个键的子 fiber 在它装上的整段时间里
  句柄都有效(`child_keeps_handle`)。这是核心演算的定理,不是扩展:LIFO 撤销加上 `held` 的守卫已经保证了它。
- **put 到可选键要在判断它在场的分支里。** 新加的语言特性,改写 dsh-token-diet 时需要(connection 在场时登记 RPC 通道)。
  演算里已有:`Ext/Optional.v` 的程序按可选键的在场集合选(`xbody T`),在场的可选键进视图,才可以操作。两版前端的
  分析器照这一条检查:`read?` 读到的值经 `present?` 判断后,then 分支里这个键算在场;在场之外 put 到可选键报
  "put to optional key … outside a presence test"(作者的话见 `racket/explain.rkt`),别的未声明的键照旧报 undeclared。
  反例 `racket/bad/opt-put.rkt` 与 OCaml 的 `Negative.Opt_put` 两版都拒绝(`check.sh`)。OCaml 版的写法是
  `put_port_opt port v`,读用 `read_port_opt`;分析器的路径多一种事件 `present`,不计入 maxlen。

### 10.38 dsh-token-diet 的改写(2026-12-05)

dsh-token-diet 0.1.0 是会话用量与预算插件:apply 在根上建四个服务、一个异步初始化的 `ctx.effect`、三个监听器(最后一个
`agent/pre-step` 是预算守卫)、一个 RPC 载体,用 `ctx.inject(['connection'])` 在 connection 到来时重装载体。审计的问题:晚到的
`sessionPersistence` 永远不扫描(C2);connection 消失后留着指向它的 disposer(R2(1));webServer 重启后 `/token-diet` 就没了。

**结构**(宿主半侧,与 10.26、10.27 一样在只记录的假 ctx 上跑原插件的 apply)。外层 `edsl-token-diet` 注入 `events`,可选
`sessionPersistence`、`agents`;资源 `dsh/diet/root.cjs` 跑 apply 并核对清单,句柄提供到私有键 `diet`(10.37 第二条),经 `events`
登记三个监听器,spawn 载体;可选依赖变了外层重载,索引重建(C2 修掉)。载体 `edsl-token-diet-carrier` 私有依赖 `diet`,注入
`webServer`,可选 `connection`:在场时(put 到可选键,10.37 第三条)资源 `dsh/diet/carrier.cjs` 调原插件记下的 inject 回调,经
connection 端口登记 RPC 通道 `/token-diet`,不在场时经 webServer 端口登记 prefix 路由;connection 出现、消失、webServer 换实例都
只重载载体(R2(1) 与重启丢通道修掉)。载体必须是一个 fiber:RPC 通道也是同一个 webServer 上的 prefix 路由,两个 fiber 会争同一个
路径。通道与守卫共享原插件的同一个预算服务,所以 apply 只跑一次。

**宿主端口。** `hosts/dsh.json` 的 connection 多一种 put 形状 `{channel, handler}`,`runtime/dsh.js` 转给 `connection.rpc.handle`。
真实宿主上它对第三方调用者一律抛错(它经 connection 服务自己的 ctx 解析 `webServer`,checker/FINDINGS.md),原插件因此退到了
自己的路由,四个用 `rpc.handle` 的插件都受影响;端口在这条错误上改调同一个服务的 `register(调用者的 ctx, …)`。

**测试**:`test/diet.mjs`(真实 Cordis,宿主服务是桩)查路由与通道的切换只重载载体、通道与守卫共享预算、晚到的
`sessionPersistence` 触发扫描、卸载无残留、通道被占时只有载体 FAILED。真实宿主上(`checker/real/run-diet.sh`)原插件在 webServer
重启后、晚到时都不登记,改写都登记了。两版前端的 AST、分析、JS 逐字相同。没有做的:没有经浏览器认证真的调一次通道;原插件
卸载时不清的计时器与在途请求(审计 R2(2)(3))是业务逻辑,没有改。

### 10.39 deep-view 的改写(2026-12-05)

deep-view 0.1.2 让 agent 在对话里画一个视图(图表、表格、选项)。`install` 在根上建待答视图的存储,登记工具 `show_view`、一个
`session/event` 监听器、connection 上的 Fetch 路由 `/api/deep-view`;闭包在调用期读 `agents`、`sessionController`、`sessions`。
审计:与旧版 ds-bot 撞名时 `tools.register` 的错误被吞掉(S2),插件看起来正常而工具不在。

**结构**与 10.38 同一个模式,不需要新的语言特性。外层 `edsl-deep-view` 的资源 `dsh/view/root.cjs` 在假 ctx 上跑 `install` 一次并
核对清单,句柄提供到私有键 `deepview`,经 `events` 登记监听器;工具 `edsl-deep-view-tool`(注入 `tools`,可选 `agents`)与路由
`edsl-deep-view-api`(注入 `connection`、`sessionController`、`sessions`)各一个子 fiber,资源 `part.cjs` 把子 fiber 读到的服务放进
假 ctx 交给闭包。工具定义写在程序里,逐字段是原插件 `defineTool` 的结果,`execute`、`render`、`presentationMeta` 是载荷。撞名只坏
工具那一个子 fiber,而且看得见(FAILED);`agents` 出现或消失只重载工具,`sessionController` 换实例只重载路由。

**测试**:`test/view.mjs`(真实 Cordis,宿主服务是桩)查工具定义与原插件逐字段相同(原插件换了版本即报出)、三者共享存储、回答经
路由走到 `sessionController` 与 `sessions`、依赖变动只重载对应的子 fiber、卸载无残留、工具名被占时只有工具子 fiber FAILED。真实宿主
上(`checker/real/run-view.sh`,checker/FINDINGS.md)正常路径相同;工具名被占时原插件全部 ACTIVE 而工具是占位的那个,改写的工具子
fiber FAILED 并带宿主的报错;占位撤走后两边都要重启插件才登记回来(失败按视图记录,tools 没换,失败不清)。没有做的:没有经浏览器
真的答一次视图。

### 10.40 dsh-agent-compare 的改写(2026-12-05)

> 2026-12-30:五个子插件改写成依赖块,`live` 与 `part.cjs` 换成调用期引用 `#:late`(PARTS.md 4.2)。插件只剩一个,子 fiber 改叫 `edsl-agent-compare/start` 等,六个服务各一个 `late-*` 块。下文是当时的结构。

dsh-agent-compare 3.3.0 让同一个需求在隔离的副本里由 2–4 个候选会话各做一版,预览、验收后由用户选一版采用。async 的 `apply`
(inject `tools`、`agents`)按 `agents`/`subagents` 选候选的运行器,建比较器(候选会话、预览进程都归它),挂 `system-prompt/assemble`
与 `agent/pre-step` 两个监听器,`await comparer.recover()`,登记两个工具,再用 `ctx.inject` 登记命令 `/ab` 与前缀路由
`/agent-compare/api`;闭包在调用期 `ctx.get` 六个没有声明的服务(`sandbox`、`commands`、`sessionController`、`profileContext`、
`workingDirectory`、`llm`)。审计(PLUGIN-AUDIT.md)记的是启动期的 `recover()` 与未注入的读取。

**结构**还是 10.38 的模式,不需要新的语言特性;宿主表多了只读端口 `subagents`、`profileContext`,`commands` 也能 read。外层
`edsl-agent-compare`(注入 `agents`、`events`,可选 `subagents`)的资源 `dsh/compare/root.cjs` 跑 `apply` 一次并核对清单,比较器归它,
释放时运行 `comparer.dispose`;句柄提供到私有键 `compare`,spawn 五个子 fiber。`edsl-agent-compare-live` 把六个服务作为可选依赖,经
`part.cjs` 放进假 ctx:比较器在运行中途也读它们,所以单独放一个子 fiber,换实例只重载它,正在跑的候选不动。两个工具各一个子
fiber(定义逐字段取自 `defineTool`)。`edsl-agent-compare-ab` 与 `edsl-agent-compare-api` 的资源 `sub.cjs` 在子 fiber 的视图里重放
原插件交给 `ctx.inject` 的回调,与 Cordis 的 `inject` 一样:服务每出现一次回调运行一次,清理随服务消失运行。与原插件相比,
`tools` 换实例时原插件整个重载、正在跑的候选被取消,改写只重载两个工具;工具名被占时原插件命令、路由、监听器都不在,改写只坏
那一个工具。没有改的一处:`agents` 在而没有 `create`、`subagents` 又不在时原插件的 `apply` 抛错,改写的外层同样 FAILED,失败的
fiber 不因可选依赖出现而重载,要改得改原插件的启动分支。

**测试**:`test/compare.mjs`(真实 Cordis,宿主服务是桩)查定义与原插件逐字段相同、工具命令路由共享比较器、路由经子 fiber 的
`connection` 鉴权、`sessionController` 出现只重载 live、各服务消失只停下对应的子 fiber、卸载无残留、工具名被占只坏那个工具。真实
宿主上(`checker/real/run-compare.sh`,checker/FINDINGS.md)正常路径相同,工具名被占时原插件整个 FAILED,改写只有 start 子 fiber
FAILED;另有一处不同:`agent/pre-step` 的中间件排在宿主 `subagent` 的监听器之后(原插件在它之前),因为改写等 `apply` 跑完才登记。
没有做的:没有经浏览器真的跑一次比较,这些路径的代码是原插件的。

### 10.41 dsh-plugin-wallpaper-engine 主行的改写(2026-12-05)

dsh-plugin-wallpaper-engine 1.4.3 把 Wallpaper Engine 的壁纸画在 DSH 网页界面后面,在 profile 里是九行:主行与八个子包行。主行的
`apply`(inject `webServer`)`ctx.provide('wallpaperEngineHost', …)`,做子包自检(解析不到子包行就抛),建宿主会话,登记五族 9 条
路由;设置路由的 GET 在调用期读 `ctx.loader`。子包行 inject `wallpaperEngineHost`,自己登记路由。

**结构。** 只改写主行,不需要新的语言特性;宿主表多了只读端口 `loader`(只给载荷在调用期读条目)。外层 `edsl-wallpaper-engine` 的
资源 `dsh/wallpaper/root.cjs` 在假 ctx 上跑 `apply` 一次,核对路由与服务名;交给 `apply` 的 `webServer` 只记录,所以外层不依赖
`webServer`。服务经 `hostServices` 端口提供(10.27),句柄提供到私有键 `wallpaper`,五族路由各一个子 fiber(注入 `webServer`,设置
那一族另有可选依赖 `loader`,经 `part.cjs` 放进假 ctx)。与原插件相比:`webServer` 换实例时原插件整行重载、服务撤销再提供、八个
子包行跟着重启,改写只重载路由的子 fiber;路由被占时原插件的 `tolerantWebServer` 吞掉撞名(为 1.3.3 的残留设计),改写报成那一族
FAILED,代价是同族别的路由也不在。子包自检仍在 `apply` 里,失败时外层 FAILED,与原插件一样。

**测试**:`test/wallpaper.mjs`(真实 Cordis,宿主服务是桩,原插件的子包行 fonts、mascot-avatar、fx 照旧装;原插件静态 import 子包,
要装好的依赖树 `WE_ORIG`)查登记、子包行经服务装上、`loader` 出现只重载设置路由、`webServer` 消失只停下路由而 fx 不动、`/diag`
被占只坏诊断一族、卸载与再装。真实宿主上(`checker/real/run-wallpaper.sh`,checker/FINDINGS.md)正常路径相同;`webServer` 重启时
原插件整族重启,改写的子包行 epoch 不变;`/diag` 被占时原插件只在日志里告警,改写诊断一族 FAILED。没有做的:八个子包行没有改写;
没有经浏览器看壁纸。

### 10.42 dsh-skills-manager 的改写(2026-12-05)

> 2026-12-30:同 10.40,改写成依赖块与 `#:late`(PARTS.md 4.3),`events` 的发射器改由外层直接读。`sessions` 不在时另外四个服务照常可用。下文是当时的结构。

@michengai/dsh-skills-manager 1.5.0:在 DSH 里统一加载、管理本机的 Agent Skills。原插件一个 fiber 里登记全局与每个 agent 上的
技能 provider、工具 `create_skill` 与它的守卫、48 条路由,写完技能 `ctx.emit('commands/change')` 让聊天侧刷新。改写还是 10.38
的模式:外层 `edsl-skills-manager` 跑 `apply` 一次;`edsl-skills-manager-live` 读 `sessions`、`events` 的发射器与可选服务,经
`part.cjs` 交给外层;工具、全局 provider、路由各一个子 fiber;每个 agent 上的 provider 仍是载荷,随外层资源撤销。

宿主表的补充都不是新的语言特性:`events` 能 read,得到绑在读它的 fiber 上的发射器 `{ emit(name, ...args) }`,fiber 卸载后
调用即抛错。载荷发出的事件对别的插件是外部输入(第 3 节表里"事件 `on`/`emit`,外 → 内"),发射器不改任何 fiber 的生命周期,
所以不加扩展。另外 `skills` 能 put `{ provider }`,工具多一个可选字段 `presentCall`。

`test/skills.mjs`(真实的 Cordis,宿主服务是桩)检验:建技能后经发射器发 `commands/change`;`tools`、`skills`、`connection`
换实例或消失只动对应的子 fiber;工具名被占时原插件整个失败,改写只坏工具子 fiber。真实宿主上对照过(`checker/real/run-skills.sh`,
checker/FINDINGS.md)。没有在真实宿主上看每个 agent 上的 provider。

### 10.43 dsh-onebot-qq 的改写(2026-12-05)

> 2026-12-30:`live` 与 `part.cjs` 换成 `#:late`(PARTS.md 4.1),插件只剩一个。三个服务各管各的,缺一个不影响另外两个。下文是当时的结构。

dsh-onebot-qq 0.11.0:经 OneBot 11 (NapCat) 给 DSH 加 QQ 机器人通道。主条目 `dsh-onebot` 一个 fiber 里 inject 十个服务,建到
NapCat 的连接与聊天桥,每个 QQ 聊天一个 agent;任何一个服务换实例,整个插件重挂,QQ 连接断开。

这是第一个离不开条目配置的改写。宿主表多了环境端口 `pluginConfig`,只读,得到根插件条目配置的拷贝。按 10.35,配置是外部
世界的一部分,读它是外部读取(`EExt`);改了配置 Cordis 重启根插件,重载粒度与原插件相同,所以不加扩展。宿主表另多了只读
端口 `userQuestions`。

改写把主条目拆成两个 fiber:外层持有 QQ 连接与桥,`agents`、`sessions` 等桥存下了东西的服务是它的依赖;`commands`、
`agentDefaultModel`、`llm` 只在调用期用,由 `edsl-onebot-qq-live` 读,经 `part.cjs` 与私有键交给外层(转发对象,live 不在即抛错)。
于是这三个服务换实例只重载 live,连接不断。effect 里的启动失败原插件被 Cordis 吞掉,改写的外层 FAILED 并带着原因。配置要写在
`edsl-onebot-qq` 条目上,设置页改不到它。

`test/onebot.mjs`(真实的 Cordis,NapCat 是本地的 WebSocket 服务)检验按条目配置连上、llm 换实例只重载 live、agents 换实例与
改配置整个重载;真实宿主上对照过(`checker/real/run-onebot.sh`)。没有接 NapCat 收发消息;连接与桥仍在同一个资源里,agents
换实例时连接也跟着断。

### 10.44 适配层的 `each` 与 `reconfigure`(2026-12-05)

10.34、10.35 只在 rt.js 上实现,适配层遇到 `each` 以明确的错误拒绝,也没有 `reconfigure`。这次补上,语义照 rt.js,
不改演算。

**`each`。** 作用域有两种,与 `on #:scope` 相同:

- **键作用域**(宿主没有定义这个作用域名):实例是有可见提供者的 EDSL 键 `s#i`,与 rt.js 的 `instances` 相同。服务名经
  `svc` 编码,认不回原来的键,所以适配层按根另记一张"EDSL 提供过的键名"表,可见性用 `ctx.get(svc(k))`(提供者 ACTIVE;
  scoped 模式下是选择器的别名,即导出名有唯一胜出者)。成员 inject 条目键,实例不在时 Cordis 让它停在 PENDING,不撤;
  实例再出现时同一个成员重新加载。这正是 `Each.v` 的"全族装上,实例不在的依赖缺席"。成员只在本 fiber 卸载时随撤销栈撤销。
- **宿主作用域**(`defineScope`,如 dsh 的 agent):宿主描述多两项,`list(ctx)` 列出现有实例,`appear(ctx, cb)` 报告新实例。
  dsh 的 agent 由 `agents` 服务的 `list()` 列出(宿主的基础设施,不算程序的依赖;不在即没有,出现后补上),新的由
  `agent/created` 报告。实例是宿主的对象,Cordis 的依赖管不到它的生命期,所以实例结束(`watch`)即撤成员,与 `on #:scope`
  的子 fiber 相同。

同步在 `internal/service`、`internal/status` 上触发,只在程序走完、撤销栈没开始跑、fiber 还在 LOADING/ACTIVE 时实化
(进入 UNLOADING 时 `internal/status` 先于 disposer 发出,那时 `ctx.plugin` 抛 INACTIVE_EFFECT);第一次同步就是 fiber 变成
ACTIVE 的那次。实化成员之前先记下它:`ctx.plugin` 同步发 `internal/status`,会重入同步(第一版没有先记,栈溢出)。
rt.js 一步实化一个,适配层一次同步实化所有缺成员的实例,终态相同。

**`reconfigure`。** 与 rt.js 的 `Manager.reconfigure` 相同:重新问记住的每个回答(给了 `names` 就只问这些组件),回答变了的
组件 `forgetWorld` 并重载它在 Cordis 上问过世界的 fiber。重载是 Cordis 的 restart 那一步(修订号加一再 `_refresh`),先清
`_error`:失败的 fiber 在 Cordis 里只有 `update` 才会重来,而 `update` 先发 `internal/commit`(宿主的 loader 据此写回配置),
对已加载的 fiber 还要经 `internal/update` 的 waterfall,宿主可能拦下(失败的 fiber 不经 waterfall,直接 restart;dsh `fiber.ts:805-829`)。
(以上是 dsh 的 Cordis。上游 `8dece7f` 里 `restart()` 也清除失败(#419),`update` 改经 fiber 自己的 `update` 事件 cascade
(#448、#450,`fiber.ts:819`);`_revision`、`_refresh`、`_error` 都已没有。)
这是适配层碰 Cordis 内部的又一处(`_revision`、`_refresh`、`_error`)。记住的回答原先以 NUL 分隔组件名与请求,源码里是
裸的 NUL 字节,改写成 `\u0000` 转义,并把请求存进回答,`reconfigure` 要用它重新问。

**测试。** `test/each.mjs`(10 项):键作用域用 `test/each.js` 的程序与检查,每项同一串事件在 rt.js 上也走一遍,
终态相同(三种安装次序、改模式重新提供、实例结束时成员 PENDING 再出现时同一个成员重新加载、插件结束全撤);宿主作用域
(agent 是桩):先建的 agent 也有成员、agent 结束只撤它的成员、停用再启用已有的 agent 重新有成员、`agents` 晚到时补上;
前端生成的 `edsl-dsh-each` 在 Cordis 上跑。`test/config.mjs`(5 项):`test/config.js` 的程序,改一个开关只重载那一个,
别的模式的贡献对象不换;回答没变时什么也不换;原来拒绝的开关 FAILED,有了回答按新世界重来;只问给出的组件。终态都与
rt.js 相同。变异检查:不先记成员即栈溢出;实例结束不撤成员、`reconfigure` 不清 `_error`,测试都失败。

**没有做的。** dsh-ops 的改写换成 `each` 与按开关拆开的键:要把原插件"哪些 agent 被哪个模式覆盖"(看预设、会话投影与
模式表)从载荷里搬进成员的程序,而成员在语言里还读不到条目的冻结值(10.34),宿主作用域的实例又是不透明的宿主对象。
(覆盖已搬进程序,宿主作用域的条目由宿主描述,见 10.49;按开关拆开见 10.53。)
宿主作用域的 `list` 依赖宿主有列出实例的服务;dsh 有 `agents.list()`,别的作用域要各自补。

### 10.45 dsh-genui 宿主半侧的改写;适配层按条目读配置(2026-12-05)

(12-17:档位后来改为外层的持久数据,端点的 POST 不再经 settings,见 20.6。本节记的是那以前的做法。)

dsh-genui 0.3.4:给 DSH 加生成式卡片界面。宿主半侧持有提示段的档位(off/mini/standard/plus,off 撤段)与档位端点
`/api/dsh-genui/prompt` 等三条路由。审计记的 C3 ✗(docs/audit/plugins/dsh-genui.md):档位是插件自己的状态,settings 离开再回来
或从未出现,终态档位不同。但原插件的 Config 把 `promptMode`、`promptEnabled`、`showPromptToggle` 标成 volatile:loader 改它们时
不重挂条目,就地提交再发 `loader/volatile-update`。档位本来就在条目配置里,内存里的是多余的副本。改写去掉副本,子 fiber 经外部
读取 `pluginConfig` 读档位,POST 只经 settings 写条目配置。按 10.35,这正是换了世界之后的 `reconfigure`,范围是一个条目。

**适配层:按条目回答配置。** 10.43 的环境端口交整份配置,一改整个条目重挂。这次另加外部读取 `{kind: "pluginConfig", name}`,
取一个字段,适配层就地回答:取 `fiber._effectiveConfig`(没有时取 `config`)的那个字段,缺省为 null;volatile 字段是 schemastery
的引用,回答前递归取出值(`unwrapConfig`)。记住的回答按组件、请求与条目分开(同一组件可装在两个条目里);条目标识另发,经
`kx.entry` 传给 spawn、`on`、`each` 的子 fiber,因为 Cordis 的 uid 只在一个根 Context 里唯一。条目根上听 `loader/volatile-update`,
重问这个条目记住的回答,变了的组件按 10.44 的 `reconfigure` 重载;条目卸载时丢掉回答。非 volatile 字段改了,照旧重挂整个条目。
rt.js 不回答 `pluginConfig`,这类程序只在 Cordis 上跑。

**结构。** 外层在只记录的假 ctx 上跑一次 `apply`,经原插件自己的档位端点取出三档文本(`dsh/genui/engine.cjs`),句柄经私有键
`genui` 交给 `edsl-genui-prompt`(按 `resolvePromptMode` 的次序选档,off 时不 put)、`edsl-genui-runtime`、`edsl-genui-api`
(settings 可选,没有时 POST 答 503)。原插件在当前的 dsh 上不认持久化的档位:三个字段是 volatile 引用,`resolvePromptMode`
判不出合法档位,启动时总是 standard(checker/FINDINGS.md,真实宿主上已复现)。改写还让 settings 回来时档位不变(C3),
systemPrompt 换实例或段名被占只动提示子 fiber,路由照常。

`test/genui.mjs`(真实的 Cordis,settings 的写入像 loader 那样提交 volatile 字段并发事件)检验各档 POST、settings 来回、systemPrompt
重启与段名被占;变异检查:不取出引用全部失败,不监听 `loader/volatile-update` 也失败。真实宿主上对照过
(`checker/real/run-genui.sh`)。客户端半侧不在范围内;改写条目 id 不同,档位端点优先认 `edsl-genui` 的那一行。

### 10.46 dsh-image-gen 宿主半侧的改写(2026-12-05)

dsh-image-gen 0.11.4:给 DSH 加图像生成与编辑,外加画廊、画布工作台与灵感库。宿主半侧一个 fiber 里(inject tools、attachments、
credentials)建订阅管理器(OAuth 登录),直接登记六个工具,另有五个 `ctx.inject` 回调登记路由、动态提示上下文等;配置每个字段都是
volatile,调用期 `.get()`。审计(docs/audit/plugins/dsh-image-gen.md)记的两处缺陷:R1,systemPrompt 回调里在根 ctx 上
`ctx.inject(["credentials"], …)`,systemPrompt 每换一次实例,根上就多一个子 fiber 和两份监听器;R2,订阅登录起固定端口的
OAuth 回调服务器,不归任何 fiber,卸载后最长还听 10 分钟。

**宿主表。** 三处扩展,都是已有模式的照搬:`tools` 多一种 put `{ name, define }`,`define` 交出原插件 `defineTool` 的整份定义,
宿主核对名字(程序里写出的是名字,内容由载荷交出,同 `systemPrompt` 的段);`systemPrompt` 多一种 put `{ context, define }`;
环境端口 `liveConfig`,只读,得到 `{ current() }`,载荷在调用期取条目当时的配置。这是载荷读外部状态,不进程序的分支,要按配置
分支还是用外部读取 `pluginConfig`(10.45);用 10.43 的环境端口交拷贝,volatile 更新之后载荷读到的是旧值。

**结构。** 外层 `edsl-image-gen` 读 attachments、credentials 与 liveConfig,在只记录的假 ctx 上跑一次 `apply`,句柄经私有键
`imagegen` 交给十一个子 fiber:每个工具一个,每个 inject 回调一个(`sub.cjs` 重放回调)。回调运行期间原插件对根 ctx 的 `inject`、
`effect` 落到这个子 fiber 上,credentials 于是随提示子 fiber 撤销,修掉 R1。订阅登录的处理器由载荷另包一层,记下 `redirect_uri`,
外层资源释放时按原插件自己的协议关掉那个服务器(发一个不带 code 的回调,原插件答错误页并 `close`),修掉 R2。两处都不改原插件。回调的返回值若是函数(connection、settings 的回调就是),当作清理。

`test/imagegen.mjs`(真实的 Cordis,宿主服务是桩)检验:改 provider 两边热更新;systemPrompt 换实例三次,原插件的监听器累积到
4 份,改写始终 1 份;订阅登录后卸载,原插件还在听 1455,改写的关掉;tools 换实例或工具名被占只动工具子 fiber。真实宿主上对照过
(`checker/real/run-imagegen.sh`):R2 复现;R1 看不出来,因为 tools 依赖 systemPrompt,原插件整个重挂,泄漏的子 fiber 也随之撤掉。
没有调生成接口、没有完成一次 OAuth 登录;旧版 settings 的 `installSection` 路径没有测。

### 10.47 @tencent-connect/dsh-qqbot 宿主半侧的改写(2026-12-05)

@tencent-connect/dsh-qqbot 0.5.5(条目 `im-qqbot`):用 QQ 官方 Bot SDK 把 QQ 私聊、群聊接到 dsh 的 agent,附带两个工具与经 QQ
按钮作答的提问与审批。宿主半侧一个 fiber 里只 inject agents,在根 ctx 上听四个事件,两个 effect 启动 bot 与清理富媒体。审计
(docs/audit/plugins/tencent-connect__dsh-qqbot.md)记的缺陷:S3/R1/C3,问答通道把 userQuestions 服务实例的 `ask` 换成
`qqRoutedAsk` 并打标记,卸载不还原,重载后新实例见标记就跳过安装,QQ 会话的提问不再经 QQ;S1/C2,tools、llm、userQuestions
等不声明,经 `ctx.get` 取,登记什么取决于 `apply` 那一刻服务在不在。

**宿主表。** `events` 的 put 多一个可选的 `global`(dsh 的 `approval/request` 等按 agent 作用域派发,根上的监听器要 global
才收得到);只读端口 `compaction`。另外修了 `present?` 的生成代码:原来是 `x !== null`,外部读取回答里缺的字段是 `undefined`,
被当成在场;改成 `x != null`,与"缺席读作 null"一致,两个前端同改。

**结构。** 外层 `edsl-qqbot` 读 `pluginConfig` 与 `agents`,经外部读取取环境变量,按原插件 `resolveEnv` 的规则选定凭据,在只记录的
假 ctx 上跑一次 `apply`;没有凭据时外层获取失败(扫码绑定改写 profile 的补丁文件,是编排者的事)。bot 与两个 effect 归外层资源,
句柄经私有键 `qqbot` 交给六个子 fiber:`routes`、`events`、`questions`、`send-file`、`describe-image`、`services`。apply 期间
原插件拿到的 userQuestions 是一个替身,它换掉的是替身的 `ask`;`questions` 子 fiber 把 `qqRoutedAsk` 登记为
`user-questions/request` 的应答者(global、prepend),QQ 会话的提问由它作答,别的交给 `next`。真服务不被改动,修掉 S3。可选服务
各进一个子 fiber,换实例或晚到只重载那一个,bot 不重连(C2)。

`test/qqbot.mjs`(真实的 Cordis,QQ 一侧是回环上的假网关)检验:QQ 会话的提问经 QQ;条目重装后原插件的提问落到浏览器一侧,改写
照常;tools 换实例原插件的工具没有了;userQuestions、llm 晚到时改写等它们出现再登记。变异检查:应答者一律交给 `next`,提问那一项
失败。真实宿主上对照过(`checker/real/run-qqbot.sh`),C2 与 S3 都复现了。没有接真的 QQ 开放平台,群聊、审批卡片等没有在对照里
走;审批的 `prepend`(审计 R3)照原样保留,去掉它行为就变了。

### 10.48 dsh-prime-memory 宿主半侧的改写(2026-12-06)

dsh-prime-memory 0.26.72(条目 `dsh-memory`):分层蒸馏记忆,本地 SQLite 与嵌入,约 30 个 `memory_*` 工具与 `/dsh-memory/rpc`
管理接口。宿主半侧一个 fiber 里 inject llm、tools、systemPrompt、connection、webServer,启动记忆引擎(数据库、Worker、计时器),
登记 15 个监听器、`/memory` 命令、两个会话投影与工具;三个 `loader/volatile-update` 监听器按 volatile 的 `live` 节增删工具组。
选它而不选 dsh-im:dsh-im 的各个通道共用模块单例与按根键的 WeakMap,由第一个通道建、第一个通道拆,不改原插件就分不出
每个通道一个 fiber。审计(docs/audit/plugins/dsh-prime-memory.md)与 checker 记的:S3/C2,两个 `internal/service` 监听器按服务此刻在不在补挂设置与
路由;S1,settings、agents 等不声明;P3(checker/FINDINGS.md),inject 的服务任何一个重启都重起整个引擎,`dist/util/filelog.js`
每次给 process 多加一个 `beforeExit` 监听器。

**宿主表。** `commands` 的 put 多一种 `{ name, define }`,同 tools(10.46);`settings` 能 put `{ auto }`(`settings.configure`),
策略按条目的根 fiber 记,适配层给端口的 put 多传第四个参数条目根 fiber,OCaml 一侧只读的一面另起 `settings_view`;只读端口
`webStartup`;环境端口 `entryId`,读它的 fiber 所在 loader 条目的 id。要 `entryId` 是因为 loader 不许两个条目同 id,改写只能
停用原条目、另起 `edsl-memory`,而原插件读写设置时用写死的 `MEMORY_ENTRY_ID`,设置转发者把它换成读到的 `entryId`。另外修了
适配层 `pluginConfig` 的回答:原来直接 `structuredClone`,配置里有 volatile 引用时抛 DataCloneError,改成先展开引用再复制。

**结构。** 根 `edsl-prime-memory` inject `pluginConfig`、`liveConfig` 与 `entryId`,在只记录的假 ctx 上跑一次 `apply`,引擎只在
这里起一次;`internal/service` 监听器记下不登记,`ctx.get` 交出替身或转发者,原插件多要了别的名字即当场失败。句柄经私有键
`memory` 交给十一个子 fiber:settings、llm、default-model、routes、agents、commands、两个投影、events(捕获与召回的监听器按外部
读取的条目配置开关)、tools、live(按 live 节起工具组,适配层在热更新时重载它)。agents 不归根:第一版的根读 agents,真实宿主上
sessionProjections 一重启 agents 跟着换实例,引擎重起两次,所以改由子 fiber 读;原插件 apply 时给已有 agent 补挂召回上下文,
改写由 `agents` 子 fiber 第一次拿到 agents 时代做,它与 `events` 获取之间建的 agent 会漏掉。

`test/memory.mjs`(真实的 Cordis,宿主服务是桩)检验:tools、llm、webServer 换实例原插件引擎重起,改写只起一次;live 节热更新两边
增减同样的工具;没有 llm、tools 时改写照样启动;已有 agent 两边都补挂一次召回上下文。变异检查:live 子 fiber 不触发 volatile
监听器,热更新那一项失败。真实宿主上对照过(`checker/real/run-memory.sh`,用 `beforeExit` 监听器数引擎起了几次):原插件 7 次,
改写 1 次;llm 重启之后改写少一个 Timeout,是哪个计时器没有查清。没有做的:引擎内部的 R1、R2 与对
dsh-reference-session-collector 的直接 import 照旧;客户端半侧不在范围内。

### 10.49 实例条目;dsh-ops 的覆盖换成 `each`(2026-12-07)

10.34 留下的缺口:成员在语言里读不到实例条目的冻结值。条目键 `s#i` 是运行时才知道的名字,声明表里没有它,
所以谓词只能写在手写程序或载荷里。10.44 记下的另一半:dsh-ops 的改写还没有换成 `each`,"哪些 agent 被哪个
模式覆盖"仍在载荷里。

**语言。** `(v <- entry)`:v 是这个子 fiber 所在实例的条目的冻结值。只能写在带作用域的子 fiber 里,即 `each` 的体与
`on ... #:scope` 的体;别处展开期报错(`bad/entry-outside.rkt`,普通反应也不行,它不依赖任何条目)。OCaml 版
`entry here (fun v -> ...)`,要反应或成员给的见证 `'s here`,所以在别处是类型错误(`bad/entry_outside.ml`)。
两版的 AST 是 `(entry x 续延)`,JS 是 `const x = yield I.entry();`,分析器记一步 `(entry)`,不查声明。

**演算。** 不需要新东西。`Intersect.v` 里带作用域的子 fiber 依赖实例的条目键 `ent e`,`Each.v` 的成员也是,所以
`entry` 就是对这个依赖的 `Read`:它总在场,读到的是提供者的冻结值。条目变了是条目键重新提供,子 fiber 随之重新
加载,这正是 10.34 说的"按谓词维持仍由 `target` 驱动"。语言层面的限制(只在带作用域的子 fiber 里)保证被读的键
确实是依赖。

**运行时。**
- `rt.js`:指令 `I.entry()`,读子 fiber 的 `scope.key` 的绑定,同 `read`(恒等逆,不入栈);不在带作用域的子 fiber 里即
  失败。`test/each.js` 的成员改用它。
- 适配层,键作用域:读 `svc(s#i)` 的冻结部分,条目重新提供时 Cordis 重载子 fiber,与 rt.js 相同。
- 适配层,宿主作用域:宿主描述多两项,`entry(ctx, 实例)` 给出条目,`changed(ctx, 实例, cb)` 报告条目可能变了。
  子 fiber 加载时取一份快照(冻结);`changed` 或每次同步时重新取,不同即撤下子 fiber 按新快照重挂(演算里的条目键
  重新提供)。`each` 的成员与 `on #:scope` 的子 fiber 都这样。第一版在撤下旧的子 fiber 之后才记新快照,撤下时同步发出的
  `internal/status` 重入同步,看到的还是旧快照,于是挂了两个;改成先记快照。
- dsh 的 agent 的条目是 `{ preset }`:agent 当前由哪个预设组合,取法同 dsh 的预设解析(`agentPresets.composedPreset`、
  会话投影、会话头),没有是 null。这两个服务与 `list` 用的 `agents` 一样是宿主的基础设施,不算程序的依赖。agent 所在
  会话的 `session/event` 报告条目可能变了。

示例 `edsl-dsh-each-preset`(两版前端):只有 minimal 预设的 agent 看不到演示工具,换预设即跟上。`test/each.mjs` 新加
5 项:宿主作用域按 `{ preset }` 挂,先建与后建的 agent 一样;会话换预设只重挂那个 agent 的成员,别的会话事件、条目没变时
不动,已结束的 agent 不再重挂;`composedPreset` 先于会话头;`on #:scope` 的子 fiber 也能读条目,别处读即加载失败;生成的
`edsl-dsh-each-preset`。

**dsh-ops 的覆盖。** 原插件每个回调里的门(`presets/builtin.js` 的 `modeGate`)看 agent 的预设是不是这个模式的预设
(`consumer/identity.js` 的 `presetOf`;没有预设登记处时,没有预设的 agent 归 standard),门放行、而且 ownership 表认它
是这一行时,回调才 attach:建 `agent.ctx.plugin` 子 fiber、按 agent 起运行时、登记工具与共享文件的租约。判断与机制
缠在一起,机制(租约、按 agent 的运行时、ownership)都是原插件的代码,搬不进语言。所以只搬判断:

- 外层 `edsl-ops` 在 spawn 十一个部件之后 `each agent (g)`:成员读条目 `v`,预设是哪个模式的就获取那个模式的资源
  `cover`(`e` 是 root 资源);外层读到的 `agentPresets` 缺席时,没有预设的 agent 获取 standard 的。
- `cover` 在引擎的覆盖表里登记 (模式, agent),释放时撤下,两边都在模式表的总线上发 `dsh-ops/modes`。
- 引擎给每个 consumer 的 ctx 换上覆盖表的视图作 `agentPresets`:`composedPreset` 对覆盖到的 agent 答这个模式的预设,
  别的答一个不属于任何模式的名字。原插件的门照原样算,算出的就是程序的判断;总线上的通知让各回调照原样重新协调。

挂不挂由程序决定,怎么挂仍由原插件做。会话换了预设,成员按新条目重新加载:旧模式的 `cover` 释放,那个模式撤下工具;
新模式的获取,挂上。外层的 `agent/created` 监听器因此多一个(`each` 靠它得知新 agent),每个 agent 的成员另听它会话的
`session/event`。

**测试。** 形状替身 `test/fixtures/ops-shape/` 的门改成原插件的样子(`presetOf` 与 `modeOf`,总线与换预设时重新协调),
桩宿主的 agent 带会话头的预设。`test/ops.mjs`(11 项)新加:五个 agent 各选一个预设时,每个回调只挂它模式的那个 agent,
没有预设的谁也不挂;换预设即换模式,选了不属于任何模式的预设即谁也不挂;没有预设登记处时没有预设的 agent 归 standard,
登记处回来即撤。`test/ops-win.mjs`:每个 agent 只由它的模式挂(standard、cordis 各 4 个回调,其余 3 个)。变异检查:把生成
程序里 minimal 的谓词改成别的名字,`test/ops.mjs` 失败(判断确实来自程序,而不是替身自己从会话头读到的);`cover` 释放时
不撤覆盖表,换预设那一项失败。

**在真实宿主上**(`checker/real/run-ops.sh life`,场景多了一步:a1 从 standard 换到 ptc 再换回;cordis 与 standard 的工具
相同,换到 cordis 看不出换没换,第一次跑就是这样,所以改成 ptc):

| 步骤 | 原插件 | 改写 |
|---|---|---|
| 五个 agent | standard、cordis、minimal 17 个 `ops_*`,ops-ptc、ptc 18 个 | 逐个相同 |
| a1 换成 ptc | 18 个,多了 `ops_batch`、`ops_load_sdk`,没有 `ops_discover_tools` | 同 |
| a1 换回 standard | 17 个,回到 `ops_discover_tools` | 同 |
| 停用、再启用、停用再启用、最后停用 | 同 10.27 | 同 10.27;诊断一直为空 |
| 段名 `mode-ptc` 被占时启用 | a5 仍挂着 `ops_*`(10.27 记的泄漏) | a5 没有 `ops_*`,ptc 的子插件 FAILED |

监听器的差别:改写多一个 `agent/created`(`each` 的),每个 agent 的成员各多一个 `session/event`(条目可能变了)与
`agent/disposed`(实例结束即撤成员);其余与 10.27 相同。

(2026-12-27 在 `7547a17`(本节的提交)上重跑,表逐格一致,监听器的这三处差别也一致;输出在 WSL 的 `/root/real-audit-1227/7547a17-ops-life`。)

**还没做的。** 按开关拆开的键(10.35):模式的开关决定 consumer 挂哪些回调,程序仍是默认配置下的图。这一条在 10.53
做了。

### 10.50 生成时的抽象(2026-12-08)

语言里没有抽象手段:插件文件只能写 `define-plugin`,体里没有函数、没有 `define-syntax`。重复的结构于是只能
手抄,或者像 dsh-context、dsh-ops 那样由仓库里的 Racket 生成器(`gen-program.rkt`)写出来,生成段落圈在标记里,
`--check` 核对没被手改。生成器是普通 Racket,能写任何东西,它的输出才过检查;读程序的人要同时读生成器和输出。

**原则。** 抽象只存在于生成时:模板在展开期按语法代入,展开完的程序里没有模板,AST、分析、JS 与手写的逐字
相同。模板体只能用这门语言本身写,不开放 `define-syntax`,也不开放生成时的 Racket 计算。安全性不靠限制参数的
种类:模板体代入之后照常过所有检查(键的声明、端口形状、作用域、`entry` 的位置、分析器),写得出的就是手写也
写得出的。所以模板只省抄写,不增加表达力;这正是要的,语言的保证(程序检查不了结果、依赖都声明了)不变。

**形式。**

- 语句模板 `(define-template (名字 参数 ...) 语句 ...)`,写在模块顶层;在语句的位置调用 `(名字 实参 ...)`,
  展开成体里的语句,接在调用处之后的语句前面。参数要么是一个名字,代入任意语法(变量、表达式、键名、字面量);
  要么写成 `(b ...)`,是语句块,实参写成 `((s ...) ...)` 的一个括号,体里 `b ...` 处展开。
  ```racket
  (define-template (cover e g mode) (resource "dsh/ops/cover.cjs" e mode g))
  (define-template (cover-when v e g mode) (when (eq? (field v preset) mode) (cover e g mode)))
  ```
- 字面量表 `(define-literal 名字 (字面量 ...))`,字面量是字符串、整数或布尔。
- 生成时循环 `(for-literal ([m 表]) 语句 ...)`:表是 `define-literal` 的名字或写出的字面量列表,对每个字面量把
  `m` 代入语句、依次展开。不能对运行时的值循环,表不是字面量即报错。
- 生成时选择 `(case-literal m [(字面量 ...) 语句 ...] ... [else 语句 ...])`:m 代入后要是字面量,按它选一组语句,
  别的组不进入程序。与 `platform-case`(10.28)同类:选择在生成时做,输出里没有分支。没有匹配的子句也没有
  else,展开期报错。

**规则。**

- 卫生:模板体里绑定的变量(`(x <- read k)` 的 x)是模板自己的,捕获不了调用处的同名变量,调用处也看不见它;
  体里用的变量都要是参数,否则展开期是未绑定的名字。要让调用处用模板绑定的变量,把这个名字作为参数传进去、在
  体里写在绑定的位置:它就是调用处的名字,作用到调用处其后的语句。
- 不许递归:只能调用定义在调用处之前的模板。模板体里是定义在这个模板之前的,插件体里是定义在这个插件之前的;
  调用自己或之后定义的模板展开期报错。所以展开总会停,展开的深度不超过模板的个数。
- 实参个数要与参数相同;模板名不能当实参传(模板不是值)。
- 只在本模块:模板与字面量表不导出,别的插件文件用不到。跨文件共享以后按需要再定。
- 报错:代入后的检查报错时,位置是模板体里的那一处,消息后面附上展开栈(哪个模板、在哪一行调用的)。source map
  里,模板展开出的语句指向模板体;插件的位置仍是 `define-plugin` 那一行。

**OCaml 版。** OCaml 前端本来就是 OCaml 程序,插件体是普通的表达式,函数与列表就是它的生成时抽象,不需要新
形式:`List.fold_right` 代替 `for-literal`,`match` 代替 `case-literal`。两版的一致仍靠输出逐字比较。

**验证。** 用模板重写已有的生成段落,输出逐字不变;反例:模板递归、调用之后定义的模板、对不是字面量表的名字
循环、`case-literal` 选不是字面量的值、模板体里写 Racket(`displayln`)、实参个数不对、展开出未声明的键、体里用了
不是参数的变量、模板当实参传。

**有意不做的。** 不开放 `define-syntax` 与生成时的 Racket 计算(只有拼接:插件名,以及第 3 步的字符串字面量);模板不能当参数
传,没有高阶模板。需要更多时先看实际的程序缺什么。

**步骤。**
1. 语句模板、字面量表、`for-literal`、`case-literal`;dsh-ops 外层 `each` 里按模式获取 `cover` 的那几行改用它们写。
2. 插件模板:`define-plugin-template`,插件名由片段拼接(`#:name (edsl-ops- 片段)`),顶层的 `for-literal` 展开出
   多个插件。
3. 用插件模板改写 dsh-context 与 dsh-ops 的生成段落,退役两个 `gen-program.rkt`。

**第 1 步。** `lang.rkt` 的模块顶层接受 `define-template` 与 `define-literal`(展开成 `define-syntax`,值是展开期的
记录),语句里认模板调用、`for-literal`、`case-literal`。代入是自己写的语法遍历:模板体先加一个新的宏作用域(卫生),
再把参数换成实参;体里的每个语法节点带上展开栈(语法属性),实参不带,所以实参里的模板调用仍按调用处的规则查。
`raise-syntax-error` 在 `lang.rkt` 里包了一层,消息附上节点带的展开栈。语句的最后一个子句接住别的一切,报"不是这门
语言的语句",位置是那条语句(原来是 `stmts1: bad syntax`,位置在 `lang.rkt` 里)。

正例 `racket/tmpl/with.rkt` 用了全部四种形式:体里绑定变量的模板(调用处其后的同名变量不被捕获)、绑定参数、语句块
参数、模板体调用之前的模板、`case-literal` 选 `for-literal` 的变量、写出的字面量列表。`tmpl/hand.rkt` 是手写的展开,
check.sh 比较两者的 AST、分析、JS,逐字相同;`with.js` 的 source map 指向模板体里的语句。反例是 `bad/tmpl-*.rkt`
九个(见上面的验证),都在展开期被拒;`bad/tmpl-key.rkt` 的消息要带"展开自 模板 tool, 第 6 行调用"。

**第 2 步。** 插件模板:
```racket
(define-plugin-template (tool-plugin n (extra ...))
  #:name (tmpl-tool- n)
  #:inject (config tools extra ...)
  (tool n))

(tool-plugin "solo" (agents))
(for-literal ([n names]) (tool-plugin n ()))
```
`#:name` 之后是 `define-plugin` 的选项与语句,原样代入,所以依赖列表也能由参数给(语句块参数接在 `#:inject` 里)。
名字由片段拼成:片段是名字、字符串或整数,代入之后拼接,拼出别的东西(如 `(field c a)`)即报错;写成一个名字即它本身。
插件模板只能在模块顶层调用,顶层也可以写 `for-literal`;`(spawn (片段 ...))` 按拼成的名字 spawn。语句模板写在顶层、
插件模板写在插件体里,都报错。规则同语句模板:卫生、只能调用之前定义的模板(顶层调用写在定义之前时,Racket
按顺序展开顶层,报的是未绑定的名字)、插件模板体里调用的语句模板要定义在插件模板之前。两次调用拼出同一个名字是
同一个名字定义了两次,位置在后一次调用。展开出的插件的位置(分析报告、source map 的插件头)是调用处。

实现上,模块的插件表不能再从顶层形式里直接读出(模板展开之后才知道有哪些插件):`define-plugin` 展开时把名字记进
展开期的表(每个模块的展开期状态是新的),`#%module-begin` 在末尾放一个宏,展开到它时顶层都已展开过,由它写出
`plugins` 与 `provide`。插件模板与语句模板、字面量表一样是 `define-syntax` 的展开期记录,插件模板的记录同时是宏,
所以顶层的调用由 Racket 照常展开;另两种写在别处时报错说明该写在哪里。

正例接在 `tmpl/with.rkt` 后面:插件模板拼名字、语句块参数接进 `#:inject`、体里调用语句模板、顶层 `for-literal`
展开出三个插件、`spawn` 拼成的名字;`tmpl/hand.rkt` 照样手写,输出逐字相同。`test/sourcemap.js` 认插件头指向模板
调用。反例多五个:`bad/tmpl-plugin-body.rkt`、`tmpl-stmt-top.rkt`、`tmpl-plugin-later.rkt`、`tmpl-name.rkt`、
`tmpl-dup-name.rkt`。

**第 3 步。** dsh-context 与 dsh-ops 的 Racket 程序改用模板写,两个 `gen-program.rkt` 与共用的 `gen-region.rkt` 删掉,
`racket/dsh.rkt` 与 `ocaml/dsh_plugins.ml` 里不再有生成段落的标记。两个平台的 AST、分析、JS 与改写前逐字相同,只有
source map 变了;`racket/dsh.rkt` 少了约 790 行。

- dsh-context:十八个子 fiber 是两个插件模板的调用,一次调用一行,次序即原插件 inject 的次序,实参是名字后缀、回调的
  序号、依赖、可选依赖、路由的末段、提示段(`context-part`);只获取资源、不登记什么的两个是 `context-quiet`。外层
  `edsl-context` 只有一个,照原样写。
- dsh-ops:部件按家族写成插件模板:文件工具与工具发现(`ops-native`)、ptc 两个模式(`ops-ptc-mode`)、替换官方工具
  (`ops-replace` 两个平台都有,`k` 在 Linux 与 Windows 上不同,用 `platform-case`;`ops-replace-win` 只在 Windows 上),
  共用的体是语句模板 `replace-part`;一个监听器是语句模板 `listen`。Windows 上每个 consumer 的 Bash 一组是顶层的
  `for-literal` 对模式表展开:工作区准备、会话 Bash、它的三个子部件、提示段,ptc 与 ops-ptc 多一个工作区准备
  (顶层的 `case-literal`)。预设、运行时设置与外层各只有一个,照原样写。`platform-case` 选完不留痕迹,所以模板体里
  用它与原来只在变化的部件里用,输出相同。
- OCaml 版本来就是函数(`context_child`、`ops_part`)加数据,标记去掉之后照常手写。两版一致仍靠输出逐字比较。

为此语言多了三样,都只在生成时:
- 模板体里 `(子形式 ...)` 对子形式里的语句块参数逐个展开(同 `syntax-rules`),同一个 `...` 里的参数要一样长:
  `(deps <- read deps) ...`、`(record [deps deps] ...)`。依赖的变量就用依赖的名字(卫生保证它不与模板自己的变量冲突)。
- 拼成的字符串字面量 `(literal-append 片段 ...)` 与 `(literal-join 分隔 片段 ...)`,片段是字符串、整数或名字(取名字
  的文字):`(literal-join "," deps ...)` 是依赖组,`(literal-append "consumer-" mode)` 是 owner。叶子语句(`put`、
  `provide`、`resource`、`ext`)展开时先折成字面量,端口形状等检查看到的就是字面量;别处(条件)在表达式里折。片段
  不是生成时的字面量(如 `(field c x)`)即报错。名字片段取文字,不是变量的值:拼出来的总是字面量,读不到运行时的值。
- 顶层的 `case-literal`,同语句里的。

外层的 injects 清单(每个部件的 owner 与依赖组,按平台)仍照原样写在外层,与部件的调用重复;原来生成器从同一张表
算出两者。两边不一致时引擎在获取时核对失败,测试里也会失败,所以没有为了消掉这处重复再加形式(要的是生成时对
调用的列表做遍历,即模板能当数据传)。

测试:`tmpl/with.rkt` 多了 `reader` 模板(`(子形式 ...)`、两种拼接、条件里的拼接、顶层 `case-literal`),`hand.rkt`
照样手写;反例 `bad/tmpl-ellipsis.rkt`(同一个 `...` 里长度不同)、`bad/tmpl-append.rkt`(拼运行时的值)。

dsh-ops 的生成器改为输出
```racket
(define-literal ops-modes ("minimal" "standard" "ptc" "ops-ptc" "cordis"))
(define-template (cover e g mode) (resource "dsh/ops/cover.cjs" e mode g))
(define-template (cover-when v e g mode) (when (eq? (field v preset) mode) (cover e g mode)))
...
    (each agent (g)
      (v <- entry)
      (for-literal ([m ops-modes]) (cover-when v e g m))
      (when (not (present? a)) (when (not (present? (field v preset))) (cover e g "standard"))))
```
两版的 AST、分析、JS 与改写前逐字相同(OCaml 版没动);变的只有 source map 与分析报告里的行号。

### 10.51 分析器报出经过否定的环(2026-12-08)

10.33 留下的:带谓词的贡献经过否定成环时,运行时读这些名字得 `unstratified`,分析器却不看守卫,写程序时看不出来。

**报什么。** 链接期对每个贡献键,取程序里静态可见的全部贡献(每个 `put` 位置一份,反应里的也算;端口与作用域端口
不是贡献键),照 `rt.js` 的 `effective` 同一个算法分层:节点是公开名 `x`,或私有名 `x (in 插件)`(私有名的守卫只看
本标记,静态的标记取插件名;同一插件的几个实例结构相同,合成一个节点不会造出假环);一份贡献的节点依赖它守卫里的
各个原子,奇数个 `not` 之下是负边;秩封顶节点数加一,到顶的是坏节点。有坏节点时,每个见证环报一行:

```
unstratified tools: x -not-> y -not-> x (by left, right) (also: z)
```

环上的箭头标出负边,`by` 是环上节点的贡献者,`also` 是依赖这个环的别的坏节点。见证环按负边 (起点, 终点) 的名字次序挑:
起点是坏节点、还不在已报的环上、终点能走回起点的,取终点到起点的最短路(BFS,邻接按名字次序);一个键上几个互不相干
的环各报一行。`explain.rkt` 写成作者的话,级别是注意:

> 注意: 往 tools 登记的 x、y 的条件经过 "没有" 互相依赖 (x -not-> y -not-> x, 由 left、right 登记): 这几份贡献同时在场时
> 谁都不生效, 读这些名字得到 unstratified, 依赖它们的 z 也是. 这不会让任何插件失败; ……

**为什么是注意,不是错误。** `unstratified` 是值,与 `conflict` 同类,不让任何 fiber 失败(10.33);分析器的错误只留给
演算里会失败的情形(`EUnresolved`、成环的依赖等)。而且静态的多重集是上近似:不同分支里的贡献可能从不同时在场,
报出的环在运行时未必出现,所以说"同时在场时"。反过来,只看写成字面量的 `name`、`public` 与 `when`,守卫有一处不是
字面量的贡献当作没有原子:只会少报,不会多报。只有正条件的环不报(最小不动点良定,10.33)。

**实现。** 两版前端的分析值都多了列表的结构(原来 `list` 是不透明的),守卫的 `all`、`any` 要它;Racket 版在
`sym.rkt` 的 `unstratified`,OCaml 版在 `interp.ml`,算法、次序与写法相同,两版的 `.analysis` 逐字相同。

**测试。** 新的一组插件 `racket/guards.rkt` 与 `ocaml/guards.ml`(check.sh 比较两版的 AST、分析、JS、报告):分层的
否定(没有 exa 时 ls 用 plain)、只有正条件的环、公开名经过否定的环(`y` 的守卫是 `all`)与依赖它的 `z`(`any`)、
一个插件里私有名的环、守卫不是字面量的贡献。报出两行,不报的三种都不报。`test/guards.js` 把生成的 JS 装进 `rt.js`:
这组贡献都无条件在场,静态的多重集就是运行时的,报出的五个名字读出来恰好是 `unstratified`,别的名字都不是。

### 10.52 分析器检查私有条件只提私有名(2026-12-08)

10.33 与 CONTRIB.md 第 4 节留下的:`Ext/GHygiene.v` 证明私有名的读取与别的插件的贡献可交换,对象是读取换成 `hread` 的服务 `GH`;
它与真实的 `GContrib` 读法相同要靠私有贡献的守卫只提私有名(`GuardsOwn`,`hread_closed`),执行之间的对应没有证。守卫提到公开名时,私有名生效与否随别的插件往那个公开名登记而变,不只由本插件决定。

**报什么。** 链接期对 10.51 收集的同一组静态可见的贡献,每个(贡献键,私有节点)若守卫里有公开名,报一行:

```
guard-public tools: r (in peek) has exa
```

列出守卫提到的全部公开名(排序、去重,同一私有名几处 `put` 的合在一起)。`explain.rkt` 写成作者的话,级别是注意:

> 注意: peek 往 tools 登记的私有名 r 的条件提到了公开名 exa: r 生效与否随别的插件往 exa 登记而变, 不只由 peek 自己的贡献决定. ……

注意而不是错误,理由同 10.51:这不会让任何插件失败,运行时照 `gresolve` 求值;只是失去了"私有名只由本插件决定"。
`when "exa"` 是公开名的简写,私有名要写 `{ has: 名字, public: #f }`。只看写成字面量的守卫,与 10.51 相同:只会少报。

**实现与测试。** Racket 版 `sym.rkt` 的 `guard-public`,OCaml 版 `interp.ml` 的 `guard_public`,两版把 10.51 的收集
拆成共用的 `static-contribs`(多带守卫里的公开名与是否私有)。`guards` 这组插件多了 `peek`:私有名 `r` 的条件是
`exa`(报),`s` 的条件只提私有名 `r`(不报)。`test/guards.js` 对照运行时:报出的只有 `r (in peek)`,装上全部插件时它
生效,少装 `exa` 时它缺席。两版的 `.analysis`、报告逐字相同;别的示例(examples、dsh、layers)没有报出这一行。

### 10.53 dsh-ops 按模式开关拆开(2026-12-08)

10.49 留下的:模式的开关(`<模式>.enabled`、`bash`、`hidePwsh`、`hideOfficialTools`、`dynamicTools`、`residentTools` 与 `global`
里的同名项)决定 consumer 挂哪些回调,改写的图却只是默认配置下的那一张。

**先在真实宿主上量原插件**(`checker/real/make-ops-switch.mjs`,`run-ops.sh switch`:运行时改 `standard.enabled`、`ptc.dynamicTools`、
`global.hideOfficialTools`,再带着开关关掉的配置重装)。第一,结构只由当前配置决定,与怎样走到这个配置无关,所以每种配置都可以按
"那份配置下的图"来写。第二,开关在 Config 里都标了 volatile,原插件却每改一次都整项重挂:dsh 的 loader 只在 Config 是 Schemastery 时
(`schema['~standard'].vendor === 'schemastery'`)才认 volatile,dsh-ops 0.5.5 的 Config 是自己写的描述(vendor `dsh-ops`),
`equalExceptVolatile` 不成立(checker/FINDINGS.md)。

**结构规则**(读 `index.js`、`presets/builtin.js` 的 `applyResolvedMode` 与 `presets/defaults.js` 的 `MODE_PLANS`):原生工具一组要
`enabled && residentTools`;发现工具要模式与 `global` 的 `dynamicTools` 都开且 `discovery.enabled`,与 `enabled` 无关;ptc 那部分要
`enabled`;Linux 的替换要 `enabled` 且两处 `hideOfficialTools` 都开;Windows 的 Bash 一组要 `enabled` 且两处 `bash` 都开,替换是
`enabled && ((hideOfficialTools && nativeFiles) || (hidePwsh && bash))`。回调在 consumer 里按次序编号(`k`),前面的不挂,后面的号就
前移,所以有几处要两种部件:`*-discovery` 与 `*-discovery-0`、`*-replace`(Linux,k0)与 `*-replace-1`(Windows,k1)、
`*-workspace-2` 与 `*-workspace-2-0`。

**拆法。** 引擎的根资源只跑原插件与 runtime-settings,挂 `consumer-*` 的那一步只记名字。每个模式一个包装 `edsl-ops-<模式>-mode`:
经外部读取读 `pluginConfig` 的四节(这个模式那一节、`global`、`discovery`、`other`),获取资源 `consumer`(`dsh/ops/consumer.cjs`,
照 `index.js` 合并配置、算有效模式,在假 ctx 上调 `applyResolvedMode`),经私有键 `opsmode` 把句柄交给部件,按规则决定 spawn 哪些
部件(`case-literal` 按模式,里面 `platform-case` 按平台)。部件认领 consumer 记下的回调,两个认领同一个即失败,没人认领的由
`unclaimed()` 列出,所以规则写错时两头都看得见。改写的 `index.mjs` 另导出一个 Schemastery 的 `Config`(取自宿主的
`@deepseek-ai/schemastery`),开关都是 `boolean().default(true)` 并标 volatile,loader 于是只发 `loader/volatile-update`,适配层只
重载外部读取的回答变了的 fiber(10.45):改一个模式那一节只有那个包装重新获取 consumer,改 `global` 五个都重新获取。外部读取的
请求为此多了 `default?`(`configOf` 在值缺席时回答它)。Racket 版用 10.50 的模板写(`if-on`、`when-on`、`when-dynamic`、`if-shell`、`native-parts`、`shell-parts` 等,`ops-mode`
对五个模式 `for-literal`),OCaml 版是同名的函数,两版逐字相同。

**测试。** 形状替身挪到 `test/fixtures/ops-shape/`(多了 `settings/merged.js` 等内部模块),按规则实现 `applyResolvedMode`。
`test/ops.mjs`、`test/ops-win.mjs` 经真实 Cordis 的 `loader/volatile-update` 改开关,查只有相关模式重挂、部件的号随之前移(如关
`global.bash` 时 `-replace-1` 换成 `-replace`)、开回来复原;替身的规则与程序不一致、部件的号写错,测试都失败。

**在真实宿主上**(`run-ops.sh switch`;Windows 上 2026-12-23 用 `run.ps1` 跑同一场景,结论一致)每步每个 agent 的工具与提示段的集合
两边相同,诊断(未声明、越界、未认领)一直为空;原插件每改一次开关都整项重挂,改写的根 fiber 一次没重挂。段的序号后缀可以不同
(如 `mode-ptc` 对 `mode-ptc:3`),后缀由原插件模块里的计数器发。监听器的差别同 10.49,另外改写的外部读取多一个 `loader/volatile-update`。

**还没做的。** 重载的粒度是一节配置,不是一个开关:改了 `global` 的任何一项,五个 consumer 都重新获取。`other.pwsh7Link` 标了
volatile,但没有单独测。

### 10.54 dsh 宿主与非 EDSL 插件在 SES lockdown 下(2026-12-08)

11 第 2 条留下的:10.24 只试了 rt.js、真实的 Cordis 与三个改写的插件,dsh 宿主本身与原样的插件能不能在
lockdown 之后的 realm 里跑,当时说本仓库测不了。真实宿主的线束(`checker/real`)其实可以测:宿主的 node 命令行
加 `-r lockdown-host.cjs`(`HOST_NODE_ARGS`),在宿主的任何模块加载之前 lockdown。选项同 `test/ses/lockdown.cjs`
(`overrideTaming: 'moderate'` 等),`SES_EVAL`、`SES_OVERRIDE` 可以改 `evalTaming` 与 `overrideTaming`;ses 1.15.0。

场景 `make-lockdown.mjs`:B 类那 8 个插件加上 dsh-ops,装上后记 realm 状态(`realm`:`lockdown`、`harden` 在不在,
哪些原型冻结了)与每个条目里不是 ACTIVE 的 fiber(`faults`);建一个 standard 的 agent,记工具、路由、提示段,
跑一轮;再逐个停用、启用这 9 个插件(`restartEach`),每次记不是 ACTIVE 的 fiber。同一场景先不 lockdown 跑一遍作对照。

| | 不 lockdown | `evalTaming` 默认 | `unsafe-eval` + `moderate` | `unsafe-eval` + `severe` |
|---|---|---|---|---|
| 宿主 | 起来 | 起不来 | 起来,原型冻结 | 起来 |
| 9 个插件 | 都 ACTIVE | — | dsh-im 导入失败,其余 ACTIVE | 大批工具 FAILED |
| agent 的工具 | 97 | — | 42 | 0 |
| 路由 | 338 | — | 337 | 324 |
| 逐个重启 | 没有新的失败 | — | 没有新的失败 | 失败随之重现 |

(2026-12-27 在 `8ba761b` 上重跑四列,逐格一致;输出在 WSL 的 `/root/real-audit-1227/HEAD-lock-base`、`HEAD-lock-ses-safeeval`、`HEAD-lock-ses`、`HEAD-lock-ses-severe`。)

三处不兼容,都不在 Cordis 的生命周期里:

1. **eval。** `cordis-plugin-loader` 求 YAML 里 `!!js` 表达式用的是 `new Function("ctx", "expr", "with (ctx) { return eval(expr) }")`,
   在模块顶层。SES 默认的 `safe-eval` 把 `Function` 换成严格模式的求值器,`with` 是语法错误,宿主在加载 loader 时就退出。
   只能用 `unsafe-eval`,也就放弃了 SES 对 eval 的约束。
2. **override mistake。** 冻结 `Object.prototype` 之后,给普通对象赋值 `constructor` 会因为原型上的同名属性只读而抛错。
   `moderate` 只修 `Object.prototype` 的 `toString` 与 `valueOf`。踩到的有两处,都在依赖里:axios(`reduceDescriptors` 把
   描述符逐个赋给一个普通对象,其中就有 `constructor`),dsh-im 因此导入失败;domino(`NodeFilter.js`),宿主自带的
   `dsh-tool-web` 因此导入失败,于是 agent 的预设组合报 `tool-web: never started`,预设里的工具一个都没登记,
   agent 只剩全局登记的 42 个(记忆、远程、团队任务等),内置的 bash、read、edit 与 dsh-ops 的 `ops_*` 都没有。
3. **`severe` 反过来坏了宿主。** `severe` 把原型上的数据属性都换成访问器,`constructor` 的赋值不再抛错;可宿主的
   `dsh-tools` 判断"普通 JSON 对象"时要 `Object.prototype` 的 `constructor` 是数据属性(`hasIntrinsicConstructor` 读
   `descriptor.value`),换成访问器之后所有工具的 schema 都被拒(`unsupported JSON schema: schema must be a schema object`),
   agent 一个工具都没有。

第 2、3 条是同一个属性的两个要求:依赖要它可以被遮蔽,宿主要它是数据属性。ses 的 `overrideTaming` 只有 `min`、
`moderate`、`severe` 三档,没有一档同时满足。所以答案是:**不改代码就不行**。要接受 lockdown,宿主要去掉 loader 里的
`with`(比如把表达式求值放进 Compartment),`dsh-tools` 的判断要容许访问器形式的 `constructor`(或者改判原型本身),
依赖里的 override mistake 要靠 `moderate` 加上 `constructor` 一项,这需要 ses 支持自定义的修复表,或者依赖自己改。

除此之外,lockdown 下没有看到别的问题:`moderate` 下另外 8 个插件照常 ACTIVE,逐个停用再启用没有新的失败,
进程级状态的计数与对照相近(`globalThis` 多出 lockdown 装上的几个名字)。这只说明加载与生命周期这一层;没有跑业务路径(没有模型,agent 的一轮只到
"no provider/model")。

这对 11 第 2 条的意思:运行时隔离若要用 SES,整个 realm 的 lockdown 不是插件作者一方能决定的,宿主先要能在
lockdown 下跑。EDSL 一侧(rt.js、适配层、改写的插件)在 10.24 已经可以,卡住的是宿主与它的依赖。

### 10.55 在 dsh 0.3.0-rc.4 上重跑真实宿主(2026-12-22)

10.21 起各改写的真实宿主对照原先都在 dsh `0.2.2-rc.5`(Core 是上游 rc.11)上跑。这里把全部场景在 `0.3.0-rc.4` 上重跑,并用同一版驱动在 `0.2.2-rc.5` 上再跑一遍作对照(`checker/real/README.md` "第三个宿主")。0.3 带的 Cordis 就是本文的基准(dsh `9e7a095`)。dsh-pet、dsh-ops、dsh-agent-compare、dsh-plugin-wallpaper-engine、dsh-skills-manager、dsh-onebot-qq、dsh-genui、dsh-prime-memory 声明的 dsh 版本不含 0.3,靠 `ALLOW_RISK=1` 的版本豁免才装得上。

结论:没有一个改写在 0.3 上比原插件差。两个宿主之间的差异分成三类。

| 类 | 场景 | 0.3 上看到的 | 原因 |
|---|---|---|---|
| 无差异 | demo、p2-demo、gate、whale、dns 三个、pet、deep-view、wallpaper-engine、onebot-qq | 除监听器表、index-inject 表的大小、epoch 计数外相同;另外 pet(原插件与改写)和 whale 改写装上后进程里的 Timeout 多一个(5→6、0→1) | |
| 宿主语义变了 | genui、ops-life 的"段名被占" | 驱动先占段名,插件照常 ACTIVE,段叠在驱动的上面 | 0.3 起同名提示段叠放(同一作用域里后登记的生效),不再抛 `is already registered`。原插件与改写一样 |
| 原插件与宿主 API 不兼容,改写一并继承 | wmcp | restrict 不生效,agent 看得见 `windows_desktop` | 原插件的 `denyFor` 调 `tools.schemas()`,0.3 没有这个方法。改写复用原插件的引擎 |
| | context | 每个阶段都有 fiber FAILED `Cannot read properties of undefined (reading 'bind')` | 原插件不加检查地 `sessionProjectionCache.cachedSnapshot.bind(...)`,0.3 没有 `cachedSnapshot` |
| | ops-life、ops-switch | `cannot get property "root" without inject`,另有 `tools.executable is not a function` | 原插件对真实的 ctx 写 `ctx.root ?? ctx`(rc.12 起根是符号键,经代理读 `root` 抛错),并调 0.3 没有的 `tools.executable`。改写的引擎给原插件的假 ctx 已经是真实的根(`engine.cjs`),报错来自原插件拿到的宿主 ctx。改写拆成的 fiber 更多,所以 FAILED 的个数比原插件多 |
| | memory-compare | 投影读数 ×0 | sessionProjections 的接口变了,原插件与改写一样 |
| | image-gen | POST 答 503 `forbidden` | 原插件的准入在有 `connection` 时调 `connection.requestRejection(req)`,0.3 没有这个方法,抛错被它转成 503。改写的路由仍是原插件的 |
| | agent-compare、skills-manager | GET 由 403 变 400;技能 provider 多了宿主自带的 | 宿主的回答与自带内容变了,原插件与改写一样 |
| 原插件的"晚到即永远不"在 0.3 的启动次序下露出 | token-diet | 原插件首次装上时没有载体,插件重启后才有;改写首次装上就有 | 0.3 的 `connection.rpc.handle` 改为从调用者的 ctx 取 webServer;启动时 connection 先于 webServer 就绪,原插件这一次登记失败,退到 webServer 路由时 webServer 也还没就绪,之后不再重试(这正是 `token-diet-late-webserver` 要看的缺陷,0.2.2 上只在 webServer 停用再启用时出现)。改写的载体子 fiber 把 webServer 当作依赖(10.38),等它到了才登记 |
| | qq-questions | 原插件首次装上时工具 0/1,重载后 1/1;改写始终 1/1 | 原插件不声明 tools,按 apply 那一刻它在不在登记工具(10.47 的 C2),0.2.2 上 tools 重启后工具就丢了;0.3 启动时 tools 晚于它就绪,同一个缺陷在首次装上时就出现 |

(2026-12-27 在 `d370278`(本节的提交,驱动与改写都是当时的)上把这些场景在两个宿主上各重跑一遍。除第一行漏了 Timeout 的
个数(已补进表里)外逐格一致;"原因"一栏里 0.3 缺的 `tools.schemas`、`tools.executable`、`cachedSnapshot`、`requestRejection`
也在宿主的包里核对过。0.3 上驱动的 `toolNames` 仍调 `tools.definitions`,报错,所以 ops-life 在 0.3 上没有量到 `ops_*`。输出在
WSL 的 `/root/real-audit-1227/d370278-03-*` 与 `d370278-022-*`。)

改写这边只改了一处注释:`runtime/dsh.js` 里 `connection` 的 RPC 通道原先写"rpc.handle 经 connection 服务自己的 ctx 解析 webServer,第三方调用者一律抛错",那是 0.2.2 的行为;0.3 改为用调用者的 ctx,调用者 inject 了 webServer 就直接成功,退回 `register(ctx, ...)` 的分支在 0.3 上用不到。

### 10.56 资源自己结束、重连、裸 TCP 与 Worker 的空缺(2026-12-22)

10.12–10.17 的原语各留了几处"还没有做的"。这一节把它们补上,语言、两个前端与运行时一起改。

**资源自己结束即外部失败。** 原来子进程自己退出、线程自己退出、连接被对端断开,撤销栈上的那一项照旧留着,
不触发重载,"后端挂了"只有载荷经 `exited`、`closed` 知道,生命周期不知道。现在 `process`、`worker`、`connect` 多一个
选项 `crash`(布尔,默认假):为真时资源自己结束即所在 fiber 外部失败(`rt.js` 的 `Manager.crash`)。

- Active 的 fiber 离开 Active(在途事件照样作废,同 `restart`),卸载完停在 Inactive,失败种类是 `external`
  (errors/AsyncKind.v 的三种之一);加载中的放弃加载;正在等异步获取的,等它落地、进撤销栈之后再失败,所以 10.14 的
  "每个物理获取都进过撤销栈"不变。
- 失败对卸载时的视图有效(errors/ViewFail.v 的 VClear):依赖换了提供者或消失即清除、重新加载;`restart` 对失败的
  fiber 不起作用(同演算的 ORestart);`reset` 清除。所以"后端挂了"之后的恢复要么等依赖变,要么由宿主决定重来,
  不会自己反复重启。
- 卸载时由撤销栈释放的不算:release 先作废,资源随后的退出事件不再上报。调用期作用域里没有所在 fiber,
  `c.process` 之类带 `crash` 即被拒。
- 演算里没有"Active 的 fiber 失败"这一步。它读作"重载(O-Restart)之后,同一个视图下的加载在这个资源的获取处被外部
  拒绝"的缩写,区别只在不重放获取之前的前缀:那段前缀的效应在重载里先做后撤,终态相同。这是读法,没有在 Rocq 里证。
- 运行时的做法:获取时 `withCrash` 交出"所在 fiber 的失败入口",原语的 `acquire` 当场取走(`takeCrash`)。
  Cordis 适配层里,加载中的由指令循环在下一条指令前抛出(种类 external),Active 的照 Cordis 自己记加载失败的写法
  (`fiber.ts` 的 `_reload`:记下 `_error`,epoch 置为 INACTIVE)再开始卸载,失败的视图记在 `viewFail` 的 FVIEW 上,
  依赖换了才清除。

**connect 的重连。** 选项 `reconnect` 是 `(record [delay 毫秒] [tries 次数])`(默认 1000 与 5)。断开后第 n 次尝试在
delay·2^(n−1) 毫秒后发起,每次尝试同样有获取超时;连上即恢复,交给载荷的句柄不变,`reconnect` 监听器被调用,
计数清零;tries 次都连不上才算最终关闭,这时 `close` 监听器被调用、`closed` 兑现,带 `crash` 的再让 fiber 失败。
断开期间 `send` 抛错(句柄的 `connected` 为假),不排队,要不要补发是载荷的事。重连是这一项资源内部的事,不经
撤销栈,不触发重载;释放时取消等着的尝试、关掉在途的连接。第一次就连不上仍是获取被拒,不重试:那时 fiber 还在加载,
失败是确定的回答。

**裸 TCP。** `(s <- resource tcp port handler [opts])` 与 `listen` 相同,只是不经 HTTP:每个进来的连接
(`net.Socket`,宿主的对象,不冻结)交给处理器。端口号是登记名,与 `listen` 共用操作系统的端口空间,被占即获取被拒;
释放即停止监听并销毁开着的连接。调用期作用域里是 `c.tcp`。

**Worker 的 limits。** 选项 `limits` 交给 Node 的 `resourceLimits`,字段只能是 `maxOldGenerationSizeMb`、
`maxYoungGenerationSizeMb`、`codeRangeSizeMb`、`stackSizeMb`,值是正数。撞上限制时 V8 终止线程(退出码 1),
带 `crash` 的 fiber 随之失败。

**线程里的子进程。** 10.17 说线程里起的子进程逃出 terminate,只能靠 lint 拦,闸门开着时在运行时拒绝 `require`,
但闸门看不到 `process.getBuiltinModule`。现在 worker 原语开的线程都预加载 `runtime/worker-children.js`(与闸门开不开
无关):它把 `child_process` 模块对象上的 `spawn`、`fork`、`exec`、`execFile` 换成登记版,每起一个子进程就经
BroadcastChannel 把 pid 报给主线程,退出时再报一次;释放 worker 时主线程终止还活着的那些(POSIX 上 SIGKILL 这个进程,
Windows 上 `taskkill /T`),释放之后才报到的当场终止。换的是模块对象,所以 `getBuiltinModule` 拿到的也是登记版。
限度:POSIX 上只到子进程这一层,孙进程不在逆之内;`*Sync` 不换(返回时子进程已经结束);收尸本是线程的事件循环
的事,线程已拆,终止了的子进程留作僵尸,直到宿主进程退出。lint 对 Worker 脚本仍禁 `child_process`(写法上的检查
照旧),闸门仍在线程里拒绝它的 `require`;登记是兜底。

**前端。** Racket 版在展开期查选项的字段名,`crash` 的字面量要是布尔,`reconnect` 的字面量要是正整数,`limits` 的
字段只能是那四个、字面量要是正数(反例 `bad/prim-crash.rkt`、`prim-reconnect.rkt`、`prim-limits.rkt`、`prim-tcp.rkt`,
`prim-worker.rkt` 改为拼错的 `resourceLimits`)。OCaml 版的签名多一个 `tcp`,选项照旧是 `value`,字面量不查(与 10.14
以来的其余选项相同)。`examples` 多三个插件 `echo`(tcp)、`backend`(process 带 crash)、`relink`(connect 带
reconnect 与 crash),两版输出逐字相同。

**测试。** `test/crash.js`(rt.js,两版的输出各跑一次)与 `test/crash.mjs`(真实的 Cordis):tcp 的往返、端口冲突与
卸载;process 带与不带 crash;失败对视图有效;crash 发生在等异步获取时;作用域里拒绝 crash;worker 带 crash、limits
撞上限制;connect 的重连、tries 用尽、等重试时释放。`test/worker.js` 原来断言"线程里的子进程在 terminate 之后还活着",
改为断言它被终止,另加闸门看不到的 `getBuiltinModule` 一例。`check.sh` 整套通过。

### 10.57 读文件与读设置(2026-12-22)

10.20 的外部读取只定了接口:世界 `world(组件, 请求)` 给回答,运行时记住它;dsh 的世界(10.21)只答显示环境与环境变量。
这一节给出两种宿主都用得上的读取,写在 `runtime/world.js`,dsh 的世界收下它们。请求仍是程序里的数据,两个前端不用改。

**读文件** `{ kind: "file", path, as? }`。`path` 是绝对路径或以 `~/` 开头,别的写法拒绝:没有隐含的基准目录,回答才只由请求
与外部世界决定。`as` 是 `"text"`(默认)或 `"json"`。文件不存在答 `null`:这是确定的回答,程序可以按它分支(没有配置文件就用
默认值);超过 1 MiB、不是普通文件、读不了、JSON 解析失败都拒绝,即加载失败,种类 external。

**读设置** `{ kind: "setting", ns, field? }`。宿主设置里配置条目 `ns` 当前的值,经 `settings.describe({ redactSecrets: true })`
取:密钥已脱敏,进不了控制流。`field` 是点分的路径。条目不在(没装、没在运行、没有表单)或路径上没有这一项答 `null`。
审计里读别的条目的设置都是在 apply 里直接调 `settings.describe()`(dsh-better-sidebar 读 aionui-panel、linxin666 的 dsh-pet
找自己的行),结果取决于当时装了哪些行,也不随设置变化;这里它成了外部读取,分支在分析里看得见,变化经 reconfigure 重载。

- 世界要 settings 服务。适配层把提问的 fiber 的 ctx 作为世界的第三个参数交来(`askWorld(组件, 请求, ctx)`),dsh 的世界经
  `ctx.get("settings")` 取。这个参数不是语义的一部分:回答仍按(组件, 请求)记住,重新问时交的是第一次提问的那个 ctx。
- 设置一改就要重新问。用 `ext` 读的只读一次,要重新读是编排者的 `reconfigure`;用 10.58 的 `observe` 读时,dsh 的世界在
  loader 发出 `loader/config-update`(每次条目的配置改动落到树上)与任一 fiber 的状态变化时通知,运行时重新问,回答变了的
  才重载(10.35)。脱敏的密钥改了,回答不变,不重载。(本节最初让读过设置的组件一律自动重载,10.58 改成只对 `observe`。)
- rt.js 一侧没有 ctx,世界由测试或宿主拼:`new Manager({ world: (n, req) => world.answer(req, { settings }) })`。

**测试。** `test/world.js`(rt.js,5 项):文本、JSON、`~/`、回答深冻结;不存在答 null 与六种拒绝;读设置的整条、一项、
不在;设置改了只重载回答变了的组件;没有 settings 服务即拒绝。`test/world.mjs`(真实的 Cordis 加 dsh 的世界,3 项):
脱敏的回答;读文件的 null 与拒绝(FAILED,种类 external);`observe` 的那几项见 10.58。

### 10.58 持续的外部读取 observe(2026-12-22)

10.10 记下的缺口:dsh-windows-mcp 按 agent 限制工具,deny 集合随工具表、授权与展开变,`put` 只是一次静态的数据,所以限制只能
包成资源。语言缺的是"随外部状态变化的贡献"。这里的做法是不给 put 加新语义,而让读取持续:

```
(x <- observe e)
```

与 `(x <- ext e)` 相同,是一次外部读取,回答只能交给对象语言的组合子;另外让世界在回答可能变了时通知运行时,运行时随即对这个
组件 `reconfigure`(10.35):重新问,回答变了才重载,没变什么也不做。重载之后程序按新回答再走一遍,它的 put 随之换成新的,
撤销照旧按 LIFO。所以贡献随外部状态变化,而每一次变化都是演算里已有的东西:换了一个世界(外部输入),接着 `Reconfigure.v`
的那一步重载。同一个世界下的执行照旧合流;两次变化之间的终态由那时的世界决定。

**世界的接口。** 世界(`world(组件, 请求, ctx?)`)可以带 `world.watch(组件, 请求, notify, ctx?)`:`observe` 的请求第一次问时
运行时调用它订阅,回答可能变了时世界调 `notify()`,交回取消订阅的函数。回答被忘掉(`forgetWorld`,包括 reconfigure 里的
那一次)即取消,重载时重新订阅。世界没有 `watch`,或者 `watch` 对这个请求交回 `undefined`,`observe` 就与 `ext` 相同。
rt.js 里通知同步地 reconfigure(记进 `Manager.observed`),之后照常 settle;适配层把同一轮事件循环里的通知并成一次,在下一轮
reconfigure:世界常在宿主的登记调用里同步通知,那时再读宿主的表可能撞上重入。适配层里订阅挂在提问的 fiber 上,提问的 fiber
换了(重载、换实例)就换新的 ctx 重新订阅。

**dsh 的世界。** 新请求 `{ kind: "tools", prefix? }`:当前登记的工具名(`tools.getAll()` 的 name,去重排序),给了 `prefix`
只要以它开头的;`tools/change` 时通知。读设置(10.57)在 `loader/config-update` 与任一 fiber 的状态变化(被改的条目重启之后
`describe` 才读得到新值)时通知。通知只是"可能变了",回答没变不重载,所以自己的重载引起的状态变化不会循环。

**限度。** 回答若含自己的贡献,每次重载都会改变回答,永不停:往 `tools` 登记工具的插件 `observe` 整张工具表就是这样。
示例 `lister` 用 `prefix` 把自己排除在外。运行时与分析器都不查这一点:回答由宿主的世界算,语言看不到它与端口的关系。要查,
得在宿主表里声明"这种请求反映哪个端口",分析器再对 observe 了它又 put 到那个端口的插件报注意,没有做。
wmcp 的门当时还没有改写成 observe:deny 集合由授权与展开(原插件模块顶层的状态)和工具表一起算,算法在载荷里。
10.61 已改:资源模块当来源,集合在载荷里算,限制由程序 put。observe 给出的是"读到的外部状态一变就重载"这一半;
另一半(在程序里由外部状态算出贡献)仍受"对象语言只有组合子"的限制。

**前端。** Racket 的 `(x <- observe e)`,OCaml 签名里的 `observe`;AST 的头是 `observe`(其余同 `ext`),JS 是
`yield I.observe(e)`,分析里与 `ext` 相同(回答取符号值,另加拒绝即失败的路径)。`reach.mjs`、`cert.mjs`(计入外部读取,
定理照旧是 Async.v,变化之后的重载是 Reconfigure.v)、`upgrade.mjs` 与 source map 的测试把它当 `ext`。示例多一个插件
`lister`,两版输出逐字相同。

**测试。** `test/world.js`(rt.js):生成的 lister 在带 `watch` 的世界里,回答变了即重载、前缀之外的变化不重载、旧订阅随
回答被忘掉而取消;`ext` 读同一个请求不订阅;世界没有 `watch` 时 `observe` 与 `ext` 相同。`test/world.mjs`(真实的 Cordis 加
dsh 的世界):`observe` 读设置在 `loader/config-update` 之后回答变了的重载、只改了密钥的不动、`ext` 读的不重载;生成的 lister
随 `tools/change` 重载。

### 10.59 挂进作用域实例的上下文 mount(2026-12-22)

10.27、10.34 记下的缺口:dsh-ops 用 `agent.ctx.plugin` 把子插件挂进每个 agent 的上下文,子插件 `inject(['tools'])` 拿到的是
那个 agent 自己的工具表,登记的工具只有这个 agent 看得到。`each` 已经给出"每个 agent 一个成员",缺的是"成员起的子插件跑在
agent 的上下文里"。

```
(each agent (a)
  (mount edsl-dsh-agent-tool))
```

**语义。** `(mount p)` 在演算里就是 `spawn p`:子 fiber 的程序、依赖、秩、撤销都一样,生命挂在父 fiber 的撤销栈上(父 fiber
卸载时子 fiber 先于更早的效应撤销)。差别只在依赖从哪里解析:挂进去的子插件是作用域实例上下文里的插件,不继承父 fiber 的
选择,像根 fiber 一样自己选;祖先私有地提供的键也不在那个上下文里。宿主据此把它经端口登记的东西落到实例自己的服务上
(dsh 的 agent 上下文里 `tools` 是 agent 那一层)。只能写在带作用域的子 fiber 里(`each` 的成员与 `on … #:scope` 的反应),
而且那个作用域要能挂子插件:端口表里作用域标 `"mount": true`,dsh 只有 `agent` 标了。

**前端。** Racket 的 `(mount p)`:不在 `each` 或 `on #:scope` 的体里、或所在作用域没标 mount,展开期报错
(`bad/mount-outside.rkt`)。OCaml 签名里 `mount : 's here -> 's Scope.mount -> plugin -> prog -> prog`:要反应或成员给的
见证 `'s here`(`bad/mount_outside.ml`),再要只有标了 mount 的作用域给得出的 `'s Scope.mount`(`Dsh.agent_mount`;
`Scope.mount` 对没标的作用域抛 `Invalid_argument`,在生成时)。AST 的头是 `mount`(其余同 `spawn`),JS 是
`yield I.mount(p)`。分析里秩与报告行的 `spawn=` 把 mount 边与 spawn 边一样算;链接期 kSub(父插件要声明子插件依赖的导出名)
不经 mount 边,私有依赖经 mount 边到达的算没有祖先(`bad/mount-local.rkt`)。checker/link 读 `.ast` 时把 mount 当 spawn 边
(SpawnClosed 与秩);`reach.mjs`、`cert.mjs`、`upgrade.mjs` 也把它当 spawn。示例多两个插件:`edsl-dsh-agent-tool`(往 tools
登记一个工具)与 `edsl-dsh-mount`(每个 agent 挂一个它),两版输出逐字相同。

**运行时。** rt.js 没有宿主的上下文:`I.mount` 是带标记的 spawn,只查位置(不在带作用域的子 fiber 里即失败
`mount outside a scoped child`),子 fiber 记为 `mounted`,按根 fiber 的方式解析依赖。适配层(cordis.js)取所在作用域实例
的上下文(作用域描述的 `ctxOf`),在它上面 `plugin`;撤销栈上记的处置在子插件已随实例的上下文结束时什么也不做。键作用域
(不是宿主的作用域)没有上下文,mount 在那里是失败。

**测试。** `test/mount.js`(rt.js):父 fiber 不声明 tools 时 spawn 的子 fiber 卡住(kSub)、mount 的照常加载,实例与插件
结束即撤下;不在带作用域的子 fiber 里(启动程序、普通反应)mount 是失败。`test/mount.mjs`(真实的 Cordis,agent 桩的上下文
`isolate('tools')`,各有自己的工具表):生成的 `edsl-dsh-mount` 让先建与后建的 agent 各在自己的表上拿到工具,全局的表不动;
agent 结束只撤它那份,插件结束全撤;停用再启用不重复;同样的成员写 spawn,工具落到全局的表上;不在作用域里与键作用域里
mount 失败,什么也不登记。

**限度。** 私有依赖经 mount 到达时报的是通用的"不是每条路径上都有祖先"。

**dsh-ops 的改写不改用 mount(2026-12-23 决定)。** 改写复用原插件(dsh-ops 0.5.5)按 agent 的那层代码,而那层代码自己在
宿主给的 agent 对象上建子 fiber:`publication/native.js`、`publication/ptc.js`、`discovery/controller.js`、
`integration/diagnostics.js`、`session-shells.js` 五处 `agent.ctx.plugin({ inject: ['tools'], apply(scoped) { entry.ctx = scoped } })`,
之后经 `entry.ctx` 登记工具。agent 对象直接来自宿主,引擎看不到这次调用,没法把它转到程序 mount 的子插件上。要转,只能交给
原插件包装过的 agent,让 `ctx.plugin` 通到程序;但原插件处处拿 agent 与宿主交来的 agent 比同一性(工具调用的 `exec.agent`、
`when` 的 `activation.agent`、提示段的 `context.scope`、传给 `tools.executable` 的 agent;按这四种写法搜,
`lib/` 下 23 个文件里 78 行),每一处都得在包装与真实之间翻译,还要重跑真实宿主上的对照。即使做了也覆盖不全:原插件还直接用 `agent.ctx.effect`、
`agent.ctx.on('agent/pre-step')`、`agent.ctx.tools.restrict`,不经子 fiber。而"哪些 agent 挂、何时挂"已经在程序里
(10.49 的 `cover` 资源驱动原插件的 reconcile),剩下的只是子 fiber 由谁建。所以不做:mount 留给不复用原插件按 agent
那层代码的改写(新写的插件,或把那层也改写掉的版本)。

### 10.60 客户端原语:节点、全局监听、DOM 监视器(2026-12-22)

PRIMITIVES.md 的审计在客户端列了三类没有逆、或者有逆也没人调的东西:DOM 节点(deep-view、qqbot 的 `<style>`、genui 的
`<script>`)、全局监听(prime-memory 的 `window.addEventListener`)、DOM 监视器(archive-manager、skills-manager 监视
`document.body`)。服务端的同类东西早已是原语(计时器、监视器),客户端缺的是同样的三项:

```
(n <- resource dom-node "#toolbar" "span" (record [attrs (record [class "edsl-badge"])] [text "-"]))
(resource dom-listen "window" "keydown" (js "payload/dom.js" "key" n))
(resource dom-watch "#log" (js "payload/dom.js" "count" n) (record [childList #t] [subtree #t]))
```

**语义。** 与别的原语一样是演算的外部资源(`errors/Resource.v`):获取成功即撤销栈上一项,释放由运行时给出;获取被拒即加载
失败,先拿到的按 LIFO 撤掉。`dom-node` 建元素挂到选择器找到的元素末尾,释放即摘下;`dom-listen` 只收 `window` 与
`document` 两个目标(元素上的监听由载荷经节点句柄挂,随节点摘下而去,不需要单独的逆);`dom-watch` 是 MutationObserver,
释放即断开。监听器与监视器释放时先作废再摘,宿主已排进队列的回调不再交给处理器(与计时器相同)。页面不满足(没有 document、
选择器找不到元素)是获取被拒。`attrs` 不收 `on*`:行内处理器是一段不经载荷的脚本,行为一律经载荷挂在句柄上。

**实现。** 三个原语在 `runtime/dom.js`,不依赖 Node,只在获取时读 `globalThis.document`、`window`、`MutationObserver`;
rt.js 的 `prims` 指向它们,所以 Manager 与适配层不用改。前端:Racket 的原语表多三行,字面量参数在展开期查(选择器、事件名
非空,标签是元素名,`dom-listen` 的目标,选项字段与类型,`on*` 属性;`bad/prim-dom-attr.rkt`、`prim-dom-target.rkt`、
`prim-dom-watch.rkt`);OCaml 签名多 `dom_node`、`dom_listen`、`dom_watch`。AST 是 `(resource dom-node …)`,JS 是
`prim("dom-node")`。示例多一个插件 `badge`,两版输出逐字相同。

**测试。** `test/dom.js`(rt.js,两版示例各跑一遍,假 DOM):badge 挂上徽标、keydown 显示按键、`#log` 子树里的新节点计数;
卸载全撤,之后的事件什么也不做,没有持有的资源;没有 `#log` 时加载失败,已挂的徽标与监听器也撤掉;运行时的参数检查。
`test/dom.mjs`(真实的 Cordis):装上与卸载、页面不满足时 fiber 失败且不留东西。

**限度。** 这是"客户端 EDSL"的最小一份:原语与检查有了,生成的模块还从 `rt.js` 取运行时,而 rt.js 顶层要 `fs`、`net`、
`child_process`,不能直接打包进浏览器;要在真实页面上跑,得把 Manager 与适配层里与 Node 无关的部分拆出来,再定客户端插件
怎么拿到宿主的端口(dsh 客户端的 `commandUi`、`sidebarRight` 之类)。lint 的客户端角色也没有做(lint 是别人的路线)。
`customElements.define` 没有逆(PRIMITIVES.md),不做成原语。

### 10.61 资源作来源;wmcp 的门改用 observe(2026-12-23)

10.58 留下的:wmcp 的门没法改写成 `observe`。deny 集合由原插件模块顶层的状态(各会话的授权、展开过的工具)与工具表一起算,
算法在载荷里,对象语言只有组合子,拿到工具名列表也变不成 deny 集合。改写原先把整个门包成资源:获取时在宿主 agent 上调用原插件
的 `agent/created` 监听器,由原插件自己 `restrict`,之后的重算(`tools/change`、`agent/pre-step`、开关、展开工具)也都是原插件
直接改宿主 agent 的工具表。限制是载荷的效应,撤销靠原插件的 `agent/disposed` 写对(5.2 的载荷义务)。

**做法:让资源模块当外部读取的来源。** 计算留在载荷,效应搬回程序:

```
(on "agent/created" (ev) #:scope agent (field ev agent)
  (g <- resource "dsh/wmcp/agent.cjs" e (field ev agent))
  (d <- observe (record [kind "source"] [of g]))
  (when (field d any)
    (put restrict (record [deny (field d deny)]))))
```

- **语义。** 请求 `{ kind: "source", of: 句柄, key? }` 由句柄背后的资源模块作答:模块除了 `acquire`、`release`,再给
  `read(资源, key)`(交回数据)与可选的 `watch(资源, key, notify)`(交回取消订阅)。资源模块的状态对演算是外部世界的一部分,
  与宿主的工具表同类,所以这仍是 10.20 的外部读取:回答按(组件,请求)记住,`observe` 在通知后 reconfigure,回答变了才重载
  (`Reconfigure.v`)。句柄没有内容,请求里的句柄换成运行时按获取次序发的号(`<source#号>`)再进规范序列化,两次获取是两个
  来源。资源释放即不再作答,作为来源时的订阅随之取消;reconfigure 不再重问已释放的来源(那次获取已经撤销)。不是资源句柄、
  原语、没有 `read` 的模块都是程序错误。
- **wmcp。** 门资源给原插件一个 agent 的**替身**:同一个宿主 agent 始终是同一个替身(原插件的 `WeakMap`、`Set` 照旧可用),
  替身的工具表把 `restrict` 记下来而不落到宿主。原插件只经三处拿到 agent,都换成替身:root 上监听器的载荷、工具与调度守卫的
  `exec.agent`、`agents` 服务的 `list()`(10.59 说 dsh-ops 有 78 行,这里只有这三处,所以能做)。`read` 交回
  `{ any, deny }`(deny 排好序),`watch` 在原插件改了记下的集合时通知(原插件撤旧、登新在同一次调用里,通知并到微任务末尾)。
  程序 `put restrict`,撤销由运行时给出;原插件碰不到宿主 agent 的工具表。冻结的对象上 Proxy 不能改写属性,替身退成以原对象
  为原型的对象。
- **重载的粒度。** reconfigure 按组件,反应子 fiber 的组件是 `edsl-wmcp/on:agent/created`,所有 agent 的门同属一个组件:一个
  agent 的集合变了,所有 agent 的门重新获取(原插件的 `agent/disposed` 再 `agent/created`),各自的限制撤下再登记。终态正确,
  代价是 O(agent 数) 次重挂。要按成员重载,reconfigure 得按 fiber 记回答,没有做。
- **义务。** 原来是"原插件的 `agent/disposed` 撤掉 `agent/created` 挂的限制"(释放是获取的逆,纯义务);现在限制是程序的贡献,
  剩下的是 `read` 无外部效应、`watch` 在集合变了时通知。通知漏了只是限制旧一些,不会留下撤不掉的东西。

**实现。** `rt.js`:`handle` 记下模块与号;`sourceReq` 在请求进规范序列化之前把句柄换成号并查形状;`withSources(world)` 包一层
世界,来源请求由模块作答,其余交给原来的世界;`release` 取消订阅。`Manager` 的 `world` 是访问器,设置时包上。适配层
(`cordis.js`)同样包,`rerun` 跳过已释放的来源。前端不用改:请求就是一个含句柄的记录,两版生成的 AST、分析与 JS 逐字相同。

**测试。** `test/world.js`(rt.js)多三项:来源的回答由 `read` 给出,两次获取不撞;资源通知后重新问、变了重载(重新获取资源)、
旧订阅随释放取消;普通值、原语、没有 `read` 的模块都是程序错误。`test/wmcp.mjs`(真实的 Cordis)多一项:登记一个桥接工具并发
`tools/change`,原插件在替身上重算,程序经 `observe` 读到新集合,a1 上换成一份新的限制(始终只有一份);同一个集合再通知一次不重载;
撤掉工具回到原样。原有的七项照旧通过,其中"插件卸载时 agent 上的限制撤销"现在由撤销栈给出。升级检查器把 `edsl-wmcp` 报为要重启
(反应体变了)。

**在真实宿主上重跑**(`checker/real/run.sh edsl-wmcp scenarios/edsl-wmcp.json`,dsh 0.2.2-rc.5):与 10.10 表里"改写"一列逐行相同:
装上时 a1 看不见展开工具;停用后路由与工具都撤、驱动占住同名工具时 a1 中看得见(限制随撤销栈撤下);再启用 6 条新路由;
a2 出现即受限;webServer 重启后路由重新登记、a2 仍受限;最后停用不剩路由。场景里没有改变 deny 集合的步骤(要真实的
MCP 桥登记 `mcp__windows__*` 工具,WSL 上没有),这一条只在 `test/wmcp.mjs` 上查。

**没做的。** 按成员重载见上。
