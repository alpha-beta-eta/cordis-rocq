# 插件 EDSL 原型

设计见 [EDSL.md](EDSL.md)。同一个 tagless final 签名的两个实现,对同一组示例插件
生成逐字相同的 AST、JS 与分析报告。

用这门语言写插件:入门看 [TUTORIAL.md](TUTORIAL.md)(例子在 `tutorial/`,`check.sh` 每次都跑),逐条的规则看 [REFERENCE.md](REFERENCE.md)。形式背后的原则与可以收拢的地方看 [PRINCIPLES.md](PRINCIPLES.md)。

## 两条线

生成的插件经适配层 `runtime/cordis.js` 放到真实的 Cordis 上。适配层先认所用的 Cordis(版本表 `runtime/cordis-versions.js`,
包名 @ 版本号与 Fiber 原型的代际都要对上,edsl/FREER.md 第 28 节),再按代际走两条线之一(edsl/FREER.md 33.1)。两条线语言相同,
前端不分线;freer 程序(头部声明 `#:freer` 或 `#:rewind`,才能写 `try`、`par`、`(read k #:wait)`)只在 fork 线上跑,通用线装插件时拒绝(edsl/FREER.md 第 34 节)。

| | 通用线:现有的 Cordis 与 dsh | fork 线:私有 fork |
|---|---|---|
| Cordis | ① dsh 带的 `@deepseek-ai/cordis@4.2.1`(代际 `dsh-4.2`):deepseek-harness `9e7a095`(dsh 0.3.0-rc.4)的 `vendor/cordis`,Core 是上游 `v4.0.0-rc.12` 加 dsh 的补丁;dsh 0.4 带的 `@deepseek-ai/cordis@4.3.0`(代际 `dsh-4.3`):`a27af8b`(dsh 0.4.0-rc.1)的 `vendor/cordis`,同一个内核(edsl/FREER.md 第 38 节)<br>② 上游 `cordis@4.0.0-rc.16`(代际 `upstream-rc16`):cordiverse/cordis `8dece7f` | ① fork 的核心 `cordis@4.0.0-rc.16+fork.13`(代际 `fork-rc16`):alpha-beta-eta/cordis(私有)`main` 上 `0abf12c` 起是 `.13`,兼容包锚定的核心就是 `0abf12c`;`check.sh` 用 `main` 的检出(之后到 `94533a1` 只改了文档与 `@cordisjs/contrib`),连同同一仓库的 `@cordisjs/freer` 0.1.0<br>② 基于 fork 的 dsh:兼容包 `@deepseek-ai/cordis@4.2.1+fork.14`(代际 `dsh-on-fork`):私有仓库 alpha-beta-eta/deepseek-harness 的 `main`(本地分支 `fork-core`;`d5727b7` 起是 `.14`)的 `vendor/cordis/fork/`,把 4.2 的那一面补在 fork 的核心上,dsh 不改源码(edsl/FREER.md 第 37 节) |
| 语义由谁实现 | 适配层自己:撤销栈、失败按视图记录、可选依赖的外壳、Active 时的外部失败,有几处碰 Cordis 的内部(`K()` 的 `DSH_KERNEL`、`RC16_KERNEL`,edsl/FREER.md 第 29 节) | fork 的核心与 `@cordisjs/freer`;适配层只做翻译、只用公开接口(`FORK_KERNEL`、`DSH_ON_FORK_KERNEL`,插件经 `nativeFreer` 交给 freer 包,edsl/FREER.md 33.3) |
| 参照 | rt.js 与演算 | 演算;rt.js 是另一份实现,两线之间允许的差别登记在 edsl/FREER.md 33.5 |
| `check.sh` | ① "真实的 Cordis"一段与各改写的一段,4.3.0 另有"dsh 0.4 带的 4.3.0"与"dsh 0.4 上的宿主改写测试"两段,difftest 的 dsh043<br>② "同一组适配层测试在 rc.16 一代上"的上游一节,difftest 的 rc16 | ① 同一段的 fork 一节、`test/fork.mjs`、"fork 线上的 dsh 宿主剖面"一段(宿主剖面 `runtime/dsh-fork.js`),difftest 的 fork<br>② "兼容包"一段(适配层测试,edsl/FREER.md 37.7);改写的插件只在真实宿主上对照 |
| 真实宿主(`checker/real/`,WSL) | ① dsh 0.3.0-rc.4:`DSH_HOST=dsh-host-03`,见下 | ② 换上兼容包的同一份 dsh:`DSH_HOST=dsh-host-fork` |

dsh 的 Cordis 与上游 Cordis 不是同一代,不要混为一谈:状态一个是数一个是字符串,epoch 一个是字符串一个是数,失败一个记在
`_error` 一个记在 `_failure`,新 fiber 的事件一个是 `internal/plugin` 一个是 `internal/fiber`,提交配置一个靠宿主上下文的
`internal/commit` 一个靠 fiber 选项 `commit`(edsl/FREER.md 28、29.4)。版本表里另有上游 rc.14(`1d10b98`)、rc.15(`2d9c081`)、
fork 的 `.6`–`.12` 与兼容包 `4.2.1+fork.9`–`.13`,都认得,但适配层不支持,拒绝时写明原因。截至 2026-12-29 表里共 19 个版本,适配层支持其中 5 个,
就是上表"Cordis"一行的五个。
不在表里的版本(例如 dsh 0.2.2-rc.5 带的 `@deepseek-ai/cordis@4.1.0`)一律拒绝。

**锚点与之后的上游。** 上面的锚点是有意固定的,不跟着走。dsh 的 `9e7a095` 是主干上合并 0.3.0-rc.4 发布的提交(根 `package.json`
是 `0.3.0-rc.4`;标签 `dsh-v0.3.0-rc.4` 是 `22a53e1`,两者的 `vendor/cordis` 相同)。0.4 的锚点是标签 `dsh-v0.4.0-rc.1`
(`a27af8b`,2026-12-26);新旧两版并存,默认测的仍是 4.2.1。上游 `8dece7f` 之后到 `eb6d328`(2026-12-27 取)
有 5 个提交,其中改 `packages/core` 的是 `78f7e37`(#444)与 `dec9e9f`(#484),版本号仍是 `4.0.0-rc.16`;`check.sh` 用的是导出的
`8dece7f`,不是会被拉动的检出(edsl/FREER.md 28.4)。

哪些文件属于哪条线:

- **两条线共用,与 Cordis 无关**:前端 `racket/`、`ocaml/` 与端口表 `hosts/`;演算语义的 JS 运行时 `runtime/rt.js`(通用线的参照;fork 线以演算为参照,rt.js 是对拍的另一方)及它用的 `layers.js`、`lab.js`、
  `world.js`、`dom.js`、`gate.js`、`gate-worker.js`、`roles.js`、`compartment.js`、`worker-children.js`;静态工具 `lint.js`、`cert.mjs`、
  `reach.mjs`、`upgrade.mjs`;`payload/`;rt.js 上的测试(`test/*.js`)与静态工具的测试;教程的 `tutorial/run.js`。
- **两条线共用,按代际分支**:`runtime/cordis.js`(内核与 `build` 按代际选)、`runtime/cordis-versions.js`、`register.mjs`、dsh 端口
  `runtime/dsh.js`、改写的包 `dsh/*/`(走哪条线由宿主进程里的 Cordis 决定)、测试共用的 `test/gen.mjs`、经 `register.mjs` 在真实 Cordis 上跑的
  `test/*.mjs` 与 `tutorial/cordis.mjs`(每个跑在哪几份 Cordis 上,见"真实 Cordis 上的测试跑在哪几份上")。
- **只属 fork 线**:`runtime/dsh-fork.js`(裸 fork 核心上的 dsh 宿主剖面;兼容包上不用它,其中的 `plugEntry` 测试在上游 rc.16 上也借用)、
  `test/dsh-profile.mjs`、`test/fork.mjs`;`test/freer.mjs`、`test/freer-diff.mjs`、`test/onebot-rw.mjs` 在通用线上只检查拒绝。
  freer 程序的示例 `racket/rewind.rkt`、`racket/catch.rkt`(与 OCaml 的 `rewind_plugins.ml`、`catch_plugins.ml`)在 rt.js 与 fork 线上跑。
- **只属通用线**:没有单独的文件;是 `runtime/cordis.js` 里的 `makeApply`、`makeShell` 与 `DSH_KERNEL`、`RC16_KERNEL`。

## 文件

| 目录 | 内容 |
|---|---|
| `racket/` | `lang.rkt`(模块语言,展开期检查键与宿主端口)、`gentime.rkt`(生成时的抽象:模板、字面量表、for-literal 与 case-literal)、`sym.rkt`(签名与三个解释)、`gen.rkt`(写出 `.ast`、`.analysis`、`.js`、`.js.map`、`.report`)、`explain.rkt`(把分析报告写成作者的话,带插件的位置)、`examples.rkt`、`dsh.rkt`(用 dsh 端口写的演示插件与 whale)、`layers.rkt`(分层的示例,宿主 lab)、`guards.rkt`(带谓词的贡献与经过否定的环)、`rewind.rkt`(局部回卷,edsl/FREER.md 21)、`catch.rkt`(局部 catch、有界循环、par、await,22–26)、`tmpl/`(生成时的抽象:`with.rkt` 用模板写,`hand.rkt` 是手写的展开,输出要逐字相同)、`bad/`(反例) |
| `ocaml/` | `sym.ml`(签名,键带多态变体幻影类型,端口带能力)、`interp.ml`(三个解释)、`blocks.ml`(依赖块 `part` 与调用期读取 `read_late` 的展开,PARTS.md 2.7;例子 `part_plugins.ml`)、`examples.ml`(functor)、`dsh.ml`(dsh 端口与形状构造子)、`dsh_plugins.ml`(同 `dsh.rkt`)、`lab.ml` 与 `layer_plugins.ml`(同 `layers.rkt`)、`guards.ml`(同 `guards.rkt`)、`rewind_plugins.ml`、`catch_plugins.ml`(同 `rewind.rkt`、`catch.rkt`)、`keys.ml`(键)、`gen.ml`(写出 `.ast`、`.analysis`、`.js`)、`bad/`、`negative.ml` 与 `check-bad.sh`(反例) |
| `hosts/dsh.json` | dsh 端口表:服务名、能否 read、put 值的形状;前端与 `runtime/dsh.js` 共用(见 edsl/PROTOTYPE.md 10.8) |
| `runtime/rt.js` | 演算语义的 JS 运行时:键卫生(默认;`keys: "core"` 给对拍用)、LIFO 撤销、按令牌撤回、生成器逐步执行、可选依赖、资源与原语(计时器、子进程、调用期作用域、服务器与连接、文件监视器、Worker;异步获取:在途的获取先落地再卸载)、贡献键(标记、私有名与公开名、resolve 与 chain)、外部读取(世界按组件与请求记住回答)与失败的种类、失败按视图记录、restart |
| `runtime/cordis.js` | 适配层:把生成的插件变成真实 Cordis 的插件(见 edsl/PROTOTYPE.md 10.5);按代际分内核(edsl/FREER.md 第 29 节),fork 线的 `nativeFreer` 把插件交给 fork 的 `@cordisjs/freer`(33.3)。身份来自 `useCordis`、`register.mjs` 或宿主进程(`hostCordis`,28.2),都经 `cordis-versions.js` 的 `identify` |
| `runtime/cordis-versions.js` | 认得的 Cordis:版本表 `VERSIONS`(包名 @ 版本号 -> 代际、来源、适配层支不支持、不支持的原因)与代际的探针 `GENERATIONS`(edsl/FREER.md 28.1) |
| `register.mjs` | 加载钩子:在 `checker/register.mjs`(把 `cordis` 与 `@deepseek-ai/cordis` 映射到 dsh 带的那份或 `CORDIS_ENTRY` 指的源码)之上记下所用 Cordis 的身份;dsh 带的那份的 `package.json` 按 `checker/.vendor/SOURCE` 的提交从 dsh 仓库取(edsl/FREER.md 28.2) |
| `runtime/dsh-fork.js` | fork 线上裸 fork 核心的 dsh 宿主剖面(edsl/FREER.md 33.8):补 dsh 插件依赖的 `ctx.logger`、打开耐心调度,`plugEntry` 照 dsh 的 loader 提交条目配置(volatile 字段就地);兼容包上不用 |
| `runtime/layers.js` | 分层的所有者(docs/extensions/LAYERS.md):层目标由宿主声明(`defineTargets`),put 往目标加一层,实际值从存活的层推导(值层取最高优先级、冲突用 base;包装层经蹦床按链调用),漂移检查;rt.js 与适配层共用 |
| `runtime/testkit.js`、`test/testkit.mjs` | 给作者的测试工具(REFERENCE.md 9.5):真实 Cordis 上只有桩服务的宿主与通用的生命周期检查;测试是一组手写的坏插件,要一个个查出来 |
| `pack.mjs`、`template/`、`test/pack.mjs` | 把一个插件打成自带运行时的 npm 包(REFERENCE.md 1.4);`template/` 是仓库外项目的起点;测试把它复制出去打包、在包上跑它自己的测试,另有该拒绝的各项 |
| `racket/lang/reader.rkt` | `#lang cordis-edsl`,仓库外的插件模块用 |
| `runtime/world.js` | 外部世界里读文件与读设置的作答(edsl/PROTOTYPE.md 10.57),dsh 的世界与测试共用 |
| `runtime/dom.js` | 客户端原语:节点、全局监听器、DOM 监视器(10.60),不依赖 Node |
| `runtime/gate.js`、`runtime/gate-worker.js`、`runtime/roles.js` | 运行时的模块闸门(10.22)与它在 Worker 线程里的预加载;`roles.js` 是 lint 与闸门共用的角色与效应模块表 |
| `runtime/compartment.js` | 闭包载荷在 SES Compartment 里加载(10.24,只在 `EDSL_SES=1` 且已 lockdown 时) |
| `runtime/worker-children.js` | worker 原语开的线程里预加载:线程里起的子进程登记给主线程,释放 worker 时终止(10.56) |
| `cert.mjs`、`reach.mjs`、`upgrade.mjs` | 契约证书(edsl/EDSL.md 第 14、15 节)、波及范围(第 19 节)、升级检查(第 20 节,edsl/PERSIST.md 第 4 节),都读 `.ast` |
| `hosts/lab.json`、`runtime/lab.js` | 测试用的宿主 lab:层目标 `knob`(值层)、`greet`(包装层)、`mix`(组合层)、`dial`(值层,外部写入成为 base)与对象目标 `obj`,落在一个普通对象上 |
| `runtime/dsh.js` | dsh 服务端口:`tools`、`webServer`、`events` 上的 put 落到宿主的登记 API,只读端口交出服务本身(见 edsl/PROTOTYPE.md 10.6) |
| `dsh/whale/` | dsh-whale-widget 0.4.2 的 EDSL 改写:业务逻辑原样取自发布包(`engine.cjs`),生命周期写在 `racket/dsh.rkt`,装的是生成的 `out/racket/dsh.js`(见 edsl/PROTOTYPE.md 10.7);在真实宿主上运行:`checker/real/run.sh edsl-whale scenarios/edsl-whale.json link:<本目录的绝对路径>` |
| `dsh/wmcp/` | dsh-windows-mcp 0.2.11 的 EDSL 改写:业务逻辑原样取自发布包(`engine.cjs`),生命周期写在 `racket/dsh.rkt`(见 edsl/PROTOTYPE.md 10.10);每个 agent 的门是资源也是外部读取的来源,原插件在 agent 的替身上算 deny 集合,程序经 `#:live` 的读读到后自己 `put restrict`(10.61);在真实宿主上运行:`checker/real/run.sh edsl-wmcp scenarios/edsl-wmcp.json link:<本目录的绝对路径>` |
| `dsh/gate/` | 交集生命期的示例:每个 agent 都看不到演示插件的工具(程序在 `racket/dsh.rkt`,见 edsl/PROTOTYPE.md 10.9);在真实宿主上运行:`checker/real/run.sh edsl-gate scenarios/edsl-gate.json link:<demo 的绝对路径> link:<本目录的绝对路径>` |
| `dsh/dns6/`、`dsh/dns4-ow/`、`dsh/dns6-ow/` | 改 dns 解析序的小插件(程序在 `racket/dsh.rkt`):`dns6` 用层目标 `dnsOrder`,两个 `-ow` 是覆盖式写法(`dsh/overwrite-dns.cjs`),只用来在真实宿主上对照(docs/extensions/LAYERS.md stage L4,`checker/real/run-l4.sh`) |
| `dsh/pet/` | dsh-pet 0.4.9 宿主半侧的 EDSL 改写:业务逻辑是原插件随包发布的 TypeScript 源码(`engine.cjs` 按 `src/host/index.ts` 装配),生命周期写在 `racket/dsh.rkt`(见 edsl/PROTOTYPE.md 10.21);在真实宿主上与原插件对照:`checker/real/run-pet.sh` |
| `dsh/context/` | dsh-context 0.87.1 宿主半侧的 EDSL 改写:业务逻辑原样取自发布包(`engine.cjs` 在假 ctx 上跑原插件的 `apply`,每个 inject 回调一个子插件,共 18 个),生命周期写在 `racket/dsh.rkt`,工具归因(猴补丁)不运行(见 edsl/PROTOTYPE.md 10.26);Racket 版的子插件写成插件模板的调用,OCaml 版是函数加数据(edsl/PROTOTYPE.md 10.50) |
| `dsh/ops/` | dsh-ops 0.5.5 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 与 runtime-settings,五个 consumer 各由一个模式包装按自己那一节配置获取(资源 `consumer.cjs`),每个 inject 回调一个部件(回调里再 inject 的是它的子部件),图按平台生成(Linux 11 个部件,Windows 46 个);模式表事件走引擎的总线,元层 `internal/dispatch` 换成公开的 `tools/change`;每个 agent 归哪个模式由外层的 `each agent` 读条目里的预设决定(资源 `cover.cjs` 登记覆盖表,原插件的门照它判断),挂工具的子 fiber 仍是载荷、由回调的资源兜住;模式开关在 Schemastery 的 Config 里标 volatile,改了只重挂那个模式的部件(见 edsl/PROTOTYPE.md 10.27、10.28、10.49、10.53);Racket 版的部件按家族写成插件模板,Windows 的 Bash 一组是顶层的 `for-literal`,OCaml 版是函数加数据(edsl/PROTOTYPE.md 10.50) |
| `dsh/diet/` | dsh-token-diet 0.1.0 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`),载体子 fiber 调原插件记下的 `inject(['connection'])` 回调 (`carrier.cjs`):connection 在场登记 RPC 通道,不在场退到 webServer 路由;资源句柄经私有键 `diet` 交给载体(见 edsl/PROTOTYPE.md 10.38);在真实宿主上与原插件对照:`checker/real/run-diet.sh` |
| `dsh/view/` | deep-view 0.1.2 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `install` 一次 (`root.cjs`),工具与路由各一个子 fiber,子 fiber 读到的服务经 `part.cjs` 交给原插件的闭包;工具定义逐字段取自原插件(见 edsl/PROTOTYPE.md 10.39);在真实宿主上与原插件对照:`checker/real/run-view.sh` |
| `dsh/compare/` | dsh-agent-compare 3.3.0 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的异步 `apply` 一次 (`root.cjs`,比较器归它),调用期读的六个服务是调用期引用 (`#:late`),两个工具各一个依赖块 (`part`),`/ab` 与 `/agent-compare/api` 各一块、经 `sub.cjs` 在自己的视图里重放原插件的 `ctx.inject` 回调;定义逐字段取自原插件(见 edsl/PROTOTYPE.md 10.40);在真实宿主上与原插件对照:`checker/real/run-compare.sh` |
| `dsh/wallpaper/` | dsh-plugin-wallpaper-engine 1.4.3 主行的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件主行的 `apply` 一次 (`root.cjs`),服务 `wallpaperEngineHost` 经 `hostServices` 提供给原插件的八个子包行,五族路由各一个子 fiber,设置路由调用期读的 `loader` 经 `part.cjs` 交给原插件的闭包(见 edsl/PROTOTYPE.md 10.41);在真实宿主上与原插件对照:`checker/real/run-wallpaper.sh` |
| `dsh/skills/` | @michengai/dsh-skills-manager 1.5.0 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`),调用期读的服务是调用期引用 (`#:late`),`ctx.emit` 用外层读到的 `events` 发射器,工具连同守卫、全局 provider、48 条路由各一个依赖块 (`part`),每个 agent 上的 provider 随外层;定义逐字段取自原插件(见 edsl/PROTOTYPE.md 10.42);在真实宿主上与原插件对照:`checker/real/run-skills.sh` |
| `dsh/onebot/` | dsh-onebot-qq 0.11.0 主条目的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次并当场启动它的 effect (OneBot 连接与聊天桥, `root.cjs`),配置是经 `pluginConfig` 读到的条目配置 (用原插件的 Config 解析);调用期的服务是调用期引用 (`#:late`;桥构造时存下的是它们的转发对象);两个监听器由程序登记 (见 edsl/PROTOTYPE.md 10.43);在真实宿主上与原插件对照:`checker/real/run-onebot.sh` |
| `dsh/genui/` | dsh-genui 0.3.4 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次,经它自己的档位端点取出三档提示文本与静态路由 (`root.cjs`);提示段、静态路由、档位端点各一个子 fiber (`payload.cjs`);档位是外层的持久数据 (`#:data`,edsl/EDSL.md 20.6),没选过时按经外部读取 `pluginConfig` 读的条目配置,端点的 POST 经 events 发 `dsh-genui/prompt`,外层的反应 `update-data`,写即重启外层,不要 settings (见 edsl/PROTOTYPE.md 10.45);在真实宿主上与原插件对照:`checker/real/run-genui.sh` |
| `dsh/qqbot/` | @tencent-connect/dsh-qqbot 0.5.5 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`,凭据经外部读取取自配置与环境变量,bot 与富媒体清理归外层资源),userQuestions 交替身、拿到的 `qqRoutedAsk` 作为 `user-questions/request` 的应答者登记 (不改服务),四个根监听器、两个工具、可选服务 (`services.cjs`、`vision.cjs`) 与绑定页路由 (`sub.cjs`) 各一个子 fiber (见 edsl/PROTOTYPE.md 10.47);在真实宿主上与原插件对照:`checker/real/run-qqbot.sh` |
| `dsh/memory/` | dsh-prime-memory 0.26.72 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`,设置经转发者、`internal/service` 与 volatile 监听器记下不登记),设置页策略、llm、webServer、agentDefaultModel 交给子 fiber (`holder.cjs`),agents 也是 (`agents.cjs`,第一次拿到时给已有的 agent 补挂召回上下文),`/memory` 命令与两个会话投影重放 inject 回调 (`part.cjs`),15 个监听器、7 个核心工具与 8 组工具各一个子 fiber,工具组随 volatile 的 `live` 节开关 (`live.cjs`;见 edsl/PROTOTYPE.md 10.48);补丁停用原插件的条目 `dsh-memory`、另起条目 `edsl-memory`,原插件写死的条目 id 由设置转发者换成经 `entryId` 读到的;在真实宿主上与原插件对照:`checker/real/run-memory.sh` |
| `dsh/imagegen/` | dsh-image-gen 0.11.4 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`,配置经 `liveConfig` 在调用期读),六个工具经 `{ name, define }` 各一个子 fiber,五个 `ctx.inject` 回调各一个子 fiber 在自己的视图里重放 (`sub.cjs`,回调里对根 ctx 的 inject 落在这个子 fiber 上);订阅登录起的 OAuth 回调服务器归外层资源,卸载时关掉 (见 edsl/PROTOTYPE.md 10.46);在真实宿主上与原插件对照:`checker/real/run-imagegen.sh` |
| `dsh/testwatch/` | 测试看守:从零写的插件,不是改写(程序在 `racket/testwatch.rkt`,只有 Racket 版);写作中看到的语言问题记在它的 [README](dsh/testwatch/README.md);在真实宿主上运行:`checker/real/run.sh testwatch scenarios/edsl-testwatch.json link:<本目录的绝对路径>` |
| `dsh/demo/` | 用 EDSL 写的演示 dsh 插件(程序在 `racket/dsh.rkt`,装的是生成的 JS);在真实宿主上运行:`checker/real/run.sh edsl-demo scenarios/edsl-demo.json link:<本目录的绝对路径>` |
| `payload/` | 测试用的载荷 |
| `test/run.js` | 在 rt.js 上跑生成的插件:合流、恢复、可选依赖、反应、撤走提供者、资源不泄漏 |
| `test/prim.js`、`test/prim.mjs` | 运行时的原语(计时器)在 rt.js 与真实 Cordis 上,假时钟:按时调用,卸载即停,释放后排队的回调不运行 |
| `test/proc.js`、`test/proc.mjs` | 原语 `process`(长寿子进程)在 rt.js 与真实 Cordis 上,起真实的进程:卸载即终止整棵进程树,自行退出,获取失败,只在 POSIX 上跑 |
| `test/calls.js`、`test/calls.mjs` | 调用期作用域(原语 `calls`)在 rt.js 与真实 Cordis 上,起真实的进程:调用结束即释放,卸载时先作废闭包再终止在途调用,子作用域,只在 POSIX 上跑 |
| `test/net.js`、`test/net.mjs` | 原语 `listen`(HTTP 服务器)与 `connect`(WebSocket)在 rt.js 与真实 Cordis 上,起真实的套接字:端口冲突被拒、释放时销毁连接、异步获取先落地再卸载、connect 的获取超时;`link` 要用 127.0.0.1:18644 |
| `test/watch.js`、`test/watch.mjs` | 原语 `watch`(文件监视器)在 rt.js 与真实 Cordis 上,用真实的文件系统:事件交给处理器,释放即关闭(连操作系统的句柄),排队的事件不交;`watcher` 要用 /tmp/edsl-watch |
| `test/worker.js`、`test/worker.mjs`、`test/workers/` | 原语 `worker`(Worker 线程)在 rt.js 与真实 Cordis 上:terminate 拆掉线程里的句柄,排队的消息不交,线程里的子进程逃得出去(所以 lint 禁止);测试用的线程脚本在 `test/workers/` |
| `test/wsserver.js` | 测试用的最小 WebSocket 服务器,不引外部库 |
| `lint.js` | 载荷 lint(见 edsl/PROTOTYPE.md 10.15):从生成的插件找载荷,闭包载荷守全部纪律,资源模块(逃生口)不查效应,Worker 脚本只查逃出线程的;`node lint.js out/racket/examples.js out/racket/dsh.js` |
| `test/lint.js`、`test/lint/` | lint 的反例(文件头写明角色与期望的规则)与对现有载荷的检查 |
| `test/keys.js`、`test/keys.mjs` | 键卫生在 rt.js 与真实 Cordis 上:私有名按实例区分、私有依赖由祖先满足、导出名按优先级选与并列、子 fiber 继承选择、`keys: "core"`;Cordis 上导出名的选择器(K4)与守卫 |
| `test/contrib.js`、`test/contrib.mjs` | 贡献键在 rt.js 与真实 Cordis 上:公开名按优先级解析、冲突是值、私有名按标记隔离、链的次序、与次序无关、标记不可伪造;真实 Cordis 上另有:贡献在贡献者 Active 时才可见,提交与离开各通知一次(docs/extensions/PUBLISH.md) |
| `test/publish.js` | 贡献在 fiber 是 Active 时才对外可见(docs/extensions/PUBLISH.md),在 rt.js 上(真实 Cordis 上的在 `test/contrib.mjs`):四个例子,读者看得到自己的,随机程序逐步与累加器核对,声明与不声明 rewind 公布的内容相同 |
| `test/ext.js`、`test/ext.mjs` | 外部读取在 rt.js 与真实 Cordis 上:按回答分支、世界是确定的输入(记住回答、forgetWorld)、失败的种类、promise 回答 |
| `test/layers.js`、`test/layers.mjs` | 分层在 rt.js 与真实 Cordis 上(`racket/layers.rkt` 生成的插件):冲突与优先级、链的次序、与次序和调度无关、覆盖式写法的对照、蹦床、漂移、被拒的 put、dsh 的 `dnsOrder`;组合层(docs/extensions/LAYERS.md 2.3):各角色的次序、认领与冲突、层截不住调用;并列报告与 `sig` 检查(2.4);对象目标的原子 put(2.5);外部写入成为 base 的策略(3.1);相对声明 `outside`(2.6) |
| `test/scope.js` | 带作用域的反应(交集生命期)在 rt.js 上:两个方向的撤销与守卫 |
| `test/guards.js` | 分析器报出的经过否定的环与 rt.js 对照:`guards` 这组贡献都无条件在场,报出的名字读出来恰好是 `unstratified`,别的都不是(edsl/PROTOTYPE.md 10.51) |
| `test/each.js` | 按实例集合挂子 fiber(`each`)在 rt.js 上:先装的实例也有成员、成员读实例条目(`I.entry`)按谓词挂、实例数据变了即重载、两个方向的撤销、与次序和调度无关;别处 `entry` 即失败 |
| `test/reach.mjs` | 波及范围的静态诊断(`reach.mjs`,edsl/EDSL.md 第 19 节)在 rt.js 的骨架上对照:每次重启走步的组件都在静态波及集里(L1)、每个 fiber 至多开始一次(L4)、步数不超过粗界(L3) |
| `test/emit.js`、`test/emit.mjs` | 发出事件(`emit`,edsl/EDSL.md 第 18 节)在 rt.js 与真实 Cordis 上:处理器之间的链、只投递给 Active、离开 Active 即作废在途事件(与不作废的对照) |
| `test/testwatch.mjs` | 测试看守在真实的 Cordis 上:监视器与子进程是真的,tools 与 webServer 是测试工具的桩;五份 Cordis 上都跑,打好的包(`TESTWATCH_DIST`)在 dsh 的 Cordis 上再跑一遍 |
| `test/persist.js`、`test/persist.mjs` | 持久数据(`#:data`、`data`、`update-data`,edsl/EDSL.md 第 20 节、edsl/PERSIST.md)在 rt.js 与真实 Cordis 上:写即重启根、校验不过丢掉、写回原值不动、数据随实例(适配层随条目配置)保留、升级的自动迁移 |
| `test/upgrade.mjs` | 升级检查器(`upgrade.mjs`,edsl/EDSL.md 20.3):小表上的各档判定,与 dsh 在 10.53 前后的一次真实升级(`test/fixtures/upgrade/`) |
| `test/patient.js`、`test/patient.mjs` | 耐心调度(edsl/EDSL.md 第 16 节):ReachSpawn 的两个反例与随机组件表上的 L4、Fresh;适配层的闸门 |
| `test/config.js` | 运行期会改的配置在 rt.js 上:`reconfigure` 只重载回答变了的组件与它的子树,回答没变时什么也不动 |
| `test/sourcemap.js` | Racket 前端生成的 source map:每个生成的指令行都指回 EDSL 源码里同类的语句,载荷里抛出的错误的栈指回 `define-plugin` |
| `test/ses/` | SES 试验(`trial.sh`):各测试在 lockdown 之下、闭包载荷在 Compartment 里各跑一遍;`compartment.js` 是 Compartment 的反例与 harden 的检查,`npm.js` 按策略(`npm/policy.json`)加载 dsh-remote 的 npm 依赖 |
| `test/scope.mjs` | 带作用域的反应(同 `test/scope.js`),经适配层在真实 Cordis 上(agent 是桩),含前端生成的 gate |
| `test/each.mjs` | `each` 经适配层在真实 Cordis 上:键作用域与 `test/each.js` 同样的检查且每步终态与 rt.js 相同;宿主作用域(dsh 的 agent,桩)先建的 agent 也有成员、两个方向的撤销、停用再启用、`agents` 晚到;前端生成的 `edsl-dsh-each`;实例条目:宿主作用域的 `{ preset }` 按谓词挂、会话换预设即按新条目重挂、`composedPreset` 优先、`on #:scope` 的子 fiber 也能读、前端生成的 `edsl-dsh-each-preset` |
| `test/config.mjs` | `reconfigure` 经适配层在真实 Cordis 上:与 `test/config.js` 同样的程序,只重载回答变了的组件、别的贡献对象不换、FAILED 的开关按新世界重来、只问给出的组件,终态与 rt.js 相同 |
| `test/wmcp.mjs` | windows-mcp 改写在真实 Cordis 上(宿主服务与 agent 是桩):路由与限制随卸载撤销,元数据与原插件一致,deny 集合变了经 `#:live` 的读换成新的限制 |
| `test/pet.mjs` | pet 改写在真实 Cordis 上(宿主服务是桩):登记与源码相同、卸载无残留(含语音实现与计时器)、再装、撞名回滚、外部读取决定 Helper、可选依赖 |
| `test/context.mjs` | dsh-context 改写在真实 Cordis 上(宿主服务是桩):登记与原插件相同、原插件读的服务都已声明、归因不运行、卸载无残留、再装、撞名只坏那一条路由、可选依赖出现时重载 |
| `test/ops-win.mjs` | dsh-ops 改写的 Windows 图(`out/racket/dsh.win32.js`,原插件换成 `test/fixtures/ops-shape` 的 Windows 形状):46 个部件、嵌套回调都在运行、读到的服务都已声明、服务换实例只重载依赖它的嵌套部件、嵌套部件先于外层清理、关掉 `global.bash` 只撤 Bash 一组再开回来、卸载无残留 |
| `test/ops.mjs` | dsh-ops 改写在真实 Cordis 上(宿主服务是桩,原插件换成同形的 `test/fixtures/ops-shape`,真实插件在真实宿主上对照):登记、读到的服务都已声明、模式表总线、`tools/change` 共享同一个 args 数组、每个 agent 只由它的预设对应的模式挂、换预设即换模式、没有预设登记处时没有预设的 agent 归 standard、agent 子 fiber 随 agent 与卸载撤、服务换实例只重载依赖者、段名被占只坏那个子 fiber、模式开关走 volatile 更新只重挂那个模式的部件(关掉模式、关掉 `hideOfficialTools`、清空配置、关掉 `ptc.dynamicTools`)、卸载无残留、再装 |
| `test/diet.mjs` | token-diet 改写在真实 Cordis 上(宿主服务是桩,通道与路由共用一张 prefix 表):connection 出现与消失只重载载体、通道与守卫共享预算、晚到的 sessionPersistence 让外层重载并扫描、卸载无残留、再装、通道被占只坏载体 |
| `test/view.mjs` | deep-view 改写在真实 Cordis 上(宿主服务是桩):工具定义与原插件逐字段相同、三者共享存储、回答经 sessionController 与 sessions、agents 出现只重载工具、sessionController 消失只撤路由、卸载无残留、工具名被占只坏工具子 fiber |
| `test/compare.mjs` | agent-compare 改写在真实 Cordis 上(宿主服务是桩):工具与命令定义与原插件逐字段相同、三者共享比较器、路由经子 fiber 的 connection 鉴权、sessionController 出现只重载放它的块、tools/commands/webServer 消失各只停对应子 fiber、卸载无残留、工具名被占只坏那个工具(原插件整个 FAILED) |
| `test/wallpaper.mjs` | wallpaper-engine 主行改写在真实 Cordis 上(宿主服务是桩,原插件的子包行 fonts、mascot-avatar、fx 照旧):9 条路由与服务、子包行经服务装上、设置路由调用期读 loader、loader 出现只重载设置路由、webServer 消失只停路由而服务与 fx 不动(原插件主行连同 fx 停下)、/diag 被占只坏诊断一族(原插件吞掉撞名)、卸载无残留;要装好的依赖树,`WE_ORIG` 指向它 |
| `test/skills.mjs` | skills-manager 改写在真实 Cordis 上(宿主服务是桩):登记、工具定义与原插件逐字段相同、建技能后经发射器发 commands/change、守卫经调用期读的 sandboxPolicy 放行且它出现只重载放它的块、agent 来去时 provider 跟着、tools/skills/connection 消失各只停对应子 fiber、卸载无残留、工具名被占只坏工具(原插件整个 FAILED) |
| `test/onebot.mjs` | onebot-qq 改写在真实 Cordis 上 (宿主服务是桩, NapCat 是本地的 WebSocket 服务, 要 `OB_ORIG`):按条目配置连 NapCat、斜杠命令经原插件的桥回复、llm 换实例只重载放它的块且连接不断、llm 消失时命令照常回复、agents 换实例外层重载连接重建、改配置整个重载连到新 NapCat、卸载无残留、原插件在 llm 换实例时断开重连 |
| `test/genui.mjs` | genui 改写在真实 Cordis 上 (宿主服务是桩, settings 像 loader 那样提交 volatile 字段, 原插件在 `PLUGINS_ROOT` 或 `GENUI_ORIG`):段与路由相同、POST 改档位时原插件写给 settings 而改写写进自己的数据 (提交 `edslData`,写即重启外层)、写回原值不动、settings 离开再回来 (C3)、没有 settings 时原插件只在内存里换段而改写照常写数据、配置里已有的档位 (原插件不认)、数据随条目配置走、systemPrompt 换实例只重载提示、段名被占只坏提示子 fiber、卸载无残留、loader 按 Config 简化写回时 `keepData` 留下 `edslData` |
| `test/qqbot.mjs` | qqbot 改写在真实 Cordis 上 (宿主服务是桩, QQ 一侧是回环上的假网关, 原插件连同依赖装在 `~/.cache/cordis-check/qqbot-orig` 或 `QQBOT_ORIG`):工具、路由、监听器相同,QQ 会话的提问经 QQ、别的交给浏览器一侧,重载后原插件的问答通道失效 (改写不),卸载后原插件留下 userQuestions.ask 的补丁,tools 换实例、userQuestions 与 llm/attachments 晚到时原插件少登记 (改写跟着服务),凭据经环境变量,没有凭据时改写的外层失败 |
| `test/memory.mjs` | prime-memory 改写在真实 Cordis 上 (宿主服务是桩, 原插件装在 `~/.cache/cordis-check/pm-orig` 或 `PRIME_MEMORY_ORIG`):工具、路由、命令、投影、监听器、设置页策略相同,tools 与 llm/webServer 重启时原插件的引擎重起 (改写不),llm 与 tools 缺席时原插件起不来 (改写照常),live 节热更新两边增删同样的工具组,已有的 agent 两边都补挂一次召回上下文,关掉捕获/召回两边监听器同数,卸载后两边什么都不留 |
| `test/imagegen.mjs` | image-gen 改写在真实 Cordis 上 (宿主服务是桩, tools 与 systemPrompt 的登记 owned, 原插件在 `PLUGINS_ROOT` 或 `IMAGEGEN_ORIG`):工具定义、路由、上下文与监听器相同、volatile 配置热更新、systemPrompt 换实例时原插件的 credentials 监听器累积 (改写不)、tools 换实例只重载工具、准入检查、卸载后原插件的 OAuth 回调服务器还在听 (改写关掉)、工具名被占只坏那个工具、卸载无残留 |
| `test/whale.mjs` | whale 改写在真实 Cordis 上(宿主服务是桩):撞名回滚、webServer 重启、卸载无残留、dns 解析序恢复 |
| `test/cordis.mjs` | `test/run.js` 的检查经适配层在真实的 Cordis 上跑一遍,外加 LIFO 撤销 |
| `test/versions.mjs` | 版本与代际(edsl/FREER.md 28.4):身份就是 `EXPECT`、只有一条探针成立、支持的能加载、不支持的拒绝、冒名与混用被拒;`check.sh` 在七份 Cordis 上跑(dsh 4.2.1、4.3.0、上游 rc.14、rc.15、rc.16、fork.13、兼容包 4.2.1+fork.14) |
| `test/gen.mjs` | 真实 Cordis 上测试共用的按代际写法:状态名、新 fiber 的事件、失败、条目配置的提交(edsl/FREER.md 29.4);分 `dsh-4.2`、`dsh-4.3`(写法相同)、`upstream-rc16`、`fork-rc16` 与兼容包的 `dsh-on-fork` 五代(兼容包走 fork 线,状态与条目配置的提交照 4.2,edsl/FREER.md 37.7) |
| `test/dsh-profile.mjs` | dsh 宿主测试的第一个 import:在 fork 核心上打开 `runtime/dsh-fork.js` 的剖面,dsh 一代上什么也不做 |
| `test/fork.mjs` | 只属 fork 线:随机 freer 程序一边在 rt.js、一边经 fork 构建好的 `@cordisjs/freer` 在 fork 的核心上跑,逐步比较(edsl/FREER.md 27.3);要求核心是 `cordis@4.0.0-rc.16+fork.13`,构建出的 `lib` 不比源码旧 |
| `test/freer.mjs`、`test/freer-diff.mjs` | freer 程序在 fork 线上的场景,与随机 freer 程序在 fork 线与 rt.js 之间的对拍(edsl/FREER.md 33、34.7);通用线上只检查拒绝 |
| `test/explore.mjs`、`test/settle.mjs` | 确定性调度器穷举异步获取与宿主操作的交错(edsl/FREER.md 36);获取回来以后、提交之前处置也释放(35) |
| `test/crash.js`、`test/crash.mjs` | 资源自己结束即外部失败、connect 的重连、worker 的 limits、裸 TCP(edsl/PROTOTYPE.md 10.56),在 rt.js 与真实 Cordis 上 |
| `test/world.js`、`test/world.mjs` | 读文件与读设置(10.57)、持续的外部读取 `(read (world e) #:live)`(10.58),在 rt.js 与真实 Cordis 上(后者是 dsh 的世界,`runtime/dsh.js` 的 `dshWorld`) |
| `test/dom.js`、`test/dom.mjs` | 客户端原语(10.60)在假 DOM 上,rt.js 与真实 Cordis |
| `test/mount.js`、`test/mount.mjs` | 挂进作用域实例的上下文(10.59):rt.js 上只查位置,真实 Cordis 上工具落在 agent 自己的 `tools` 上 |
| `test/gate.js`、`test/gate.mjs`、`test/gate/` | 运行时的模块闸门(10.22)在 rt.js 与真实 Cordis 上;`test/gate/` 是按角色 require 的载荷 |
| `test/rewind.js`、`test/catch.js`、`test/dryrun.js`、`test/loop.js`、`test/par.js`、`test/await.js` | freer 扩展在 rt.js 上:局部回卷、局部 catch、试运行、有界循环、fiber 内的并发、加载中途等待(edsl/FREER.md 21–26) |
| `test/why.js` | 诊断 why / explain:停着的 fiber 都有原因链,链终止于几种末端(`theories/Structured.v` 的 `blame_chain`) |
| `test/clock.js` | 测试用的假时钟 |
| `test/cert.mjs` | 契约证书(`cert.mjs`)的反例 |
| `test/onebot-rw.mjs` | onebot-qq 主条目的三种写法(现有改写、`#:rewind` 写法、原插件)走同一组场景(edsl/FREER.md 31);`#:rewind` 写法是 freer 程序,通用线上只检查拒绝 |
| `test/fixtures/` | `ops-host.mjs`(dsh-ops 测试共用的桩宿主)、`ops-shape/`(与 dsh-ops 同形的替身)、`upgrade/`(dsh 两个历史版本的 `.ast`) |
| `test/design/` | 还没有做的设计的实验,不进 `check.sh`:`own.js`(子 fiber 自己选导出名、子 fiber 回卷,PARTS.md 第 5 节)、`p7.js`(等待与依赖块的对应,PARTS.md 第 8 节 P-7) |
| `tutorial/` | 教程(TUTORIAL.md)的插件 `tutorial.rkt`、载荷 `payload/`、在 rt.js 上逐节断言的 `run.js`、在真实 Cordis 上的 `cordis.mjs`(`check.sh` 在五份 Cordis 上都跑,见下)、被拒的反例 `bad/` |
| `out/` | 生成结果;`racket/` 下另有 `.js.map` 与 `.report`(OCaml 版的报告由 `explain.rkt` 从 `.analysis` 得出,`check.sh` 比较两者) |

## 真实 Cordis 上的测试跑在哪几份上

不设 `CORDIS_ENTRY` 时,`register.mjs` 选 dsh 带的那份:`checker/setup.sh` 复制到 `checker/.vendor/` 的 dsh `9e7a095` 的 `vendor/cordis`
(`@deepseek-ai/cordis@4.2.1`)。设 `CORDIS_ENTRY` 指向某份 Cordis 的 `src/index.ts` 就换成那一份。`check.sh` 里:

- 适配层测试(`test/cordis.mjs`、`gate`、`scope`、`each`、`config`、`keys`、`contrib`、`ext`、`prim`、`proc`、`calls`、`net`、`watch`、`worker`、
  `crash`、`settle`、`mount`、`dom`、`world`、`layers`、`patient`、`emit`、`persist`、`freer`、`explore`、`freer-diff` 与 `tutorial/cordis.mjs`)
  在五份上各跑一遍:dsh 4.2.1,dsh 4.3.0(`a27af8b`,从 dsh 仓库导出到 `~/.cache/cordis-edsl/dsh-a27af8b`),上游 rc.16(`8dece7f`,从 fork 仓库导出到 `~/.cache/cordis-edsl/upstream-8dece7f`),fork 的工作区
  (rc.16+fork.13),试验台 `dsh-host-fork` 里的兼容包(4.2.1+fork.14)。4.2.1 以外的四份上另用 `KEYS=scoped` 再跑一遍 `freer-diff`(上游与 4.3.0 是通用线,只检查拒绝)。
- 改写的测试(`test/whale.mjs` 到 `test/memory.mjs`、`ops-win`、`onebot-rw`,宿主服务是桩)跑在 dsh 4.2.1、dsh 4.3.0(宿主包取 dsh 0.4 的源码)与 fork 的核心上(后者加
  `runtime/dsh-fork.js` 的剖面),不跑上游 rc.16:它们拿 dsh 的宿主包与原插件对照,宿主是 dsh(edsl/FREER.md 29.6)。原插件不在时跳过。
- `test/versions.mjs` 跑七份:dsh 4.2.1、4.3.0、上游 rc.14、rc.15、rc.16(都取版本表登记的提交,从 fork 仓库导出)、fork.13、兼容包(edsl/FREER.md 28.4)。
- 兼容包 `@deepseek-ai/cordis@4.2.1+fork.14`:`check.sh` 先核对试验台 `dsh-host-fork` 里装的就是 `compat.json` 锚定的构建,再跑上面那组适配层测试(edsl/FREER.md 37.7)。

**真实宿主。** `checker/real/setup.sh` 在 WSL 的 `~/.cache/cordis-check/` 下装了几个 dsh:`dsh-host` 是 0.2.2-rc.5(带
`@deepseek-ai/cordis@4.1.0`,Core 是上游 rc.11),是 `checker/real/run.sh` 的默认;`dsh-host-alpha` 是 0.2.3-alpha.4(带
`4.2.0-alpha.3`);`dsh-host-03` 是 0.3.0-rc.4(带 `4.2.1`,`checker/real/README.md` 说它与 dsh `9e7a095` 里 vendored 的那份逐字节相同)。前两个带的 Cordis 不在版本表里,2026-12-24 起 EDSL 改写在上面导入即被拒
(`Cordis: 不认得 @deepseek-ai/cordis@4.1.0`),所以上表里各条"在真实宿主上运行"的命令都要在前面加 `DSH_HOST=dsh-host-03`;插件声明的
dsh 版本不含 0.3 时再加 `ALLOW_RISK=1`(`checker/real/README.md`"第三个宿主")。fork 线的真实宿主 `dsh-host-fork` 由 deepseek-harness
分支 `fork-core` 的 `vendor/cordis/fork/testbed.sh` 从 `dsh-host-03` 复制,换上兼容包;同样的命令加 `DSH_HOST=dsh-host-fork`。
dsh 0.4.0-rc.1(带 `4.3.0`)是 `dsh-host-040`,由 `setup.sh latest` 装,同样的命令加 `DSH_HOST=dsh-host-040 ALLOW_RISK=1`(edsl/FREER.md 第 38 节)。
edsl/FREER.md 37.3、37.6 的对照是 `dsh-host-03` 与 `dsh-host-fork` 上的 13 个场景脚本、26 个场景。2026-12-24 有版本表以前,真实宿主对照多在 0.2.2-rc.5 上跑(edsl/PROTOTYPE.md 10.55 起也在 0.3.0-rc.4 上跑),
那些记录照当时写,不再改。

## 运行

在 WSL 中运行全部检查(需要 racket、opam 的 OCaml 与 dune、node;载荷 lint 与真实 Cordis 那两步需要 `checker/setup.sh` 准备的 TypeScript 与源码):

```sh
sh check.sh
```

dune 在 `/mnt/d` 上建不了 RPC socket,`check.sh` 把构建目录放到 `/tmp/edsl-ocaml-build`。

两版前端都生成,`.ast`、`.analysis`、`.js`(去掉 source map 那一行)与作者的话逐字比对;rt.js 上的运行时测试(`test/run.js`、`rewind.js` 到 `layers.js`)只在 Racket 版的输出上跑。2026-12-26 以前它们在两版输出上各跑一遍,输出既然逐字相同,第二遍不增加覆盖,12-27 去掉了 22 次重复的运行。
