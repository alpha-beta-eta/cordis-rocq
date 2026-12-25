# 插件 EDSL 原型

设计见 [EDSL.md](EDSL.md)。同一个 tagless final 签名的两个实现,对同一组示例插件
生成逐字相同的 AST、JS 与分析报告。

用这门语言写插件:入门看 [TUTORIAL.md](TUTORIAL.md)(例子在 `tutorial/`,`check.sh` 每次都跑),逐条的规则看 [REFERENCE.md](REFERENCE.md)。

| 目录 | 内容 |
|---|---|
| `racket/` | `lang.rkt`(模块语言,展开期检查键与宿主端口)、`sym.rkt`(签名与三个解释)、`gen.rkt`(写出 `.ast`、`.analysis`、`.js`、`.js.map`、`.report`)、`explain.rkt`(把分析报告写成作者的话,带插件的位置)、`examples.rkt`、`dsh.rkt`(用 dsh 端口写的演示插件与 whale)、`layers.rkt`(分层的示例,宿主 lab)、`guards.rkt`(带谓词的贡献与经过否定的环)、`tmpl/`(生成时的抽象:`with.rkt` 用模板写,`hand.rkt` 是手写的展开,输出要逐字相同)、`bad/`(反例) |
| `ocaml/` | `sym.ml`(签名,键带多态变体幻影类型,端口带能力)、`interp.ml`(三个解释)、`examples.ml`(functor)、`dsh.ml`(dsh 端口与形状构造子)、`dsh_plugins.ml`(同 `dsh.rkt`)、`lab.ml` 与 `layer_plugins.ml`(同 `layers.rkt`)、`guards.ml`(同 `guards.rkt`)、`bad/` 与 `negative.ml`(反例) |
| `hosts/dsh.json` | dsh 端口表:服务名、能否 read、put 值的形状;前端与 `runtime/dsh.js` 共用(见 edsl/PROTOTYPE.md 10.8) |
| `runtime/rt.js` | 演算语义的 JS 运行时:键卫生(默认;`keys: "core"` 给对拍用)、LIFO 撤销、按令牌撤回、生成器逐步执行、可选依赖、资源与原语(计时器、子进程、调用期作用域、服务器与连接、文件监视器、Worker;异步获取:在途的获取先落地再卸载)、贡献键(标记、私有名与公开名、resolve 与 chain)、外部读取(世界按组件与请求记住回答)与失败的种类、失败按视图记录、restart |
| `runtime/cordis.js` | 适配层:把生成的插件变成真实 Cordis 的插件(见 edsl/PROTOTYPE.md 10.5) |
| `runtime/layers.js` | 分层的所有者(docs/extensions/LAYERS.md):层目标由宿主声明(`defineTargets`),put 往目标加一层,实际值从存活的层推导(值层取最高优先级、冲突用 base;包装层经蹦床按链调用),漂移检查;rt.js 与适配层共用 |
| `hosts/lab.json`、`runtime/lab.js` | 测试用的宿主 lab:层目标 `knob`(值层)、`greet`(包装层)、`mix`(组合层)、`dial`(值层,外部写入成为 base)与对象目标 `obj`,落在一个普通对象上 |
| `runtime/dsh.js` | dsh 服务端口:`tools`、`webServer`、`events` 上的 put 落到宿主的登记 API,只读端口交出服务本身(见 edsl/PROTOTYPE.md 10.6) |
| `dsh/whale/` | dsh-whale-widget 0.4.2 的 EDSL 改写:业务逻辑原样取自发布包(`engine.cjs`),生命周期写在 `racket/dsh.rkt`,装的是生成的 `out/racket/dsh.js`(见 edsl/PROTOTYPE.md 10.7);在真实宿主上运行:`checker/real/run.sh edsl-whale scenarios/edsl-whale.json link:<本目录的绝对路径>` |
| `dsh/wmcp/` | dsh-windows-mcp 0.2.11 的 EDSL 改写:业务逻辑原样取自发布包(`engine.cjs`),生命周期写在 `racket/dsh.rkt`(见 edsl/PROTOTYPE.md 10.10);每个 agent 的门是资源也是外部读取的来源,原插件在 agent 的替身上算 deny 集合,程序经 `observe` 读到后自己 `put restrict`(10.61);在真实宿主上运行:`checker/real/run.sh edsl-wmcp scenarios/edsl-wmcp.json link:<本目录的绝对路径>` |
| `dsh/gate/` | 交集生命期的示例:每个 agent 都看不到演示插件的工具(程序在 `racket/dsh.rkt`,见 edsl/PROTOTYPE.md 10.9);在真实宿主上运行:`checker/real/run.sh edsl-gate scenarios/edsl-gate.json link:<demo 的绝对路径> link:<本目录的绝对路径>` |
| `dsh/dns6/`、`dsh/dns4-ow/`、`dsh/dns6-ow/` | 改 dns 解析序的小插件(程序在 `racket/dsh.rkt`):`dns6` 用层目标 `dnsOrder`,两个 `-ow` 是覆盖式写法(`dsh/overwrite-dns.cjs`),只用来在真实宿主上对照(docs/extensions/LAYERS.md stage L4,`checker/real/run-l4.sh`) |
| `dsh/pet/` | dsh-pet 0.4.9 宿主半侧的 EDSL 改写:业务逻辑是原插件随包发布的 TypeScript 源码(`engine.cjs` 按 `src/host/index.ts` 装配),生命周期写在 `racket/dsh.rkt`(见 edsl/PROTOTYPE.md 10.21);在真实宿主上与原插件对照:`checker/real/run-pet.sh` |
| `dsh/context/` | dsh-context 0.87.1 宿主半侧的 EDSL 改写:业务逻辑原样取自发布包(`engine.cjs` 在假 ctx 上跑原插件的 `apply`,每个 inject 回调一个子插件,共 18 个),生命周期写在 `racket/dsh.rkt`,工具归因(猴补丁)不运行(见 edsl/PROTOTYPE.md 10.26);Racket 版的子插件写成插件模板的调用,OCaml 版是函数加数据(edsl/PROTOTYPE.md 10.50) |
| `dsh/ops/` | dsh-ops 0.5.5 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 与 runtime-settings,五个 consumer 各由一个模式包装按自己那一节配置获取(资源 `consumer.cjs`),每个 inject 回调一个部件(回调里再 inject 的是它的子部件),图按平台生成(Linux 11 个部件,Windows 46 个);模式表事件走引擎的总线,元层 `internal/dispatch` 换成公开的 `tools/change`;每个 agent 归哪个模式由外层的 `each agent` 读条目里的预设决定(资源 `cover.cjs` 登记覆盖表,原插件的门照它判断),挂工具的子 fiber 仍是载荷、由回调的资源兜住;模式开关在 Schemastery 的 Config 里标 volatile,改了只重挂那个模式的部件(见 edsl/PROTOTYPE.md 10.27、10.28、10.49、10.53);Racket 版的部件按家族写成插件模板,Windows 的 Bash 一组是顶层的 `for-literal`,OCaml 版是函数加数据(edsl/PROTOTYPE.md 10.50) |
| `dsh/diet/` | dsh-token-diet 0.1.0 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`),载体子 fiber 调原插件记下的 `inject(['connection'])` 回调 (`carrier.cjs`):connection 在场登记 RPC 通道,不在场退到 webServer 路由;资源句柄经私有键 `diet` 交给载体(见 edsl/PROTOTYPE.md 10.38);在真实宿主上与原插件对照:`checker/real/run-diet.sh` |
| `dsh/view/` | deep-view 0.1.2 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `install` 一次 (`root.cjs`),工具与路由各一个子 fiber,子 fiber 读到的服务经 `part.cjs` 交给原插件的闭包;工具定义逐字段取自原插件(见 edsl/PROTOTYPE.md 10.39);在真实宿主上与原插件对照:`checker/real/run-view.sh` |
| `dsh/compare/` | dsh-agent-compare 3.3.0 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的异步 `apply` 一次 (`root.cjs`,比较器归它),调用期读的六个服务经 live 子 fiber 与 `part.cjs` 放进原插件的 ctx,两个工具各一个子 fiber,`/ab` 与 `/agent-compare/api` 各一个子 fiber、经 `sub.cjs` 在自己的视图里重放原插件的 `ctx.inject` 回调;定义逐字段取自原插件(见 edsl/PROTOTYPE.md 10.40);在真实宿主上与原插件对照:`checker/real/run-compare.sh` |
| `dsh/wallpaper/` | dsh-plugin-wallpaper-engine 1.4.3 主行的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件主行的 `apply` 一次 (`root.cjs`),服务 `wallpaperEngineHost` 经 `hostServices` 提供给原插件的八个子包行,五族路由各一个子 fiber,设置路由调用期读的 `loader` 经 `part.cjs` 交给原插件的闭包(见 edsl/PROTOTYPE.md 10.41);在真实宿主上与原插件对照:`checker/real/run-wallpaper.sh` |
| `dsh/skills/` | @michengai/dsh-skills-manager 1.5.0 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`),调用期读的服务与 `events` 的发射器经 live 子 fiber 与 `part.cjs` 交给原插件的闭包 (含 `ctx.emit`),工具连同守卫、全局 provider、48 条路由各一个子 fiber,每个 agent 上的 provider 随外层;定义逐字段取自原插件(见 edsl/PROTOTYPE.md 10.42);在真实宿主上与原插件对照:`checker/real/run-skills.sh` |
| `dsh/onebot/` | dsh-onebot-qq 0.11.0 主条目的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次并当场启动它的 effect (OneBot 连接与聊天桥, `root.cjs`),配置是经 `pluginConfig` 读到的条目配置 (用原插件的 Config 解析);调用期的服务经 live 子 fiber 与 `part.cjs` 交给桥 (桥构造时存下的是转发对象);两个监听器由程序登记 (见 edsl/PROTOTYPE.md 10.43);在真实宿主上与原插件对照:`checker/real/run-onebot.sh` |
| `dsh/genui/` | dsh-genui 0.3.4 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次,经它自己的档位端点取出三档提示文本与静态路由 (`root.cjs`);档位是经外部读取 `pluginConfig` 读的条目配置 (volatile 字段),提示段、静态路由、档位端点各一个子 fiber,端点经可选的 settings 写回 (`part.cjs`、`payload.cjs`,见 edsl/PROTOTYPE.md 10.45);在真实宿主上与原插件对照:`checker/real/run-genui.sh` |
| `dsh/qqbot/` | @tencent-connect/dsh-qqbot 0.5.5 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`,凭据经外部读取取自配置与环境变量,bot 与富媒体清理归外层资源),userQuestions 交替身、拿到的 `qqRoutedAsk` 作为 `user-questions/request` 的应答者登记 (不改服务),四个根监听器、两个工具、可选服务 (`services.cjs`、`vision.cjs`) 与绑定页路由 (`sub.cjs`) 各一个子 fiber (见 edsl/PROTOTYPE.md 10.47);在真实宿主上与原插件对照:`checker/real/run-qqbot.sh` |
| `dsh/memory/` | dsh-prime-memory 0.26.72 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`,设置经转发者、`internal/service` 与 volatile 监听器记下不登记),设置页策略、llm、webServer、agentDefaultModel 交给子 fiber (`holder.cjs`),agents 也是 (`agents.cjs`,第一次拿到时给已有的 agent 补挂召回上下文),`/memory` 命令与两个会话投影重放 inject 回调 (`part.cjs`),15 个监听器、7 个核心工具与 8 组工具各一个子 fiber,工具组随 volatile 的 `live` 节开关 (`live.cjs`;见 edsl/PROTOTYPE.md 10.48);补丁停用原插件的条目 `dsh-memory`、另起条目 `edsl-memory`,原插件写死的条目 id 由设置转发者换成经 `entryId` 读到的;在真实宿主上与原插件对照:`checker/real/run-memory.sh` |
| `dsh/imagegen/` | dsh-image-gen 0.11.4 宿主半侧的 EDSL 改写:`engine.cjs` 在假 ctx 上跑原插件的 `apply` 一次 (`root.cjs`,配置经 `liveConfig` 在调用期读),六个工具经 `{ name, define }` 各一个子 fiber,五个 `ctx.inject` 回调各一个子 fiber 在自己的视图里重放 (`sub.cjs`,回调里对根 ctx 的 inject 落在这个子 fiber 上);订阅登录起的 OAuth 回调服务器归外层资源,卸载时关掉 (见 edsl/PROTOTYPE.md 10.46);在真实宿主上与原插件对照:`checker/real/run-imagegen.sh` |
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
| `test/contrib.js`、`test/contrib.mjs` | 贡献键在 rt.js 与真实 Cordis 上:公开名按优先级解析、冲突是值、私有名按标记隔离、链的次序、与次序无关、标记不可伪造 |
| `test/ext.js`、`test/ext.mjs` | 外部读取在 rt.js 与真实 Cordis 上:按回答分支、世界是确定的输入(记住回答、forgetWorld)、失败的种类、promise 回答 |
| `test/layers.js`、`test/layers.mjs` | 分层在 rt.js 与真实 Cordis 上(`racket/layers.rkt` 生成的插件):冲突与优先级、链的次序、与次序和调度无关、覆盖式写法的对照、蹦床、漂移、被拒的 put、dsh 的 `dnsOrder`;组合层(docs/extensions/LAYERS.md 2.3):各角色的次序、认领与冲突、层截不住调用;并列报告与 `sig` 检查(2.4);对象目标的原子 put(2.5);外部写入成为 base 的策略(3.1);相对声明 `outside`(2.6) |
| `test/scope.js` | 带作用域的反应(交集生命期)在 rt.js 上:两个方向的撤销与守卫 |
| `test/guards.js` | 分析器报出的经过否定的环与 rt.js 对照:`guards` 这组贡献都无条件在场,报出的名字读出来恰好是 `unstratified`,别的都不是(edsl/PROTOTYPE.md 10.51) |
| `test/each.js` | 按实例集合挂子 fiber(`each`)在 rt.js 上:先装的实例也有成员、成员读实例条目(`I.entry`)按谓词挂、实例数据变了即重载、两个方向的撤销、与次序和调度无关;别处 `entry` 即失败 |
| `test/reach.mjs` | 波及范围的静态诊断(`reach.mjs`,edsl/EDSL.md 第 19 节)在 rt.js 的骨架上对照:每次重启走步的组件都在静态波及集里(L1)、每个 fiber 至多开始一次(L4)、步数不超过粗界(L3) |
| `test/emit.js`、`test/emit.mjs` | 发出事件(`emit`,edsl/EDSL.md 第 18 节)在 rt.js 与真实 Cordis 上:处理器之间的链、只投递给 Active、离开 Active 即作废在途事件(与不作废的对照) |
| `test/persist.js`、`test/persist.mjs` | 持久数据(`#:data`、`data`、`update-data`,edsl/EDSL.md 第 20 节、edsl/PERSIST.md)在 rt.js 与真实 Cordis 上:写即重启根、校验不过丢掉、写回原值不动、数据随实例(适配层随条目配置)保留、升级的自动迁移 |
| `test/upgrade.mjs` | 升级检查器(`upgrade.mjs`,edsl/EDSL.md 20.3):小表上的各档判定,与 dsh 在 10.53 前后的一次真实升级(`test/fixtures/upgrade/`) |
| `test/patient.js`、`test/patient.mjs` | 耐心调度(edsl/EDSL.md 第 16 节):ReachSpawn 的两个反例与随机组件表上的 L4、Fresh;适配层的闸门 |
| `test/config.js` | 运行期会改的配置在 rt.js 上:`reconfigure` 只重载回答变了的组件与它的子树,回答没变时什么也不动 |
| `test/sourcemap.js` | Racket 前端生成的 source map:每个生成的指令行都指回 EDSL 源码里同类的语句,载荷里抛出的错误的栈指回 `define-plugin` |
| `test/ses/` | SES 试验(`trial.sh`):各测试在 lockdown 之下、闭包载荷在 Compartment 里各跑一遍;`compartment.js` 是 Compartment 的反例与 harden 的检查,`npm.js` 按策略(`npm/policy.json`)加载 dsh-remote 的 npm 依赖 |
| `test/scope.mjs` | 同上,经适配层在真实 Cordis 上(agent 是桩),含前端生成的 gate |
| `test/each.mjs` | `each` 经适配层在真实 Cordis 上:键作用域与 `test/each.js` 同样的检查且每步终态与 rt.js 相同;宿主作用域(dsh 的 agent,桩)先建的 agent 也有成员、两个方向的撤销、停用再启用、`agents` 晚到;前端生成的 `edsl-dsh-each`;实例条目:宿主作用域的 `{ preset }` 按谓词挂、会话换预设即按新条目重挂、`composedPreset` 优先、`on #:scope` 的子 fiber 也能读、前端生成的 `edsl-dsh-each-preset` |
| `test/config.mjs` | `reconfigure` 经适配层在真实 Cordis 上:与 `test/config.js` 同样的程序,只重载回答变了的组件、别的贡献对象不换、FAILED 的开关按新世界重来、只问给出的组件,终态与 rt.js 相同 |
| `test/wmcp.mjs` | windows-mcp 改写在真实 Cordis 上(宿主服务与 agent 是桩):路由与限制随卸载撤销,元数据与原插件一致,deny 集合变了经 `observe` 换成新的限制 |
| `test/pet.mjs` | pet 改写在真实 Cordis 上(宿主服务是桩):登记与源码相同、卸载无残留(含语音实现与计时器)、再装、撞名回滚、外部读取决定 Helper、可选依赖 |
| `test/context.mjs` | dsh-context 改写在真实 Cordis 上(宿主服务是桩):登记与原插件相同、原插件读的服务都已声明、归因不运行、卸载无残留、再装、撞名只坏那一条路由、可选依赖出现时重载 |
| `test/ops-win.mjs` | dsh-ops 改写的 Windows 图(`out/racket/dsh.win32.js`,原插件换成 `test/fixtures/ops-shape` 的 Windows 形状):46 个部件、嵌套回调都在运行、读到的服务都已声明、服务换实例只重载依赖它的嵌套部件、嵌套部件先于外层清理、关掉 `global.bash` 只撤 Bash 一组再开回来、卸载无残留 |
| `test/ops.mjs` | dsh-ops 改写在真实 Cordis 上(宿主服务是桩,原插件换成同形的 `test/fixtures/ops-shape`,真实插件在真实宿主上对照):登记、读到的服务都已声明、模式表总线、`tools/change` 共享同一个 args 数组、每个 agent 只由它的预设对应的模式挂、换预设即换模式、没有预设登记处时没有预设的 agent 归 standard、agent 子 fiber 随 agent 与卸载撤、服务换实例只重载依赖者、段名被占只坏那个子 fiber、模式开关走 volatile 更新只重挂那个模式的部件(关掉模式、关掉 `hideOfficialTools`、清空配置、关掉 `ptc.dynamicTools`)、卸载无残留、再装 |
| `test/diet.mjs` | token-diet 改写在真实 Cordis 上(宿主服务是桩,通道与路由共用一张 prefix 表):connection 出现与消失只重载载体、通道与守卫共享预算、晚到的 sessionPersistence 让外层重载并扫描、卸载无残留、再装、通道被占只坏载体 |
| `test/view.mjs` | deep-view 改写在真实 Cordis 上(宿主服务是桩):工具定义与原插件逐字段相同、三者共享存储、回答经 sessionController 与 sessions、agents 出现只重载工具、sessionController 消失只撤路由、卸载无残留、工具名被占只坏工具子 fiber |
| `test/compare.mjs` | agent-compare 改写在真实 Cordis 上(宿主服务是桩):工具与命令定义与原插件逐字段相同、三者共享比较器、路由经子 fiber 的 connection 鉴权、sessionController 出现只重载 live、tools/commands/webServer 消失各只停对应子 fiber、卸载无残留、工具名被占只坏那个工具(原插件整个 FAILED) |
| `test/wallpaper.mjs` | wallpaper-engine 主行改写在真实 Cordis 上(宿主服务是桩,原插件的子包行 fonts、mascot-avatar、fx 照旧):9 条路由与服务、子包行经服务装上、设置路由调用期读 loader、loader 出现只重载设置路由、webServer 消失只停路由而服务与 fx 不动(原插件主行连同 fx 停下)、/diag 被占只坏诊断一族(原插件吞掉撞名)、卸载无残留;要装好的依赖树,`WE_ORIG` 指向它 |
| `test/skills.mjs` | skills-manager 改写在真实 Cordis 上(宿主服务是桩):登记、工具定义与原插件逐字段相同、建技能后经发射器发 commands/change、守卫经调用期读的 sandboxPolicy 放行且它出现只重载 live、agent 来去时 provider 跟着、tools/skills/connection 消失各只停对应子 fiber、卸载无残留、工具名被占只坏工具(原插件整个 FAILED) |
| `test/onebot.mjs` | onebot-qq 改写在真实 Cordis 上 (宿主服务是桩, NapCat 是本地的 WebSocket 服务, 要 `OB_ORIG`):按条目配置连 NapCat、斜杠命令经原插件的桥回复、llm 换实例只重载 live 且连接不断、llm 消失时命令照常回复、agents 换实例外层重载连接重建、改配置整个重载连到新 NapCat、卸载无残留、原插件在 llm 换实例时断开重连 |
| `test/genui.mjs` | genui 改写在真实 Cordis 上 (宿主服务是桩, settings 像 loader 那样提交 volatile 字段, 原插件在 `PLUGINS_ROOT` 或 `GENUI_ORIG`):段与路由相同、POST 改档位只重载提示子 fiber、settings 离开再回来 (C3)、没有 settings 答 503、配置里已有的档位 (原插件不认)、systemPrompt 重启只重载提示、段名被占只坏提示、卸载无残留 |
| `test/qqbot.mjs` | qqbot 改写在真实 Cordis 上 (宿主服务是桩, QQ 一侧是回环上的假网关, 原插件连同依赖装在 `~/.cache/cordis-check/qqbot-orig` 或 `QQBOT_ORIG`):工具、路由、监听器相同,QQ 会话的提问经 QQ、别的交给浏览器一侧,重载后原插件的问答通道失效 (改写不),卸载后原插件留下 userQuestions.ask 的补丁,tools 换实例、userQuestions 与 llm/attachments 晚到时原插件少登记 (改写跟着服务),凭据经环境变量,没有凭据时改写的外层失败 |
| `test/memory.mjs` | prime-memory 改写在真实 Cordis 上 (宿主服务是桩, 原插件装在 `~/.cache/cordis-check/pm-orig` 或 `PRIME_MEMORY_ORIG`):工具、路由、命令、投影、监听器、设置页策略相同,tools 与 llm/webServer 重启时原插件的引擎重起 (改写不),llm 与 tools 缺席时原插件起不来 (改写照常),live 节热更新两边增删同样的工具组,已有的 agent 两边都补挂一次召回上下文,关掉捕获/召回两边监听器同数,卸载后两边什么都不留 |
| `test/imagegen.mjs` | image-gen 改写在真实 Cordis 上 (宿主服务是桩, tools 与 systemPrompt 的登记 owned, 原插件在 `PLUGINS_ROOT` 或 `IMAGEGEN_ORIG`):工具定义、路由、上下文与监听器相同、volatile 配置热更新、systemPrompt 换实例时原插件的 credentials 监听器累积 (改写不)、tools 换实例只重载工具、准入检查、卸载后原插件的 OAuth 回调服务器还在听 (改写关掉)、工具名被占只坏那个工具、卸载无残留 |
| `test/whale.mjs` | whale 改写在真实 Cordis 上(宿主服务是桩):撞名回滚、webServer 重启、卸载无残留、dns 解析序恢复 |
| `test/cordis.mjs` | 经适配层在真实的 Cordis(dsh 的 Cordis,由 `checker/` 的加载钩子提供)上跑同样的检查,外加 LIFO 撤销 |
| `tutorial/` | 教程(TUTORIAL.md)的插件 `tutorial.rkt`、载荷 `payload/`、在 rt.js 上逐节断言的 `run.js`、在真实 Cordis 上的 `cordis.mjs`、被拒的反例 `bad/` |
| `out/` | 生成结果;`racket/` 下另有 `.js.map` 与 `.report`(OCaml 版的报告由 `explain.rkt` 从 `.analysis` 得出,`check.sh` 比较两者) |

上面说的真实 Cordis 都是 dsh 的 Cordis:`checker/setup.sh` 复制到 `checker/.vendor/` 的那份,现为 dsh `9e7a095`(Core 是上游 `v4.0.0-rc.12` 加 dsh 的补丁),不是上游 Cordis;`checker/real/` 的真实宿主是发布版 dsh 0.2.2-rc.5(Core 是上游 rc.11)。

在 WSL 中运行全部检查(需要 racket、opam 的 OCaml 与 dune、node;载荷 lint 与真实 Cordis 那两步需要 `checker/setup.sh` 准备的 TypeScript 与源码):

```sh
sh check.sh
```

dune 在 `/mnt/d` 上建不了 RPC socket,`check.sh` 把构建目录放到 `/tmp/edsl-ocaml-build`。
