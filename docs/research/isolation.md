# 载荷的运行时隔离:lint 之外还要不要一层

2026-12-01。对照对象:EDSL 的载荷纪律(edsl/EDSL.md 5.1、5.2)、载荷 lint(`edsl/lint.js`,PROTOTYPE.md 10.15)、
运行时原语(10.11–10.17)、审计的 S3 项(docs/audit/PLUGIN-AUDIT.md);回答 EDSL.md 第 11 节待定问题 5:"只靠 lint,
还是在运行时用 `vm`/Realm 之类加一层隔离"。

与已有报告的分工:docs/research/rust/plugins.md 1.5 节只提了 SES 可用于 Rust 宿主嵌入 JS;docs/research/effects-coeffects.md
课题 B(能力化运行时)给了方向,没有比较具体机制。本文只做后者缺的那一块:Node 上现有的隔离机制各管什么、与 lint
怎样分工、与 Cordis 宿主能否共存。

本文要回答四个问题:

1. 候选机制(SES、ShadowRealm、`vm`、Node 权限模型、Worker、LavaMoat、isolated-vm)现状如何,各隔离什么?
2. lint 的每条规则,哪种运行时机制能强制,哪些仍只能静态查?
3. 加了运行时隔离,"载荷通过 lint 时成立"的措辞能收紧到哪里?
4. 有哪些学术工作能支撑这些判断?

简短的回答:

1. **能按载荷粒度隔离的只有两类:同一线程里的 Compartment(SES/LavaMoat),和每个载荷一个 Worker 并单独开权限模型。**
   `vm` 官方明说不是安全机制,实测宿主交进去的函数一步就能拿到 `process`;ShadowRealm 截至 2026-12-01 仍在 Stage 2.7,
   Node 只有实验开关,而且边界只放行原始值与可调用对象,装不下 `c` 这样的能力对象;权限模型的粒度是进程,宿主自己
   就需要子进程、网络和原生插件;isolated-vm 处于维护模式,隔离区里没有 Node API。
2. **lint 的七条规则里,`effect-module`、`effect-api`、`global`、`dynamic`、`opaque-module` 可以由 Compartment 在运行时强制,
   `module-state` 与 `top-level` 只能变得无害或部分强制,`unresolved` 只能静态查。** lint 已知的三处漏洞里,"经第三方库
   间接起进程"运行时能补上,"无数据流"在能力纪律下不再要紧,"闭包外层的可变状态"仍补不上,只能按实例分开。
3. **措辞能从"载荷通过 lint 时"收紧到"载荷只能经传入的能力作用于外部世界,前提是可信基(rt、生成器、SES、Node)
   无缺陷、传入的对象都已冻结"。** 资源模块(逃生口)、文件系统、CPU 占用、时间侧信道仍在保证之外,所以仍是
   "诚实但出错的作者"级,不是安全级。演算的定理本身不需要比这更强。
4. **推荐路线:lint 保留为纪律的定义;先加一层便宜的模块闸门(`module.registerHooks`),再在测试进程里试 SES
   Compartment,看能否与宿主共存;不用 `vm`、ShadowRealm、进程级权限模型。** 闸门在本机 Node 22.22.1 上实测能挡住
   载荷及其 npm 依赖 `require("child_process")`,宿主不受影响;`--frozen-intrinsics` 下 rt.js 的全部单元测试照过,
   说明冻结内建对象对 rt.js 与现有载荷几乎没有兼容代价。

本文的实测都在 WSL 的 Node 22.22.1 上做,脚本在临时目录,没有进仓库。官方文档按 2026-12-01 的 Node v26.14.0 版核对。

## 1. 领域概览

### 1.1 现在载荷是怎样运行的

`rt.js` 的 `payload(p)` 就是 `require(path.resolve(root, p))`:载荷与宿主同一个线程、同一个 realm、同一份模块缓存。
`I.lazy` 保证加载期间不运行载荷代码,`seal` 保证卸载后闭包调不到,`handle` 保证资源本身不进控制流;但载荷一旦被构造,
它能碰到的东西就是宿主能碰到的全部。同一插件的两个实例 `require` 到的是同一个模块对象,所以模块级状态天然跨实例,
这是 `module-state` 规则存在的原因。lint 静态地补这一块(PROTOTYPE.md 10.15),自己说明"是近似,不是证明"。

载荷实际收到的东西已经是能力式的:构造参数是程序里的数据、资源句柄换成的受限对象(`{ pid, stdin, … }`、调用期
作用域 `c`、Worker 的 `{ postMessage, on, exited }`),拿不到 `ctx`、`ChildProcess`、`Worker` 本身。缺的只是"除此之外
什么也碰不到"这一半。

### 1.2 候选机制

**Hardened JavaScript / SES(Agoric、Endo)。** npm 上 `ses` 2.3.0(2026-08-13)[ses-npm]。三样东西 [ses-readme]:
- `lockdown()` 冻结整个 realm 的内建对象(`Object.prototype`、`Function.prototype`、`Array.prototype` 等)与 `globalThis`
  的原型,并"驯化"若干行为:默认 `errorTaming: 'safe'` 让错误的 `stack` 不可读(控制台仍能看到),`overrideTaming`
  默认 `'moderate'`,`evalTaming` 默认 `'safe-eval'`,`domainTaming` 默认 `'safe'`(与 Node 的 `domain` 模块不兼容)
  [ses-lockdown]。它必须先于其他代码运行,README 明说之前运行过的代码都算可信基。
- `harden(x)` 沿属性与原型把可达对象全部冻结,只冻结"表面",冻结的方法仍可闭包着可变状态。
- `Compartment` 各有自己的 `globalThis` 与模块系统,共享已冻结的内建对象;能力经 `globals` 显式给,模块经 `modules`、
  `importHook`、`importNowHook`、`resolveHook` 给。Compartment 里默认没有 `Date.now`、`Math.random`,以及会泄露当前
  时间的 `Date` 行为,要由宿主显式给。
- 兼容问题主要是"override mistake":冻结原型之后,给继承来的属性赋值(`obj.toString = …`)在严格模式下抛错。
  Node 的 `--frozen-intrinsics` 有同样的问题 [ses-readme]。

**TC39 ShadowRealm。** 提案仓库与 TC39 提案表都写 Stage 2.7(2026-12-01 核对)[shadowrealm][tc39-proposals]。
边界是"可调用边界":`evaluate`/`importValue` 只交回原始值或可调用对象,对象不能跨界。Node 自 v19.0.0 有
`--experimental-shadow-realm` [node-cli]。实测在 Node 22.22.1 上 ShadowRealm 里 `typeof process`、`typeof setTimeout`
都是 `"undefined"`,即只有语言本身,没有宿主 API。

**Node `vm`。** 文档开头写:"The `node:vm` module is not a security mechanism. Do not use it to run untrusted code."
[node-vm]。`vm.createContext` 给出一套独立的内建对象(实测 `Object.prototype` 与宿主的不同),但宿主交进去的对象带着
宿主 realm 的原型链。实测:往上下文里放一个宿主函数 `log`,上下文里的 `log.constructor('return process')()` 就拿到了
宿主的 `process`。`vm2` 是在 `vm` 上加代理膜的库,2023 年宣布停止维护,之后仍有逃逸与零星修补 [vm2][semgrep-vm2]。

**Node 权限模型。** v20.0.0 引入,v23.5.0、v22.13.0 起不再标实验,现为 Stability 2 [node-perm]。`--permission`
之后,文件读写(`--allow-fs-read`/`--allow-fs-write`,按路径)、子进程、Worker、原生插件、WASI、FFI、inspector 默认禁止;
网络由 `--allow-net` 管,但这个开关 v25.0.0 才有,标 1.1 Active development [node-cli]。几条要紧的限制 [node-perm]:
- 粒度是进程,文档称之为"seat belt",并说它"does not provide security guarantees in the presence of malicious code";
- 已有的文件描述符绕过它,符号链接照跟;
- "The model does not inherit to a worker thread":默认的 Worker 继承父进程的命令行开关,显式写 `execArgv` 则替换掉。
- 没有计时器、环境变量这类维度。

实测(Node 22.22.1,父进程不开权限模型):`new Worker(file, { execArgv: ['--permission', '--allow-fs-read=<载荷目录>'] })`
在线程里开起了权限模型,`process.permission` 存在;线程里读载荷目录之外的文件、写文件、起子进程、起嵌套 Worker 都是
`ERR_ACCESS_DENIED`,计时器照常可用;网络在 22 上不受管。文档没有明说"父进程不开、单个线程开"是受支持的用法,
所以这只是本机行为。

**Worker 线程。** 每个 Worker 有自己的线程、全局对象与 `process` 对象,`process.env` 是副本,`process.exit` 只结束本线程,
不能 `chdir`;与主线程只经消息端口通信 [node-worker]。文件系统、子进程、网络都是进程的,线程里照用。rt.js 的 `worker`
原语已经利用了"线程拆除时句柄一并关闭"(10.17)。`resourceLimits` 只限 JS 堆,不含 `ArrayBuffer` 等外部数据。

**LavaMoat。** 防供应链攻击的工具集,运行时部分基于 SES,按包给出策略文件,限定每个包能用的全局、内建模块、其他包
[lavamoat]。`@lavamoat/node` 2.0.2(2026-11-16)是新一代 Node 运行时,README 自称 alpha,"Expect bugs and breaking
changes!",底层用 `@endo/compartment-mapper`,策略由 `lavamoat generate` 生成初稿、再人工覆写;包被拒绝的资源"behave
as if that resource does not exist"。重度改写运行时的工具(如 jest)不在支持范围 [lavamoat-node]。它支持 Node 22.5.1+、24、26
(npm 元数据,2026-12-01 核对)。

**isolated-vm。** 7.0.2(2026-10-30),要求 Node ≥ 24 [ivm-npm]。直接暴露 V8 的 `Isolate`:独立的堆与 GC,可设内存上限
(README 说是"指导值",攻击者能用到 2–3 倍)。隔离区里没有 `require`,也不能传入模块、函数或对象,只能复制值或经
`Reference`/`Callback` 调回宿主;README 警告这些引用一旦泄露给不可信代码,"trivial"地就能跳回宿主。项目处于
"maintenance mode";需要编译工具链,Node 20 起要 `--no-node-snapshot` [ivm]。

### 1.3 Cordis 与宿主会不会和这些机制冲突

grep 了 `D:\cordis\packages` 的源码(core、loader、loader-utils、hmr 等,不含测试):

- 没有改内建原型,也没有往 `globalThis` 上挂东西。`Object.setPrototypeOf` 只用在自己的对象上(`loader/src/config/entry.ts:183`
  的 `ctx` 链),`new Proxy` 用在自己的 `Context` 与服务上。这些在 `lockdown` 之后都照常可用。
- 大量用 `Symbol.for('cordis.*')`。全局符号注册表是整个 agent 共享的,Compartment 隔离不了它;但符号本身不是能力,
  拿到符号还得拿到对象。
- 改写错误的 `stack`:`core/src/reflect.ts:25-27`、`core/src/utils.ts:254-297` 读 `error.stack` 再赋回去。SES 默认的
  `errorTaming: 'safe'` 让 `stack` 不可读,这几处的行为会变;可以用 `errorTaming: 'unsafe'` 保留,代价是错误栈可能泄露
  信息。没有实测。
- hmr 与 loader-utils 读 Node 的内部模块表:要么 `--expose-internals`,要么原生插件 `node-addon-require-builtin`
  (`loader-utils/src/internal.ts:127-133`),并清 `require.cache`。进程级权限模型下后者需要 `--allow-addons`。
- dsh 宿主本身的代码不在本机,**未查**。审计里有插件猴补丁 `ChildProcess.prototype.spawn`、服务实例与其原型
  (PLUGIN-AUDIT.md 第二部分"不在模型内的原因可以归成五类"),说明同一进程里的第三方插件会改共享对象,这与"整个 realm lockdown"直接冲突。

实测 `--frozen-intrinsics`(Node 自带的、与 lockdown 冻结内建对象同类的实验开关,只作用于主上下文 [node-cli]):
`edsl/test` 下 rt.js 一层的 `run`、`scope`、`prim`、`calls`、`net`、`watch`、`worker`、`contrib` 全部照过,包含其中用到的全部
载荷;在 checker/ 装的 Cordis 上跑的 `prim.mjs`、`calls.mjs`、`worker.mjs` 也照过;`cordis.mjs` 失败,原因是测试自己给
`console.log` 赋值,正是 override mistake。这说明冻结内建对象对 rt.js、现有载荷与 Cordis 核心的兼容代价很小;对 dsh 宿主与
第三方插件的代价未知。

## 2. 对照表

记号:**能** = 运行时机制能强制;**部分** = 只覆盖一部分,或只让违规变得无害;**不能**;"—" = 不相干。
SES 一列指"lockdown + 每个插件实例一个 Compartment,构造参数作为 endowments";Worker 一列指"每个载荷一个 Worker,
`execArgv` 开权限模型";闸门指 `module.registerHooks` 按导入者路径拒绝(见课题 1)。

### 2.1 lint 规则

| lint 规则 | SES Compartment | LavaMoat | 闸门(registerHooks) | 权限模型(进程级) | Worker + 权限模型 | `vm` / ShadowRealm / isolated-vm |
|---|---|---|---|---|---|---|
| `effect-module` | 能:不给的模块就不存在 | 能,按包 | 能,含间接的 `require`;`process.getBuiltinModule` 绕过(实测) | 部分:子进程、Worker 能挡;网络 v25 起;同时挡住宿主 | 部分:同左,但只挡本线程 | `vm` 不能;后两者能(本来就没有 Node API) |
| `effect-api`(计时器、`WebSocket`、`Worker`、`fs.watch`) | 能:全局不给即没有 | 能 | 不能:全局不经模块加载 | 部分:`Worker` 能,计时器不能 | 部分:计时器随线程拆除,算无害 | `vm` 不能;后两者默认没有 |
| `global`(`globalThis`、`process`) | 能:各自的 `globalThis`,`process` 不给 | 能 | 不能 | 不能 | 部分:线程自己的全局与 `process.env` 副本 | `vm` 部分,可逃逸 |
| `module-state` | 部分:每实例一份模块实例,跨实例共享消失;实例内的状态仍在,随 Compartment 丢弃 | 不能:按包,不按实例 | 不能 | 不能 | 部分:每线程一份,随线程拆除 | — |
| `top-level` | 部分:顶层拿不到外部能力,外部效应无从发生;死循环、耗内存挡不住 | 部分 | 部分:顶层 `require` 效应模块被拒 | 部分 | 部分 | — |
| `dynamic`(`eval`、`Function`、`import()`、非字面量 `require`) | 能:在 Compartment 里求值,`import()` 经钩子 | 能 | 部分:非字面量 `require` 照样经钩子;`eval` 不管 | 不能 | — | — |
| `opaque-module`(npm 包) | 能:依赖装进同一或独立的 Compartment | 能,这正是它的用途 | 能:依赖的 `require` 同样经钩子 | — | — | — |
| `unresolved` | 不能:只是运行时报错 | 不能 | 不能 | — | — | — |

### 2.2 lint 已知漏掉的(PROTOTYPE.md 10.15)

| 漏洞 | 运行时能否补 | 说明 |
|---|---|---|
| 无数据流 | 在能力纪律下不再要紧 | Compartment 按可达性管权限,不追数据流:值从哪里来都没关系,够不着的就是够不着 |
| 经第三方库间接起进程 | 能:SES、LavaMoat、闸门 | 闸门的实测:载荷 `require('lib')`,`lib` 里 `require('child_process')` 被拒,宿主自己的 `require` 照常 |
| 经参数传进来的 `setTimeout` | 部分 | 宿主不给就传不进来;但别的插件可以经服务贡献一个内部调用计时器的函数。那个计时器属于贡献者,随贡献者的 `seal` 作废,不随调用者,与"把效应挂到别人的 ctx 上"同形 |
| 闭包外层的可变状态 | 不能强制,只能按实例分开 | 能力纪律不管可变性;每实例一个 Compartment 让它不跨实例,丢弃 Compartment 即释放内存 |

### 2.3 EDSL 义务与审计 S3

| 项 | 现在由谁保证 | 加 SES Compartment 之后 | 说明 |
|---|---|---|---|
| 载荷收不到 `ctx`(5.1 第 1 条) | 构造:生成器不传 | 能 | 不 lockdown 时载荷可 `require` 宿主包拿到 `Context`(lint 报 `opaque-module`) |
| 启动期的值以参数传入,不经闭包或全局(5.1 第 2 条) | lint | 能(全局一半);闭包一半本来由构造保证 | |
| 工厂与模块顶层无外部效应(5.2) | lint `top-level` | 闭包载荷:能;资源模块:不能 | 资源模块要直接碰外部世界,只能给它更宽的 endowments |
| `release` 是 `acquire` 的逆(5.2) | 资源模块:载荷义务;原语:rt.js 审一次 | 不能 | 这是正确性,不是权限 |
| 调用期效应经作用域 `c`(10.13) | lint `effect-module`/`effect-api` | 能 | 不给 `child_process` 与计时器,载荷只剩 `c` 这条路 |
| S3 猴补丁服务实例或进程全局 | 服务值经 `seal` 后 `freeze` | 部分到能 | 内建原型由 lockdown 冻结;`ChildProcess.prototype` 之类宿主对象够不着;交给载荷的宿主对象(如 `c.signal` 的 `AbortSignal`,其原型链上的 `EventTarget.prototype` 不是语言内建对象)要 `harden`,否则载荷能改到宿主(推测,未实测) |
| S3 `internal/*` 钩子 | 构造:签名里没有 | 能 | 只在载荷能 `require` 宿主包时才有路径 |
| S3 借用别人的 ctx | 构造 | 能 | 同上 |
| S3 `globalThis` 跨实例共享 | lint `global` | 能 | 每实例自己的 `globalThis` |

权限模型、Worker 两列在 S3 上基本是"不能":S3 是同一 realm 里对象层面的越界,不是操作系统资源。

## 3. 差异

**3.1 演算需要的是"效应都经过 `Op`",不是"不可信代码碰不到秘密"。** 安全沙箱文献的目标是机密性与完整性,
威胁是恶意代码;EDSL 的义务是生命周期性质(恢复精确、合流)不被载荷绕开,威胁是作者图省事直接 `setInterval`。
所以文件系统可以照给(外部持久世界本来就在定理之外,5.1 末句),侧信道、CPU 占用都不是演算的事。这让 SES 一类
"同一线程、按可达性"的机制已经够用,不需要 isolated-vm 那样的独立堆。

**3.2 EDSL 的载荷接口已经是能力式的,这是与一般 JS 沙箱最大的不同。** SandTrap、Mir、LavaMoat 都要面对"代码本来
直接 `require` 一切",只能事后加策略、做推断;EDSL 的载荷本来只收构造参数,lint 又已经把绕路的写法清掉。所以 endowments
就是 `I.lazy` 的参数,几乎不需要策略文件。

**3.3 模块实例的粒度。** 现在载荷模块全进程一份。Compartment 可以做到每个插件实例一份,`module-state` 由此从"禁止"
变成"无害"。LavaMoat 按包隔离,做不到按实例;Worker 按线程,代价是能力只能以消息传递,`seal` 与句柄要重新设计。

**3.4 realm 是整个进程共享的。** `lockdown` 改的是整个 realm,包括宿主与非 EDSL 的第三方插件。审计里的猴补丁
(`ChildProcess.prototype.spawn`、服务原型)在 lockdown 之后会失败。Agoric、MetaMask 能整 realm 加固,是因为宿主是
自己写的;dsh 不是。把 SES 放进单独的 realm(`vm` 上下文或 Worker 里 lockdown)可以不碰宿主,但宿主对象跨 realm
就要膜,回到 `vm` 的问题(推测)。

**3.5 ShadowRealm 的边界与能力对象不合。** 只有原始值与函数能跨界,`c`、`{ pid, stdin, stdout, … }` 这样的对象都要
拆成一组函数,流(`stdout`)要重新包装。等它进 Stage 3、Node 去掉开关之后再看,现在不是候选。

**3.6 演算里没有"载荷可以不终止"。** 同一线程里的隔离挡不住死循环;Worker 与 isolated-vm 能终止。生命周期的
可终止性(`Termination.v`)只说生命周期步,载荷调用不在其中,所以这一条留在演算外是一致的。

## 4. 候选课题

### 课题 1:模块闸门,lint 的 `effect-module`/`opaque-module` 在运行时的对应

- **目标**:载荷及其传递依赖 `require` 效应模块时运行时拒绝,补上"经第三方库间接起进程"。
- **做法**:rt.js(或 Cordis 适配层)启动时 `module.registerHooks`,`resolve` 钩子按 `context.parentURL` 判断导入者是否在
  载荷目录(或由载荷引入的包)之下,是则按角色(闭包、资源、Worker 脚本,与 lint 同一张表)拒绝。`process.getBuiltinModule`
  不经钩子(实测),继续由 lint 的 `global` 规则管,也可以在构造载荷时临时遮住。
- **预期产出**:rt.js 中几十行;`test/gate.js` 的反例(直接、间接、`getBuiltinModule`、宿主不受影响);PROTOTYPE.md 10.15 的
  措辞改为"lint 静态查,闸门运行时查同一张表"。
- **风险**:模块缓存共享:宿主先加载过的包,其内部 `require` 已经解析过,载荷再拿到它时闸门不再起作用;同一个包被宿主
  与载荷共用时归属不清。`registerHooks` 在 v25.4/v24.13.1 才到 release candidate(1.2),22 上是更早的阶段。
  只管模块,不管全局(计时器、`WebSocket`)。
- **工作量**:小。
- **状态**(2026-12-01):已做,见 PROTOTYPE.md 10.22。闸门在 `edsl/runtime/gate.js`(Worker 线程里经 `gate-worker.js` 预加载),
  表移到 `edsl/runtime/roles.js` 与 lint 共用;可选,`useGate()` 或 `EDSL_GATE=1` 打开,`check.sh` 的全部运行时测试都在闸门下跑。
  与上面预想不同的几处(Node 22.22.1 实测):`import()` 也经同一个钩子,能拒;除 `getBuiltinModule` 外,`require.main.require`、
  `module.parent.require`、`process.mainModule.require`、`Module._load`、`createRequire(宿主路径)` 借宿主的 `require` 绕过;Node 的
  相对解析缓存(同一目录、同一请求字符串)命中时钩子不运行,角色变严的重查因此只在换了目录或写法时起作用;线程里同时有
  `module.register` 的异步钩子与同步钩子时 `import` 全部失败,所以闸门开着时线程不继承 `--import`。宿主已缓存的模块不给角色,
  宿主因此不受影响,代价即上面"风险"里的模块缓存一条。

### 课题 2:每个插件实例一个 SES Compartment(实验)

- **目标**:回答"lockdown 能否与 Cordis 宿主共存、现有载荷要改多少",并在能共存时把 2.1 表中"能"的几行变成运行时保证。
- **做法**:
  1. 单独一个测试入口:`import 'ses'; lockdown({ errorTaming: 'unsafe' })`,然后加载 rt.js 与 Cordis 适配层,跑 `edsl/test`
     下的全部 `.js` 与 `.mjs`。先记兼容性,不改代码。
  2. `payload(p)` 改为在 Compartment 里加载:`globals` 为空(或只给 `console`),`modules`/`importNowHook` 只给 lint
     允许的内建模块,并且给的是 `harden` 过的包装,不是宿主的 `fs` 对象本身(冻结宿主的 `fs` 会挡住宿主自己的猴补丁)。
     每个插件实例一个 Compartment,随 fiber 卸载丢弃。
  3. 交给载荷的对象(`c`、进程与 Worker 句柄换成的对象、`seal` 出的函数)全部 `harden`。
  4. 反例:写 `globalThis`、改 `Object.prototype`、`require("child_process")`、经 npm 包间接起进程、`eval` 出新函数、
     改 `c.signal` 的原型链,都应失败。
  5. 用 `@endo/compartment-mapper` 或 LavaMoat 的策略处理载荷的 npm 依赖(whale、wmcp 的 `engine.cjs` 动态加载原插件)。
- **预期产出**:兼容性记录(哪些测试、哪些载荷要改);若可行,`rt.js` 的 Compartment 加载与对照表;EDSL.md 5.1 的保证措辞
  改为第 3 条结论那样。
- **风险**:lockdown 是整个 realm 的,dsh 宿主与非 EDSL 插件里的猴补丁会坏(3.4),所以即使实验通过,也可能只能用于
  "全部是 EDSL 插件"的部署;Cordis 改写 `error.stack` 在 `'safe'` 下的行为要确认;Compartment 的求值走 `with` 与代理
  作用域,全局查找变慢,没有数字;CommonJS 载荷要经模块映射,`require` 的语义差异未测。
- **工作量**:中。第 1 步是小。

### 课题 3:资源模块放进带权限的 Worker

- **目标**:逃生口(资源模块)现在完全不受管。若把它的 acquire 放进一个开了权限模型的 Worker,release 就可以兜底为
  `terminate`,文件与子进程按 `--allow-*` 收窄。
- **做法**:`resource` 的载荷模块改由 Worker 加载,`execArgv` 按程序里声明的权限生成;acquire/release 经消息往返。
- **预期产出**:逃生口有了运行时的边界;10.17 的 Worker 原语可以加权限选项。
- **风险**:"父进程不开、线程单独开"不是文档明说的用法(1.2);网络要 Node 25 起;子进程逃出线程(10.17)仍不在逆之内;
  acquire 变成异步,要走 10.14 的异步获取。whale、wmcp 的 `engine.cjs` 要整包搬进线程,未必可行。
- **工作量**:中到大。

### 推荐路线(待定问题 5)

1. **lint 不撤。** 它是纪律的定义,也是唯一能在发布前给出报告、例外清单的环节;运行时机制只是强制它。
2. **先做课题 1。** 代价最小,补上 lint 唯一确定补不上的一类(间接 `require`),不碰 realm,与宿主共存没有问题。
3. **课题 2 只做第 1 步,作为决定依据。** `--frozen-intrinsics` 的实测说明 rt.js 一侧问题不大;决定性的未知数是
   dsh 宿主与第三方插件能否接受整 realm 冻结。能接受,再做第 2–4 步;不能,就把 Compartment 限于全部是 EDSL 插件的部署,
   其余情况停在 lint + 闸门。
4. **不用 `vm`、ShadowRealm、进程级权限模型、isolated-vm。** 理由分别是:不是安全机制且实测可逃逸;Stage 2.7、开关后、
   边界装不下能力对象;粒度是进程;维护模式、没有 Node API、独立堆对生命周期没有额外帮助。
5. **保证的措辞**:做了课题 1,写"载荷通过 lint,且运行时闸门未拒绝时成立";做了课题 2,写"载荷只能经传入的能力作用于
   受管状态与登记的资源,前提是可信基无缺陷、传入对象已 `harden`;资源模块与文件系统除外"。两者都标明是
   "诚实但出错的作者"级:反射与原型的边角、SES 自身的缺陷、时间侧信道(lockdown 文档自己列了这一节 [ses-lockdown])、
   CPU 与内存耗尽都不在内。

## 5. 参考文献

核对日期均为 2026-12-01。npm 版本号取自 `registry.npmjs.org` 的 `dist-tags.latest` 与 `time`。

### 机制

- [ses-readme] Endo 项目,`packages/ses/README.md`,https://github.com/endojs/endo/blob/master/packages/ses/README.md 。
  核对了 lockdown、harden、Compartment 的描述,Compartment 中没有 `Date.now`/`Math.random`,override mistake,lockdown
  须先运行。
- [ses-lockdown] Endo 项目,`docs/lockdown.md`,https://github.com/endojs/endo/blob/master/docs/lockdown.md 。核对了各选项的
  默认值(`errorTaming: 'safe'`、`overrideTaming: 'moderate'`、`evalTaming: 'safe-eval'`、`domainTaming: 'safe'`、
  `stackFiltering: 'concise'`)与"Timing side-channels"一节的存在;该节内容未读。
- [ses-npm] npm `ses` 2.3.0,发布于 2026-08-13;`@endo/compartment-mapper` 2.4.0,同日。
- [shadowrealm] TC39,proposal-shadowrealm,https://github.com/tc39/proposal-shadowrealm 。README 写"Currently at Stage 2.7"。
  仓库演示列表里有 2024 年 12 月的"Stage 3 Request",与 Stage 2.7 并存,页面没有解释;按 README 与提案表取 2.7。
- [tc39-proposals] TC39,proposals 仓库,https://github.com/tc39/proposals 。ShadowRealm 在 Stage 2.7 表中。
- [node-vm] Node.js v26.14.0 文档,`vm`,https://nodejs.org/api/vm.html 。核对了"not a security mechanism"一句、
  `microtaskMode`、`timeout`。
- [node-perm] Node.js v26.14.0 文档,Permissions,https://nodejs.org/api/permissions.html 。核对了稳定性、开关列表、
  "seat belt"、Worker 不继承、文件描述符与符号链接的限制。
- [node-cli] Node.js v26.14.0 文档,CLI,https://nodejs.org/api/cli.html 。核对了 `--experimental-shadow-realm`(v19.0.0)、
  `--frozen-intrinsics`(v11.12.0,Experimental,只支持主上下文)、`--allow-net`(v25.0.0,1.1)、
  `--allow-worker`/`--allow-child-process`(v20.0.0)。
- [node-worker] Node.js v26.14.0 文档,`worker_threads`,https://nodejs.org/api/worker_threads.html 。核对了线程各自的全局与
  `process`、`env` 副本、`resourceLimits` 的范围。
- [node-module] Node.js v26.14.0 文档,`module`,https://nodejs.org/api/module.html 。`module.registerHooks` 自 v23.5.0、
  v22.15.0,v25.4.0、v24.13.1 起为 1.2 Release candidate;同步钩子默认不被 Worker 继承。内建模块是否经 `resolve` 钩子,
  文档没有明说,本文以实测为准。
- [lavamoat] LavaMoat,https://github.com/LavaMoat/LavaMoat 。核对了基于 SES、按包限制平台 API、策略文件可生成。
- [lavamoat-node] `@lavamoat/node` README,https://github.com/LavaMoat/LavaMoat/tree/main/packages/node 。核对了 alpha 状态、
  `generate`/`run`、取代旧 `lavamoat`、基于 `@endo/compartment-mapper`。npm:`@lavamoat/node` 2.0.2(2026-11-16)。
  策略生成的分析方法 README 没有写,未核实。
- [ivm] isolated-vm,https://github.com/laverdet/isolated-vm 。核对了维护模式、内存上限说明、无模块支持、引用泄露的警告、
  Node 版本对应。[ivm-npm] npm `isolated-vm` 7.0.2(2026-10-30),`engines.node >= 24`。
- [vm2] vm2,https://github.com/patriksimek/vm2 。现在的 README 自称"Actively maintained",npm 最新 3.12.2(2026-09-08)。
  2023 年停止维护一事依据 [semgrep-vm2] 等二手来源,README 现行版本里没有找到停止维护的声明,**部分核实**。
- [semgrep-vm2] Semgrep 博客,"The indomitable maintainer spirit versus the indifferent cruelty of JavaScript"(2023),
  https://semgrep.dev/blog/2023/discontinuation-of-node-vm2 。只看了检索摘要,正文**未核实**。

### 学术

- [miller06] Mark S. Miller,*Robust Composition: Towards a Unified Approach to Access Control and Concurrency Control*,
  博士论文,Johns Hopkins University,2006。核对了作者、题目、学校、年份(researchr、Johns Hopkins SRL 页面)。对象能力
  模型与"权限 vs 权威"的出处。
- [caja08] Mark S. Miller、Mike Samuel、Ben Laurie、Ihab Awad、Mike Stay,*Safe active content in sanitized JavaScript*
  (Caja),Google 技术报告,2008。作者与题目核对过;各版本日期不一(2007-12-31、2008-01-15、2008-06-07),取 2008。
  论点:JS 的一个子集可以作为对象能力语言。SES 是它的后继。
- [mmt10] Sergio Maffeis、John C. Mitchell、Ankur Taly,"Object Capabilities and Isolation of Untrusted Web Applications",
  IEEE S&P 2010,pp. 125–140。核对了作者、会议、页码(Imperial College 仓库、researchr)。给出 JS 子集的隔离证明,
  提出"authority safety"。支撑"按可达性隔离可以形式地论证"。
- [sandtrap21] Mohammad Ahmadpanah、Daniel Hedin、Musard Balliu、Lars Eric Olsson、Andrei Sabelfeld,"SandTrap: Securing
  JavaScript-driven Trigger-Action Platforms",USENIX Security 2021,pp. 2899–2916。核对了作者、会议、页码(USENIX 页面)。
  在 Node `vm` 上加双向代理膜做细粒度访问控制;说明 `vm` 本身不够、要靠膜。作者名取自 USENIX 页面的检索摘要。
- [mir21] Nikos Vasilakis、Cristian-Alexandru Staicu、Grigoris Ntousakis、Konstantinos Kallas、Ben Karel、André DeHon、
  Michael Pradel,"Preventing Dynamic Library Compromise on Node.js via RWX-Based Privilege Reduction",CCS 2021,
  pp. 1821–1838,doi:10.1145/3460120.3484535。核对了作者、会议、页码、DOI。按库边界给读写执行权限,静态推断默认权限,
  报告 99.09% 兼容、+1.93% 运行时开销。支撑"按模块边界的运行时权限在 Node 上兼容代价可以很低"。

DBLP 在本次核对时返回人机验证页,以上学术条目都没有经 DBLP 核对,改用出版方或机构页面。
