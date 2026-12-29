# 设计文档

## 1. 目标、范围与原则

- **当前阶段**:在 Rocq 中形式化 dsh(DeepSeek Harness)背后的理论,也就是论文
  *A Programming Paradigm for Spatiotemporal Composability*(arXiv:2608.25512v1;本仓库引用的论文编号都按这一版)第 3–4 章讲的内容:
  可撤销效应、反应式余效应,以及动态组合演算和它的元理论。
- **最终目的**:验证 dsh 插件。因此要求这套理论能对真实插件陈述性质,
  并为将来自动检查插件留出接口。
- **范围**:只关心生命周期性质,包括:
  - 卸载不泄漏(恢复精确性);
  - 依赖顺序(提供者比依赖者活得久);
  - 不死锁且会终止;
  - 最终状态与静态组装的结果一致(合流)。

  插件业务逻辑的正确性不在范围内。

**决策原则**

1. 论文和 Cordis 都不是权威。每个设计点都选**合理、直接、简单**的方案。
2. 如果 Cordis 的做法体现了某种局部最佳实践,就跟着它,不刻意违反。
3. 我们的选择与 Cordis 不同时,在下面第 2 节记为**对 Cordis 的改进建议**。
   形式化本身也是推动 Cordis 改进的依据。

最终要得到的定理形状:

> 若每个服务满足它的规格 S,每个插件满足它的义务 C,则系统满足生命周期性质 G。

## 2. 逐项决定

演算与 Cordis 的差别要对照两个 Cordis,分开记:

- **dsh 的 Cordis**:dsh 源码里 vendored 的那份(`vendor/cordis/src`,包名 `@deepseek-ai/cordis`)。按 dsh `9e7a095`
  (master 上合并 0.3.0-rc.4 发布的提交,2026-12-17;版本号是 0.3.0-rc.4,`vendor/cordis` 与发布标签 `dsh-v0.3.0-rc.4`(`22a53e1`)相同,其余代码不同:master 上还有发布分支没有的提交)核对,它是上游 `v4.0.0-rc.12`(`01b3962`)加上 dsh 自己的改动:
  dsh `vendor/README.md` 的 U1–U4(提前搬进来的上游修复)与 P1–P18(dsh 自有的补丁),Core 里的是 U3、U4、P2、P3、P7、P8。
  EDSL 的适配层、checker 与 difftest 的默认目标都跑在这份上(`checker/setup.sh` 把它复制到 `checker/.vendor/`)。
- **上游 Cordis**:cordiverse/cordis 的 main,按 `8dece7f`(2026-12-21,`v4.0.0-rc.16` 之后一个提交)核对。

两者相差四个 rc,dsh 又有自己的补丁,所以一条差别可能只对其中一个成立(例如差异 e 两边都有但不一样,差异 p 两边都已修)。
下面先给总表,每格只写结论;总表之后的详表按 dsh 的 Cordis 写(行号均按 dsh 9e7a095 `vendor/cordis/src`),2.1 节按上游写。建议也分对象:给上游的见
[SUGGESTIONS.md](../SUGGESTIONS.md) 第 2、3 节,给 dsh 的 Cordis 的见同文 5.3 节;作者已作相反取舍、不再提的见同文第 4 节。

**总表。**

| # | 演算 | dsh 的 Cordis(`9e7a095`) | 上游 Cordis(`8dece7f`) |
|---|---|---|---|
| a | 四态加错误标记 | 六态,有 FAILED、DISPOSED | 八态,另有 UPDATING、VALIDATING |
| a′ | 一个外部请求 `O-Dispose`,条目自动删除 | 一致 | 一致 |
| b | ω 记 provision 身份 | 一致 | 一致 |
| c | 组件静态声明提供集合,插入时拒绝冲突 | provide 时才抛错 | 同 dsh;#415 起组件连提供集合的声明也没有了。`8dece7f` 之后,#503(`2fa9086`,2026-12-29)加回声明,加载前检查,撞名的等待,不拒绝 |
| d | 不加 check | 通知时求值;dsh 不用 | 同 dsh |
| e | 单个 fiber 内按 LIFO 串行撤销 | `Promise.all` 并发,按逆序启动 | 同 dsh |
| f | 逆不会失败(越界) | 记日志后吞掉 | 同 dsh |
| g | 守卫 `held` 作用于整个卸载 | 一致;#305 的路径没有漏洞(P2) | 一致;#305 于 12-06 修复 |
| h | 在途的步可以落地 | 一致(inertial) | 一致 |
| i | 失败后由 `O-Reset` 重试 | `update()` 清除失败;`restart()` 不清除 | `update()`、`restart()`(#419)、换组件、dispose(#400)都清除失败 |
| j | 父 fiber 撤到 `USpawn` 时等子 fiber,之后才撤更早的项 | 父 fiber 卸载完成前等子 fiber 卸载完;父 fiber 其余的 disposer 不等,并发执行(差异 e) | 同 dsh |
| k | 运行期效应编码为 `O-React` 子 fiber | `ctx.effect` 子效应树,每个效应可单独撤销 | 同 dsh |
| l | `O-Restart`;换配置是撤掉加插入 | `restart`;`update` 经 `internal/update` 可被拦下 | 另有原地换组件、UPDATING、异步配置校验(#398、#474、#479) |
| m | 只能读声明过的依赖 | `ctx.get` 绕过 inject | 同 dsh |
| n | isolate 即键重命名 | 一致 | 一致 |
| o | 元层钩子在范围外 | `internal/*` 事件 | 改为创建时传入的回调(#368),`internal/update` 仍在 |
| p | 按令牌撤销监听器 | 按 hook 身份注销(U4 搬进上游 #242;`87fda08` 之前按回调) | 按 hook 身份注销(#242) |
| q | 启动时 spawn 的子 fiber 不单独 dispose | 允许 | 允许;另有转移所有权的 `fiber.leak`(#370) |
| r | 条目编码为键 | 手工"监听加检查" | 同 dsh |

**详表(按 dsh 的 Cordis)。** "dsh 的 Cordis"一列引用的源文件都在 `D:\deepseek-harness\vendor\cordis\src` 下,行号按 dsh `9e7a095`
(`fiber.ts` 与 dsh `841f76d` 相同;`reflect.ts`、`events.ts` 在那之后改过)。
dsh 自身代码的例子(`packages/` 下的位置,)是 dsh `fcc0ad4` 时的,没有重新核对;差异 m 的"514 处"是 2026-12-26 在 dsh `9e7a095` 上数的(非测试的 `.ts/.tsx/.js/.mjs/.cjs`,去掉 `test/`、`tests/`、`__tests__/` 与 `*.test.*`、`*.spec.*`)。
"取向"一列的含义:**Cordis** = 跟随 Cordis(这些条目上两个 Cordis 相同);**论文** = 跟随论文;**新** = 两者都不跟;
**暂缓** = 第一版不做。

| # | 设计点 | dsh 的 Cordis | 取向 | 决定与理由 | 建议 |
|---|---|---|---|---|---|
| a | 生命周期状态 | 六态 PENDING / LOADING / ACTIVE / FAILED / UNLOADING / DISPOSED(`fiber.ts:177`) | 新 | 用四态 Inactive(ζ) / Loading / Active / Unloading,外加错误标记 ζ。FAILED 就是 Inactive(ξ);DISPOSED 就是条目不存在 | — |
| a′ | 移除 fiber | `dispose` 一个调用完成全部工作(`fiber.ts:292`) | Cordis | 只保留一个外部请求 `O-Dispose`(置退役标记)。条目在"已退役、已 Inactive、没有子 fiber"时由生命周期规则自动删除。论文用 O-Retire 与 O-Remove 两条编排规则;论文的 O-Remove 也以 Inactive、表空、没有子 fiber 为前提,两边都不会过早删除。这里移除是一条在允许时自动执行的生命周期步,编排者只发一个请求 | — |
| b | 承诺视图 ω 记录什么 | 记录每次 provide 的身份 `impl.uid`(`fiber.ts:647`) | Cordis | ω : d → ProvisionId。提供者撤掉再重新提供时,依赖它的 fiber 会重新加载,这样依赖者绝不会拿着过期的值继续运行 | — |
| c | 提供集合 | provide 在运行时执行,重名时抛错(`reflect.ts:324`, `reflect.ts:337`) | 论文 | 组件静态声明 p,运行时实际 provide 的键必须落在 p 内(这是插件义务)。O-Insert 的前提保证不同 fiber 的 p 两两不相交。论文的做法相同:组件声明它的提供集合,fiber 的表只含其中的键(定义 48),O-Insert 的最后一个前提不接纳与已有 fiber 的提供集合相交的组件,单一提供者由此保证(§4.2.1)。依赖关系 ≺ 是否无环因此可以静态判定,而进展和合流都需要无环 | 强制执行已有的 `Plugin.provide` 元数据,在插入 fiber 时就拒绝冲突,而不是等到运行时失败。论文的演算本身就这样要求,运行时抛错是实现与论文的差距 |
| d | 提供方的可用性谓词 `check` | 有(`reflect.ts:141`)。每次通知依赖者时(`fiber.ts:625` 的 `_checkImpl`)对当前的值求一次;dsh 从不传 check | 新(派生) | 不加规则。若在提供时求值,check 就是程序自己能做的判断:`Derived.provide_checked`(检查通过才 provide)。Cordis 在任意通知时刻对可变的值重新求值,依赖者能否加载就取决于通知的时机,这会破坏合流 | 在提供时求值一次,或者删去(dsh 未使用) |
| e | 卸载时 disposer 的执行顺序 | `Promise.all` 并发执行,按登记的逆序启动(`fiber.ts:742`;`DisposableList.clear()` 返回逆序,`utils.ts:28-31`) | 论文 | 单个 fiber 内部按 LIFO 顺序**串行**执行。后注册的效应往往依赖先注册的效应(例如先建连接池,再在池上注册监听),LIFO 不需要任何额外假设就能保证正确(Thm 16) | 改为串行 LIFO,或者只对声明为独立的效应并发(判据见 D6:逆以任意顺序施加结果都 ≃) |
| f | 逆(disposer)失败 | 记录日志后吞掉(`fiber.ts:750`) | 新 | 理论中逆是全函数,不会失败。disposer 失败属于越过边界,不在保证范围内 | — |
| g | 守卫 | 每个 provision 维护 `dependents` 集合(`fiber.ts:738`);卸载先等全部 provision 的依赖者退出,再启动任何 disposer | Cordis | 按绑定判断"是否仍被依赖"(`resolves`),但守卫 `held` 作用于整个卸载:只要还有 provision 被别的已安装 fiber 解析,就不撤销任何一项、不请子 fiber 退出。依赖者因此在提供者的全部效应都还在时完成卸载(`unload_waits`)。早先只在 `UProv` 一项上设守卫,提供者会先撤掉 provide 之后的效应,依赖者看到被拆了一部分的服务 | — |
| h | 中途放弃加载(divert) | 异步迭代器只在两次迭代之间检查是否放弃;检查通过后发出的那次 `await iter.next()`,即使等待期间 epoch 变了,返回后它给出的逆也照样收进累加器,然后才停(`fiber.ts:417-421`)。同步迭代器一次跑完(`fiber.ts:403-410`)。这就是论文 §4.4 所说的 inertial:`L-Divert` 只取"让在途迭代落地"一支 | 论文(两支都保留) | 每次服务操作是一个原子步。target 变化后,`L-Step` 仍可再走(落地),`L-Divert` 随时可以放弃;只有收尾的 `Done` 要求 `target n = ω`(同论文 `L-Finish`,也同 Cordis:reload 结束时 target 已转向就直接进入 UNLOADING)。论文的 inertial 宿主只落地一次迭代,这里允许落地任意多步,所以 Cordis 的两种行为(异步迭代器落地在途的一次,同步迭代器跑完)都是演算的执行,各定理覆盖它们。见 D6"在途操作" | — |
| i | 失败之后 | `update()` 清除错误后可以恢复(`fiber.ts:812`) | Cordis | 增加编排规则 `O-Reset`:把 Inactive(ξ) 变为 Inactive(⊥)。失败后由外部决定是否重试。论文 4.4 节同样不让失败的 fiber 自行重入,重试要经修订(退役、移除、重新插入);这里给成一条规则 | — |
| j | 父 fiber 与子 fiber 卸载的先后 | 父 fiber 等待子 fiber 卸载完毕(`fiber.ts:317`) | Cordis | 卸载逐项撤销;撤到 spawn 对应的项时,先请求子 fiber 退出,等它被移除后再继续。拆除顺序因此是结构化的,父子之间不需要独立性假设 | — |
| k | 单独撤销某个效应 | `ctx.effect` 构成子效应树,每个子效应可以单独撤销(`fiber.ts:446`) | 新 | 组件声明事件处理器 `reacts`;编排规则 `O-React n i` 在 Active 的 `n` 下以子 fiber 运行第 i 个处理器,并在 `n` 的累加器上记一个 `USpawn`。一次反应就是一个运行期效应,单独撤销就是 `O-Dispose` 这个子 fiber,累加器不必改成树。恢复精确性对它成立(`Runtime.effect_exact`),只要求两个 fiber 可能在同一键上做的操作彼此独立(`CoPair`)。核心的合流定理不含 `O-React`;含反应的残余合流见 `ReactConf.react_agree`:终态留下的反应在规范名下相同时合流,来过又走的反应不留痕迹;哪些反应留下由 `ReactSurv.react_survival` 判定:上游静止时送达的反应,当且仅当之后没有命中时留下:命中是对上游锥(送达时确定)的成员 `O-Restart` 或 `O-Dispose`,或对反应的子 fiber 本身 `O-Dispose`;反应都在静止时送达时,输入相同的两次执行留下同样的反应并且合流(`ReactTwo.two_survive`、`two_agree`);只要求上游静止不够,不同父 fiber spawn 出的提供者会竞争同一个键(`ReactRace.upstream_race`,[REACT-CONFLUENCE.md](../properties/REACT-CONFLUENCE.md)) | 运行期效应用子 fiber 或 `ctx.effect` 承载,与模型一致 |
| l | 配置、重启、热更新 | `restart` 增加 revision,使 epoch 改变,fiber 卸载后重新加载(`fiber.ts:790`);`update` 先改配置,再经 `internal/update` waterfall 重启,监听者可以拦下重启(热更新,`fiber.ts:828`) | 新 | 编排规则 `O-Restart n`:未退役的 Loading 或 Active fiber 直接进入 Unloading,之后由已有规则重新加载。不给 target 加 revision。换配置建模为 `O-Dispose` 加 `O-Insert` 新组件,这正是 dsh 的做法(模块版本变化时替换,`client/modules/src/client/entries.ts:233`);dsh 只用同样的配置调用 `fiber.update` 来重试 FAILED 的 fiber,也就是 `O-Reset`。被拦下的热更新不改变生命周期状态 | — |
| m | 读取未声明的服务 | `ctx.get` 可以绕过 inject(`reflect.ts:280`);dsh 非测试代码中有 514 处(dsh `9e7a095`) | 新 | 局部视图只包含已声明的依赖,读未声明的键在解析时失败(`EUnresolved`)。读未声明的服务不在保证范围内 | "有就额外做"写成嵌套 `ctx.inject`;二选一的写法给一个声明式的说法。`ctx.get` 是作者认可的"可能在"通道(#428、#454),不再建议对它报警。上游的可选依赖已在 `b4b5501` 有意删去,加回的请求 #97 被关闭,理由见 SUGGESTIONS.md 第 3 节 m |
| n | isolate 与 intercept | `isolate(name, label)` 让子上下文中的 `name` 解析到另一个作用域(`context.ts:126`);`intercept` 给下面的插件附加服务配置(`context.ts:147`)。dsh 都没有使用(gateway 的 `rpc.intercept` 是另一个 API) | 新(派生) | 不加规则。键是服务名加作用域标签,isolate 就是对组件表做键重命名(`Derived.scoped`),所有对任意组件表陈述的定理都适用。重命名保持各定理对组件的假设(`scoped_bounded`、`scoped_total`、`scoped_rank`、`scoped_ind`)。只有一点变化:同一组件可以在多个作用域中同时运行,所以独立性要对同一服务名上任意两个组件的操作成立(`CoPairAny`)。intercept 是传给服务的数据,不影响生命周期 | — |
| o | 元层钩子(`internal/*`) | 有:`internal/get`、`internal/plugin`、`internal/update`、`internal/service` 等 | 范围外 | 这些是运行时自身的扩展点,不属于插件模型。其中 `internal/update` 拦下重启已在 l 中处理。dsh 只用 `internal/service` 清除缓存(`api/gateway/src/index.ts:245`) | — |
| p | 注销事件监听器 | 按 hook 身份注销,分发中途被注销的 hook 也跳过(`events.ts:328-337`)。这是 U4 搬进来的上游 #242;`87fda08`(2026-12-04,PR #9807)之前删除第一个回调相同的 hook | 新 | 按顺序比较时,按回调删除不是精确的逆(`EventBus.on_by_callback_not_witnessed`);忽略顺序时它是精确的逆(`Listeners.listeners_well_behaved`)。所以只有分发顺序会受影响:同一回调注册两次再注销一次后,剩下那一项的位置可能不对。现在两个 Cordis 都按 hook 身份注销,是精确的逆 | 已落实(上游与 dsh 都是) |
| q | 直接 dispose 子 fiber | 允许,且 dsh 大量使用。子 fiber 的 `dispose` 本身是登记在父 fiber 上的一个效应(`fiber.ts:292`),调用它会卸载子 fiber,并把这一项从父 fiber 的 disposer 列表中移除(`fiber.ts:548` 处登记、撤销时移除),父 fiber 不受影响。dsh 中的子 fiber 多数是在事件处理器里动态创建和回收的,例如按 agent 创建的提示片段(`context/file-reference-local/src/index.ts:84`)和作用域(`core/scope/src/index.ts:116`) | 分情况 | 模型里的 `PSpawn` 只对应插件**启动程序**中的 spawn。(1) 启动时 spawn 的子 fiber 若被直接 dispose,父 fiber 在一次执行里保留原生命期,在另一次执行里重新加载并重新 spawn,两次的终态不同,所以合流定理以 `SLInv` 排除这种情况;这在 Cordis 中同样成立,不是模型的人为限制。(2) 事件处理器里动态创建的子 fiber 由 `O-React` 建模(差异 k),可以单独 dispose,恢复精确性成立。模型中 `O-Dispose` 一个子 fiber 会在父 fiber 中留下失效的 spawn 项,撤销时什么都不做;Cordis 则直接移除该项。两者对恢复结果没有影响 | 不建议禁止。建议在文档中约定:启动时 spawn 的子 fiber 不单独 dispose;需要单独回收的子 fiber 在事件处理器或 `ctx.effect` 中动态创建 |
| r | 对服务内部条目的依赖 | dsh 用"监听注册事件加检查当前状态"手工实现,例如子 agent 工具等待名为 X 的提供者(`subagent/tool-subagent/src/index.ts:347`);见 [EMIT-AUDIT.md](../audit/EMIT-AUDIT.md) | 新(编码) | 不加规则。把每个条目当作独立的键(例如键 `entry X`):登记条目的插件提供这个键,等待它的插件把它声明为依赖。这样加载顺序由 `L-Begin` 保证(`begin_requires_deps`),卸载顺序由守卫保证(`provider_outlives`),都不需要新的证明。dsh 中手写的"监听加检查"写法本身仍不在模型内:它与激活顺序无关,但模型不跟踪事件回调里对依赖的判断 | 可考虑让插件以声明方式依赖服务内部的条目,由运行时负责加载顺序 |

### 2.1 上游 Cordis

上表是 dsh 的 Cordis。这里写演算与上游 `packages/core/src` 的差别,按 `8dece7f`(2026-12-21)只读代码核对,行号按 `8dece7f`(本地 `D:\cordis` 仍停在 `1d10b98`)。
只列上游与 dsh 的 Cordis 不同,或上游另有变化的条目;没有列出的条目上游与 dsh 相同,结论见上表。
此前对照过 `a6a38a0`(2026-11-06)与 `1d10b98`(2026-12-01);`1d10b98` 到 `8dece7f` 之间的变化在各行标出。下文的单独见证脚本在 `8dece7f` 上重跑过,difftest 没有(适配层要先跟上 VALIDATING 等变化)。
上游 #307 把 plugin 改名为 component,与演算的叫法一致;#461 把 `registry.ts` 改名为 `component.ts`;#415(12-06)删去了 `Component.provide`。
`8dece7f` 之后的 #503(`2fa9086`,2026-12-29,尚未发布)改了差异 c,只在 c 一行的末尾注明;其余各行没有对照它重新核对。

| # | 上游现状 | 对结论的影响 |
|---|---|---|
| p | 已修复:按 hook 身份注销(`events.ts:338`),分发中途被注销的 hook 也会跳过(`removed` 标记,#242) | 建议已落实。dsh 的 Cordis 从 U4 起也按 hook 身份注销(dsh `events.ts:328-337`);dsh `841f76d` 及以前按回调注销 |
| e | 仍然并发,按注册的逆序**启动**(`fiber.ts:789-791`,#296;#472 把 `DisposableList` 换成 `Set` 后仍是 `Promise.all`),注释约定互相依赖的效应放进同一个效应迭代器或服务;单个 `ctx.effect` 内部按 LIFO 串行(`drain`,`fiber.ts:203-245`)。dsh 的 Cordis 也按逆序启动(dsh `fiber.ts:742` 经 `DisposableList.clear()` 取逆序,rc.11 起如此) | 这是有意的设计,但最自然的写法不满足这个约定:子 fiber 不经 inject 就能读到父 fiber 提供的服务(`locate` 沿父链查找 `_provisions`,`reflect.ts:119-140`),它不在 `dependents` 中;provide 的 disposer 只让出一个微任务就把它从 `_provisions` 删掉(`reflect.ts:363-374`),子 fiber 的异步清理之后再读就会失败。按 LIFO 串行(模型的 `USpawn` 逐项等待)没有这个问题。`difftest/cordis/teardown-order.mjs` 在上游 `8dece7f` 与 dsh `9e7a095` 上结果相同(此前在上游 `1d10b98`、dsh `841f76d`、dsh `fcc0ad4` 上也一样)。三种写法在运行时都读得到服务;清理时,子 fiber 直接 spawn 或放在与 provide 分开的效应里,读取都抛 `cannot get property "svc" without inject`,只有放进同一个效应迭代器才读得到 |
| c | 不变:冲突在 provide 时抛错(`reflect.ts:356`)。`Component.provide` 原先只有类型声明、只用作 `Service` 的默认名字,#415 起连同默认名字一起删去,`Service` 的名字由构造参数给出(`service.ts:57-74`);组件现在完全不声明提供集合 | 建议不变,只是要先加回声明。上游与论文的 O-Insert(插入时拒绝相交的提供集合)仍不一致。上游也不检查依赖是否无环:一个组件 inject 只有它自己的后代才会提供的服务时,它永远停在 PENDING,不报错(进展定理以 `Hwf` 排除这种情况)。**#503(`2fa9086`)之后**:组件声明 `provide`,fiber 在加载前一次占住全部名字,重启、失败期间不放;撞名的后来者停在 PENDING,名字释放后自动加载(#358 由此修复)。与 O-Insert 的差别剩两点:撞名时等待而不是拒绝;依赖成环仍不检查 |
| m | 不变:`ctx.get` 提供者可用就返回,不检查 inject;提供者不可用时才看调用者或祖先是否提供、是否注入(`reflect.ts:289-299`,#428、#452) | 建议不变 |
| d | 不变:`check` 在通知时求值(`_resolveImpl`,`fiber.ts:954-963`,由 `_notify`、`_stage` 调用)。`[Service.check]`(`service.ts:14`、`:74`)仍在;loader 已由 spec、group、include 取代(#412),`8dece7f` 的 packages 里没有别处用它 | 结论不变;dsh 两种方式都没有用到 |
| l | `components.replace()`(`component.ts:315`)经 `fiber._replace`(`fiber.ts:618-635`)原地换组件,按新组件重新校验配置,清除失败、epoch 加一。**新(#398、#403)**:`update()` 与生命期串行,#194 因此关闭。**新(#474、#479、#482)**:配置校验并入生命期,可以异步;各请求并发校验,最新的有效请求胜出,早的以 `UpdateSupersededError` 拒绝(`fiber.ts:588-599`、`:841-853`);校验失败只拒绝这次请求,保留当前配置。已加载的 fiber 处理更新时进入 UPDATING(`fiber.ts:808-814`),fiber 的 `update` 事件(即 `internal/update`)cascade 的默认结尾仍是重启(`fiber.ts:818-820`);请求被接受时才 commit(`fiber.ts:841-853`)。#476 起卸载时挂起的请求以 `DISPOSED` 拒绝 | 模型不变:UPDATING 是 Active 的一段,被拦下的热更新不改变生命周期状态,没被拦下的是 `O-Restart`。模型外的路径:更新处理器抛错时,已加载的 fiber 直接失败(`fiber.ts:827-832`);#479 起初始配置或换组件后的配置校验失败,fiber 不经 LOADING 直接 FAILED(`fiber.ts:729-738`)。模型里只有加载中的失败 |
| h | 不变:异步迭代器在每步之间检查 epoch(`fiber.ts:1158`),在途的 `await iter.next()` 落地之后才退出,`finally` 里关闭迭代器(`fiber.ts:1166`) | 与 dsh 的 Cordis 相同,是 inertial 的,与模型一致(差异 h) |
| g | 不变:卸载先等全部 provision 的依赖者退出,再启动任何 disposer(`fiber.ts:779`);单个 provide 的 disposer 也等(`reflect.ts:363-374`)。单独撤销效应的路径上原有漏洞 #305(见下),已于 2026-12-06 由 #353 修复关闭:效应的包装留在所有者的列表里,直到它的清理完成(`fiber.ts:1048-1064`) | 整体守卫与模型的 `held` 一致。演算里到不了 #305 的状态(RULES.md);见 [SUGGESTIONS.md](../SUGGESTIONS.md) 第 1 节 |
| n | 服务查找在隔离边界停止(`reflect.ts:129-131`) | 与 `Derived.scoped` 的键重命名一致 |
| i | 失败的 fiber 经 `update()`(被接受时,`fiber.ts:690-693`)、`_replace()`(`fiber.ts:633`)恢复;依赖变化不清除失败。**新(#419,12-06)**:`restart()` 也清除失败并重新加载(`fiber.ts:569-575`),此前对失败的 fiber 不起作用。**新(#400)**:dispose 一个失败的 fiber 时清除失败(`fiber.ts:397`) | 与 `O-Reset` 一致;对失败的 fiber 调 `restart()` 相当于 `O-Reset`,`O-Restart` 仍只对应 Loading、Active 的 fiber 上的 `restart()`;dispose 之后条目被移除,对应 `LRemove` |
| a | **新(#398、#474)**:八个状态,多了 UPDATING 与 VALIDATING(`fiber.ts:54-71`)。UPDATING 与 ACTIVE 一样算可用(`isReady`,`fiber.ts:500`);VALIDATING 是加载前等待异步配置校验,不提供服务。#480 区分 liveness(`isLive`:LOADING、ACTIVE、UPDATING,`fiber.ts:492`)与 disposal(`isDisposed`,`fiber.ts:508`) | 四态的取舍不变,UPDATING 算 Active,VALIDATING 在加载之前,算 Inactive |
| o | **新(#368)**:fiber 的行为由创建者在创建时传入(`Fiber.Options` 的 `config`、`commit`、`dispose` 回调,`fiber.ts:165-174`),`internal/commit` 事件已删除;#479 又删去了 `internal/config` 与组件注册表的 `config` 事件,配置校验改由 `Options.config` 包装;`internal/update` 仍在(`events.ts:386`) | 仍在模型外。loader(现为 spec,#412)用这些回调,不再靠全局监听器(#369) |
| j | 不变(核对过代码,也做了实验):子 fiber 的 dispose 是父 fiber 上的一个效应(`fiber.ts:369-399`),它等子 fiber 的 `_inertia` 结束(`fiber.ts:394`),所以父 fiber 卸载完成前子 fiber 已卸载完;父 fiber 的其他 disposer 与它并发(差异 e) | 与 dsh 的 Cordis 相同(dsh `fiber.ts:292-325`)。实验见下文 |
| k | 不变(核对过代码,也做了实验):`effect()`(`fiber.ts:1014-1087`)把效应体 return 或 yield 的 disposer 收作子项,返回的 disposer 可单独调用,调用后从 fiber 的列表中删掉(`finalize`,`fiber.ts:1051-1052`),卸载时不再重跑 | 与 dsh 的 Cordis 相同(dsh `fiber.ts:446-548` 的 `removeWrapper`)。上游另有 `leak`(见 q) |
| q | **新(#370)**:`fiber.leak(dispose)`(`fiber.ts:1097`)把一个 disposer 从 fiber 上摘下,由调用者负责;原先 loader 用它在 group 之间转移条目,`8dece7f` 中 include 用它自己管理根 group 的处置(`include/src/index.ts:323`) | 模型没有转移所有权的操作(EXTENSIONS.md 2.6) |

**j、k 的实验**(`difftest/cordis/parent-child.mjs`)。在上游 `8dece7f` 与 dsh `9e7a095` 上跑出相同的结果:父插件先登记效应 early,再 spawn 一个清理要 50 ms 的子插件,再登记效应 late;dispose 父插件时 late、early 先撤销(逆序启动、不等子 fiber),子 fiber 的清理完成之后父插件的 dispose 才兑现。`ctx.effect` 返回的 disposer 单独调用后只撤销这一项,父插件卸载时撤销其余的、不重跑它。

**#305。** `difftest/cordis/effect-inflight.mjs` 照 #305 的复现写,只把文件描述符换成一个"关闭"标记。上游 `1d10b98` 复现:依赖者的清理还在途,提供者就关了服务;`8dece7f`(#353 修复之后)不复现。dsh 的 Cordis 不复现,dsh `9e7a095`、`841f76d`、`fcc0ad4` 都一样:dsh 在 `c5b1a79`("harden lifecycle ownership foundation")里让 `ctx.effect` 的包装留在所有者的列表里,直到它的异步清理完成(dsh `fiber.ts:513`、`:548`),所有者卸载时就会等它。这可以作为给上游的修法。

**difftest。** 长度不超过 4 的编排脚本,在上游 `1d10b98`、dsh `841f76d`、dsh `fcc0ad4` 上各跑一遍(269 799 个用例),结果都只分歧于差异 c、e,5 组,每组用例数也相同。先要改适配层:上游 #401 把 `_error` 改名为 `_failure`,#398 加了 UPDATING。改之前,上游多出 16 组假分歧。

## 3. 形式化的结构性决定

### D1 状态与效应:结构性限定
- 状态 = 注册表 × 服务绑定。每个绑定带有 provision 编号、owner 和服务状态;
  服务状态被 provider 和依赖者共同操作。
- **所有跨组件共享的可变状态都是某个服务的状态**,不设单独的环境部分。
- 组件放在状态之外的程序表里,fiber 只记组件编号。
- 插件模型 = 服务操作上的程序(论文 Def 30)。程序看不到状态,只能通过操作结果决定下一步;
  限定性由解析规则保证:能解析到的键只有声明的依赖与自己已经提供的键,越界的操作在运行时失败
  (`EUnresolved`、`EConflict`)。

### D2 程序、注册、累加器
- 程序是归纳类型 `Prog`,构造子有:`Op` / `Provide` / `Spawn` / `Fail` / `Done`。
- 名字和 provision 编号由规则层分配,程序不接触。
- 累加器是撤销项的列表,按 LIFO 逐项撤销。单独撤销的效应用子 fiber 表示(见 k),不需要树。
  通过解释函数 `⟦·⟧`(`Bridge.denote`)与 §3.1 的代数衔接:程序解释为存储上带见证的效应函数,
  每个操作步、provide 步是它的一段,撤销项是这一段的逆(`Bridge.op_stage`、`op_undo` 等)。

完整规则见 [RULES.md](RULES.md)。

### D3 步骤:带标签的确定性单步
`step : State → Label → option State`。

### D4 名字
名字取 `nat`,由全局计数器分配。合流定理在重命名意义下成立。

### D5 等价
- 服务状态从一开始就用 setoid(≃)。
- 控制字段用严格相等。
- §3.1 与 §3.4.1(`Twisted.v`、`EffectFun.v`、`Independence.v`)仍用严格相等。`Bridge.v` 给出 setoid
  与部分函数下的读法(定义 36、引理 38 的核心:⋄ 与按结果的组合保持见证),取 ≃ 为相等、函数为
  全函数时退回定义 8。定理 43 的 setoid 版本没有做:演算的恢复与合流不经过它,
  而是直接以操作级的假设证明(`Recovery.v`、`ServiceSeq.v`)。

### D6 并发与原子性(设计;两段式运行时已形式化)

**形式化的部分(2026-12-02)。** `prepare`/`commit` 形状的运行时对演算的模拟已证([`theories/TwoPhase.v`](../../theories/TwoPhase.v)):落地即 `L-Step`,放弃即 `L-Divert`,准备与丢弃过期的标记不动演算状态,所以汇总定理的安全、活性、恢复各层对两种策略都成立。有界模型 [tla/](../../tla/README.md) 给出两个反例:`L-Begin` 拆成读与提交而提交前不复查目标,违反良构性第 4 条(下文的 TOCTOU);并发撤销同一 fiber 的项,违反恢复(差异 e)。服务一侧的逻辑原子性(下文的三条)在 [checker/linear.mjs](../../checker/README.md) 里测:并发历史里混入提交时监听器与回调的重入读写、介质写失败,判定可线性化;对照组分别抓到违反第 1 条与第 2 条的实现,dsh 的 storage-domain 表与 credentials-local 都通过(2026-12-02 前后的 dsh master,未在 9e7a095 上重跑);守卫在有堆、有并发的实现里的安全性曾在 Iris 中单独证过(`iris/Guard.v`,已删除,见提交 5e5c0b8)。Iris 中的原子三元组与对 Cordis 本身的精化仍未做。

精化之前的第一步是差分测试([difftest/](../../difftest/README.md)):在真实 Cordis 上记下事件,在抽取出的 `step` 上重放并比较状态;
那里的事件到标签的映射表就是精化关系的草稿。目前只在差异 c 与 e 处对不上。

**现状。** 演算考虑的是交错并发:每个服务操作是一个原子步,不同 fiber 的步任意交错,调度不在演算之内。
恢复精确性("不论其他 fiber 同时做了什么")和合流("不同调度的终态一致")都是关于交错的定理。
单个 fiber 内部串行 LIFO(差异 e)。"操作是原子步"是演算的**前提**,目前由 EDSL 强制:
插件体是生成器,每个 `yield` 是一个原子操作,操作内部不 `await`(差异 h,[EDSL.md](../../edsl/EDSL.md))。
真实 Cordis 不强制这一点,启动函数中可以任意 `await`(上游 8dece7f `fiber.ts:1140-1166`,dsh 9e7a095 `fiber.ts:401-422`)。

**不考虑并行。** Cordis 运行在 Node.js 上,用户代码单线程,服务状态是普通 JS 对象,不在 worker 之间共享。
JS 的 CAS(`Atomics.compareExchange`)只作用于 `SharedArrayBuffer` 上的整数数组,这里用不到。
若将来服务跨线程共享,"操作是原子步"就是要求服务操作可线性化,下面的逻辑原子性规格原样适用。

**把前提变成服务的义务:逻辑原子性。** 服务操作 `run a t` 本来就是抽象状态上的原子动作。
要求每个操作**相对抽象状态 S/≃ 逻辑原子**(TaDA、HOCAP、Iris 的原子三元组;逻辑原子性蕴涵可线性化):
操作有唯一的线性化点,在那一点按 `run` 作用于 S,线性化点之外对 S 没有可见效果;它给出的逆 g
同样逻辑原子(撤销时施加 g 是演算中的一步)。在 Node 中这归结为三条可检查的条件:

1. 每个操作对 S 的修改集中在**一个同步片段**里。JS 按 run-to-completion 执行,同步片段天然原子。
   片段之前若有 `await`,提交前用版本号做乐观校验;比较和写入在同一个同步片段中,这就是单线程下的 CAS。
   典型的错误是先读状态、`await`、再按旧值写回(丢失更新)。
2. 操作执行期间**不调用会重入同一服务的回调**。单线程下干扰的来源不是别的线程而是同步重入:
   回调在操作中途对同一服务发起操作,线性化点就不唯一了。有序事件总线的分发**返回**回调列表而不调用它们
   (`Services/EventBus.v`),正好避开重入;若 `emit` 在操作内部直接调用监听器,应拆成"取快照"(原子步)
   和"逐个调用"(之后进行),或让回调发起的操作排队。
3. 给出的逆满足同样两条。

不用锁:按键串行的异步互斥锁一旦跨 `await` 持有,可能与生命周期的两处等待(卸载守卫 `held`、`USpawn`)
形成演算看不到的死锁。

**能得到什么:精化。** 若每个操作都逻辑原子,真实执行中一个操作在线性化点之前对演算而言"这一步还没走",
到达线性化点就是一次 `L-Step`,所以每个真实执行对应演算的一个执行。保持性、顺序、恢复精确性、合流这些
安全性结论因此适用于真实的 Cordis 代码,而不只是 EDSL 生成的代码。最终定理的义务分成三方:

| 角色 | 义务 |
|---|---|
| 服务作者 | 相对 G 可撤销、可合流;操作和逆都逻辑原子 |
| 插件作者 | 有秩、相遇受控、完整提供(合流已不要它,只给故障隔离与不自己造成的失败);有界用于步数的数值界(`ReachCost`、`ReachFiber`)与按闭包的活性(`LiveLoc`),扩展中还有 `Ext/Rewind.v` 的不变式 |
| 运行时作者 | 每条控制规则在一个同步片段内完成(见下) |

逻辑原子性对服务的和封闭(状态不相交),所以和 `Compose.v` 一样,每个服务可以分开证明。

**在途操作。** 允许操作内部 `await` 之后,我们删掉的"在途迭代落地"分支(差异 h,论文 `L-Divert` 的第二种选择)会回来:
操作 a 在 `await` 时 `target` 改变,a 随后到达线性化点并提交。这时有两种处理:

- **落地**:a 照样提交,撤销项进入累加器,fiber 之后再进入 Unloading。论文 §4.4 说异步宿主只能这样做
  (inertial),Cordis 也正是这样做的(2.1 节 h:在途的 `iter.next()` 返回后先收下逆,再检查 epoch)。
  私有 fork 的 freer 线也取落地:核心等 `apply` 返回才处理放弃,这期间 fiber 仍在 Loading、照收效应,
  `4.0.0-rc.16+fork.8`(`8a9bd23`)起把这一段露成 `Load.settling`。它为真,就是演算里的"fiber 在 Loading、
  `target_is` 为假":`may_step` 对非 `Done` 的步放行,对 `Done` 不放行。`@cordisjs/freer` 的 `acquire` 在这段里
  把落地的获取登记进这次加载(这一步的 `L-Step`),程序不再往下走,之后由卸载按后进先出撤掉(`L-Divert` 与卸载)。
  演算允许落地任意多步,fork 只落地在途的一步,是演算执行的子集(edsl/FREER.md 第 35 节;
  这个子集关系与资源精确性证在 `errors/theories/Settling.v`)。
  演算覆盖它:`L-Step` 只在收尾(`Done`)时要求 `target n = ω`,其余各步在 target 变化后照样可走,
  这一步就是 a 的线性化点;之后 `L-Divert`。证明上只有终止要改度量:target 已转向的 Loading fiber
  记作"放弃后卸载所需的上界加上剩余步数"(`Termination.mu`;良基的版本让层级的下降来付这笔账,`TermWF.muW`、`Reselect.muR`);
  其余元理论(保持性、顺序、恢复、进展、合流)的证明都不依赖这条前提。
- **放弃**:在线性化点处检查 epoch,提交与"这个 fiber 是否已被放弃"的检查在同一个同步片段中,
  已放弃就返回 `None` 而不提交。被放弃的操作在演算中根本没走这一步,同样是演算的执行。它还让
  `L-Divert` 可以立即执行,不必等在途 IO 完成。两个 Cordis 都不这样做:它们在两次迭代**之间**检查 epoch(上游 8dece7f `fiber.ts:1158`,dsh 9e7a095 `fiber.ts:417-418`)。

两种都在演算之内,运行时取哪一种都不影响各定理;下面 `prepare`/`commit` 形状取的是"放弃"。
在可选依赖扩展中,`X-Step` 仍要求在场集未变(`fresh`):在场集变化之后的落地还不在扩展之内(EXTENSIONS.md)。

**运行时一侧:控制层也要原子。** 规则会读写全局的 B 和 F,这些步骤本身必须原子,否则有 TOCTOU 竞态:
依赖者 `L-Begin` 读到 `visible k = ι`(提供者仍 Active);提供者随即进入 Unloading,守卫 `held`
发现还没有 fiber 解析到 ι,开始撤销并删除绑定;依赖者再写入 ω(k) = ι,违反良构性第 4 条。在 Node 中只要每条规则
在一个同步片段内完成即可。`L-Step` 不必整步原子:累加器归 fiber 独占,解析出的绑定由
`provider_outlives` 保证不会被删,所以只有中间那次服务操作需要原子。

**推论。**

- **异步初始化**(EDSL.md 6.2 的第 4 条,如 dsh-pet 先下载 Electron 再登记):只要登记是唯一的线性化点,
  就合法。恢复精确性和安全性照样成立;合流不再成立,除非外部读取是确定的,因为外部数据决定了操作参数
  和程序分支,"理想轨迹只由程序和初始状态决定"(`Episode.v`)这一步断了。
- **`Promise.all` 的判据**(差异 e):每个撤销原子,所以并发执行一个 fiber 的 disposer 等于按某个排列
  依次施加这些逆。对一个 fiber 的撤销项用 `Promise.all` 是正确的,当且仅当这些逆以任意顺序施加的结果
  都 ≃;撤销独立第 2 条(逆两两可交换)是它的充分条件。
- **由构造保证。** 服务操作可以设计成两段:

  ```ts
  interface Op<S, D, O> {
    prepare(signal: AbortSignal): Promise<D>;                   // 可以 await,不碰 S
    commit(s: S, d: D, tok: Tok): Maybe<[S, (s: S) => S, O]>;  // 同步、纯函数,就是 run
  }
  ```

  运行时 `await prepare`,然后在同一个同步片段中检查 epoch 并执行 `commit`。`commit` 就是 `run`,
  外部数据 D 并进操作参数,线性化点由运行时保证唯一,服务作者不需要懂 Iris。这与"程序是归纳类型,
  程序只经解析规则碰服务"(D1)是同一条原则。

**得不到的。**

- 外部 IO 的活性:`prepare` 可能永远不返回;终止定理只说生命周期步不会无限进行。
- 外部数据下的合流(见上)。
- 外部世界的恢复:`prepare` 中起的子进程、写的文件仍只能靠 `resource` 原语保证不泄漏(EDSL.md 6.2 的第 1 条)。
- 真并行下的活性:Iris 的原子三元组只给部分正确性;服务实现内部的锁与生命周期等待组合可能死锁,
  需要公平调度与无锁的服务操作。

## 3.1 与论文的逐条对照

"关系"一列:**忠实** = 按论文的陈述证明;**改写** = 对应物形式不同,见右列;**更强** = 在论文的前提下推得出论文的结论,
且前提更弱或结论更强;**更弱** = 反过来,论文的结论推得出这里的;两头不可比的算改写;**部分** = 只做了其中一部分,见右列;**未做**;**无对应** = 证明路线不同,用不到;**不采用** = 有意不做,理由见右列。

| 论文 | Rocq | 关系 | 说明 |
|---|---|---|---|
| §3.1 定义 1–定理 16 | `Twisted.v`、`EffectFun.v` | 忠实 | 严格相等、全函数 |
| 定义 17–18(效应迭代器) | `Calculus.v` 的 `Prog`;`Bridge.denote` | 改写 | 程序是迭代器的语法形式,每个操作、provide 是一段;解释时读成效应函数 |
| 定义 19–20(余效应上下文,get/set) | `Calculus.v` 的 `binds` 与 `PProvide`;`Bridge.setk` | 改写 | 演算中由绑定承载;`setk` 是定义 20 的 `set` 本身 |
| 定义 21–22(规格,notify) | `Calculus.target`、`visible` | 改写 | 分类函数 notify 本身未形式化,由 target 的变化驱动规则 |
| 定义 23(两种实现) | — | 未做 | |
| 定义 24–25(isolation) | `Derived.scoped` | 改写 | 键重命名,不设 realm 表;与 4.4 节 Isolation 扩展把键读成 (k, realm) 对是同一思路 |
| 定义 26–27(interception) | — | 未做 | 视为传给服务的数据 |
| 定义 28(Γ∞) | — | 不采用 | 演算状态取代:Σ 加 fiber 树,累加器是一阶的撤销项列表。∂-塔不必要,Γ∞ 的定义本身也有问题,见 3.2 节 |
| 定义 29(键上的余效应) | `Service.v` | 改写 | 全系统一个服务 Σ(多个服务用 `Compose.Sum` 组合);操作多一个令牌参数;≃ 作为服务的参数给出 |
| 定义 30(经上下文的迭代器) | `Bridge.denote`、`pbind_witnessed` | 改写 | 按结果选后续(式 (32))读成效应函数上的组合 |
| 定义 31、引理 32(测试,不可区分) | `Observe.v` | 改写 | 论文把 ≃ₖ 定义为不可区分;这里 ≃ 是参数,证明良好服务的 ≃ 包含于不可区分,不可区分是最粗的容许等价;另有 `bus_no_commute` |
| 定义 33(上下文的 ≃) | `Bridge.store_eq` | 部分 | 只取 S = K,不设相对于键集的 ≃_S |
| 定义 34、36、37,引理 35、38、39 | `Bridge.PWitnessed`、`pdiamond_witnessed`、`pbind_witnessed`、`denote_witnessed` | 部分 | 只取 S = K 的效应函数;⋄ 与按结果的组合保持见证已证;引理 39 只取 S = K:每个程序的解释都带见证(`denote_witnessed`) |
| §3.4.1 定义 40–定理 43(效应独立) | `Independence.v` | 忠实 | 对效应函数陈述(论文对迭代器陈述);严格相等;定理 43 的 ≃ 版未做(演算不经过它) |
| 定义 44(键可交换) | `Bridge.PaperIndep` | 改写 | `Maybe` 读法,多"不改对方定义域";只在生成元上要求 |
| 定理 45 | `Bridge.distinct_keys` | 忠实 | |
| 定义 46(带见证的余效应) | — | 无对应 | 论文要求每个键都可交换;这里只要求可能相遇的操作对的性质(见定理 68 一行) |
| 定理 47 | `Bridge.lone_denote`、`paper_confhyps`、`paper_hind` | 改写 | 不经迭代器的独立性(定义 42),由定义 44 推出撤销独立与可交换;合流档另要良好性、`UniformInv`、`TokIrr`,恢复的假设不要;程序的解释与单独激活一致(`lone_denote`) |
| §4.1–4.2(组件、fiber、规则) | `Calculus.v` | 改写 | 重新设计,差异见第 2 节(a、a′、b、e、g、h、i、j、k、l、q) |
| §4.2.1 定义 52(实例化) | `PSpawn`、`USpawn`、`L-RetireChild` | 改写 | 两边都把实例化子组件当作效应,逆让子 fiber 退役。不同在父 fiber 等不等:论文的 O-Retire 无条件,父 fiber 不等子 fiber 离开("The parent is not made to wait");这里跟 Cordis,父 fiber 撤到 `USpawn` 时等子 fiber 被移除(差异 j)。论文把 group、include 写成建立在定义 52 上的普通组件(§5.2.1),与上游 #369 的方向相同 |
| §4.4 Asynchrony | `Calculus.v` 的 `L-Divert`、`L-Step`、`may_step` | 更强 | 论文:异步宿主是 inertial 的,只取 `L-Divert` 的落地一支,且只落地一次迭代。这里落地是 target 变化后的 `L-Step`(收尾的 `Done` 除外),可以落地任意多步,放弃仍随时可用,所以 inertial 的执行和同步迭代器跑完的执行都在演算中。私有 fork 的核心 `4.0.0-rc.16+fork.8`(`8a9bd23`)把"target 已转向、还没到 `Done`"这一段露成加载句柄的 `Load.settling`,freer 的 `acquire` 在这段里落地在途的一步、不再往下走,也是 inertial 的。见差异 h 与 D6"在途操作" |
| §4.4 Failure | `PFail`、Inactive(ξ)、`O-Reset` | 改写 | 论文把失败作为扩展,这里在核心中(差异 a、i)。两边都不让失败的 fiber 自行重入,失败也不传给父 fiber。合流两边都排除失败的 fiber:论文说一种调度可能让某个 fiber 失败、另一种让它完成;这里 `dynamic_confluence`、`static_assembly` 以终态没有失败的 fiber 为前提(`Summary.v` 第 4 条)。重试:论文是修订(退役、移除、重新插入),这里是 `O-Reset` |
| §4.4 Isolation | `Derived.scoped` | 改写 | 论文把键读成 (键, realm) 对,规则与 §4.3 的结果照搬;这里是对组件表做键重命名,同一思路。两边都不覆盖在运行中改 realm(论文把它算作修订) |
| §4.4 Configuration | `O-Restart`;`O-Dispose` 加 `O-Insert` | 改写 | 论文中修订是规则的组合,以定理 80 约束终点;这里重启是一条规则(差异 l),换配置是撤掉旧组件、插入新组件,在新名字上进行。合流在重命名意义下成立,用新名字不影响结论 |
| 引理 59 | `Ordering.fiber_step`、`Same` | 部分 | 第 (2)(4)(5) 条:一段生命期内 ω 不变,π 与组件不改写 |
| 引理 61(等变性) | 规范名(`SpawnConf.v`) | 改写 | 合流在重命名意义下陈述 |
| 定义 65(独立的迭代器) | `CoPair` 与合流档 | 改写 | 只对可能相遇的操作对提出假设 |
| 引理 60、62、66、67、78、79 | — | 无对应 | 恢复用影子存储,合流用不动点唯一性、理想轨迹与规范名;不需要"每次执行两两独立"(引理 66) |
| 定理 64(保持性) | `Preservation.preservation` | 更强 | 不变式 10 条,论文 4 条 |
| 定理 68、推论 69(恢复精确性) | `Recovery.recovery_exact`、`Runtime.effect_exact` | 更强 | 论文经定义 46 要求每个键可交换;这里只要求可能相遇的操作对撤销独立,不要求前向可交换;覆盖运行期效应 |
| 定理 70(顺序) | `Ordering.v` | 改写 | 第 3 条:表项存在(`provider_outlives`),值只被声明或提供该键的 fiber 的操作或其撤销改变(`value_moves`,论文说"声明该键");另有更强的 `unload_waits` |
| 定理 71(解析一致) | `Ordering.step_coherent` 等 | 部分 | 只对应式 (58);每一步都按承诺视图执行;只有收尾一步要求 target 与它一致,落地的步不要求(差异 h) |
| 定理 73(进展、终止) | `Progress.progress`、`TermWF.termination_wf`（论文形式 `termination_of_wf`） | 改写 | 进展的前提与论文相同(≺ 无环);终止的前提与论文不可比,定量界的常数更大。定量界在 `ReachFiber.fiber_bound`:S(n) ≤ Cy·(V(n)+2) + 2(A−Kb),Cy = 3Kb + 4 是一个加载周期,比 K+3 大是因为卸载按撤销项逐步走(每项一步、子 fiber 两步);多出的一个周期与 2(A−Kb) 付起点处没走完的周期(A 计入反应压入的项);V(n) ≤ 1 + Σ_{m≺n} S(m) 与论文相同(`turns_pre_le`、`fiber_pre`);数值界要程序有界(`Kb`),逐 fiber 的界与递推不要秩,只要组件不在自己之上;终止只要一个沿 provision 与 spawn 边递增且有上界的秩(代替论文的 ≺ 无环与名字有限),不要程序有界(`TermWF.termination_wf`,论文要 len ≤ K) |
| 定义 76(完整提供) | `TotalProv` | 改写 | 合流档下的合流不要;单看控制层、静态预测 `predict_static`、归因链与几条局部结果要它 |
| 引理 75、77(支持集) | `Confluence.fix_unique`、`active_iff` | 部分 | 只在无 spawn 的控制层;有 spawn 时由规范名对应 |
| 定理 80(1)(规范形) | `Dynamic.static_assembly` | 更弱 | 只断言终态与静态组装一致,不构造按 ⊲ 排列 episode 的执行;静态组装能否无失败地到达 quiet 作为前提 |
| 定理 80(2)(合流) | `Dynamic.dynamic_confluence`、`dynamic_agree` | 部分 | 编排可任意穿插(论文同);只要留下的组件相同,`dynamic_agree` 允许输入不同,也不要完整提供(定义 76);只 dispose 根 fiber(论文允许对任意 fiber 用 O-Retire);终态没有失败的 fiber,同论文 4.4 节;不含 `O-React`。含反应的版本是 `ReactConf.react_agree`,以留下的反应相同为前提;单次执行中哪些反应留下见 `ReactSurv.react_survival`;反应都在静止时送达时,输入相同即合流(`ReactTwo.two_agree`),只要求上游静止则不成立(`ReactRace.upstream_race`) |
| 4.4 节 Failure、Configuration 段 | `O-Reset`、`O-Restart` | 改写 | 论文中重试与重启是规则的组合(退役、卸载、移除、重新插入);这里各是一条规则 |
| — | `O-React`;`Runtime.v` | 新增 | 论文没有的规则及其元理论 |

## 3.2 定义 28 与 ∂-塔

论文 §3.1 在定义 2 之后迭代 ∂Γ ≔ Γ × (Γ → Γ),得到塔 Γ, ∂Γ, ∂²Γ, ⋯;§3.3.1 的定义 28 把它收成
Γ∞ ≔ μΓ. Γ × (Γ → Γ) × Σ,说这样"把 ∂-塔统一成一个自相似的类型",并用这个递归结构表达上下文的层级
(§3.3.1 "Hierarchical composition";§5.1.1 说子效应的 dispose 挂到父累加器上"就是 ∂²Γ 的递归结构";
§5.1.3 说 `fiber.parent` 构成的层级"就是 Γ∞ 的递归结构")。这个塔来自 Koishi 文档中更早的一篇文章
(《可逆的插件系统》,koishi.chat/zh-CN/cookbook/design/disposable),那里写作 C_{n+1} = C_n × (C_n → C_n),称为"高阶资源"。

**塔不必要。**

1. 逆始终作用在底层状态上。卸载要撤销的是对世界的修改(关端口、注销监听、撤掉 provide),都是 Γ → Γ。
   层级只决定这些逆按什么顺序运行,不需要某个逆去作用在另一个累加器上。
2. 论文举的 ∂² 例子是一阶的。父层对子层只是**运行**它的累加器,而不是**编辑**它;父累加器多出的一项
   "调用子层的 dispose"仍是 Γ 上的函数。只有父层的逆去改写子层的累加器时才真正需要 ∂²,而恢复从不需要这样做。
3. 第二层的累加器没有新信息。若 g ∘ f = id,则 track(g, f) 就是 track(f, g) 在 ∂Γ 上的左逆:
   track(g, f)(track(f, g)(γ, φ)) = (g f γ, φ ∘ g ∘ f) = (γ, φ)。第二层的逆可由第一层机械得到;
   recover₁ 已经回到初始状态,第二层只是另把累加器清回 id。
4. Cordis 中编辑累加器的操作有三类:直接调用某个效应的 disposer(子 fiber 的 dispose 是其中一例)时,
   清理结束后把它从所属 fiber 的列表删掉(差异 q;上游 8dece7f `fiber.ts:1048-1064`,dsh 9e7a095
   `fiber.ts:513-529`、`:548`);嵌套效应收下子 disposer 时,把它从 fiber 的列表移到外层效应自己的列表
   (上游 `fiber.ts:1182-1185`,dsh `fiber.ts:476-479`);上游另有实验性的 `fiber.leak()`,把效应摘出
   自动撤销(`fiber.ts:1097-1100`)。都是记账,没有一种是父层的逆去改写子层的累加器,没有人撤销它们。
5. 本仓库不用塔:状态是 fiber 注册表加服务绑定,每个 fiber 的累加器是撤销项列表,`USpawn` 只是指向子 fiber
   的引用(D2)。恢复精确性和合流都照样成立。

需要的是**累加器组成的树**,不是**函数空间的塔**。

**定义 28 本身的问题。**

- (a) 按 μ 读是空类型。右边每个值都要含一个同类型的更小的值,没有基本情形;X ↦ X × A 的初始代数是 0。
  论文在 §3.3.2 又说递归类型上的各条款"按余归纳读",那是 ν 的读法,与 μ 不一致。
- (b) 在 Set 中只有平凡解。Γ 出现在函数空间的左侧(负位置),函子不是严格正的,初始代数和终余代数都不存在。
  直接解 X ≅ X × Xˣ × Σ:若 |X| ≥ 2,由 Cantor 定理 |Xˣ| > |X|,矛盾;若 |X| = 1,则 |Σ| = 1。
  所以只要 Σ 不平凡,唯一解是空集。非平凡解要走 Scott 的 D∞ 构造(带 ⊥ 的 cpo、连续函数、嵌入-投影对的逆极限),
  而 §3.1 用的是全函数和严格相等,论文没有做这套域论。
- (c) 塔是线性的,层级是树形的。∂ⁿΓ 每层只有一个累加器,Γ∞ 的"当前状态"分量也只容纳一个嵌套的 Γ∞;
  一个父上下文下有几个各自增减效应的子插件,两者都表达不了。定义 28 把嵌套深度(父子关系,应是树)和
  函数空间的阶(在效应上下文上的效应,用不到)混在了一起。

**替代。** 把逆限定在固定的 Σ 上,层级写成严格正的归纳类型:

    Ctx ≔ Σ × T,  T ≔ μT. List((Σ → Σ) + T)

T 是玫瑰树,每项要么是 Σ 上的逆,要么是子上下文;Σ 不参与递归,Σ → Σ 不构成负出现,μ 良定义。
恢复是按 LIFO 遍历这棵树。这基本就是本仓库演算的状态,只是把 `USpawn` 的引用换成了内联的子树。

## 4. 路线

主线 R0–R7 都已完成，各阶段的产物见 [ROUTES.md](../ROUTES.md) 第 1 条。此后的路线与状态以 ROUTES.md 为准，调研课题的状态以 [research/README.md](../research/README.md) 的课题排序为准。

## 5. 待定问题

**已定:用户编写的 `ctx.effect` disposer 的信任模型。** 与论文一致:信任作者,运行时不检查。
论文 §5.1.1 说,逆是否撤销了它所伴随的效应,是组件作者的义务,运行时不验证;键上发布的操作是否可交换(定义 46 的见证)同样不检查,是提供该键的组件的义务;义务的边界在 §6.1 划定。
这里的对应:模型中的逆都由服务操作给出,所以这项义务落在服务作者身上(`Summary.RevertibleU`:组件体里出现的操作良好、`G` 相关的操作撤销独立)。用户直接写的 disposer 不在模型内,disposer 失败也越过边界(差异 f)。

1. 建议 c、e、m、p 什么时候、以什么形式反馈给 Cordis?(次序与形式见 [SUGGESTIONS.md](../SUGGESTIONS.md) 第 6 节;e 的默认串行作者已拒绝,见同文第 4 节。)(e 与 D6 的 epoch 检查现在有 TLA+ 的最短反例可附,见 [tla/README.md](../../tla/README.md);m 有 `checker/scan.mjs` 的未注入读取清单。)
2. D6 的精化定理(逻辑原子的实现精化演算)是否形式化,以什么形式:在 Iris 中给原子三元组,
   还是只对 `prepare`/`commit` 形状的运行时证明它实现 `step`?Cordis 的 `emit` 是否在操作内部调用监听器,
   需要核对。(部分已定:后一种已做,`TwoPhase.v`;前一种只做过守卫一项(`iris/Guard.v`,已删除,见提交 5e5c0b8)。`emit` 一问已核对(上游 `1d10b98`;`8dece7f` 相同,`events.ts:189-203`,#478 起 `ctx.emit` 弃用,改在具体服务的 `EventEmitter` 上 `emit`):`ctx.emit` 在调用者的栈上同步调用全部监听器(`events.ts:119-133`),所以服务操作里发出的事件,其监听器在这一步之内运行;#396 起一个监听器抛错不再挡住后面的监听器,全部跑完后合成 `AggregateError` 抛出;监听器返回的 promise 不等待。)
