# 扩展点与可撤回的累加:贡献模型的文献定位

2026-12-01。对照对象:贡献模型([docs/extensions/OPLIB.md](../extensions/OPLIB.md),服务状态 (F, C),插件只有 `Read` 与 `Put c`,
宿主经 `view : F × Multiset C → R` 读含义)与贡献键([docs/extensions/CONTRIB.md](../extensions/CONTRIB.md))。Rocq 一侧是
`Services/FrozenContrib.v`、`TokenContrib.v`、`Contrib.v`、`ContribConf.v`、`ContribOrder.v`。对照的特征:
F1(撤销日志)、F5(共享服务)、F9(合流)、F10(热重载)。文中 Rocq 名字都在 `theories/` 下 grep 过。

这是 [recheck.md](recheck.md) 1.5 节说的"待写的小报告"。不重复已有的内容:OSGi DS 与 DI 的装配见
[components-dsu.md](components-dsu.md),OSGi 服务排名、Guice、冲突作为值见 [hygiene.md](hygiene.md),
LVars 的 quasi-determinism 与失败见 [failures.md](failures.md),按到达序的可撤回折叠见
[retractable-folds.md](retractable-folds.md)。

简短的回答:

1. **贡献是声明式数据时最接近贡献模型,但读贡献的是插件,不是宿主。** Eclipse 的 `plugin.xml` extension、
   VS Code 的 `contributes`、IntelliJ 的 `<extensions>` 都是数据,宿主不运行插件代码就能读到。但这些系统里读全部贡献的是
   **扩展点的所有者**,它本身是一个插件,可以把贡献缓存起来。于是动态卸载时,"撤回"变成了所有者的义务:Eclipse 要所有者
   自己监听 `removed` 并清理,IntelliJ 要求 dynamic 扩展点"每次使用时重新枚举,不保存扩展实例"。贡献模型把 view 交给宿主、
   让插件读不到 C,相当于把扩展点所有者收归宿主,这条义务就消失了(`frozen_host_view_respects`)。
2. **顺序都以优先级为主键,并列时多数按注册次序决胜。** IntelliJ 的 `order`(first/last/before/after,文档说多个 `first`
   不保证)、tapable 的 `stage`(同 stage 按注册次序)、Emacs 的 `depth`(同 depth 按 `add-hook` 的先后)都依赖历史。
   Eclipse 的 `getExtensions()` 对顺序不作任何承诺。VS Code 菜单按 group 名字典序加 `@<number>` 排,是声明数据的函数,
   但同序号并列时怎么排,文档没写。没有一个系统像 `chain_perm` 那样用含贡献者标记的全序决胜。
3. **卸载时的撤回有四种做法,没有一种是按构造精确的。** Eclipse 交给消费者(dynamic-aware);IntelliJ 由宿主按
   `Disposable` 树和服务自动清理,再**事后检查**插件的类加载器能否回收,回收不了就要求重启;VS Code 禁用或卸载扩展后
   重启整个扩展宿主,相当于每次都退回静态组装;Emacs 的 `unload-feature` 从 `-hook` 变量里删掉该库**定义的**函数,
   并且拒绝卸载被别的库 `require` 的库。IntelliJ 与本仓库的"恢复精确性"最近,但它检查的是"没有残留引用",
   是可达性,不是"服务状态等于影子执行"。
4. **`TokenContrib` 精确对应的是 U-Set,不是 OR-Set 的删除。** recheck.md 1.5 说 OR-Set"几乎就是" `TokenContrib`,
   要修正:OR-Set 的 `remove(e)` 删除源端观察到的、`e` 的**全部**标记,是按值的批量删除;`TokenContrib` 只撤回自己的那一个令牌。
   后者与 Shapiro 等人的 U-Set(元素唯一、删除在加入之后)作用在 (令牌, 条目) 对上相同。按值删除的问题在 Emacs hook 上
   表现得更严重:hook 是集合(`equal` 去重,`equal` 删除),两个包加同一个函数,一个包删掉它,另一个包的也没了,
   在可达状态上就出错;多重集加 `remove_first` 只在不可达状态上出错(`equal_puts_not_revert_independent` 对
   `frozen_revert_after`)。
5. **可借的元理论在"可达状态"这一点上。** CmRDT 的交换性(RR-7687 定义 2.6)只在"可达、且两个更新都可用"的状态上要求,
   删除的前置条件靠因果交付保证;Gomes 等人在 Isabelle 中的收敛定理也是"同一集合、无重复、与 happens-before 一致、
   并发操作交换,则结果相同"。这正是 `RevAfter` 的形状,不是 `RevertIndep`。所以 CRDT 文献对本仓库最直接的帮助,
   是给"恢复定理改用 `RevAfter`"(recheck.md 第 3 节)提供证明骨架。LVars 的 `freeze` 与冻结部分 F 只是名字相近:
   前者是消费者在累加结束后封口,后者是提供者在 `Provide` 时给出的常量,与 C 无关。

## 1. 领域概览

### 1.1 Eclipse 扩展注册表

扩展点与扩展都写在 `plugin.xml` 里,是 XML 标记;平台不解释扩展的结构,只要求它是合法 XML,结构由扩展点的 schema 约定
[Ecl-ExtPt]。宿主把它们收进 `IExtensionRegistry`,消费者经 `IExtensionPoint.getExtensions()` 取全部扩展,经
`IConfigurationElement` 读属性 [Ecl-Reg]。代码只在需要时出现:`createExecutableExtension` 按属性里的类名实例化,
它的 Javadoc 说这个方法与该对象的其他方法不同,"可能激活插件" [Ecl-API]。

`getExtensions()` 的 Javadoc 只说"返回配置到这个扩展点的全部扩展",不提顺序 [Ecl-API]。动态增删:`IRegistryChangeListener`(3.0 起)与更新的 `IRegistryEventListener`(3.4 起,`added`/`removed` 两组回调,
扩展与扩展点各一组)在注册表变化时通知监听者,事件对象只在回调期间有效 [Ecl-API]。撤回由谁负责,文档说得很清楚:
平台的"Dynamic Plug-ins"一章要消费者把由扩展创建的对象登记到 `IExtensionTracker`,扩展离开时处理器收到这些对象,
"可以清理并销毁它们" [Ecl-Dyn];FAQ 把"别的插件被动态移除时丢弃对它的引用"叫作 dynamic-aware,并提醒静态字段与缓存
[Ecl-FAQ]。

### 1.2 VS Code:contribution points 与 activation events

`package.json` 的 `contributes` 是"一组 JSON 声明",宿主据此显示命令、菜单、视图、配置 [VSC-CP]。命令分两半:
`contributes.commands` 声明 ID 和标题,代码里用 `vscode.commands.registerCommand` 绑定实现,两者 ID 必须一致
[VSC-Anat]。从 1.74 起,声明过的命令被调用时会隐式触发激活,不必再写 `onCommand` [VSC-AE]。所以声明的贡献在扩展
激活之前就可见,代码贡献要等激活。

运行时注册返回 `Disposable`:`registerCommand` 的文档说返回值"在 dispose 时注销这条命令",并且"用已有的命令 ID
注册两次会报错";`ExtensionContext.subscriptions` 的文档说扩展停用时其中的 disposable 都会被 dispose,
"异步的 dispose 函数不会被等待" [VSC-API]。

顺序:菜单按 group 名字典序排列,`navigation` 组总在最前,组内用 `@<number>` 定次序;配置项可以带 `order`,
没有 `order` 的按字典序排在后面 [VSC-CP]。

卸载:文档说禁用或卸载扩展之后,会提示重启扩展宿主(Restart Extensions)[VSC-Mkt]。也就是说,VS Code 不在原进程里
逐项撤回一个扩展的贡献,而是在新的扩展宿主里只装剩下的扩展。

### 1.3 IntelliJ Platform:extension points 与 dynamic plugins

扩展点在 `plugin.xml` 的 `<extensionPoints>` 中声明,扩展在 `<extensions>` 中声明;代码通过 `ExtensionPointName`
读取 [IJ-EP]。每个扩展可以带 `order` 属性,取值 `first`、`last`、`before id`、`after id`,可以组合;文档说多个扩展
都写 `first` 或 `last` 时不保证 [IJ-Conf]。

不重启加载与卸载(dynamic plugins)的要求 [IJ-Dyn]:

- 不用 components,只用 services、extensions、listeners;只用标为 dynamic 的扩展点;不得用 `overrides="true"`
  覆盖服务;需要重启的插件在根标签写 `require-restart="true"`。
- 自定义扩展点要显式声明 `dynamic="true"`,前提是使用方"每次使用时枚举扩展,不在任何地方保存扩展实例",
  或者用 `ExtensionPointListener` 更新自己的数据结构 [IJ-EP]。
- 加载与卸载在 EDT 上、写动作之内进行;卸载清掉 `CachedValuesManager` 的缓存;不要在可能活过插件的对象里保存 PSI 引用。
- 服务实现 `Disposable`,在 `dispose()` 里清理。

`Disposer` 把 `Disposable` 组织成父子树,"父对象总比子对象活得长",子先于父销毁;服务在提供它的插件卸载时销毁,
但 `plugin.xml` 中声明的扩展**不会**自动销毁,挂在 `Application` 或 `Project` 上的 disposable 在插件卸载时也不会销毁,
这会泄漏 [IJ-Disp]。

卸载失败:卸载或更新时,IDE 同步等待卸载完成,"卸载失败就要求重启";生产环境中的卸载问题都会请用户重启。
诊断办法是打开 `ide.plugins.snapshot.on.unload.fail`,在堆转储里找引用该插件 `PluginClassLoader` 的对象,
"每一个都是要解决的内存泄漏" [IJ-Dyn]。换言之,判定卸载成功的标准是插件的类加载器可以被回收。

`DynamicPluginListener` 让别的代码在插件加载、卸载前后收到通知,可以取消长任务,或者在有进行中的操作时**否决卸载**
[IJ-Dyn]。

### 1.4 tapable 与 Emacs hooks

**tapable**(webpack 的钩子库)[Tapable] 有十种钩子类。`SyncWaterfallHook` 把每个 tap 的返回值传给下一个,
`call` 返回最后的值。tap 可以带 `stage`(默认 0,小的先跑,同 stage 按注册次序)和 `before`(插到指定名字之前)。
README 没有记载移除 tap 的接口;拦截器的 `register` 只能在注册时替换 tap。dsh 的 `agent/pre-step` 等 waterfall 事件
([EDSL.md](../../edsl/EDSL.md) 中"监听器交回 `next()` 的结果")与 tapable 的 waterfall 同是"值沿链传递、结果依赖链序",
但 dsh 的形状更像中间件(监听器自己调 `next`),只能算形似。

**Emacs hooks** [Elisp-Hooks]:hook 变量的值是函数列表。`add-hook` 在函数已经存在时(用 `equal` 比较)不再加第二次;
`depth` 取 -100 到 100,同 depth 时,depth ≤ 0 加在前面,depth > 0 加在后面,即按调用先后。`remove-hook` 也用 `equal` 比较。
手册明说:同一个 lambda 写法稍有不同就会成为两个等价但不同的函数,删掉一个,另一个还在。手册还说普通 hook 的函数应当与
执行顺序无关,"依赖顺序是自找麻烦"。

卸载 [Elisp-Unload]:`unload-feature` 先对名字以 `-hook` 结尾的变量(以及 `unload-feature-special-hooks` 列出的)调用
`remove-hook`,删掉**该库定义的**函数,再撤销该库的定义;库可以自定义 `FEATURE-unload-function` 接管。默认情况下,
被别的已加载库 `require` 的库不允许卸载,除非传 `force`。

### 1.5 CRDT 与集合的删除

Shapiro 等人 [SPBZ11, SPBZ11-RR7687] 给出两个充分条件:状态式(CvRDT,状态构成单调半格,合并取上确界,定理 2.1)和
操作式(CmRDT,在因果交付下,并发更新两两交换,定理 2.2)。交换性的定义(RR-7687 定义 2.6)是:对**任意可达**、
两个更新都可用的状态 s,一个执行之后另一个仍可用,两种次序的结果等价。

集合的几种删除语义都在技术报告 RR-7506 [SPBZ11-RR7506] 第 3.3 节:

- **G-Set**:只加不删。
- **2P-Set**:加一个 G-Set、删一个 G-Set(墓碑),删过的元素不能再加;只有在源端观察到元素在集合中时才允许删除。
- **U-Set**(规格 13):假设每个加入的元素唯一,且删除在因果上晚于对应的加入,则墓碑集多余,删除就是从集合中去掉那一个元素。
  RR-7687 把这一构造归于 Wuu 与 Bernstein。
- **OR-Set**(规格 15):`add(e)` 生成唯一标记,存 (e, 标记);`remove(e)` 在源端收集 `e` 的**全部**已观察标记,下游删掉
  这些对。并发的 add 与 remove 同一元素时 add 胜,因为新标记不在 remove 观察到的集合里。

Gomes、Kleppmann、Mulligan、Beresford [GKMB17] 在 Isabelle/HOL 中给出 CRDT 的通用收敛定理 `convergence`:
两个操作列表 `set xs = set ys`,各自无重复(`distinct`)、与 happens-before 一致(`hb-consistent`)、并发操作交换,
则 `apply-operations xs = apply-operations ys`。文中指出难点在于操作在某些状态上会失败(例如删除不存在的元素),
而交换性只需用 Kleisli 复合陈述。OR-Set、RGA、计数器都用这个定理验证。

### 1.6 LVars 与 freeze

LVars [KN13]:共享位置的状态取自用户给出的格,写取上确界(单调、两两交换),读只能是阈值读:阻塞到状态越过一组
两两不相容的下界之一,返回那个下界,而不是确切的值。LVish [KTKN14] 加了事件处理器、处理器池的静止检测,以及 `freeze`:
冻结之后,会改变值的写抛异常,换来可以读出确切的值。`freeze` 与改变值的写不可交换,所以结果从确定降为 quasi-deterministic
(定理 1);关键引理是 Independence(引理 3),一种框架性质。常用写法是"freeze-after":注册处理器,等它静止,再冻结并读出。

### 1.7 带计数的视图维护(简述)

Gupta 等人的计数算法 [GMS93] 为每个派生元组记录派生次数,删除时减计数,为零才删;与"view 是多重集的函数"同源:
保留重数,删除才精确。Bloom^L [CMAHM12] 把单调推导推广到任意半格,不处理撤回。只说明位置,不展开。

### 1.8 小结:四个问题

| 系统 | 贡献是数据还是代码 | 顺序是否影响结果 | 卸载时谁撤回 | 是否精确 |
|---|---|---|---|---|
| Eclipse | extension 是 XML 数据;代码经 `createExecutableExtension` 按需实例化 | 注册表不承诺顺序,消费者自行排序 | 扩展点的消费者(监听器、`IExtensionTracker`) | 取决于消费者;平台不检查 |
| VS Code | `contributes` 是 JSON 数据;`registerCommand` 等是代码 | 菜单由 group 与 `@n` 决定;运行时注册的命令 ID 冲突直接报错 | `subscriptions` 中的 disposable 在停用时 dispose;禁用/卸载后重启扩展宿主 | 重启后精确(重建),异步 dispose 不等待 |
| IntelliJ | `<extensions>` 是 XML 数据,实例由平台创建 | `order` 相对约束;多个 `first`/`last` 不保证 | 平台(服务、`Disposer` 树);扩展点使用方不得缓存 | 事后检查类加载器可回收,失败则重启 |
| tapable | `tap` 是代码 | `stage`,同 stage 按注册次序 | README 无移除接口,通常整体重建 compiler | 不适用 |
| Emacs | `add-hook` 是代码,hook 值是函数列表 | `depth`,同 depth 按调用先后 | `unload-feature` 删库中定义的函数;有依赖者时拒绝 | 按定义归属删除,`equal` 去重导致共享函数被一并删掉 |
| 贡献模型 | `Put c`,c 是值;宿主读 view | view 是多重集的函数(`resolve_perm`、`chain_perm`) | 演算:fiber 的撤销日志 | 按构造(`recovery_exact`、`token_contrib_recovery`) |

## 2. 对照表

"精确"指同一个数学对象或同一条语义,"近似"指结构相同、条件不同,"形似"指只有名字或直觉相近。

| 领域概念 | 本仓库 | 程度 | 说明 |
|---|---|---|---|
| 声明式扩展(Eclipse extension、VS Code `contributes`、IntelliJ `<extensions>`) | `FrozenPut c`、`Contribute e`;OPLIB 第 5 节的各接口 | 近似 | 都是值。区别:扩展在插件代码运行前就可读到;`Put` 要运行启动程序才产生 |
| 扩展点所有者读全部扩展 | 宿主读 `view`;`frozen_host_view_respects` | 近似 | 所有者是插件代码,可以缓存;view 是宿主侧的纯函数,插件读不到 C |
| IntelliJ dynamic 扩展点:每次使用时重新枚举,不保存实例 | 宿主观察只依赖存活贡献的多重集(`frozen_host_view_respects`、`agree_resolve`) | 近似 | 同一个要求:结果是"当前存活贡献"的函数,不是登记历史的函数。IntelliJ 把它写成使用方的编码规范 |
| Eclipse `IRegistryEventListener.removed`、`IExtensionTracker` | 无对应;撤回由 fiber 的撤销项完成(`L-Undo`) | 形似 | Eclipse 的撤回是消费者对通知的反应,本仓库的撤回是贡献者自己的逆 |
| Eclipse `getExtensions()` 不承诺顺序 | `resolve_perm` 要求的置换不变 | 形似 | Eclipse 把顺序问题留给消费者;消费者按属性排序时才满足置换不变 |
| IntelliJ `order`、tapable `stage`、Emacs `depth` | `prio_order`、`chain_perm` | 近似 | 都以优先级为主键;并列时三者按注册次序,`chain_perm` 要求含标记的全序 |
| VS Code `registerCommand` 同 ID 两次报错 | `Registry.v` 的 `Register`(同名第二次失败) | 近似 | 同是"独占登记,撞名失败,谁失败取决于次序";贡献键把它改成 `RConflict` 值 |
| `Disposable`、`context.subscriptions` | 撤销项与 `acc`;`recovery_exact` | 近似 | VS Code 的 disposable 没有交换与独立的条件,异步 dispose 不等待 |
| IntelliJ `Disposer` 子先于父销毁 | `parent_waits_child` | 近似 | 同一个嵌套不变量;IntelliJ 只管销毁顺序,不管服务状态 |
| IntelliJ 卸载失败则重启 | `recovery_exact`、`token_contrib_recovery` | 形似 | IntelliJ 事后检查类加载器可回收;本仓库按构造证明服务状态 ≃ 影子执行 |
| VS Code 卸载后重启扩展宿主 | `static_assembly`、`dynamic_agree` | 近似 | VS Code 直接重建出"只装幸存者"的状态;本仓库证明原地撤回与重建一致 |
| `DynamicPluginListener` 否决卸载;Emacs 拒绝卸载被 `require` 的库 | 守卫 `¬held`;`unload_waits`、`withdraw_waits` | 近似 | 都不让被依赖者先走;外部系统拒绝或要求重启,本仓库让卸载等待 |
| Emacs `add-hook`/`remove-hook` 用 `equal` 去重与删除 | `equal_puts_not_revert_independent`;对照 `frozen_revert_after`、`listeners_revert_after` | 近似 | 都是按值撤回的问题。集合语义在可达状态上就错;多重集加 `remove_first` 只在不可达状态上错 |
| G-Set | 只有 `Put` 没有撤回的 C | 精确 | 多重集版本(带重数) |
| 2P-Set 墓碑 | 无 | 形似 | 本仓库不需要墓碑:撤回只来自贡献者自己,且在加入之后 |
| U-Set(元素唯一,删除在加入之后) | `TokenContrib`:`tokens_unique`、`fresh_tokens_preserve_unique_ownership`、按令牌撤回 | 精确(单副本时) | 令牌即唯一性;"删除在加入之后"由撤销日志的 LIFO 保证 |
| OR-Set 的 `remove(e)`(删除观察到的全部标记) | 无;`TokenContrib` 只撤回自己的令牌 | 近似 | 数据结构相同,删除语义不同。OR-Set 的删除者可以删别人加的 e |
| 擦除标记后的 OR-Set 查询 | `accepted_run_erases_to_contrib`、`withdraw_live_token_erases_to_one_copy` | 近似 | 都是"带标记的实现,对外按值呈现";`TokenContrib` 擦除后保留重数,OR-Set 的 lookup 去重 |
| CmRDT 交换性(只在可达状态上) | `RevAfter`、`ComG`(`Compose.v`) | 近似 | 本仓库的 `Commute` 对任意状态陈述,`RevAfter` 只对 `After` 状态 |
| Gomes 等的 `convergence`(同一集合、无重复、hb 一致、并发交换) | `static_assembly`、`chain_static`;`Episode.tr_done_eq` | 近似 | 两边都用"同一组操作,不同次序,结果相同"。本仓库还有撤回与生命周期 |
| LVars 的 lub 写 | `Put c` | 近似 | 都可交换、不读;LVars 单调,`Put` 可以撤回 |
| LVars 阈值读 | 无;插件读不到 C。实时读被 `contribute_read_not_commute` 排除 | 近似 | 阈值读是 LVars 让读与写交换的办法;本仓库干脆不让插件读 C |
| LVish `freeze` | 冻结部分 F | 形似 | 见 3.4 |
| LVish Independence 引理 | `frozen_operations_commute`、`ComG` | 近似 | 都是"独立效应交换";failures.md 已有对照 |
| 计数算法(保存派生次数) | 多重集上的 view;`eff_perm`(`Services/Layer.v`) | 近似 | 都靠保留重数让删除精确 |

## 3. 差异

### 3.1 谁读贡献

插件系统里,扩展点属于某个插件,读全部扩展的是这个插件的代码。这带来两个后果:

- **撤回要靠所有者配合。** 所有者把扩展变成了自己的数据结构(菜单项、缓存、实例),扩展被移除时,只有所有者知道要拆什么。
  Eclipse 把这写成 dynamic-aware 的义务;IntelliJ 把它写成 dynamic 扩展点的前提(不缓存,或用监听器维护)。
- **所有者的读与别人的贡献不可交换。** 这正是 `contribute_read_not_commute`:读到什么取决于对方贡献了没有。插件系统
  通过"启动时只声明、使用时才枚举"回避它,但没有把它写成规则。

贡献模型把 view 交给宿主:插件读不到 C,没有"所有者的缓存"要拆(`frozen_host_view_respects`)。代价是 OPLIB 第 6 节列的:
派生逻辑都要写进 view。插件系统里大量扩展点是所有者用扩展构造复杂对象,这在贡献模型里只能由宿主的 view 做,或者降档。

### 3.2 顺序

被检索到的系统都允许顺序影响结果,并且并列时按注册次序决胜。dsh 的 waterfall 事件与 tapable 同类。
[hygiene.md](hygiene.md) 3.2 节对 OSGi 的结论在这里同样成立:按注册次序决胜依赖调度,在动态加载下破坏合流。
`ContribOrder.v` 的做法(`prio_order`:优先级降序,再按标记和值的键决胜)在这些系统里没有先例;最接近的是 VS Code
菜单按声明数据排序,但它只覆盖菜单,而且并列时的行为文档没有规定。

Emacs 手册要求普通 hook 与顺序无关,又给出 `depth` 控制顺序,与 CONTRIB.md 第 2 节一致:需要次序时写进优先级,不靠先装。

### 3.3 撤回的责任与精确性

| 做法 | 代表 | 与本仓库的关系 |
|---|---|---|
| 消费者对移除通知作出反应 | Eclipse | 本仓库没有这种撤回;依赖者对提供者消失的反应是被守卫挡住或随之卸载 |
| 宿主按所有权清理,事后检查 | IntelliJ | 所有权(`Disposer` 树、服务)对应撤销日志与 `parent_waits_child`;事后检查对应 checker 的残留比较,不对应定理 |
| 重建 | VS Code | 对应 `static_assembly`:把重建当成规格,本仓库证明原地撤回与之一致 |
| 按定义归属删除 | Emacs `unload-feature` | 归属按"谁定义了这个函数",不是"谁加的"。库 A 把库 B 定义的函数加进 hook,卸载 A 不会删它 |

IntelliJ 的判据值得单独说。它检查的是:卸载后,有没有对象还引用插件的类加载器。这比"服务状态等于影子执行"弱,
也不同:一个插件可以干净地释放了所有引用,却在共享状态里留下了改动(例如往别人的列表里写了一个字符串);反过来,
别的插件持有它的一个对象也会让卸载失败,即使服务状态已经恢复。前者是本仓库 checker 报告里 A 类见证的形状
([CONTRIB.md](../extensions/CONTRIB.md) 第 0 节:登记返回裸 disposer,撤回退化成 `set!`)。

### 3.4 freeze 与冻结部分 F

两者名字相近,方向相反:

- LVish 的 `freeze` 作用在**累加出来的值**上:消费者等处理器静止,然后封口,读出确切的值;此后的写报错。它是一个
  "什么时候算结束"的决定,与写的竞争正是 quasi-determinism 的来源。
- 本仓库的 F 是**提供者在 `Provide` 时给出的常量**,与贡献 C 无关;插件读 F 与任何 `Put` 都交换(`frozen_operations_commute`)。
  C 从不封口:贡献随 fiber 存亡,宿主随时读 view。

贡献模型里与 `freeze` 对应的,是宿主在某一时刻读 view。它不影响合流,因为宿主的读不在启动程序里,合流只对 quiet 状态陈述。
若要在启动期读 C 的确切值,就会碰到 LVish 同样的问题,只是本仓库的回答是排除(`contrib_meet`),不是降为 quasi-determinism。

### 3.5 CRDT 与本仓库

CRDT 处理多副本收敛,本仓库只有一份状态,不需要因果交付、墓碑或版本向量。CRDT 的删除是一个操作,删除者可以删别人加的元素;
本仓库撤回的是一个 fiber 的全部效应,按 LIFO、受守卫约束,且只有贡献者撤回自己的贡献,所以按令牌撤回足够。
CRDT 给出收敛;本仓库还要"撤回等于影子执行",这在 CRDT 文献里没有对应。

### 3.6 这些领域有而本仓库没有的

- **懒激活。** Eclipse 与 VS Code 在插件代码运行之前就使用它的声明式贡献;本仓库的 `Put` 要运行启动程序才产生。
- **扩展点本身的增删。** `IRegistryEventListener` 对扩展点也有 `added`/`removed`,对应提供者撤销 `UProv`;本仓库由守卫处理。
- **否决卸载。** `DynamicPluginListener` 可以拒绝卸载;本仓库的卸载不能被插件否决,只等依赖者。

## 4. 候选课题

### 课题 1:`RevAfter` 版恢复定理,借用 CRDT 收敛证明的骨架

**状态(2026-12-01):对 `Contrib` 经精化完成,一般形式未做。** 直接换成 `RevAfter` 不够:恢复的证明在部分撤过的中间状态上挪动待撤逆,
还要求逆与外来撤销可交换,`RevAfter` 两样都不提供。两条可行的路见 [recheck.md](recheck.md) 第 3 节的补记。按值的 `Contrib` 走了第二条:
`Services/TokenRefine.v` 的 `contrib_meet_recovery`,不改 `Recovery.v`,前提是提供的初始状态为空。`FrozenContrib` 与 `Listeners`
仍没有恢复推论,下面的做法仍是它们的路。

- **目标。** 把 `recovery_exact` 的服务前提从 `RevertIndep`(任意状态)换成 `RevAfter`(操作发生之后的状态),
  使 `FrozenContrib`、`Listeners` 这类按值撤回的服务直接适用。这是 recheck.md 第 3 节已排进第二梯队的课题,本节补方法。
- **做法。** Gomes 等的 `convergence` 用 `hb-consistent` 排除"删除先于加入"的次序,再对并发操作作交换论证;
  RR-7687 的交换性也只在可达状态上要求。本仓库对应的是:影子执行跳过的 fiber 的每个撤销项,在被应用时其对应操作都已
  发生过(`After`)。做法是在 `Recovery.v` 中用到 `Hind` 的分支里,补一个"当前状态在 a 之后"的不变量,
  而这个不变量由撤销日志的 LIFO 给出。
- **预期产出。** `recovery_exact` 的一个变体,前提是 `RevAfter`;`FrozenContrib` 与 `Listeners` 的恢复推论;
  `equal_puts_not_revert_independent` 留作说明为什么原前提过强。
- **风险。** 影子执行与实际执行在中间状态上不同,"在 a 之后"要在两条执行上都成立;`R_step` 的分支多。
- **工作量。** 中。

### 课题 2:集合语义的反例

- **目标。** 用 Emacs hook 的语义(`equal` 去重、`equal` 删除)说明为什么贡献必须是多重集。
- **做法。** 在 `Examples/` 风格下定义 `SetHook` 服务:加入时已存在则不变,撤回删除该值。证明它不满足 `RevAfter`:
  两个 fiber 先后加同一个 c,先撤回的一方删掉唯一的副本,另一方的贡献也没了;再与 `frozen_revert_after` 并列。
- **预期产出。** 一个短文件,两个定理;OPLIB 第 4 节"带见证、尊重 ≃"一行加一个反例引用。
- **风险。** 低。
- **工作量。** 小。

### 课题 3:声明式贡献与懒激活

- **目标。** 对 EDSL 插件,若启动程序中的 `Put` 不依赖任何 `Read` 的结果,则贡献是程序的静态函数,宿主可以像 VS Code
  的 `contributes` 一样,不运行启动程序就算出 view,把激活推迟到第一次调用。
- **做法。** EDSL 分析器(`edsl/racket/sym.rkt`)已能枚举到 `done` 的路径;增加一项:收集与 `Read` 结果无关的 `Put`,
  输出一份清单。Rocq 一侧陈述:清单中的贡献与实际执行后的 C 作为多重集相等。
- **预期产出。** 清单生成与一条对应引理;一段给 dsh 的说明:哪些插件可以懒激活。
- **风险。** EDSL 中 `Put` 的值可能含闭包(EDSL.md 5.2 的 `seal`),闭包不能在激活前给出,只能给出键与优先级。
  懒激活还会改变"何时加载"的语义,与 target 驱动的收敛如何配合,要另外想。
- **工作量。** 中。

### 课题 4:给 Cordis/dsh 的建议的文献依据(不需要证明)

- **中间件次序。** CONTRIB.md 第 5 节建议按 `(priority, entry-id)` 排序。依据:IntelliJ `order`、tapable `stage`、
  Emacs `depth` 都以优先级为主键,但并列时按注册次序,依赖调度;Eclipse 干脆不承诺顺序,让消费者排序。
  建议的改动只是把并列的决胜从注册次序换成条目 id,与这些系统的使用习惯兼容。
- **卸载后的残留检查。** IntelliJ 在每次卸载后检查类加载器能否回收,失败就要求重启。dsh 可以在卸载后断言该条目在每个
  贡献键上的贡献数为零(H1 已使这成为可检查的量),失败时记日志或提示重启。这把 checker 的离线比较变成运行时断言。
- **冲突要报告。** E6f 发现撞名时宿主回 409,但插件收不到通知。VS Code 的 `registerCommand` 撞名直接报错,IntelliJ
  的卸载失败也提示用户。冲突作为值之外,宿主应当在诊断中呈现冲突各方(`parties_perm` 已给出它们)。
- **工作量。** 小。

**不建议做的。** 引入 OR-Set 式的删除(删别人的元素会破坏 `token_contrib_revert_indep` 所依赖的"令牌不同");
用 `freeze` 支持启动期读 C(只能得到 quasi-determinism,不比 `contrib_meet` 的排除更好)。

## 5. 参考文献

核实方式:论文经出版社、DBLP 派生的书目页、作者 PDF 核对作者、题目、会议或期刊、年份;官方文档注明读过的页面。
官方文档的内容会随版本变化,以下是 2026-12-01 读到的版本。

- **[SPBZ11]** Marc Shapiro, Nuno Preguiça, Carlos Baquero, Marek Zawirski. Conflict-free replicated data types.
  SSS 2011, LNCS 6976, pp. 386–400. doi:10.1007/978-3-642-24550-3_29。作者、题目、会议沿用 recheck.md 的核对,
  本次读了作者主页上的会议版 PDF 首页;页码只见于二手列表。
- **[SPBZ11-RR7687]** 同一作者. Conflict-free Replicated Data Types. INRIA Research Report RR-7687, 2011
  (初版 7 月 19 日,修订版 8 月 25 日), 18 pp.。读了 PDF 全文中的定义 2.4、2.6 与定理 2.1、2.2,以及 U-Set 一节。
  另有一处引用把编号写成 7686,以 HAL 与报告本身为准。
- **[SPBZ11-RR7506]** 同一作者. A comprehensive study of Convergent and Commutative Replicated Data Types.
  INRIA Research Report RR-7506, 2011, 50 pp.(HAL inria-00555588)。读了第 2.3、3.3 节与规格 11–15。
- **[GKMB17]** Victor B. F. Gomes, Martin Kleppmann, Dominic P. Mulligan, Alastair R. Beresford. Verifying strong
  eventual consistency in distributed systems. PACMPL 1(OOPSLA), Article 109, 2017. doi:10.1145/3133933。
  arXiv:1707.01747;读了第 4 节 `convergence`、`sec-convergence` 的陈述。作者名首字母依据 arXiv 页面。
- **[KN13]** Lindsey Kuper, Ryan R. Newton. LVars: lattice-based data structures for deterministic parallelism.
  FHPC 2013, pp. 71–84。researchr 书目记录核对;DOI 10.1145/2502323.2502326 沿用 failures.md,本次未单独核对。
- **[KTKN14]** Lindsey Kuper, Aaron Turon, Neelakantan R. Krishnaswami, Ryan R. Newton. Freeze after writing:
  quasi-deterministic parallel programming with LVars. POPL 2014, pp. 257–270. doi:10.1145/2535838.2535842。
  书目页核对;读了作者 PDF 的第 1、3.3、4.6、5 节(定理 1,引理 2、3)。
- **[GMS93]** Ashish Gupta, Inderpal Singh Mumick, V. S. Subrahmanian. Maintaining views incrementally.
  SIGMOD 1993, pp. 157–166。作者、会议、页码经多个书目列表核对;DOI 两处记录不一致(170035 与 170036),**未核实**;
  计数算法与 DRed 的描述依据摘要。
- **[CMAHM12]** Neil Conway, William R. Marczak, Peter Alvaro, Joseph M. Hellerstein, David Maier. Logic and lattices
  for distributed programming. SoCC 2012。另有技术报告 UCB/EECS-2012-167。依据技术报告页与摘要;页码与 DOI **未核实**。
- **[Ecl-API]** Eclipse Equinox 源码中的 Javadoc:`IExtensionPoint.getExtensions`、`IRegistryChangeListener`(@since 3.0)、
  `IRegistryEventListener`(@since 3.4)、`IConfigurationElement.createExecutableExtension`。读自 GitHub
  `eclipse-equinox/equinox` 仓库 master 分支的 `bundles/org.eclipse.equinox.registry/src/org/eclipse/core/runtime/`。
  help.eclipse.org 上的同名页面这次没能打开。
- **[Ecl-Reg]、[Ecl-ExtPt]、[Ecl-Dyn]** Eclipse Platform Plug-in Developer Guide 的 "Extension points and the registry"
  (`guide/runtime_registry.htm`)、"Defining an extension point"(`guide/arch_extension_points.htm`,读的是 archive.eclipse.org
  上的 2.0 版)、"Dynamic Plug-ins"(`guide/rcp_dynamic.htm`)。前后两页读自 eclipse.googlesource.com 上的历史版本。
- **[Ecl-FAQ]** Eclipse FAQ, "How do I make my plug-in dynamic aware?"。读自 GitHub `eclipse-platform/eclipse.platform` 的 `docs/FAQ/`。
- **[VSC-CP]、[VSC-AE]、[VSC-Anat]、[VSC-Mkt]** VS Code 文档:https://code.visualstudio.com/api/references/contribution-points
  (导言、commands、menus 排序、configuration 的 `order`;页面末尾约 4% 未读)、`/api/references/activation-events`、
  `/api/get-started/extension-anatomy`、`/docs/configure/extensions/extension-marketplace`(禁用与卸载两段)。
- **[VSC-API]** VS Code API 类型定义 `src/vscode-dts/vscode.d.ts`(GitHub `microsoft/vscode` main 分支):
  `commands.registerCommand`、`ExtensionContext.subscriptions`、`Disposable` 的注释。
- **[IJ-Dyn]、[IJ-EP]、[IJ-Conf]、[IJ-Disp]** IntelliJ Platform Plugin SDK:https://plugins.jetbrains.com/docs/intellij/dynamic-plugins.html
  (全文,Markdown 版)、`plugin-extension-points.html`、`plugin-configuration-file.html`(`<extensions>` 的 `order`、`id`、`os`,
  `<extensionPoint>` 的 `dynamic`、`area`)、`disposers.html`。
- **[Tapable]** webpack/tapable README。https://github.com/webpack/tapable 。读了钩子类型、waterfall、`stage`、`before`、
  拦截器;"没有移除 tap 的接口"只是 README 中没有记载,源码未查。
- **[Elisp-Hooks]** GNU Emacs Lisp Reference Manual, "Setting Hooks"。读自镜像 doc.emacsen.de(gnu.org 这次没能打开),
  版本为当前 Emacs 手册。
- **[Elisp-Unload]** GNU Emacs Lisp Reference Manual, "Unloading"。同上。

未引用但核对时提到的:Wuu 与 Bernstein 的 U-Set 原始文献只见于 RR-7687 的转述,**未核实**,所以正文只写"RR-7687 归于"。
