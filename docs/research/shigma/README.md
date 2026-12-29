# Shigma 在 cordiverse/cordis 的设计决策

Shigma（GitHub `shigma`）是 Cordis 的原作者和维护者。本文汇总他在 cordiverse/cordis 的 issue 与 PR 里说过的设计决策与理由，按主题排列，并对照我们的演算与 [SUGGESTIONS.md](../../SUGGESTIONS.md)。动机是建议 m：我们本想建议加回可选依赖，后来发现 [#97](https://github.com/cordiverse/cordis/issues/97) 已经有人提过，作者给了四条理由并关闭了。给上游的建议应当建立在作者已有的理由之上，不重复他已经回答过的问题。

逐条摘录在 [decisions.md](decisions.md)，共 195 条。本文只引关键的几处。状态截至 2026-12-23。

## 1. 材料与方法

- **材料。** 2026-12-23 用 GitHub GraphQL 拉取 cordiverse/cordis 的全部 68 个 issue 与 407 个 PR，含正文、评论、评审与评审意见。最早的是 2022-06-16 的 #1。
- **范围。**
  - Shigma 开的 issue 6 个，都是长篇设计提案。
  - Shigma 开的 PR 154 个，集中在 2026-08-13 至 12-20。
  - 别人开、Shigma 评论或评审过的 157 个。
- **分批。** 按这三类分七批，由子代理通读并摘录。只算 Shigma 自己的文字：他的评论、评审，以及他开的 issue/PR 的正文。
- **核对。** 引文用脚本与原文逐字比对，260 处里 11 处没有逐字匹配，原因如下：
  - 7 处引的是 PR 标题；
  - #150、#151 只差撇号的写法；
  - #317 把一个列表连成了一句；
  - #70 是他引述 PR 作者"不想合并"之后答了一句 "Agreed."。

  另外复核了本文用到的每条结论。有一处摘录说 #281 "让 `_` 开头的成员绕开追踪"，实际上那是他自己的 PR，至今开着，他在评论里说暂不合并。已在附录里更正。
- **局限。**
  - 不经 PR 的直接提交只有提交信息，不在此列，例如删除可选依赖的 `b4b5501`。
  - 他的不少 PR 正文为空，或只有机器人贴的 API 目录（如 #415 删除 `Component.provide`）。
  - 长篇 PR 描述可能借助工具起草，但仍出自他的账号。
  - 只收录他明说的理由；摘录者的解读标为"(推断)"。

## 2. 按主题的决策

### 2.1 卸载顺序（差异 e、g、j）

- **依赖者先于提供者。** [#196](https://github.com/cordiverse/cordis/pull/196)（2026-10-14，提交 `9cad5e8`）规定提供者要等全部依赖者卸载完，再清理自己的效应。同时写明："Unrelated fibers and sibling effects retain concurrent cleanup."
- **串行后进先出的方案被取代了。** #144 的做法正是"同一 fiber 的各效应串行后进先出"，与我们的差异 e 相同；#110 的做法是三阶段、先消费者后提供者。两者都被他关闭，只写了 "Superseded by #196"，没有另说理由。
- **串行是可选的。** [#418](https://github.com/cordiverse/cordis/pull/418)（12-06）规定：从组件的 `apply` 或 `Service.init` 收集的 disposer，包括 yield 出来的，按后进先出串行执行。直接登记、没有 yield 的效应（`ctx.on`、`ctx.effect`、`ctx.use` 等）仍彼此并发，也与这个串行范围并发。
- **单个效应内部。** #414 规定按后进先出串行，与 `DisposableStack` 一致；某个 disposer 失败后照样执行剩下的，多个错误合成 `SuppressedError`。
- **约定。** #296 在代码注释里写明："Effects that depend on one another use an effect iterator or a service."

他的立场：默认并发，依赖要显式表达。可以 yield 进串行范围，或者经服务和 inject 表达。我们的演算是默认串行。这里没有对错之分，是默认值的取舍。

### 2.2 依赖的声明与读取（差异 m、c、n）

- **可选依赖**（[#97](https://github.com/cordiverse/cordis/issues/97)，08-29）。他有意删除了可选依赖（`b4b5501`），理由四条：
  1. 旧的可选依赖不进 epoch，只是 `ctx.get` 的语法糖；
  2. 加回 `required` 要给每项 inject 多套一层包装，而 `required` 不能作拦截配置里的保留键，因为服务自己的拦截配置可能有同名选项；
  3. 它会让 `ctx.foo` 运行时可空而类型非空；
  4. "出现时加载、消失时卸载"用嵌套的 `ctx.inject` 就能写。
- **`ctx.get` 是正式的"可能在"通道。**
  - #428 让 `ctx.get` 的解析规则与属性读一致。
  - [#454](https://github.com/cordiverse/cordis/pull/454)（12-13）把 logger 移出 core 时，把不注入的读写成正式用法："A component that only produces output reads the service without injecting it"，即 `ctx.get('std:logger')?.warn(...)`。
- **读的宽松只是补偿**（[#187](https://github.com/cordiverse/cordis/pull/187)）。`get` 按定义点放行，只因为没有 fiber 的定义点无法声明 `inject`。写入则不放宽，补救办法是 `provide`。
- **隔离边界**（#209）。服务查找在隔离边界停下，边界下的插件不再继承外层的服务。
- **追踪规则要一致**（#281）。他放弃了让 `_` 开头的成员绕开追踪的性能优化，理由是：私有字段里的服务若不在使用处追踪，经它登记的效应会比调用者活得长；而且这会给追踪规则添一处不一致。
- **服务名冲突。** 他没有选在插入时拒绝冲突，而是：
  - 用 `std:` 命名空间在约定上隔开第三方服务名与以后新增的官方服务名（#383，理由明说）；
  - 把可能多实例的 proxy 改成普通插件，不再是服务（#391）；
  - fs 的挂载前缀则要求互不相交，重叠时 `mount()` 抛错（[#411](https://github.com/cordiverse/cordis/pull/411)）。这一点与我们差异 c 的"插入时拒绝冲突"同向，但只在 fs 这一层。
  - #415 删除了组件的 `provide` 声明，PR 正文为空，理由未说明。
  - 2026-12-29 补：[#503](https://github.com/cordiverse/cordis/pull/503) 又让组件声明 `provide`，并在加载前检查，撞名的后来者等待，不拒绝。此前他在 #358 的回复（12-26）里说，这个方向更接近论文的 `O-Insert`。这两条在本文的材料截止日之后，没有收进 decisions.md。

### 2.3 事件（差异 p、o）

- **DOM 模型**（[#242](https://github.com/cordiverse/cordis/pull/242)，10-26）。分发开始时复制监听器列表：新增的从下一次分发起生效，移除的立即生效，包括正在进行的分发。他把这个现象列为问题："a plugin disposed by an earlier listener still receives the event while unloading"。实现上，他坚持不为每个监听器在每次分发时分配包装函数。
- **同步。** 登记与移除按设计是同步的（#332）："By design, a listener is registered and removed synchronously."
- **元层钩子收窄到宿主和 fiber。**
  - `internal/*` 移到各自宿主的 `EventEmitter` 上（#448）。
  - loader 不再用全局 `internal/*` 监听过滤 fiber，理由是有两个 loader 时一次 update 会提交两次（#368、#369）。
- **结果不依赖注册顺序。** 聚合错误的消息不取"第一个原因"，因为"第一个"取决于注册顺序，加载顺序一变，同一组失败就会落进不同的上报分组（#131）。
- **错误归事件**（#2，2022）。不提供全局错误捕获："抛出错误本身可以是事件的预期行为"，要做的是让每个事件能单独捕获错误。

### 2.4 状态与效应登记（差异 a、h、k、q）

- **只在运行中登记效应。** #91、#96 被 #419 取代。他在 #91 的评论里明说，依据是论文 Lemma 68 的不变式："Keeping registration tied strictly to a live running step aligns the operational behavior with the Lemma 68 invariant"。PENDING、FAILED 中的登记一并拒绝。
- **状态集一直在扩。**
  - UPDATING（#398）；
  - `isRunning`、`isReady`（#419）；
  - VALIDATING，状态值改为大写字符串（#479）；
  - "活着"与"已释放"分开（#480）；
  - `fiber.task()` 推迟卸载期间效应的释放，直到在途任务定局（#441）。
- **异步生成器效应**按 `for await...of` 的 IteratorClose 语义关闭（#268）。
- **所有权可以转移**（#370）。`fiber.leak(dispose)` 把一个 disposer 从 fiber 上摘下，不运行它，责任交给调用者，用于条目在 group 之间转移。演算没有对应的操作。

### 2.5 失败与恢复（差异 i、f）

- **期望状态与观测状态分开**（[#165](https://github.com/cordiverse/cordis/pull/165)）。持久化的配置是期望状态；fiber 是否成功应用它，是观测状态，由 fiber 的状态与错误报告。他拒绝让前者依赖后者，理由之一是失败的 fiber 必须能靠改配置恢复。
- **被取代的加载**（[#189](https://github.com/cordiverse/cordis/pull/189)，10-10）："Skip superseded loads and prevent their failures from overriding the new target"。
- **恢复由外部驱动，没有自动回滚。**
  - `restart()` 能恢复 FAILED（#419）；
  - `replace` 是冷启动，会清除失败（#266）；
  - dispose 清除失败（#400）；
  - HMR 下应用失败的 fiber 停在 FAILED，"as on a cold start"（#243、#244）；
  - loader 的配置更新失败时保留最后一个有效配置（#245）。
- **disposer 失败不阻断卸载，只在侧信道报告。**
  - #369："A disposal does not reject: core reports the errors of disposers through the logger of the fiber."
  - #407、#454 同此。

### 2.6 配置更新（差异 l）

- **一次一个阶段**（[#398](https://github.com/cordiverse/cordis/pull/398)）。"A fiber runs one phase at a time." 配置更新是其中一个阶段（UPDATING），排队的请求只占一个槽，新的取代旧的。
- **校验并发，最新的有效请求胜出**（#474）。被拒的更新不改当前配置。
- **释放时的未决更新**（#476）。尚未被接受的请求以 `DISPOSED` 拒绝。
- **换依赖声明**（#467 的 `fiber.setInject()`）。当前执行保留原有服务到阶段结束，之后仍解析到同一批实现就不重载。

### 2.7 core 与插件的边界

core 在收窄，结构化的 API 与返回值取代元层事件：
- logger 移出 core（#454）；
- loader 拆成 spec、group、include 组件（#369）；
- HMR 改成可编程调用、返回结构化结果（#243、#244）："a caller handles the result of its own call"。
- 一个明说的例外：HMR 安装的进程级替换在 dispose 时有意不还原，因为还原会重新暴露失效的缓存（#243）。

### 2.8 流程

- 新 API 先开 issue，给出具体用例（#21）。
- PR 小而专一：内容过多会被拒（#39），夹带无关改动的会让位给不夹带的（#81）。
- 只修笔误的不加测试（#136）。
- 没人用的包直接删掉（#27）。

## 3. 对我们建议的影响

据下表，SUGGESTIONS.md 已整篇重写（2026-12-23）：第 2 节是作者已有决定下的遗漏与回退，第 3 节是要先讨论的，第 4 节是作者已作相反取舍、不再提的，原第 4、5 节顺延为第 5、6 节。

| 建议（SUGGESTIONS.md 改写前的编号） | 作者的相关决定 | 影响 |
|---|---|---|
| 2.1 #358 排队 | 无直接表态（12-23）；12-26 回复倾向声明式 `provide`，12-29 以 #503 修复 | 已落实，不再提 |
| 2.2 卸载时效应之间后进先出（e；改写后：经祖先 provide 读服务的子 fiber 也要等） | #144 被 #196 取代；#196 有意保留兄弟效应的并发；#418 给出 yield 即串行的可选范围 | 不再建议把默认改成串行。改提两点：一是补齐 #196 的遗漏（经祖先 provide 读服务的子 fiber 不受保护）；二是请文档写明依赖的效应要 yield |
| 2.3 离开 ACTIVE 就停止投递（P3） | #242 把"正在卸载的插件仍收到事件"列为问题，选了移除立即生效的 DOM 模型 | 提法改为 #242 逻辑的延伸：fiber 离开 ACTIVE 就算它的监听器已移除 |
| 2.4 作废的加载出错不算失败 | #189 明确要求被取代的加载的失败不得覆盖新目标 | 可以直接说成 #467 对 #189 那项保证的回退 |
| 3 c 声明提供集合 | #415 删除声明，理由未说明；他选的是命名空间（#383）与改为普通插件（#391）；只在 fs 层要求前缀不相交（#411） | 当时定为"先讨论"。12-29 #503 加回了声明并在加载前检查，主体已落实；还可以提的是报告依赖成环与长期撞名 |
| 3 m | #97、#187、#454 | 已据 #97 收窄，并删去"读取未注入的服务时警告"：它会打到他在 #454 推荐的用法。只留二选一 |
| 3 d `check` | 无表态 | 不变 |
| 3 L4 耐心调度 | 无直接表态 | 不变 |
| 3 失败 | #165、#189、#419、#266、#245：恢复由外部驱动；被取代的失败不算数 | 他已接受按"目标"作废失败（#189），这正是我们按视图记录失败的一半；"依赖换了就自动重试"他没有表态 |
| 3 升级 | HMR 失败停在 FAILED、"as on a cold start"、不回滚（#243、#244）；但 loader 的配置更新失败保留最后一个有效配置（#245），`fiber.update` 校验失败不改配置（#474） | 他对配置回滚、对代码不回滚，界线清楚。建议要正面回应"与冷启动一致"这条理由 |
| 3 释放 | #414 的 `SuppressedError`；#369 的 dispose 不 reject、经 logger 报告 | "每个 disposer 单独隔离"已基本做到；"登记与释放分开"无表态 |
| 5.4 文档约定（原 4.4） | #296 的注释、#418 的 yield 范围、#97 的嵌套 inject | 都可以写成文档约定，与作者的方向一致 |

## 4. 向上游提建议的方式

按 2.8 节：
- 每条先开 issue，给出具体用例。
- 一个 issue 只讲一件事。
- 先引作者已有的决定（编号与原话），再说我们的结论补上了什么。
- 他回应的多是语义一致性（#242、#281）、类型与拼写的约定（#97）、性能（#242、#281）。演算的定理最好落到这几类论点上：例如"不重载就不合流"是一致性论点，用 `Reluctant.v` 的反例说明，而不是只说"演算里是这样"。
