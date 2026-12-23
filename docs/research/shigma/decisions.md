# Shigma 设计决策：逐条摘录

本文是 [README.md](README.md) 的附录，按材料分七部分，每部分内按 issue/PR 编号排列。每条给出决策、他给的理由（没说就写"未说明"）、原文引文、出处（评论、评审、PR 描述或 issue 正文）与标签。标签里的单个字母是 [DESIGN.md](../../calculus/DESIGN.md) 第 2 节的差异编号，L4 是急切与耐心的加载调度。

各部分由子代理分批读原文写成，引文都经脚本与原文逐字核对（见 README.md 第 1 节）；"(推断)" 标出的是摘录者的解读，不是 Shigma 的话。各部分末尾的"本批要点"是摘录者的小结，综合的结论以 README.md 为准。

## Shigma 开的六个设计 issue

说明: 六个 issue 全部由 shigma 开立, 下面的决策都出自 issue 正文 (issue body). 正文在开立后被多次编辑 (勾选的工作项引用了更晚的 PR), 日期一律写开立日期. 正文可能借助工具起草, 但署名是他. 他在这些 issue 里的评论只有 #243 的一条收尾说明, 没有新的决策. 其余评论 (XuJianrui, PerryLink) 不算.

### #194 Async updates can race with each other and with lifecycle changes (issue, 2026-10-12, CLOSED)
- **Decision:** 期望行为: 未完成的 update 与生命周期迁移要一致地收敛. 旧 update 不得覆盖新状态, 不得影响替换后的执行, dispose 后不得留下运行中的资源. 不调 `next()` 就接受配置变化的插件 (如 group) 要保留这种做法, 不能仅因 update 重叠就被迫 unload.
- **Reason given:** 现状下异步 `internal/update` 处理器不算进 `fiber.inertia`, 外部 restart, dispose 和依赖变化都可能在处理器运行时触发迁移. 他给出了乱序覆盖的复现, 还给出 group 子插件 "既不在最新配置也不在 loader store 中却在运行" 的场景.
- **Quote:** "The expected behavior is that pending updates and lifecycle transitions settle consistently: older update work should not overwrite newer state, affect a replacement execution, or leave resources running after disposal."
- **Where:** issue body
- **Tags:** config update / reload; lifecycle; unload 并发; l, h

### #195 Evaluate entry options in explicit injection scopes (issue, 2026-10-13, CLOSED)
- **Decision:** 规定 entry 各选项求值时可见哪些服务: `inject` 的配置值只能看到父作用域已注入的服务; `disabled` 与 `intercept` 看到父作用域加本 entry 的 `inject`; `config` 在此之上再加插件自身的 `inject`. 这些是逻辑作用域, 用 context 还是 fiber 表示属于实现问题.
- **Reason given:** 未说明 (他只说预期的可见性与实现无关, 无论空 `inject` 用不用单独的 fiber 都应成立).
- **Quote:** "These are logical scopes; their representation in contexts or fibers is an implementation question." / "The expected service visibility should hold regardless of the implementation."
- **Where:** issue body
- **Tags:** inject; loader / spec; isolation and intercept; m, n

### #195 (续) 普通 entry 的求值顺序
- **Decision:** 顺序固定为: 解析 `inject` 值 → 等待 entry 依赖 → 求值 `disabled` → 若启用则解析并应用 `intercept` → 检查插件依赖 → 插值并校验 `config` → 运行插件.
- **Reason given:** 未说明.
- **Quote:** "resolve `inject` values → wait for entry dependencies → evaluate `disabled` → if enabled, resolve and apply `intercept` → check plugin dependencies → interpolate and validate `config` → run the plugin."
- **Where:** issue body
- **Tags:** loader / spec; lifecycle; inject; L4

### #195 (续) entry 的 intercept 只作用于其后的插件作用域
- **Decision:** entry 注入作用域继承父级的 intercept 配置; 当前 entry 的 `intercept` 只作用于其后的插件作用域. 影响外层依赖检查的配置必须放进对象形式的 `inject` 或来自祖先. 注入不能依赖要先有自身服务才能求出的配置.
- **Reason given:** 未说明 (最后一句可读作对循环依赖的排除 (推断)).
- **Quote:** "The current entry's `intercept` only applies to the subsequent plugin scope." / "An injection cannot depend on configuration that requires its own services to be available first."
- **Where:** issue body
- **Tags:** isolation and intercept; inject; n

### #195 (续) 禁用期间仍跟踪依赖; 服务字段变化不触发重新求值
- **Decision:** 禁用时也要等待缺失的依赖并保留依赖跟踪. 依赖丢失与恢复, 选项更新, 父级或隔离变化都要触发重新协调, 但服务字段的普通修改不意味着自动重新求值.
- **Reason given:** 未说明.
- **Quote:** "Wait for missing dependencies and retain dependency tracking while disabled. Reconcile on dependency loss/recovery, option updates, and parent/isolation changes. Ordinary mutation of service fields does not imply automatic re-evaluation."
- **Where:** issue body
- **Tags:** lifecycle; config update; inject / 读服务; l, m

### #195 (续) 依赖导致的拆除不算自我 dispose
- **Decision:** `entry.options` 中保留原始表达式, 求值失败要报告. 因依赖丢失而拆除的 entry 不能当作自我 dispose 处理, 不写入 `disabled: true`.
- **Reason given:** 未说明.
- **Quote:** "Preserve raw expressions in `entry.options`, report evaluation failures, and avoid treating dependency-driven teardown as self-disposal that writes `disabled: true`."
- **Where:** issue body
- **Tags:** errors; loader; lifecycle; i, q

### #243 Programmatic transactional HMR and package-level updates (issue, 2026-10-22, CLOSED)
- **Decision:** 把 HMR 拆成两部分: 一个不带 watcher 的程序化事务核心, 和一个新的 `fs` 服务 (提供 `watch`). include 改为注入 `fs`. `@cordisjs/plugin-hmr` 升主版本, 不以向后兼容为目标.
- **Reason given:** 生产环境的更新以包为单位, 需要以编程方式触发事务性重载. 文件事件, 防抖窗口以及跳过 `node_modules` 的图分析都不足以可靠地支撑这种更新.
- **Quote:** "File events, debounce windows and a graph analysis that skips `node_modules` are not a reliable basis for that." / "`@cordisjs/plugin-hmr` gets a major version bump, and keeping its current API backward compatible is not a goal."
- **Where:** issue body
- **Tags:** config update / reload / HMR; compatibility; core vs plugin; l

### #243 (续) 重启由宿主决定
- **Decision:** HMR 核心只报告需要重启的变化, 是否重启, 怎样重启由拥有进程的一方决定 (例如 CLI 的 daemon 服务).
- **Reason given:** 未说明 (他只说这个决定权属于拥有进程的一方).
- **Quote:** "The core only reports a change that requires a restart. Whether and how to restart is decided by whoever owns the process"
- **Where:** issue body
- **Tags:** config / restart / HMR; core vs plugin; l

### #243 (续) HMR 不依赖 loader, 改经 registry 找插件
- **Decision:** HMR 核心通过 registry 找到变化模块对应的插件 (模块命名空间或 CJS exports → `unwrapExports` → `registry.get()`), 不解析 entry 名, 也不碰 entry 内部.
- **Reason given:** 未说明.
- **Quote:** "It does not resolve entry names, and it does not touch entry internals (`_initTask`, `entry.innerFiber`, `tree.store`)."
- **Where:** issue body
- **Tags:** loader; core vs plugin; HMR

### #243 (续) 原地替换 `registry.replace`
- **Decision:** 核心新增 `registry.replace(oldPlugin, newPlugin)`. fiber 保留身份和 config, 换用新插件的 `inject` 与 `Config` 后重启, 失败的 fiber 会被重试. 每个 fiber 发一次 `internal/replace` 事件, `registry.delete()` 删除.
- **Reason given:** 持有 fiber 引用的代码 (如 `entry.innerFiber`, `ctx.plugin()` 的返回值) 仍然有效; 不受任何 loader entry 管理的插件也能被替换.
- **Quote:** "A fiber keeps its identity while the plugin implementation behind it is swapped." / "The fibers of `oldPlugin` keep their identity and config, take the `inject` and `Config` of `newPlugin`, and restart. A failed fiber is retried."
- **Where:** issue body
- **Tags:** HMR; lifecycle; failure 后; internal 事件; l, i, o

### #243 (续) 调用方提供根
- **Decision:** 一次 reconcile 只考虑调用方给出的根. watch 给出变化的文件, 包管理服务从安装前后的状态推出变化的包目录. 不经包管理服务对 `node_modules` 做的改动, 只有调用方显式给出根时才会被 reconcile.
- **Reason given:** 让开销与变化量成正比, 而不是与已加载的模块数成正比; 安装布局只需包管理服务知道.
- **Quote:** "A reconcile considers only the roots that its caller supplies, so that its cost is proportional to the change rather than to the loaded modules."
- **Where:** issue body
- **Tags:** performance; HMR; core vs plugin

### #243 (续) 失败语义
- **Decision:** 源码变化与包变化适用同一套规则. 第 1 阶段 (导入新模块, 检查导出) 失败时, 整个单元中止, 模块缓存与解析恢复, 旧实现继续运行. 第 3 阶段 (应用插件) 失败时, fiber 停在 FAILED, 与冷启动相同, 不回滚, 由下一次 reconcile 或用户操作重试.
- **Reason given:** 未说明 (只给了与冷启动一致这一类比).
- **Quote:** "If stage 3 fails (applying the plugin), the fiber is left FAILED, exactly as on a cold start. Nothing is rolled back; the next reconcile or user action retries it."
- **Where:** issue body
- **Tags:** errors / FAILED / retry; HMR; i, l

### #243 (续) 单一事务队列
- **Decision:** 只有一个事务队列, 嵌套事务被拒绝, 文件变化触发的工作排在正在运行的事务之后.
- **Reason given:** 未说明.
- **Quote:** "A single transaction queue. Nested transactions are rejected, and work triggered by file changes waits behind the running transaction."
- **Where:** issue body
- **Tags:** HMR; 并发; l

### #243 (续) 按单元原子
- **Decision:** S 集合 (被驱逐模块的依赖闭包) 相交的顶层 fiber 归为一个单元, 各单元独立提交或中止. 未变化的共享模块不被驱逐, 因此不会把单元连在一起.
- **Reason given:** 一个坏掉的包不再阻塞无关的更新.
- **Quote:** "This way, one broken package no longer blocks unrelated updates."
- **Where:** issue body
- **Tags:** HMR; errors; l, i

### #243 (续) HMR 的进程级替换在 dispose 时不还原
- **Decision:** HMR 启动时安装对 Node 内部的替换, dispose 时不还原, 由下一个 HMR 接管. 每个线程最多一个活跃的 HMR 实例.
- **Reason given:** 还原会让失效的缓存条目重新暴露出来.
- **Quote:** "HMR installs its replacements when it starts and does not restore them when it is disposed, since restoring them would expose the stale entries again."
- **Where:** issue body
- **Tags:** effects / teardown; HMR; k (推断: 一个有意不可逆的副作用)

### #243 (续) 身份模型的分工
- **Decision:** 把模块, 插件与 `apply` 的身份放进统一身份模型再议. 分工是 HMR 处理插件身份, 核心处理 `Config` 与 `inject`.
- **Reason given:** 多个模块可以导出同一个 `apply` 却不代表同一注册来源; fiber 不记录自己来自哪个模块或哪次导入.
- **Quote:** "HMR should work with plugin identity, while core handles `Config` and `inject`."
- **Where:** issue body (Follow-up work)
- **Tags:** core vs plugin; HMR; types

### #262 The file system service (issue, 2026-10-26, OPEN)
- **Decision:** 跨调用存在的资源 (watcher, 句柄, writer, 临时文件, 锁) 都是 effect, 绑定在调用方 fiber 上, 随 fiber dispose 释放, 插件不必手写 effect. writer 何时关闭由 fiber 决定, 不同于 Bun 那样让进程保持存活.
- **Reason given:** 这是 "Cordis 风格" API 的目标: 生命周期行为只实现一处, 插件省去手写 effect.
- **Quote:** "Resources that persist are effects. Watchers, open handles, streaming writers, temporary files and directories, and locks are released when the calling fiber is disposed." / "In Cordis, the fiber decides when the writer is closed."
- **Where:** issue body
- **Tags:** effects; lifecycle; teardown; core vs plugin; e, k

### #262 (续) 不兼容 `node:fs`, 用 Web 类型
- **Decision:** 接口用 Web 标准类型 (`Uint8Array`, Web Streams, `URL`, `AbortSignal`, `Blob`). 不复刻 `node:fs`, 也不提供把 `ctx.fs` 伪装成 `node:fs` 的适配器. 依赖 Node 的插件 (如 HMR) 把磁盘型 `fs` 写进使用约定, `ctx.fs` 不必报告自己的后端.
- **Reason given:** 数据可以在 `ctx.fs` 与 `fetch`, `Response`, `FormData` 之间直接传递, 无需转换; 抽象包也不依赖任何 Node 模块; 文件系统代码可以在 Node 以外运行.
- **Quote:** "Data then passes between `ctx.fs` and `fetch`, `Response`, `FormData` and similar APIs without conversion, and the abstract package does not depend on any Node.js module."
- **Where:** issue body
- **Tags:** types and API ergonomics; compatibility

### #262 (续) 抽象服务与薄实现分层
- **Decision:** `@cordisjs/fs` 承载全部 Cordis 特有逻辑 (路径解析, 权限, 资源绑 fiber, 错误归一, 原子写这类组合操作), 实现插件只实现原语. 后来落实为: 按最长前缀把位置路由给挂载的 provider, provider 缺少某个方法时以 `NotSupported` 失败.
- **Reason given:** 让实现保持薄, 也让生命周期行为集中在一处 (举例: include 和 loader 各自实现了一遍原子写和 Windows 下的重试).
- **Quote:** "Keeping implementations thin also keeps the lifecycle behavior in one place."
- **Where:** issue body
- **Tags:** core vs plugin; service declaration; effects

### #262 (续) 路径即 URL, base URL 归 fs
- **Decision:** 位置统一用 URL 表示. 字符串路径按字面理解 (`#`, `%` 都是路径字符). 每个 `fs` 实例有自己的 base URL, 取代 `ctx.baseUrl` (后者长期将被移除, 已由 #342/#346 落实).
- **Reason given:** URL 能以同样方式表示 Windows 路径, POSIX 路径和其他存储.
- **Quote:** "Locations are URLs, which represent Windows paths, POSIX paths and other storages in the same way." / "The base URL of each `fs` instance takes over the role of `ctx.baseUrl`, which is expected to be removed in the long term."
- **Where:** issue body
- **Tags:** types and API; compatibility / breaking

### #262 (续) isolate 选文件系统, intercept 定权限, 嵌套 intercept 取交
- **Decision:** `isolate` 决定用哪个 fs (实现和 base URL), `intercept` 决定权限. 嵌套 intercept 合并时取交集, 只会收窄, 不同于默认 `Service[mergeIntercept]` 的内层覆盖外层. 权限按逻辑位置检查 (跟随符号链接). 只覆盖经 `ctx.fs` 的调用, 所以这是配置层面的访问控制, 不是沙箱.
- **Reason given:** 插件可以自己调 `ctx.intercept('fs', …)`, 合并因此必须只收窄. 链接指向何处属于文件系统的配置, 由配置者负责, Node 的权限模型也是这样跟随链接.
- **Quote:** "Nested intercepts intersect. A plugin can call `ctx.intercept('fs', …)` itself, so merging the intercepts of nested contexts only narrows permissions" / "this is access control for configuration rather than a sandbox for untrusted code."
- **Where:** issue body
- **Tags:** isolation and intercept; service declaration; n

### #262 (续) 自有错误码; intercept 拒绝单独一个码
- **Decision:** `@cordisjs/fs` 定义自己的错误类型与错误码, 实现负责翻译. 被 intercept 拒绝的调用有专门的码, 与存储层拒绝区分.
- **Reason given:** 不让接口跟随 Node 的语义及其未来变化; 存储允许而配置不允许, 是另一种失败.
- **Quote:** "the codes are defined by `@cordisjs/fs`, so that the interface does not follow Node.js semantics or future changes there."
- **Where:** issue body
- **Tags:** errors; types; n

### #262 (续) `FileRef` 不实现 `Blob`
- **Decision:** 从 `ctx.fs` 得到的 `Blob` 保有 `Blob` 的完整契约 (同步可知的 `size`). `ctx.fs.file()` 同步返回自有类型 `FileRef`, 它不实现 `Blob`.
- **Reason given:** 惰性引用不读存储就不知道 `size`, Bun 的 `S3File.size` 因此是 `NaN` 并被弃用.
- **Quote:** "A `Blob` obtained from `ctx.fs` keeps the full contract of `Blob`, including a `size` known synchronously."
- **Where:** issue body
- **Tags:** types and API ergonomics

### #262 (续) 接口定稿前不要动手实现
- **Decision:** 本 issue 是讨论, 只定下几个高层选择. 接口定下来之前不要照当前状态开始实现.
- **Reason given:** 工作项要等接口定下后才填写.
- **Quote:** "Please **DO NOT** start an implementation from the current state of this issue: the work items will be filled in once the interface is settled."
- **Where:** issue body
- **Tags:** process

### #309 Support Plug'n'Play in package-level updates (issue, 2026-11-10, OPEN)
- **Decision:** 不支持的布局 (Plug'n'Play) 在改动项目之前就被拒绝. 要支持它, 需要在运行中的进程里刷新 PnP 解析数据, 并把安装的变化报告为能匹配已加载模块的根.
- **Reason given:** 在 PnP 下进程仍按旧的解析数据解析, 包又多从归档提供, 只报告变化的目录不能让重载看到新装的包.
- **Quote:** "After an installation, the running process still resolves through the previous data, so that reporting the changed directories alone does not make a reload observe the installed packages."
- **Where:** issue body
- **Tags:** HMR; errors (先拒绝再修改); l

### #369 Replace the loader service with spec, group and include components (issue, 2026-11-20, CLOSED)
- **Decision:** 移除 `Loader` 组件, `loader` 服务和 `Context#loader`. entry 模型作为无副作用的库保留, 取消 "根树" 的全局寻址: 组件只能接触包含它的那棵树.
- **Reason given:** `Group` 和 `Include` 只用 loader 定义的模型, 却必须依赖 loader (yakumo 加载 loader 只是为了满足这个依赖). 另一个原因是全局监听器的问题, 见下一条.
- **Quote:** "Function 1 is removed: a component reaches only the tree that contains it." / "A component reaches only its own tree. No object provides access to all trees."
- **Where:** issue body
- **Tags:** loader / spec / group / include; core vs plugin; compatibility / breaking

### #369 (续) 行为附在 fiber 上, 不靠过滤全局事件
- **Decision:** 创建 fiber 的组件在创建时把行为交给该 fiber, 不再在根上注册全局 `internal/*` 监听器并逐个过滤 fiber. 由此 `registry.use()` 的第三个参数改为内部选项: 创建者提供 `config`, `commit`, `dispose` 回调, 只作用于这个 fiber, 跨重启持续存在. `internal/commit` 事件删除.
- **Reason given:** 这些全局监听器假定只有一个 loader; 有第二个实例时两者都会作用于每个 entry, 一次 `fiber.update()` 会让 `tree.commit()` 跑两次. 改成附在 fiber 上之后, 每个组件都能实例化多次.
- **Quote:** "These listeners assume that exactly one loader exists." / "A component that creates a fiber passes its behavior to that fiber when it creates it, instead of filtering a global event, so that every component can be instantiated more than once."
- **Where:** issue body
- **Tags:** meta-level hooks; events; core vs plugin; o

### #369 (续) 等待即等待 fiber; entry 的生命周期全部放进 fiber
- **Decision:** 实现 spec 的所有工作都在 fiber 生命周期之内, 子树是否已定由其 fiber 判断. 导入失败的 spec 就是一个 FAILED fiber (#154).
- **Reason given:** 现状下 entry 从创建到第一个 fiber 出现这段时间不属于任何 fiber 生命周期, 造成四类问题: 等待者观察不到, 导入失败只记日志无法观察, 并发要靠显式检查, 转移后 disposer 归属错误.
- **Quote:** "Waiting is waiting for fibers. All work of realizing a spec takes place within fiber lifecycles, so that the settlement of a subtree is determined from its fibers."
- **Where:** issue body
- **Tags:** lifecycle / fiber states; errors / FAILED; a, i

### #369 (续) spec 是声明; 环境归容器, 实例归 spec 组件
- **Decision:** spec 分成环境部分 (`id`, 位置, `inject`, `isolate`, 由容器实现) 和实例部分 (`name`, `config`, `disabled`, `intercept`, 由 spec 组件实现). spec 组件拿不到 `id`, `inject`, `isolate`, 也不依赖容器, 声明的变化经自身 fiber 的 `commit` 回调上报. 容器建 spec fiber 时, `inject` 作为 fiber 的属性传入, 不放进 config.
- **Reason given:** 未说明 (他只陈述了这条原则).
- **Quote:** "The environment of a spec belongs to its container. The spec component receives neither `id` nor `inject` nor `isolate`, and does not depend on the container"
- **Where:** issue body
- **Tags:** loader / spec; inject; service declaration; c (推断: inject 在创建时静态给定)

### #369 (续) group 是普通组件; disabled 是声明的一部分
- **Decision:** 禁用的 spec 有 spec fiber 但没有 inner fiber. group 是普通组件, 禁用的 group 不运行, 它停止时成员随之 dispose. `group` 选项删除, group 的 verdict 只通过停止成员这一种方式影响成员. 成员列表写成 `!!raw`, 不被插值, 并保持对象身份.
- **Reason given:** 成员在各自的 context 中求值; 容器按引用识别成员列表.
- **Quote:** "A group is an ordinary component in this respect: a disabled group does not run, and its members are disposed when it stops."
- **Where:** issue body
- **Tags:** loader / group; lifecycle; parent-child teardown; j

### #369 (续) spec 组件的协调规则
- **Decision:** spec 组件维护三个结果 (disabled 判定, intercept 值, 已导入的组件及其模块键), 从第一个缺失或过期的结果继续协调: 未变化的值不重新求值; 判定为真时 dispose inner fiber 并丢弃组件 (重新启用时重新导入, 以便用上 HMR 重载后的模块); 导入结果只有在模块键仍是当前的时候才应用; 任一结果失败就 dispose inner fiber 并让 spec fiber 失败; 否则创建 inner fiber, 或用 `innerFiber.update(config, true)` 传入新 config.
- **Reason given:** 重新导入是为了用上 HMR 重载的模块; 无条件创建是为了改正任何一个值都能恢复组件.
- **Quote:** "The outcome of an import, success or failure, is applied only if its module key is still current; otherwise the current key is imported." / "A failure of any result disposes the inner fiber and fails the spec fiber."
- **Where:** issue body
- **Tags:** config update / reload; errors / FAILED; abandoning in-flight load; h, i, l

### #369 (续) config 在 inner fiber 的上下文中插值
- **Decision:** `config` 原样传给 inner fiber, 由 inner fiber 的 `config` 回调在每次加载时, 在 schema 校验之前, 在 inner fiber 的上下文中插值.
- **Reason given:** 让表达式读取组件自身 `inject` 中的服务.
- **Quote:** "so that an expression reads the services of the `inject` of the component."
- **Where:** issue body
- **Tags:** inject / 读服务; config; m

### #369 (续) spec fiber 的状态代表整个组件
- **Decision:** inner fiber 失败时 spec fiber 也失败, 等待 spec fiber 涵盖 inner fiber 的加载, 容器因此不必接触 inner fiber. 改 `name` 或重新启用时导入组件, spec fiber 不重启. update 不等待 spec fiber 的加载.
- **Reason given:** 那次加载可能正是运行调用者的加载 (等待会等到自己).
- **Quote:** "an update does not wait for the load of the spec fiber, which may be the load that runs its caller."
- **Where:** issue body
- **Tags:** lifecycle / fiber states; errors; a, i

### #369 (续) 对 core 提出的要求
- **Decision:** 计划要求 core 提供: update 失败的 fiber 保留实例, 由它处理下一次 update; update 的异步工作 (如导入) 计入对 fiber 的等待, 被更新的 update 或 fiber 的 unload 取代后不再应用; 一个 fiber 能跟随另一个 fiber 的失败与加载, 而不必监听所有 fiber 的 `internal/status`.
- **Reason given:** spec 组件需要这些行为; 前两条正是 #194 的内容.
- **Quote:** "a fiber that fails on an update keeps its instance, which handles the next update;" / "is not applied once a newer update or the unload of the fiber has superseded it;"
- **Where:** issue body
- **Tags:** lifecycle; errors / FAILED / retry; config update; meta-level hooks; h, i, l, o

### #369 (续) `fiber.leak(dispose)` 原语与转移时的归属
- **Decision:** core 新增原语 `fiber.leak(dispose)`: 从 fiber 上移除一个已登记的 disposer (`effect()` 的返回值, 或 `ctx.use()` 所建 fiber 的 `dispose`), fiber unload 时不再调用它, 责任交给调用者. 树内转移时, 源 group 用 `leak` 交出 spec fiber 的 disposer, 目标 group 用 `effect()` 接手. 跨树转移等于先删除再创建.
- **Reason given:** 现状下转移只改 entry context 的原型, 不改 disposer, 旧 group 被移除时会连带 dispose 已转走的 entry, 还会误写 `disabled: true`.
- **Quote:** "`fiber.leak(dispose)` is a primitive of core: it removes a disposer registered on a fiber, ... so that the fiber no longer calls it when it is unloaded, and the caller becomes responsible for it."
- **Where:** issue body
- **Tags:** effects; teardown; parent-child; 单个 effect; k, q, j

### #369 (续) settlement: `tree.await()` 不因失败而拒绝
- **Decision:** `tree.await()` 在树及其嵌套树没有待完成的生命周期工作时 resolve, 包括已离开树的 spec 的 dispose (树一直持有这些 dispose, 直到完成). 不论结果如何都 resolve: 失败通过 spec fiber 的状态观察; dispose 不会 reject, disposer 的错误由 core 经 fiber 的 logger 报告.
- **Reason given:** 未单独说明 (失败通过 fiber 状态观察这一点, 本身就是给出的分工).
- **Quote:** "`tree.await()` resolves regardless of the outcome of this work. A failed spec is observed through the state of its spec fiber. A disposal does not reject: core reports the errors of disposers through the logger of the fiber."
- **Where:** issue body
- **Tags:** disposer failure; errors; unload; f, g

### #369 (续) 树操作不等待自己启动的工作
- **Decision:** `create()`, `update()`, `remove()` 把声明应用到节点和 fiber 后立即返回, 不等待它们启动的生命周期工作. 需要实现后状态的调用者在操作之后再 `await tree.await()`.
- **Reason given:** 调用者可能是同一棵树里的 spec, 它自己的 fiber 就属于这些工作 (比如移除自己的组件, 或包含它的 group). 等待会等到调用者自己.
- **Quote:** "an operation that waited for the work would wait for its caller."
- **Where:** issue body
- **Tags:** lifecycle; 并发; disposing a child fiber; q, g

### #369 (续) 树不等待成员
- **Decision:** `Include`, `Group` 和内存树在建好自己的 spec 后就进入 ACTIVE, 不等成员. 等待一律显式进行 (`tree.await()`; cli 等包含它的树定下来再执行命令行). 让树等待成员并随成员失败的严格模式, 可以在此基础上另加.
- **Reason given:** 未说明.
- **Quote:** "A tree does not wait for its members: `Include`, `Group` and the in-memory tree become ACTIVE once their specs have been created. Waiting is explicit"
- **Where:** issue body
- **Tags:** lifecycle / fiber states; loader / group / include; a, i, L4

### #369 (续) group 与 include 的 update 处理器同步建 fiber
- **Decision:** group 与 include 的 `internal/update` 处理器同步地创建和更新 fiber, 只有 spec 组件异步导入. 异步部分不属于 fiber 生命周期 (#194), 所以 include 等待文件读取的那部分不计入 settlement, 为此保留 `Include.flush()`.
- **Reason given:** 让实现后的状态跟随最新声明, 它们启动的工作也能被 settlement 覆盖.
- **Quote:** "The group and include handlers create and update fibers synchronously, so that the realized state follows the latest declaration and the work they start is covered by settlement"
- **Where:** issue body
- **Tags:** config update; lifecycle; h, l

### #369 (续) 改名与行为变更分开
- **Decision:** `Entry` → `Spec` 等改名放在上述变更之后单独进行, 不与行为变更混在一起.
- **Reason given:** 未说明.
- **Quote:** "This is done after the changes above, separately from changes of behavior."
- **Where:** issue body
- **Tags:** process; compatibility

#### 本批要点

- **o (meta-level `internal/*` hooks), 支持我们的选择:** #369 明确放弃用全局 `internal/*` 监听器过滤 fiber 的做法. 理由是这种做法假定只有一个 loader, 有两个实例时一次 update 会提交两次. 替代方案是创建者在建 fiber 时交给它的回调, 只作用于这个 fiber, 跨重启持续存在, `internal/commit` 随之删除. 这与演算不把元层钩子当作基本构造相符.
- **k / q / j (单个 effect, 子 fiber, 父子顺序):** #369 新增 core 原语 `fiber.leak(dispose)`, 它从 fiber 上摘下一个 disposer 但不运行, 责任转给调用者, 用来在 group 之间转移 spec fiber 的归属. "改变所有权而不拆除" 这个操作, 演算里目前没有对应物, 值得在 k/q 的建议里正面回应.
- **f (disposer 失败):** #369 规定 dispose 不会 reject, disposer 的错误由 core 经 fiber 的 logger 报告, `tree.await()` 不论结果如何都 resolve. 这是 Cordis 对 f 的明确立场, 我们对 disposer 失败的处理若有不同, 要以这句话为对照.
- **i (失败之后) 与 a (状态):** #243 规定应用插件失败时 fiber 停在 FAILED, 与冷启动一样不回滚, 由下次 reconcile 或用户操作重试. #369 规定导入失败的 spec 就是 FAILED fiber, 并要求 core 让 "update 失败的 fiber 保留实例, 由它处理下一次 update". 可见他倾向于 FAILED 可恢复, 恢复由外部驱动.
- **h / l (放弃进行中的加载, 配置更新):** #194 给出的期望是旧 update 不覆盖新状态, 不影响替换后的执行, dispose 后不留资源, 也不能因为 update 重叠就强制 unload. #369 的 spec 组件按模块键丢弃过期的导入结果. 两者都支持 "被取代的进行中工作不得生效" 这条语义.
- **L4 与 g (急切加载, 拆除等待依赖者):** #369 规定树在建好 spec 后即 ACTIVE, 不等成员, 树操作也不等待自己启动的工作. 理由是等待可能等到调用者自身. 这条理由正可用来检验我们 "拆除等待依赖者" 这类等待语义有没有自等待死锁.
- **m / n (读未声明服务, isolate 与 intercept):** #195 按作用域逐项规定 entry 选项求值时可见的服务, 并说明 "服务字段的普通修改不触发重新求值". #262 规定 fs 的嵌套 intercept 取交集, 而默认的 `mergeIntercept` 是内层覆盖外层, 并说明它是 "配置层面的访问控制, 不是沙箱". 可见 intercept 的合并语义由各服务自定, 核心不规定.
- **effects 与 core vs plugin:** #262 把跨调用存在的资源都定为绑在调用方 fiber 上的 effect, "由 fiber 决定何时关闭". #243 却让 HMR 安装的进程级替换在 dispose 时有意不还原. 这是一个他明说的不可逆副作用的例外, 理由是还原会重新暴露失效的缓存.

## Shigma 开的 PR：core（上）

来源: b2_shigma_prs_core_1.txt. 本批几乎全是 PR description (可能由工具起草), 只有 #281 有 Shigma 的 comment. 正文为空、只有标题的 PR, 仅在标题本身表达了语义选择时收录, Where 记为 "PR title".

### #189 fix(core): track reload revisions in fiber epochs (PR, 2026-10-10, MERGED)
- **Decision:** 把 reload 修订号纳入依赖 epoch: 并发的多次更新收敛到最新 config; 被取代的 load 直接跳过, 它的失败不能覆盖新目标, 但它的 effect 照样清理.
- **Reason given:** 在收敛到最新 config 的同时保留 dependency inertia.
- **Quote:** "Include a reload revision in the dependency epoch so concurrent updates converge on the latest config while preserving dependency inertia. Skip superseded loads and prevent their failures from overriding the new target, while retaining effect cleanup."
- **Where:** PR description
- **Tags:** config update / reload; lifecycle; errors; l, h, i

### #196 fix(core): dispose providers after their dependents (PR, 2026-10-13, MERGED)
- **Decision:** 卸载按已提交的依赖关系排序: provider 要等它所提供绑定的全部 dependent 卸载完, 才清理自己的 effect; 无关 fiber 和兄弟 effect 仍然并发清理. 撤回一个绑定只等这个绑定的 consumer, 不等 consumer 随后的 reload. 已注入视图与自身 provision 分开; 每个绑定有唯一身份, 同一 provider 替换服务也会触发 dependent reload. 父 fiber 拆除引起的子 entry 卸载不写成 disabled.
- **Reason given:** 原先 provider 可能在 dependent 的异步清理还没结束时就拆掉资源, consumer 手里拿着已拆除的服务.
- **Quote:** "A provider waits for all of its provisions' dependents to finish unloading before disposing its effects. Unrelated fibers and sibling effects retain concurrent cleanup."
- **Where:** PR description
- **Tags:** unload/teardown order; provide; isolation; loader; b, e, g, j, n

### #206 feat(core): merge injected metadata before context intercepts (PR, 2026-10-14, MERGED)
- **Decision:** intercept 元数据的解析顺序: 先取管辖这次访问的声明所注入的元数据, 再按从外到内应用 context intercept, 所以 intercept 覆盖注入的默认值. intercept 解析与服务查找共用一套逻辑, 遵守自身 provision 与 isolation 边界. API 上把拦截元数据与插件 config 区分开 (`Service.metadata`, `resolveIntercept`, `mergeIntercept`, 默认浅合并、右侧优先).
- **Reason given:** 未说明 (只说明了 API 要"区分拦截元数据与插件配置").
- **Quote:** "Context intercepts therefore override injected defaults." / "The API now distinguishes interception metadata from plugin configuration"
- **Where:** PR description
- **Tags:** isolation and intercept; inject; types/API; compatibility; n

### #209 fix(core): stop service lookup at isolation boundaries (PR, 2026-10-15, MERGED)
- **Decision:** 服务查找在 isolation 边界处停止: `ctx.isolate(name)` 派生的 context 不再回退到 fiber 已注入的视图, 在它下面创建的插件也不继承外层 realm 的服务, 必须自己 inject. 用当前 realm 再 isolate 一次 (pin) 同样构成边界. loader 在卸载前原地改写 realm key, 让旧的激活及其子 fiber 仍按它们提交时的视图拆除.
- **Reason given:** 未说明 (只说明了行为).
- **Quote:** "A plugin created under it must inject the service itself." / "an old activation and its children still tear down against the view they committed."
- **Where:** PR description
- **Tags:** isolation; inject; teardown; b, m, n

### #266 feat(core): in-place plugin replacement via `registry.replace()` (PR, 2026-10-27, MERGED)
- **Decision:** HMR 改为原地替换: fiber 保留身份 (uid、parent、config), 换上新实现的 `inject` 后重启. 重启是新实现的冷启动: 清除失败, FAILED 的 fiber 重试; 新实现不再注入的依赖被丢弃, 其 provider 重启时不再等它. 删除 `registry.delete()`. 已知限制: 同批重启时, 子 fiber 可能先在即将拆除的祖先下面加载一次; "不在即将清理的祖先下加载" 被认定为独立于 replace 的生命周期规则, 另开 issue.
- **Reason given:** 旧做法让所有指向旧 fiber 的引用失效, HMR 要修补 entry 内部状态; 包管理器也要做同样的替换, 不应背这些簿记. 对 apply 中等待 cordis 无法追踪的信号的情况: 这种依赖应表达为服务.
- **Quote:** "Restarting is a cold start of the new implementation. A failure is cleared, so a FAILED fiber is retried." / "such a dependency should be expressed as a service instead."
- **Where:** PR description
- **Tags:** config / reload / HMR; errors (FAILED, retry); lifecycle; compatibility; h, i, j, l

### #281 perf(core): access underscore fields without tracing (PR, 2026-11-02, OPEN)
- **Decision:** 放弃 (暂不合并) "以 `_` 开头的成员不经追踪代理" 的优化. 从对象外部调用私有成员没有保证的行为, 测试不应把哪种结果固定为预期; `_` 字段里的被追踪值仍在使用处追踪, 这一点是有意的.
- **Reason given:** 若不在使用处追踪私有字段里的服务, 通过它注册的 effect 会比调用者活得更久; 而私有方法的返回值不再被追踪, 给追踪规则引入了额外的不一致, 他不确定这个取舍是否值得.
- **Quote:** "A private member called from outside the object has no guaranteed behavior." / "without this, an effect registered through it would outlive the caller." / "I am not sure that introducing this additional inconsistency into the tracing rules is the right trade-off."
- **Where:** comment (回应 PerryLink 的 review)
- **Tags:** performance; effects; types/API; process; m

### #296 feat(core): support `DisposableList.unshift()` (PR, 2026-11-06, MERGED)
- **Decision:** `internal/update` 监听器支持 `prepend`. `DisposableList.clear()` 改为按列表顺序返回, 由 `Fiber` 自己反转后清理 effect (即 fiber 级 effect 仍按逆序处理). 已 dispose 的 fiber 不会再被之后的服务通知加载.
- **Reason given:** 未说明.
- **Quote:** "`DisposableList.clear()` now returns the removed values in list order instead of reversed order. `Fiber` reverses them itself when disposing its effects." / "A disposed fiber is no longer loaded by a later service notification."
- **Where:** PR description
- **Tags:** unload order; events; lifecycle; compatibility; e, o

### #307 refactor!: rename plugin to component (PR, 2026-11-10, MERGED)
- **Decision:** "plugin" 概念改名为 "component", `ctx.plugin()` 改为 `ctx.use()`; 旧方法保留为 deprecated 别名; 包名去掉 `plugin-` 前缀.
- **Reason given:** 未说明.
- **Quote:** "`ctx.plugin()` is renamed to `ctx.use()`, and `registry.plugin()` to `registry.use()`. The old methods remain as deprecated aliases."
- **Where:** PR description
- **Tags:** types/API; compatibility

### #322 chore: release v4.0.0-rc.13 (PR, 2026-11-12, MERGED)
- **Decision:** (汇总 #245) loader entry 的 `inject` 属于外层 fiber: 依赖齐备后才在内层 fiber 运行组件, 不再并入组件自己的 `inject`; 要为组件配置服务用 `intercept`. `disabled`、`intercept` 只用 entry 的依赖求值, `config` 另加组件的依赖; entry 的 `intercept` 只作用于组件, 不作用于 entry 的依赖.
- **Reason given:** 未说明.
- **Quote:** "The `inject` of an entry belongs to an outer fiber, which runs the component in an inner fiber once the dependencies of the entry are available. It is no longer merged into the `inject` of the component"
- **Where:** PR description (release notes)
- **Tags:** loader / spec; inject; intercept; compatibility; n

### #337 build: type-check tests in CI (PR, 2026-11-14, MERGED)
- **Decision:** CI 对每个包的测试做类型检查, 并且对照包实际发出的声明文件检查.
- **Reason given:** 未说明.
- **Quote:** "so that the tests are checked against the declarations that the package emits"
- **Where:** PR description
- **Tags:** process; types

### #353 fix(core): wait for an effect teardown already in progress (PR, 2026-11-16 起, MERGED 2026-12-06)
- **Decision:** `ctx.effect()` 返回的 disposer 与 await 得到的 disposer 共享同一次 teardown, 幂等. effect 在 teardown 结束前一直留在 fiber 的 disposables 里; fiber 卸载会等已经开始的手动清理或失败回滚, 再去拆上游服务. setup 错误与 teardown 错误分开报告.
- **Reason given:** 否则 effect 还在使用的服务会被提前拆除 (示例: `flush()` 尚未完成时 `foo` 已被 dispose).
- **Quote:** "When the fiber unloads while a teardown started earlier is still in progress, the unload waits for that teardown, so services the effect depends on are not disposed while it still uses them."
- **Where:** PR description
- **Tags:** effects; unload order; disposer failure; e, f, g, k

### #368 refactor!: pass entry behaviour to fibers through options (PR, 2026-11-20, MERGED)
- **Decision:** loader 不再注册全局 `internal/*` 监听器, 改为通过 `registry.use()` 的 options (`config`/`commit`/`dispose` 回调) 把 entry 行为交给它自己的 fiber; 删除 `internal/commit` 事件与 `fiber.entry`.
- **Reason given:** 全局监听使同一 context 里的第二个 loader 也会作用于第一个 loader 的 entry (一次 update 报两次 commit); 回调只关乎这个 fiber, 生命期与它相同.
- **Quote:** "the options carry callbacks that concern this fiber only and last as long as it." / "a second loader in the same context ... no longer acts on the entries of the first"
- **Where:** PR description
- **Tags:** loader; meta-level hooks; core vs plugin boundary; compatibility; o, l

### #375 types: make underscore-prefixed members private (PR, 2026-11-23, MERGED)
- **Decision:** `_` 前缀成员在类型上设为 private; 同包内其他代码用元素访问; 已被其他包或仓库使用的保持 public.
- **Reason given:** 这些成员在类外只在本包内使用; 元素访问仍受类型检查.
- **Quote:** "Their names start with an underscore, and outside their own classes they are only used within their own packages."
- **Where:** PR description
- **Tags:** types/API; compatibility

### #383 refactor!: move official services into the `std` namespace (PR, 2026-11-25, MERGED)
- **Decision:** 官方组件的服务改名为 `std:*`; core 服务 (`events`、`reflect`、`registry`、`logger`) 与 loader 保持原名. `ctx.std.foo` 等价于 `ctx['std:foo']`, 受同一 `inject` 检查; `std` 本身不是服务, 不能 provide. 关联名分隔符从 `.` 改为 `:`.
- **Reason given:** 防止第三方组件选的服务名与以后新增的官方服务冲突.
- **Quote:** "so that a service name chosen by a third-party component cannot collide with an official service added later." / "The property `std` itself is not a service and cannot be provided."
- **Where:** PR description
- **Tags:** provide / service name conflicts; inject; compatibility; c, m

### #396 fix(core): isolate listener errors in `ctx.emit()` (PR, 2026-11-29, MERGED)
- **Decision:** `ctx.emit()` 中一个监听器的错误被隔离, 不影响其他监听器.
- **Reason given:** 未说明 (正文为空).
- **Quote:** "isolate listener errors in `ctx.emit()`"
- **Where:** PR title
- **Tags:** events dispatch; errors

### #397 feat(core)!: bail on any non-nullable listener result (PR, 2026-11-29, MERGED)
- **Decision:** bail 式派发在任何非 nullable 的返回值处停止 (破坏性变更).
- **Reason given:** 未说明 (正文为空).
- **Quote:** "bail on any non-nullable listener result"
- **Where:** PR title
- **Tags:** events dispatch; compatibility

### #398 fix(core): serialize config updates with the fiber lifecycle (PR, 2026-11-29, MERGED)
- **Decision:** fiber 一次只跑一个阶段 (load、接受 config、unload 依次进行), `fiber.inertia` 代表在途阶段; `internal/update` 链成为新状态 `UPDATING`. 阶段进行中提交的 config 放进单槽, 新的替换旧的. 处理器失败使 fiber 进入 `FAILED`, 除非执行已被替换; 向已 dispose 的 fiber 提交 config 不报错; `internal/status`/`internal/service` 监听器抛错报给 logger, 不中断转换. `dispose()` 等运行中的 update 链.
- **Reason given:** 让处理器不再在"决定其执行是否仍是目标"的生命周期之外运行; 更新不能用旧工作覆盖新状态. 对 #325 的方案: 传播监听器的抛错会使转换中止, 且在 `internal/service` 处会让 fiber 永远停在 `UPDATING`.
- **Quote:** "A fiber runs one phase at a time. It loads, accepts configurations and unloads in sequence" / "An update therefore cannot overwrite newer state with older work"
- **Where:** PR description
- **Tags:** lifecycle; config update; errors; meta-level hooks; a, i, l, o

### #400 fix(core): clear the failure of a fiber when it is disposed (PR, 2026-11-29, MERGED)
- **Decision:** fiber 被 dispose 时清除它记录的失败.
- **Reason given:** 未说明 (正文为空).
- **Quote:** "clear the failure of a fiber when it is disposed"
- **Where:** PR title
- **Tags:** errors; lifecycle; a, i

### #403 fix(core): commit a fiber update only when its config is applied (PR, 2026-11-30, MERGED)
- **Decision:** `update()` 在接受前先解析 config, 只在应用时 commit; 返回的 promise 报告"是否被接受", 不报告执行结果 (执行由 `settle()` 报告). 阶段中提交的更新入栈, 结束时从最新的开始解析, 第一个解析成功的被应用并取代更早的, 结果等同于按提交顺序逐个应用. `internal/update` 链或 commit 失败不再 reject update. `options.commit` 不得改变 fiber 状态.
- **Reason given:** 使被取代或非法的 config 永远不会被 commit (由描述得出的目的).
- **Quote:** "The returned promise reports whether the config was accepted, not the result of the execution." / "The outcome equals that of applying the updates one by one in the order they were submitted."
- **Where:** PR description
- **Tags:** config update; errors; loader; types/API; l, o

### #410 feat(core)!: make fiber thenable and return it from `use()` (PR, 2026-12-03, MERGED)
- **Decision:** `Fiber` 实现 `PromiseLike`: 等到稳定状态 (`ACTIVE`/`PENDING`/`FAILED`/`DISPOSED`) 后, 失败则 reject, 类组件则 resolve 为实例, 否则为 `undefined`. `use()` 直接返回 fiber 本身, 不再返回包装对象.
- **Reason given:** 返回的 fiber 与回调里的 `this`、事件收到的 fiber 是同一个, 可以直接比较.
- **Quote:** "`fiber.then()` waits until the fiber is in a settled state, i.e. `ACTIVE`, `PENDING`, `FAILED` or `DISPOSED`" / "so it can be compared with them without `.ctx.fiber`."
- **Where:** PR description
- **Tags:** lifecycle states; types/API; compatibility; a

### #412 feat!: replace @cordisjs/loader with spec, group and include (PR, 2026-12-04, MERGED)
- **Decision:** 删除 `@cordisjs/loader`, 改由 `spec`/`group`/`include` 承担. Group 不声明 `inject`, 直接用 `Spec` 创建子 fiber; 每个条目必须有唯一的显式 `id`; 把声明在 group 之间移动 = 在源 group 销毁实例、在目标 group 新建 (不再保留实例的跨文件移动). host 回调的同步抛错与 rejected promise 都被隔离. 文件更新有形状错误时整体拒绝, 正在运行的声明不变.
- **Reason given:** Group 不 inject 是为了让 isolate `std:fs` 不会停掉 group 及其子项; 其余未说明.
- **Quote:** "It declares no `inject` and creates children directly with the `Spec` class so isolating `std:fs` does not stop the group or its children." / "Moving a declaration between groups disposes the instance in the source group and creates a new instance in the target group."
- **Where:** PR description
- **Tags:** loader / spec / group / include; core vs plugin boundary; compatibility; l, n

### #414 fix(core): drain effect disposers with `SuppressedError` (PR, 2026-12-06, MERGED)
- **Decision:** 一个 effect 内收集的 disposer 按逆序串行执行, 某个抛错或 reject 后继续执行剩下的; 多个失败按执行顺序折叠成 `SuppressedError` 链, 单个失败原样抛出. 同步 setup 失败时总是重新抛出原 setup 错误, 回滚错误只记日志; 异步回滚登记在 fiber disposables 中, 卸载会等它.
- **Reason given:** 与 `DisposableStack` 的语义一致.
- **Quote:** "drains every collected disposer in reverse order even when an earlier disposer throws synchronously or rejects asynchronously" / "folded in execution order into a `SuppressedError` chain ... matching `DisposableStack`."
- **Where:** PR description
- **Tags:** effects; disposer failure; unload order; e, f, k

### #418 fix(core): dispose yielded component effects in LIFO order (PR, 2026-12-06, MERGED)
- **Decision:** 组件 `apply` 或 `[Service.init]()` 中 yield/return 的 disposer 进入串行作用域, 按 LIFO 依次清理; 直接注册而未 yield 的 effect (`ctx.on()`、`ctx.effect()`、`ctx.use()` 等) 仍留在 fiber 的并发列表, 卸载时彼此之间、与串行作用域之间并发. 手动清理一个被转移的子 effect 会在 teardown 结束后把它从父作用域移除. 跨 fiber 的 disposer 仍归原 fiber.
- **Reason given:** 未说明 (示例说明意图: 后 yield 的请求处理器先于 server 被清理).
- **Quote:** "now run sequentially in LIFO order instead of concurrently with directly registered fiber disposables." / "Directly registered effects ... that are not yielded remain in the fiber's concurrent disposable list and run concurrently"
- **Where:** PR description
- **Tags:** unload order and concurrency of disposers; effects; e, k, q

### #419 feat(core): add `fiber.isRunning`, `isReady` and `assertRunning` (PR, 2026-12-06, MERGED)
- **Decision:** `isRunning` = 未 dispose 且状态为 `LOADING`/`ACTIVE`/`UPDATING`; `isReady` = `ACTIVE` 或 `UPDATING`. 只有 running 的 fiber 能注册 effect、`use()`、`on()`, 否则抛 `NOT_RUNNING`. `restart()` 可用于任何未 dispose 的 fiber, 包括 FAILED (缺依赖时转 PENDING). http 请求不再注册 fiber effect, 因此 fiber 拆除期间仍可发请求.
- **Reason given:** 未说明.
- **Quote:** "restrict effect registration to running fibers via `Fiber.assertRunning()`, allow `Fiber.restart()` on any non-disposed fiber (including `FAILED`)"
- **Where:** PR description
- **Tags:** lifecycle states; errors (FAILED, restart); effects; a, i

### #420 refactor(core): rename `internal/plugin` to `internal/fiber` (PR, 2026-12-06, MERGED)
- **Decision:** `internal/fiber` 在 registry 成员关系改变之后、后续生命周期转换之前发出 (创建与 dispose 对称). `internal/fiber`、`internal/status`、`internal/replace` 监听器的同步错误被隔离、记日志, 不中断注册、替换或清理.
- **Reason given:** 让监听器看到已更新的 registry 成员关系 (由描述得出的目的); 错误隔离未另说明.
- **Quote:** "logging listener failures through `ctx.logger.error` without interrupting fiber registration, replacement or disposal."
- **Where:** PR description
- **Tags:** meta-level hooks; events; errors; o

### #421 fix(core): defer draining disposables by one microtask on unload (PR, 2026-12-06, MERGED)
- **Decision:** `Fiber._unload()` 开始时先延迟一个 microtask 再取 disposables 快照.
- **Reason given:** 让"同步 setup 触发了自身 fiber 卸载"的 effect 能在快照之前登记它的 disposer (或回滚句柄).
- **Quote:** "so that an effect whose synchronous setup triggers unloading of its own fiber registers its disposer (or pending rollback handle) before the unload snapshot is taken."
- **Where:** PR description
- **Tags:** unload; effects; h, e

#### 本批要点
- **卸载顺序 (e) 是分层的, 不是单一规则:** 一个 effect 内部的 disposer 严格逆序串行 (#414, 对齐 `DisposableStack`); 组件 yield 的 effect 进入串行 LIFO 作用域, 但直接注册的 effect 之间、与串行作用域之间仍并发 (#418); fiber 之间按依赖排序 (#196). 这部分支持我们"严格 LIFO 串行"的方向, 但 Shigma 有意把"未 yield 的直接注册"保留为并发, 与我们全串行的选择相反.
- **teardown 等 dependent (g) 是 Shigma 明确的契约:** provider 等所有 dependent 卸载完再清理 (#196), fiber 卸载等已在进行中的手动 teardown/回滚 (#353, #414); 无关 fiber 刻意保持并发. 支持我们的 g.
- **disposer 失败 (f):** 继续执行剩余 disposer, 多错折叠成 `SuppressedError` (#414); setup 错误与 teardown 错误分开报告 (#353). 可以作为我们 f 的直接对照.
- **失败后 (i):** `restart()` 能恢复 FAILED (#419), replace 是冷启动、清除失败并重试 (#266), dispose 清除失败 (#400), 被取代的 load 的失败不得覆盖新目标 (#189). 状态集新增 `UPDATING`, 并定义了 `isRunning`/`isReady` (#398, #419), 与 a 相关.
- **config/reload (l):** 一次一个阶段, 更新串行; 被取代的更新不 commit, 结果等同于按提交顺序逐个应用 (#398, #403). 与我们按事务看待 config 更新的立场一致.
- **服务名冲突 (c):** Shigma 用 `std:` 命名空间从约定上避免第三方与官方冲突 (#383), 而不是在插入时拒绝冲突; `std` 本身不可 provide. (推断, 来源是 bot 生成的 API 目录而非 Shigma 的文字) #415 删除了组件上的静态 `provide` 声明字段, 与我们"provide 集合静态声明"(c) 方向相反, 值得另行核实.
- **未声明读取 / isolation (m, n):** 服务查找在 isolation 边界停止, 边界下的组件"必须自己 inject" (#209); 私有字段里的服务仍在使用处追踪, 以免 effect 比调用者活得更久, 并且他拒绝了会破坏追踪规则一致性的性能优化 (#281). 立场是 inject 显式、不回退, 与我们收紧 m 的方向一致.
- **meta 层 hook (o):** loader 撤掉全局 `internal/*` 监听, 改为 per-fiber 回调, 理由是全局监听会让第二个 loader 作用于第一个的 entry (#368); `internal/*` 监听器的错误一律隔离、不中断转换 (#398, #420). 支持把 meta hook 收窄到 fiber 局部.

## Shigma 开的 PR：core（下）

说明: 本批全部是 Shigma 本人开的 PR, 且全部 MERGED, 没有讨论或评审。多数 PR 正文为空, 只有 github-actions 机器人贴的 API 目录 (api-catalog, 不算 Shigma 的话)。正文为空的 PR 只在标题本身陈述了一个语义选择、且与我们的主题直接相关时才收录, 这时 Where 写 "PR title"。长正文可能是借助工具起草的, 一律标 "PR description"。

### #424 chore: release v4.0.0-rc.15 (PR, 2026-12-07, MERGED)
- **Decision:** 配置加载从全局的 `@cordisjs/loader` 钩子改为可组合的组件 (`spec` / `group` / `include`), 各自管理自己的生命周期; 把条目移到另一个 group 会先释放原实例再新建一个, 而不是迁移。
- **Reason given:** 未说明 (只说是"composable components that manage their own lifecycles instead of global loader hooks")。
- **Quote:** "replacing `@cordisjs/loader` with composable components that manage their own lifecycles instead of global loader hooks" / "Moving an entry between groups disposes it and creates a new instance."
- **Where:** PR description (release notes)
- **Tags:** loader/spec/group/include; core vs plugin boundary; compatibility; l, o

### #424 chore: release v4.0.0-rc.15 (PR, 2026-12-07, MERGED)
- **Decision:** `await fiber` 解析为类组件的实例 (或 `undefined`), 不再是 fiber 本身; fiber 失败时 await 会 reject。
- **Reason given:** 未说明
- **Quote:** "Awaiting a fiber (such as `await ctx.use(plugin)`) now resolves to the instance of a class component (or `undefined`) instead of the fiber itself, and rejects if the fiber fails."
- **Where:** PR description (release notes)
- **Tags:** lifecycle/fiber states; errors and failure handling; types and API ergonomics; i

### #424 chore: release v4.0.0-rc.15 (PR, 2026-12-07, MERGED)
- **Decision:** 配置更新串行化进 fiber 生命周期, 成为新状态 `UPDATING`, 不再与加载/卸载并发; `fiber.update()` 先校验再接受, 返回的 promise 在应用并提交后兑现, 只对已应用的配置调用 `options.commit`。
- **Reason given:** 未说明
- **Quote:** "Config updates are now serialized into the fiber lifecycle as the new `FiberState.UPDATING` state instead of running concurrently with loading or unloading."
- **Where:** PR description (release notes)
- **Tags:** lifecycle/fiber states; config update/reload; a, l

### #424 chore: release v4.0.0-rc.15 (PR, 2026-12-07, MERGED)
- **Decision:** 效应的释放器共用一次 teardown, fiber 卸载会等它完成; 失败时仍按 LIFO 排空全部已收集的释放器, 多个错误折叠成 `SuppressedError`; 组件 yield 出的释放器、以及在 setup 中卸载自己 fiber 的效应, 也保持 LIFO。
- **Reason given:** 未说明
- **Quote:** "Effect disposers share a single teardown that fiber unload waits for, drain every collected disposer in LIFO order on failure (folding multiple errors into a `SuppressedError`), and preserve LIFO ordering for disposers yielded from components as well as effects whose setup unloads their own fiber."
- **Where:** PR description (release notes)
- **Tags:** effects; unload/teardown order; errors and failure handling; e, f, k

### #424 chore: release v4.0.0-rc.15 (PR, 2026-12-07, MERGED)
- **Decision:** 新增 `fiber.isRunning` (loading/active/updating) 与 `fiber.isReady` (active/updating); `fiber.restart()` 用来恢复失败的 fiber; `@cordisjs/http` 的请求不再注册为 fiber 效应, 这样卸载期间也能发请求。
- **Reason given:** http 一项给了理由: 让请求能在 teardown 期间运行。其余未说明。
- **Quote:** "`fiber.restart()` recovers a failed fiber, and `@cordisjs/http` requests no longer register a fiber effect so they can run during teardown."
- **Where:** PR description (release notes)
- **Tags:** lifecycle/fiber states; errors and failure handling (restart); effects; a, i

### #424 chore: release v4.0.0-rc.15 (PR, 2026-12-07, MERGED)
- **Decision:** `ctx.emit()` 中某个监听器抛错时, 其余监听器照常调用, 所有错误合并成一个 `AggregateError` 抛出; 释放 fiber 时清除它的失败记录。
- **Reason given:** 未说明 (列在 Bug Fixes 下)
- **Quote:** "core: call the remaining listeners of `ctx.emit()` when a listener throws, and throw the errors together as an `AggregateError`" / "core: clear the failure of a fiber when it is disposed"
- **Where:** PR description (release notes)
- **Tags:** events dispatch; errors and failure handling; i

### #428 fix(core): align `ctx.get()` with property access (PR, 2026-12-08, MERGED)
- **Decision:** `ctx.get(name)` 的解析规则与属性访问 `ctx[name]` 一致; rc.16 发布说明补充: 同时去掉了 `strict` 参数。
- **Reason given:** 未说明 (正文为空)
- **Quote:** (title) "align `ctx.get()` with property access"; (#481) "`ctx.get()` removes its `strict` parameter and aligns its resolution rule with property access."
- **Where:** PR title; release notes #481
- **Tags:** inject / ctx.get / reading undeclared services; m

### #443 feat(core): add `fiber.settled` (PR, 2026-12-11, MERGED)
- **Decision:** 新增同步可读的 `fiber.settled`: 处于惯性阶段 (`LOADING` / `UPDATING` / `UNLOADING`) 时为 `undefined`, 其他时候是以 `state` 区分的联合类型 (ACTIVE 带 value, FAILED 带 error, PENDING 带 missing, DISPOSED)。`fiber.then()` 把可 then 的实例原样交给 onFulfilled。
- **Reason given:** 未说明
- **Quote:** "`fiber.settled` returns `undefined` while an inertial phase (`LOADING`, `UPDATING` or `UNLOADING`) is in flight, and a discriminated union keyed by `state` otherwise"
- **Where:** PR description
- **Tags:** lifecycle/fiber states; types and API ergonomics; a, b

### #448 feat(core): add `EventEmitter` and host-scoped internal events (PR, 2026-12-12, MERGED)
- **Decision:** 新增 `EventEmitter`; `internal/*` 事件从全局事件总线移到派发它们的宿主对象上 (`ctx.fiber.on('update')`、`ctx.registry.on('fiber'|'status'|...)`、`ctx.reflect.on('get'|'set'|'service')`)。监听器归属于"取到这个 emitter 时所经过的 context", 该 context 的 fiber 卸载时移除监听器。`internal/listener` 改为 `register` 选项 (瀑布式拦截), `internal/dispatch` 删除。
- **Reason given:** 未说明设计动机; 只说明了归属规则。
- **Quote:** "A listener belongs to the context through which the emitter is reached: the calling context when the host is accessed through `ctx`, as for a service, and the context passed to the constructor otherwise. It is removed when the fiber of that context unloads."
- **Where:** PR description
- **Tags:** events dispatch and listener removal; meta-level hooks; o, p

### #448 (续) (PR, 2026-12-12, MERGED)
- **Decision:** 转发过来的 `internal/update` 监听器只作用于自己 context 的 fiber, `{ global: true }` 不再能观察所有 fiber 的更新。
- **Reason given:** 未说明
- **Quote:** "A forwarded `internal/update` listener is scoped to the fiber of its context, so `{ global: true }` no longer observes the updates of every fiber."
- **Where:** PR description
- **Tags:** config update; meta-level hooks; compatibility; o, l

### #450 feat(core): add `emitAsync`, `bailAsync` and `cascade` (PR, 2026-12-12, MERGED)
- **Decision:** 派发方法按它们实际做的派发方式改名: `parallel` 改为 `emitAsync`, `serial` 改为 `bailAsync`, `waterfall` 改为 `cascade`; 旧名作为 deprecated 别名保留, 但在文档中隐藏。
- **Reason given:** 以派发方式命名 ("after the dispatch they perform")。
- **Quote:** "This pull request renames three dispatch methods of `EventEmitter` and `Context` after the dispatch they perform. The previous names remain as deprecated aliases with the same signatures."
- **Where:** PR description
- **Tags:** events dispatch; types and API ergonomics; compatibility

### #452 fix(core): keep the def site of services read by `ctx.get()` (PR, 2026-12-13, MERGED)
- **Decision:** `ctx.get()` 追踪返回的服务时, 采用与属性读取相同的定义点 (def site): 服务方法里的 `this.ctx.get('inner')` 和 `this.ctx.inner` 一样, 把外层服务的 context 视为调用者。
- **Reason given:** 两种读法应当一致; 原来的行为让被返回的服务误把方法的调用者当成自己的调用者。
- **Quote:** "This pull request makes `ctx.get()` trace the returned service with the same def site as a property read." / "previously traced it with the use site only, so the returned service reported the caller of the method as its caller."
- **Where:** PR description
- **Tags:** inject / ctx.get; isolation; m

### #460 feat(core)!: drop boolean shorthand for `EventOptions` (PR, 2026-12-14, MERGED)
- **Decision:** 删除 `EventOptions` 的布尔简写, 必须写成对象 `{ prepend: true }`。
- **Reason given:** 未说明
- **Quote:** "Remove the `boolean` shorthand for `EventOptions` in `EventEmitter.on()` and `EventEmitter.once()`. Listener options must now be passed as an `EventOptions` object."
- **Where:** PR description
- **Tags:** types and API ergonomics; compatibility; events

### #466 fix(core): resolve declared services from the committed view (PR, 2026-12-15, MERGED)
- **Decision:** 已声明 (inject) 的服务从本次执行的已提交视图 (committed view) 中解析。
- **Reason given:** 未说明 (正文为空)
- **Quote:** (title) "resolve declared services from the committed view"; (#481) "core: resolve declared services from the execution's committed view"
- **Where:** PR title; release notes #481
- **Tags:** inject; lifecycle; b

### #467 perf(core): index service dependents and add `fiber.setInject()` (PR, 2026-12-17, MERGED)
- **Decision:** 按 fiber 声明的服务建立索引, 服务通知只访问依赖这些名字的 fiber; `fiber.inject` 改为只读, 换声明要用 `fiber.setInject()`。新声明立即生效; 加载或更新期间, 当前执行保留原有服务直到阶段结束, 之后如果所有必需名字仍解析到它已持有的实现就直接接受新声明 (例如去掉 cache 时不重载), 否则先带着原有服务卸载, 等条件满足后重新加载。
- **Reason given:** 性能: 避免扫描整个组件注册表; 只读是为了让通知索引保持同步。
- **Quote:** "Index fibers by the services they declare so that service notifications only visit fibers that depend on the notified names, rather than scanning the entire component registry." / "During a load or update, the current execution keeps its services until the phase ends. ... Otherwise it unloads with its original services and loads again once all requirements are met."
- **Where:** PR description
- **Tags:** inject / service declaration; lifecycle; performance; b, c, h

### #474 feat(core): support asynchronous config validation and updates (PR, 2026-12-19, MERGED)
- **Decision:** 配置校验支持同步和异步; 每次 `fiber.update()` 提交时就校验, 多个提交并发校验。被拒的更新不影响当前配置。待定的更新中, 最新的有效请求胜出, 更早的待定请求以 SUPERSEDED 拒绝; 更早的有效请求会等待更新的请求定局, 如果后者失败, 它仍可能被采用。
- **Reason given:** 未说明 (Fixes #102, Supersedes #104, #141)
- **Quote:** "Among pending updates, the latest valid request wins and supersedes earlier pending requests with `FiberError('SUPERSEDED')`; an earlier valid request waits for newer pending requests to settle and remains eligible if they fail."
- **Where:** PR description
- **Tags:** config update/reload; errors and failure handling; l

### #474 (续) (PR, 2026-12-19, MERGED)
- **Decision:** `LOADING` 期间, 组件开始执行之前提交的有效更新会用于本次加载; 执行开始之后提交的更新要等这一阶段结束。restart 复用已有的校验结果; `ComponentRegistry.replace()` 则按替换后组件的 schema 重新校验。删除 `config` / `internal/config` 注册表事件。
- **Reason given:** 未说明
- **Quote:** "During `LOADING`, a valid update submitted before component execution is accepted for the current load; once execution begins, updates wait for the phase to end." / "Restarting a fiber reuses its validation result, while `ComponentRegistry.replace()` re-validates..."
- **Where:** PR description
- **Tags:** lifecycle/fiber states; config/restart/HMR; meta-level hooks; a, l, o

### #476 fix(core): reject pending updates with DISPOSED on disposal (PR, 2026-12-20, MERGED)
- **Decision:** fiber 被释放时, 尚未被接受的 `fiber.update()` 请求以 `FiberError('DISPOSED')` 拒绝, 与释放之后才提交的请求一致; `UpdateSupersededError` 只表示"有更新的有效请求被接受了"。
- **Reason given:** 与释放后提交的请求保持一致 (隐含于 "already reject with the same error")。
- **Quote:** "Reject pending `fiber.update()` requests with `FiberError` code `DISPOSED` when the fiber is disposed before acceptance. Requests submitted after disposal already reject with the same error."
- **Where:** PR description
- **Tags:** config update; errors and failure handling; h, l

### #478 refactor: deprecate event methods on `Context` (PR, 2026-12-20, MERGED)
- **Decision:** 废弃 `Context` 上混入的事件方法; 每个服务持有自己的 `EventEmitter`, 只通过 `on()` 暴露, 事件名去掉包前缀 (例如 `ctx.std.server.on('request')`)。
- **Reason given:** 未说明
- **Quote:** "Each service owns an `EventEmitter` and exposes its `on()` method. The event names drop the package prefix"
- **Where:** PR description
- **Tags:** events dispatch; core vs plugin boundary; compatibility; o

### #478 (续) (PR, 2026-12-20, MERGED)
- **Decision:** daemon worker 不再派发 `exit` 事件; 收到终止信号或父进程断开时, 直接释放根 fiber 再退出, 由 `exitTimeout` 限制等待卸载的时间。也就是说, 关闭流程统一交给 fiber 卸载, 不另设事件。
- **Reason given:** 未说明
- **Quote:** "The daemon worker no longer dispatches the `exit` event. Upon a termination signal or a parent disconnect, it disposes the root fiber and then exits. `exitTimeout` limits the time to wait for the root fiber to unload."
- **Where:** PR description
- **Tags:** unload/teardown; lifecycle; process; j

### #479 feat(core)!: integrate config validation into the fiber lifecycle (PR, 2026-12-20, MERGED)
- **Decision:** 新增状态 `VALIDATING`: 依赖齐全的 fiber 加载前先进入 VALIDATING; 活跃的 fiber 校验并应用提案时处于 `UPDATING`, 并保持 ready。依赖不全时校验在后台继续, 不推迟定局 (settle)。`fiber.settle()` 和 `await fiber` 会等待校验以及由此引起的更新或重载。进入 UPDATING 不再意味着提案已被接受。
- **Reason given:** 未说明 (说是对 #474 的扩展)
- **Quote:** "A fiber with all required services enters `VALIDATING` before loading. An active fiber stays ready in `UPDATING` while it validates and applies a proposal. ... If required services are missing, validation continues in the background without delaying settlement."
- **Where:** PR description
- **Tags:** lifecycle/fiber states; config update; a, l, L4

### #479 (续) (PR, 2026-12-20, MERGED)
- **Decision:** `FiberState` 的值改为与成员名相同的大写字符串 (序列化后是 `"ACTIVE"`, 不再是 `2`); 明确列为破坏性变更, 并告诉用户如何迁移。
- **Reason given:** 未说明 (只给出迁移说明)
- **Quote:** "`FiberState` values are now uppercase strings matching their member names. ... Rebuild consumers that inline enum values and update any stored or transmitted numeric states."
- **Where:** PR description
- **Tags:** types and API ergonomics; compatibility and breaking changes; a

### #481 chore: release v4.0.0-rc.16 (PR, 2026-12-20, MERGED)
- **Decision:** 日志从 `cordis` 核心移到 `@cordisjs/logger` (`std:logger` 服务); 核心无法抛出的错误通过 `ctx[Context.components].on('error')` 报告; 只输出日志的组件可以不 inject, 直接用 `ctx.get('std:logger')` 读取。
- **Reason given:** 未说明
- **Quote:** "Components that only emit logs can read `ctx.get('std:logger')` without injecting it, and log interception uses `'std:logger'`."
- **Where:** PR description (release notes)
- **Tags:** core vs plugin boundary; inject / ctx.get / optional dependencies / reading undeclared services; errors; m

### #481 (续) (PR, 2026-12-20, MERGED)
- **Decision:** `await fiber` 在 fiber 定局于 `PENDING` 或 `DISPOSED` 时以 `FiberError` 拒绝; 要不拒绝地查看任何状态, 用 `fiber.settle()` 或 `fiber.snapshot`。`fiber.isRunning` 改名为 `fiber.isLive`, 另设 `isDisposed`, 把"活着"与"已释放"分开。
- **Reason given:** 未说明
- **Quote:** "`await fiber` rejects with `FiberError` when settled in `PENDING` or `DISPOSED`; use `fiber.settle()` or `fiber.snapshot` to inspect any state without rejecting."
- **Where:** PR description (release notes)
- **Tags:** lifecycle/fiber states; errors; types and API ergonomics; a, i

### #481 (续) (PR, 2026-12-20, MERGED)
- **Decision:** `fiber.signal` 在 fiber 开始卸载时中止 (abort); `fiber.task()` 执行的异步工作会推迟卸载中效应的释放, 直到所有活跃任务都定局。
- **Reason given:** 未说明
- **Quote:** "`fiber.signal` exposes an `AbortSignal` that aborts when the fiber begins unloading, and `fiber.task()` runs asynchronous work that delays effect disposal during unloading until all active tasks settle."
- **Where:** PR description (release notes)
- **Tags:** unload/teardown order; effects; lifecycle; e, h

### #481 (续) (PR, 2026-12-20, MERGED)
- **Decision:** 当 `inject` 变化但没有在空声明与非空声明之间切换时, `Spec` 复用外层 fiber。
- **Reason given:** 未说明
- **Quote:** "`Spec` reuses its outer fiber when `inject` changes without transitioning between empty and non-empty declarations. (#469)"
- **Where:** PR description (release notes)
- **Tags:** loader/spec; inject; config reload; l

#### 本批要点
- **m (`ctx.get`)**: Shigma 的方向是让 `ctx.get()` 与属性访问 `ctx[name]` 完全一致 (#428 去掉 `strict`, #452 def site 也对齐); #481 还在发布说明里把 "不 inject、直接 `ctx.get('std:logger')`" 当作日志这类可选用途的推荐用法。这说明他把 `ctx.get` 读未声明服务当作可选依赖的正式替代路径, 我们对 m 的建议应当从这一点出发, 而不是要求恢复可选 inject。
- **e/f (teardown)**: rc.15 的说法 "drain every collected disposer in LIFO order on failure ... preserve LIFO ordering" 支持我们的 LIFO 选择, 至少在失败路径和 yield 出的释放器上是这样; 错误折叠成 `SuppressedError`, 与我们 f 的处理可以对照。
- **e/h (task/signal)**: #441/#481 中, `fiber.task()` 会推迟卸载期间效应的释放, `signal` 在卸载开始时 abort, 这是我们演算里没有的"卸载前等待在途任务"机制。
- **a (状态)**: Cordis 的状态集合在本批扩到 8 个 (新增 VALIDATING、UPDATING, 值改为字符串), 并分出 settled 与 inertial 两族 (#443/#463/#475/#479); 另外把 liveness 与 disposal 分开 (#480)。我们的状态对应表需要更新。
- **l (配置更新)**: 更新串行化进生命周期 (UPDATING); 校验并发, 最新的有效请求胜出; 释放时待定请求以 DISPOSED 拒绝 (#424/#474/#476/#479)。与我们"配置更新是串行事件"的建模相符, 但 Cordis 多了一个并发校验层。
- **b/c/h (inject 变更)**: #467 的 `setInject` 语义是: 当前执行保留原有服务到阶段结束, 若新声明仍解析到同一批实现就不重载, 否则卸载后重新加载; #466 规定已声明服务从已提交视图解析。这两条与我们的 committed view (b) 设定一致, 可以作为佐证。
- **o/p (元层钩子)**: `internal/*` 移到各宿主自己的 EventEmitter (#448); 监听器归属于"取到 emitter 时经过的 context", 随该 context 的 fiber 卸载而移除; `internal/config`、`internal/dispatch` 等被删除 (#448/#474)。元层钩子在收缩, 我们关于 o 的建议应当针对宿主作用域的新 API 来写。
- **j/q (关闭)**: daemon 关闭时只做"释放根 fiber", 删掉了 `exit` 事件 (#478), 体现出"所有清理都走 fiber 卸载"的立场, 这与我们统一用 teardown 建模关闭是相符的。

## Shigma 开的 PR：core 以外（fs、spec、loader、include、hmr、server 等）

说明: 本批全部来自 Shigma 自己开的 PR 的描述 (PR description), 评论里没有他的发言. 空描述的 PR (#111, #123, #128, #239, #241, #263, #264, #265, #311, #381, #392, #394, #395, #404, #406, #413, #423, #434, #436, #437, #439, #462, #464, #465, #469, #472) 以及只修 bug、未说明理由的 PR (#246, #247, #271, #303, #345, #354, #371, #379, #386, #408) 跳过. 日期取 PR 创建日.

### #121 fix(include): reconcile file and runtime edits through a journal (PR, 2026-09-05, MERGED)
- **Decision:** include 把文件、缓存、活动树分开, 再加一份尚未落盘的树侧修改日志 (journal). 读取做三方合并, 冲突时文件胜出并逐条报错; 读取绝不触发写回; 由文件引起的删除不写回 `disabled: true`.
- **Reason given:** 要满足汇合性 (confluence)、无反馈回路、按条目粒度处理冲突三条性质; 读触发写会把用户文件按编辑器保存重新格式化.
- **Quote:** "A read must never cause a write (otherwise an editor save reformats the user's file); a write must never be mistaken for an external change by the watcher."
- **Where:** PR description
- **Tags:** config update / reload / HMR; loader / include; l

### #121 (续) 两个循环解耦
- **Decision:** 负责读、合并、写的 drain 循环从不等待 fiber; apply 循环串行调用 `root.update()`, 且只应用最新的目标树. `EntryGroup.remove` 先注销条目再 dispose 其 fiber, loader 的 `internal/plugin` 处理器把"不在 store 中"视为删除而非自我 dispose. `refresh()` 不再 reject, 解析失败只记日志、保持树不变.
- **Reason given:** 慢插件或卡住的插件只能拖慢树, 不能拖慢配置 I/O.
- **Quote:** "A drain loop does the structural work (read, merge, write) and never waits for fibers; an apply loop runs `root.update()` serially and only ever applies the latest intended tree. A slow or hung plugin can delay the tree, but not config I/O."
- **Where:** PR description
- **Tags:** config update / reload / HMR; loader / include; errors; l, o, h (推断: 只应用最新目标树, 中间状态被跳过)

### #210 feat(loader): trace config validation issues to their source location (PR, 2026-10-15, MERGED)
- **Decision:** 配置错误定位到配置文件的 `file:line:column`, 并以条目帧替代校验失败的内部栈帧; 不在文件里的值 (运行时传入或尚未写回的修改) 不定位. 为取得节点范围, include 从 js-yaml 换成 yaml, 接受 YAML 1.2 core schema 带来的取值变化.
- **Reason given:** 终端和编辑器能直接打开 `file:line:column`.
- **Quote:** "Config failures now point at the place in the config file that causes them, as `file:line:column`, which terminals and editors open directly."
- **Where:** PR description
- **Tags:** types and API ergonomics; loader / include; compatibility and breaking changes

### #238 fix(include): derive patch provenance from the patches that apply (PR, 2026-10-21, MERGED)
- **Decision:** 条目和键的归属 (写回到文件还是某个 patch) 在应用 patch 的同一趟里记录, 不生效的 patch 不拥有任何东西; 取代了逐点修 `PatchIndex.key` 的 PR.
- **Reason given:** 只从 patch 列表推算归属会与实际应用的树不一致.
- **Quote:** "`applyPatches` records provenance in the same pass that applies the patches ... The tree and its provenance can no longer disagree."
- **Where:** PR description
- **Tags:** loader / include; b (推断: 记录与实际应用的结果同源)

### #244 feat(hmr): split hmr into a programmatic core and an fs watcher (PR, 2026-10-22, MERGED)
- **Decision:** HMR 拆为可编程的 `ctx.hmr.reconcile()` 与基于 `fs` 的监视. 应用失败的 fiber 留在 FAILED, 与冷启动一致, 结果从 fiber 本身读取; 删除 `hmr/reload` 事件, 调用者自行处理自己那次调用的结果.
- **Reason given:** 包管理器需要以编程方式触发同一事务并拿到结果; 失败语义与冷启动、`ctx.plugin()` 保持一致.
- **Quote:** "A fiber whose plugin fails to apply is included too: it is left FAILED, as on a cold start, and its `await()` rejects with the error, so the outcome is read from the fiber itself, as with `ctx.plugin()`." / "The `hmr/reload` event is removed: a caller handles the result of its own call."
- **Where:** PR description
- **Tags:** config update / reload / HMR; errors and failure handling; lifecycle / fiber states; a, i, l

### #244 (续) 事务队列、宿主模块、依赖与命名
- **Decision:** (1) 事务一次一个, 从正在运行的事务内部发起的调用会等自己, 因此直接拒绝 (用 `AsyncLocalStorage` 检测). (2) 改了宿主模块就跳过, 其余变更照常应用, 是否重启由宿主决定. (3) 通过 registry 找插件, 不再按 loader 条目名; HMR 不再注入 `loader`/`timer` 服务, 但没有 loader 内部机制就启动失败. (4) 监视放在 `fs` 下, 不另设顶层 `watcher` 服务.
- **Reason given:** (2) 进程无论如何都会在旧宿主模块上运行到重启, 扣下同批其他变更并不能让它更一致. (3) 重载是 HMR 唯一的功能. (4) 把 `watch` / `watcher` 留给将来的响应式原语.
- **Quote:** "the process runs on the old host modules until it restarts anyway, so holding back the other changes of the same batch would not keep it consistent." / "Without loader internals, HMR now fails to start instead of starting with source reloading disabled, since reloading is all it does." / "Watching lives under `fs` rather than in a top-level `watcher` service, so that `watch` / `watcher` remain free for a future reactivity primitive."
- **Where:** PR description
- **Tags:** config update / reload / HMR; core vs plugin boundary; compatibility and breaking changes (列出需要 major bump); l

### #245 feat(loader): evaluate entry options in explicit injection scopes (PR, 2026-10-22, MERGED)
- **Decision:** 带非空 `inject` 的条目在外层 fiber (其 `inject` 为条目的 `inject`) 下运行, 插件跑在其子 fiber (内层 fiber) 中. 归属是结构性的: 失去条目依赖就卸载外层 fiber, cordis 连带 dispose 内层 fiber, 这种卸载不写回 `disabled: true`. 条目级 `inject` 不再并入插件 fiber 的 `inject`; 要为插件配置服务, 用 `intercept`.
- **Reason given:** 未说明 (描述给出了求值作用域表与顺序, 没有说明为何这样分层).
- **Quote:** "Ownership is structural: losing an entry dependency unloads the outer fiber, and cordis disposes the inner fiber with it. Such an unload is not written back as `disabled: true`."
- **Where:** PR description
- **Tags:** inject / optional dependencies; isolation and intercept; loader / spec / group / include; lifecycle; j, n, r (推断)

### #245 (续) 生命周期与失败
- **Decision:** `disabled` 的判定会缓存, 未决时 (外层 fiber 处于 pending/unloading) 读作 `true`. `inject`/`name` 变化时重建条目, dispose 是 init 任务的一部分, 新实例在旧实例 dispose 之后才启动. `inject`/`disabled`/`intercept` 求值失败会报告, 并阻止插件运行; `config` 失败沿用 core 的做法: 更新被拒, 运行中的插件保留最后一个有效配置. 已知限制: 禁用后再启用不等待上一个实例的异步 dispose.
- **Reason given:** 未说明 (config 失败一条写明是 "follows core").
- **Quote:** "A `config` that fails to interpolate or validate follows core: it keeps the plugin from starting, and on an update the update is rejected and the running plugin is kept with its last valid config." / "Disabling and re-enabling an entry does not wait for the asynchronous disposal of the previous instance. ... A rebuild does wait."
- **Where:** PR description
- **Tags:** config update / reload; errors and failure handling; lifecycle; g, h, i, l

### #269 feat(hmr): module graph and per-unit atomicity (PR, 2026-10-28, MERGED)
- **Decision:** 过期插件按"共享被驱逐模块"划分成单元 (连通分量), 每个单元各自提交或中止; 每个事务开始时清掉加载、链接或求值失败的模块任务, 下次导入重试.
- **Reason given:** 原先整批中止, 一个坏包会挡住同一事务里所有无关的更新; Node 会缓存失败的任务, 文件不变的模块因此一直坏到重启.
- **Quote:** "If one of them failed to import or did not export a plugin, the whole batch was aborted and its module cache restored, so a single broken package blocked every unrelated update in the same transaction."
- **Where:** PR description
- **Tags:** config update / reload / HMR; errors and failure handling (retry); i, l

### #282 feat(hmr): reconcile the roots resolved by a callback (PR, 2026-10-31, MERGED)
- **Decision:** `reconcile(callback)` 让回调作为事务体运行: 回调期间到来的事务排队等待; 回调里再调 `reconcile()` 视为嵌套而拒绝; 回调抛错则事务以该错误 reject, 模块缓存不变. 根只接受绝对路径, 不再接受 `file:` URL.
- **Reason given:** 安装与 reconcile 分两步时, 监视器的一批变更可能插到中间; 安装改的是包目录而非已知文件集.
- **Quote:** "The installation and the reconcile ran as two separate steps, so a batch of the watcher could run between them."
- **Where:** PR description
- **Tags:** config update / reload / HMR; compatibility and breaking changes; l

### #283 feat(package-manager): packageManager with hoisted install (PR, 2026-10-31, MERGED)
- **Decision:** 新服务 `packageManager` 只支持 hoisted 布局, 不支持的布局在改动项目之前拒绝. 安装失败时恢复项目根目录文件并按恢复参数重装; 恢复这次运行不可取消; POSIX 上终止整个进程组, 组空后才算结束.
- **Reason given:** 恢复运行不可取消, 因为它恢复的是调用前的状态; 等进程组清空是为了恢复永远不与 agent 的后代进程并行.
- **Quote:** "This run cannot be cancelled, since it restores the state before the call." / "a terminated run settles only after the group is empty, so that the recovery never runs alongside a descendant of the agent."
- **Where:** PR description
- **Tags:** errors and failure handling; core vs plugin boundary; f (推断: 失败后的清理与之后的动作严格串行)

### #290 feat(fs): `watch()` returns a `Watcher` (PR, 2026-11-04, MERGED)
- **Decision:** `watch()` 返回发事件的 `Watcher`. `ready` 之后才加的监听器立即被调用; 没有 `error` 监听器时错误记为警告; 监视随 `watcher.dispose()` 或调用方 fiber 结束.
- **Reason given:** 未说明
- **Quote:** "The watch ends with `watcher.dispose()` or with the calling fiber."
- **Where:** PR description
- **Tags:** effects; events dispatch; compatibility and breaking changes (hmr 的 `watch.root`/`watch.ignored` 换成 `watch.files`); k

### #292 feat(fs): add file references, access, rename and remove (PR, 2026-11-04, MERGED)
- **Decision:** `ctx.fs` 把每个操作转发给挂载在该位置的 provider; provider 缺某方法时以 `NotSupported` 失败. include 改为必须依赖 `fs` 服务 (breaking). `instanceof FsError` 也认另一份包副本抛出的错误.
- **Reason given:** 未说明
- **Quote:** "include: the `fs` service is required. A host that loads `@cordisjs/include` loads `@cordisjs/fs` and a provider such as `@cordisjs/fs-node` before it"
- **Where:** PR description
- **Tags:** core vs plugin boundary; provide / service declaration; compatibility and breaking changes

### #298 feat(hmr): invalidate resolution caches and package manifests (PR, 2026-11-08, MERGED)
- **Decision:** HMR 替换 Node 读取 manifest 缓存的方法和 `Module._load`, 启动时安装, dispose 时不还原, 由下一个 HMR 接管; 一个线程最多一个活动 HMR 实例. 插件模块的导入解析到不同模块、或导出值改变的单元直接跳过.
- **Reason given:** 还原会重新暴露过期条目; 跳过是因为 fiber 不记录自己来自哪个导入或模块.
- **Quote:** "The replacements are installed when HMR starts and are not restored when it is disposed, since restoring them would expose stale entries again" / "since a fiber does not record which import or module it comes from."
- **Where:** PR description
- **Tags:** config update / reload / HMR; effects (dispose 不是 apply 的逆); b, l, k (推断)

### #317 feat(fs): add the fs service with mountable providers (PR, 2026-11-11, MERGED)
- **Decision:** `@cordisjs/fs` 作为 `fs` 服务, 后端 (fs-node 等) 改为挂载的 provider; 挂载随做挂载的 fiber 结束. `Watcher` 属于调用方 fiber 而不属于 provider: provider 卸下时监视挂起, 重新有 provider 时恢复. 服务内不含本地路径语法.
- **Reason given:** 未说明 (描述称实现 #262 的分层).
- **Quote:** "A `Watcher` belongs to the calling fiber, not to a provider, and follows the routing of its location: When the provider of a watch is unmounted, the watch is suspended and resumed once a provider for its location is mounted again."
- **Where:** PR description
- **Tags:** effects; provide / service declaration; core vs plugin boundary; compatibility and breaking changes; g (推断: 依赖方挂起而非随之卸载)

### #329 fix(loader): resolve isolation boundaries through isolate maps (PR, 2026-11-13, MERGED)
- **Decision:** 服务隔离从 loader 插件移入 `Entry`, 一切隔离判定由相关 context 的 isolate map 推出. 条目隔离改变时, provider 当且仅当其提供 context 通过该条目的 isolate map 解析服务名时才随条目移动; 条目内部用 `ctx.isolate()` 隔离的 provider 不动, 其依赖方保持 ACTIVE. 全局 realm 的符号用 `Symbol.for()` 由服务名与标签决定, 不需要 realm 注册表与垃圾回收. 移动后从解析到各自一侧的 context 通知 `internal/service`.
- **Reason given:** 全局 realm 一条: 同标签的条目因此共享符号, 不需要 registry, 也不需要 realm 的垃圾回收. 其余未说明.
- **Quote:** "a provider moves with the entry if and only if its provision context resolves the service name through the isolate map of the entry." / "Entries with the same label therefore share the symbol without a realm registry, and no garbage collection of realms is needed."
- **Where:** PR description
- **Tags:** isolation and intercept; provide; meta-level hooks; compatibility and breaking changes (删除 `loader/entry-init` 等事件); n, o

### #342 feat(fs)!: replace ctx.baseUrl with the baseUrl of fs intercepts (PR, 2026-11-14, MERGED)
- **Decision:** 删除 `ctx.baseUrl`; 相对引用的基准改为 `ctx.fs.baseUrl`, 由 `fs` 配置和调用 context 上从外到内的 `fs` intercept 逐层解析. include 用 intercept 把条目的基准设为配置文件所在目录; loader、package-manager、hmr、env 都改为依赖 `fs`.
- **Reason given:** 未说明 (例子显示: 配置文件可以相对自身目录为条目设置基准).
- **Quote:** "Each `baseUrl` of an intercept, from the outermost to the innermost, is resolved against the result of the preceding ones, so that a relative value refers to the base URL of the outer context."
- **Where:** PR description
- **Tags:** isolation and intercept; core vs plugin boundary; compatibility and breaking changes; n

### #343 feat(env)!: load env files through fs and keep process.env intact (PR, 2026-11-15, MERGED)
- **Decision:** env 组件异步初始化, 加载完才提供冻结的 `ctx.env`, 默认不改 `process.env`. 开 `populate` 时才在组件 ACTIVE 期间写 `process.env`; dispose 时只把仍是自己所写值的变量恢复原值.
- **Reason given:** 未说明
- **Quote:** "On disposal, each assigned variable that still has the assigned value is restored to its previous value."
- **Where:** PR description
- **Tags:** effects; unload / teardown; provide; k (推断: 撤销只针对自己写入且未被他人覆盖的部分)

### #346 feat(fs)!: treat base URLs as directories and drop base options (PR, 2026-11-15, MERGED)
- **Decision:** `ctx.fs.baseUrl` 总是目录 URL; hmr 和 package-manager 的 `base` 选项删除, 统一由 `fs` intercept 设置起点.
- **Reason given:** 未说明
- **Quote:** "The `base` options of `@cordisjs/hmr` and `@cordisjs/package-manager` are removed. Both start from `ctx.fs.baseUrl`, which an `fs` intercept sets"
- **Where:** PR description
- **Tags:** isolation and intercept; types and API ergonomics; compatibility and breaking changes; n

### #355 feat(fs-memory): add an in-memory file system provider (PR, 2026-11-17, MERGED)
- **Decision:** 新增内存 provider; env、include、server-static 的测试改在 `MemoryFs` 上跑, 故障通过子类注入, 取代对 `node:fs/promises` 打补丁. 过滤器匹配器移入 `@cordisjs/fs` 供所有 provider 共用.
- **Reason given:** 未说明
- **Quote:** "Failures are injected by subclasses, which replace the patch of `node:fs/promises` and `chmod` in the tests of `include`."
- **Where:** PR description
- **Tags:** process; core vs plugin boundary

### #360 feat(fs): add entry operations (PR, 2026-11-19, MERGED)
- **Decision:** 新增私有包 `@cordisjs/fs-conformance`, 用 `conformance()` 定义所有 provider 共有语义的测试, fs-node 与 fs-memory 都要跑. `copy()` 在服务层组合, 因此能跨挂载.
- **Reason given:** 未说明
- **Quote:** "The private package `@cordisjs/fs-conformance`, whose `conformance()` defines the tests of the semantics shared by every provider."
- **Where:** PR description
- **Tags:** process; core vs plugin boundary

### #366 feat(fs)!: resolve strings as paths with literal names (PR, 2026-11-19, MERGED)
- **Decision:** 字符串一律按路径解析, 除分隔符和 `.`/`..` 外所有字符都是名字的字面部分 (`%XX` 不再转义); 带 query 或 fragment 的位置以 `InvalidPath` 失败.
- **Reason given:** 未说明
- **Quote:** "Every other character is a literal part of a name, `%`, `#`, `?` and spaces included."
- **Where:** PR description
- **Tags:** types and API ergonomics; compatibility and breaking changes

### #367 fix(hmr): support synchronous module hooks on Node.js 22 (PR, 2026-11-19, MERGED)
- **Decision:** 测试矩阵覆盖 Node 22/24/26; macOS 任务失败不让整个 workflow 失败.
- **Reason given:** GitHub 托管的 macOS runner 经常排队, 或因与测试无关的原因失败.
- **Quote:** "A failure of a macOS job does not fail the workflow run, since GitHub-hosted macOS runners are often queued or fail for reasons unrelated to the tests."
- **Where:** PR description
- **Tags:** process

### #370 fix(loader): dispose a transferred entry with its new group (PR, 2026-11-20, MERGED)
- **Decision:** 被转移的条目随持有它的新 group 一起 dispose, 而非创建它时的旧 group; 删除旧 group 不再 dispose 它, 也不写回 `disabled: true`. core 新增 `fiber.leak(dispose)`: 从 fiber 上摘除已注册的 disposer (如 `effect()` 的返回值, 或经其 context 创建的子 fiber 的 `dispose`), fiber 卸载时不再调用它, 责任交给调用者. 转移时先把最外层 fiber 登记到新 group, 再从旧 group leak 掉. 转移到正在卸载的 group 时, 条目留在旧 group 上, 直到目标 group 移除其成员.
- **Reason given:** 未说明 (描述只给出行为).
- **Quote:** "`fiber.leak(dispose)` is added to core. It removes a disposer registered on a fiber, such as one returned by `effect()` or the `dispose` of a fiber created through its context, so that the fiber no longer calls it when it unloads, and the caller becomes responsible for it."
- **Where:** PR description
- **Tags:** effects; unload / teardown order; lifecycle; loader / group; core vs plugin boundary; j, k, q, e (推断: 子 fiber 的拥有者可变, 卸载顺序随之改变)

### #374 feat(fs): add atomic and exclusive writes and copies (PR, 2026-11-22, MERGED)
- **Decision:** provider 通过 `capabilities.atomic` / `capabilities.exclusive` 声明自身保证, 只有声明了的 provider 才收到相应选项; 否则由 `@cordisjs/fs` 用临时文件加 rename 组合出原子写, 组合不出来就在任何改动之前以 `NotSupported` 失败.
- **Reason given:** 未说明
- **Quote:** "A provider declares `capabilities.atomic` when its `write()` and `copy()` publish a file at once; only such a provider receives `atomic: true`."
- **Where:** PR description
- **Tags:** core vs plugin boundary; provide / service declaration; errors and failure handling; d (推断: 能力静态声明, 先检查再执行)

### #377 feat(fs): add conditional reads and writes with `ifMatch` (PR, 2026-11-23, MERGED)
- **Decision:** 版本是不透明字符串, 只比较相等; provider 自己检查不了的, 服务用 `stat()` 报告的版本代查; 两边都查不了就在任何 I/O 之前抛 `NotSupported`. provider 方法改为返回结果对象 (breaking).
- **Reason given:** 未说明
- **Quote:** "An operation that neither the provider nor `stat()` can check throws `NotSupported` before any I/O."
- **Where:** PR description
- **Tags:** core vs plugin boundary; types and API ergonomics; compatibility and breaking changes

### #378 refactor(fs): return objects from provider `readlink`, `realpath` (PR, 2026-11-23, MERGED)
- **Decision:** provider 的 `readlink()`/`realpath()` 也返回结果对象, 趁两者都未发布时改.
- **Reason given:** 以后给结果加属性时不必改每个 provider 的签名.
- **Quote:** "A later property of a result, such as the metadata of the entry that `realpath()` resolves, can then be added without changing the signature of each provider." / "Neither method of the provider has been released."
- **Where:** PR description
- **Tags:** types and API ergonomics; compatibility and breaking changes

### #388 ci: publish a release when its pull request is merged (PR, 2026-11-25, MERGED)
- **Decision:** 发布由带 `release` 标签的 PR 合并事件触发, 不再在 push 到 main 后反查 PR.
- **Reason given:** 反查接口可能漏掉几秒前刚合并的 PR, #387 因此跳过了发布.
- **Quote:** "The lookup through `GET /repos/{owner}/{repo}/commits/{sha}/pulls` could miss a pull request merged a few seconds earlier"
- **Where:** PR description
- **Tags:** process

### #391 feat(server-proxy)!: forward to a prefix and map request headers (PR, 2026-11-27, MERGED)
- **Decision:** `@cordisjs/server-proxy` 改为普通插件, 可以加载任意次; 删除 `std:server:proxy` 服务与 `Server.proxy`, 代理的公开 URL 取自加载它的 context 的 `ctx.std.server.publicUrl` (由 intercept 决定路径前缀).
- **Reason given:** 未说明
- **Quote:** "This pull request turns `@cordisjs/server-proxy` into a plain plugin that can be loaded any number of times" / "The `std:server:proxy` service and the `Server.proxy` property are removed."
- **Where:** PR description
- **Tags:** provide / service name conflicts / service declaration; isolation and intercept; compatibility and breaking changes; c (推断: 不提供服务就不存在名字冲突, 故可多实例)

### #402 fix(logger): isolate exporter and formatter failures (PR, 2026-11-30, MERGED)
- **Decision:** logger 的方法总是正常返回; 每个 exporter 独立接收消息, 一个失败不影响其他, 失败在消息送达所有 exporter 之后再记录, 连续失败只报一次. exporter 自带的 formatter 失败时输出 `[unformattable]` 而不回退到原值.
- **Reason given:** 失败若抛给调用者, 在 `catch` 或 rejection 处理器里记的错误会被再次抛出, 在异步代码里变成未处理的 rejection; formatter 可能就是为了隐藏该值而存在.
- **Quote:** "Previously, such a failure was thrown to the caller, so that an error logged in a `catch` block or a rejection handler was thrown again, and became an unhandled rejection in asynchronous code." / "since such a formatter may exist to hide the value."
- **Where:** PR description
- **Tags:** errors and failure handling; events dispatch (逐个监听者隔离失败); f (推断)

### #405 fix(loader): apply isolate changes before config changes (PR, 2026-11-30, MERGED)
- **Decision:** `patchIsolate()` 同步完成一次隔离变更: 换 isolate map、转移随条目走的服务、通知依赖方, 一步完成; 之后才在新隔离下求值并提交条目配置.
- **Reason given:** 原先连续两次更新时, 第二次在服务仍登记于旧 realm 时计算差异, 结果条目隔离在 `c` 而服务留在 `b`; 现在每次变更都从上一次留下的 registry 出发.
- **Quote:** "Now each change starts from the registry that the previous one left."
- **Where:** PR description
- **Tags:** isolation and intercept; config update; n, l, b (推断: 记录必须先于后续计算提交)

### #407 feat(spec): add spec component (PR, 2026-12-01, MERGED)
- **Decision:** 新增 `Spec` 组件, 在自己的 fiber (spec fiber) 中实现一个组件声明 `{ name, config, disabled, intercept }`, 内层 fiber 跑真正的组件, 不依赖 loader、不注册全局监听器; group、include 等容器以后建在它之上. spec fiber 在声明校验通过后即为 ACTIVE, 与内层 fiber 状态无关. 旧内层 fiber 的 dispose 完成后替代者才启动. 组件自己 dispose 内层 fiber 时写回 `disabled: true`, 由 spec fiber 引起的 dispose (包括依赖丢失) 不写回.
- **Reason given:** spec fiber 立即 ACTIVE, 是为了让 `disabled: true` 这类更新在组件仍在加载时也能应用.
- **Quote:** "The spec fiber is `ACTIVE` once the declaration has been validated, independently of the state of the inner fiber, so that an update such as `disabled: true` is applied while the component is still loading." / "The disposal of an inner fiber completes before its replacement starts."
- **Where:** PR description
- **Tags:** loader / spec / group / include; lifecycle / fiber states; config update / restart; core vs plugin boundary; a, h, l, j

### #407 (续) Core 改动: fiber 的 `dispose` 选项
- **Decision:** fiber 的 `dispose` 选项改为在 fiber 离开 ACTIVE 之后调用 (原先在之前); 它抛出或返回被拒的 promise 时, 像 `commit` 选项那样记录日志, 不再中断卸载.
- **Reason given:** 前者: 回调里 `fiber.settle()` 因此能等到刚开始的卸载. 后者未说明.
- **Quote:** "The `dispose` option of a fiber is called after the fiber has left `ACTIVE`, instead of before. Within the callback, `fiber.settle()` therefore waits for the unload that has just started." / "A failure of the `dispose` option, thrown or returned as a rejected promise, is logged as that of the `commit` option is, and no longer interrupts the unload."
- **Where:** PR description
- **Tags:** lifecycle / fiber states; unload / teardown; errors and failure handling; a, f

### #411 feat(fs)!: make the prefixes of mounts disjoint (PR, 2026-12-04, MERGED)
- **Decision:** 挂载前缀必须互不相交, 重叠时 `mount()` 直接抛错; 路由不再选最长前缀, 空前缀也不再兜底. 这推翻了 #317/#355 的最长前缀与 `''` 兜底.
- **Reason given:** 只说结果: 一个位置至多归一个 provider. 为何放弃最长前缀, 未说明.
- **Quote:** "`ctx.std.fs.mount()` throws when its prefix contains or is contained by that of another mount, so a location goes to at most one provider"
- **Where:** PR description
- **Tags:** provide / service name conflicts; compatibility and breaking changes; c (推断: 与"插入时拒绝冲突"同构)

### #454 feat(logger): move the logger out of core into `@cordisjs/logger` (PR, 2026-12-13, MERGED)
- **Decision:** 日志服务移出 core, 成为提供 `std:logger` 的组件. 只做输出的组件不注入它, 而是 `ctx.get('std:logger')?.` 读取. core 无法抛给调用者的错误 (如自动 dispose 时的 teardown 失败、被拒的异步监听器) 通过组件 registry 新增的 `error(fiber, error)` 事件派发; 该事件监听器自己抛错或 reject 一律丢弃. LoggerService 只记录自己隔离 realm 内 fiber 的这些错误.
- **Reason given:** 未说明 (只描述用法).
- **Quote:** "A component that only produces output reads the service without injecting it" / "The component registry dispatches `error(fiber, error)` for an error that occurs in `fiber` and cannot be thrown to a caller, such as a failed teardown during automatic disposal or a rejected asynchronous listener."
- **Where:** PR description
- **Tags:** inject / ctx.get / optional dependencies / reading undeclared services; errors and failure handling; core vs plugin boundary; events dispatch; m, f, n

### #477 fix(cli-cordis): correct daemon supervision and shutdown behavior (PR, 2026-12-20, MERGED)
- **Decision:** worker 的 `exit` 监听器始终不 settle 时, worker 在 `exitTimeout` 后以 1 退出, 不再等事件循环清空后以 0 退出; 停止心跳的 worker 在 `autoRestart` 下被杀并重启; 报告退出之后, 父进程在 `exitTimeout + heartbeatTimeout` 后仍未退出才杀.
- **Reason given:** 后一条: 清理期间停发心跳的 worker 不该被提前杀掉. 其余未说明.
- **Quote:** "A worker whose `exit` listeners never settle exits with 1 after `exitTimeout`, instead of exiting with 0 once its event loop becomes empty."
- **Where:** PR description
- **Tags:** unload / teardown; errors and failure handling (restart); f, i

#### 本批要点

- **f, 支持我们:** #407 规定 fiber 的 `dispose` 选项失败只记日志、不中断卸载; #454 让自动 dispose 中的 teardown 失败经 registry 的 `error` 事件上报, 而不是抛出. Shigma 的立场是 teardown 失败不阻断卸载、不向上抛, 只在侧信道报告; 我们对 disposer 失败的处理可以直接引用这两条.
- **m, ctx.get:** #454 明确把 `ctx.get('std:logger')?.` 作为只产生输出的组件不注入就读服务的正式用法, 而且是把 logger 移出 core 时定下的惯例. 读取未声明服务在 Cordis 是有意保留的通道, 我们关于 `ctx.get` 的建议需要容纳这种"可缺省的旁路读取".
- **j / k / q, 拥有关系可变:** #370 在 core 加了 `fiber.leak(dispose)`, 可以把 effect 或子 fiber 的 disposer 从父 fiber 上摘下, 交给调用者负责, 用于条目跨 group 转移. 这意味着 Cordis 的父子卸载关系不是固定树, 与"父卸载必带走子"的模型有出入; 演算若要覆盖转移, 需要 leak/transfer 原语或明确不支持.
- **a / h, 状态与替换:** #407 的 spec fiber 在声明校验后即 ACTIVE, 与内层 fiber 无关, 以便加载中也能接受 `disabled: true`; 旧内层 fiber dispose 完成后才启动替代者 (#245 的重建同样等待). 但 #245 承认禁用再启用不等待异步 dispose, 是已知限制而非设计. 这支持我们在替换时串行等待 teardown 的选择.
- **l / i, 失败后的状态:** #244 规定 HMR 下应用失败的 fiber 留在 FAILED, 与冷启动一致; #245 规定 config 更新失败时拒绝更新、保留最后一个有效配置 ("follows core"); #269 按单元隔离失败, 一个坏包不挡其他. 这些都是"失败局部化 + 保留旧状态".
- **c, 冲突即拒绝:** #411 把 fs 挂载从"最长前缀优先 + 空前缀兜底"改为前缀必须不相交、重叠即在 `mount()` 时抛错, 与我们"提供集合静态声明、插入时拒绝冲突"同一方向 (fs 层, 非 core 服务名). #391 则把 proxy 从服务改成可多次加载的普通插件, 回避了服务名唯一性.
- **n, intercept 承担作用域配置:** #342/#346 删除 `ctx.baseUrl` 与各插件的 `base` 选项, 统一用从外到内逐层解析的 `fs` intercept; #245 规定条目级 `inject` 不再并入插件, 要为插件配置服务就用 `intercept`; #329/#405 把隔离判定收归 isolate map, 隔离变更同步完成后才处理 config. intercept/isolate 是 Shigma 首选的上下文参数化机制.
- **core 与插件的边界 / o:** logger 移出 core (#454)、HMR 不再注入 loader (#244)、spec 不依赖 loader 也不注册全局监听器 (#407)、loader 删除 `loader/entry-init` 等元事件 (#329). 趋势是收窄 core, 把元层钩子换成结构化的 API 与返回值 (#244: "a caller handles the result of its own call").

## 他人开的 issue/PR，Shigma 评论或评审（上）

### #1 Bug: service goes wrong when call app.stop and app.start repeatedly (issue, 2022-06-16, CLOSED)
- **Decision:** 普通服务要等异步的 `service.start()` 完成, 所以 `app.plugin(Foo)` 之后当前 tick 里还不可用, 这是预期行为; `app.start()` 只该调用一次, 不支持反复 stop/start.
- **Reason given:** 服务等待异步 start; 未测试 stop 之后服务是否还能工作, 按当时的设计不应反复调用.
- **Quote:** "It is working as expected. A normal service waits for an asynchronous `service.start()`, so it is not available until next tick." / "By current design, you really should not call these two methods repeatedly."
- **Where:** comment
- **Tags:** lifecycle/fiber states; provide; L4

### #2 Feature Request: 为cordis增加全局错误处理接口 (issue, 2022-10-02, CLOSED)
- **Decision:** 不做全局错误捕获 (不加 `ctx.error`, 不捕获 uncaught/unhandled); 改进事件系统, 让每个事件的错误可以独立捕获 (2.5.0 实现).
- **Reason given:** 没有"来自 cordis"的 uncaught error, 有也是事件系统漏出来的; unhandled rejection 理论上无法捕获; cordis 不依赖 node, 没有 `process.on()`; 错误是切面化的 API, throw 可以是事件的预期行为, 全局捕获等于否认 throw 这个语法; 要捕获所有错误仍需 `process.on()`.
- **Quote:** "我们不会统一捕获所有事件的错误，因为错误本质上是切面化的 API，抛出错误本身可以是事件的预期行为，引入全局的捕获行为相当于 cordis 否认了 throw 作为一个 JavaScript 语法。"
- **Where:** comment
- **Tags:** errors and failure handling; events dispatch; core vs plugin boundary

### #3 `ctx.using` captures callback errors silently (issue, 2023-11-08, CLOSED)
- **Decision:** 插件内部的错误通过 fiber (当时叫 fork) 的 `status` 与 `error` 暴露, 而不是向外抛出.
- **Reason given:** 未说明
- **Quote:** "In Cordis v3 you can use `fork.status` and `fork.error` to get access of errors inside a plugin."
- **Where:** comment
- **Tags:** errors and failure handling; lifecycle/fiber states; i

### #5 feat: warning when plugin on a disposed scope (PR, 2023-10-27, MERGED)
- **Decision:** 在已 dispose 的 scope 上调用 `plugin` 只警告, 不抛错; 判断是否已 dispose 用 `scope.uid === null`, 不用 `status`.
- **Reason given:** 程序能正常运行, 不需要 throw; `status` 是需要手动更新的.
- **Quote:** "程序能正常运行，我觉得不需要 throw。" / "不应该使用 status（这个是需要手动更新的），应该判断 `scope.uid === null`。"
- **Where:** comment; review comment
- **Tags:** lifecycle/fiber states; errors; a; b; q

### #6 Bug: be able to plugin on a disposed context (issue, 2023-10-27, CLOSED)
- **Decision:** 父 ctx 已 dispose 后, 延迟的 `ctx.plugin` 仍能成功启用子插件 (且永远不会被清理) 被认定为 bug 并修复 (fc388fd).
- **Reason given:** 未说明 (只回答"你说得对")
- **Quote:** "你说得对。"
- **Where:** comment
- **Tags:** lifecycle; unload/teardown; effects; j; h

### #12 Feature Request: 优化错误信息展示 (issue, 2024-07-31, CLOSED)
- **Decision:** 不做通用的内部栈裁剪; 只对 inject warning 去掉上层 stack (下个大版本实装).
- **Reason given:** 任意位置的 new Error 很难拼接; 只从输出中删去内部调用不会增加新的信息; inject warning 的有效来源本来就在.
- **Quote:** "如果只是从输出中删去内部调用，那并不会增加新的信息。" / "inject warning 本身倒是很好处理，只需要去掉上层 stack 即可（其实有效来源是在的）。"
- **Where:** comment
- **Tags:** errors; inject; types and API ergonomics

### #13 Feature Request: 支持在配置文件里使用环境变量 (issue, 2024-07-31, CLOSED)
- **Decision:** 计划支持配置里引用环境变量, 但可能不沿用 Koishi 的语法.
- **Reason given:** 未说明
- **Quote:** "计划在未来支持，不过可能采用不同的语法。"
- **Where:** comment
- **Tags:** loader/spec; config; compatibility

### #21 core: EffectScope: add Symbol.asyncDispose (PR, 2026-08-31, CLOSED)
- **Decision:** 不加 `Symbol.asyncDispose`; 新 API 需先开 issue 给出具体用例.
- **Reason given:** 没有具体用例.
- **Quote:** "Closing for now. if you have a concrete use case, please open an issue first."
- **Where:** comment
- **Tags:** types and API ergonomics; process; q

### #27 fix(utils/List): use of this.sn in callback is not safe (PR, 2026-10-14, CLOSED; #71 同)
- **Decision:** 删除整个 `@cordisjs/utils` 包, 而不是修它.
- **Reason given:** 仓库内没有任何包使用它; core 的 `DisposableList` 中同一 bug 已在 #22 修复.
- **Quote:** "`@cordisjs/utils` is not used by any package in this repository, so I've removed it entirely in 5b6c4c8b..."
- **Where:** comment
- **Tags:** core vs plugin boundary; process

### #39 feat(core): make effect disposal and Fiber lifecycle reentrant-safe (PR, 2026-08-29, CLOSED)
- **Decision:** 拒绝这份大 RFC 式 PR (内容含 ownership-before-execution、cleanup exactly-once/LIFO/attempt-all、generation token 防 ABA 等).
- **Reason given:** 内容过多, 并且部分内容本身不符合预期 (未指明哪些部分).
- **Quote:** "这个 PR 包含了过多内容，并且其中部分内容本身不符合预期。"
- **Where:** comment
- **Tags:** process; effects; unload/teardown; e; f; h

### #56 fix(core): dispose internal/update hooks with the fiber (PR, 2026-10-10, MERGED)
- **Decision:** 接受: 非 global 的 `ctx.on('internal/update')` 注册为 fiber effect, 随每次 unload 清除, 不再跨重载累积; global 的不绑子 fiber 重载.
- **Reason given:** 未说明 (仅 LGTM)
- **Quote:** "LGTM"
- **Where:** review
- **Tags:** events; config update / reload; meta hooks; o; l; p

### #61 ci: audit production dependencies (PR, 2026-12-14, CLOSED)
- **Decision:** 不在每个 PR 的构建流程里跑 `yarn npm audit`.
- **Reason given:** 依赖实时的外部漏洞数据库, 新公告或端点故障会让无关 PR 失败.
- **Quote:** "it depends on a live external advisory database and would cause unrelated PRs to fail whenever a new upstream advisory is published or the audit endpoint has an outage."
- **Where:** comment
- **Tags:** process

### #70 chore: enable exactOptionalPropertyTypes flag (PR, 2026-08-29, CLOSED)
- **Decision:** 仓库自身不开 `exactOptionalPropertyTypes`; 只在类型上放宽 (#68) 以兼容开启该选项的下游.
- **Reason given:** 同意 PR 作者 "不想合并" 的意见 (作者的理由是代码变得很丑; Shigma 本人只写 "Agreed.")
- **Quote:** "> I would prefer not to merge it. / Agreed."
- **Where:** comment
- **Tags:** types and API ergonomics; compatibility

### #72 Bug: isolate() cleanup APIs unreliable (issue, 2026-08-29, CLOSED)
- **Decision:** 不是 bug. `ctx.isolate(name, label?)` 只让某一个服务解析到另一实现, 不创建新的作用域; 它返回的 ctx 原型链接到原 ctx, `fiber` 是继承来的. 作用域单位是 `ctx.plugin()` 创建的 fiber; 单个监听器用 `ctx.on()` 返回的 disposer 撤销.
- **Reason given:** 给出 `isolate` 实现: 只改 isolate shadow 表并 `extend()`; 因此 `iso.fiber.dispose()` 就是 dispose 根 fiber.
- **Quote:** "It takes a _required_ service name and returns a context where that one service resolves to a different implementation." / "**The scope unit you want is a fiber, created by `ctx.plugin()`.**"
- **Where:** comment
- **Tags:** isolation and intercept; listener removal; lifecycle; n; p; q

### #81 fix(timer): settle concurrent interval reads in order (PR, 2026-08-29, CLOSED)
- **Decision:** 代码相同的两个 PR, 选不夹带无关改动的那个 (#53).
- **Reason given:** 本 PR 捆绑了无关的 `CONTRIBUTING.md`.
- **Quote:** "Code LGTM, but I'll go with #53 since this PR also bundles an unrelated `CONTRIBUTING.md`."
- **Where:** comment
- **Tags:** process

### #85 fix(hmr): allow watch-only mode without loader internals (PR, 2026-09-05, CLOSED)
- **Decision:** HMR 是否需要 `loader.internal` 以其是否可用为准, 而不是看 root 是否为空: 没有 internals 时 HMR 照常启动、监视文件, 配置文件重载与 `hmr/change` 照常工作, 只禁用模块重载并给一次性警告.
- **Reason given:** 未说明 (只描述了所选的划分)
- **Quote:** "the requirement is keyed on whether `loader.internal` is available rather than on root being empty. Without internals, HMR still starts and watches files, config file reloading and `hmr/change` keep working, and only module reloading is disabled"
- **Where:** comment
- **Tags:** config update / reload / HMR; l

### #88 State Monad? (issue, 2026-08-29, CLOSED)
- **Decision:** "把撤销函数当续延" 的 CPS 式状态单子, 本质上就是 `ctx.effect()`.
- **Reason given:** 未说明
- **Quote:** "That's essentially what `ctx.effect()` already is."
- **Where:** comment
- **Tags:** effects

### #91 fix(core): drain effects registered during unload (PR, 2026-12-06, CLOSED)
- **Decision:** 不采用 "unload 时循环排空新注册的 effect"; 改为在非运行状态拒绝注册 effect: 只有 `LOADING`/`ACTIVE`/`UPDATING` 且 `uid !== null` 时允许, 由 `fiber.assertRunning()` 检查 (#419).
- **Reason given:** 让注册严格绑定在一个活着的运行步骤上, 使运行时行为与论文 Lemma 68 的不变式一致; 同时防止 effect 在 `PENDING` 和 `FAILED` 状态泄漏.
- **Quote:** "we chose to reject effect registration outside running states (`LOADING`, `ACTIVE`, `UPDATING` with `uid !== null`) via `fiber.assertRunning()` rather than loop-draining effects registered during `UNLOADING`. Keeping registration tied strictly to a live running step aligns the operational behavior with the Lemma 68 invariant"
- **Where:** comment
- **Tags:** lifecycle/fiber states; effects; unload/teardown; a; h; i; k

### #96 fix(core): refuse effect/listener/plugin registration while a fiber is UNLOADING (PR, 2026-12-06, CLOSED)
- **Decision:** 在注册入口 (`effect()`, `on()`, `use()`) 守卫; 定义 `fiber.isRunning` = `uid !== null` 且状态为 `LOADING | ACTIVE | UPDATING`, 把 `assertActive()` 改名为 `assertRunning()`; 拒绝 `PENDING`/`FAILED` 中的注册, 但 `restart()`/`update()` 对任何未 dispose 的 fiber (`uid !== null`) 都允许.
- **Reason given:** `PENDING` 与 `FAILED` 在 dispose 时有同样的 `epoch === INACTIVE` 泄漏.
- **Quote:** "This also rejects registration in `PENDING` and `FAILED` (which share the same `epoch === INACTIVE` leak when disposed) while allowing `restart()` and `update()` on any non-disposed fiber (`uid !== null`)."
- **Where:** comment
- **Tags:** lifecycle/fiber states; effects; config update / restart; a; i; l

### #97 Feature: restore optional inject dependencies (`required: false`) (issue, 2026-08-29, CLOSED)
- **Decision:** 可选 inject 是有意删除的 (b4b5501), 不恢复. 规则: 属性访问 `ctx.foo` 表示存在 (已声明、fiber 只在依赖满足时运行), `ctx.get('foo')` 表示可能不存在; "无条件加载, 依赖到达/离开时重载" 用嵌套 fiber `ctx.inject(['profiler'], ...)` 表达.
- **Reason given:** (1) 旧的可选 inject 从不进入 epoch、不参与响应式, 运行上等同于 `.get()`, 只是语法糖; (2) `required` 迫使每个 inject 项多包一层 `{ required, config }`, DX 代价高于糖的收益, 且他不确定 `config` 是否是 intercept 元数据的合适名字, 不愿把未定的包装形状冻结为公共 API; `required` 也不能作为 intercept config 的保留键, 会与服务自身的 `required` 选项冲突; (3) 可选 inject 让属性访问实际可空而类型非空 (服务属性靠 interface merging 声明, 无法收窄), `ctx.foo.bar()` 能编译但会抛错; (4) 所需行为已能用嵌套 fiber 实现, 生命周期完整.
- **Quote:** "That's one clean rule with nothing to memorize — property access means present, `.get()` means maybe." / "Semantics 1 and 2 — load unconditionally, reload when the dependency arrives or departs — is precisely a nested fiber"
- **Where:** comment
- **Tags:** inject / ctx.get / optional dependencies; isolation and intercept; types and API ergonomics; m; d; L4

### #107 build: remove unpublished source exports (PR, 2026-11-12, CLOSED)
- **Decision:** 保留 `./src/*` 子路径导出, 即使发布包里不含 `src`.
- **Reason given:** 这些导出是给开发用的: 工作区内 tsconfig 把各包映射到 `packages/*/src`, 子路径让源文件可寻址; 删除或加测试禁止它会破坏这种用法.
- **Quote:** "The exports are intended for development rather than for the published packages."
- **Where:** comment
- **Tags:** compatibility; process

### #109 fix(core): do not leave fiber failures unhandled (PR, 2026-09-03, MERGED)
- **Decision:** `update()` 返回生命周期 promise, 并在 `update()` 内部把它标为已处理: 丢弃返回值不会让进程因 unhandled rejection 崩溃, 而 `await update()` 仍会 reject. `internal/update` 的返回类型放宽为 `Awaitable<void>`, 监听器可以 `await next()`.
- **Reason given:** 让 `update()` 的返回类型从事件推导而不是断言.
- **Quote:** "the returned promise is marked handled inside `update()`, so dropping the result can no longer crash the process while `await update()` still rejects."
- **Where:** review
- **Tags:** errors and failure handling; config update / reload; meta hooks; types; i; l; o

### #120 fix(loader): log when EntryTree.import falls back to native import (PR, 2026-09-05, CLOSED)
- **Decision:** 不在 `import()` 内记录回退日志; 库代码用 `ctx.logger`, 不用 `console.*`.
- **Reason given:** `loader.internal` 每个进程只解析一次, 在 `import()` 里记日志会对同一事实每个插件打一行; 用 `ctx.logger` 是为了让使用者可以配置.
- **Quote:** "logging inside `import()` emits one line per plugin for a single fact. Also, library code here uses `ctx.logger` rather than `console.*`, precisely so consumers can configure it."
- **Where:** comment
- **Tags:** loader; core vs plugin boundary; process

### #131 fix(core): surface the first cause in parallel AggregateError (PR, 2026-10-14, CLOSED)
- **Decision:** `parallel()` 的 AggregateError 消息用固定摘要并点名事件: `one or more listeners of event "foo" failed` (#205), 不用第一个原因的消息.
- **Reason given:** 对照 V8/Node/p-map/.NET/Python 等, 兄弟失败的聚合错误都不拿第一个子错误当外层消息; 栈指向 `parallel()` 而消息像来自监听器, 看起来像 `parallel()` 自己抛的; "第一个"取决于监听器注册顺序, 插件加载顺序一变, 同一组失败就落进不同的上报分组.
- **Quote:** "\"First\" depends on listener registration order. The same set of failures can land in a different reporter group whenever plugin load order changes."
- **Where:** comment
- **Tags:** events dispatch; errors and failure handling

### #133 fix(core): settle disposed fibers to DISPOSED (PR, 2026-10-15, MERGED)
- **Decision:** 接受: 从 `PENDING` 或 `FAILED` 终结 dispose 的 fiber, 在生命周期任务链排空后刷新缓存状态, 落到 `DISPOSED` (`uid === null` 即 `DISPOSED`). 同主题的 #140 被它取代.
- **Reason given:** 未说明 (仅 LGTM)
- **Quote:** "LGTM"
- **Where:** review
- **Tags:** lifecycle/fiber states; a; b; q

### #136 fix(core): report parallel dispatch mode (PR, 2026-10-09, MERGED)
- **Decision:** 接受修复, 但删去为之添加的测试.
- **Reason given:** 这个 PR 只是笔误修正.
- **Quote:** "Dropping this test since the PR contains only a typo fix."
- **Where:** review comment
- **Tags:** process; events

### #139 fix(loader): report why internals are unavailable (PR, 2026-11-13, CLOSED)
- **Decision:** 不记录 internals 不可用的逐路失败原因.
- **Reason given:** 常见情形下 (两条路都没有), 记录的原因只是重复现有消息.
- **Quote:** "In the common case, where neither `--expose-internals` nor `node-addon-require-builtin` is available, the recorded reason restates what the existing message already says."
- **Where:** comment
- **Tags:** loader; errors; process

### #149 fix(logger-console): align multiline message indentation (PR, 2026-11-13, CLOSED)
- **Decision:** 现有续行缩进是有意的: 续行列只取决于时间戳、类型前缀与配置的 label 宽度, 与 logger 名长度无关.
- **Reason given:** 无 label 宽度时各 logger 首行正文列本就不同, 类型前缀后的列是唯一共有的列; 有宽度时长名只移动自己的首行, 续行与其他 logger 对齐; 跟正文对齐会让续行列随名长变化.
- **Quote:** "Aligning continuation lines with the body would make their column vary with the name length."
- **Where:** comment
- **Tags:** types and API ergonomics

### #150 fix(create): replace stale temporary yarn binaries (PR, 2026-10-10, MERGED)
- **Decision:** 保留修复, 删去测试.
- **Reason given:** 修复很直接.
- **Quote:** "LGTM. The fix is straightforward, so I'm keeping the fix and removing the test."
- **Where:** review
- **Tags:** process

### #151 fix(create): report scaffold failures (PR, 2026-10-13, MERGED)
- **Decision:** 每个脚手架失败都报一行 error 并以非零码退出 (含 Yarn 准备失败); 区分中断下载与无效归档、元数据超时与无效 JSON; 精简测试, 去掉重叠用例, 不必为删掉的两个用例补测试.
- **Reason given:** 未说明 (对测试范围只说 "happy with the current scope")
- **Quote:** "Simplified the tests and HTTP fixtures, removing overlapping cases while retaining the main success/failure paths and the stream-error regressions." / "No need to restore those tests or update the description; I'm happy with the current scope"
- **Where:** comment
- **Tags:** errors; process

### #152 fix(hmr): keep edits arriving during a reload (PR, 2026-11-13, CLOSED)
- **Decision:** 不收已被现有测试覆盖的性质的新测试.
- **Reason given:** 现有测试在两种变异下都会失败; 对方的变异打在 `lib/index.js` 上, 测试导入的是 `src/index.ts`.
- **Quote:** "We will close this pull request, because both properties are already covered."
- **Where:** comment
- **Tags:** process; config update / reload / HMR

### #155 fix(loader): report why a plugin cannot be imported (PR, 2026-10-22, CLOSED)
- **Decision:** 所有 entry 在导入前经 `validateOptions()` 校验 (缺 `name` 报错并带配置文件位置); 删除 `cordis:` 前缀与 `loader.builtins` (#241), 这类名字按普通导入失败; 不为没有真实场景的 baseUrl 回退加代码.
- **Reason given:** `update()` 不能改 `name`, `import()` 不会从配置收到空名, 直接调用 `loader.import(undefined)` 超出 `name: string` 契约; `group`/`include` 拆成独立包后没有东西再注册 builtins, `cordis:*` 只会解析为 `undefined`; baseUrl 回退没有已知真实场景, 需要复现再决定.
- **Quote:** "The only remaining way is calling `loader.import(undefined)` directly, which is outside the `name: string` contract." / "the `cordis:` specifier was a leftover."
- **Where:** comment
- **Tags:** loader / spec / group / include; compatibility; core vs plugin boundary

### #159 fix(core): pass initial arguments to waterfall terminal handler (PR, 2026-10-13, CLOSED)
- **Decision:** waterfall 的终端回调不接收初始参数, 这是有意的.
- **Reason given:** 未说明
- **Quote:** "The terminal callback getting no arguments is intended behavior."
- **Where:** comment
- **Tags:** events dispatch; types and API ergonomics

#### 本批要点
- #97 (可选依赖, m): 删除是有意的. 核心规则是"属性访问表示存在, `.get()` 表示可能不存在", 软依赖的推荐写法是嵌套 fiber `ctx.inject([...], ...)`. 旧可选 inject 不进 epoch、不触发重载, 所以恢复它要么是糖, 要么是新语义; 若我们仍建议, 必须正面回应他的类型论证 (非空类型 vs 运行时可空) 与 inject map 形状冲突 (intercept config 与 `required` 键).
- #91/#96 (a, h, i, k): 注册只允许在运行状态 (`LOADING|ACTIVE|UPDATING` 且 `uid !== null`), 明确以论文 Lemma 68 不变式为依据, 并拒绝 `PENDING`/`FAILED` 中的注册; `restart()`/`update()` 对任何未 dispose 的 fiber 都允许. 这支持演算中"效应只在活着的运行步骤中产生"的选择; 他选拒绝而非排空 (h).
- #72 (n, p, q): `isolate` 不是作用域, 只是对单个服务名的重映射; 作用域单位是 fiber; 单监听器用 `ctx.on()` 返回的 disposer. 与演算把 isolate 当作名字层面的操作、把 fiber 当作清理单位一致.
- 拆卸顺序 (e, g): 本批里提出 "LIFO 串行"(#144)、"三阶段, 先消费者后提供者"(#110) 及 #39 RFC (含 cleanup LIFO/attempt-all) 的 PR 都被关闭: 前两者被 #196 取代, #39 以"内容过多、部分不符合预期"拒绝; Shigma 在此批没有就拆卸顺序给出理由, 需到 #196 查其最终选择.
- ABA/代次 (h, L4): #54/#143/#148 均被 #189 取代, 本批无理由陈述; 也需要到 #189 查.
- #109 (i, l): `update()` 返回的 promise 在内部标为已处理, 丢弃不崩溃, await 仍 reject; `internal/update` 允许 `await next()`. 失败的观察点是 fiber/返回 promise, 而非全局错误 (呼应 #2 拒绝全局错误捕获、#3 用 fiber.status/error 暴露错误).
- #131 (事件错误): 聚合错误消息必须与监听器注册/插件加载顺序无关; 体现他避免让可观察结果依赖注册顺序的倾向 (推断), 可用于论证我们对事件分发确定性的要求.
- 流程: 新 API 先给具体用例 (#21), PR 不夹带无关改动 (#81, #39), 简单修复不加测试、已覆盖的性质不再加测试 (#136, #150, #152), 不用的包直接删 (#27). 我们向上游提建议时应小而聚焦、附具体用例.

## 他人开的 issue/PR，Shigma 评论或评审（中）

### #163 fix(timer): enforce void return type for throttled and debounced functions (PR, 2026-10-13, MERGED)
- **Decision:** 只改类型的 PR 标题前缀应为 `types(...)` 而非 `fix(...)`; 并指出新增测试在 main 上也能通过, 无法捕获回归, `@ts-expect-error` 在 CI 中不被检查。
- **Reason given:** CI 只跑 lint、只检查 src 的 `yarn build` 与不做类型检查的 vitest, 所以测试里的类型断言从不被检查; 运行时 `res === undefined` 在此 PR 前就已成立。
- **Quote:** "Also, the title should have been `types(timer)`." / "Note: the new tests pass on main too, so they don't catch a regression."
- **Where:** comment + review
- **Tags:** process; types and API ergonomics

### #165 fix(loader): persist entry config only after a committed update (PR, 2026-11-13, CLOSED)
- **Decision:** 拒绝让持久化依赖于更新是否被接受。持久化的配置是条目的"期望状态"; fiber 是否成功应用是"观测状态", 由 fiber 的状态与错误报告。`Fiber.update()` 在应用更新之前提交源配置。
- **Reason given:** (1) 配置每次重载都会重新解析, 成败还取决于当时的服务与资源; 重启失败不说明配置错, 丢弃修改会丢掉正确的改动; 先前被接受的配置在环境变化后也不保证可用, 不是可靠的回退点; 能归因于配置本身的只有解析失败, 而 `Fiber.update()` 在提交前已拒绝这类失败。(2) 更新可能来自配置文件; 若 loader 在内存里保留旧配置直到接受, 别的条目引起的下一次写树会覆盖用户的编辑。(3) PENDING 或 FAILED 的 fiber 不走 update waterfall, 没有"被接受"的时刻; 拒绝这类更新会使无法通过改配置恢复失败条目, 立即持久化又会使同一编辑的结果取决于更新时 fiber 的状态。
- **Quote:** "The persisted configuration is the desired state of an entry. Whether the fiber applies it successfully is the observed state, which the fiber reports through its state and error." / "`Fiber.update()` therefore commits the source configuration before the update is applied, and the fiber reports how the update was applied."
- **Where:** comment
- **Tags:** config update / reload; errors and failure handling; lifecycle/fiber states; loader; l, i, b

### #166 fix(loader): keep `_initTask` set until init settles (PR, 2026-10-09, MERGED)
- **Decision:** 修复直接明了时, 合并修复但删掉贡献者加的测试 (#170 同样处理: "keeping the fix and removing the test")。
- **Reason given:** 只说修复是直截了当的 (straightforward)。
- **Quote:** "The fix is straightforward so I'll remove the tests."
- **Where:** review (#166, #170)
- **Tags:** process

### #172 fix(loader): reject entry ids containing the tree separator (PR, 2026-10-09, MERGED)
- **Decision:** 接受"条目 id 不得包含树分隔符 `:`, 在赋 id 时报错"; 但把单独的测试文件换成 `index.spec.ts` 中 `Loader: entry failure` 下的一个用例。同类做法见 #188 (测试并入 `resolve.spec.ts`, 用跨平台的 `rename` 故障注入替代仅 Windows 的打开文件测试)、#197/#208 (合并进 `path.spec.ts`)。
- **Reason given:** #188 中说明 `openSync('r')` 在 Windows 上实际并不能阻止替换; 其余未说明。
- **Quote:** "replaced `entry-id.spec.ts` with a single case in `index.spec.ts` under `Loader: entry failure`"
- **Where:** review
- **Tags:** loader / spec; process

### #181 ci: cancel superseded runs outside of main (PR, 2026-10-16, MERGED)
- **Decision:** main 上每次 push 都必须构建并发布; 其他分支/PR 可取消被取代的运行。要求每个 main push 独占并发组。
- **Reason given:** 同一并发组至多保留一个 pending 运行, 新 push 会顶掉 pending 的, 导致中间提交不被构建与发布; 若中间提交升了版本号, 该版本永远到不了 npm, 这对 main 是回归。
- **Quote:** "So when three commits land on `main` within one run (~2 min), the middle one is never built or published. ... this would be a regression on `main`."
- **Where:** review
- **Tags:** process

### #183 ci: delete superseded runs held for approval (PR, 2026-12-14, CLOSED)
- **Decision:** 拒绝新增一个 `workflow_run` 工作流去删除待审批的重复运行。
- **Reason given:** 实践中重复的 `action_required` 运行很少累积, GitHub 已只在 PR 页面展示最新提交待审批; 每次 Build 都触发的工作流会给 Actions 历史带来持续噪音和额外 runner 开销, 收益很小 (且只覆盖 Build)。
- **Quote:** "Adding a `workflow_run` workflow that fires on every `Build` trigger introduces ongoing noise in the Actions run history and extra runner overhead for very little gain"
- **Where:** comment
- **Tags:** process; performance

### #184 fix(loader): keep a started entry from being initialised twice (PR, 2026-10-09/10, CLOSED)
- **Decision:** 不为只有外部直接调用 `entry.init()` 才能到达的路径加守卫; 仓库内两个调用点 (`refresh()`、`update()`) 已跳过已启动条目。
- **Reason given:** 双重 init 只在外部直接调用 `entry.init()` 时发生, 想不出真实用例。
- **Quote:** "So the double init can only happen when someone calls `entry.init()` directly from outside. I can't think of a real use case for doing that."
- **Where:** comment
- **Tags:** loader; types and API ergonomics; core vs plugin boundary

### #187 fix(core): resolve the def site when setting a service (PR, 2026-11-13, CLOSED)
- **Decision:** 拒绝让 `set` 与 `get` 对称地按定义点放行。对未经 `provide` 的属性写入继续报 `cannot set property ... without provide`; `get` 的未检查分支依据定义点, 是因为无 fiber 的定义点无法声明 `inject`。
- **Reason given:** `get` 的未检查分支从根解析服务, 而 `set` 的未检查分支在为本次方法调用创建的 shadow 上定义属性, 方法返回即丢弃; 放行会把唯一的错误信号换成静默丢失。`get` 的理由也不适用于 `set`: `set` 的补救是 `provide`, 根上下文同样可用。
- **Quote:** "Allowing the write replaces the `cannot set property ... without provide` error, the only signal of the mistake, with a silent loss." / "it follows the def site because a fiber-less def site cannot declare `inject`, while the remedy for `set` is `provide`, which is available on the root context as well."
- **Where:** comment
- **Tags:** inject / ctx.get / reading undeclared services; provide / service declaration; isolation; errors; m, c, n

### #190 fix(hmr): do not rebuild an entry disabled or removed during unload (PR, 2026-10-13, MERGED)
- **Decision:** 等待卸载与 pending init 之后要重新检查 `hasInactiveAncestor(fiber)`; 宿主在等待期间被禁用再启用时, 其旧 fiber 已消失, 嵌套子插件应被安静跳过, 而不是在已销毁的上下文下重建。"是否已被替换"简化为 `isEntryRoot && entry.fiber?.uid != null`。
- **Reason given:** 第二阶段的检查发生在等待之前; 否则子插件在已销毁上下文中重建, 报 `INACTIVE_EFFECT`。旧 fiber 已销毁, 包装它的对象继承 `uid === null`, 所以原型比较是多余的。
- **Quote:** "Its nested child was then rebuilt under the disposed context, which logged `failed to reload plugin` with `INACTIVE_EFFECT`. It is now skipped quietly."
- **Where:** comment
- **Tags:** config update / reload / HMR; lifecycle/fiber states; l, j, h

### #227 hmr: are the bare `cache` and `data` ignored patterns intentionally top-level only? (issue, 2026-10-26, CLOSED)
- **Decision:** 既不维持仅顶层, 也不改为任意深度: 直接从默认 `watch.ignored` 删除 `cache` 与 `data`, 默认只保留对任何项目都成立的 `**/node_modules` 与 `**/.*`。另说明 watch 默认关闭 (需 `watch.enabled` 与 `fs` 服务), `ctx.hmr.watch()` 已由 `ctx.fs.watch()` 取代。
- **Reason given:** 这两项来自 boilerplate 的目录布局; HMR 不应假定任何应用的布局, 所以匹配深度不是插件该回答的问题; 有此类目录的项目可自行列入。
- **Quote:** "HMR should not assume any application's layout, so whether to match them at the top level or at any depth is not a question the plugin should answer."
- **Where:** comment
- **Tags:** config / HMR; core vs plugin boundary; compatibility

### #236 fix(core, hmr): do not swallow an error that carries no sub-errors (PR, 2026-10-21, CLOSED)
- **Decision:** 作为 #222 的重复关闭; 要求建立在其他未合并 PR 之上的工作在描述中说明。
- **Reason given:** 源码改动与先开的 #222 相同。
- **Quote:** "**If your work builds on another open PR, please say so in the description.**"
- **Where:** comment
- **Tags:** process

### #237 feat(core): add whenStable to defer a commit until updates settle (PR, 2026-11-30, CLOSED)
- **Decision:** 不引入 `whenStable`; #398 已把配置更新与 fiber 生命周期串行化, update handler 不再重叠 (#202、#217 也标为被 #398 取代)。
- **Reason given:** 串行化之后, 继承自 #202 的前提 (handler 重叠) 不再成立。
- **Quote:** "#398 serializes config updates with the fiber lifecycle, so update handlers no longer overlap and the premise inherited from #202 no longer holds."
- **Where:** comment
- **Tags:** config update / reload; lifecycle; effects; L4, l, h

### #242 fix(core): honor listener removal in active dispatch snapshots (PR, 2026-10-26, MERGED)
- **Decision:** 事件分发采用 DOM 模型: 分发开始时克隆监听器列表; 新增从下一次分发起生效, 移除立即生效, 包括正在进行的分发。`once()` 因此无需特殊处理; waterfall 中跳过已移除监听器必须保留续延 (`next()`) 与返回值。
- **Reason given:** 根本问题是分发中的移除而非 `once()`: 被先前监听器销毁的插件在卸载时仍会收到事件; 提前 `return` 会丢弃 waterfall (及 `internal/update` 链) 的其余部分并返回 `undefined`。
- **Quote:** "So **additions** take effect from the next dispatch, while **removals** take effect immediately, including in dispatches already in progress. `once()` then needs no special handling."
- **Where:** comment
- **Tags:** events dispatch and listener removal; lifecycle; p

### #242 (续) 同上 (PR, 2026-10-30, MERGED)
- **Decision:** `_resolve()` 应返回过滤后的 `Hook[]` 快照, 各分发方法在调用前即时检查 `hook.removed`, 不为每个监听器在每次分发时分配包装函数。
- **Reason given:** 包装函数重新引入了 #38 引入 `_resolve()` 正是为了避免的逐监听器分配; 也影响在第一个监听器就停止的 `bail()`/`serial()`。注册时创建一次的 `internal/update` 包装不存在此问题。
- **Quote:** "the wrappers added in `_resolve()` reintroduce per-listener function allocation on every dispatch—the allocation that #38 introduced `_resolve()` to avoid."
- **Where:** comment
- **Tags:** events dispatch; performance; p

### #252 feat(hmr): record module file identity and reconcile by roots (PR, 2026-11-10, CLOSED)
- **Decision:** HMR 不采用自行记录文件身份 (dev/ino/mtime/hash) 的方案; #243 定为由调用方提供 roots (#282、#298、#303)。#253 (CJS 依赖图) 以同样理由关闭。
- **Reason given:** 只说 #243 已定为调用方提供 roots, 故过时。
- **Quote:** "Closing as outdated: #243 settled on caller-supplied roots (#282, #298, #303)."
- **Where:** comment
- **Tags:** HMR; core vs plugin boundary

#### 附: 本批中仅标"被取代"、未给理由的 PR (供查对应 PR)
#185 (四个销毁顺序缺陷, 含 #127) → #419、#420; #186、#213、#229、#234 → #412; #202、#217 → #398; #204、#211、#218、#231 → #245; #215 → #403; #232 → #296; #235 → #402; #225 → #422; #248 → #266; #250、#251 → #269。

#### 本批要点
- #165: 持久化配置是"期望状态", fiber 的运行结果是"观测状态"; `Fiber.update()` 先提交再应用, 失败由 fiber 状态与错误报告。支持我们把配置提交与重启结果分开 (l, i, b), 并给出理由: 失败的 fiber 必须能通过改配置恢复。
- #165: 唯一在提交前拒绝的是配置解析失败; 其余失败都不回滚配置, 也不把"上次接受的配置"当作可靠回退点 (i)。
- #187: 对未 `provide` 的属性写入保持报错; `get` 按定义点放行仅因无 fiber 的定义点无法声明 `inject`。与 m (读未声明服务) 直接相关: Shigma 把"读"的宽松视为缺乏声明手段的补偿, 而非普遍原则; 写入的补救是 `provide` (c)。
- #242: 事件按 DOM 模型, 移除立即作用于进行中的分发, 新增等下次; 卸载中的插件不应再收到事件。与 p (按 hook 身份移除监听器) 一致, 并且性能上坚持不做逐监听器分配。
- #237/#202/#217: #398 把配置更新与 fiber 生命周期串行化, update handler 不再重叠。与我们对重载/更新的串行处理方向一致 (l, h); 详细理由需查 #398。
- #190: HMR 等待卸载后需重新检查祖先是否失活, 宿主已重建时嵌套子插件静默跳过而非在已销毁上下文中重建, 体现父先于子、已销毁上下文不得再挂 effect (j, h)。
- #185 (销毁顺序四缺陷, 含观测者抛错中止销毁、未激活 fiber 不卸载) 被 #419/#420 取代, 本批没有 Shigma 的理由; e/f/g 的立场需查这两个 PR。
- #227/#184/#183: 一贯倾向: 插件不假定应用布局, 不为仓库内不可达的路径加防御守卫, 不为小收益引入持续开销; 简单修复去掉贡献者的测试或并入现有测试文件。

## 他人开的 issue/PR，Shigma 评论或评审（下）

范围: #254–#456. 许多 PR 只得到 "Superseded by #N", 没有理由. 只有被取代的 PR 与我们的差异代码直接相关时才单列, 并注明取代者的内容不在本批.

### #257 feat(hmr): count reloads and document retained identity records (PR, 2026-11-10, CLOSED)
- **Decision:** HMR 不自动探测包更新 (pnpm 符号链接改指向、Yarn PnP 压缩包归因、reload 计数等); #243 定为由调用方提供 `roots` 的方案. #260, #261 以同样的话关闭.
- **Reason given:** 未说明 (只说 #243 已定方案).
- **Quote:** "Closing as outdated: #243 settled on caller-supplied roots (#282, #298, #303)."
- **Where:** comment (#257, #260, #261 相同).
- **Tags:** config update / reload / HMR; core vs plugin boundary; l

### #268 fix(core): close an async-generator effect when its epoch changes (PR, 2026-10-27, MERGED)
- **Decision:** 接受: 效应的 epoch 改变时关闭异步生成器. 他另加提交, 用 `try/finally` 包住迭代循环, 让 `safeCollect` 因无效 yield 值抛错时也关闭迭代器, 与 `for await...of` 的 IteratorClose 语义一致; 迭代器已完成就不再调 `return()`. 测试中的顺序是生成器的 `finally` 先跑, 然后才是已 yield 的 disposer (逆序).
- **Reason given:** 对齐 `for await...of` 的 IteratorClose 语义.
- **Quote:** "Wrapped the async iteration loop in `try/finally`, so the iterator is also closed when `safeCollect` throws on an invalid yielded value, matching the IteratorClose semantics of `for await...of`."
- **Where:** review (APPROVED).
- **Tags:** effects; unload/teardown order; errors; e, k, h

### #272 hmr: reconcile walks the module graph of every loaded module on each transaction (issue, 2026-10-31, OPEN)
- **Decision:** 暂时接受每次全量重扫, 不打算缓存模块的边. 主要开销在服务的可追踪 proxy: 他提出两条方向, (1) core 中名字以 `_` 开头的成员读写不做 association/shadow (#281), 但有 tracker 的私有值仍追踪; (2) hmr 中只依赖 Node 进程级模块缓存的循环移到模块级函数或普通类, 绕开 proxy. 以后若真要缓存, 应归那些函数或类, 而不是 `Hmr` 实例.
- **Reason given:** profile 显示图遍历本身便宜, 时间花在 proxy 陷阱和每次方法读取都 `Context.extend()` 加建 2–3 个 proxy; 去掉 proxy 约快五倍; 每模块约 2–3 µs, 相对 watcher 100 ms 防抖很小; 模块缓存是整个进程共享的, 所以缓存不属于服务实例.
- **Quote:** "The full rescan is acceptable for now, and we do not plan to cache the edges of a module." / "#281 reads and writes members whose names start with `_` without association or shadow, while still tracing private values that have a tracker." / "it should belong to those functions or that class rather than to the `Hmr` instance, since the module caches it describes are shared by the whole process."
- **Where:** comment.
- **Tags:** performance; isolation and intercept (proxy/shadow); core vs plugin boundary; HMR; n, l

### #273 perf(hmr): reuse a module's edges until its job or CJS children change (PR, 2026-10-31, CLOSED)
- **Decision:** 拒绝边缓存.
- **Reason given:** 正确性问题: 用 CJS `children` 数量而非模块对象做校验, `delete require.cache` 后重新 require 会拿到过时的边 (`import-fresh`, `clear-module` 就这样做); 不再加载的模块的条目永不删除, 留住旧 `ModuleJob`; `_edges` 与 `getLinked()` 重复; 没有测试覆盖失效. 另外这里不是主要耗时 (见 #272).
- **Quote:** "No test covers how the cache is invalidated." / "Beyond these issues, the edge cache is not where most of the time goes ... We prefer not to add the cache for now."
- **Where:** comment.
- **Tags:** performance; HMR; process (要求测试覆盖失效); l

### #275 perf(core): create the access error without a stack until it is thrown (PR, 2026-10-31, CLOSED)
- **Decision:** 拒绝, 改用 #280: 服务访问陷阱仍先建一个无栈占位, 失败时 `enhanceError` 用占位的 message 构造原生 `Error`, 栈与 main 一致, 从访问处开始. 访问错误须是原生 `Error`, 也不能依赖 V8 专有 API.
- **Reason given:** 本 PR 丢了访问处那一帧; `Object.create(Error.prototype)` 不是原生 Error (`util.types.isNativeError`, `Error.isError` 为 false, `structuredClone` 变成普通对象); `Error.captureStackTrace` 是 V8 扩展, core 也跑在浏览器里.
- **Quote:** "The thrown error is not a native `Error`." / "`Error.captureStackTrace` is a V8 extension. Core also runs in browsers."
- **Where:** comment.
- **Tags:** inject / ctx.get (访问错误); errors; performance; types and API ergonomics; m

### #277 perf(core): notify only the services a fiber provides (PR, 2026-10-30, MERGED)
- **Decision:** 接受: fiber 状态变化时只通知它自己提供的服务 (遍历 `this.provisions`, 并保留 `store[impl.isolate] === impl` 守卫), 不再遍历全部服务.
- **Reason given:** 未说明 (只说 "Nice catch"; PR 正文的理由是 O(N²) 开销).
- **Quote:** "Nice catch 👍"
- **Where:** review (APPROVED).
- **Tags:** lifecycle/fiber states; provide; performance; c

### #279 fix(hmr): resolve the entry's real path when collecting host modules (PR, 2026-11-09, CLOSED)
- **Decision:** HMR 要求模块 URL 是真实路径, 不支持 `--preserve-symlinks` 和 `--preserve-symlinks-main`; 只从主入口的真实路径收集宿主模块, 不按给定路径查找.
- **Reason given:** 即 HMR 现有的真实路径要求.
- **Quote:** "HMR currently requires module URLs to be real paths and supports neither `--preserve-symlinks` nor `--preserve-symlinks-main`, so it does not look up the entry under the path as given."
- **Where:** comment.
- **Tags:** config update / reload / HMR; l

### #304 Hmr.reconcile fails 12 tests on Node 22 (issue, 2026-11-15, CLOSED)
- **Decision:** 按预期行为关闭: HMR 要求模块钩子是同步的, 用 `module.registerHooks()` 注册; 不支持 `module.register()` 注册的异步钩子. 失败条件是异步钩子, 而不是 Node 版本.
- **Reason given:** 异步钩子把 ESM 解析移到另一个线程, HMR 够不到那里的缓存; 这条要求已写在 README 的 Requirements 里. 他在 Node 24.15.0 上加一个透传的 `module.register()` 钩子, 同样 12 个测试也失败.
- **Quote:** "Asynchronous hooks registered with `module.register()` move ESM resolution to a separate thread, whose caches HMR cannot reach." / "The condition is therefore the asynchronous hook, not the Node.js version."
- **Where:** comment.
- **Tags:** HMR; compatibility; l

### #306 feat(core): expose `fiber.error` and `fiber.missing` (PR, 2026-12-11, CLOSED)
- **Decision:** 由 #443 取代. #443 的内容不在本批; 无法从这里判断最终是否公开失败原因和缺失的 inject.
- **Reason given:** 未说明.
- **Quote:** "Superseded by #443."
- **Where:** comment.
- **Tags:** lifecycle/fiber states; errors; inject; a, i

### #316 fix(core): await a cleanup started before the fiber unloads (PR, 2026-12-05, CLOSED)
- **Decision:** 由 #353 取代 (原问题 #305: 手动 dispose 的效应 cleanup 还没结束, 提供者就已卸载). #353 的内容不在本批.
- **Reason given:** 未说明.
- **Quote:** "Superseded by #353."
- **Where:** comment.
- **Tags:** effects; unload/teardown; g, k

### #318 docs(packages): complete the package metadata (PR, 2026-11-12, CLOSED)
- **Decision:** 大部分改动移到 #320 (统一用 `types` 而非 `typings`, 补 description/README, http 包标 `sideEffects: false`); 但不删除 `./src/*` 子路径导出, 因为与已拒绝的 #107 重复.
- **Reason given:** 本条只指向 #107 的评论, 理由不在本批.
- **Quote:** "The removal of the `./src/*` subpath exports is not included. It duplicates #107, which we do not accept"
- **Where:** comment.
- **Tags:** compatibility; process

### #321 chore(packages): record the Node version the timer needs (PR, 2026-11-13, CLOSED)
- **Decision:** 不为 `Promise.withResolvers()` 加 `engines: >=22`.
- **Reason given:** Node 20 已于 2026 年 4 月停止支持, 所有仍受支持的 Node 版本都有这个 API.
- **Quote:** "Node.js 20 reached end-of-life in April 2026, and every release line that Node.js still supports provides `Promise.withResolvers()`."
- **Where:** comment.
- **Tags:** compatibility; process

### #325 fix(core): keep a throwing internal/status listener from killing the process (PR, 2026-11-29, CLOSED)
- **Decision:** 由 #398 取代. #398 的内容不在本批.
- **Reason given:** 未说明.
- **Quote:** "Superseded by #398."
- **Where:** comment.
- **Tags:** errors; lifecycle; o

### #331 fix(core): keep draining an effect's disposers after one fails (PR, 2026-12-06, CLOSED)
- **Decision:** 由 #414 取代 (原提案: 一个 disposer 失败后仍跑完其余 disposer, 最后抛 `AggregateError`). #414 的内容不在本批.
- **Reason given:** 未说明.
- **Quote:** "Superseded by #414."
- **Where:** comment.
- **Tags:** effects; errors; f, e

### #332 types(core): type listener registration as the disposer it is (PR, 2026-11-14, MERGED)
- **Decision:** 监听器的注册与移除按设计是同步的: `on()`, `once()` 和 `internal/listener` 的返回类型定为 `Disposable<void>`, 而非 PR 提议的 `Disposable<Awaitable<void>>`. 拦截 `internal/listener` 的代码也应遵守这一约定. 声明的类型反映设计, 而不是拦截器可能返回的最宽值.
- **Reason given:** 两条内置路径 (`register()` 和 `internal/update` 拦截器) 总是返回 `undefined`. TypeScript 无法强制 (`() => Promise<void>` 可赋给 `() => void`), 但类型应表达设计.
- **Quote:** "By design, a listener is registered and removed synchronously." / "Interceptors of `internal/listener` are expected to follow the same contract." / "the declared type should reflect the design rather than the widest value an interceptor could return."
- **Where:** review (APPROVED, 附他的后续提交).
- **Tags:** events dispatch and listener removal; types and API ergonomics; meta-level hooks; p, o

### #347 fix(server-proxy): drop hop-by-hop headers from a forwarded request (PR, 2026-11-21, CLOSED)
- **Decision:** 要求修改后由 #391 取代: 代理必须按 RFC 9110 §7.6.1 删除 `Connection` 中列出的字段; `Expect: 100-continue` 也要处理; 注释要准确描述 undici 的实际行为.
- **Reason given:** RFC 9110 §7.6.1 的要求; 他实测 `curl -T -` 仍返回 500.
- **Quote:** "RFC 9110 §7.6.1 requires an intermediary to remove each field listed in `Connection`, in addition to the fixed hop-by-hop fields."
- **Where:** review (CHANGES_REQUESTED); comment (superseded).
- **Tags:** process (按标准与实测审查); core vs plugin boundary

### #348 fix(server): keep every value of a repeated response header (PR, 2026-11-21, OPEN)
- **Decision:** 要求修改: 路由返回的 `Response` 的头应替换 `res` 上已有的同名头, 不能追加; 单值字段不能合并. 测试必须覆盖本 PR 修复的缺陷.
- **Reason given:** RFC 9110 §5.3 只允许以列表语法定义的字段合并; main 上返回的 `Response` 的值本来就会胜出; `link` 断言在 main 上也通过, 所以没有测到缺陷.
- **Quote:** "A combined value is invalid for a singleton field such as `Content-Type`, `Location` or `Content-Length`" / "the assertion does not cover the defect that this pull request fixes."
- **Where:** review (CHANGES_REQUESTED).
- **Tags:** compatibility; process

### #349 fix(server): serve a HEAD request with the GET route (PR, 2026-11-21, OPEN)
- **Decision:** 要求修改: `HEAD` 与 `GET` 必须由同一处理器响应; 重排时把 `all` 路由也提到 `get` 前面不可接受. 注释须与代码的实际顺序一致, 断言不能空洞. 他也记下 HEAD 仍会生成完整的 GET body (流式文件会读到底).
- **Reason given:** RFC 9110 §9.3.2 (HEAD 应与 GET 发送相同头字段); `@cordisjs/server-proxy` 注册了 `all` 路由, 与它共存的 `get` 路由会受影响.
- **Quote:** "RFC 9110 §9.3.2 specifies that the server SHOULD send the same header fields in response to `HEAD` as it would to `GET`." / "Two assertions do not test the behavior they are meant to cover"
- **Where:** review (CHANGES_REQUESTED).
- **Tags:** process; types and API ergonomics

### #350 fix(server): answer a malformed percent-encoded path with 400 (PR, 2026-11-20, MERGED)
- **Decision:** 接受并加后续修改: 格式错误的请求目标在路由前一律答 400, 这样状态码只取决于请求; 格式正确的路径若在某路由的捕获边界处解码失败 (字面后缀切断了百分号转义或 UTF-8 序列), 则该路由不匹配, 请求交给下一个路由, 而不是答 500.
- **Reason given:** "so that status depends only on the request".
- **Quote:** "`isEncoded()` still rejects a malformed request target with 400 before routing, so that status depends only on the request." / "In that case the route now does not match, so the request moves on to the next route instead of failing with 500."
- **Where:** review (APPROVED, 附后续提交).
- **Tags:** errors and failure handling

#### 本批要点

- #332 (与 p 直接相关): 监听器的注册与移除**按设计是同步的**, disposer 类型定为 `Disposable<void>`; 拦截 `internal/listener` 的代码也须遵守. 这支持我们把监听器移除建模为同步的原子步骤, 也说明 `internal/*` 拦截器有一份不由类型强制的约定 (o).
- #268 (e, k, h): 效应的 epoch 改变时 (含 dispose 时途中被放弃), 异步生成器按 `for await...of` 的 IteratorClose 语义关闭, 即使收集 yield 值时出错; 生成器的 `finally` 先于已 yield 的 disposer (那些按逆序). 演算中"放弃进行中的效应"应包括关闭生成器这一步.
- #331 → #414, #316 → #353, #325 → #398, #306 → #443: disposer 失败 (f), 等待已开始的 cleanup (g, k), 抛错的 `internal/status` 监听器 (o), 公开 `fiber.error`/`missing` (a, i) 都已被 Shigma 用自己的 PR 取代. 本批看不到取代者的内容, 需要到对应 PR 查他的最终选择, 才能写差异 e/f/g/i 的建议.
- #275 (m): `ctx.get`/服务访问失败时抛的错必须是原生 `Error`, 栈从访问处开始; core 要能在浏览器里跑, 不依赖 V8 专有 API. 读未声明服务的错误路径是有意保留并维护的行为.
- #272 (n, 性能): 服务方法里的 `this` 是 shadow proxy, 每次读成员都要过陷阱, 甚至做 `Context.extend()`. #281 让 `_` 开头的成员绕开 association/shadow. 这是 isolate/intercept 机制的成本边界, 也是一条命名约定 (`_` 前缀 = 不追踪的私有状态).（更正：#281 是 Shigma 自己的 PR，至 2026-12-23 仍开着，他在评论里说暂不合并，见 b2 批 #281。）
- #257/#260/#261, #279, #304 (l): HMR 的范围定得窄, 由调用方给 `roots`, 不自动探测包管理器布局; 要求真实路径和同步模块钩子. Shigma 倾向于在文档里写明前提, 而不是在 core 中兼容所有环境.
- 流程倾向 (#273, #348, #349, #350): 测试必须真正覆盖所修缺陷或缓存失效; 注释要与代码一致; 宁可不加优化 (#272, #273), 也不引入没有失效测试的缓存; 状态码/行为只应取决于输入本身 (#350).
- 兼容性策略 (#318, #321): 不为已 EOL 的 Node 版本声明 `engines`; 拒绝删除 `./src/*` 子路径导出 (理由在 #107).
