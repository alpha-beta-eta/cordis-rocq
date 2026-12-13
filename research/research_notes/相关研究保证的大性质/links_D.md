## D. 尚未检索的系统

访问记号: [已抓取] 本次用 WebFetch/curl 打开过, 内容与条目相符; [仅搜索] 搜索结果确认存在, 但抓取被拒 (403/机器人拦截), 未能亲自打开; [源码] 线上页面对抓取返回 404, 改从官方 GitHub 源文件确认内容.

- **1. Swift 6 数据竞争安全**: 编译期静态排除数据竞争 (Swift 6 语言模式); SE-0414 用"区域"让非 Sendable 值在能证明调用方之后不再使用时跨隔离边界传递.
  - SE-0414 Region based Isolation (Implemented, Swift 6.0): https://github.com/swiftlang/swift-evolution/blob/main/proposals/0414-region-based-isolation.md [已抓取]
  - SE-0337 Incremental migration to concurrency checking (Swift 5.6): https://github.com/swiftlang/swift-evolution/blob/main/proposals/0337-support-incremental-migration-to-concurrency-checking.md [已抓取]
  - SE-0412 Strict concurrency for global variables: https://github.com/swiftlang/swift-evolution/blob/main/proposals/0412-strict-concurrency-for-global-variables.md [已抓取]
  - 迁移指南 "Data Race Safety" 源文件 (原文: "The Swift 6 language mode eliminates these problems by preventing data races at compile time"): https://github.com/swiftlang/swift-migration-guide/blob/main/Guide.docc/DataRaceSafety.md [已抓取]
  - 同页的 swift.org 渲染版: https://www.swift.org/migration/documentation/swift-6-concurrency-migration-guide/dataracesafety/ (能打开, 但为 JS 渲染, 抓取只得到标题 "Documentation"; 内容以上面 GitHub 源文件为准)

- **2. Jane Street Incremental**: OCaml 自调整计算库; `stabilize` 让所有"必要"节点取得正确值, 不算不必要节点; 节点的 cutoff 决定变化是否向上传播 (默认 phys_equal, 可用 `set_cutoff` 自定义).
  - 博客 "Introducing Incremental" (Yaron Minsky, 2015-07-18), 讲 stabilize, 不讲 cutoff: https://blog.janestreet.com/introducing-incremental/ [已抓取]
  - 接口文档 (stabilize 与 cutoff 的语义写在注释里, 是最直接的"保证"出处): https://github.com/janestreet/incremental/blob/master/src/incremental_intf.ml [已抓取]

- **3. Svelte 5 runes / SolidJS 响应式**:
  - Svelte `$effect`: 挂载后运行, 状态变化后在微任务中重跑, 同一时刻的多次修改合并为一次重跑; 返回的 teardown 在重跑前与销毁时执行: https://svelte.dev/docs/svelte/$effect [已抓取]
  - Svelte `$derived`: push-pull, 状态变化时标脏、下次读取时重算; 新值与旧值引用相同则跳过下游更新: https://svelte.dev/docs/svelte/$derived [已抓取]
  - Svelte "What are runes?": https://svelte.dev/docs/svelte/what-are-runes [已抓取]
  - Solid `batch` (下游计算推迟到批结束; 批内读过时的 memo 会按需先更新; async 只批到第一个 await): https://docs.solidjs.com/reference/reactive-utilities/batch [源码: https://github.com/solidjs/solid-docs/blob/main/src/routes/reference/reactive-utilities/batch.mdx]
  - Solid `onCleanup` (在当前响应式作用域被销毁或刷新时运行): https://docs.solidjs.com/reference/lifecycle/on-cleanup [源码: src/routes/reference/lifecycle/on-cleanup.mdx]
  - Solid "Fine-grained reactivity" (同步追踪): https://docs.solidjs.com/advanced-concepts/fine-grained-reactivity [源码: src/routes/(1)advanced-concepts/(0)fine-grained-reactivity.mdx]
  - Solid "Effects" 概念页: https://docs.solidjs.com/concepts/effects [源码路径 src/routes/(0)concepts/(3)effects.mdx 存在, 内容未细读]
  - 注: docs.solidjs.com 各页对 WebFetch 返回 404 (疑为站点对抓取的处理), URL 来自搜索结果与 GitHub 源码目录, 内容以源码为准. 两家文档都没有明说 "glitch-free" 一词; Solid 文档另有 v2 版本 (docs.solidjs.com/v2/...), 语义有变 (effect 分 compute/apply 两段), 引用时注明版本.

- **4. kpatch / kGraft / Linux livepatch 一致性模型**:
  - Linux livepatch 文档, "Consistency model" 一节: 按任务 (per-task) 切换, 是 kGraft 的按任务一致性与 kpatch 的栈检查的混合; 判定安全点靠睡眠任务栈检查、返回用户态时切换、idle 循环: https://docs.kernel.org/livepatch/livepatch.html [已抓取]
  - kpatch 仓库 README (函数粒度替换; 现在生成的是走内核 livepatch 的模块; 动态数据语义是否安全"由用户判断"): https://github.com/dynup/kpatch [已抓取]
  - kpatch Patch Author Guide ("kpatch provides some guarantees, but it does not guarantee that all patches are safe to apply"): https://github.com/dynup/kpatch/blob/master/doc/patch-author-guide.md [已抓取]
  - kGraft 没找到正式论文, 只有幻灯片: V. Pavlík, "kGraft: Live patching of the Linux kernel" (LF 活动, 2014): https://events.static.linuxfound.org/sites/events/files/slides/kGraft.pdf [已抓取]; Kosina, Mládek, Pavlík, Slaby, Kernel Recipes 2014 (Paris, 2014-09-25): https://archives.kernel-recipes.org/wp-content/uploads/2025/01/kr2014-kgraft-140928040426-phpapp02.pdf [已抓取]
  - SUSE SLES 12 kGraft 文档: https://documentation.suse.com/sles-12/html/SLES-all/cha-kgraft.html 会 301 到 SLES 12 SP5 版, 未继续打开 [未确认内容]

- **5. eBPF 程序替换**:
  - 内核 eBPF syscall 文档 (由 uapi bpf.h 生成), `BPF_LINK_UPDATE`: "Update the eBPF program in the specified link_fd to new_prog_fd": https://docs.kernel.org/userspace-api/ebpf/syscall.html [已抓取]. 该页未写 `BPF_F_REPLACE`/`old_prog_fd` 的比较交换语义; 这一语义见 Nakryiko 引入 bpf_link 程序替换的补丁 (libbpf 的 `bpf_link_update()` 是 cmpxchg 式, 指定期望的旧程序): SUSE 内核源码镜像中的补丁 https://code.opensuse.org/kernel/kernel-source/blob/0b62bdb4751d0cd6898a3176acfedaa5d21e9d3a/f/patches.suse/bpf-Implement-bpf_prog-replacement-for-an-active-bpf.patch [仅搜索]
  - freplace (`BPF_PROG_TYPE_EXT`, v5.6): 替换已加载 BPF 程序里的全局函数, 验证器按类型单独检查每个全局函数, 类型相同即可安全替换; 经 BPF link 挂接; 只允许一层: https://docs.ebpf.io/linux/program-type/BPF_PROG_TYPE_EXT/ [已抓取] (社区文档 docs.ebpf.io, 非 kernel.org; kernel.org 上没找到 freplace 专页)
  - libbpf `bpf_link_update`: https://docs.ebpf.io/ebpf-library/libbpf/userspace/bpf_link_update/ [已抓取; 页面未写 BPF_F_REPLACE]

- **6. OSTree / openSUSE transactional-update**:
  - OSTree "Atomic Upgrades": "If the system crashes or you pull the power, you will have either the old system, or the new one": https://ostreedev.github.io/ostree/atomic-upgrades/ [已抓取]; 首页 https://ostreedev.github.io/ostree/ [已抓取]
  - transactional-update 仓库 README: "Either fully applied, or not applied at all", "Update does not influence the running system", 可回滚: https://github.com/openSUSE/transactional-update [已抓取]
  - SUSE SLES 15 SP5 管理指南 "Transactional updates": "Transactional updates are atomic (all updates are applied only if all updates succeed)": https://documentation.suse.com/en-us/sles/15-SP5/html/SLES-all/cha-transactional-updates.html [已抓取]
  - openSUSE Kubic 的 Transactional Update Guide: https://kubic.opensuse.org/documentation/transactional-update-guide/transactional-update.html [已抓取, 但只是目录页, 未写保证]
  - openSUSE wiki "Packaging for transactional-updates" (讲先更新快照、无错才切换): https://en.opensuse.org/openSUSE:Packaging_for_transactional-updates [仅搜索; en.opensuse.org 的 openSUSE:Transactional_updates 页抓取得 403]

- **7. OPAM 求解器 / CUDF**:
  - P. Abate, R. Di Cosmo, R. Treinen, S. Zacchiroli, "A modular package manager architecture", Information and Software Technology 55(2):459–474, 2013. DOI 10.1016/j.infsof.2012.09.002: https://doi.org/10.1016/j.infsof.2012.09.002 [已抓取: 跳转到 Elsevier linkinghub, 正文付费]
  - 作者自存 PDF (已核对标题与作者): https://upsilon.cc/zack/research/publications/infsof2012-mpm.pdf [已抓取]; Di Cosmo 的出版物页: https://www.dicosmo.org/Publications/MPM2012ITS.html [已抓取]
  - opam "External solvers" (opam 是该文架构的实例; 前后端以 CUDF 交换; 2.0 起内置由 mccs 派生的求解器): https://opam.ocaml.org/doc/External_solvers.html [已抓取]

- **8. PubGrub**:
  - N. Weizenbaum, "PubGrub: Next-Generation Version Solving" (Medium, 2018-04-02): https://nex3.medium.com/pubgrub-next-generation-version-solving-2fb6470504f [仅搜索: Medium 对抓取返回 403]
  - Dart pub 的算法文档 solver.md (失败时由根 incompatibility 的推导图给出解释; 没有明说完备性): https://github.com/dart-lang/pub/blob/master/doc/solver.md [已抓取]
  - pubgrub-rs 指南 (pubgrub crate README 指向的官方 guide): https://pubgrub-rs-guide.pages.dev/ [已抓取]; 仓库: https://github.com/pubgrub-rs/pubgrub [已抓取]

- **9. CFEngine / 承诺理论 (promise theory)**:
  - M. Burgess, "An Approach to Understanding Policy Based on Autonomy and Voluntary Cooperation", DSOM 2005, LNCS 3775, pp. 97–108. DOI 10.1007/11568285_9: https://link.springer.com/chapter/10.1007/11568285_9 (章节页跳转到 Springer 登录) ; PDF https://link.springer.com/content/pdf/10.1007/11568285_9.pdf [已抓取, 可直接下载, 已核对标题与摘要]
  - J. A. Bergstra, M. Burgess, *Promise Theory: Principles and Applications* (χtAxis, 2014; 第二版 2019), 作者网站免费 PDF: https://markburgess.org/BookOfPromises.pdf [已抓取]; 书介绍页: https://markburgess.org/promises.html [已抓取]

- **10. CRDT 的撤销**: W. Yu, V. Elvinger, C.-L. Ignat, "A Generic Undo Support for State-Based CRDTs", OPODIS 2019, LIPIcs 153, 14:1–14:17. DOI 10.4230/LIPIcs.OPODIS.2019.14 (开放获取, CC-BY 3.0).
  - https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.OPODIS.2019.14 [已抓取]
  - PDF: https://drops.dagstuhl.de/storage/00lipics/lipics-vol153-opodis2019/LIPIcs.OPODIS.2019.14/LIPIcs.OPODIS.2019.14.pdf [已抓取]

- **11. Firefox WebExtensions 后台脚本 / Extism**:
  - MDN "Background scripts": 非持久后台脚本 (event page) 按需加载, 空闲几秒后卸载; 全局变量不可依赖, 状态要存 `storage.session`/`storage.local`; 监听器须在顶层同步注册; 崩溃时 `runtime.onSuspend` 不一定触发: https://developer.mozilla.org/en-US/docs/Mozilla/Add-ons/WebExtensions/Background_scripts [已抓取]
  - Extism "Plug-in System" (只有一般性的沙箱说法, 无形式保证): https://extism.org/docs/concepts/plug-in-system [已抓取]

- **12. WebAssembly Component Model**:
  - 官方仓库 Explainer, "Factoring out shared code" 一节: "the Component Model supports both shared-nothing (component) linking and shared-everything (module) linking"; "Component linking" 一节: 调用在调用方与被调方内存之间复制参数与结果: https://github.com/WebAssembly/component-model/blob/main/design/mvp/Explainer.md [已抓取]
  - 高层目标 Goals.md, Goal 3 "fine-grained sandboxing" (每个组件封装自己的内存与表): https://github.com/WebAssembly/component-model/blob/main/design/high-level/Goals.md [已抓取]
  - Bytecode Alliance 的组件模型书 "Why the Component Model?" ("a component may not export a memory"): https://component-model.bytecodealliance.org/design/why-component-model.html [已抓取]

- **13. Rust coherence 的形式化**:
  - Chalk book "Coherence" (orphan 检查与 overlap 检查写成逻辑规则, 用 `compatible` 模态处理上下游将来可能加的 impl; 页面自注"未核实"): https://rust-lang.github.io/chalk/book/clauses/coherence.html [已抓取]
  - rustc-dev-guide "Coherence" (overlap check 与 orphan check): https://rustc-dev-guide.rust-lang.org/coherence.html [已抓取]
  - 学术形式化: J. Milewski, "Formalizing Rust traits", UBC 硕士论文, 2015 (MiniRust 模型, 把 coherence 规则改编进模型并论证在库扩展下重载仍唯一确定): https://open.library.ubc.ca/collections/24/items/1.0220521 [仅搜索: UBC 站点拦截自动访问]
  - a-mir-formality (rust-lang 的 MIR 与类型/trait 系统可执行模型, 生成的测试页含 coherence/orphan 用例, 不是书面证明): https://github.com/rust-lang/a-mir-formality [已抓取; README 未提 coherence]
  - 相关但不是 Rust 形式化: D. Racordon, E. Flesselle, C. N. Pham, "On the State of Coherence in the Land of Type Classes", Programming 10(1), 2025 (Swift/Rust/Scala/Haskell 比较): https://arxiv.org/abs/2502.20546 [已抓取]
  - 没找到同行评审的、专门证明 Rust orphan 规则的论文.

- **14. BIP 构造正确性**:
  - A. Basu, S. Bensalem, M. Bozga, J. Combaz, M. Jaber, T.-H. Nguyen, J. Sifakis, "Rigorous Component-Based System Design Using the BIP Framework", IEEE Software 28(3):41–48, 2011. DOI 10.1109/MS.2011.27 (DOI 未直接打开). EPFL 自存 PDF: https://infoscience.epfl.ch/record/170496/files/ieee-software.pdf?version=1 [已抓取, 已核对标题与作者]; HAL: https://hal.univ-grenoble-alpes.fr/hal-00722395 [仅搜索: 机器人拦截]
  - G. Gössler, J. Sifakis, "Composition for Component-Based Modeling", Science of Computer Programming, 2005 (以交互与优先级组合, "flexible composition" 保持无死锁, 支持构造正确): https://infoscience.epfl.ch/record/185043/files/SCICO.pdf?version=1 [已抓取; 期刊卷期与 DOI 未核]
  - S. Bliudze, J. Sifakis, "A Notion of Glue Expressiveness for Component-Based Systems", CONCUR 2008 (glue 算子保持行为等价; BIP 的 glue 与 SOS 可定义 glue 强表达力相同): https://verimag.univ-grenoble-alpes.fr/PEOPLE/Joseph.Sifakis/express-concur08-final.pdf [已抓取]
  - S. Bliudze, J. Sifakis, "The Algebra of Connectors — Structuring Interaction in BIP" (EMSOFT 2007; 期刊版 IEEE Trans. Computers 2008): https://verimag.univ-grenoble-alpes.fr/PEOPLE/Joseph.Sifakis/connalg.pdf [已抓取, 为 EMSOFT 版式]
  - 注: Baranov & Bliudze 2016 指出"BIP 具有通用 glue 的表达力"一说依据的命题有误 (arXiv 1608.03125) [仅搜索]

- **15. Chrome 扩展权限模型的形式化**: 没找到对 Chrome 权限 (manifest permissions) 本身做模型检验的工作; 最接近的是对扩展特权分离架构的形式化:
  - S. Calzavara, M. Bugliesi, S. Crafa, E. Steffinlongo, "Fine-grained Detection of Privilege Escalation Attacks on Browser Extensions", ESOP 2015 (类 JS 形式语言 + flow logic, 证明可靠性, 原型分析器 CHEN 针对 Chrome 扩展): https://www.dais.unive.it/~calzavara/papers/esop15.pdf [已抓取, 已核对标题与作者]
  - A. Guha, M. Fredrikson, B. Livshits, N. Swamy, "Verified Security for Browser Extensions", IEEE S&P (Oakland) 2011 (IBEX: 扩展策略的形式语义与静态验证; 调查发现大量 Chrome 扩展权限过度): https://www.microsoft.com/en-us/research/?p=160969 [已抓取]; 作者 PDF https://people.cs.umass.edu/~arjun/main/papers/guha-oakland2011.pdf [抓取返回 404, 链接失效]
