# D 组精读：系统与组件（D01、D04、D05、D09、D11、D12、D14）

日期：2026-12-13。文献见 [reading-list.md](../reading-list.md) D 组第 1、4、5、9、11、12、14 条，下载件在 `papers/D/`（索引 `papers/INDEX.md` 的 D-01a 至 D-14e）。对照对象是 `theories/` 的现有定理、[docs/properties/PROPERTIES.md](../../properties/PROPERTIES.md) 的 P1–P4，以及 [A 组综合](../close-reading-a/README.md) 里 P2 的各档（P2c、P2a、P2b、P2-tvc、Fresh、P2s）。

本文凡说"某定理已有"或"没有"，都在 `theories/` 里用 grep 核对过，核对记录在第 9 节。分级用四档：

- **已蕴含**：已有定理直接给出，或按构造成立。已有同形状具名定理的，标"已证"。
- **具名推论**：由现有定理几步可得，还没有写成定理。
- **模型扩展**：要先改模型。
- **不适用**：对方的保证针对的问题在演算里不存在，或者是相反的设计取舍。

## 0. 简短结论

1. **livepatch 的一致性模型与我们是同一族，粒度相同，取舍相反。** 它保证每个任务在安全点切换、任务内只用一个版本；我们保证每个 fiber 的一段生命只对着一个视图，这一半已经由 `fiber_step`（视图不变）和 `EPInv` 里的 `Corr`（依赖键上的操作项都对着视图里的 pid）给出，P2-tvc 只差把 `Unloading` 纳入。区别在全局：livepatch 允许新旧版本在不同任务里并存，换取服务不中断；我们每个键同时只有一个 pid（`wf_view`、`wf_disjoint`），换取全局一致，代价是依赖者必须重启，`reach_L5` 证明这一代价不可省。
2. **livepatch 的"迁移完成后旧代码无人使用"就是我们的 `withdraw_waits`、`unload_waits`，已证。** "转换可能无限期挂起"在我们这里不会发生，因为 `Bounded` 义务给了它缺的那一条：每个 fiber 有限步内到达安全点（第四轮审查后这一条由程序的有限性本身给出，不要 `Bounded`，`TermWF.termination_wf`）。
3. **eBPF 的 link 替换（钩子不变、程序换掉）在现有演算里不成立，并且有定理说明为什么：** `reach_L5` 说重启时锥内每个 Active 的依赖者都必须动。最接近 link 替换的是一个还没写的推论：在执行中途把组件表的一行换成 `CompR` 相关的一行，在途的 episode 继续跑旧的续延，新的 episode 用新程序体，两边一步对一步不可区分。它由 `run_init`（取两边同表，得到 `Rel γ γ`）加 `run_rel` 几行可得，是 `CatalogExtension.catalog_switch` 的"相关行"版本，也正是 kGraft 的惰性切换语义。
4. **Swift 的区域隔离与 Wasm 的 own/borrow 句柄，对应的是我们的拥有者与 pid 检查，但我们没有所有权转移。** "资源释放后不会再被调用"（Wasm Explainer 的三条保证之一）就是报告里已列的"撤回后无使用"，仍是具名推论。"声明过的依赖不会因解析失败出错"已证：`ProvCheck.checked_no_self_fail`。所有权在 fiber 之间转手、Swift 式的 transfer，模型里没有，属于模型扩展，P4 的状态交接会用到。
5. **BIP 保持的组合性质，我们都有对应，而且多数更强；BIP 没有提供一个我们缺的组合活性模型。** Gössler–Sifakis 的"无死锁组件的组合无死锁"（Corollary 1）对应 `summary_live` 的按行义务加 `Above` 无环；"个体无死锁"（Theorem 2，子图对前驱封闭）对应 `LiveLoc.v` 的 `local_progress`、`finitely_many_U`、`eventually_settled`，而且我们给的是"终将"，BIP 给的只是"存在一条续延"。BIP 能补给我们的只有两点：一是用"无可行回路"代替"秩"这种更细的结构条件（模型扩展，优先级低）；二是"两张满足义务的表合起来仍满足义务"可以写成一条具名推论，方便对外讲组合性。输入不停时的活性，BIP 也没有给。
6. **引用 BIP 要注意：** "BIP 的 glue 与通用 SOS glue 表达力相同"依据的命题（Bliudze–Sifakis 2008 Proposition 4）是错的，Baranov–Bliudze 2016 已经更正。

## 1. 读了什么，读到多深

| 编号 | 文献 | 深度 |
|---|---|---|
| D01 | SE-0414 Region based Isolation | 读了 Introduction、Motivation、Proposed solution、Isolation Regions（定义与合并规则）、Transferring Values、四类区域的分类；Weak transfers 以后的各节（闭包、KeyPath、async let 等）只看了标题 |
| D01 | SE-0337 增量迁移 | 读了 Introduction、Motivation、Proposed solution 与 Concurrency checking modes；`@preconcurrency` 的细节只扫读 |
| D01 | SE-0412 全局变量 | 全文（篇幅短） |
| D01 | 迁移指南 Data Race Safety | 读了 Data Isolation、Isolation Domains、Isolation Boundaries、Sendable、Flow-Sensitive Isolation Analysis；actor 与继承推断的例子扫读 |
| D04 | Linux livepatch 文档 | 全文（§1–7） |
| D04 | kpatch README | 全文 |
| D04 | kpatch Patch Author Guide | 读了 Patch analysis、kpatch vs livepatch、Patch upgrades、Data structure changes、callback 一节、shadow variable 一节、Data semantic changes、Init code changes；后半部分编译器相关的各节（inline、jump label、sibling call、符号版本）只看了标题 |
| D04 | kGraft 幻灯片两份（Pavlík 2014；Kosina 等 2014） | 全文（文字部分，图只有标题） |
| D05 | kernel.org eBPF syscall 文档 | 读了 `BPF_OBJ_PIN`、`BPF_PROG_ATTACH/DETACH`、`BPF_LINK_CREATE/UPDATE/DETACH`、`BPF_PROG_BIND_MAP`、NOTES；map 操作各条只扫读 |
| D05 | docs.ebpf.io `BPF_PROG_TYPE_EXT` | 全文（篇幅短） |
| D05 | docs.ebpf.io libbpf `bpf_link_update` | 全文（篇幅短，只有签名） |
| D09 | Burgess 2005 DSOM | 全文 |
| D09 | Bergstra–Burgess, Promise Theory（第二版） | 扫读：第 1.3 节的五条信条，第 6 章的组合律与条件承诺律（Law 1–6），第 14 章组件一章的定义 73–78。其余章节未读 |
| D11 | MDN Background scripts | 全文 |
| D11 | Extism "Plug-in System" | 全文（只有概念介绍） |
| D12 | Component Model Explainer | 读了开头、Importing resource types、Defining and exporting resource types、Component linking 开头、Factoring out shared code 结尾；Value types、名字与属性、虚拟化各节未读 |
| D12 | Goals.md | 全文 |
| D12 | Why the Component Model? | 全文 |
| D14 | Gössler–Sifakis 2005 | 读了 §1–4 全部定义、命题、定理与证明；§5 的例子扫读 |
| D14 | Basu 等 2011 | 读了引言、BIP 框架一节、设计流程、D-Finder 一节、结论；Dala 案例扫读 |
| D14 | Bliudze–Sifakis 2008（CONCUR） | 读了引言、§2（glue 定义、Lemma 1、Theorem 1）、§3 表达力定义、§4.1 的 Proposition 4–5；CCS/CSP/SCCS 的比较扫读 |
| D14 | Bliudze–Sifakis 2007（EMSOFT） | 只读了摘要与引言，扫了命题列表 |
| D14 | Baranov–Bliudze 2016 | 读了 §1–2、§3 的 Lemma 3.8、§4 的 Proposition 4.2–4.3 陈述、§6 结论；证明未细读 |

页码约定：PDF 的页码用 PDF 页；文中印有页码的（Basu 2011 的期刊页、Promise Theory 书的书页）同时给出印刷页。HTML 和 Markdown 文档按节名引用。

## 2. D04：livepatch、kpatch、kGraft

### 2.1 原文的定义与保证

**一致性模型的动机**（livepatch §3）。简单的修复"the function presents itself the same way to the rest of the system. In this case, the functions might be updated independently one by one." 复杂的修复则要求 "the affected unit (thread, whole kernel) need to start using all new versions of the functions at the same time. Also the switch must happen only when it is safe to do so, e.g. when the affected locks are released or no data are stored in the modified structures at the moment."

**按任务切换**（§3）："Patches are applied on a per-task basis, when the task is deemed safe to switch over. When a patch is enabled, livepatch enters into a transition state where tasks are converging to the patched state." 继承："An interrupt handler inherits the patched state of the task it interrupts. The same is true for forked tasks: the child inherits the patched state of the parent."

**安全点的判定**（§3）：首选睡眠任务的栈检查，"If no affected functions are on the stack of a given task, the task is patched."；其次是内核出口，"A task is switched when it returns to user space from a system call, a user space IRQ, or a signal."；idle 任务在 idle 循环里调用 `klp_update_patch_state()`；"(Note there's not yet such an approach for kthreads.)"

**转换的界与撤回**（§3）："Only a single patch can be in transition at a given time. A patch can remain in transition indefinitely, if any of the tasks are stuck in the initial patch state." 撤回："A transition can be reversed and effectively canceled by writing the opposite value to the /sys/kernel/livepatch/<patch>/enabled file while the transition is in progress. Then all the tasks will attempt to converge back to the original patch state."

**force 破坏保证**（§3）：写 force "clears TIF_PATCH_PENDING flag of all tasks and thus forces the tasks to the patched state"；"Removal (rmmod) of patch modules is permanently disabled when the force feature is used. It cannot be guaranteed there is no task sleeping in such module."

**移除的保证**（§5.5）："Module removal is only safe when there are no users of functions provided by the module. ... Only when the system is successfully transitioned to a new patch state (patched/unpatched) without being forced it is guaranteed that no task sleeps or runs in the old code."

**补丁栈**（§5.2 脚注 [1]）："functions might be patched multiple times. The ftrace handler is registered only once for a given function. Further patches just add an entry to the list (see field func_stack) of the struct klp_ops." 禁用时（§5.4）"The system starts using either the code from the previously enabled patch or even the original one." 累积补丁（§5.3）："All enabled patches might get replaced by a cumulative patch that has the .replace flag set." kpatch 指南 "Patch upgrades"："With the flag set, the kernel will load the cumulative patch and unload all existing patches in one transition." 下载件里没有单独的 "Atomic Replace & Cumulative Patches" 页，这部分只读到上面几句。

**kpatch 不保证正确性**（Patch analysis）："kpatch provides _some_ guarantees, but it does not guarantee that all patches are safe to apply. Every patch must also be analyzed in-depth by a human." README Limitations："Patches which change the way a function interacts with dynamically allocated data might be safe, or might not. It isn't possible for kpatch-build to verify the safety of this kind of patch."

**回调成对**（指南 callback 一节）："Generally pre-patch callbacks are paired with post-unpatch callbacks, meaning that anything the former allocates or sets up should be torn down by the former callback."（原文第二个 "former" 应为 "latter"。）失败时："a non-zero pre-patch callback status stops the current patch in progress. The kpatch-module is rejected, completely reverted, and unloaded."

**影子变量的释放**（指南 shadow variable 一节）："As long as these shadow variables were only accessed by the unloaded kpatch, they are be safe to release."

**初始化代码**（Init code changes）："Any code which runs in an `__init` function ... is problematic, as it may have already run before the patch was applied."

**kGraft**（Kosina 等，PDF 第 15–18 页；Pavlík，PDF 第 13、16 页）：问题是 "Replaced function changes semantics and subsequent calls rely on each other"；解法是 "We need to provide a consistent 'world-view' to each thread"，用 "'reality check' trampoline" 和 "Per-thread flag set on each kernel entry/exit"；"Once all processes have the 'new universe' flag set, patching is complete and trampolines can be removed"。被调者入口改成 JMP，"Callers are never patched"（Kosina PDF 第 13 页）。

以上全部是设计层面的声称，没有任何形式陈述。

### 2.2 问题 1：与 P2-tvc、Unloading、P1 的对照

**单元与版本。** livepatch 的单元是任务，版本是"补丁状态"；kGraft 叫 "universe"。演算里单元是 fiber 的一段生命（一次 `L-Begin` 到回到 `Inactive`），版本是视图 w 里的 pid。对应关系与 A 组 TVC 笔记相同：任务的"栈上没有受影响的函数"对应 fiber 处于 `Inactive`（视图为空）。

**任务内一致：已蕴含，P2-tvc 只差 Unloading。** livepatch 要求一个任务要么全用旧函数、要么全用新函数。演算里：

- `Ordering.fiber_step` 说 fiber 在安装期间视图不变（`Same` 的最后一条）。
- `Episode.EPInv` 对 `Loading`、`Active` 的 fiber 给出 `Corr`，其中 `co_op` 要求依赖键上的操作项 `UOp k p _ _` 满足 `lookup_view k w = Some p`。
- `wf_view` 说视图里的每个 (k, p) 都还绑定在 pid p 上；`ProvCheck.checked_no_self_fail` 说声明过的依赖永不以 `EUnresolved` 失败。

所以一段 `Loading` 或 `Active` 的生命里，每次依赖操作都打在视图那一版上。`Unloading` 期间不发新操作，撤销项 `UOp` 在 `undo_step` 里只在绑定 pid 仍等于 p 时才施加，否则跳过，所以也只碰同一版。P2-tvc 要做的就是把 `epl` 对 `Unloading` 的 `True` 换成同样的 `Corr` 条件（A 组综合第 2 节，难度"中"）。

**继承：已蕴含，而且更强。** livepatch 让中断与子任务继承父任务的状态。演算里子 fiber 在自己的 `L-Begin` 时重新解析视图，不从父亲继承；但每个键同时只有一个绑定，`wf_view` 又说所有已安装 fiber 视图里的 pid 都是当前绑定的 pid，所以父子在共同依赖的键上必然解析到同一个 pid。这不只对父子成立，对任意两个已安装 fiber 都成立。livepatch 只保证父子同版，不保证两个无关任务同版。

**全局：取舍相反。** livepatch 的转换期间，新旧两版函数同时在不同任务里运行，这是它服务不中断的来源。演算里同一时刻每个键只有一个 pid，新提供者在旧提供者撤回前连插入都不行（`wf_disjoint` 针对所有在场 fiber，`conflict` 拒绝 `O-Insert`）。于是"转换"在演算里是先排空再切换：

1. 提供者进入 `Unloading`，不再 `visible`，依赖者的 target 变成 ⊥；
2. 依赖者的在途迭代可以落地（`may_step`），但不能完成，只能 `L-Divert` 或 `L-Leave`；
3. 只要还有依赖者解析旧 pid，提供者什么也不撤销（`unload_waits`、`withdraw_blocked`）；
4. 所有依赖者回到 `Inactive` 后，提供者撤回，再重新加载，依赖者对着新 pid 重新开始。

这里第 3 步就是 livepatch §5.5 的移除保证："没有任务在旧代码里睡眠或运行，才可以卸模块"。演算里这是 `withdraw_waits`，已证，而且不存在 force 这种绕过守卫的输入。

**转换的界：我们多一条义务。** livepatch 承认转换可能无限期挂起，原因是某些任务永远到不了安全点（kthread 没有安全点）。演算里第 2 步的依赖者能到达安全点，靠的是 `Bounded`：程序有界，在途迭代有限步内走完。`summary_live` 在输入停止时给出终止与落定，不需要公平性。所以 livepatch 缺的那条正是我们的组件义务。

**一次只能有一个转换。** livepatch 用"同时只有一个补丁在转换"回避了多次转换交错。演算允许多个输入同时在途，`ReachTwice.two_inputs` 说明此时一个依赖者可能开始两次；单输入时 `ReachOnce.reach_L4` 证明每个 fiber 至多开始一次。livepatch 的限制对应 `reach_L4` 的单输入前提。

**撤回：只覆盖加载一侧。** livepatch 的转换可以中途反向。演算里加载中的 fiber 可以 `L-Divert`，累加器按恢复精确撤销（`recovery_exact`），对应"往回收敛"；但 `Unloading` 只能走向 `Inactive`，卸载一旦开始就不能取消，要撤回只能卸完再装。报告第 1.4 节把"更新可撤回"标为近似，这里补一句：卸载一侧不可撤回是自动机的设计。

**补丁栈与累积替换。** `func_stack` 让同一函数上叠多层补丁，禁用一层就回到下一层。演算里每个键至多一个绑定，没有提供者的栈；有栈结构的是每个 fiber 的累加器，撤销按后进先出恢复先前状态，这是 `recovery_exact` 的内容。累积补丁的"一次转换里卸掉全部旧补丁、装上新补丁"是批次原子，演算没有（报告 1.6 节"批次原子：缺失"）。

**回调成对、失败全退。** kpatch 的 pre-patch/post-unpatch 成对、回调失败则"completely reverted"，是演算的操作与逆（`UOp ... g`）加 `PFail`/`EOp` 后整段撤销。kpatch 把成对是否正确留给作者；演算在 `Revertible G`、`Covers G` 下证明撤销精确（`summary_recovery`）。影子变量"只被本补丁访问就可以安全释放"对应私有键：非依赖键只有拥有者能操作（`load_step` 的 `owner b = n` 分支），撤回时没有别人还挂着它（`NoMigration.withdraw_no_items`）。

**初始化与数据语义：设计上回避。** kpatch 的 init 代码问题来自"不重启而换代码"。演算的重载总是从程序体重新开始，不存在"init 已经跑过"的情况。数据语义变更（影子变量、引用计数语义改变）对应持久状态的迁移，是 P4。

**与 P1 的关系。** livepatch 的第一类修复"对外表现不变，可以逐个独立替换"正是 P1 的主张。`Subst.subst_one` 比较的是两次从头开始的执行；livepatch 和 kGraft 要的是执行中途换代码，在途的调用跑完旧函数，之后的调用进新函数。这可以由现有定理几行得到：

- 先取 `prog1 = prog2 = prog`，由 `compr_refl` 与 `run_init` 得 `Rel γ γ`（γ 为 prog 下的任一可达状态）；
- 再对 prog 与换了一行的 prog' 用 `run_rel`，从 `Rel γ γ` 出发。

在途 fiber 的续延存在状态里（`Loading P`），两边相同；新的 `L-Begin` 读的是新表的程序体。结论是"先在 prog 下走 ls1，再在 prog' 下走 ls2"与"一直在 prog 下走 ls1 ++ ls2"一步对一步相关。这是 `CatalogExtension.catalog_switch` 的推广：后者要求旧切片上的行逐字相等，这里只要求 `CompR`。前提与 `subst_one` 相同（R 自反、每个操作与自身相关，`subst_one_wb` 的情形自动满足）。代价也相同：只覆盖同形状的程序。

### 2.3 分级

| 对方的保证 | 我们的对应 | 分级 |
|---|---|---|
| 任务内只用一个版本 | `fiber_step` + `EPInv`/`Corr`（Loading、Active）；Unloading 部分即 P2-tvc | Loading/Active **已蕴含**；Unloading **具名推论**（P2-tvc） |
| 子任务、中断继承父任务的版本 | 每键一个绑定 + `wf_view`：任意两个已安装 fiber 在共同键上同 pid | **已蕴含**（更强） |
| 转换完成后旧代码无人使用（不 force 时） | `withdraw_waits`、`unload_waits`、`withdraw_blocked` | **已证** |
| 转换可能无限期挂起（反面） | `summary_live`：输入停止后终止并落定，靠 `Bounded`（第四轮审查后只靠有上界的秩） | **已证**（我们更强） |
| 一次只有一个转换 | `reach_L4` 的单输入前提 | **已证**（作为前提出现） |
| 转换可中途反向 | 加载侧：`L-Divert` + `recovery_exact`；卸载侧不可撤回 | 加载侧**已蕴含**；卸载侧**不适用**（设计） |
| 补丁栈、多版本并存 | 每键一个绑定，`wf_disjoint` | **不适用**（相反取舍） |
| 累积替换一次转换完成 | 批次原子 | **模型扩展** |
| 回调成对、失败全退 | `summary_recovery` | **已证**（对方只是约定） |
| 影子变量只被本补丁访问则可释放 | 私有键 + `withdraw_no_items` | **已蕴含** |
| 等价修复可逐个替换，执行中途切换 | `run_init`（同表）+ `run_rel`；`catalog_switch` 的相关行版本 | **具名推论**（中途换表，几行） |
| 数据语义迁移 | P4 | **模型扩展** |

## 3. D05：eBPF 程序替换

### 3.1 原文

**link 替换**（syscall 文档 `BPF_LINK_UPDATE`）："Update the eBPF program in the specified link_fd to new_prog_fd." 文档到此为止，没有"atomic"一词，也没有写 `BPF_F_REPLACE`/`old_prog_fd` 的比较交换语义。libbpf 页只给出签名 `int bpf_link_update(int link_fd, int new_prog_fd, const struct bpf_link_update_opts *opts);`，同样没有语义。阅读清单把 cmpxchg 式语义归于 Nakryiko 的补丁，那份补丁只在搜索结果里见过，没有读到。所以"原子替换"在本次读到的材料里**没有出处**，下文只用"link 不变、程序换掉"这一层。

**强制断开**（`BPF_LINK_DETACH`）："Forcefully detach the specified link_fd from its corresponding attachment point."

**生命周期**（NOTES）："An eBPF object is deallocated only after all file descriptors referring to the object have been closed and no references remain pinned to the filesystem or attached (for example, bound to a program or device)." `BPF_PROG_BIND_MAP`："The map identified by map_fd is bound to the program identified by prog_fd and only released when prog_fd is released."

**freplace**（docs.ebpf.io，Usage）："Global functions are verified individually by the verifier based on their types only. Hence the global function in the new program which types match older function can safely replace that corresponding function." 限制（Note）："The verifier allows only one level of replacement. Meaning that the extension program cannot recursively extend an extension." 挂接（Attachment）："Program extensions are attached via a BPF link."

### 3.2 问题 2a：link 替换与我们的重载

**我们的重载是 Recreate。** `O-Restart n` 把 `Loading` 或 `Active` 的 fiber 直接转为 `Unloading`（`restart_shape`），之后按 2.2 节的四步排空、撤回、重建。`ReachTight.reach_L5` 证明：从落定状态重启 n0 时，实际波及集 `ConeA`（n0、依赖它所绑定键的 fiber、它们的孩子，递归）里每个 Active 的 fiber，在任何走到静止的生命周期执行里都必须动。所以"钩子不变、依赖者感觉不到"的 link 式替换，在现有演算里**被定理排除**，不只是没有陈述。

**link 式替换对应什么。** link 是一个稳定的挂接点，程序可以换。演算里的稳定物是键与绑定，程序在组件表里。最接近的操作是 2.2 节末尾的"中途换表"推论：表的一行换掉，绑定、pid、依赖者都不动，在途 episode 跑完旧续延，新 episode 用新程序。它与 link 替换有两处不同：

- 换掉的是"下一次加载时运行什么"，已经 `Active` 的 fiber 不会重跑新程序体。要让新程序生效，还得重启它，这时又回到 `reach_L5`。link 替换后的下一次事件直接进新程序；演算里对应的是反应处理器：`O-React` 每次按表查 `reacts` 并 spawn 新 fiber，所以换掉处理器组件的行以后，下一次反应就用新程序。这一点与 eBPF 最像，因为 eBPF 程序本来就是"每个事件跑一次"。
- 不可区分要求 `CompR`（同形状、操作相关）。eBPF 的 freplace 只要求类型匹配，安全性只到验证器的内存安全，不涉及行为等价。我们的 P1 是行为层的。

**引用计数式生命周期：已证。** eBPF 对象在仍被引用（fd、pin、挂接、绑定）时不释放，对应"被使用者不卸"：`withdraw_waits`、`unload_waits`。`BPF_LINK_DETACH` 的强制断开与 livepatch 的 force 同类，演算里没有对应输入。

**freplace 只允许一层**：演算里也没有"替换的替换"，表的一行就是一行。这条不需要对应。

### 3.3 分级

| 对方的保证 | 我们的对应 | 分级 |
|---|---|---|
| link 不变、程序替换（依赖者无感） | 被 `reach_L5` 排除；最接近的是中途换表推论 | 无感替换**不适用**（相反取舍，有定理）；中途换表**具名推论**；真正的热替换规则（O-Upgrade）**模型扩展** |
| 替换后下一个事件用新程序 | 换处理器组件的行后，下一次 `O-React` 用新程序 | **具名推论**（与中途换表同一条） |
| 原子性（cmpxchg） | 本次材料无出处 | 未核实，不分级 |
| 仍被引用的对象不释放 | `withdraw_waits`、`unload_waits` | **已证** |
| freplace：类型匹配即安全替换 | P1 是行为层的 `CompR`；类型层的安全由 WF 与 `checked_no_self_fail` 给出 | **已蕴含**（我们的更强） |

## 4. D01 与 D12：Swift 的区域隔离，Wasm 的资源句柄

### 4.1 原文

**Swift 的总保证**（迁移指南 Data Race Safety 开头）："The Swift 6 language mode eliminates these problems by preventing data races at compile time." Isolation Domains 一节："Mutable state can only be accessed from one isolation domain at a time. You can pass mutable state from one isolation domain to another, but you can never access that state concurrently from a different domain. This guarantee is validated by the compiler."

**区域**（SE-0414 Isolation Regions / Definitions）："An *isolation region* is a set of non-`Sendable` values that can only be aliased or reachable from values that are within the isolation region." Proposed solution 一节的形式定义：x 与 y 在点 p 同属一个区域，当 "1. $x$ may alias $y$ at $p$. 2. $x$ or a property of $x$ might be referenceable from $y$ via chained access of $y$'s properties at $p$."

**转移**（SE-0414 Transferring Values and Isolation Regions）："an isolation region can be passed across isolation boundaries, but an isolation region can never be accessed by multiple isolation domains at once." "During the execution of $f$, the only way to reference $v$ or any value in the same region as $v$ is through the parameter bound to $v$ in the implementation of $f$. This deep structural isolation guarantees that values in a region cannot be accessed concurrently." 任务区域（Task Isolated Regions）："values within the task isolated region cannot be transferred out of the task"。

**全局变量**（SE-0412 Proposed solution）："require every global variable to either be isolated to a global actor or be both: 1. immutable 2. of `Sendable` type"。逃生口 `nonisolated(unsafe)`："this will disable static checking of data isolation for the global variable"。

**增量迁移**（SE-0337 Proposed solution）："In Swift 6 mode, all code will be checked completely for missing `Sendable` conformances and other concurrency violations, with mistakes generally diagnosed as errors unless downgraded by `@preconcurrency`."

**Wasm 句柄**（Explainer, Importing resource types）："`own` handles imply unique ownership of the `resource` they point to. When an `own` handle is passed to `resource.drop`, the pointed-to resource is destroyed." borrow："`borrow` handles imply that *someone else* owns this resource and that `resource.drop` does *not* destroy the resource. ... However, to avoid use-after-free, `borrow` handles *do* have a trap-enforced ABI calling convention where, until the end of the call, the caller *must not* drop any of their lent handles and, by the end of the call, the callee *must* have dropped all of their borrowed handles." 句柄表："handles are represented as `i32` indices into a *per-component-instance* handle table that is maintained by the wasm runtime and *not* directly accessible to the module"；"the `i32` parameter must refer to a valid handle table element of the right type or else there is a trap"；drop 之后 "the `i32` index is marked invalid but available for subsequent reuse (which is safe because the handle table is per-component-instance)"。

**定义与转移所有权**（Defining and exporting resource types）："the component defining the resource type (and only that component) can use two ABI built-ins"（`resource.new`、`resource.rep`）；"Component validation requires the given `type` index to be a resource type that was defined in the same component, ensuring that components are always able to encapsulate the construction and representation of their own resource types."；返回 own 句柄时 "the wasm runtime removes the `own` handle from the callee's handle table and adds it to the caller's handle table, thereby *transferring* ownership from the callee to the caller." 三条保证："the `$ptr` value passed to `read` actually came from `open`"；"`free($ptr)` will be called when the owner drops their handle to the resource"；"`read($ptr)` won't be called after `free($ptr)`"。

**隔离**（Goals.md 第 3 条）："Support fine-grained sandboxing, where a single application can be composed of multiple components that each encapsulate their own Core WebAssembly memory and table state"。Explainer, Factoring out shared code："the Component Model supports both **shared-nothing** (component) linking and **shared-everything** (module) linking"。Why the Component Model?："a component may not export a memory and thus it cannot indirectly communicate to others by writing to its memory and having others read from that memory."

**非目标**（Goals.md, Non-goals 第 2 条）：组件模型不解决 "deployment and live upgrade / dynamic reconfiguration" 和 "persistence and storage"。

### 4.2 问题 2b：与私有键、pid 检查的对照

**数据竞争：模型内平凡。** 演算每一步原子，没有并发访问，所以 Swift 的总保证在模型内是平凡的（报告 1.8 节已有此条）。有意义的对应是"谁能碰哪份状态"，这一层两边可以逐条比：

| Swift / Wasm | 演算 |
|---|---|
| 区域：只能经区域内的值到达 | 绑定：只能经声明（依赖）或拥有（私有）到达。`load_step` 对 k 的操作，k 是依赖时经视图解析，否则只在 `owner b = n` 时可用，其余以 `EUnresolved` 失败 |
| 只有定义资源类型的组件能 `resource.new` | 只有在 `provs` 里声明了 k 的组件能 `PProvide k`（否则 `EConflict`）；`wf_bind`：每个绑定的拥有者可以提供该键并持有撤回项 |
| 句柄无效则 trap | pid 不符则 `EUnresolved`；声明过的依赖在可达状态里永不触发（`checked_no_self_fail`） |
| 句柄表按实例，索引可复用 | pid 全局，取自计数器 `next`，永不复用（`wf_pids` 加 `bump`，没有具名引理） |
| borrow：调用期间出借方不得 drop，trap 强制 | 依赖：依赖者安装期间提供者不得撤回，以阻塞强制（`withdraw_blocked`） |
| "read 不会在 free 之后被调用" | "撤回后无使用"：`withdraw_waits` + `withdraw_no_items` + pid 检查 + 新 provision 取新 pid |
| own 转移：被调方表中移除、加入调用方表 | 没有：绑定的拥有者在 `PProvide` 时定下，之后不变 |
| Swift 的 transfer：发送后调用方不得再用 | 没有 |
| 全局变量必须隔离或不可变 | 演算没有环境全局状态，一切状态都在带拥有者的绑定里，按构造成立 |
| `nonisolated(unsafe)`、`@preconcurrency` 逃生口 | Cordis 的 `resource` 原语逃出模型；LOCALITY 的 U 外不受义务约束 |

**强制方式的差别。** Wasm 对违规者 trap，Swift 在编译期拒绝；演算对撤回者阻塞，对越权操作者以失败结束它的这段生命。Swift 的静态一侧在我们这里也有：`ProvCheck` 的 `ProvOK` 判断是按组件检查的语法判断，过了检查就不会 `EUnresolved`，动态检查留作兜底。这与 Swift"静态检查为主、动态隔离为辅"的分工一致。

**借用的范围。** Wasm 的 borrow 只在一次调用内有效；演算的依赖在依赖者整段安装期间有效。前者短，所以可以要求出借方等待（实际是禁止 drop）而不损失太多；后者长，所以必须配合"依赖者能离开"的活性义务，否则提供者永远撤不回。这就是 `held` 守卫与 `Bounded` 必须一起出现的原因。

**shared-nothing 与共享状态。** Wasm 组件之间不共享内存，所以不需要交换律之类的服务义务。演算的服务是共享可变的，合流与恢复精确都要服务层义务（`ConfHyps`、`Revertible`）。报告第 2 节已经指出这一点：Wasm 选择 shared-nothing，正是为了避开这个代价。组件模型又明说动态重配置与持久化是非目标，所以它在生命周期一维上没有可对照的保证。

**所有权转移是模型扩展。** 拥有者不变是现在许多定理的前提之一（`value_moves` 的陈述，`wf_bind` 里拥有者持有撤回项）。P4 的状态交接（旧版本把一份私有状态交给新版本）需要类似 own 转移的操作：一个 provision 从一个 fiber 的累加器移到另一个 fiber 的累加器，同时改绑定的 `owner`。撤销精确要重新陈述，因为撤回项跟着移走了。

### 4.3 分级

| 对方的保证 | 我们的对应 | 分级 |
|---|---|---|
| 无数据竞争 | 每步原子 | **已蕴含**（模型内平凡） |
| 状态只能经区域内或拥有关系到达 | `load_step` 的解析规则；`value_moves`（单步） | 单步**已证**；整段的"权威上界"**具名推论** |
| 只有定义者能构造资源 | `PProvide` 只限 `provs`；`wf_bind` | **已证** |
| 无效句柄 trap | `checked_no_self_fail`：声明的依赖永不 `EUnresolved` | **已证**（在 `ProvOK` 检查下） |
| 释放后不再调用 | 撤回后无使用 | **具名推论**（报告已列，pid 不复用也要一条引理） |
| borrow 期间不得 drop | `withdraw_blocked` | **已证** |
| own / transfer 转移所有权 | 无 | **模型扩展**（P4 交接需要） |
| 全局变量隔离 | 无环境全局状态 | **已蕴含**（按构造） |
| shared-nothing 隔离 | 共享状态加服务义务 | **不适用**（相反取舍） |

## 5. D11：WebExtensions 后台脚本与 Extism

### 5.1 原文

MDN 开头："Non-persistent (which are also known as event pages) – loaded only when needed to respond to an event and unloaded when they become idle. However, a background page does not unload until all visible views and message ports are closed." 但 "Unload background scripts" 一节又说："Message ports cannot prevent an event page from shutting down. If an extension uses message passing, the ports are closed when the event page idles." 两处关于端口的说法互相矛盾，文档没有解释。

监听器（Add listeners）："Listeners must be registered synchronously from the start of the page." "Do not register listeners asynchronously, as they will not be properly triggered."

状态与崩溃："Data should be persisted periodically to not lose important information if an extension crashes without receiving runtime.onSuspend." "persisting data should be preferred rather than relying on runtime.onSuspend. It doesn't allow for as much cleanup as may be needed and does not help in case of a crash." 崩溃后（开头的 Note）："persistent background scripts running at the time of the crash are reloaded automatically"；"non-persistent background scripts ... are not reloaded. However, they are restarted automatically when Firefox calls one of their WebExtensions API events listeners."

Extism 全文唯一的保证性语句："WebAssembly also helps ensure that these plug-ins cannot harm your application accidentally or maliciously through various sandboxing techniques." 没有生命周期、依赖或替换方面的说法。

### 5.2 对照

- **视图未关闭时不卸载**：与 `held` 同形，但 MDN 自相矛盾，端口又不算。我们的守卫是定理（`withdraw_waits`）。
- **监听器必须同步注册，否则唤醒时丢事件**：演算的反应处理器是组件的静态声明（`Component.reacts`），`O-React` 按表查，不存在"异步注册的处理器在唤醒后丢失"的情况，按构造成立。动态登记的监听器建模为服务（`Services/Listeners.v`），分发不在模型内，这一半属于 P3。
- **全局变量不可依赖、要自己存**：核心演算没有持久状态（`NoMigration.withdraw_initial`），属于 P4。
- **崩溃时 onSuspend 不保证执行**：演算没有崩溃，撤销项总会执行。崩溃丢状态是报告 1.2 节已列的模型外项。持久脚本崩溃后自动重载对应监督者（`Ext/Supervisor.v` 的 `sup_agree`：重启次数与时机不影响终态）。
- **懒激活**：报告 1.10 节已列为模型外。

| 对方的保证 | 我们的对应 | 分级 |
|---|---|---|
| 视图、端口未关闭时不卸载 | `withdraw_waits` | **已证** |
| 顶层同步注册的监听器在唤醒时有效 | `reacts` 静态声明 | 静态处理器**已蕴含**；动态登记的投递**模型扩展**（P3） |
| 状态需自行持久化 | 无持久状态 | **模型扩展**（P4） |
| 崩溃后自动重载 | `sup_agree` | **已证**（不含丢状态） |
| 空闲卸载、按需加载 | 懒激活 | **模型扩展** |
| Extism 沙箱 | 无可比的陈述 | **不适用** |

## 6. D09：承诺理论

### 6.1 原文

Burgess 2005 的三条要求：

- Requirement 1 (Autonomy)，第 99 页："No agent can force any other agent to accept or transmit information, alter its state, or otherwise change its behaviour."
- Requirement 2 (Cooperative promise rule)，第 103 页："For two agents to guarantee the same promise, one requires a special type of promise: the promise to cooperate with neighbouring agent-nodes, about basic promise themes."
- Requirement 3 (Acceptance/usage promise rule)，第 104 页："Autonomy requires an agent to explicitly accept a promise that has been made, when it will be used to derive a dependent promise."

Definition 1，第 99 页："A promise is assumed to be always kept." Definition 2 (Broken promise)，第 100 页："A promise of χ1 from agent n1 to agent n2 is said to be broken if there exists another promise from n1 to n2, of χ2, in which χ1 ≠ χ2." 依赖的三件套（§5.4，第 104 页）：提供方的承诺、使用方的接受承诺、以及"A conditional promise from n2 → n3 to uphold p2 iff p1 is both present and accepted"。结论（第 107 页）："A number of theorems can be proved about promises (elsewhere)." 本文本身没有定理。

书（Bergstra–Burgess，第二版）的信条（§1.3，书第 3 页，PDF 第 19 页）："1. Agents are autonomous. They can only make promises about their own behaviour. No other agent can impose a promise upon them." 条件承诺（Definition 30，书第 78 页）记作 A1 —b|X→ A2。Law 3（书第 79 页）："If a promise with body S is provided subject to the provision of a pre-requisite promise of body b, then the provision of the pre-requisite by the same agent is completely equivalent to the unconditional promise being made"。Law 6（书第 85 页）："Once a promise is broken or otherwise enters one of its end states (invalidated, expired, etc), its life-cycle is ended, and further intentions about the subject must be described by new promises."

组件一章（第 14 章）：Definition 73（书第 193 页）"A standalone or independent component is an agent that makes only unconditional promises."；Definition 74 "A dependent component is an agent that makes one or more conditional promises."；Definition 77（书第 197 页）"Two components C1 and C2 are interchangeable, i.e. equivalent with one another, relative to an agent A, if and only if every promise made by C1 and used by A is identically made by C2, or vice versa."；Definition 78（书第 198 页）"A component is compatible with another if its ± promises can form all the same bindings with neighbouring components, without necessarily preserving all promised details."；§14.5.4："if one wants status quo, the correct term should be interchangeability, as a new component might be compatible but still not function in the same way."

### 6.2 对照

承诺理论是建模方法，不是一组可证的保证；它的"自治"是公理，"承诺总被遵守"是初始假设。能对照的是它的公理在演算里是否按构造成立：

- **自治**（Requirement 1、信条 1）：一个插件改不了别人的状态。演算里绑定的值只被声明或提供该键的 fiber 改动（`value_moves`，单步），私有键只有拥有者能碰。依赖者能操作提供者导出的键，这对应承诺理论里提供方"承诺了"该服务、依赖方"接受"了它，不算违反自治。整段执行上的版本是报告已列的"权威上界"具名推论。
- **接受承诺**（Requirement 3）：依赖必须显式声明。演算里组件的 `deps` 就是接受承诺，`begin_requires_deps` 说 fiber 只对着声明过并已由 Active 提供者绑定的键开始。按构造成立，已证。
- **条件承诺的消解**（Law 3）：一个组件的提供以它的依赖为条件，依赖兑现后它的提供成为无条件的。演算里终态的 Active 集合是这组条件承诺的最小不动点（`Confluence.fix_unique`、`active_iff`，`Predict.predict_settled`）。已证。
- **独立组件与依赖组件**（Definition 73、74）：即 `deps = []` 与否。
- **承诺终结后只能立新承诺**（Law 6）：撤回的 provision 不会复活，再提供取新 pid。由 `wf_pids` 与 `bump` 可得，没有具名引理。
- **可互换**（Definition 77）：相对观察者 A，A 用到的承诺两边相同。这是 P1 的形状，只是层次不同：承诺理论比较的是声明，`CompR` 要求声明相同（deps、provs、reacts）且程序体行为相关。`subst_one` 已证同形状版。
- **相容**（Definition 78）：能形成同样的绑定，细节可以不同。对应"deps 与 provs 相同"。在无失败、`TotalProv` 之下，终态的 Active 集合只由声明决定（`predict_settled`），所以相容的两个组件给出相同的激活模式；行为可以不同，这正是书里说的"相容不等于可互换"。这条推论现在没有单独写出。
- **破约**（Definition 2）：同一个主体对同一对象许下两个不同承诺。演算里没有对应，提供冲突（两个组件提供同一键）是两个主体之间的事，由 `conflict` 拒绝。

| 对方的原则 | 我们的对应 | 分级 |
|---|---|---|
| 自治：别人改不了我的状态 | `value_moves`（单步）、私有键 | 单步**已证**；整段**具名推论** |
| 依赖须显式接受 | `deps`、`begin_requires_deps` | **已证** |
| 条件承诺的消解 | `fix_unique`、`predict_settled` | **已证** |
| 终结的承诺不复活 | pid 不复用 | **具名推论** |
| 可互换（相对观察者） | `subst_one` | **已证**（同形状） |
| 相容 ⇒ 同样的绑定 | `predict_settled` 只读声明 | **具名推论** |
| 破约的定义 | 无对应 | **不适用** |

## 7. D14：BIP

### 7.1 原文

**两类规则**（Gössler–Sifakis 2005 §2.3，PDF 第 6 页）："Composability rules allowing to infer that, under some local conditions, a component property will remain valid after composition. ... Composability is essential for incremental system construction. It means stability of component properties across integration (when its environment changes by adding or removing components)." "Compositionality rules allowing to infer overall system properties from its components' properties. Existing compositionality results deal mainly with preservation of safety properties [19,10,9]. Compositionality results for progress properties are essential for the correctness of reactive systems."

**增量性**（§2.4，PDF 第 7 页）："Incrementality means that models can be constructed by adding or removing components and that the result of the construction is independent of the order of integration. Associative and commutative composition operators allow incrementality."

**组合算子**（Definition 9，PDF 第 15 页）：积的转移加上两条优先规则，"maximal progress priority rule" 与 "completeness priority rule"。"The use of restriction may introduce deadlocks in the product of deadlock-free components while deadlock-freedom is preserved by using priorities"（PDF 第 15–16 页）。Proposition 3（PDF 第 16 页）："∥ is a total, commutative and associative operator."

**全局无死锁**（PDF 第 17–18 页）：Definition 10，无死锁即"it has no sink states"。Proposition 4 (Composability)："Deadlock-freedom is preserved by priority orders"。Proposition 5 (Compositionality)："if (B1, ≺1) and (B2, ≺2) are deadlock-free then (B1, ≺1)∥(B2, ≺2) is deadlock-free"。Corollary 1："Any system obtained by composition of deadlock-free components is deadlock-free."

**交互安全**（Definition 11，PDF 第 18 页；Theorem 1，PDF 第 20 页）："A system is interaction safe if its dependency graph has a non-empty finite sub-graph G such that G contains all its predecessors, any component in G is deadlock-free, and there is no feasible non-trivial elementary circuit in G." 依赖图是组件节点与交互节点的二部图，"可行"由状态谓词 D(γ) 与各组件的不完整状态谓词共同判定。

**个体无死锁**（Definition 13，PDF 第 21 页）："a component k ∈ K is deadlock-free in S[K] if for any run σ of S[K] and any prefix σn of σ, there exists a run σ′ such that σnσ′ is a run of S[K], and some interaction of σ′ contains an interaction of k." Theorem 2（PDF 第 22 页）：k 无死锁，若依赖图有有限子图 G，"(1) k is a node of G, (2) G contains all its predecessors, all its components are deadlock-free, and it has no feasible non-trivial elementary circuit, (3) all components in G are controllable with respect to IM[K], and (4) for any c ∈ C[K], |c| ⩽ 2, that is, all interactions between components are binary."

**glue 保持等价**（Bliudze–Sifakis 2008, Lemma 1，PDF 第 5 页）："Glue operators preserve ready simulation and bisimulation, i.e. B1 R B′1 implies, gl(B1, B2, . . . , Bn) R gl(B′1, B2, . . . , Bn)"；"The simulation preorder is preserved by positive glue operators." Proposition 4（PDF 第 12 页）："IM is strongly equivalent to the set of all positive glue operators, whereas BIP is strongly equivalent to the set of all glue operators."

**更正**（Baranov–Bliudze 2016，第 1 页）："the often encountered informal statement: 'BIP possesses the expressiveness of the universal glue' (or its equivalent in slightly different formulations) is based on an erroneous proposition in previous work [5, Proposition 4]." 原因（第 2 页）："This definition guarantees that applying a priority model does not introduce deadlocks in the otherwise deadlock-free system. However, such deadlocks can be introduced by certain operators respecting BIP-like SOS." Lemma 3.8（第 5 页）："A state q ∈ ∏ Qi is a deadlock in πγ(B1,...,Bn) if and only if it is a deadlock in γ(B1,...,Bn)." Proposition 4.2（第 6 页）："If π has cycles, then the operator o cannot be realised by any hierarchical composition of BIP glue operators."；Proposition 4.3（第 7 页）：π 无环时可以由层次组合实现。

**连接子代数**（Bliudze–Sifakis 2007 摘要）：语义"induces on connectors an equivalence relation which is not a congruence as it is not stable for fusion."

**工具与流程**（Basu 等 2011）：第 41 页，BIP 是"tractable, guaranteeing correctness by construction and thereby avoiding monolithic a posteriori verification as much as possible"；第 44 页，"The transformations are 'correct by construction' because the obtained BIP models are observationally equivalent to the original model. In particular, they preserve the application software's safety properties."；第 45 页，D-Finder "uses sufficient conditions to ensure the preservation of invariants when new interactions are added during the component construction process"；第 47 页，"When the validity of a property is established for a model, the property holds for all the models obtained by transformation."

Gössler–Sifakis 2005 的结果是纸面证明，Basu 2011 是工具加案例。没有机械化证明。

### 7.2 问题 3：BIP 保持什么，是否给出我们缺的组合活性

**BIP 的"无死锁"比我们的活性弱。** BIP 的无死锁只是"没有汇点状态"。演算里编排输入总是可用的，这个意义下的死锁根本不会发生；我们证的是更强的东西：输入停下后生命周期步终止，且静止即落定（`summary_live`）。

**全局：已证，形状相同。** Corollary 1 的结构是"局部条件推出组合后的全局性质"。`summary_live` 的义务 `Obligations` 也是这个结构：`Bounded` 按行给，秩沿 `Above` 递增（第四轮审查后 `Obligations` 不含 `Bounded`）。秩是全局的，但它存在当且仅当 `Above` 在表上无环（`Progress.v` 的 `Hwf` 正是 `Above` 的良基性），这是一个结构条件，与 BIP Theorem 1 的"依赖图无可行回路"同类。我们的守卫不引入死锁，靠的是 `Waits.v` 的 `waits_above`、`rank_progress`：被挡住的 fiber 等的总是秩更高、能走一步的 fiber。这与 BIP"优先级只在更高者可行时才屏蔽"（Baranov–Bliudze Lemma 3.8）是同一条设计原则。

**个体：已证，而且更强。** BIP Theorem 2 要求子图 G 包含其全部前驱，结论是"存在一条续延让 k 参与"，是可能性。`LiveLoc.v` 有三层：

- `local_progress`：pb 向上封闭（键的使用者、被 spawn 的组件）时，pb 已落定，或者 pb 自己有一个 fiber 能走生命周期步。这对应 BIP 的个体无死锁，但不需要 BIP 的可控性与二元交互两条前提。
- `finitely_many_U`：U 向下封闭时，不需要公平性，U 在任何执行里只走有限步。
- `eventually_settled`：U 双向封闭、对 U 公平时，U 终将落定，并且之后一直落定（`settles_for_good`）。

前两条合起来已经蕴含 BIP 意义的可能性版本：只走 U 的步，就能把 U 带到落定。第三条是"终将"，比 BIP 强。封闭方向也对得上：BIP 的"前驱"是 k 等待的那些组件。演算里加载等提供者（向下），卸载等依赖者（向上），所以要双向封闭；`LiveLoc.v` 的文件头说明了每一层用到哪个方向。

**组合与增量：已证，而且是动态版本。** Proposition 3 的结合交换律给出"组合结果与集成顺序无关"。我们的 `summary_static`、`dynamic_agree` 更强：不仅静态组装与顺序无关，动态执行中任意的插入、撤除、重启历史，只要幸存插件序列相同，终态就一致。D-Finder 的"加交互时复用不变式"对应 M1（`Locality.add_keeps`、`add_frame`）与 `OpenWorld.v`：加一个插件不改变已有插件的结果。

**等价的同余：已证同形状版。** Bliudze–Sifakis Lemma 1 说 glue 算子保持强双模拟与 ready simulation。`Subst.step_rel`、`run_rel` 是同一形状：表的一行换成 `CompR` 相关的一行，整个系统的执行一步对一步相关。演算本身就是一个固定的 glue。Lemma 1 只讲强等价，不讲带内部步的弱等价，所以它对 P1 的不同形状版（A 组综合的 S1、S2）没有帮助。连接子代数里"交互等价不是同余"提醒我们：等价关系是否稳定于组合，必须单独证明，不能从定义上默认。`Subst.v` 已经证了。

**变换保持性质：有对应。** Basu 的"变换得到观察等价的模型，所以保持安全性质"对应 `TwoPhase.v`：两段式运行时的每一步投影为演算的一步（`rstep_sim`），所以安全、活性、恢复三层对它成立（`rrun_reachable`、`rt_live`）。

**BIP 能给我们什么。** 只有两点，都不大：

1. **比秩更细的结构条件。** BIP Theorem 1 允许依赖图有回路，只要回路不可行（D(γ) 为假）。我们要求 `Above` 无环，于是组件不能递归 spawn 自己，也不能出现"c 提供 c′ 依赖的键、c′ 又 spawn c"这样的环。若有需要，可以仿照 BIP 用状态谓词判定"回路上的等待不能同时成立"来放宽。这是模型扩展，目前看不到 Cordis 有这种需求，优先级低。
2. **组合形式的具名推论。** 现在 `summary_live` 对一整张表陈述。可以补一条：两张表在各自的组件上满足义务，提供的键不相交，合起来 `Above` 仍无环，则合表满足义务。证明只是把两个秩拼起来。它不增加数学内容，但能让"组合活性"在对外表述里有一个和 BIP Corollary 1 对应的句子。

**我们真正缺的组合活性，BIP 也没有。** 报告 2.2 节说的缺口是输入不停时的活性："某个 fiber 的等待不会被无限推迟"需要公平性或每次输入后的步数界。BIP 的个体无死锁只是可能性，并且对一个封闭系统陈述，没有外部输入流，所以不能借来。

### 7.3 分级

| BIP 的结果 | 我们的对应 | 分级 |
|---|---|---|
| Corollary 1：无死锁组件的组合无死锁 | `summary_live`（按行义务 + `Above` 无环） | **已证**（更强） |
| 优先级不引入死锁（Prop. 4；Lemma 3.8） | `waits_above`、`rank_progress`、`progress_reachable` | **已证** |
| 组合结合交换，结果与集成顺序无关（Prop. 3） | `summary_static`、`dynamic_agree` | **已证**（动态版，更强） |
| 交互安全（Theorem 1） | 演算没有多方交互 | **不适用** |
| 无可行回路的结构条件 | `Above` 无环（更粗） | 放宽为**模型扩展** |
| 个体无死锁（Theorem 2） | `local_progress`、`finitely_many_U`、`eventually_settled` | **已证**（更强） |
| glue 保持双模拟（Lemma 1） | `step_rel`、`run_rel` | **已证**（同形状） |
| 加交互时不变式保持（D-Finder） | `add_keeps`、`add_frame`、`OpenWorld.v` | **已证** |
| 变换保持观察等价 | `TwoPhase.rstep_sim` | **已证**（针对两段式运行时） |
| 两张满足义务的表合起来仍满足义务 | 无 | **具名推论** |
| BIP 等于通用 glue | 原命题有误（Baranov–Bliudze 2016） | 不引用 |

## 8. 汇总与建议

### 8.1 四个问题的回答

1. **livepatch 与 P2-tvc、Unloading、P1。** 按任务一致就是 P2-tvc 的形状。`Loading`、`Active` 一半已由 `fiber_step` 与 `EPInv` 的 `Corr` 给出，`Unloading` 一半是具名推论。livepatch 的转换期对应提供者在 `Unloading` 且 `held` 为真的阶段，转换完成对应 `held` 变假，移除保证就是 `withdraw_waits`。全局一致的取舍与 livepatch 相反，`reach_L5` 说明代价是锥内依赖者必须重启。与 P1 的联系是中途换表推论，即 kGraft 的惰性语义。
2. **eBPF 与重载；Swift、Wasm 与私有键、pid 检查。** link 式无感替换被 `reach_L5` 排除；中途换表推论覆盖"下一次运行用新程序"那一半，反应处理器的情形最接近 eBPF。Swift 区域与 Wasm 句柄对应拥有者与 pid 检查，相关的"无效句柄"已证（`checked_no_self_fail`），"释放后不用"是具名推论，所有权转移是模型扩展。
3. **BIP。** 它保持的性质（全局无死锁、个体无死锁、顺序无关、等价同余、加组件保持不变式）我们都有，多数更强。它没有提供我们缺的组合活性；能借的只有"无可行回路"这种更细的结构条件，以及一条组合形式的具名推论。
4. **分级**见第 2.3、3.3、4.3、5.2、6.2、7.3 节各表。

### 8.2 值得写的具名推论（按成本从低到高）

1. **中途换表**（2.2 节末）：`run_init`（同表，得 `Rel γ γ`）+ `run_rel`，几十行。它同时回答 livepatch/kGraft 的惰性切换、eBPF 的"下一个事件用新程序"，以及 Promise Theory 的"可互换"在运行中替换的情形。可以放在 `Subst.v` 末尾，或者与 `catalog_switch` 并列。
2. **pid 不复用与撤回后无使用**：报告已列，这里又出现在 Wasm（"read 不在 free 之后"）、Promise Theory（Law 6）两处，值得优先写。
3. **P2-tvc**：把 `epl` 扩到 `Unloading`。A 组已经定为 P2 的第四步。
4. **义务的组合**（7.2 节第 2 点）：给 `summary_live` 一个按表组合的说法，用于对外表述。
5. **相容组件的激活模式相同**（6.2 节）：由 `predict_settled` 读出，作用主要是对外表述。

### 8.3 对外表述可以点名的对比

- livepatch 承认"转换可能无限期挂起"；我们在输入停止后证明终止，靠的是 livepatch 没有的有界性义务。
- livepatch 的移除保证在 force 之后失效；演算没有绕过守卫的输入，`withdraw_waits` 无条件成立。
- 重载会打扰锥内全部依赖者，这是全局一致的代价，`reach_L5` 证明它不能更小。这条应当写成"刻意不保证"，与报告 1.6 节的"原子升级：缺失，而且是刻意的"并列。

## 9. 核对记录

在 `theories/` 用 grep 确认存在的定义与定理（文件:行）：

- `Summary.v`：`summary_live`:70，`summary_recovery`:87，`summary_confluence`:103，`summary_static`:120。
- `Ordering.v`：`fiber_step`:163，`begin_requires_deps`:327，`provider_outlives`:352，`withdraw_waits`:365，`withdraw_blocked`:380，`unload_waits`:405，`step_coherent`:457，`value_moves`:734。
- `Preservation.v`：`WF` 的字段 `wf_pids`:46、`wf_disjoint`:55、`wf_view`、`wf_bind`；`wf_reachable`:1108。
- `Episode.v`：`Corr`:293（`co_op` 含 `lookup_view k w = Some p`），`epl`/`EPInv`:443–450（`epl` 对 `Unloading` 为 `True`），`pinv_step`:739。
- `ProvCheck.v`：`provok_no_self_fail`:304，`checked_no_self_fail`:365。
- `Subst.v`：`step_rel`:362，`run_rel`:443，`run_init`、`run_same_labels`:458，`progr_refl`:513，`compr_refl`:518，`subst_one`:522，`subst_one_wb`:573。没有名为 `rel_refl` 的引理；`Rel γ γ` 可由 `run_init` 取同一张表得到。
- `CatalogExtension.v`：`catalog_switch`:264（要求旧切片上的行逐字相等）。
- `ReachTight.v`：`ConeA`:276，`cone_actual_in`:308，`reach_L5`:403。`ReachOnce.v`：`reach_L4`:917。`ReachExists.v`：`reach_L4_exists`:139。`Counterexamples/ReachTwice.v`：`two_inputs`:187。
- `LiveLoc.v`：`local_progress`:465，`finitely_many_U`:670，`eventually_settled`:706，`out_persist`:726，`wfair_fairU`:813，`eventually_settled_wf`:824，`stays_settled`:867，`settles_for_good`:883。
- `Waits.v`：`rank_progress`:35，`waits_above`:102。`Progress.v`：`Above`:356，`quiet_settled`:541，`progress_reachable`:580。`Termination.v`：`termination`:1050，`no_infinite_run_reachable`:1105（两者后删去，由 `TermWF.v` 的 `termination_wf`、`no_infinite_run_reachable_wf` 承担）。
- `Confluence.v`：`active_iff`:445，`fix_unique`:497。`Predict.v`：`predict_settled`:100，`predict_static`:138。`Dynamic.v`：`dynamic_agree`:561，`static_assembly`:602。
- `Locality.v`：`add_keeps`:146，`add_frame`:151。`TwoPhase.v`：`rstep_sim`:96，`rrun_reachable`:136，`rt_live`:143。`Ext/Supervisor.v`：`sup_agree`:191，`sup_static`:206。`NoMigration.v`：`withdraw_no_items`:239，`withdraw_initial`:310。`Recovery.v`：`recovery_exact`:1321。`Calculus.v`：`restart_shape`:462。`Compose.v`：`sum_hyps`:301。

确认不存在的：

- 以 glitch、P2c、P2a、P2b、tvc 命名的定理都没有；`EPInv` 不覆盖 `Unloading`。
- 没有 pid 不复用或"撤回后永不再用"的具名引理（搜索 fresh、reuse、never、after_withdraw、no_use，只命中无关的 `fresh_none`、`pend_fresh` 等）。
- 没有中途把一行换成相关行的定理（`catalog_switch` 只处理逐字相等的行）。
- 没有任何 upgrade、hot swap、原子替换相关的定理或规则（搜索 upgrade、atomic，只命中 `TwoPhase.v` 与 `NoMigration.v`、`Services/Layer.v` 的注释）。
