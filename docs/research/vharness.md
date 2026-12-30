# vHarness / veriDSH 与 cordis-rocq 对照（2026-12-28 重写）

**对象。** Zhang、Du、Feng、Fu、Xia、Chen，*vHarness: Formally Verifying AI Agent Harnesses via a Microkernel Architecture*，arXiv 2612.20556v1（2026-12-13，至今只有 v1），上海交大 IPADS 与华为菲尔兹实验室；代码仓库 github.com/vharness/veriDSH。机器之心 2026-12-24 的报道只作转述，以论文和仓库为准。

**问题。** 一是 vHarness 做了什么、做到了什么程度；二是它与本仓库做的事是什么关系：哪里重合，哪里互补，哪里方向相反；三是它关于 Cordis 和 Cordis 演算的说法站不站得住。

**读法。** 第 0 节是结论。第 1 节是版本。第 2、3 节分别说清两边各做了什么，第 4 节逐层对照，第 5 节核对论文的说法，第 6 节是可以互借的。实测的脚本与步骤在 [vharness-repro/](vharness-repro/README.md)。

## 0. 结论

1. **两边研究的是 dsh 的两层。** vHarness 管 harness 的控制面：工具调用与结果配对（G1）、批准后才执行工具（G2）、插件生命周期（G3）。本仓库管插件组合以后的语义：装、卸、重启、升级、撞名、出错时，系统承诺什么。两边只在 G3 的"卸载次序"一块重合。
2. **两边验证的是不同的东西。** vHarness 用 Verus 验证一份 1.4 万行的 Rust 实现（内核），规范只在论文里有文字描述。本仓库用 Rocq 证明一个演算的元理论，规范与证明全部公开，没有证明真实 Cordis 精化演算。也就是说，vHarness 证了代码，但代码与 harness 程序之间靠垫片和 13 条只经测试的规则；我们证了语义，但语义与运行时之间靠对拍。缺口的位置正好相反。
3. **信任的方向相反。** vHarness 把可信的状态收进内核，宿主（包括 Cordis 的调度）不可信，内核在旁边记账并在咽喉点拦截。本仓库的演算规定运行时（Cordis）应当怎样做，可信的是运行时，不可信的是插件，插件的义务写在 [CONTRACT.md](../CONTRACT.md)。所以 vHarness 能对付写坏了的宿主，而说不出"卸掉如同没装过"这类语义性质；我们能说出这类性质，而依赖运行时按演算实现。
4. **veriDSH 没有替换 Cordis 的调度。** 它对 `vendor/cordis` 只改了 8 个文件（+195/−32），在 `Fiber` 旁挂一张内核管理的影子表：加载时登记"依赖谁"，卸载时先撤下、再按内核的次序排空清理。谁在什么时候加载、依赖缺了怎么办，仍由 Cordis 的 TS 代码决定。
5. **"解除了演算的无环假设"不成立。** 论文证的无环是 G3 里的安全不变式：活动插件连同活着的提供者构成无环图。演算用无环，是把它作为活性的前提：系统会停下来、停下来时说得出缺哪条依赖、能卸干净。在 veriDSH 上实测，声明成环的插件与不带内核的 Cordis 一样永远停在 PENDING，不报错，影子图里也没有它们的边（第 4.3 节）。
6. **本仓库审计出的问题，veriDSH 一个也没有消除。** 50 个审计见证在 veriDSH 与不带内核的分叉点上逐个结论相同（补回被新 Cordis 去掉的 `ctx.root` 后都是 50/50）；在 veriDSH 的完整宿主上跑论文的 22 个缺陷，除一个要避开启动期的换装，判定都与同版本的 dsh 相同。反倒是 veriDSH 自己的 profile 换装引入了一处异步交错：启动后不久停用插件，停用会被一次延迟发布的整体重装抹掉；"至多重启一次"的两个反例里，一个照旧复现，另一个被静默挡住，靠的是内核拒绝登记，不是调度（第 4.4 节）。这些问题出在插件义务或 Cordis 调度上，都在内核的边界之外。
7. **论文说得过了头的地方集中在三处**：把 Cordis 之外的工作说成补上了 Cordis 演算的缺口；规范、内核源码与垫片源码都没有公开，证明无法复核；"避免 52.0%"是论证不是复现，评测只复现已知故障（第 5 节）。工程本身是扎实的：把 harness 的控制状态收进一个可验证、可复用的内核，这个思路与本仓库互补。

## 1. 材料与版本

| 对象 | 版本 | 依据 |
|---|---|---|
| 论文 | arXiv 2612.20556v1，16 页，没有附录 | 本地 `D:\vharness\papers`；arXiv 页面只列 v1（2026-12-28 查） |
| veriDSH（本地） | `ddbd1481e`（2026-12-24） | `D:\vharness\veriDSH` |
| veriDSH（远端最新） | `63b6da2`（2026-12-26，并入 dsh 0.3.0-rc.5，标签 `v0.3.0-rc.5-verified`） | `git fetch`；与 `ddbd1481e` 相比 `vendor/cordis` 与内核 wasm 都没变，`vendor/vharness-dist` 只改了 `runtime.json` 与一个适配器，所以下文的实测对两者都成立 |
| 论文评测的 DSH | 0.2.2-rc.1（Cordis `@deepseek-ai/cordis@4.1.0`） | 论文 §6、§7 |
| 仓库里的 Cordis | `@deepseek-ai/cordis@4.2.1`（dsh-4.2 一代） | `vendor/cordis/package.json`；在 `edsl/runtime/cordis-versions.js` 的版本表里 |
| 不带内核的对照 | veriDSH 的分叉点 `87df421be`（`package.json` 写 4.2.0-alpha.4） | 即 veriDSH 的 Cordis 去掉内核接线 |
| 内核 | Rust 1.97.1，Verus 0.2026.08.23.fbbbbcf，wasm32，240 571 字节，SHA-256 `4103c792…` | `vendor/vharness-dist/sdk/dsh/wasm-manifest.json` |
| 本仓库 | `16798a2` 起；Rocq 9.1 与 9.0.1 | 本仓库 README |

**源码没有公开。** 仓库只有编译好的 `vh_dsh_wasm.wasm`、压缩过的 JS 适配器（`vendor/vharness-dist/adapters/`，55 个模块）和类型声明。`docs/sedsh/ARCHITECTURE.md` 写明："The kernel and adapter sources are private. This checkout can verify the pinned artifacts but cannot rerun the proofs." 论文说源码"随论文发表时公开"。到 `63b6da2` 为止，README 与 ARCHITECTURE.md 都没有提到源码已经公开。所以下文凡是讲证明内容的，都只能依据论文的叙述。

## 2. vHarness 做了什么

### 2.1 问题：async safety

**Ctrl-C。** 在终端里按 Ctrl 加 C，是中断正在运行的程序。在 agent harness 里，它指用户取消当前这一轮：agent 正在改文件、跑命令，用户发现方向不对，按 Ctrl-C，再输入新的指令。论文用它代表一切"中途打断"，同类的还有中途插话（steering）、切换对话分支和崩溃。难处在于取消不是瞬间完成的：已经启动的工具（例如一个 `bash` 子进程）停不下来，它可能过一会儿才结束或退出，这时再把结果送回来。下表的 G1、G2 两种故障都出在这种"迟到"上。

**async safety。** 这是论文为 agent harness 定义的正确性性质（§1、Definition 1）：无论取消、插话、回调、热重载、崩溃这些异步事件怎样交错，harness 的状态都不变坏。JS/TS 虽然是单线程的，但每个 `await`（等模型、等工具、等插件的 hook）都会让出执行，让别的事件先跑。论文测得一轮对话 99% 以上的时间停在这类等待点上，所以交错的机会很多。这里的 safety 是验证意义上的安全性（"坏事永不发生"），不是防攻击的安全，也不包括活性（"好事终会发生"，例如系统终会落定）。

论文统计 Pi 与 DSH 的 22 346 个非合并提交，挑出 1 093 个核心修复，其中 88.8% 落在三类（§2.2）。三类各对应一条性质，三条的合取就是 async safety：

| 性质 | 故障（图 3） | 要求 |
|---|---|---|
| G1 上下文 | Ctrl-C 以后，退出中的子进程把迟到的结果追加在用户的新消息之后，下一次请求 HTTP 400 | 每个工具调用恰好配一个结果或取消标记，没有孤儿 |
| G2 授权 | 工具通过初检，在等 hook 时被 Ctrl-C，恢复以后照样执行 | 执行的工具必须持有仍然有效、绑定了批准后参数字节的凭证；配额守恒；文件编辑只改校验过的字节区间 |
| G3 生命周期 | 插件 A 在 `await hook()` 中途，热重载提前处置了它依赖的提供者 P | 活动插件与活着的提供者构成无环图；独占租约只有一个持有者；处置要等依赖者停完、清理按逆序完成 |

G1、G2 与 Cordis 无关，Pi 没有 Cordis 也有同样的问题。G3 在 DSH 一侧落到 Cordis 上。

### 2.2 架构：每会话一个同步内核

仿照微内核，把 harness 拆成两层（§3）：UI、模型客户端、第三方插件、子进程执行器留在不可信的宿主服务里；控制状态收进一个每会话一份、编译成 Wasm 的 Rust 内核。宿主不再直接改 prompt 历史、不再自批工具、不再扣配额、不再换插件表，只经一层垫片（host shim）调用内核。

内核有四个抽象，都放在私有内存里，对外只给带 8 位代号的整数描述符（代号用满 255 次即永久退役，不回绕）：

- **AgentTask**（类比进程）：一次运行或一个子代理；阶段、五个维度的配额、单调递增的 epoch。
- **ContextSpace**（类比地址空间）：只存消息 ID，不存正文；历史只追加，另有当前提示视图。
- **ActionCap**（类比能力）：执行一次工具的凭证，绑定 epoch 与批准后的参数字节，用一次即作废。
- **ExtensionDomain**（类比内核模块表）：插件的依赖边、清理函数、独占租约、hook 快照、热重载的影子表。

每次内核调用都同步跑到完成，返回下一步要宿主做的外部动作（request–action 模型，§4.1）。宿主在四个咽喉点必须经过内核：开始一轮（`begin_turn`）、启动工具或文件编辑之前兑现凭证（`claim_cap`）、日志落盘、热重载（`stage_reload`）。一个工具调用在内核里的路径是 `begin_admit`（流是否正常结束、schema 与路径）→ 逐个 hook 的 `settle_hook` → 签发 ActionCap → `claim_cap`（epoch 与字节都对上才放行）→ `settle_tool`。Ctrl-C 时 `cancel_task` 推进 epoch，给未完成的调用补取消标记，此后到达的旧 epoch 结果一律丢弃（图 6）。

每会话的内核串行执行，相当于一把会话级的大锁（§3.3）。论文的理由是：跨抽象的转移不会死锁，证明只需顺序状态机的精化，多会话靠多个 Wasm 实例横向扩展。

### 2.3 验证：三层

1. **单步的因果精化（§5.1）。** 抽象状态分成已提交部分 `S_com`、在途部分 `S_inflight` 和每个任务的 epoch。每次调用都要模拟抽象步；来源（session, epoch, turn）过期的结果不改状态、返回错误（Definition 2 第 2 条）；崩溃恢复重放日志的最长完整前缀，结果幂等。
2. **迹归纳（§5.2）。** 对有限调用序列归纳，得到迹包含 `Tr(C) ⊆ Tr(A)`，从而 G1–G3 在任意调用序列上成立；过期的回调不论晚到多久都被拒绝。G3 一侧另证了排空会终止，并给出 3 步、4 步的重新激活迹，说明守卫不会把插件永远卡住。
3. **宿主组合（§5.3）。** 把抽象内核与宿主模型 H、外部世界 W 并起来（`H ∥ AbsEndpoint ∥ W`），在 13 条适配规则成立的前提下，证明四条端到端性质：每次 OS 启动都消耗了有效授权、过期回调不改历史与启动日志、未隔离的资源与内核租约一致、日志前缀可确定地重放。这一层只对 veriDSH 做了。13 条规则本身由静态分析、故障注入和差分模糊测试检查，没有证明。

规模（§7.1）：14 320 行可执行 Rust，21 875 行单步规范与证明，2 391 行迹与组合定理；1 989 个检查，348.6 s；没有项目自加的公理。可信基：Verus/Z3、Rust→Wasm 编译器、72 行标量 ABI 包装，以及"经过检查的"宿主与 OS 边界。

### 2.4 评测

- 兼容：不改断言，17 719 个上游测试（DSH 0.2.2-rc.1 与 Pi 1.4.0）全部通过（§7.4）。
- 故障：63 个可执行的故障复现场景全部拦截；按论证，846 个历史状态类修复中有 52.0% 在结构上被避免（§7.4）。
- 开销：每轮控制延迟中位数多约 1 ms；10 轮多工具工作流端到端多 0.23%–0.84%（§7.2、§7.3）。

### 2.5 veriDSH 怎样接 Cordis

论文说 veriDSH 把依赖图收进 ExtensionDomain，"enforce cycle rejection, deterministic activation, and reverse-order cleanup draining"（§6.2）。仓库里实际的接法（`git diff 87df421be ddbd1481e -- vendor/cordis/src/fiber.ts`）：

- `Fiber._disposables` 从 `DisposableList` 换成 `FiberEffects`，每个 fiber 在内核里有一个 owner；
- `_reload()` 开头调用 `_disposables.start(…)`，参数是这次加载绑定到的提供者的 owner，即 `command(141, …)`，在内核里加指向提供者的边；
- 状态变为 ACTIVE 时调用 `active()`；
- `_unload()` 开头调用 `withdraw()`，然后照旧等依赖者释放，再经内核的 `drain` 按次序清理。

其余改动在 `events.ts`（hook 快照）、`reflect.ts`、`service.ts`、`context.ts`、`utils.ts`，以及 `index.ts` 的 +68 行。后者几乎全是从 `src/verified/` 再导出 DSH 专用的东西（`dshToolRoute`、`dshApprovalDispatch` 等），与 Cordis 的语义无关。

由此可见：加载与卸载的时机仍由 Cordis 决定，内核记下 Cordis 做出的决定，并在卸载时接管清理的次序。边只在 `_reload` 时加入，而 Cordis 只对依赖已经齐全的 fiber 调用 `_reload`，所以新边总指向已经活动的提供者，影子图按构造无环。

## 3. cordis-rocq 做了什么

为了对照，这里只列与 vHarness 可比的部分。细节见 [ROUTES.md](../ROUTES.md)。

- **对象。** 论文 [50]（Shi、Zhang、Cui，*A Programming Paradigm for Spatiotemporal Composability*，arXiv 2608.25512）第 3–4 章的演算。vHarness 称它为"pen-and-paper calculus"，引的就是这篇。本仓库把它重构成一个自足的演算，并在 Rocq 中形式化（ROUTES.md 第 1 条）。
- **规模与状态。** 245 个 `.v` 文件，约 11.4 万行，核心不用公理，核心定理的 `Print Assumptions` 都是 Closed；在 Rocq 9.1 与 9.0.1 下从头编译。仓库公开，证明可以重跑。
- **性质。** 按用户会做的事（装、卸、重启、升级、撞名、出错）列在 [PROMISES.md](../PROMISES.md)：安全、活性（会停下来、停下来时缺依赖）、恢复（卸掉如同没装过）、合流（调度与重启顺序不影响结果）、波及范围（L1：只惊动依赖链上的插件；L4：每个至多重启一次）、无毛刺、失败如同没装、说得出原因等。每条前提由谁负责、去掉以后的反例记在 [LEDGER.md](../LEDGER.md)。
- **与真实系统的连接。** 没有精化证明（第 8 条冻结）。代替它的是：`difftest/` 把真实 Cordis 的生命周期事件逐步重放到从 Rocq 抽取的 `step` 上（约 27 万个编排脚本，只分歧于两处已知差异）；`checker/` 在真实 Cordis 上跑真实插件，枚举调用序列，报出破坏各层保证的最短序列（50 个见证，已封存，审计改在 cordis-check 做）。
- **插件一侧。** 人工审计 65 个插件，给作者提了 32 条 issue；EDSL 让插件按构造满足义务，运行时 `rt.js` 与抽取的 `step` 对拍；私有的 Cordis fork 把演算要的语义直接写进 Cordis 核心（[FREER.md](../../edsl/FREER.md) 第 33 节起）。

## 4. 对照

### 4.1 总表

| | vHarness / veriDSH | cordis-rocq |
|---|---|---|
| 研究的层 | harness 控制面：会话、工具执行、插件生命周期 | 插件组合以后的语义：插件运行时（Cordis） |
| 要回答的问题 | 异步中断下，状态会不会坏、旧授权会不会生效 | 插件装、卸、重启、撞名、出错以后，系统处在什么状态 |
| 被验证的东西 | 一份 Rust 实现（内核） | 一个演算（模型） |
| 规范 | 只有论文里的文字描述；`AbsStep` 只给了名字 | Rocq 定义与定理，另有按读者写的 PROMISES、CONTRACT、LEDGER |
| 工具 | Verus（SMT） | Rocq（交互式证明） |
| 性质种类 | 只有安全；活性只有存在性的例子 | 安全、活性、恢复、合流、波及范围、可替换性等 |
| 可信的一方 | 内核；宿主（含 Cordis 调度）与插件都不可信 | 运行时按演算实现；插件不可信，但承诺只覆盖守义务的插件 |
| 前提由谁承担 | 宿主垫片的 13 条适配规则 | 插件的义务（CONTRACT.md）与服务的规格 |
| 实现与规范之间 | 内核由证明连着；内核与 harness 之间靠垫片和测试 | 演算与 Cordis 之间靠对拍（difftest），没有精化证明 |
| 与真实系统的连接 | 嵌进 DSH 与 Pi，跑通上游测试 | 在真实 Cordis 上对拍、跑真实插件、审计 65 个插件 |
| 发现问题 | 复现 63 个已知故障，没有报告新 bug | checker 找出 50 个见证，提交 32 条 issue（截至 2026-12-28，25 条已修复或解决） |
| 能否复核 | 只能核对二进制的哈希 | 全部公开，证明可以重跑 |

### 4.2 交集：G3 与演算的定理

左列是 G3 和 §5.3 的端到端性质，右列是本仓库最接近的结论（[PROMISES.md](../PROMISES.md)）。

| vHarness | 本仓库 | 关系 |
|---|---|---|
| 处置等依赖者停完，清理按逆序完成 | `Ordering.unload_waits`、`provider_outlives` | 同一条性质：他们证在实现上，我们证在演算上 |
| 排空必然结束（每步减少依赖者或待清理项） | `summary_clean0` 的卸载部分 | 他们只证排空这一段会终止，我们证全部卸完一个绑定都不剩 |
| 3 步、4 步的重新激活迹存在 | `Explain.recover_visible`、`recover_auto` | 他们给存在性的例子；我们给"落定时运行，当且仅当声明的键都有人提供" |
| 描述符带代号，用过即作废 | `NoReuse.no_use_after_withdraw`；EDSL 的 `seal` | 同一思路 |
| 独占租约只有一个持有者，换代要先释放 | EDSL 的 `resource` 原语；`errors/theories/Resource.v` | 近似；我们没有"独占"这一档 |
| 超时的处置函数把资源隔离（D1） | `Resource.v`：释放失败记为泄漏，不静默丢失 | 近似：都承认清理可能失败，都保证失败有记录 |
| 来源过期的结果不改状态（Definition 2 第 2 条） | `errors/Superseded.sfail_current`：依赖中途换掉以后，作废的加载出错不记失败 | 同一条性质在失败上的版本 |
| G1、G2、崩溃日志、CAS 文件编辑 | — | 不在演算范围内 |
| — | 卸掉如同没装过（`summary_recovery`） | G3 不涉及服务状态 |
| — | 波及范围 L1、至多重启一次 L4 | G3 不涉及谁跟着重启 |
| — | 合流、重启不留痕迹、安装顺序无关、无毛刺 | 不涉及 |
| — | 失败如同没装、撞名的处理、说得出原因 | 不涉及 |

方法上，两边处理的是同一类问题："中途"的状态怎样不污染"稳定"的状态。vHarness 按已提交与在途拆分状态，用 epoch 让过期回调成为无操作；我们用 `Unloading` 中间态和 episode 划分（[close-reading-a/](close-reading-a/README.md) P2）。差别在于要求的强弱：他们只要求过期的回调不起作用；我们还要求中途的读者看到一致的快照（`Glitch.glitch_free`）。

### 4.3 无环：前提与不变式

| | 演算 / 本仓库 | vHarness G3 |
|---|---|---|
| 无环的对象 | 声明的依赖（`Above` 良基，或整张表有秩） | 活动插件与活着的提供者 |
| 角色 | 前提 | 结论（不变式） |
| 用来证什么 | 活性：会停下来（`summary_live`）、停下来时说得出原因（`Explain.no_silent_failure`）、能卸干净（`summary_clean0`） | 安全：卸载不打断还在用的依赖者 |
| 依赖声明成环时 | 定理不适用；PROMISES.md 把"Cordis 永远 PENDING、不报错"列为现状的缺陷 | 论文没说；实测见下 |

**实测**（2026-12-26 初测，2026-12-28 重跑，结果相同；脚本 `vharness-repro/cycle.mts`）。每个场景新建一个 `Context`，插件在 `apply` 里 `ctx.provide` 自己的服务，等 100 ms 后读状态；同时计内核调用次数与加边次数。

| 场景 | 结果 | 内核调用 | 加边次数 | 报错 |
|---|---|---|---|---|
| 对照：A 提供 `a`；B 依赖 `a`、提供 `b` | 都 ACTIVE | 133 | 3（根、A、B） | 无 |
| 互相依赖：A 依赖 `b`、提供 `a`；B 反之 | 都 PENDING | 117 | 1（只有根） | 无 |
| 自环：A 依赖 `a`、提供 `a` | PENDING | 114 | 1（只有根） | 无 |

卸载根 fiber 后三组都变为 DISPOSED。同一脚本跑在不带内核的分叉点上，三组状态完全相同。也就是说，内核参与了（成环时也有上百次调用，用来建 fiber 的账），但成环的插件从没走到 `_reload`，也就从没加边；内核既不拒绝，也不报告。README 说的"The kernel rejects dependency cycles"，拒绝的只是想加进影子图的环，而按第 2.5 节，这样的环在 Cordis 4 里构造不出来。

所以"解除了无环假设"不成立。演算要无环，是因为没有它活性就是假的，任何实现都绕不过去；实现能做的是在装入时检查并报告。这一点我们的两条线都做了：EDSL 在链接期对整张组件表查依赖与 spawn 的环（[EDSL.md](../../edsl/EDSL.md) 第 15 节）；fork 在插入声明了 `provide` 的组件时沿 `inject` 找环，成环即抛 `dependency cycle`（fork `packages/core/src/reflect.ts` 的 `_findCycle`，核心 `4.0.0-rc.16+fork.13`）。

### 4.4 本仓库审计出的问题在 veriDSH 上

checker 把找到的问题分成几类（[checker/REPORT.md](../../checker/REPORT.md)，前提名见 [PLUGIN-AUDIT.md](../audit/PLUGIN-AUDIT.md)）。与 vHarness 相关的是：

- **A 类**：插件先做效应、后登记逆，中途一次撞名就泄漏；**A′ 类**：正常卸载也残留路由。
- **C 类**（违反前提 C2）：插件在 `apply` 时读一次没有 inject 的服务，服务晚到或重启以后，功能静默消失。PROMISES.md 称作 C2 类。
- **L4 反例**：依赖重启时，有插件重启不止一次（Cordis 的调度不耐心）。
- **上游 #305**：依赖者的清理还在途，提供者就关了服务。

**论文怎么说。** 论文没有专门讨论这几类问题，但有三处划定了范围。一是 G3 只管已登记的清理："reverse-order cleanups finish"（Definition 1），§4.3 说得更具体："cleanup handlers complete in reverse registration order (ack_cleanup)"；插件没有登记、或在登记之前抛错的效应，不在这条性质之内。二是插件代码属于不可信的宿主服务（§3.1），恶意插件划在范围之外，至于守不守约、写得对不对的普通插件，论文没有单独讨论。三是图 3c 把"leaks cleanups"列为生命周期故障，原因是热重载提前处置了提供者，也就是次序问题，不是插件漏登记。服务重启以后插件要不要重新读服务（C 类），论文没有提到；§7.4 只说没被避免的历史 bug 是"legacy log-format migrations and external OS subprocess quirks outside the kernel boundary"。所以论文没有声称能防住 A、A′、C 类，但"cover all lifecycle, dependency, and effect-disposal specifications"（§6.2）这类说法，容易让人以为插件的清理问题也在其中。

读代码的判断：A、A′、C 类是插件义务的问题，发生在内核看不见的地方（插件丢掉了裸 disposer，或在登记逆之前就抛错；插件只读一次服务）；L4 出在调度，而 veriDSH 没有改调度。实测支持这个判断。

**见证重放**（2026-12-28 在论文固定的环境里重做，`vharness-repro/replay.sh`）。用论文的 checker 把 50 个见证在几份 Cordis 上各重放一遍。宿主是 checker 的桩，插件是论文固定的版本。

| Cordis | 复现 | 补回 `ctx.root` 后 |
|---|---|---|
| 论文用的（dsh `fcc0ad46`，4.1.0） | 50 | — |
| veriDSH（带内核） | 46 | 50 |
| 分叉点（不带内核） | 46 | 50 |

计数器确认 veriDSH 一轮的 91 个子进程都实例化了内核，每个调用 708–3 153 次。少的 4 个在 veriDSH 与分叉点上相同，都属于 ds-harness-remote 0.6.7（3 个，含与 dsh-remote 的组合）与 dsh-ops 0.5.5（1 个）。它们用 `ctx.root`，dsh 提交 `1511a6ed44`（2026-11-05）把它换成了 `ctx[Context.root]`，插件报 `cannot get property "root" without inject`，无法正常启动，见证里的行为没有机会发生。在两份 Cordis 上只加回这一个别名，50 个全部复现。所以这 4 个是插件与新 Cordis 不兼容，与内核无关。

**更正。** 2026-12-26 的第一次重放以 dsh `9e7a095` 的 Cordis（4.2.1）为对照，三份都是 46/50，当时归因于"checker 环境自审计以来的漂移"。这个归因不对：在固定环境里换上 `9e7a095` 的 Cordis，少的还是这 4 个，原因是它也没有 `ctx.root`。

**完整宿主**（2026-12-28 重做，`vharness-repro/host.sh`）。从源码构建的 veriDSH 0.3.0-rc.4（`ddbd1481e`）与 rc.5（`63b6da2`），各以 npm 发布的同版本 dsh 作对照。跑论文附录 A 的 22 个缺陷，用同一套自动判定，外加 7 个补充场景；再把两边的驱动记录逐步比较（`compare.mjs`）。插件声明的 dsh 版本不含 0.3，所以登记了版本豁免。计数器显示 veriDSH 每个宿主进程实例化 75–431 个内核，调用 3.2 万–17.1 万次。

| | dsh（rc.4 与 rc.5 相同） | veriDSH（rc.4 与 rc.5 相同） |
|---|---|---|
| 原样，跑两轮 | 18/22 | 17/22 |
| 补回 `ctx.root`，一轮 | 19/22 | 18/22 |

每一轮、每个版本，25 个场景里都有 23 个逐步相同。补回 `ctx.root` 后没有复现的是：

- **free-search（A 类），只在 veriDSH 上不复现**：停用过早，被启动期的换装抹掉，见下文的注。等 5 秒再停用，两边都复现，记录逐步相同。
- **dsh-ops，两边都不复现**：0.3 宿主登记重名的提示段时不再报错（0.2.2-rc.5 会），撞名这个触发条件没有了。checker 里注入同一个故障仍然复现。
- **token-diet，两边都判为无结论**：装上以后路由就没有登记，判定要求的对照不成立。重启 webServer 或让它晚到也都没有，重启插件才登记，所以缺陷仍在，而且一装上就出现。
- **mobile-plugin 的 A′，两边都没有结果**：装上后路由正常，探测途中宿主退出，没有追查原因。它的 B 类在 process 场景里两边都复现。

这一轮比之前多覆盖了 B 类（进程级状态）7 个，两边全部复现。原样跑时"两个插件争 dshRemote"一条虽然判为复现，但 ds-harness-remote 其实没有启动完，要以补回 `ctx.root` 的一轮为准。结论与只换 Cordis 时一样：veriDSH 的内核和它改过的宿主服务都没有改变这些行为。

**注：veriDSH 自己引入的一处差别。** free-search 的见证第一次跑时两边不同：在 veriDSH 上，驱动停用插件以后去占路由，发现路由还在。追下去，是停用根本没有生效。装着 dsh-free-search 时，veriDSH 启动后报"11 entries did not activate"（含 free-search 自己、`web`、`web-search-deepseek`、各个 preset，状态都是 DISPOSED），落定后约 2 秒，这些条目整体重新装一次（路由处理器换了新的函数）。在这之前停用 free-search 的条目，停用就丢了：旧实例不卸载，2 秒后换上新实例，条目最后是 ACTIVE、不带停用标记。对照 dsh 上同一序列每次都干净地卸载、返回 404。在 veriDSH rc.5（`63b6da2`，自己构建）与 npm dsh 0.3.0-rc.5 上各重复三次，结果相同，所以 rc.5 的"Drain disabled providers and account for group withdrawal during profile swaps"（提交 `d6d9f1e438`）没有修掉它。等 5 秒、错过那次整体重装再停用，两边就一致了。

原因是推断，没有读到源码证实：free-search 启动时给 `web` 条目写配置（两边的 profile 补丁层里都有 `searchProvider: ddg`）；dsh 就地重载 `web`，veriDSH 则按它的"staged replacement stays hidden until publication"把 `web` 及其依赖者放进影子表准备，再整体发布，发布时按 profile 重建条目，把期间的停用覆盖了。这正是 vHarness 要防的那类异步交错：一个较早开始的、在途的更新，在较晚的用户操作之后才生效，把后者抹掉。它出在宿主垫片的 profile 发布上，不在内核的证明之内（第 5 节"启动进程那一层靠测试"一类）。复现脚本是 `vharness-repro/scenarios/free-search-race.json`。

**L4 反例**（2026-12-26 初测，2026-12-28 重跑，结果相同；`checker/reach/` 的两个脚本原样运行）：

| 脚本 | veriDSH | 分叉点 |
|---|---|---|
| `twice`（A spawn G、P 后失败；Y 依赖 G 的服务，等一会儿 spawn P；D 依赖 P 的服务） | D 开始 1 次 | 2 次 |
| `twice_rank`（重启 X、插入 D；R 卸载要 50 ms） | D 开始 2 次 | 2 次 |

`twice` 在 veriDSH 上只开始一次，原因不在调度。A 失败后 G 要撤下，Y 作为 G 的依赖者先进入卸载，`_unload` 开头的 `withdraw()` 把 Y 在内核里标成已撤下；Y 的 `apply` 醒来调用 `ctx.plugin(P)` 时，内核拒绝给已撤下的 Y 登记子 fiber，同步抛出 `DSH Wasm operation 133 returned status 4`。这个异常落在正在卸载的 Y 的 `apply` 里，没有人看见；P 不启动，D 也就不重新开始。换句话说，"撤下以后不许再登记效应"恰好堵住了这条路，但靠的是静默的拒绝。`twice_rank` 不经过已撤下的 fiber，照旧复现。按 PROMISES.md 的 `reach_L4` 一行，含 spawn 的情形要求耐心调度，veriDSH 不满足；EDSL 的 `rt.js` 与 fork 的 `patient: true` 满足（`ReachPatient.reach_L4_patient`）。

**#305 一类**在论文的基线上已由 dsh `c5b1a79`（2026-07-12）修好。veriDSH 把这条次序交给内核保证，是独立的第二道保障。

### 4.5 信任的方向：用 Cartwright–Felleisen 的框架读

本仓库已有这个框架的对照笔记（[DIRECT-SEMANTICS.md](../calculus/DIRECT-SEMANTICS.md)）：计算是值，或一个动作加上挂起的其余计算（`C = Val v | FX k a`），所有动作上交给顶层的 Admin，由它维护资源并作答。

**形状相同。** vHarness 的内核每次调用返回下一步的外部动作（`RunHook`、`Issued(cap)`，即 `a`）；挂起的工具调用放在"private continuation slots"里（即 `k`），而且用整数下标的 arena 记录代替高阶闭包，以便 SMT 求解（§5.3），这就是去函数化；宿主执行 I/O 后调用 `settle_*` 把结果送回。

**方向相反。**

1. **信任。** 原框架里 Admin 可信，资源由它持有。vHarness 反过来：状态和权限在程序一侧（内核），Admin（宿主）不可信，13 条适配规则就是对 Admin 的假设。
2. **续延归谁。** 原框架把 `k` 交给 Admin，由它决定何时恢复、恢复几次。vHarness 只给带代号的句柄：ActionCap 是只能恢复一次、绑定了参数字节、epoch 推进即作废的续延。G1 要求每个续延最终恰好被回答一次，G2 要求只恢复仍然有效、参数未改的续延。
3. **可扩展性在哪里。** 原框架可扩展的是语言：加一种效应不必改已有的指称。vHarness 加一种动作要改内核、补证明；能自由扩展的是宿主一侧的生态，而那一侧不在证明之内。

**放到本仓库上。** `Prog` 是操作签名上的自由单子，`step` 是 Admin（[effects-coeffects.md](effects-coeffects.md)）。插件是程序，Cordis 运行时是 Admin，演算是 Admin 的规范，走的是原框架的方向。在 veriDSH 里，真正解释插件效应的 Admin（Cordis 调度）与插件都在不可信的一侧，被验证的内核只是 Admin 旁边的一本账：记下 Admin 做过的决定（哪个 fiber 依赖谁、登记了哪些清理），并在卸载时按账本的次序执行。所以 G3 讲得到卸载次序和活动图无环，讲不到"卸掉如同没装过"、合流、波及范围：这些性质说的是 Admin 怎样作答，而 Admin 不在他们的证明之内。

两边可以叠起来：harness 层用 vHarness 的方向（可信的内核，不可信的宿主），插件层用原框架的方向（按演算实现的运行时，不可信的插件）。

### 4.6 我们的两条实现线

除了演算，本仓库还有两条落到代码上的线，与 vHarness 做的事更可比。

**EDSL**（[EDSL.md](../../edsl/EDSL.md)）约束的是程序：违约的形状写不出来；vHarness 约束的是 Admin：插件怎么写都在运行时拦截。

| 问题 | vHarness | EDSL |
|---|---|---|
| 依赖声明成环 | 环进不了影子图；成环的声明永远 PENDING，不报错 | 链接期拒绝：契约证书对整张组件表查依赖与 spawn 的环 |
| 清理漏登记或登记晚了（A、A′ 类） | 内核只管已登记的清理按什么次序执行 | 效应与它的逆一起入栈，`on`、`each` 编译成子 fiber，写不出"先做效应、后登记逆" |
| 用到已处置的提供者（图 3c） | 等依赖者停完再处置；描述符带代号 | 服务值里的函数都包上 `seal`，撤销时作废，再调用即抛 `revoked`；不让提供者等这次调用结束 |
| 过期的回调仍在执行 | epoch 推进后旧回调成为无操作 | `voidOnLeave`：反应者离开 Active 时，已投递、还没开始的事件作废 |
| 重启不止一次（L4） | 不改调度 | `rt.js` 默认耐心调度 |
| G1、G2 | 管 | 不管：`seal` 以插件为单位作废，Ctrl-C 不会让任何东西作废 |

**fork**（私有，`alpha-beta-eta/cordis`）与 vHarness 想解决的是同一类问题，做法相反：vHarness 不改 Admin，在旁边记账；fork 直接改 Admin，把演算要的语义写进 Cordis 核心，仍在共享堆上运行，实现与演算之间靠对拍。几处机制是同一个手法：

| vHarness | fork | 关系 |
|---|---|---|
| 任务的 epoch；过期的 `settle_tool` 成为无操作 | 上游 Cordis 本来就有 `_runner.epoch`，重新加载时递增，旧加载按它作废；fork 把它公开成加载句柄，`@cordisjs/freer` 在每步 `await` 回来以后查 `alive()`，不是当前加载就不再调用续延 | 同一个手法，Cordis 早已在加载这一粒度上用着；vHarness 把它搬到轮次与工具调用 |
| 描述符的代号，换代即作废 | `fiber.version(name)`：依赖在这次执行里绑定的实现的不透明版本 | 都是"版本变了，旧引用就过期"；fork 只用它判断要不要回卷 |
| 重新启用要等上一代排空 | 与正在处置的旧实例撞名时排队，不失败（上游 #358；`errors/Queue.q358_obs`） | 很接近；veriDSH 按代排空，fork 按服务名排队 |
| 热重载失败时干净回退 | `replace(…, { rollback: true })`（`Ext/Reload.upgrade_rollback`） | 同一目标；veriDSH 先在影子表里准备再切换，fork 先试新版本再退回 |
| 每会话串行（大内核锁） | `patient: true`：别的 fiber 都不在加载、卸载时才开始 | 都用串行化换性质；fork 串行化加载的开始，换来 L4 |

### 4.7 用同一把尺子量两边

第 5 节批评 vHarness 时问的是四个问题：证明对象是什么、规范在哪里、假设由谁承担、能否复核。同样的问题也要问本仓库，否则就是双重标准。

**可信基的形状对称。** vHarness：已证的 Rust → rustc 与 ABI 包装 → 二进制 → 13 条只经测试的适配规则 → 真实垫片。EDSL：已证的演算 → "初始 AST 与 `Prog` 一一对应"（只在设计上成立）→ 分析器（保守近似，只有 I1 检查有证明，`Edsl/ProvLinear.v`）→ 证书（自动算出，不是机械化验证的）→ 只与抽取的 `step` 对拍的 `rt.js` → lint、模块闸门、可选的 SES 约束载荷。`rt.js` 加生成器的位置，相当于 vHarness 的垫片。差别在于：我们的缺口写在文档里，有对拍与反例测试；它的垫片只发了压缩版。

**同一个 JS 堆的问题两边都有。** veriDSH 的插件可以直接 `import 'node:child_process'` 绕过四个咽喉点，论文把恶意插件划在范围之外（§3.1）；EDSL 的载荷 `(js "...")` 同样能 `require('node:fs')`，EDSL.md 13.2 明说模块闸门"不是安全边界"。这一点上谁也不比谁强。

**清理失败时撞的是同一堵墙。** 两边都能保证失败有记录、不静默，都保证不了清理成功。EDSL 多出的一点是"该清理什么"按构造已知。

**拿本仓库作参照时要带上的限定：** 演算与 Cordis 之间没有精化证明；EDSL 的证书没有机械化；AST 到 `Prog` 没有机械化的桥；`rt.js` 只有对拍；载荷越界只靠纪律；承诺只覆盖守义务的插件，审计过的 26 个热门插件里有 14 个不守（PROMISES.md 开头）。

## 5. 论文的说法逐条核对

| 说法 | 出处 | 判断 | 依据 |
|---|---|---|---|
| "even Cordis's formal calculus [50] suffered reentrant publication and reload races in its shared-heap TypeScript runtime" | §2.2 | 措辞混淆 | 出问题的是运行时，不是演算；演算本身没有共享堆 |
| 证明"cover all lifecycle, dependency, and effect-disposal specifications formalized in Cordis's pen-and-paper calculus" | §6.2 | 不成立 | 与演算重合的只有卸载次序一块（第 4.2 节）；恢复、合流、波及范围、活性都不在 G3 之内。规范不公开，无法逐条核对 |
| "discharging its unverified assumptions (e.g., assumed acyclicity and heap isolation)" | §6.2、§8 | 不成立 | 证的是另一条无环（第 4.3 节）；演算已有公开的机械化证明（本仓库），无环在其中是有明确作用的前提，不是"未验证的假设" |
| 共享堆隔离 | 同上 | 只对内核的状态成立 | 插件仍在共享堆上，可以绕过咽喉点（§3.1 把恶意插件划出范围） |
| 机器之心："过去只停留在纸面推导……在 veriDSH 中首次通过机器证明真正落地" | 报道 | 前半句不对 | 本仓库对该演算的 Rocq 形式化是公开的；"落地到实际 harness"我们确实没做，但 vHarness 落地的是影子图的无环不变式 |
| "17 719 个上游测试全部通过" | §7.4 | 只对论文基线成立 | 当前 veriDSH 的 `docs/SECURITY_DIFFERENCES.md` 写明，上游测试保留原断言时有 9 个用例失败（对照上游 `22a53e17f6`），原因是有意收紧的行为 |
| "structurally prevent 52.0%" | §1、§7.4 | 是论证，不是复现 | 实际跑的只有 63 个场景，由作者构造、按 G1–G3 组织；没有报告新发现的 bug。分类（22 346 → 1 093 → 88.8%）的方法与一致性检验没有说明，数据集未公开 |
| 99% 的时间停在 await 上 | §1、§2.2 | 不能说明竞态多 | LLM 一延迟，这个比例自然趋于 100%；该数的是读写冲突状态的交错点 |
| 1.4 万行"全部验证" | §1 | 属实，但要看构成 | 适配器 267 个导出函数中约 90 个的参数全是布尔值或数字（按 `.d.ts` 粗数），即把几个比特交给内核换一个决定；比特的含义由未验证的 TS 算好。垫片 17 315 行 TS，比内核还多 |
| "thin host shim" 由静态分析检查 | §1、§5.3、§7.1 | 无法核对 | 仓库里没有这个分析器；`scripts/verify-*.ts` 都是 DSH 上游原有的 lint |
| 规范与接口细节"in the appendix" | §4.1 | 没有附录 | v1 在参考文献之后结束；G1–G3 只有文字，`AbsStep` 只有名字 |
| 1 989 个检查 | §7.1 | 与仓库不一致 | `docs/sedsh/ARCHITECTURE.md` 写的是"nine-crate check discharged 1,995 checks"，Verus 与 Rust 版本相同；发布的内核在论文之后又改过，manifest 不记内核源码的提交 |
| `vdsh --vh-verify` | README | 名不副实 | 只比较嵌入的内核字节、manifest 与 wasm 三者的 SHA-256，说明不了这份二进制出自哪份证过的源码 |
| CAS 文件编辑消除了并发修改 | §4.1 | 有残余窗口 | ARCHITECTURE.md 自己写着："A separate process could still write between the last comparison and rename." |
| 组合证明 | §5.3 | 只对 veriDSH | 原文是"composes veriDSH with the host shim"；veriPi 只有内核的单步精化与迹归纳 |
| 代号 8 位、用满即退役，"easy to support 32- or 64-bit gen under the same proof" | §4.1 | 若真容易，不清楚为什么发布 8 位 | 按现状，这给每个会话的分配次数设了上限 |
| Claude Code、Codex"可以采用" | §8；报道 | 只是推测 | 脚注 1 自己说闭源 harness 不在范围内 |

论文自己在 §6 说，LLM 写证明时常为了通过检查削弱后置条件。这正说明规范需要公开出来让人看；而规范恰恰没有公开。

## 6. 可以互借的

**本仓库可以借的。**

- **一次性凭证绑定参数字节。** 我们的服务操作没有"批准以后才执行"这一步。若以后要讲权威上界（[literature-properties.md](literature-properties.md) 列为"已由现有定理蕴含，只差写成推论"），ActionCap 的写法是现成的参照。
- **在途与已提交的拆分。** 演算的 episode 划分可以和 `S_com`/`S_inflight` 对一遍，看我们的"中途"状态里有没有可以像 epoch 那样一次作废的部分。
- **影子表与 Cordis 不一致时怎么办。** 他们的端到端定理以 13 条适配规则为前提，Cordis 自己的状态与影子表的一致性就落在这些规则里，没有证明。我们的 difftest 对照真实 Cordis 的做法（[verification.md](verification.md)）可以直接拿来测这一点。

**vHarness 可以借的。**

- **插入时按声明检查成环。** 这是它没回答的那一半（第 4.3 节）。fork 的 `_findCycle` 只是沿声明的 `inject` 做一次图搜索；放进 ExtensionDomain 要证多少，看他们的规范怎么写。
- **拒绝要报告。** `twice` 里内核拒绝登记效应，异常落进正在卸载的 `apply`，没有人看见（第 4.4 节）。本仓库的做法是让每个没运行的插件都说得出原因（`Explain.no_silent_failure`）。
- **耐心调度。** 不改调度就保证不了 L4；`twice_rank` 在 veriDSH 上照旧复现。
- **G3 之外的语义性质。** 若要回答"热重载以后系统是否回到正确的状态"，需要的是恢复与合流一类的定理，而这正是演算已有的。

**两边都缺的：实现与规范之间的证明。** vHarness 证了内核，但 Cordis 调度在证明之外；我们有演算的定理，fork 改了调度，但实现与演算之间只有对拍。

## 7. 待核对

源码与规范公开以后：

1. G3 的确切陈述：无环是对影子图还是对声明（实际行为已测，第 4.3 节）。
2. "覆盖 Cordis 演算的全部规范"具体对应 [50] 的哪几条。
3. 内核操作 133 的状态码 4 是什么，"撤下以后不许登记效应"在 G3 里怎么陈述。
4. 13 条适配规则的全文，以及静态分析器查的是什么。

不依赖源码、现在就能做的：

5. ~~A、C 类在 veriDSH 的完整宿主上是否同样复现~~：已跑，相同（第 4.4 节）。rc.4 与 rc.5 都跑了论文的全部 22 个缺陷。
6. veriDSH 跟到 rc.5 以后，上游测试失败的用例数是否仍是 9 个。
7. 停用被抹掉一事的源码原因；是否给 vharness/veriDSH 报告。
