# 路线

本文记录项目原定的八条路线，以及另外两条调研线。每条写目标、现有的结果、还要做什么，状态截至 2026-12-30。
细节以各条后面列出的文档为准，本文只做索引和汇总；逐日的进度见提交历史。条目编号在别处有引用（"ROUTES.md 第 N 条"），保持不变。

| # | 路线 | 当前取舍 | 状态 |
|---|---|---|---|
| 1 | 形式化 Cordis 论文 | 主线 | 核心完成，没有缺口；四轮审查的发现都已处理 |
| 2 | 重构 Cordis 论文 | 进行中 | 笔记三篇：dsh0 核心，dsh1 扩展（含键卫生、错误处理、贡献与分层、两两组合），dsh2 相邻框架；12-24 的扩展（局部 catch、fiber 内并发、可选依赖上的回卷等）与 12-28 的公布都已写进 dsh1 |
| 3 | 扩展或修改 Cordis 的设计 | 进行中 | 扩展很多；建议汇成 SUGGESTIONS.md，差异 c 的一部分已提为 cordis#358，上游 2026-12-29 以声明式 `provide` 修复（#503）；fork 上试了各扩展，含 freer 程序 |
| 4 | 插件审计 | 改在 cordis-check、cordis-check0 做；本仓库 `checker/` 封存 | 人工审计、checker、difftest 都有；给插件作者提了 32 条 issue，25 条已修复或解决；论文（`checker-report/`，中英两版）12-30 发布为 `checker-report-v1` |
| 5 | 按构造保证插件性质（EDSL） | 原定部分完成 | 语言、运行时、15 个真实插件的改写都有；按新形式化排的五项后续都已做；12-24 加了 freer 程序（局部回卷、catch、par、await）；12-25 起分成通用线与 fork 线：fork 线（fork 核心，现在是 `rc.16+fork.13`）上每个插件都交给 fork 的包，适配层只用公开接口；freer 程序只在 fork 线上，通用线拒绝，不再分层模拟；12-26 dsh 经兼容包换上 fork 的核心，已收尾 |
| 6 | 静态分析与 lint 辅助写插件 | 另一个人在做 | 本仓库的 `checker/scan.mjs` 与之有重叠 |
| 7 | Cordis 科普 | 在本仓库 `main` 上冻结，由 jinser 在 `mini-cordis-series` 分支上做 | `main` 上第一部分 1–12 篇、第二部分 A–E 有初稿，结语未写；分支上另写了一套 `mini-cordis/`，编到第 13 篇 |
| 8 | Cordis 实现的完全形式化（或实现抽取） | 远期，暂时完全不做 | 冻结 |
| — | Rust 版 Cordis | 将来要做，现在只调研 | 调研已有 |
| — | PL 调研课题 | 原计划外，服务于第 1、3 条 | 波及范围、大性质 P1–P4、课题线五项都有 Rocq 版 |

## 1. 形式化 Cordis 论文

**目标。** 形式化论文（arXiv:2608.25512v1）第 3–4 章。论文和 Cordis 都不是权威，所以实际做成的是一个自足的演算及其 Rocq 形式化。

**结果。**
- 主线 R0–R7 全部完成：

  | 阶段 | 内容 |
  |---|---|
  | R0 | 设计文档 [DESIGN.md](calculus/DESIGN.md);规则见 [RULES.md](calculus/RULES.md) |
  | R1 | 服务规格层:`Service.v`、`Services/Registry.v`、`Services/EventBus.v` |
  | R2 | 演算:`Calculus.v`;例子 `Examples/Basic.v` |
  | R3 | 元理论:保持性 `Preservation.v` → 顺序与解析一致 `Ordering.v` → 恢复精确性 `Recovery.v` → 进展 `Progress.v`、`Termination.v` → 合流(控制层面 `Confluence.v`,服务状态 `ServiceSeq.v`、`StateInv.v`、`Episode.v`、`StateConf.v`,含 spawn 的系统 `SpawnConf.v`,编排与生命周期交错、与静态组装一致 `Dynamic.v`)|
  | R3′ | 服务覆盖:忽略顺序的监听器 `Services/Listeners.v`,注册表的合流假设 `Services/RegistryConf.v`,服务组合子与通用合流定理 `Compose.v`,例子 `Examples/Composed.v` |
  | R4 | §3.2–3.3 的必要部分:独立性假设按键、按 fiber 放宽(`CoPair`,`Recovery.v`、`ServiceSeq.v` 及合流各部分);观察等价 `Observe.v` |
  | R5 | 运行期效应 k:`Calculus.v` 的 `O-React`,各元理论文件的对应情形,`Runtime.v` |
  | R6 | 其余暂缓项:重启 `O-Restart`;派生形式 `Derived.v`(isolate、check);r 用"条目即键"编码;o 定为范围外 |
  | R7 | §3 与 §4 的衔接(`Bridge.v`):§3.1 的 setoid 与部分函数读法;`⟦·⟧` 及其与步骤的对应;定理 45;定义 44 推出演算的独立性假设 |

- 汇总定理 `Summary.v`，分安全、活性、恢复、合流四层；推论 `summary_clean`（插入过的组件都又处置掉时，静止、无失败的终态里一个 fiber、一个绑定都不剩）与只要秩、允许失败的 `summary_clean0`。统一陈述 `Unified.unified_clauses`：每条性质一个条款，只带自己的前提。
- 前提已经尽量拆开减弱：终止与活性不要程序有界（`TermWF.termination_wf`），服务层合流各档不要完整提供（`StateConf.confluence_no_total`），控制层合流去不掉完整提供（`ConfNoTotal.control_confluence_needs_total`）。前提的现状见 [LEDGER.md](LEDGER.md)。
- 核心不用公理（[README](../README.md) "Axioms"）。在 Rocq 9.1 与 9.0.1 下都从头编译通过（core、errors/、keys/），核心定理的 `Print Assumptions` 都是 Closed（用到函数外延性的几处见 README "Axioms"）；没编的只有 `difftest/` 下的抽取文件。
- 四轮审查（审查记录已删除；前三轮最后见于提交 `5e5c0b8`，第四轮的记录没有进入公开历史）的发现都已处理：空真与建模疏漏改了定理，打包的前提在定理里拆开，夸大与不一致改了文档，反例写进 `theories/Counterexamples/`。
- 按读者写了三个入口，共用一份前提账本：[PROMISES.md](PROMISES.md)（用户）、[CONTRACT.md](CONTRACT.md)（插件作者）、[DIGEST.md](DIGEST.md)（研究者）、[LEDGER.md](LEDGER.md)（每条前提由谁负责、怎样检查、哪些性质用到、去掉以后的反例）。

**还要做什么。** 核心没有缺口。后续结果记在调研课题一节。

## 2. 重构 Cordis 论文

**目标。** 把论文重写成以自足演算为对象的笔记。

**结果。** 笔记在博客仓库 alpha-beta-eta.github.io 的 `source/` 下：
- `dsh0.rkt`：对核心的完整描述，核心本身的结果都进这里。正文是服务、程序、fiber、派生概念、规则、元理论；附录 A 单组件语义，B 服务的等价，C 逐条对照论文，D Rocq 定理对应表。已写入的除 R0–R7 与汇总定理外，还有无毛刺、`NoReuse`、生命期嵌套与归因链、无死锁、`RecoveryDep`、`NoMigration`、静态预测、`restart_invisible`/`back_to_old`、含反应的合流、`ProvCheck`、波及范围全部（L1–L5、F、C-loc、Live-loc、Rec-loc、M0–M3）、可替换性与迁移、事件投递、只在操作之后要求撤销独立、不静默失败与自动恢复，以及按第四轮审查改过的活性前提。
- `dsh1.rkt`：核心之外的扩展，原来的笔记 1–4 在 2026-12-23 合成这一页，分六章：
  1. 扩展（可选依赖、编排者、交集生命期）与按扩展给插件重新分层，含监督者与升级、发出编排的 fiber、group 的对账、reluctant 反例、ESR、按电平的反应、持久表与原子升级、局部回卷（含终止、可选依赖上的回卷、算出的续点）、局部 catch、fiber 内的并发。
  2. 键的卫生（keys/），含词法模拟与撞名接手。
  3. 错误处理（errors/）：失败按视图记录、合流包含失败、接纳队列、外部读取、资源释放失败、经键交出的句柄。
  4. 贡献键、公布（运行中才对外可见，PUBLISH.md）、受限的操作库、分层（CONTRIB.md、OPLIB.md、LAYERS.md）。
  5. 扩展的组合：总表，键与其他扩展，可选依赖与交集生命期（`Ext/OptIntersect.v`，只有安全与保守性），外部读取与可选依赖、与交集生命期（`OptionalAsync.v`、`AsyncIntersect.v`）；三处组合各附与上游 Cordis（`8dece7f`）、dsh 的 Cordis（`9e7a095`）的差别。
  6. Rocq 对应，按前四章分节。
- `dsh2.rkt`：与相邻框架的对照（`TwoPhase`、`Reversible`、LPU 第 4 步、无毛刺的几档）。原来是 `dsh5.rkt`，2026-12-23 改名；`dsh3`–`dsh5` 这三个地址不再使用。
- `dsh.rkt`：更早的一版，只有"可撤销效应"和"反应式余效应"两节。
- 第四轮审查之后的加强（去掉程序有界、服务层合流不要完整提供、变体并入主文件后的定理名）已同步进当时的 dsh0–dsh5（博客 `943401e`，2026-12-22）；各篇附录表里的 Rocq 名都在仓库中找得到（2026-12-23 核对）。
- 仓库里的 [RULES.md](calculus/RULES.md) 与 `dsh0.rkt` 讲的是同一套内容，以 RULES.md 为准（2026-12-23 定）：改动先落在 RULES.md 与 `theories/`，笔记随后跟上。定理对应表收进仓库，即 [THEOREMS.md](calculus/THEOREMS.md)，由 `check-theorems.py` 对照 `theories/` 检查；初版取自 `dsh0.rkt` 附录 D，63 行都通过；附录 D 已改为引用它（博客 `943401e`），"几点说明"与命名对照留在笔记里。`CatalogExtension` 是证明用的基础设施，`tla/` 的有界模型不进笔记。

**还要做什么。**
- 2026-12-24 的扩展与 12-28 的公布、续点对照（`Ext/Publish*.v`、`Ext/RewindFrames*.v`、`Ext/RewindSaved.v`）都已同步进 `dsh1.rkt`（2026-12-30 核对），没有积压。
- 以后按上面的约定：新的结果先进 RULES.md 或各扩展文档，再同步到对应的笔记。

## 3. 扩展或修改 Cordis 的设计

**目标。** 扩展或修改 Cordis 的既有设计。按"演算自足"的方针，做法是扩展演算，再把与 Cordis 的差别整理成建议。

**结果。**
- 核心之外的扩展（`theories/Ext/`，[EXTENSIONS.md](extensions/EXTENSIONS.md)）：可选依赖（E1a–E1f）、编排者（E2，含发出编排的 fiber、group 的对账、监督者与升级）、交集生命期（E3）、扩展版汇总定理（E4），以及局部回卷、持久表与原子升级。
- 重载保留状态（`Ext/Reload.v`，[PROPERTIES.md](properties/PROPERTIES.md) 第 4 节）。
- keys/：键卫生，含撞名接手。errors/：失败进模型，包括按视图记录失败、准入队列、外部读取、资源释放失败，以及允许失败的重启不留痕迹与装了再卸等于没装（`errors/theories/DynamicF.v`）。
- 贡献模型与操作库 [OPLIB.md](extensions/OPLIB.md)、[CONTRIB.md](extensions/CONTRIB.md)；分层 L1–L9（[LAYERS.md](extensions/LAYERS.md)）。
- 两份设计草案（2026-12-28）：贡献在 Active 时才对外可见（[PUBLISH.md](extensions/PUBLISH.md)，P1、P2 已形式化，`Ext/Publish*.v`；P3、P4 完成，rt.js、适配层与 fork 的 contrib 包都已过滤；P5 数过 65 个真实插件，受影响与受益的都很少，不向 dsh 建议，见 [清单](audit/publish/README.md)）；撤销栈配上帧就是 zipper 的路径，用来证明 rt.js 记下的续点等于 `resume` 算出的续点（[UNDO-ZIPPER.md](extensions/UNDO-ZIPPER.md)；Z1、Z2 已证，`Ext/RewindFrames.v`、`Ext/RewindFramesResume.v`：帧始终是从组件体到当前程序的路径，不含反应的执行上，它给出的续点等于 `resume` 的结果；Z3 对照了 fork 的 freer 包：它从第一条被撤的指令自己的节点续上，`Ext/RewindSaved.v` 证了这是同一个续点，`edsl/test/resume-point.mjs` 在真实的包上核对取法）。
- 对 Cordis 的差异记在 [DESIGN.md](calculus/DESIGN.md) 第 2 节：差异 c、e 有 TLA+ 最短反例（[tla/](../tla/)），建议 m 有 `checker/scan.mjs` 的未注入读取清单。各文档里的建议汇成 [SUGGESTIONS.md](SUGGESTIONS.md)，按上游核对过现状，排了提交的次序与形式。
- 相关的实验在私有仓库 cordis-lab（从 manager M11 起步）。
- 扩展在私有 Cordis fork 上的试验（2026-12-23）：贡献键、分层、`each`、监督者、持久表做成独立的包，局部回卷改核心，发现记在 [SUGGESTIONS.md](SUGGESTIONS.md) 第 8 节。2026-12-24 fork 又加了包 `@cordisjs/freer`（fork `a5b0fe5`），FREER.md 第 21–26 节的 freer 指令在 fork 上与 rt.js 随机对拍（`edsl/test/fork.mjs`，FREER.md 第 27 节），顺带修了 fork 回卷核心的一处（回卷中的 fiber 看见新出现的可选服务）；fork 版本号改为 `4.0.0-rc.16+fork`。

**已反馈的。**
- [cordiverse/cordis#358](https://github.com/cordiverse/cordis/issues/358)（2026-11-17 提，2026-12-29 由 [#503](https://github.com/cordiverse/cordis/pull/503) 修复并关闭，尚未发布，见 [SUGGESTIONS.md](SUGGESTIONS.md) 2.1 节）：重载提供者时，旧实例还在卸载，新实例永久 FAILED。这是差异 c 的一个实例：当时插入时不检查提供冲突，到 `provide` 时才抛错，而且不重试。issue 提的修法是与正在卸载的 fiber 冲突时等待，与 errors/ 的准入队列一致：`Admit.v` 算出两次执行，`Queue.v` 证明排队后只有一种结局（`q358_one_outcome`）。上游的修复是让组件声明 `provide`，名字被占时在加载之前等待；与准入队列的差别是，占用者没有退役时它也等待，不拒绝。

**别人提的、与本仓库相关的。**
- [cordiverse/cordis#305](https://github.com/cordiverse/cordis/issues/305)（2026-11-10，Nada Amin，2026-12-06 已关闭）：手动调用 `ctx.effect` 返回的 disposer 之后，清理还在途，它依赖的提供者就可能先被卸载。原因是 effect 在调用清理函数之前就把自己从所有者列表里摘掉了，这是 Cordis 守卫（差异 g）在单独撤销效应（差异 k、q）路径上的漏洞。演算里到不了这个状态：被 `O-Dispose` 的子 fiber 移除之前仍解析提供者的 provision，守卫 `held` 不让提供者撤回。dsh 在 `c5b1a79` 已经让效应在异步清理完成之前留在所有者的列表里（`difftest/cordis/effect-inflight.mjs`），上游的修复 #353 做法相同。

**还要做什么。**
- 按 [SUGGESTIONS.md](SUGGESTIONS.md) 第 6 节的次序提交，接下来是 2.2、2.3、2.4 三条；每条对外提之前先确认，并在新版上重跑复现。上游 2026-12-29 在 #503 之后又合入了 #505–#507（到 `9804f6c`），复现至少要在它上面跑；fork 仍以 `8dece7f` 为底，还没同步。
- 差异 c 的主体已由上游 #503 落实：组件声明提供集合，加载之前检查冲突。还没提的剩两点（SUGGESTIONS.md 第 3 节的 c）：依赖成环时仍永远 PENDING、不报错；两个长期在场的提供者撞名时，后来者一直 PENDING，也不主动报告。
- SUGGESTIONS.md 已按作者在 issue 与 PR 里的设计决策（汇总在 [research/shigma/](research/shigma/README.md)）整篇重写：第 2 节是作者已有决定下的遗漏与回退（2.2 补齐 #196，2.3 是 #242 的延伸，2.4 是 #189 那项保证的回退），第 3 节要先讨论，第 4 节是作者已作相反取舍、不再提的。e 的默认串行（#144 被 #196 取代，#418 让 yield 成为可选的串行）与加回可选依赖（#97）都在第 4 节，演算保留自己的选择，只把对应的写法转成文档约定。m 只留二选一的写法。
- 暂不做的：分层所有者的增量推导（LAYERS.md 3.2）；把对账的终点 `G (kept ++ N)` 与 `G L` 联系起来（EXTENSIONS.md 2.6）。

## 4. 插件审计

**目标。** 枚举调用序列，并给 Cordis 本体插桩，检查真实 dsh 插件。

**当前取舍（2026-12-23）。** 插件审计改在单独的仓库里做：[cordis-check](https://github.com/alpha-beta-eta/cordis-check)（动态检查，在真实 Cordis 上跑插件）与 [cordis-check0](https://github.com/alpha-beta-eta/cordis-check0)（笔记与静态扫描器）。本仓库的 `checker/` 封存：保持现状、仍可运行（`edsl/check.sh` 用到 `checker/link/` 与 `checker/setup.sh`），不再加新功能或新结论。下面的结果是封存时的状态；"还要做什么"里与审计相关的各项随之移到那两个仓库。论文（`checker-report/`）留在本仓库，照常维护。

**结果。**
- 人工审计：[PLUGIN-AUDIT.md](audit/PLUGIN-AUDIT.md) 先按四档审了 26 个插件，再按前提的格重审了本地全部 65 个；[EMIT-AUDIT.md](audit/EMIT-AUDIT.md) 审了 dsh 的事件分发；[PRIMITIVES.md](../edsl/PRIMITIVES.md) 统计插件碰到的外部资源。
- `checker/`：在真实 Cordis 上跑插件，枚举调用序列，报出破坏各层保证的最短序列（[REPORT.md](../checker/REPORT.md)、[FINDINGS.md](../checker/FINDINGS.md)）。基线与消融见 [reports/ablation.md](../checker/reports/ablation.md)：50 个见证归并为 15 个插件里的 22 个缺陷，其余 3 个见证是桩的误报。只装上、卸载、再装得到其中 9 个；故障注入独有 7 个，提供者重启独有 2 个，服务晚到与安装顺序各独有 1 个，另 2 个用服务晚到或提供者重启都能查出。修掉随负载变化的原因以后，完整配置一次得到全部 50 个见证（约 3.4 分钟），存下的见证都能重放。
- 真实宿主：22 个缺陷都得到确认，其中 2 个的后果与预测不同。宿主只改 Web 服务器一个文件、让路由登记归调用者的 fiber（H1），8 个路由泄漏缺陷全部消除（[CONTRIB.md](extensions/CONTRIB.md)）。2026-12-29 用最新版插件补测，10 个已修好，至少 8 个仍在；没有看到哪个只靠升级宿主就能修好。
- `difftest/`：给 Cordis 插桩，把事件逐步重放到抽取的 `step` 上，约 27 万个编排脚本，只分歧于差异 c、e。T2 由测试控制服务操作与逆的完成时机，模型一侧对可交换的逆换序以后，剩下的只有"提供者先撤回自己的服务、它在这个服务上的撤销还在途"这一组。
- 原计划之外：`checker/scan.mjs`（静态扫描，与审计的判定 24/26 一致）、`checker/linear.mjs`（按 D6 测逻辑原子性，storage-domain 与 credentials-local 通过）、`checker/predict.mjs`（启动前预测哪些插件会卡住，可比的 25 个全部一致）、`checker/reach/`（波及范围与 L4、Fresh 的检测，见 LOCALITY.md 第 3.2、7 节）、`checker/link/`（链接期检查，见调研课题一节）。
- 给插件作者的 issue（[audit/issues/](audit/issues/README.md)）：33 个仓库 56 条草稿，连同第一批共提交 32 条，每条对照 npm 最新版与源码 HEAD 核对过。回复（2026-12-28）：修复或解决 25，按 not planned 关闭 6，开着、无回复 1（dsh-vision-toolkit#208）。dsh-pet#457 按 not planned 关闭，草稿里"很可能"的那一步已在 dsh 内置的 Cordis 上确认（`difftest/cordis/stale-ctx.mjs`）。
- 论文在 [checker-report/](../checker-report/)，中英两版（`main.tex`、`main.zh.tex`）；早先的 `preprint/`、博客稿与宣传稿内容重复，2026-12-30 已删（最后见于 `cc1e593`）。论文 2026-12-30 发布为 Release `checker-report-v1`，实验的复现包是 `checker-repro-v2`（用法见 [REPRODUCE.md](../checker/REPRODUCE.md)）。审计与检查器的数字以论文为准，2026-12-30 据此核对过本仓库的其他文档。
- cordis-check 与 cordis-check0 都支持 dsh 0.3.0-rc.4 与 0.4.0-rc.1 两套宿主（2026-12-29），旧版的数据保留。

**还要做什么。**
- 线性一致性：~~webServer、tools 的第 2 条（通知时机）~~ 已测，都可线性化（`checker/linear.mjs --tools`、`--webserver`，2026-12-22）；settings/config-editor 离开真实的 loader 装不起来，没测，读代码的结论记在 checker/README.md。
- 和第 6 条划清 `scan.mjs` 的边界。
- 论文发布以后又改了两处说法（`cc1e593`），下次发布时带上；中英两版一起同步。
- 开着、无回复的 dsh-vision-toolkit#208 继续跟；Whale-Widget#358 的修复等 0.5.0 发布后复测；dsh-pet#457 在真实宿主上的复现还没做。
- cordis-check 公开并发布到 npm。

## 5. 按构造保证插件性质（EDSL）

**目标。** 用 EDSL 写插件，让义务按构造成立。设计见 [EDSL.md](../edsl/EDSL.md)，原型在 `edsl/`。写插件的人看 [edsl/TUTORIAL.md](../edsl/TUTORIAL.md)（入门，例子由 `check.sh` 运行）与 [edsl/REFERENCE.md](../edsl/REFERENCE.md)（逐条的规则）。

**结果。**
- **前端**：Racket 和 OCaml 两版，共用同一个 tagless final 签名，生成结果逐字相同。签名覆盖 `Read`/`Put`、`provide`、`spawn`、`on`、`resource`、`ext`、键卫生、可选依赖、带作用域的反应、`each` 与实例条目 `entry`、`reconfigure`、带谓词的贡献、`emit`、持久数据（`#:data`、`update-data`）、持续的外部读取 `observe`（10.58）、挂进作用域实例上下文的 `mount`（10.59）。Racket 前端另有生成时的抽象（语句模板、插件模板、字面量表，PROTOTYPE.md 10.50）。
- **静态分析**：未声明的键、完整提供、有秩、有界、provide 之前不用自己的键、私有依赖必须有祖先、put 到可选键要在判断在场的分支里、经过否定的环（10.51）、私有条件只提私有名（10.52）。对每个插件输出契约证书（EDSL.md 第 15 节：满足的前提与得到的条款，`checker/link/` 接进 `check.sh`；证书是自动算出的，不是机械化验证的）。
- **运行时**：`rt.js` 实现演算语义（LIFO 撤销、按令牌撤回、失败按视图记录、键卫生、贡献键、外部读取），默认耐心调度，让含 spawn 的 L4 与 Fresh 成立（第 16 节）；资源原语（计时器、子进程、调用期作用域、HTTP 与裸 TCP 服务器、带重连的连接、文件监视器、带 limits 的 Worker，后端自己结束可设为外部失败，10.56；客户端的节点、全局监听与 DOM 监视器，10.60）；世界读文件、读设置与工具表（10.57）；`layers.js` 分层的所有者；`cordis.js` 接到真实 Cordis 的适配层；`dsh.js` dsh 的服务端口；`Manager.why`/`explain` 输出"为什么没在运行"；`reach.mjs` 给出波及集、至多一次与步数界（第 19 节）；升级检查器 `upgrade.mjs`（第 20 节，设计 PERSIST.md）。
- **改写的真实插件**（PROTOTYPE.md 10.37–10.53），都在真实宿主上与原插件对照过：dsh-whale-widget、dsh-windows-mcp、dsh-pet、dsh-context、dsh-ops（按模式开关拆开）、dsh-token-diet、deep-view、dsh-agent-compare、dsh-plugin-wallpaper-engine 主行、dsh-skills-manager、dsh-onebot-qq 主条目、dsh-genui、dsh-image-gen、@tencent-connect/dsh-qqbot、dsh-prime-memory（多数是宿主半侧）。共同的结果：正常路径一样；撞名、依赖重启或晚到时，原插件悄悄缺席、吞掉错误或整个停下，改写只让相关的子 fiber 看得见地失败或重挂。对照中查出的宿主问题记在 checker/FINDINGS.md。
- **验证**：rt.js 与抽取的 `step` 逐步对拍，覆盖到各扩展；EDSL 程序经适配层在 Cordis 上对拍，只剩差异 c。分析器的 I1 检查（完整提供）有证明：`theories/Edsl/ProvLinear.v` 的 `i1_errors` 给出 `AllDoneProv`，分析器的结论与抽取的检查对拍（difftest/README.md "I1 检查的对拍"）；别的分析检查没有形式化。
- **载荷纪律**：`lint.js` 只查 EDSL 生成物里的载荷；运行时有模块闸门；SES 试验通过。dsh 宿主与非 EDSL 插件在 SES lockdown 下不改代码不行（10.54）。
- 按 2026-12-09 以后的形式化排的五项后续（EDSL.md 第 14 节）都已做：契约证书（第 15 节）、耐心调度（第 16 节）、持久数据与升级检查器（第 20 节）、`emit`（第 18 节）、波及范围的静态预测（第 19 节）。
- **给作者的工具**（2026-12-29）：`pack.mjs` 把一个插件打成自带运行时的 npm 包，项目可以在仓库外（`#lang cordis-edsl`，起点 `edsl/template/`）；`runtime/testkit.js` 是真实 Cordis 上的桩宿主与通用的生命周期检查（edsl/REFERENCE.md 1.4、9.5）。没做的：两个包之间不能共用 EDSL 键。
- **freer 程序与局部回卷**（2026-12-23—24，FREER.md 第 21–32 节）：
  - 语言：Racket `#:rewind`、OCaml `~rewind:true` 让插件体生成 freer 节点 `{ op, next }`；新指令局部 catch `try … else …`（第 22 节）、有界循环 `loop #:max`（第 24 节）、fiber 内的并发 `par`（第 25 节）、加载中途等可选键 `await`（第 26 节）；`Manager.dryRun` 试运行（第 23 节）。两个前端逐字相同，误用（在反应里 try、提供者里 rewind/par、par 里 await 等）都有反例。
  - 形式化与对拍：`Ext/Rewind.v`、`Ext/Catch.v`、`Ext/Par.v`、`Ext/RewindOpt.v` 给出安全与恢复；rt.js 与抽取的 `EStep`（`difftest/rewind/`，长度 4 共 502 084 次运行一致）、`CStep`（`difftest/catch/`，383 844 次一致）逐步对拍，变异都查得出。rt.js 的留下规则后来放宽到资源与 `on` 登记（第 32 节，onebot 改写因此不再随依赖断线），`Ext/RewindKeyFree.v` 证明它仍是 `Kept` 的实例。
  - 真实 Cordis：`cordis-versions.js` 按包名与版本、并按 `Fiber.prototype` 探测代际认 Cordis，不认得的拒绝（第 28 节）；适配层按代际分内核，支持 dsh 的 4.2.1 与 4.3.0（dsh 0.4.0-rc.1，2026-12-29 起，第 38 节）、上游 rc.16（`8dece7f`）与 fork（锚定 `rc.16+fork.13`，`0abf12c`，走 fork 线；dsh 经兼容包 `4.2.1+fork.14` 也在 fork 线上），rc.14、rc.15 拒绝（第 29 节）。difftest 驱动随之移植，EDSL 写法在三份上结果相同，只剩差异 c；移植查出适配层 ViewFail 在 rc.16 上清得过早。
  - 分层运行（第 30 节，12-25 撤下，见下面的 fork 线）：freer 插件在 Cordis 上按依赖键分层，换提供者只重做那一层，`await` 停在 PENDING。随机对拍（`test/layered-diff.mjs`）覆盖 put、读、await、spawn、par、try、resource、ext/observe、on/emit、each、provide、data 与私有依赖，三份 Cordis 上都与 rt.js 一致；对拍定下了 30.2 的九条对齐规则，修了适配层与测试自己的若干错。
  - 改写：dsh-onebot-qq 0.11.0 主条目写成一个 `#:rewind` 程序，await 调用期服务，服务换了 QQ 连接不断（第 31 节）。
- **fork 线**（2026-12-25，FREER.md 第 33 节）：EDSL 的后端分成通用线（上游 Cordis、dsh 4.2.1：适配层自己实现语义，以 rt.js 与演算为参照）与 fork 线（fork 与将来基于 fork 的 dsh：语义在 fork 里，适配层只做翻译、只用公开接口，以演算为参照）。语言两条线相同，fork 线可以更精确，差别逐条登记（33.5）。freer 程序（`#:rewind`、`try`、`par`、`await`）只在 fork 线上：通用线拒绝，第 30 节的分层模拟删去（第 34 节）。
  - fork 里为此改的（`3219692` 起核心是 `4.0.0-rc.16+fork.6`，33.2）：失败按视图记录、依赖消失也清除，`fiber.fail`、`fiber.report`，可选的串行撤销，抛错的加载不回卷；同步获取 `hold`、资源自己结束、外部读取的订阅与 `reconfigure`、按 fiber 作答、写即重启的 `update`；一个效应的 setup 里登记的效应属于它；回卷只给续跑加载的包用，普通组件依赖一变整个重载（与上游同），续跑的包经加载句柄 `fiber.load`（认领、放弃、记访问、选择点的撤销、par 算一步）、`fiber.version`、`isControl`，`@cordisjs/freer` 不碰私有成员。
  - 适配层在 fork 线上（33.3）：每个插件都交给 `@cordisjs/freer`（生成器插件是一次性的 freer 链），每项撤销是 fiber 的效应；可选依赖用核心的，资源用 `hold`，外部读取用 `fiber.external` 与 `reconfigure`。持久数据不改用 `PersistentTable`（语义不同），贡献键与 each 不改用（没有语义上的收获）（33.4）。种子 7 一例最多 36 个 fiber（分层时 63）。
  - 对拍查出 fork 核心、freer 包与适配层的十几个错，都已修掉（33.7）。
  - 形式化（33.9）：`Ext/EffectForest.v` 证明效应树林按顶层节点读就是演算的平的撤销栈（撤销次序、监听器的屏障、失败原子性、切点与累加器），`Ext/ForestResume.v` 把切点接到续点：fork 续上的，就是 `resume` 算出、`es_done` 要的那个程序。
  - 通用线仍在适配层里模拟失败按视图清除与外部失败，决定保留（33.1）。

**还要做什么。**
- 2026-12-22 补齐了语言本身缺的几项（10.56–10.60，OCaml 版的贡献字段检查见 10.19）。由此剩下的：dsh-ops 的改写决定不改用 `mount`（原插件按 agent 的代码自己在宿主的 agent 上建子 fiber，还拿 agent 与宿主交来的比同一性，理由见 PROTOTYPE.md 10.59）；客户端原语有了，生成的模块还不能直接在浏览器里跑（rt.js 要拆出 Node 部分，客户端插件怎么拿宿主端口也没定）。
- 2026-12-23 做完的三项：wmcp 的门改用 `observe`，办法是让资源模块当外部读取的来源，deny 集合在载荷里算，限制由程序 `put`（PROTOTYPE.md 10.61；重载按组件，所有 agent 的门一起重挂，按成员重载没做）；Windows 真实宿主上的开关场景，与 Linux 一致（10.53）；dsh-genui 在真实宿主上重跑，查出持久数据根本没落盘（loader 按原插件的 Config 简化时丢掉 `edslData`，bundle 层插入的条目的改动也不写回磁盘），适配层加了 `keepData` 与 `useDataWriter`，dsh 上经 `configEditor` 写进 profile 补丁层，重跑通过（20.6）。
- 键卫生下的 L4：2026-12-23 证了（`keys/theories/KeysPatient.v`，LOCALITY.md 第 3.2 节）。条件 `KPatient` 是耐心之外再等导出者：开始时该 fiber 与每个 Active fiber 的导出依赖上，还可能上来的导出者都要低于某个在场的候选；只保安全，没有活性。rt.js 原来的 `providersFirst` 比它弱，有反例（`Counter.twice_patient`），已改用 `KPatient`，挡住所有开始时照常开始并计数（EDSL.md 19.2）。
- freer 一线留下的（FREER.md 27.4、30.3、32.1）：
  - fork 线上的对拍（`test/freer-diff.mjs`）原先没覆盖的宿主作用域上的 on/each、`mount`、层目标的 put、scoped 键模式都已补上（FREER.md 34.7）。
  - onebot 的 `#:rewind` 改写在 dsh 上被拒；三方对照在 fork 线上用宿主剖面跑，五项都过（FREER.md 31、33.8）。
  - fork 的 `@cordisjs/freer` 只能跑在 fork 上；EDSL 的其余指令由适配层译成它的 effect（第 33 节）。它续得比 rt.js 细，`freer-diff` 在 fork 上因此对带 par 的程序放宽一处（33.5）。`Ext/RewindResume.v` 证了沿保留的项算出的续点满足 `es_done`、`es_deeper` 的 `Tr`/`Corr` 前提，所以剩下的只是包与 rt.js 的续点等于这个算出的续点，仍由对拍支撑。`ro_grow` 的前提不会自动成立（程序体按在场集选），`Ext/RewindOptResume.v` 把它化成计算判定并给出充分条件。rt.js 的两处保守（par 区域里不续、从最后一项留下的项之后续）可以照包的做法改。
  - 宿主改写的对照测试在 fork 线上用宿主剖面跑（`runtime/dsh-fork.js`，loader 的 volatile 提交照 dsh 做，FREER.md 33.8），全部通过。
  - **基于 fork 的 dsh**（2026-12-26，FREER.md 第 37 节）已收尾。兼容包在 fork 核心（现在是 `+fork.13`）上补出 4.2 那一面，替换 dsh 的 `@deepseek-ai/cordis`，dsh 不改源码（deepseek-harness 的分支 `fork-core`，在私有仓库 alpha-beta-eta/deepseek-harness 的 `main`）。版本表里支持的是 `@deepseek-ai/cordis@4.2.1+fork.14`（`.9`–`.13` 登记为不支持），代际 `dsh-on-fork`，走 fork 线。
    - 真实宿主：26 个场景（原插件与 EDSL 改写）与 4.2.1 对照，原插件只有 image-gen 一处行为不同，是失败按视图清除（37.3、37.6）。
    - dsh 自己的 vitest（72189 个）：用 60 秒超时时 4.2.1 上失败 17 个，都是环境（WSL 以 root 运行、没有桌面会话等），兼容包上也都失败（默认的 5 秒超时下数字含超时，12-26 记的 45 个即如此）；只在兼容包上稳定失败的剩 7 个（12-27 在 `4.2.1+fork.11` 上复核），都查明原因、决定不补（37.6）：4 个是有意保留的 fork 语义（按视图清除 1 个，UPDATING 不可打断 3 个），1 个是失败的作用再撤销时的返回值，1 个是微任务先后，1 个是测试直接引 4.2 源码。
    - 没做的：兼容包只跟到 dsh 0.3.0-rc.4（EDSL 本身已支持 0.4.0-rc.1，第 38 节）；兼容层碰 fork 内部的地方列在 37.4。
- **回卷的 fiber 必须是根：暂不放开**（2026-12-27 决定）。同日已去掉回卷的另外两条限制：不提供（`e5dd5ee`）、不持有 spawn 项（`0008bf0`、`ada641f`，`es_retire`；fork `+fork.13`）。剩下的"是根"（`es_rewind` 的 `parent f = None`）要放开，得改核心不变式：`Progress.SpawnProv` 与 `Episode.Corr` 的 `co_spawn` 要子 fiber 的组件就是父 fiber spawn 的那个，而等着的子 fiber 跑的是 `drop c ks`。核心不知道 `drop`，所以要么把"组件去掉若干声明键"的关系提进核心，要么让这两条按某个等价比较组件，用到它们的地方（`Inv2`、终止性的 `child_rank_w`、`Episode`、`Catch`、`RewindResume`、`ForestResume`）都要重证，核心的私有形式化也会跟着分叉。不做的理由：
  - 没有需求：`racket/dsh.rkt` 里声明 `#:rewind` 的只有 onebot 的 rw 写法，本身是根；被 spawn 的部件（context 的 18 个、ops 的各模式、wmcp-tools/web、whale-core 等）都没声明回卷。
  - 收益小：子 fiber 的依赖多半与父 fiber 重叠，父 fiber 的依赖一变，它回卷时就处置子 fiber（`es_retire`）；只有子 fiber 独有的依赖变了才轮到它自己整个重载，子 fiber 通常是小部件。
  - 代价落在核心上，为一条扩展规则改核心不变式，不合"演算自足"。
  - 重新考虑的条件：出现需要声明回卷的被 spawn 的部件，它有父 fiber 不读、又常换提供者的依赖，而整个重载很贵（例如持有连接、进程）。那时先试不动核心的路：用 `Rewind.v` 已有的 `orig`（等着的 fiber 取阶段里记的原组件）在 Ext 层定义"投影后满足 `SpawnProv`/`co_spawn`"，只在 Ext 里证保持；难点是投影后等着的子 fiber 的视图少了 ks，还不知道是否仍是合法的核心状态。走不通再改核心。记在 edsl/PRINCIPLES.md 第 6 节。
- 宿主语言用哪一个，原本看抽取路线；抽取随第 8 条冻结，Racket 和 OCaml 两版暂时并行。演算执行这个解释被逐步对拍取代，不再做。

## 6. 静态分析与 lint 辅助写插件

**目标。** 对现有的 TS 插件做静态分析和 lint，帮作者写出满足义务的插件。这条由另一个人负责。

**本仓库相关的部分。**
- `checker/scan.mjs`：扫描 TS 插件里的未注入读取与撞名，这正是本条的范围。
- `edsl/lint.js`：只查 EDSL 生成物里的载荷，属于第 5 条，不算本条。

**还要做什么。** 和负责人对一下 `scan.mjs`：交给对方、作为对方的测试材料，或者只留作审计证据。

## 7. Cordis 科普

**目标。** 在知乎上写面向读者的科普。

**现在的安排（2026-12-26）。** 由 jinser 接着做，在 `mini-cordis-series` 分支上（`mini-cordis/articles/`，最近的提交是 2026-12-25）；`main` 上的 `popsci/` 与 `manager/` 不再为科普改动。下面是交接时的状态，"还要做什么"是留给 jinser 的参考。

**结果。**
- `manager/` 的 M0–M12（[manager/README.md](../manager/README.md)）是第二部分的底子：每层都是一个能用的插件管理器，比上一层多一个用户看得见的功能；分层依据是"用户在上一层会碰到什么问题"；从头到尾用同一套例子插件；M12 放开纪律，每一处失效配一个反例，接到插件审计。
- [popsci/](../popsci/) 放已写好的文章，每篇一个 `.md`，配一个同名的 `.rkt`，`racket <文件>` 可直接运行。第一部分第 1–12 篇、第二部分 A–E（`popsci/21`–`25`）有初稿；第二部分已改用读者能懂的说法。

**写法。** 目的是让读者理解 Cordis 本身的想法，不是教形式化，也不是带读论文。
- 正文不出现 Rocq 定理名、论文编号和形式记号，每个概念都落到 Cordis 的 API 上（`ctx.effect`、`ctx.provide`、`inject`、`dispose` 等）。
- 基本的概念直接讲概念本身，例子只用来说明一个条件为什么不能少。
- 每个概念配一段几十行的 Racket，只用最基本的形式；只读文字也要能跟上。
- 本仓库对 Cordis 的改进建议不混进正文，单独成一节"Cordis 现在不这样做"，结语再汇总。
- 每篇约三千字。

**提纲。**

第一部分（上）：一个插件。

| 篇 | 题目 | 要点 | Cordis 里的落点 | 单独标出的建议 |
|---|---|---|---|---|
| 1 | 效应与逆 | 每件事同时交出逆；逆与效应同时生成；逆作用在撤销那一刻的状态上 | `ctx.effect`、`ctx.on` 的返回值 | —— |
| 2 | 撤销的顺序 | 后做的先撤；每个逆面对的正是它离开时的样子 | 按登记逆序启动；生成器效应内部串行 | 不同效应之间也串行 |
| 3 | 失败与回滚 | 加载到一半抛错，用栈撤掉已做的；每件事做完马上登记；逆本身失败 | `apply` 抛错、生成器中途抛错、disposer 抛错被吞 | —— |
| 4 | 复原到"看起来一样" | 撤干净的标准是使用者分辨不出，不是逐字节相同 | 监听器顺序、内部编号 | —— |
| 5 | 互不干扰 | 回答第 1 篇的提示符反例；各碰各的；同名冲突；共享的东西做成服务 | 同名登记的处理 | 插入时检查冲突；贡献模型 |

第一部分（下）：多个插件。

| 篇 | 题目 | 要点 | Cordis 里的落点 |
|---|---|---|---|
| 6 | 服务 | 只通过服务共享：服务有主人，主人走了就收回 | `ctx.provide`、`inject` |
| 7 | 依赖与等待 | 缺服务时等着（PENDING）而不报错；成环永远等，是作者的义务 | `inject`、状态 |
| 8 | 先停使用者，再撤提供者 | 别人在用我的服务时不撤；cordis#305 与 dsh 的修法；回到第 2 篇的子 fiber 读父服务 | `dependents` |
| 9 | 声明，而不是编排 | 用户只说装哪些插件，其余由运行时推出来 | `restart`、`impl.uid` |
| 10 | 异步加载与中途变化 | 加载到一半依赖变了，在途的一步取消还是落地 | 异步 `apply`、epoch |
| 11 | 父子插件与事件里的效应 | 子插件与处理器里的子 fiber，可单独撤销，生命期套在父插件里 | `ctx.plugin`、处理器里的 `ctx.effect` |
| 12 | 结果不依赖次序 | 装的顺序与交错不影响终态；需要哪些前提；随机调度演示 | —— |

第 8 篇是第一部分的高潮，篇幅可以长一些。

第二部分：拼装，用 `manager/` 的 M0–M12，并成 5 篇。每篇开头列出用到第一部分哪几号概念，顺带检验第一部分有没有拆漏。

| 篇 | 层 | 内容 | 概念 |
|---|---|---|---|
| A | M0–M1 | 注册与卸载 | 1–5 |
| B | M2–M3 | 服务、依赖、依赖变化 | 6–9 |
| C | M4–M6 | 子插件、运行时反应、异步加载 | 10–12 |
| D | M7–M11 | ctx 与 `apply`、配置、作用域与事件；M7 可选依赖、M8 交集生命期 Cordis 没有，标成扩展 | —— |
| E | M12 | 放开纪律：真实 Cordis 允许什么，每处失效一个反例，落到插件作者守则（接插件审计） | —— |

最后一篇结语：汇总各篇"Cordis 现在不这样做"，成一份建议清单。

**还要做什么。**
- 拆漏：第二部分用到、第一部分没有单独讲的有三处，都在 M10–M11：换配置（`fiber.update`、`replace`，第 10 篇只在 epoch 里提到配置版本）；隔离（`isolate`，等于在不同作用域里给同一个名字各配一个主人，可补进第 5 篇）；有序的事件分发（`emit`、`bail`、`prepend`，第 4、12 篇各提了一句）。可以补成第一部分的一篇（暂名"配置、作用域与事件"），或者认定它们只在第二部分 D 篇出现。
- 第 2 篇"Cordis 现在不这样做"补上并发撤销的来历与理由：`395f0a3` 把"发出不等"改成 `Promise.all`，cordiverse/cordis#296 只是把注释写成约定；可为并发说的理由是卡住的 disposer 不拖住别的、快、依赖应显式表达。
- 核实第 1 篇"Koishi 建在 Cordis 上"；发知乎前确认 Markdown 与代码块的兼容。
- 结语还没写。
- manager/README 已补上科普用途，内部术语在 README 里用平常的话说明（2026-12-22）。各层代码与注释里的名字没换：第二部分 22–24 篇逐字引用了这些代码与输出（`provision-ref`、`held?`、"原视图"），要换就连同引文一起换，换成什么词是写作上的决定。

## 8. Cordis 实现的完全形式化

**目标。** 证明 Cordis 的实现精化演算，或者改做实现抽取（Rocq → OCaml → JS）。

**当前取舍。** 远期目标，暂时完全不做。

**已有的、与它相邻的工作。**
- 停在现状，不再往下推：`tla/` 的有界模型。守卫在 HeapLang 里的 Iris 证明（`iris/Guard.v`）已删去，见提交 `5e5c0b8`。
- 不属于本条：`theories/TwoPhase.v` 证的是演算层面的模拟，归第 1 条；`difftest/Extract*.v` 的抽取只用作测试 oracle，归第 4 条。
- 一并冻结：EDSL.md 第 9 节第 6 项里的"运行时抽取"，以及调研课题里的 Iris 精化。

**外部的相关工作。** Nada Amin（Harvard）在准备用 [LemmaScript](https://lemmascript.org/) 验证 Cordis 的生命周期，依据是 cordis#305 开头的说明。LemmaScript 出自 Midspiral 团队，在 TypeScript 代码里用 `//@` 注释写 `requires`、`ensures`、`invariant`，再由 `lsc check` 检查。这是直接验证 TS 实现，与本条同类，与本仓库的演算互补：演算给出实现应当满足的规格与定理。截至 2026-12-02 没找到公开的成果或仓库。本条解冻之前，至少要先看她做到了哪一步。

## Rust 版 Cordis

**当前取舍。** 将来要做，现在只调研。

**结果。** [docs/research/rust/](research/rust/README.md) 有三份报告：
- 语言机制：撤销日志不交给 `Drop`；结构由注册表维持；取消 future 对应 `L-Divert`。
- 插件形态。
- 保证手段：四条路线及推荐顺序。

**还要做什么。** 开工前重新核对快变的事实，如 async drop 的状态（报告按 2026-11-25 写）。

## PL 调研课题

**目标。** 原计划之外。给演算一个理论定位，并找可以动手的课题（[docs/research/README.md](research/README.md)）。

**结果。**
- 三个梯队各课题的状态见 [research/README.md](research/README.md) 的"课题排序"，这里不重复。
- 调研报告：波及范围的文献（[research/locality.md](research/locality.md)）；相关研究保证的大性质（[research/literature-properties.md](research/literature-properties.md)）；A 组、B/C/D 组精读（[research/close-reading-a/](research/close-reading-a/README.md)、[research/close-reading-bcd/](research/close-reading-bcd/README.md)）；待读文献（[research/reading-list.md](research/reading-list.md)）；定界延续与操作系统，兼谈智能体与撤不回的外部写入（[research/delimited-continuations.md](research/delimited-continuations.md)，候选课题 D1–D4 未做）。
- 含反应的合流：定理 A（`ReactConf`）、定理 B（`ReactSurv`、`ReactTwo`），以及只要求上游静止不够的反例（`ReactRace.upstream_race`）。
- 波及范围（[LOCALITY.md](properties/LOCALITY.md)）：一次改动（L1–L5，L4 按调度条件分情形）、一个坏插件（F、C-loc、Rec-loc、Live-loc）、插件集合上的单调性（M0–M3）都已证，都在核心，不用公理。
- 大性质 P1–P4（[PROPERTIES.md](properties/PROPERTIES.md)）：可替换性、无毛刺、事件投递、重载保留状态的主要定理都已证；具名推论 `summary_clean`、`RecoveryGroup`、`NoReuse`、`restart_invisible`、`back_to_old`。
- 课题线五项都有 Rocq 版：按状态的撤销独立（`RecoveryAfter.v`，PROPERTIES.md）；监督者的升级与监督非根 fiber（`Ext/Escalate.v`，EXTENSIONS.md 2.7）；LPU 第 4 步（`RecoveryLPU.v`）；局部回卷（`Ext/Rewind.v`、`Ext/RewindTerm.v`，EXTENSIONS.md 第 7 节；2026-12-24 加了局部 catch `Ext/Catch.v`、fiber 内并发 `Ext/Par.v`、可选依赖上的回卷 `Ext/RewindOpt.v`、rt.js 规则的实例 `Ext/RewindKeyFree.v`，第 9–11 节，以及算出的续点满足 `es_done`、`es_deeper` 的前提 `Ext/RewindResume.v`）；持久表与原子升级（`Ext/Persist.v`，EXTENSIONS.md 第 8 节）。
- 用户期望三条：不静默失败（`Explain.no_silent_failure`）；原因消失后自动恢复（`Explain.recover_visible`、`recover_auto`、`root_predict`，边界 `failed_stays`）；撞名时赢家离开另一方接手（`keys/Takeover.takeover`、`takeover_sel`、`takeover_tied`）。实例 `Examples/ExplainEx.v`、`TakeoverEx`。
- 链接期检查原型 `checker/link/`（秩、`Covers`、提供集合两两不相交，按 `OpenWorld.link_checked` 增量）：dsh 宿主加 28 个真实插件，27 个增量通过，查出 `dsh-remote` 与 `ds-harness-remote` 都提供 `dshRemote`。
- 对照 Cordis：L1 的检测（`checker/reach/l1.mjs`）只在 dshmarket 上违反，原因是它 spawn 到了别的作用域；Cordis 依赖齐了就开始加载，既不耐心也不按秩，`twice` 与 `twice_rank` 在真实 Cordis 上复现了；Fresh 的唯一违反在上游的 UPDATING，要有更新输入在途（`checker/reach/fresh_cases.mjs`；dsh 的 Cordis 没有 UPDATING）。

**还要做什么。**
- 课题线各项留下的：
  - 按状态的撤销独立与 `CoPairD` 叠加：要在 `StateInv` 的删除论证里用上 `LoadFree`；Rec-loc 的这种版本做不出（LOCALITY.md 第 4 节）。
  - 升级：排除 spawn 冲突以后放弃集合是否确定；监督者重新插入被它放弃的根；时间窗口。
  - LPU：一般起点的 `recovery_exact`（中途状态的待撤项不记录操作本身），`RecoveryDep` 与扩展上的投影；连到影子的 `shadows_agree` 用了 `recovery_from_init`，不是独立的第二证明。
  - 局部回卷：带编排的合流；续延在 `es_done`、`es_deeper` 上已算出并证明满足前提（`Ext/RewindResume.v`，只对不含反应的执行），`ro_grow` 的前提由计算判定（`Ext/RewindOptResume.v`；不会自动成立，充分条件的旧轨迹在 Optional 的运行上没证），`Ext/Catch.v` 的 `cs_catch` 仍由前提给出。
  - 持久状态：运行中的读取（PROPERTIES.md 4.7 节 R5），演算内部发生的持久写入，绑定内的 Sₑ × Sₚ 拆分，持久值上的 ≃。
  - Iris 精化随第 8 条冻结。
- 大性质：P2 与真实串行执行比较状态的形式未证（输入粒度只有逐个输入的切换引理与历史形式 `GlitchCut.v`）；P1 剩下的几项见 PROPERTIES.md 1.7 节。
- 统一陈述没收进来的：耐心调度的版本、`LiveLoc` 与 `RecoveryLoc` 的局部形式、errors/ 下允许失败的版本（另一个演算）。
- 撞名接手：败者是否重载没有定理。
- 链接期检查还没有接进宿主或插件市场。
