# 撤销栈是 zipper 的路径 (设计草案)

2026-12-28。状态：Z1 已完成 (`theories/Ext/RewindFrames.v`，实例 `theories/Examples/RewindFramesEx.v`)；Z2 已完成 (`theories/Ext/RewindFramesResume.v`，实例 `theories/Examples/RewindFramesResumeEx.v`)。Z3 已完成 (`theories/Ext/RewindSaved.v`，实例 `theories/Examples/RewindSavedEx.v`，第 7 节)。三者都不依赖任何公理。形式化的对象是已有的局部回卷 (`theories/Ext/Rewind.v`、`RewindResume.v`)，不引入新的行为。

## 1. 观察

加载中的 fiber 有两半：累加器 `acc` 记着已经走过的步骤，程序 `P` 是剩下的部分。两者合起来是组件体这棵树上的一个 zipper (Huet 1997)：`P` 是焦点，`acc` 是从根到焦点的路径。`L-Step` 把焦点往下移一步，回卷沿路径退回。

不过 `acc` 记得不全。`UOp k p t g` 有撤销用的 `g`，却没有当时的程序节点与操作的输出，所以单凭它退不回原来的焦点。各处的补法不同：

| | 怎样得到续点 |
|---|---|
| `Rewind.v` 的 `es_done` | 作为前提给出：存在一条迹 `Tr` 产生留下的项 |
| `RewindResume.v` | `resume` 从组件体开始，沿留下的项重放 (`walk`)，每个操作的输出在重放的状态上重算 |
| rt.js | 每项记下 `at` (交出这条指令的节点) 与 `out` (输出)，直接取用 (`_mark`、`_resumeFrom`) |

rt.js 记的正是缺的那部分，但"记下的续点等于 `resume` 算出的续点"原来只靠对拍支撑 ([ROUTES.md](../ROUTES.md) 第 5 条路线)。本文在模型里证明**记帧这种做法**是对的；rt.js 的代码是否照做，仍由对拍检查。

## 2. 定义

给每个撤销项配一个帧。帧只在扩展里，核心的 `Undo` 不变：

```
Frame := (at : Prog, out : option Out)

next (POp k a κ, Some o)   := Some (κ o)
next (PProvide k s P, _)   := Some P
next (PSpawn c P, _)       := Some P
next (PDone, _)            := Some PDone
next _                     := None

Path B [] B
Path B fs (at f)  →  next f = Some P  →  Path B (f :: fs) P
```

`Path B fs P` 读作：从组件体 B 出发，经过帧 fs (最新的在前) 走到焦点 P。

执行时另带一张表 `fr : nat -> list Frame`。成功的 `L-Step` 在 fiber 的表头加一帧 (当前程序，这一步的输出)；每次撤销去掉一帧；`L-Begin` 与卸载完成时清空。文件里 `next` 写作 `fnext` (核心里 `next` 是下一个编号)，表的更新是 `frs_step`。

**反应也记一帧。** 原来的设计没有考虑 `O-React`：它给 Active 的 fiber 加一个 `USpawn` 项，程序却没有走步，帧与累加器就不再等长。现在给它记一帧，节点是 `PDone`，并令 `PDone` 的 `next` 停在原处。于是命题对包括编排在内的每一步都成立。

## 3. 要证的命题

| 命题 | 内容 | 证法 |
|---|---|---|
| `path_step` (已证) | 设 `WF γ`。核心的每一步，编排与反应也在内，都保持 `FrInv`：帧与累加器的项一一对应，种类与键相同 (`fits`)；从组件体经过这些帧，Loading 时走到剩下的程序 `P`，Active 时走到 `PDone`，Unloading 时走到某个程序。`path_run`：从 `init` 出发的任何执行上都成立 | 按标签分情形，不需要服务假设。`WF` 只用来说明新编号没有被占用 |
| `path_pop`、`path_undo` (已证) | 去掉表头的帧 f，剩下的帧走到 `at f`；`L-Undo` 正是去掉这一帧 | 对 `Path` 反演 |
| `path_suffix` (已证) | 撤销任意多项以后，剩下的帧仍是一条路径，它走到哪里只看最新的一帧 (`focus`，即那一帧的 `next`；没有帧时是组件体)。rt.js 的 `_resumeFrom` 就是这样取续点的 | 归纳 |
| `path_tr` (已证) | 不含反应的扩展执行里，任取累加器的一个后缀，即撤销任意多项以后留下的项：相应的帧是从组件体到某个 P 的路径，`focus` 也给出 P，而且这些项对应一条迹 `evs`，有 `Tr c ρ evs P` | 不变式 `FT` 说每个 fiber 的帧与一条迹逐个对齐 (`ATr`)，沿执行保持 (`fr_run`)。加帧时用 `EPInv`：Loading 状态的当前程序有迹；去帧时直接取对齐的尾部 |
| `frame_done`、`frame_deeper` (已证，原计划叫 `frame_resume`) | `es_done` (`es_deeper`) 的其余前提成立时，`focus` 等于 `resume` 的结果，也是这一步的迹前提允许的唯一程序。`run_frame_done`、`run_frame_deeper`：从 `init` 出发、不含反应的任何执行上都成立 | `atr_focus`、`tr_narrow`、`done_resume` 与 `tr_det` |

有四点要留意：

1. **输出用实际值，不重算。** 帧里的 `out` 来自真实执行，令牌是真的；`walk` 用令牌 0 在重放的状态上重算。两者相等靠 `TokIrr` 与 `WellBehaved`，`EPInv` 的证明已经用过这些前提。所以 `path_step` 比 `frame_resume` 需要的前提少。
2. **换了视图的 fiber。** 回卷以后程序在 `drop c ks` 下继续，组件体不变 (`Hbody`)，因此 `Path` 的起点也不变。`es_resume` 换回 `c` 时同理。
3. **对齐要对每个后缀说。** 只说"整条路径与整条迹走到同一个程序"不够：两条等长的路径可以在同一个程序相遇，下面却不同，撤掉几项以后就对不上了。所以 `ATr` 要求每个后缀都走到同一处。
4. **扩展步的表从两端的状态读出。** `frs_move` 比较这一步前后累加器的长度：多一项就加一帧，少一项就去一帧，否则不变。`es_done`、`es_deeper`、`es_resume` 不动累加器，因此也不动帧。在核心步上它就是 Z1 的 `frs_step` (`move_step`)。

Z2 的范围是不含反应 (`O-React`) 的执行：反应可能破坏 `PInv`。插入、处置、重置与重启都包括在内 (`RewindResume.NStep`)。Z1 没有这个限制。前提是 `RewindResume.ri_step` 的那些 (秩、`Total`、合流的服务假设)，比 Z1 多。

**顺带改正了一处空真的陈述。** `RewindResume.v` 的 `ri_done_computed`、`ri_deeper_computed` 原来对"从 `init` 出发、不带编排的扩展执行"陈述。`EStep false` 连 `O-Insert` 也不许，这样的执行里没有 fiber，两条定理只是空真地成立。现在改为对 `NRun` 陈述，即允许反应以外的编排。为此补证了 `ri_nstep`：这些编排步也保持 `RI`。以 `RI` 为前提的定理 (`done_resume`、`es_done_computed` 等) 不受影响。两条定理与 `run_frame_done`、`run_frame_deeper` 都有从 `init` 走起、前提全部成立的实例 (`RewindFramesResumeEx.v`)。

## 4. 得到什么，得不到什么

- **得到 (Z2)。** 模型里"记帧"与"重放"给出同一个续点，rt.js 的 `at`、`out` 有了对应的定理。对 fork 的 freer 包也适用，只是它从另一处取同一个续点 (第 7 节)。
- **得到。** 一个更直接的讲法：加载是在树上往下走，回卷是往回走。可以用在 `dsh1.rkt` 讲局部回卷的一节。
- **得不到。** rt.js 的代码确实照此记帧，仍然靠对拍；fork 的包也一样。选择点 (`frames`) 与 `par` 分支里的项也不在这个模型里，那是 `Catch.v` 与 `Par.v` 的事。
- **不替换旧的证明。** `resume` 不需要额外的状态，仍是对外的陈述；帧只是它的另一种算法。

## 5. 背景：两种撤销

原文里撤销几乎不花代价：更新是非破坏性的，旧的 zipper 还在，用回它就行。我们不能这样做，差别值得在笔记里说清楚：

| 做法 | 撤掉的是什么 | 前提 |
|---|---|---|
| 保留旧版本 (Zipper 文件系统) | 某一刻之后的全部改动 | 每个用户有自己的版本，合并在提交时解决 |
| 执行精确的逆 (核心演算) | 一个 fiber 的效应，别人后来的改动留着 | 逆精确 (`WellBehaved`)，与别人的操作独立 |
| 从剩下的贡献重算 (`Contrib`、`Layer`) | 同上 | 状态是贡献的函数 |

多个插件的效应交错在同一份状态里，用快照恢复会连别人后来的改动一起抹掉，所以第一种做法用不上。`recovery_exact` 说的是，第二种做法的结果等于一次从未做过这些操作的执行。

组件体这棵树则相反：它是不变的值，只属于一个 fiber，所以**程序的位置**可以用第一种做法退回，**服务的状态**必须用第二种。局部回卷同时用了两者，帧管前一半，`g` 管后一半。

## 6. 计划

| 阶段 | 内容 |
|---|---|
| Z1 | `Ext/RewindFrames.v`：定义，`path_step`、`path_pop`。**已完成** (2026-12-28)。实例取 `RewindEx.v` 的那次回卷：撤掉键 1 上的登记后，剩下的一帧走到 `P3`，正是 `es_done` 续上的程序 (`frames_resume`) |
| Z2 | `Ext/RewindFramesResume.v`：`path_tr`、`frame_done`、`frame_deeper`。**已完成** (2026-12-28)。实例从 `init` 走起：`es_done` 处两边都是 `P3`；接着 D 放弃等待，把键 0 上的登记也撤掉，`es_deeper` 处两边都是整个组件体 |
| Z3 | 对照 fork 的 freer 包与 `ForestResume.v`，写清是否适用。**已完成** (2026-12-28)：适用，`Ext/RewindSaved.v` 证了包的取法也等于 `resume`；不在范围里的见第 7 节 |

优先级低于 [PUBLISH.md](PUBLISH.md)：那边改变用户看得到的行为，这里只补一段现在靠对拍支撑的论证。

## 7. 对照 fork 的 freer 包 (Z3)

对照的是 fork `94533a1` 的 `packages/freer/src/index.ts` (包 0.1.0，核心 `4.0.0-rc.16+fork.13`)。结论：Z2 的结果适用，但包记的东西与 rt.js 不同，取续点的地方也不同。

| | 记什么 | 留下 n 条指令时从哪里续上 |
|---|---|---|
| rt.js | 每项记 `at` 与 `out`，随撤销弹出 | 最新留下的一项：把它的节点用在它的输出上，即 `focus` |
| freer 包 | 整次加载的轨迹 `prev`，每条指令记自己的节点 `at`，另记加载停下的节点 `end`；不记输出 | 第一条被撤的指令自己的节点 `prev[n].at`；一条也没有撤时是 `end` |

两处是同一个程序：帧 f 被撤掉以后，剩下的路径走到 `at f` (`path_pop`)，而最早被撤的那一帧，它的 `at` 就是留下的部分走到的地方。所以包不需要输出。撤得更深时 (`es_deeper`)，包的轨迹也不用改，仍是出发时那次加载的，只是 n 变小。

`Ext/RewindSaved.v` 证了：

- `saved_at fs e n` 是包的取法。`saved_path`、`saved_focus`：在走到 `e` 的路径上，它就是留下的 n 帧走到的程序，与 rt.js 的 `focus` 相同。
- `away_frames`：fiber 离开 `PRun` 以后，直到恢复之前，它的帧只会从头上去掉。所以剩下的帧总是出发时那次加载的最早 n 帧，中间放弃等待、再撤得更深也一样。
- `saved_done`、`saved_deeper` (从 `init` 出发的是 `run_saved_done`、`run_saved_deeper`)：`es_done`、`es_deeper` 的其余前提成立时，`resume` 的结果等于 `saved_at`。范围与前提同 Z2。
- `forest_saved_done`、`forest_saved_deeper`：累加器按 `ForestResume.v` 从效应树林读出时也成立。

**`ForestResume.v` 的读法漏了读。** 它把每个顶层效应读作一项，并说 fork 从第 n 个留下的效应之后续上。可是读服务在演算里也是一项，核心只把它记进回卷日志，没有效应。包越过没变的读，从变了的那次读续上：程序 `put a; read c; read b; …` 里 b 变了，留下的效应只有一个，续点却在两条指令之后。定理本身没有错，它们对任何树林成立；要改的是读法：每次读也算一个节点，没有子项。注释与 [FREER.md](../../edsl/FREER.md) 33.9 已照此改。

**包确实这样取，靠测试。** `edsl/test/resume-point.mjs` 在真实的包上跑随机的 put 与读：重启一个提供者，或先后撤掉两个再装回，然后核对执行了哪些节点。种子 1、2 各 300 例，共 1200 次回卷，全部一致；其中 336 次最后留下的是一次读，按"只数效应"的读法会算错。

**不在范围里的：**

- **选择点。** 接住失败以后，处理器的节点不在从组件体出发的路径上。这里两边也确实不同：回卷撤到处理器里的指令时，包从那条指令续上，rt.js 从最后留下的一项之后续上，会把失败过的主体再走一遍 (FREER.md 27.3 第 3 条)。
- **`par`。** 包把整个区域并成一步，其中的效应没有自己的节点。
- **停在 `await` 的加载。** 核心把它算作 Active，`end` 是 `await` 那个节点。演算里这是 `Ext/RewindOpt.v` 的换组件，续点由 `cresume` 判定。
- **放弃在途的加载。** 演算的 `es_rewind` 也允许从 Loading 出发，核心只回卷走完的加载，所以包用到的只是定理的一部分。
