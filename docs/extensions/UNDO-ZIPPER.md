# 撤销栈是 zipper 的路径 (设计草案)

2026-12-28。状态：Z1 已完成 (`theories/Ext/RewindFrames.v`，实例 `theories/Examples/RewindFramesEx.v`)，不依赖任何公理；Z2、Z3 还没有做。形式化的对象是已有的局部回卷 (`theories/Ext/Rewind.v`、`RewindResume.v`)，不引入新的行为。

## 1. 观察

加载中的 fiber 有两半：累加器 `acc` 记着已经走过的步骤，程序 `P` 是剩下的部分。两者合起来是组件体这棵树上的一个 zipper (Huet 1997)：`P` 是焦点，`acc` 是从根到焦点的路径。`L-Step` 把焦点往下移一步，回卷沿路径退回。

不过 `acc` 记得不全。`UOp k p t g` 有撤销用的 `g`，却没有当时的程序节点与操作的输出，所以单凭它退不回原来的焦点。各处的补法不同：

| | 怎样得到续点 |
|---|---|
| `Rewind.v` 的 `es_done` | 作为前提给出：存在一条迹 `Tr` 产生留下的项 |
| `RewindResume.v` | `resume` 从组件体开始，沿留下的项重放 (`walk`)，每个操作的输出在重放的状态上重算 |
| rt.js | 每项记下 `at` (交出这条指令的节点) 与 `out` (输出)，直接取用 (`_mark`、`_resumeFrom`) |

rt.js 记的正是缺的那部分，但"记下的续点等于 `resume` 算出的续点"现在只靠对拍支撑 ([ROUTES.md](../ROUTES.md) 第 5 条路线)。本文打算在模型里证明**记帧这种做法**是对的。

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

| 命题 | 内容 | 预计的证法 |
|---|---|---|
| `path_step` (已证) | 设 `WF γ`。核心的每一步，编排与反应也在内，都保持 `FrInv`：帧与累加器的项一一对应，种类与键相同 (`fits`)；从组件体经过这些帧，Loading 时走到剩下的程序 `P`，Active 时走到 `PDone`，Unloading 时走到某个程序。`path_run`：从 `init` 出发的任何执行上都成立 | 按标签分情形，不需要服务假设。`WF` 只用来说明新编号没有被占用 |
| `path_pop`、`path_undo` (已证) | 去掉表头的帧 f，剩下的帧走到 `at f`；`L-Undo` 正是去掉这一帧 | 对 `Path` 反演 |
| `path_suffix` (已证) | 撤销任意多项以后，剩下的帧仍是一条路径，它走到哪里只看最新的一帧 (`focus`，即那一帧的 `next`；没有帧时是组件体)。rt.js 的 `_resumeFrom` 就是这样取续点的 | 归纳 |
| `path_tr` | 可达的执行里，设累加器的某个后缀对应迹 `evs`，相应的帧走到 P，则 `Tr c ρ evs P` | 与下一条对执行的长度一起归纳。加帧时用 `EPInv`：每个 Loading 状态的当前程序都有迹；去帧用 `tr_drop` 与 `tr_det` |
| `frame_resume` | `es_done` 的其余前提成立时，栈顶帧的 `next` 等于 `resume` 的结果 | `path_tr`，加上 `tr_narrow` 与 `resume_tr`。`es_done`、`es_deeper` 续上的程序由前提里的迹给出，所以 `Path` 在这两步之后仍成立，也要靠这一条 |

有两点要留意：

1. **输出用实际值，不重算。** 帧里的 `out` 来自真实执行，令牌是真的；`walk` 用令牌 0 在重放的状态上重算。两者相等靠 `TokIrr` 与 `WellBehaved`，`EPInv` 的证明已经用过这些前提。所以 `path_step` 比 `frame_resume` 需要的前提少。
2. **换了视图的 fiber。** 回卷以后程序在 `drop c ks` 下继续，组件体不变 (`Hbody`)，因此 `Path` 的起点也不变。`es_resume` 换回 `c` 时同理。

Z2 的两条不包括带编排的执行，与 `RewindResume.v` 相同；Z1 没有这个限制。

## 4. 得到什么，得不到什么

- **Z2 做完以后得到。** 模型里"记帧"与"重放"给出同一个续点，rt.js 的 `at`、`out` 有了对应的定理。对 fork 的 freer 包是否也适用，要先对照 `Ext/ForestResume.v`：它的切点是按效应树林说的。
- **得到。** 一个更直接的讲法：加载是在树上往下走，回卷是往回走。可以用在 `dsh1.rkt` 讲局部回卷的一节。
- **得不到。** rt.js 的代码确实照此记帧，仍然靠对拍。选择点 (`frames`) 与 `par` 分支里的项也不在这个模型里，那是 `Catch.v` 与 `Par.v` 的事。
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
| Z2 | `path_tr`、`frame_resume` |
| Z3 | 对照 fork 的 freer 包与 `ForestResume.v`，写清是否适用 |

优先级低于 [PUBLISH.md](PUBLISH.md)：那边改变用户看得到的行为，这里只补一段现在靠对拍支撑的论证。
