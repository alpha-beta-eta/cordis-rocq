# difftest：演算与 Cordis 的差分测试

在真实的 Cordis 上运行由同一份规格生成的插件，记下每个生命周期事件，再把事件序列在
`theories/Calculus.v` 的 `step` 上重放：每个事件都必须是演算允许的一步，走完之后演算的状态必须与
Cordis 的快照一致。这是 [DESIGN.md](../docs/calculus/DESIGN.md) D6"精化"的第一步：在证明精化之前，先用测试找出
模型与实现对不上的地方，每一处都给出能重放的最短见证。

它检查的方向是**实现 ⊆ 演算**：观察到的每个 Cordis 执行，都应当是演算的某个执行。反方向（演算能走的
Cordis 都能走）不检查；只在 Cordis 落定时要求演算也走不动（下面的"静止"）。用例是有界枚举，
属于欠近似：报出的分歧一定真实存在，没报的不等于没有。

## 运行

在 WSL 中运行，需要 node 22 和 OCaml（opam 的 `ocamlopt`）。Cordis 源码与 TS 转译沿用
[checker/](../checker/) 的加载钩子（首次运行时 `checker/setup.sh` 会准备好）。默认测 dsh 的 Cordis：`checker/setup.sh`
把 dsh 源码里 vendored 的那份复制到 `checker/.vendor/`，来源提交记在 `checker/.vendor/SOURCE`（现在是 dsh `9e7a095`）；
`run.sh` 只在 `.vendor/` 不存在时才调用它，dsh 更新后要手动重跑 `sh checker/setup.sh`。`CORDIS_ENTRY` 换成别的 Cordis 源码。

```sh
sh run.sh 4                       # 长度不超过 4 的编排脚本, 约 27 万个用例, 半分钟
DIFFTEST_STYLE=gen NAME=dsh-gen sh run.sh 4          # 插件写成 async 生成器
DIFFTEST_STYLE=edsl NAME=edsl sh run.sh 4            # 插件写成 EDSL 程序, 经 edsl/runtime/cordis.js 运行
DIFFTEST_STYLE=edsl DIFFTEST_LIB=intersect NAME=edsl-intersect sh run.sh 4   # 带载荷的反应, 见"EDSL 写法"末尾
CORDIS_ENTRY=~/.cache/cordis-edsl/upstream-1d10b98/packages/core/src/index.ts NAME=upstream sh run.sh 4   # 上游 rc.14 (1d10b98, edsl/check.sh 从 fork 仓库导出; 原先用 D:\cordis 的检出, 它也停在这个提交)
CORDIS_ENTRY=~/.cache/cordis-edsl/upstream-8dece7f/packages/core/src/index.ts NAME=rc16 sh run.sh 3   # 上游 rc.16, 见"rc.16 一代上的对拍"
DIFFTEST_MUTANT=fifo NAME=mutant-fifo sh run.sh 3     # 种一个已知错误, 检查测试本身
DIFFTEST_SCHED=ctl NAME=t2 sh run.sh 3                # 服务操作的完成时机由测试控制 (T2), 见下文
DIFFTEST_PERMUTE=1 DIFFTEST_SCHED=ctl NAME=t2p sh run.sh 3   # 再让模型一侧对可交换的逆换序 (T2 的后半)
```

（2026-12-24）EDSL 写法经 `edsl/runtime/cordis.js`，它现在先认 Cordis 的版本与代际，只支持 dsh 带的 `@deepseek-ai/cordis@4.2.1`（edsl/FREER.md 第 28 节）。所以 `DIFFTEST_STYLE=edsl` 配上 `CORDIS_ENTRY` 指向上游时，用例在 `toCordis` 处就被拒。核心组件库的写法不经适配层，不受影响。

（2026-12-24，稍后）适配层按代际分了内核，也支持上游 rc.16（`8dece7f`）与当时的 fork（edsl/FREER.md 第 29 节；fork 现在走 fork 线，第 33 节）。上游 rc.14（`D:\cordis` 的 `1d10b98`）仍被拒。驱动 `cordis/run.mjs` 随后也按代际改了，三种写法都能在 rc.16 一代上对拍，见下文"rc.16 一代上的对拍"。

汇总写到 `.out/summary-<NAME>.md`：按分歧归组，每组给出最短见证和到分歧为止的事件。
`calc/calculus.ml` 是抽取出来的代码，已提交；改了演算之后在仓库根目录重新抽取：

```sh
coqc -Q theories Cordis -Q errors/theories CordisErr difftest/Extract.v   # 要先构建 errors/
```

## 结构

| 文件 | 内容 |
|---|---|
| `Extract.v` | 演算的实例（键、名字、值都是自然数，唯一的服务是 `Services/Registry.v` 的登记表，组件以编号命名），加上读状态的几个函数；另有一个以 `Services/Listeners.v`（贡献多重集）为服务的实例，供 edsl 写法用；抽取到 OCaml |
| `calc/calculus.ml` | 抽取结果：演算自己的 `step`，以及 `denabled`（当前能走的生命周期规则） |
| `calc/replay.ml` | 重放驱动：把事件映射成标签，调 `step`，比较状态 |
| `cordis/gen.mjs` | 组件库与编排脚本的枚举 |
| `cordis/run.mjs` | 在 Cordis 上运行用例，记下事件和快照 |
| `cordis/summarize.mjs` | 归组，挑最短见证 |
| `cordis/gen-intersect.mjs` | 带载荷的反应的用例（`DIFFTEST_LIB=intersect`）：`rt/gen-intersect.mjs` 的组件库与脚本，去掉插入冲突 |
| `ExtractRt.v`、`rt/` | 对 EDSL 的运行时 `edsl/runtime/rt.js` 做同样的事，比较粒度是单个标签，见下文"rt.js 对拍" |
| `ExtractKeys.v`、`keys/` | rt.js 的键卫生模式对 `keys/theories/Scoped.v` 的 `kstep`，见下文"rt.js 键卫生对拍"；`KEYS_LIB=ext` 带外部读取（`KeysAsync.v`） |
| `ExtractContrib.v`、`contrib/` | rt.js 的贡献键推导 (`resolveContrib`、`chainContrib`) 对 `Contrib.v`、`ContribOrder.v` 的 `resolve`、`parties`、`chain`，见下文"贡献键推导的对拍" |
| `ExtractKeysExt.v`、`keysext/` | rt.js 的键卫生与可选依赖、交集生命期的组合，对 `keys/theories/KeysOptional.v` 的 `kostep` 与 `KeysIntersect.v` 的 `kistep`，见下文"键卫生组合的对拍" |
| `ExtractCompose.v`、`compose/` | 不经 rt.js：每种小语言（核心、键、可选依赖、交集生命期）的程序与它所在的组合（`kstep`、`kostep`、`kistep`）锁步走遍有界的全部交错，见下文"小语言在组合里" |
| `ExtractLayer.v`、`layers/` | rt.js 的分层所有者 (`edsl/runtime/layers.js`) 在随机调度下的每一步，对 `Layer.v` 的 `eff_val`、`lparties`、`eff_wrap`，见下文"分层的对拍" |
| `ExtractRewind.v`、`rewind/` | rt.js 的局部回卷（freer 形式的程序）对 `Ext/Rewind.v` 的 `EStep`，见下文"局部回卷的对拍" |
| `ExtractCatch.v`、`catch/` | rt.js 的局部 catch（freer 程序的选择点）对 `Ext/Catch.v` 的 `CStep`，见下文"局部 catch 的对拍" |
| `ExtractI1.v`、`i1/` | EDSL 分析器的 I1 检查（提供的线性）对 `Edsl/ProvLinear.v` 证过的 `i1_errors`，见下文"I1 检查的对拍" |

## 怎样对应

**插件。** 组件规格是演算的程序：`['op', k, x, v]` 是 `POp k (Register x v)`，`['provide', k]` 是
`PProvide k ∅`，`['spawn', c]` 是 `PSpawn c`，`['fail']` 是 `PFail`。生成的 Cordis 插件 inject 声明的依赖
（服务名 `s<k>`），每条指令之前 `await` 一次。键 k 的服务值是一张登记表：`register` 在名字被占用时抛错
（对应 `rrun` 返回 `None`），返回的 disposer 删掉这一项（对应逆 `upd · x None`）。插件有两种写法：
async 函数（操作经 `ctx.effect` 登记逆）和 async 生成器（每个操作 `yield` 它的逆，即 EDSL 的写法）。

**事件到标签。** Cordis 一侧记下的事件有：fiber 创建（`internal/plugin`）、状态变化（`internal/status`）、
登记表上的操作与撤销、provide 与撤回（从 `reflect.store` 删除）、编排请求。每个事件对应的标签：

| Cordis 事件 | 演算 |
|---|---|
| 编排者创建 fiber | `OInsert c` |
| fiber p 在加载中创建子 fiber | `LStep p`（p 的下一条指令是 `PSpawn c`） |
| 操作成功 / provide | `LStep n`（下一条指令须是这个操作 / 这个键） |
| PENDING → LOADING | `LBegin n` |
| LOADING → ACTIVE | `LStep n`（`PDone`，要求 target 未变） |
| LOADING → UNLOADING | 加载失败时 `LStep n`（`PFail`、被拒的 `POp`、键已被占的 `PProvide`）；有未生效的 restart 时 `ORestart n`；否则 `LDivert n` |
| ACTIVE → UNLOADING | 有未生效的 restart 时 `ORestart n`，否则 `LLeave n` |
| 撤销一项 / 撤回一个键 | `LUndo n`（累加器的头必须正是这一项） |
| UNLOADING → PENDING / FAILED / LOADING / DISPOSED | `LUnloaded n`，之后分别不再走 / 不再走 / `LBegin n` / `LRemove n` |
| FAILED → PENDING / LOADING（`update`） | `OReset n`（之后 `LBegin n`） |
| fiber 的 uid 被清空（开始 dispose） | 顶层 fiber：`ODispose n`；p 的子 fiber：`LRetireChild p` |

另外每个事件之后，若某个 Unloading fiber 的累加器头是 `USpawn m` 而 m 已被移除，就走它的 `LUndo`
（Cordis 没有对应的事件）。

编排请求（restart、update）在 Cordis 里不立即生效：加载中的 fiber 被 restart 时，apply 照样跑完，
到加载结束时才转入 UNLOADING。所以 `ORestart` 记在它**第一次可见的时刻**，即那次状态变化，而不是发出
请求的时刻。这是把外部输入线性化到它生效的那一点，得到的仍是演算的一个执行。被拒绝的请求
（例如 restart 已移除的 fiber）要求演算也拒绝。

**比较什么。** 每个事件之后比较：每个 fiber 的状态（PENDING ↔ `Inactive ⊥`，FAILED ↔ `Inactive ξ`，
LOADING / ACTIVE / UNLOADING ↔ 同名状态，DISPOSED ↔ 不存在），每个键的绑定（提供者，登记表在全部名字上
的内容）。只放过一处：从未加载过的 fiber 被 dispose 时，dsh 的 Cordis 让它经过一次 UNLOADING（清理激活前
登记的效应），演算在它开始 dispose 时就把它从 Inactive 移除（`LRemove` 记在这一刻）。每次 Cordis 落定（没有 fiber 有在途的加载或卸载）时，要求演算**静止**：
没有任何生命周期规则能走（`denabled` 为空）。

**组件库**（`cordis/gen.mjs`）：

| 组件 | 依赖 | 提供 | 程序 | 针对 |
|---|---|---|---|---|
| P | | k0 | provide k0 | 提供者 |
| C, C2, C3 | k0 | | 1、2、3 个操作 | 依赖、LIFO 撤销、中途放弃（差异 h） |
| Cx | k0 | | 与 C 同名的操作 | 操作被拒 |
| F | k0 | | 一个操作，然后 fail | 加载失败与回滚 |
| Sp / Ch | k0 | | 操作、spawn Ch、操作 / 一个操作 | 子 fiber（差异 j） |
| Pw, PF | | k0 | provide 后操作 / provide 后 fail | 提供者用自己的服务；提供者失败；提供冲突（差异 c） |
| Q / R | k0 / k1 | k1 / | 链式依赖 | 依赖链上的级联 |

编排脚本：insert、dispose、restart、reset（`fiber.update`）的序列，每步之后落定；另有一类脚本在某个
组件加载到第 j 条指令之前插入一个动作（加载中途的 dispose、restart、insert）。长度超过 2 的脚本
不再插入与在场 fiber 提供同一个键的组件：这个分歧（差异 c）已知，而重放停在第一个分歧处，它会遮住之后的
一切。

## 结果（2026-11-25）

dsh vendored 的 Cordis（4.0.6-alpha.1，dsh `fcc0ad4`）与上游 Cordis（`D:\cordis`，`7f92195`），
编排脚本长度不超过 4：

| 目标 | 插件写法 | 用例 | 一致 | 差异 c | 差异 e |
|---|---|---|---|---|---|
| dsh | async 函数 | 269 799 | 262 582 | 1 452 | 5 765 |
| dsh | async 生成器 | 269 799 | 262 936 | 1 452 | 5 411 |
| 上游 | async 函数 | 269 799 | 262 582 | 1 452 | 5 765 |
| 上游 | async 生成器 | 269 799 | 262 936 | 1 452 | 5 411 |

dsh 与上游对每个用例的判定都相同；有 72 个用例分歧所在的事件序号差一，因为 dsh 让从未加载过的子 fiber
在 dispose 时多经过一次 UNLOADING（上游直接置为 DISPOSED）。这个 fiber 没有效应可撤，演算在它开始 dispose
时就把它移除，两者都在演算之内（见"比较什么"）。

除了这两类，没有别的分歧：没有状态不一致、没有演算不允许的加载或卸载步骤、没有守卫被越过，
Cordis 落定时演算也总是静止。差异 h 的两种行为都在演算之内：async 函数写法让加载跑完（落地任意多步），
生成器写法落地在途的一次迭代后停下（例如 C3 加载到一半时 P 被 dispose，第二个操作落地，第三个被放弃）。

### 差异 c：插入时不检查提供冲突

最短见证：`insert P, insert P`。Cordis 接受第二个 P，它的 fiber 开始加载，到 `ctx.provide` 时才因重名失败；
演算的 `O-Insert` 不接纳提供集合与在场 fiber 相交的组件。这就是 DESIGN 第 2 节 c 条的建议
（插入时拒绝冲突）所针对的差距，也是 checker 在真实插件上看到的撞名问题的根源。

### 差异 e：子 fiber 还没退出，父 fiber 先撤销了更早的效应

最短见证：`insert P, insert Sp, dispose Sp`（Sp 的程序：登记 x5，spawn Ch，登记 x6；Ch 登记 x7）。
Cordis 落定后，这条见证的事件依次是：

```
   ev orch dispose 1
   ev status 1 ACTIVE UNLOADING 0
   ev undo 1 0 6                  Sp 撤销 x6
   ev status 2 ACTIVE UNLOADING 0 Ch 开始卸载
>> ev undo 1 0 5                  Sp 撤销 x5, 而 Ch 还在 UNLOADING, x7 还在
   ev undo 2 0 7
   ev status 2 UNLOADING DISPOSED 0
```

演算按 LIFO 逐项撤销，撤到 `USpawn` 时先请子 fiber 退出，等它被移除后才继续（差异 j），所以 x5 要等 Ch
移除之后才撤。Cordis 按逆序**启动**全部 disposer 但并发执行（`Promise.all`），子 fiber 的 dispose 是异步的，
排在它前面登记的效应在子 fiber 卸载完之前就撤掉了：子 fiber 的清理看到的是被拆了一半的父 fiber。
DESIGN 第 2 节 e 条与 2.1 节记的正是这一点，上游的约定是"互相依赖的效应放进同一个效应迭代器"；
这里给出了不借助任何约定的三步见证，dsh 与上游都复现。

### 变异检查

为确认测试能发现错误，在 Cordis 或测试服务里种三个已知的错误（脚本长度 3，13 310 个用例）：

| 变异 | 内容 | 新出现的分歧 |
|---|---|---|
| `leak` | disposer 不删登记项 | 1 216 个用例，绑定内容不一致 |
| `fifo` | 卸载时按登记顺序启动 disposer | 587 个用例，撤销次序 6 组（如 C2 先撤 x2 再撤 x3，Pw 先撤回 k0 再撤 x8） |
| `noguard` | 依赖者不进提供者的 `dependents` | 338 个用例越过守卫（提供者在依赖者还在时撤回服务或撤销效应） |

三个都被发现，而且都有两三步的见证。


**2026-12-02 重跑**（async 函数写法，长度不超过 4）：上游 `1d10b98`、dsh 当前 vendored 的 4.2.0-alpha.2
（dsh `841f76d`，经 `CORDIS_ENTRY` 指向 `vendor/cordis/src/index.ts`）、dsh `fcc0ad4` 的快照，三者结果与上表的
第一行相同：262 582 个一致，分歧只在差异 c（1 452）与 e（5 765）。上游 #401 把 `fiber._error` 改名为
`_failure`，#398 加了 UPDATING 状态，`cordis/run.mjs` 与 `calc/replay.ml` 已兼容两边：UPDATING 算 Active，
UPDATING 到 UNLOADING 按 ACTIVE 到 UNLOADING 处理。

（2026-12-22 注：本地 `D:\cordis` 仍停在 `1d10b98`，上面"运行"一节的 `CORDIS_ENTRY=/mnt/d/cordis/...` 跑的就是它；上游已到
`8dece7f`（2026-12-21），没有重跑。`8dece7f` 新增了 VALIDATING 状态（#474/#479，只在配置校验异步时出现）、去掉了
`fiber.uid`（#470），并弃用了 `Context` 上的事件方法（#478，`root.emit` 仍能用），`cordis/run.mjs` 要先跟上这些再重跑。
差异 e 的根源在 `8dece7f` 未变：卸载时仍按逆序启动全部 disposer、`Promise.all` 并发执行（`fiber.ts:786-802`）。）

同一目录下另有两个单独的见证脚本，用同样的加载钩子运行：`cordis/teardown-order.mjs`（差异 e：子 fiber 的
异步清理读不到父 fiber 提供的服务）与 `cordis/effect-inflight.mjs`（cordis#305）。结果见 DESIGN.md 2.1 节。
`cordis/parent-child.mjs`（2026-12-22）：差异 j、k，父 fiber 卸载完成前等子 fiber、`ctx.effect` 可单独撤销，上游 `8dece7f` 与 dsh `9e7a095` 相同，见 DESIGN.md 2.1 节。
`cordis/load-fail-stale.mjs`（2026-12-22）：依赖换掉以后作废的加载出错，上游从 #467 起记成失败、依赖回来也不再加载（dsh `9e7a095` 照旧重新加载），见 SUGGESTIONS.md 2.4 节。

## 受控的完成时机（T2，2026-12-08）

[docs/research/verification.md](../docs/research/verification.md) 的 T2：服务操作何时完成由测试决定，而不是一律同步完成。
`DIFFTEST_SCHED=ctl sh run.sh 3`（fn 与 gen 写法；edsl 写法的适配层有自己串行的撤销栈，不在此列）。

- **服务。** 登记表的 `register` 返回 promise，登记（以及名字已占用时的拒绝）在放行时才生效；返回的 disposer 也返回
  promise，删除在放行时生效。插件等登记完成再走下一条指令：fn 写法把在途的登记交给 `ctx.effect` 作异步 setup 并 await
  它，gen 写法 await 之后 yield 逆。日志行在放行时记，所以轨迹仍是一步一事件。
- **调度。** 事件循环空下来而有在途的操作时，测试放行一个。用例的 `sched` 是一串选择：`0` 放最早发起的，`1` 放最晚发起的，
  用完之后一律放最早的。结尾的 `0` 多余，所以取长度不超过 3、以 `1` 结尾的串加上空串，共 8 种（`cordis/gen.mjs` 的
  `SCHEDS`），每个编排脚本各跑一遍。Cordis 卸载时按逆序启动全部 disposer、并发等待（`Promise.all`），放行次序于是决定
  撤销完成的次序。
- **replay 不变。** 它照旧要求撤销按 LIFO 落在累加器的头上；T2 量的正是不按 LIFO 完成的有多少、是什么样子。

结果（dsh vendored 的 Cordis，即当时 `checker/.vendor/` 里的那份；每个脚本 8 种放行次序；长度 4 用 8 个分片约 6 分钟）：

| 长度 | 写法 | 用例 | 一致 | 差异 c | 子 fiber 早退 | 撤回先于撤销 | 同一 fiber 的撤销乱序 |
|---|---|---|---|---|---|---|---|
| 3 | async 函数 | 106 480 | 98 616 | 4 352 | 952 | 2 400 | 160 |
| 3 | async 生成器 | 106 480 | 98 424 | 4 352 | 920 | 2 616 | 168 |
| 4 | async 函数 | 2 158 392 | 2 018 535 | 11 544 | 49 526 | 75 080 | 3 707 |
| 4 | async 生成器 | 2 158 392 | 2 015 724 | 11 544 | 48 164 | 79 144 | 3 816 |

没有状态不一致，没有越过守卫，没有卡住，Cordis 落定时演算也总是静止。同样的脚本不控制完成时机（13 310 个用例）时，
撤销次序的分歧只有差异 e 的一组（103 / 91 个用例，`insert P, insert Sp, dispose #1`）。三类新的都是差异 e 在异步逆上的样子：

- **撤回先于撤销**（`insert Pw, dispose #0`，最早的先放时就出现）：Pw 先提供 k0，再在自己的服务上登记 x8。卸载时撤回 k0 是同步的，
  x8 的撤销还在途，于是服务先被撤回、x8 的撤销后落在已经撤回的服务上。演算要求先撤 x8。变异 `fifo` 的"Pw 先撤回 k0
  再撤 x8"是同一个现象，这里不用种错误就出现了。
- **同一 fiber 的撤销乱序**（`insert P, insert C2, dispose #1`，放行次序 `001`）：C2 先后登记 x2、x3，两个撤销并发，先放行
  x2 的撤销。登记表上两个逆可交换（名字不同），终态与 LIFO 相同，这正是 D6 的判据"逆两两可交换时无害"；对逆不可交换的
  服务就是错的。
- **子 fiber 早退**（`insert P, insert Sp, dispose #1`）：不控制时机时是"父 fiber 先撤 x5"，现在 x6 的撤销还在途，子 fiber
  已经开始卸载；演算要等 x6 撤完、撤到 `USpawn` 时才请子 fiber 退出。

变异检查（长度 3）：`leak` 多出 42 组绑定不一致（如 `insert P, insert F` 之后 x4 没撤掉），`noguard` 多出 1 280 个
越过守卫的用例，与不控制时机时一样都能查出来。

为了跑得动，放行次序在 `cordis/run.mjs` 里展开（用例文件不变），轨迹逐个用例写出。

**后半：模型一侧对可交换的逆选排列（2026-12-08）。** 上面的 replay 在第一个分歧处停下，乱序之后的事件没有核对。
`DIFFTEST_PERMUTE=1` 时，Cordis 完成的撤销（或开始退出的子 fiber）不在累加器头上，但与排在它前面的每一项都可交换，
replay 就在模型一侧把它挪到头上，照常走 `LUndo`（或 `LRetireChild`），继续核对；这样的用例记成 `<id> ok permuted <次数>`。
可交换的判据（`calc/replay.ml` 的 `commutes`）：登记表上两个逆可交换，除非是同一个键的同一个名字；撤回一个键与别的键上的
逆可交换；子 fiber 的退出与某一项可交换，当且仅当子 fiber 自己累加器里的每一项都与它可交换。挪不过去的报 `noncommute`，
指出挡住它的那一项。只用于登记表（edsl 写法的适配层自己串行撤销）。

这是在演算之外放宽了一步：换序之后的执行不是演算的执行，而是与某个演算执行只差可交换的逆的次序，终态相同（D6 的判据）。
撤回与同一个键上的逆不算可交换：两种次序的绑定终态都是"没有"，但先撤回时，逆落在已经撤回的服务上，对真实服务（关掉的
文件、断开的连接）就是 cordis#305 那样的错，所以不放过。

结果（`DIFFTEST_PERMUTE=1 DIFFTEST_SCHED=ctl`）：

| 长度 | 写法 | 用例 | 一致 | 其中换过序 | 差异 c | 不可交换 |
|---|---|---|---|---|---|---|
| 3 | async 函数 | 106 480 | 99 416 | 800 | 4 352 | 2 712 |
| 3 | async 生成器 | 106 480 | 99 232 | 808 | 4 352 | 2 896 |
| 4 | async 函数 | 2 158 392 | 2 056 176 | 37 641 | 11 544 | 90 672 |
| 4 | async 生成器 | 2 158 392 | 2 053 216 | 37 492 | 11 544 | 93 632 |

子 fiber 早退与同一 fiber 的撤销乱序全部换序走通，之后的执行也都在演算之内（没有状态不一致，没有越过守卫，落定时静止）。
剩下的只有一组，`insert Pw, dispose #0`：提供者撤回自己的服务时，它在这个服务上登记的撤销还在途。不控制完成时机时
（`DIFFTEST_PERMUTE=1 sh run.sh 3`），差异 e 的 103 个用例也都换序走通：在登记表上，父 fiber 先撤销更早的效应是无害的；
有害的是 `cordis/teardown-order.mjs` 那种子 fiber 经父链读父 fiber 的服务，它不在演算内。

变异检查（长度 3）：`leak` 照样报出绑定不一致（8 624 个用例），`noguard` 照样越过守卫（1 280 个）。`fifo`（按登记顺序启动
disposer）在换序之下与正常运行结果相同：登记表上的逆可交换，这正是放宽所接受的；要查它得用不换序的模式。

局限：放行次序只枚举了 8 种；可交换的判据是对登记表写的，换了服务要另给。

## 范围与局限

- 只有一个服务（登记表），只用 `Register`；没有 `O-React`（运行期反应）、可选依赖、isolate、`ctx.get`
  这些扩展与越界用法。
- 插件只经声明的依赖或自己提供的键操作；沿父链访问祖先的服务（DESIGN 2.1 节 e）不在演算内，没有测。
- 事件之间的中间状态不比较；比较的粒度是事件。restart 按它生效的时刻线性化（见上）。
- 抽取用了 `ExtrOcamlNatInt`（`nat` 映射到 OCaml 的 `int`），这是标准的可信抽取，数值都很小。
- 一处已知的说明性放宽（从未加载过的 fiber 被 dispose 时的 UNLOADING），见"比较什么"。

## EDSL 写法（2026-11-29）

`DIFFTEST_STYLE=edsl`：组件库的每个组件写成 EDSL 程序（`I.put`、`I.provide`、`I.spawn`、`I.fail`），经
适配层 `edsl/runtime/cordis.js` 变成 Cordis 插件，在同一个 Cordis 上运行，事件序列用同一个 replay 判定。

- **服务换成贡献多重集。** EDSL 的服务是贡献模型，`['op', k, x, v]` 写成 `put(k, x)`。轨迹以
  `service listeners` 一行声明，replay 对这样的用例改用 `Extract.v` 中以 `Services/Listeners.v` 为服务的实例，
  绑定的内容比较排序后的贡献。登记表的撞名在这里不再失败。
- **事件来自适配层的观察钩子**（`hooks.observe`，只供测试）：贡献生效与撤回、提供；撤回服务仍由 store 的
  Proxy 记下。
- **中途动作同步执行。** 适配层的插件体是同步生成器，挂在 (c, j) 上的动作在交出第 j 条指令之前执行，不像
  fn、gen 写法那样再让出一次事件循环。
- **失败按视图记录（2026-11-29）。** 适配层按 `errors/ViewFail.v` 处理失败（PROTOTYPE.md 10.5）：依赖消失或换了
  提供者，失败即清除。replay 对 edsl 用例改用 `Extract.v` 中这个实例的 ViewFail 版本（`lvstep`、`lvenabled`），
  在核心状态旁边记 `fview`：没有编排者 reset 的 FAILED → PENDING/LOADING 对应 `VClear n`，落定时的静止检查
  也算上 `VClear`。核心写法（fn、gen）的 replay 同时收紧：FAILED → PENDING/LOADING 原先一律当作 OReset，
  现在必须有一次编排者的 reset 在等，否则记为 `clear` 分歧（Cordis 自己从不清除失败，所以 fn、gen 没有
  这类分歧）。长度 4 的对拍查出过适配层第一版的一个错：失败的加载还在卸载时依赖就消失了，适配层在卸载中途
  清除失败，Cordis 报 PENDING 而演算还在 Unloading（32 个用例）；改成卸载完再判断之后消失。

**结果。** 长度不超过 4，269 799 个用例，41 秒：

| 写法 | 一致 | 差异 c | 差异 e |
|---|---|---|---|
| async 函数（fn） | 262 582 | 1 452 | 5 765 |
| async 生成器（gen） | 262 936 | 1 452 | 5 411 |
| EDSL 经适配层（edsl） | 268 347 | 1 452 | **0** |

差异 c 是宿主层的事（插入时不检查提供冲突），插件怎么写都改不了，三种写法的用例完全相同。差异 e
（父 fiber 在子 fiber 卸载完之前撤销更早的效应）在 edsl 写法下消失：适配层把子 fiber 的 disposer 从 Cordis
的 fiber 上摘下，放进自己按 LIFO 串行执行的撤销栈。没有别的分歧，Cordis 落定时演算也总是静止。

**变异检查。** 让适配层把子 fiber 的 disposer 留给 Cordis（即用 Cordis 自己的 `Promise.all`），长度 3 的
13 310 个用例中多出 107 个差异 e 的分歧（`retire-early` 103 个，`undo-order` 4 个），最短见证
`insert P, insert Sp, dispose #1`，与 fn 写法的差异 e 是同一个现象。去掉适配层的 ViewFail（失败停在
FAILED，Cordis 原来的行为），长度 3 多出 27 个 `not-quiet` 分歧：Cordis 落定了，演算还能走 `VClear`，
见证之一 `insert P, dispose #0, insert F @P:0`。

**带载荷的反应（交集生命期，2026-12-04）。** `DIFFTEST_STYLE=edsl DIFFTEST_LIB=intersect sh run.sh 4` 把 rt.js 对拍用的第二个
组件库（`rt/gen-intersect.mjs`，下文"rt.js 对拍"末尾）搬到 Cordis 一侧：门 G、G′ 的处理器族 `e ↦ b + e` 写成带作用域的反应，
脚本多一种动作 `emit e`（`root.emit('agent', { agent: e })`）。

- **键作用域。** 适配层原先只认宿主定义的作用域（`defineScope`，如 dsh 的 agent）。现在宿主没有定义这个名字时，作用域实例
  `e` 就是键 `agent#e`，与 rt.js 相同，即 `Intersect.v` 的条目键：反应子 fiber 把它加进 inject，生命期由 Cordis 自己的依赖与
  守卫管；作用域端口的 put 落在这个键的绑定上，贡献记下端口名。A1、A2 就是普通的 EDSL 组件，提供 `agent#1`、`agent#2`。
- **replay。** `Extract.v` 加了 `lvicomp`、`lvprogN`、`lvreact`（与 `ExtractRt.v` 的同名定义相同，跑在 ViewFail 之下）。轨迹里
  `comp` 行多一列处理器的基；emit 期间新建、父 fiber 已知的 fiber 记成 `react <门> 0 <e> <子>`，映射为 `I-React`，其余标签用
  不带处理器的表。
- **插入冲突不进用例。** 差异 c 已由核心组件库见证，而 replay 在第一个分歧处停下，所以 `cordis/gen-intersect.mjs` 去掉"插入时
  已有在场的 fiber 提供同一个键"的脚本（rt.js 一侧拒绝这样的插入，rt 对拍保留它们）。

结果：第一次运行（长度 2）就有分歧，都是同一类：

```
insert G, emit 1 @G:0
>> react 0 0 1 1     G 还在加载 (它的 on 已执行), 适配层起了反应子 fiber; 演算的 O-React 只从 Active 的 fiber 起
```

适配层的监听器只看 `dead`（卸载开始），不看程序是否走完；rt.js 一直按 `phase === "active"` 判断。改为程序走完之后才响应
（`loaded`）之后，长度 3 的 2 599 个用例（312 次 `I-React`）、长度 4 的 39 637 个用例全部一致。核心组件库的 edsl 写法照旧只有
差异 c。变异检查（长度 3）：反应子 fiber 不依赖作用域键时 270 个用例分歧（`LBegin` 不可走：agent 不在，子 fiber 却加载了），
与 rt.js 一侧的同一变异是同一个现象。

## rt.js 对拍（2026-11-29）

（2026-11-30）rt.js 默认按键卫生（keys/）运行；这里的对拍对照的是核心演算，所以 `rt/run.mjs` 用 `new Manager({ keys: "core" })`，即原来的语义。（2026-12-17）rt.js 默认改为耐心调度（edsl/EDSL.md 第 16 节），`RT_SCHEDULE=eager` 对拍原来的调度；两者走的都是演算的标签，`sh rt/run.sh 3` 两种调度都是 53 240 次全部一致。键卫生模式对照 `keys/theories/Scoped.v`，见下文"rt.js 键卫生对拍"。

EDSL 生成的插件不跑在 Cordis 上，而是跑在手写的垫片 `edsl/runtime/rt.js` 上（[EDSL.md](../edsl/EDSL.md)
第 2 节）。这一节检查垫片本身：同样的组件库与编排脚本在 rt.js 上运行，轨迹在抽取的演算上重放。

```sh
sh rt/run.sh 3            # 长度不超过 3 的脚本, 每个用例按 4 个调度 (顺序与种子 1-3) 各跑一遍
sh rt/run.sh 4 o,1        # 长度 4, 两个调度
RT_LIB=intersect sh rt/run.sh 4   # 带载荷的反应 (交集生命期), 见本节末尾
RT_LIB=ext sh rt/run.sh 3         # 带外部读取 (errors/Async.v 的 EExt), 每个脚本配四种世界, 见下文"外部读取"
```

改了演算之后在仓库根目录重新抽取（要先构建 `errors/`）：`coqc -Q theories Cordis -Q errors/theories CordisErr difftest/ExtractRt.v`。

**与 Cordis 一侧的差别。**

- **粒度是单个标签。** rt.js 本身逐步执行，`Manager.step` 走一步就是演算的一个标签（`begin` 即 `LBegin`，
  `undo` 即 `LUndo`，`retire` 即 `LRetireChild`，等等，映射表见 `rt/replay.ml` 文件头），所以每一步之后都
  比较 fiber 的状态、disposed 标记、每个键的提供者与贡献多重集；rt 落定时要求演算静止。不需要 Cordis 一侧的
  线性化与说明性放宽。
- **服务是贡献多重集。** rt.js 的服务只有贡献模型一种形状，于是演算实例换成 `Services/Listeners.v`
  （状态是列表，按 `Permutation` 比较，驱动比较排序后的列表）：`['op', k, x, v]` 写成 `put(k, x)`，即
  `POp k (LOn x)`。登记表的撞名（组件 Cx）在这里不再失败。rt.js 的读取（`read` 冻结部分 F）不入撤销栈，
  演算的 `POp` 都入栈，所以测试程序不读。
- **规则是 `errors/ViewFail.v` 的。** 状态多记每个 fiber 卸载时的视图，多一条 `VClear n`：失败的 fiber 的
  target 不再是那个视图时清除失败（errors/DESIGN.md 第 1 节）。`VClear` 就是核心的 `O-Reset`，所以没有失败的
  运行就是核心的运行。落定时的静止也包括 `VClear` 走不动。
- **中途动作。** 生成器交出第 j 条指令之前记下 j，驱动在这个 fiber 下一次被调度之前执行挂在 (c, j) 上的动作。

**结果。** 长度不超过 3 的脚本、4 个调度，共 44 096 次运行（跳过含 restart 的用例 2 286 个）。第一次运行有
259 次分歧，都是同一类，即守卫：

```
insert C, insert Pw, dispose #1 @C:0     (Pw: provide k0, 在 k0 上 put 8)
   ...
   ev leave 1        Pw 开始卸载, C 还在加载, 它的视图解析 Pw 的 k0
>> ev undo 1         rt 撤掉 Pw 的 put 8; 演算的 held 不允许: 还有已安装的 fiber 解析它的 provide
```

rt.js 只在撤到 provide 那一项时才查守卫，在那之前照样撤销同一个 fiber 更早的效应，依赖者于是面对一个撤了
一半的提供者。演算的守卫 `held` 看整个累加器：只要还有依赖者，一项也不撤（Cordis 同样先等全部依赖者，再
启动任何 disposer）。改为在 `_undo` 开头检查整个累加器之后，全部 44 096 次运行一致；长度 4、两个调度（顺序与种子 1）的
387 416 次运行（跳过 76 091 个含 restart 的用例）也全部一致，约两分半钟。EDSL 自己的生命周期测试
（`edsl/test/run.js`）照样通过。

这是 PROTOTYPE.md 10.3 之后垫片中发现的第二个 bug，两次都在手写的逻辑与演算的规则对不上的地方。

**之后的两处改动（同日）。**

- rt.js 加了 `restart`（`O-Restart`）：加载中的放弃在途程序，Active 的离开，已 dispose 或不在这两个状态时
  不生效。含 restart 的用例于是都进了对拍，长度不超过 3 的运行数从 44 096 增加到 53 240，全部一致。
- 演算实例从核心换成 `ViewFail.v` 之后，旧的 rt.js 有 96 次分歧，都是同一类：rt 落定了，演算还能走
  `VClear`。最短见证 `insert P, insert F, dispose #0 @F:0`：F 在 P 下失败，之后 P 被移除，F 的 target 已不是
  失败时的视图，失败却一直留着。rt.js 改为在 `L-Unloaded` 时记下视图、在 Inactive 时按 `VClear` 清除失败
  之后，53 240 次运行全部一致；长度 4、两个调度的 539 598 次运行（含 restart）也全部一致。

**带载荷的反应（交集生命期，2026-11-29）。** `RT_LIB=intersect sh rt/run.sh 3` 换用第二个组件库
（`rt/gen-intersect.mjs`），对拍 rt.js 的带作用域的反应（PROTOTYPE.md 10.9）与 `theories/Ext/Intersect.v`：

- 组件带处理器族 `e ↦ b + e`（`ExtractRt.v` 的 `licomp`，即 `Intersect.IComponent`）。门 G 的族是
  `e ↦ R_e`，`R_e` 依赖 agent e 的条目键 `10 + e`，在上面登记一项；G′ 的 `R′_e` 登记之后失败。agent A1 提供
  `11` 之后在它上面再登记一项（检查守卫），A2 提供 `12`，没有谁提供 `13`（agent 不在）。Q 是 A1 的普通依赖者。
- 脚本多一种动作 `emit e`（也可以挂在加载中途）：rt.js 对每个 Active 的门起一个反应子 fiber，驱动记
  `react <门> <i> <e> <子>`，replay 映射为 `I-React n i e`：`O-React n i` 在把处理器实例化在 e 处的组件表
  （`progE (Some e)`）下走一步（`ExtractRt.v` 的 `lreact`）；其余标签用不带处理器的表（`progE None`）。
  两个扩展这样组合：`Intersect` 的表放在 `ViewFail` 的 `vstep` 下跑，组合本身没有定理，replay 只拿它判 rt.js。
- rt.js 一侧，处理器族是带作用域的反应 `I.on('agent', h, { name: 'agent', of, ports: ['r'] })`，条目键
  `10 + e` 在 rt.js 里是 `agent#e`，`R_e` 的登记经作用域端口 `r`。rt.js 的 `on` 是一条加载指令、有撤销项，
  演算的处理器是组件静态的一部分，没有对应的标签，这两种步不记事件。

结果：长度不超过 3，11 348 次运行（含 1 248 次 `I-React`）全部一致；长度 4，182 856 次运行全部一致。
原组件库长度 3 的 53 240 次照样一致。变异检查（长度 3）：反应子 fiber 不依赖作用域键时 1 080 次分歧
（`LBegin` 不可走：agent 不在，子 fiber 却加载了）；去掉 rt.js 的守卫 `held` 时 58 次分歧，都是 `guard`
（R1 还解析 A1 的条目，rt 却开始撤 A1）。

**外部读取（2026-11-30）。** `RT_LIB=ext sh rt/run.sh 3` 换用第三个组件库（`rt/gen-ext.mjs`），对拍 rt.js 的外部读取
（edsl/PROTOTYPE.md 10.20）与 `errors/theories/Async.v`：

- `ExtractRt.v` 多抽取了扩展程序（`leext e P0 P1`：回答 0 走 `P0`，其他回答走 `P1`）与 `lunfold`。`Async.v` 说按世界展开每个
  `EExt` 就是核心程序，所以回放用的组件表就是用例的世界展开之后的核心表，每个 rt 步仍对一个核心标签；
- 回答了的读取在核心里没有标签（展开没了），rt 记作 `step i ext`，回放检查这一步核心状态不变；被拒的读取展开后是 `PFail`；
- 回放另为每个加载中的 fiber 维护扩展程序上的游标，核对 rt 报的失败种类（`AsyncKind.v`）：停在被拒的读取上是 external，停在
  `EFail` 上是 program，提供与 spawn 的冲突是 operation。这一条对所有组件库都生效：原组件库的 F、PF 是 program，插入冲突之外
  的提供冲突是 operation；
- 组件库 8 个组件：按回答登记不同东西的 XC、由世界决定提供与否的 XP（与 P 争 k0）、读取在中途的 XM、按回答 spawn 的 XS、
  两次读取的 XX；每个脚本配四种世界（全答 0、全答 1、全拒、按 (组件 + 请求) mod 3 混合）。

结果：长度 3 的 74 352 次运行全部一致，长度 4 的 1 147 280 次也全部一致（长度 2 的 4 544 次里有 202 次回答了的读取、67 次外部拒绝）。原组件库与交集库在新的回放
（含失败种类的核对）下照样全部一致。变异检查（长度 3）：拒绝报成程序失败 7 708 次分歧（fail-kind），不看回答 6 854 次（instr），
拒绝时不失败 7 708 次（ext）。

## rt.js 键卫生对拍（2026-11-30）

rt.js 默认按键卫生运行（edsl/PROTOTYPE.md 10.18）。这里把它逐步对照 `keys/theories/Scoped.v` 的扩展步 `kstep`，做法与上一节
相同，只是对照物换了：

```sh
sh keys/run.sh 3            # 长度不超过 3, 每个用例 4 个调度
```

`ExtractKeys.v` 把 `Scoped.v` 实例化：名字是自然数，服务仍是贡献多重集（`Services/Listeners.v`），组件表由轨迹里的
`comp` 行建出，抽取 `kstep`、`kenabled`（`kstep` 当前接受的生命周期标签）等到 `keys/keyscalc.ml`。Rocq 装在 Windows 上，
在仓库根目录用 Windows 的 `coqc` 重新抽取：

```sh
coqc -Q theories Cordis -Q keys/theories CordisKeys difftest/ExtractKeys.v   # 要先构建 keys/
```

**对应。** 标签的映射同上一节，`begin`、`step`、`divert`、`leave`、`insert` 换成 `X-Begin`（根选择，子 fiber 要新鲜）、
`X-Step`（只在选择新鲜时）、`X-Divert` / `X-Leave`（核心规则，或选择过时时直接转去卸载）、`X-Insert`（实例 id 被占用时
拒绝，即 rt 的 `refuse`）。键按串比较：演算的键 `([Sp j; …; Rt i], y)` 读成 `i/…/j::y`，正是 rt.js 的写法。put 与
provide 的事件带完整的键，必须与演算下一条指令的键相同，所以名字解析（私有依赖、导出名的选择）也在对照之内。每个事件
之后比较 fiber 的状态、dispose 标记，以及全部绑定（所有者与贡献多重集，两个方向都查）。

**组件库**（`keys/gen.mjs`，13 个组件）：三个导出者（H 与 T 同优先级、M 更高）、依赖导出名的 C 与 C2（中途改绑）、
私有提供者 V 与它的第二个实例 V2、只能由祖先满足的 R、继承选择的 PS → K、遮蔽的 S → S2 → R、与 H 同一个实例 id 的 D。
`Scoped.v` 没有与 errors/ 合起来（失败一直留到 `O-Reset`，rt.js 按视图清除），所以组件库里没有失败的组件；也没有
可选依赖与反应（`Re` 作用域在 `Scoped.v` 里有，组件库没有用到）。

**结果。** 起初长度 3 的 62 804 次运行里有 56 次分歧，三组，都是同一处：更好的导出者出现之后，子 fiber 继承来的选择
已经过时，`Scoped.v` 不让它开始、不让它走（`fresh`），rt.js 却只查继承来的键仍可见，照走。rt.js 改为继承来的选择要等于
现在选会选出的那个（`resolveGlobal`），之后长度 3 全部一致（长度 4 的结果见 edsl/PROTOTYPE.md 10.18）。

变异检查（长度 3）：撤掉这处修正 56 次分歧；并列时随便挑一个 848 次；私有依赖取最远的祖先 18 952 次；不查实例 id
10 576 次；卸载时不等依赖者 4 344 次。

长度 4：1 325 588 次运行全部一致（约 11 分钟；轨迹超过 512 MB，`rt/summarize.mjs` 因此改为流式读，只留各组见证）。

**键卫生 × 外部读取（2026-12-04）。** `KEYS_LIB=ext sh keys/run.sh 3` 换用 `keys/gen-ext.mjs`：rt.js 的键卫生模式带一个世界，
对照 `kstep` 在按世界展开之后的键组件表上。`keys/theories/KeysAsync.v` 说展开与提升可交换（`ka_tables`），两种次序给出同一张
核心表，组合的步就是这张表上键的步（`ka_step`），所以不必另外抽取组合：`ExtractKeys.v` 多抽取了名字上的扩展程序与
`kunfold`（`Async.unfold`），replay 先按用例的世界展开每个组件体，再建键的组件表；回答了的读取展开后没有标签，rt 记
`step i ext`，replay 只要求那个 fiber 在加载、状态不变。

- 组件库 10 个组件：导出者 H、更高的 M、最高但出不出现由世界决定的 XP；按回答登记不同东西的 XC；私有名由世界决定的
  XV → R（祖先提供才解析）；按回答 spawn 继承选择的子 fiber 的 XS → K；读取在中途的 XM。三种世界：全答 0、全答 1、
  按 (组件 + 请求) mod 2 混合。
- 世界不拒绝：拒绝即失败，而 `Scoped.v` 没有与 errors/ 合起来（失败留到 `O-Reset`，rt.js 按视图清除）；外部拒绝与失败的
  种类已由 `RT_LIB=ext` 在核心上对拍。

结果：长度 3 的 82 752 次运行（长度 2 的 1 104 次里有 521 次回答了的读取）、长度 4 的 1 399 200 次（约 11 分钟）全部一致。
变异检查（长度 3）：rt 不看回答、总走回答 0 的分支时 34 534 次分歧（instr：rt 提供或 spawn 的与展开后的程序不符）。

## 键卫生组合的对拍（2026-11-30）

```sh
KEYSEXT_LIB=optional sh keysext/run.sh 3     # 可选依赖, 长度 3, 4 个调度
KEYSEXT_LIB=intersect sh keysext/run.sh 3    # 带作用域的反应
```

rt.js 的键卫生模式里，可选依赖与带作用域的反应是先按最直接的读法做的；之后在 `keys/theories/KeysOptional.v`、
`KeysIntersect.v` 形式化（keys/DESIGN.md 第 7 节）。这里把两者逐步对照，做法与上一节相同。`ExtractKeysExt.v` 在同一个实例上
抽取 `kostep`、`kistep`，指令与绑定的读取对组件类型泛化，replay 是按模式实例化的函子（`keysext/replay.ml`）。

- **可选依赖**（10 个组件）：导出者 X、Y（更高）、Z（与 X 并列），按在场与否走不同程序的 O、O2，可选名的父子 P → Q，父 fiber
  不声明可选名的 Pn → Q，既有必需依赖又有可选依赖的 R。rt.js 的程序先 `readOpt` 再分支；`readOpt` 不是演算的一步，replay 核对
  它读到的在场与否等于演算 begin 时选定的。
- **交集生命期**（10 个组件）：agent A0、A1、与 A0 并列的 A0b，处理器族 W（处理器在 e 处是 E0/E1）与 W2（父 fiber 有导出依赖，
  反应子 fiber 继承它、自己选 agent 的条目），导出者 G。名字 10 + e 是 agent e 的条目，rt.js 写成 `a#e`。脚本多一种动作 `emit e`，
  每个新建的反应子 fiber 是一次 `K-React`。rt.js 把 `on` 记在撤销栈上，演算里处理器是组件的一部分，这一项的撤销不是演算的一步。

**结果。** 第一次运行（长度 2）可选依赖有 93 次分歧，都在 Pn → Q：父 fiber 不声明子 fiber 的可选名时，rt.js 读作不在场，演算
（起初）让子 fiber 自己选。按键的原则（子 fiber 从不选择）改了演算（`expected`）。之后长度 3 还有 76 次分歧，一组：

```
insert X, insert P, dispose #0 @P:0
   P 选了 X 的可选名 2 并 spawn Q, 随后 X 开始卸载
>> ev begin Q        rt 让 Q 以"不在场"开始; 演算不让: 继承来的选择已过时
```

rt.js 把"继承来的选择过时"当成"不在场"。改为与必需的导出依赖相同、target 为 ⊥（`staleInherited`）之后，长度 3 的 29 612 次
（可选依赖）与 9 552 次（交集生命期）运行全部一致；长度 4、两个调度的 268 600 次与 72 424 次也全部一致（约 3 分钟）。原有的键卫生
对拍（长度 3，62 804 次）与 EDSL 的全部检查照过。

变异检查（长度 3）：去掉 `staleInherited` 76 次分歧；反应子 fiber 继承 agent 的条目而不是自己选 72 次；子 fiber 自己选可选名
4 654 次。

## 贡献键推导的对拍（2026-11-30）

```sh
sh contrib/run.sh 20000 1     # 随机多重集个数, 种子
```

rt.js 的贡献键推导（edsl/PROTOTYPE.md 10.19）对照 `Services/Contrib.v` 的 `resolve` 与 `ContribOrder.v` 的 `parties`、`chain`。
`ExtractContrib.v` 的实例：标记、值是自然数，名字是 `(公开?, 编号)`（`public` 即第一分量），优先级是值的函数，全序是
`prio_le` 加（标记、名字、值）字典序决胜；抽取到 `contrib/contribcalc.ml`（Windows 的 `coqc -Q theories Cordis difftest/ExtractContrib.v`）。
`contrib/run.mjs` 抽随机多重集，问 rt.js 每个名字、每个读者标记的 `resolve`（冲突时连同各方的次序）与每个名字的 `chain`；
JS 一侧的标记写成一位数的 `t0`…`t3`、值写成 `{ id }`，字符串序即数的序。

结果：20 000 个多重集、720 000 次查询全部一致。变异检查（5 000 个多重集）：私有名不隔离 26 093 处不一致，top 不去重
757 处，决胜时标记倒序 5 246 处，冲突各方不排序 2 431 处。

**带守卫的贡献（2026-12-04）。** `CONTRIB_GUARDS=1 sh contrib/run.sh 20000 1`：每个值另带一个守卫（`Services/ContribGuard.v`，
同 prio 是值的函数，一个用例一张表，一半是 `T`，其余深度至多 2，含否定），对照抽取的 `cgresolve`、`cgparties`、`cgchain`；
守卫全是 `T` 的用例同时对照原来的三个函数。结果：20 000 个多重集、720 000 次查询全部一致，其中 9 874 次回答是
unstratified；不带守卫的原对拍照旧全部一致。变异检查：秩里负边不加一（否定当作同层）时 15 536 处不一致。

## 分层的对拍（2026-11-30）

```sh
sh layers/run.sh 20000 1      # 随机运行次数, 种子
```

分层的所有者（docs/extensions/LAYERS.md 第 3 节，stage L3）不在演算里，它的正确性是一个不变式：没有漂移时，任何时刻真实对象等于存活层的
`eff`。这里在随机调度下逐步检查它。`ExtractLayer.v` 的实例：标记、目标是自然数（knob 是 0，greet 是 1），层的值是
`(prio, seq, v)`，`v` 是值层设的值或包装层的标签；全序是 `prio_le` 加（标记、seq、目标、v）决胜，即 layers.js 在一个目标上的
次序；包装层的效应是把标签压进列表，所以以 `[]` 为 base 的 `eff_wrap` 是从外到内的标签。抽取到 `layers/layercalc.ml`
（Windows 的 `coqc -Q theories Cordis difftest/ExtractLayer.v`）。

`layers/run.mjs` 每次运行抽 2–5 个插件（宿主 lab，每个插件 1–3 个 put，值层或包装层，优先级 0–2，约七分之一在最后失败），
随机交错安装、dispose、restart、reset 与单步，最后落定。每走一步记下累加器里存活的层（rt.js 的层项带 `info`，只供观察）、
所有者写到 `lab.state.knob` 的值、`lab.state.greet("")` 的包装链与所有者报告的冲突各方；`layers/replay.ml` 用抽取的
`eff_val`（base 99）、`lparties'`、`eff_wrap` 逐一核对。每次运行结束全部卸载，检查所有者写回 base 并卸下。

同一调度下，每个值层的 put 后面还跟一个覆盖式写法的资源（acquire 记下旧值再写，release 写回旧值），写一个普通变量。落定时它应当
是某个存活写者的值，没有存活写者时是 base；不是即错误终态（Layer.v 的 `layer_vs_store` 是其中最短的一种）。

结果：20 000 次运行、635 996 个快照（有冲突的 64 237 个，两层以上包装的 188 967 个）全部一致；同一批调度下覆盖式写法有
1 333 次运行终态错误。变异检查（300 次运行，9 554 个快照）：seq 倒序 1 250 处不一致，标记不参与排序 1 018 处，冲突时后写者胜
2 380 处，撤层后不重新推导 541 处，冲突各方不排序 449 处，top 不看优先级 3 648 处。

**组合层（2026-12-01，LAYERS.md 2.3，stage L5）。** lab 多一个组合目标 mix（目标 2），`ExtractLayer.v` 多抽取 `leff_comb`。
层的值 v 按 `v mod 5` 取角色：0 观察，1 把参数 a 变成 `2a + v`（不可交换，才看得出次序），2 认领 `a mod 3 = v mod 3` 的调用并返回
`[v, a]`，3 把 v 放到结果前面，4 环绕观察；base 返回 `[99, a]`。`run.mjs` 的 put 三选一（knob、greet、mix），每走一步对 a = 0..5
各调一次 `lab.state.mix`，`replay.ml` 与 `leff_comb` 逐一比较。结果：20 000 次运行、609 236 个快照（两层以上组合层的 108 918 个）
全部一致。变异检查（300 次运行）：改结果次序反过来 1 260 处不一致，改参数次序反过来 588 处，认领冲突时取第一个 14 处，
认领不看优先级 16 处。

**并列报告（2026-12-01，LAYERS.md 2.4，stage L6）。** 每一步再记下所有者报告的 greet 与 mix 的并列各方（`t:p:s`），`replay.ml`
与抽取的 `lwparties`、`lcparties` 比较。20 000 次运行、609 236 个快照（有并列的 38 185 个）全部一致。变异检查（300 次运行）：
并列不看标记 342 处不一致，并列不看优先级 798 处，组合目标看整条链 326 处。

**对象目标（2026-12-01，LAYERS.md 2.5，stage L7）。** `run.mjs` 的 put 四选一，第四种是对象目标 obj 的 put，落到 greet、mix 之一或两者；
快照里按 rt.js 层项的 `members` 展开成各成员上的层，再与上面的各项比较。20 000 次运行、594 893 个快照全部一致。
对拍用的是 rt.js 报告的 seq，成员各自计数这一条（成员共用对象的 seq 时同一插件在一个成员上的两层会打平）不在这里检查，由
`edsl/test/layers.js` 覆盖。

**外部写入成为 base（2026-12-01，LAYERS.md 3.1，stage L8）。** lab 的值层目标 dial（目标 3）采用"外部写入成为 base"的策略。`run.mjs` 的 put
五选一，第五种是 dial；调度里随机插入外人对 `lab.state.dial` 的赋值，记下最近一次。每一步 `replay.ml` 核对 dial 的真实值等于存活层以这次外部写入
为 base 的 `leff_val`；每次运行结束，全部卸载之后 dial 应当是最近一次外部写入。20 000 次运行全部一致。变异检查（300 次运行）：外部写入不换 base、
不拦截、卸下时不换回写入口，都在运行结束的检查上失败（`run.sh` 现在会打印 `run.mjs` 抛出的错误）。

**相对声明（2026-12-01，LAYERS.md 2.6，stage L9）。** greet 的标签与 mix 的值都写成 `5 ×（10 × 插件 + j）+ 角色`，`v / 5` 是 3 的倍数的层声明
`outside: [插件（插件号 + 1）mod 3]`，所以插件 0、1、2 可以成环；`ExtractLayer.v` 的 `louter` 用同一个编码。greet 与 mix 改用 `eff_wrap_c`、
`eff_comb_c` 核对，每步再核对是否打破了环（`cbroken_at`）。20 000 次运行、631 121 个快照（打破环的 142 个）全部一致。变异检查（300 次运行）：
忽略声明 217 处不一致，改成从外往里搭 103 处。

## 小语言在组合里（2026-12-03）

```sh
sh compose/run.sh 3                        # 编排预算 3, 约 15 秒
COMPOSE_MUTANT=swap sh compose/run.sh 3    # 种一个已知错误, 检查测试本身 (swap / react / undo)
```

这一节不碰 rt.js，只对拍演算自己。DIRECT-SEMANTICS.md 第 6 节借了扩展直接语义的两条检验：片段的组合次序无关；小语言的
程序在大语言里意义不变（稳定指称）。我们只有 `KeysAsync.v` 有两种次序可比，已证相等（`ka_tables`）。第二条只证了单步
（`kostep_conservative`、`kistep_conservative`；前提 `Unchosen`、`Resolved` 后来证了沿执行保持：`unchosen_reachable`，`resolved_reachable` 在链接条件下）和一对（`ScopedCons.v`：核心
在键里）。这里把涉及的每个步进函数抽取到同一个实例上（`ExtractCompose.v`），让每种小语言的程序与它的组合锁步执行：

| 小语言 | 组合 | 组件库 |
|---|---|---|
| 核心 `step` | 键 `kstep`；键 × 可选依赖 `kostep`；键 × 交集生命期 `kistep` | 核心库（P、C、C2、F、Pw、Q → R、Sp → Ch） |
| 键 `kstep` | `kostep`；`kistep`（无处理器） | 键库（私有名 V → K、并列与更高的导出者 H、M、D 与 H 同实例 id、继承选择的 PS → KS） |
| 键 `kstep`，带处理器、不带 `own` | `kistep` | Wd 声明 agent 0 的条目，反应子 fiber 在 0 处继承得到、在 1 处继承不到 |
| 可选依赖 `Optional.xstep` | `kostep` | O、O2、Po → Qo（父 fiber 声明可选名）、Pn → Qo（不声明） |
| 交集生命期 `Intersect.istep` | `kistep` | agent A0、A1，处理器族 W，A1 的依赖者 Q |

小语言的组件在组合里读作：提供的名字全部导出，依赖全部是 `Global`，与 `ScopedCons.v` 相同。

**怎样走。** `compose/check.ml` 从两边的初始状态出发宽度优先地走遍所有交错：每个状态上把每个 fiber 的每个生命周期标签，
以及预算之内的编排标签（insert、dispose、restart、reset、在载荷 0 或 1 处 react）同时交给两边。两边都拒绝，什么也不做；
一边拒绝，记一次分歧；两边都走，比较投影，相同才从那里继续。投影读每个 fiber（基组件、父 fiber、dispose 标记、生命的种类、
错误、撤销栈的长度、下一条指令及其名字、视图里的名字与 pid）与每个绑定（名字、所有者、排序后的贡献），键 `(s, y)` 读作名字 `y`。
走过的状态按（投影，剩余预算）去重。分歧按（种类，标签，组件）归类，每类给出最短见证。

**已知的差别。** 分歧按原因认出来，不靠名单（共六种，own 见结果）：

- conflict：核心拒绝第二个提供同一名字的组件，键给每个 fiber 自己的键（cordis#358 一族；`ScopedCons.v` 的第一处）；
- taken：键拒绝已被占用的实例 id（第二处）；
- displaced：视图里有提供者已不可见时，键不走它的惰性步（第三处）；
- parent undeclared：父 fiber 不声明子 fiber 的可选名时，`kostep` 的子 fiber 读作缺席（键的原则：子 fiber 从不选择，
  11-30 对拍 rt.js 后定下的），`Optional.xstep` 的子 fiber 自己选；
- child waits：继承来的选择过时之后，`kostep` 的子 fiber 等父 fiber 带着子树重来，`Optional.xstep` 的子 fiber 重新选择。

**结果。** 预算 3，8 组对拍，没有无法解释的分歧：

| 对拍 | 状态 | 交给两边的步 | 已知的差别 |
|---|---|---|---|
| 核心 ⊂ 键 / 键 × 可选依赖 / 键 × 交集生命期 | 各 33 613 | 各 66 186 | 各 1 037（conflict 390、taken 367、displaced 280） |
| 键 ⊂ 键 × 可选依赖 / 键 × 交集生命期（无处理器） | 各 58 978 | 各 117 106 | 0 |
| 带处理器的键 ⊂ 键 × 交集生命期 | 926 | 1 757 | 0 |
| 可选依赖 ⊂ 键 × 可选依赖 | 76 471 | 192 899 | 18 562（parent undeclared 16 128、taken 1 508、conflict 878、child waits 42、displaced 6） |
| 交集生命期 ⊂ 键 × 交集生命期 | 3 789 | 7 564 | 147（taken 139、displaced 8） |

预算 4 同样没有无法解释的分歧：核心各 3 277 233 个状态、9 074 705 步（已知 212 151）；键各 5 826 137 个状态、
14 843 964 步（0）；带处理器的键 5 859 个状态、13 757 步（own 39）；可选依赖 4 183 839 个状态、13 280 729 步（已知 1 740 192，
种类与预算 3 相同）；交集生命期 50 316 个状态、122 752 步（已知 4 122）。

带处理器的那一组到预算 4 才出现第六种已知差别：

- own：反应子 fiber 依赖父 fiber 没有声明的导出名（Wd 在 1 处的处理器依赖 agent 1 的条目）。`kistep` 让它自己选（`own`），
  只按键的规则走的一边让它等。要先插入 A0、Wd、A1 三个组件再反应，预算 3 够不着。没有这一条解释时，同样的运行报 39 次
  无法解释的分歧，所以它也顺带检查了测试能看见 `own`。

读法：

- 键的程序在两个组合里沿每条执行都与键一样走（0 处分歧），即 `kostep_conservative`、`kistep_conservative` 的单步结论在这些
  执行上连成了整段，`Unchosen`、`Resolved` 在这里实际保持住了（后来都证了：`korun_conservative_init`；`kirun_conservative_init`，在链接条件下）。带处理器时，两边只在 `own` 上分开，也就是反应子 fiber 继承不到的时候。
- 核心程序在三个组合里的分歧完全相同，都是 `ScopedCons.v` 列出的三处：组合没有在键之外再改变核心程序的意义。
- 可选依赖与交集生命期的程序进组合之后，只差在键本来就有的三处，加上可选依赖子 fiber 的两处（不选择、过时就等）。这两处是
  键的原则带来的，不是组合引入的新行为；要在定理里陈述"可选依赖的程序在组合里不变"，前提就得排除它们，例如要求子 fiber 的
  可选名由父 fiber 声明，并像 `ScopedCons.v` 那样把 child waits 当作一种允许的差别。

变异检查（预算 3）：组合按相反的在场与否选程序体（swap）4 469 次无法解释的分歧，都在可选依赖一组；反应在另一个载荷处实例化
（react）64 次，在两组带处理器的对拍里；组合丢掉程序体末尾的那个操作（undo）17 262 次，在所有用到组合的对拍里。

## 局部回卷的对拍（2026-12-23）

rt.js 的局部回卷（[FREER.md](../edsl/FREER.md) 第 21 节）对 `theories/Ext/Rewind.v` 的扩展步 `EStep`。

```sh
sh rewind/run.sh 3              # 长度不超过 3 的脚本, 4 个调度 (顺序与种子 1-3)
sh rewind/run.sh 4              # 长度 4, 约 50 万次运行
RT_MUTANT=restart-body sh rewind/run.sh 3 o,1   # 自检, 见下
```

改了演算之后在仓库根目录重新抽取：`coqc -Q theories Cordis difftest/ExtractRewind.v`。

**服务。**（2026-12-24 起）在 `Services/Listeners.v` 的贡献之外，多一个读 `RRead`：状态不变，逆是恒等，输出 `tt`。读和别的操作一样入撤销栈（`UOp`），`Kept` 也算它，所以在换掉的键上读过之后做的 put，要撤到读之前。rt.js 的 freer 插件的读入栈，就是为了这一点（FREER.md 21.4）。rt.js 把读到的值交给程序，演算不建模这个值，测试程序也不用它。

**可执行的 `EStep`。** `EStep` 是关系，有两处要变成函数。
- 组件表 `drop` 由前提 `Hdeps`、`Hprovs`、`Hbody` 刻画。`ExtractRewind.v` 把组件取成"基本组件的编号与去掉的键"这一对 `(i, ks)`，`drop (i, ks) ks' = (i, ks ++ ks')`，三条前提按定义成立。
- `es_done`、`es_deeper` 的恢复点 P 由前提 `∃ evs, Tr … ∧ Corr …` 给出。`rwalk` 沿留下的项（从旧到新）走去掉键之后的程序体，逐项检查 `Tr` 与 `Corr` 对它的要求：下一条指令是这个键上的操作，键在依赖里，在视图里解析到这一项的 pid，鬼日志里有这个操作，提供有初值。服务的输出是 `tt`，续延就调 `κ tt`。

`restep` 按 fiber 所处的阶段分派核心标签：`PRun` 走 `es_run`，`PRew`、`PGive` 只有 `LUndo` 与 `LUnloaded`，编排标签按 `orch_ok`。其余规则各有一个标签。演算是确定的，选择都在标签里（ks、ks'、放弃时用 `ORestart` 还是 `LDivert`），由 rt.js 的事件给出。

**对应。** rt.js 多了五种事件：`rewind`、`done`、`resume`、`give`、`deeper`，映射见 `rewind/replay.ml` 的文件头。等着的 fiber 被 `restart` 时映射为 `es_give`。

**比较的内容。**
- 每一步之后比较的内容与 rt.js 对拍相同，fiber 的状态多三种：`REWINDING`、`WAITING`、`GIVING`，分别对应 `PRew`、`PWait`、`PGive`。
- 每个 put 与读都要是演算程序的下一条指令。所以 `done`、`resume`、`deeper` 之后，rt.js 从撤销栈里记下的节点续上的指令，要与 `rwalk` 读出的程序逐条相同。
- rt.js 落定时，演算里不能有：正常的 fiber 还能走的生命周期标签、回卷中或放弃中的 fiber、能续上的等待，以及留下的键已经变了的等待。

**用例。** 组件库在 `rewind/run.mjs`：
- 两个提供者 c0、c1；
- 依赖两个键、按不同次序 put 的回卷组件 c2、c3、c8；
- 依赖链上的 c4（提供 2，依赖 0）与 c5（依赖 2、1）；
- 标了 rewind 但 spawn 的 c6，原先不能回卷（2026-12-27 起能，见下文"spawn 过的回卷"）；
- 普通的 c7；
- 带读的回卷组件 c9、c10。c9 读 0 之后在 1 上 put，0 换了就要撤空，从头读起；c10 在 0 上 put、读 1、再在 0 上 put，1 换了就撤到第一个 put，从读 1 处续上。
- （2026-12-27 起）提供键的回卷组件 c11、c13 与 c11 的依赖者 c12，见下文"提供者的回卷"；读之后 spawn 的回卷组件 c14，见下文"spawn 过的回卷"。

动作是 insert、dispose、restart，每个之后 settle。回卷至少要装好两个提供者、一个回卷组件，再改一个提供者，共四步，等待中再被改动要五步以上。所以除了长度不超过 n 的全部脚本，还枚举"先装 c0、c1，再走至多 n 步"的脚本。

**结果。** 全部一致：
- 长度 3、4 个调度，17 980 次运行；
- 长度 4、4 个调度，287 492 次运行。其中 rewind 与 done 各 56 568 次，resume 29 556 次，give 3 664 次，deeper 2 416 次。

（2026-12-24）加上读之后，仍然全部一致：
- 长度 3、4 个调度，27 708 次运行；
- 长度 4、4 个调度，502 084 次运行。其中 rewind 与 done 各 121 624 次，resume 63 236 次，give 7 008 次，deeper 4 624 次。

在长度 4、顺序调度下，从读处续上的有 1 250 次（c10 的读 1），撤空后从头读起的有 3 512 次（c9）。

等着的 fiber 被 restart、被 dispose，两种情形都出现了（长度 3、两个调度时各 12 次）。直接用 rt.js 自己的 `settle` 的测试在 `edsl/test/rewind.js`。

**自检。** 长度 3、两个调度，三个故意改坏的版本都被查出：
- `restart-body`：回卷后从头重跑，而不是从记下的节点续上，这正是生成器能做到的。232 次分歧，都是 `instr`：rt.js 在 k0 上 put，演算的下一条是 k1 上的。
- `no-kept`：不等撤到只剩留下的键就 done。840 次，`es_done` 不可用。
- `resume-early`：等着时不看去掉的键回没回来就续上。840 次，`es_resume` 不可用。

加上读之后又加了一个，长度 3、两个调度时四个都被查出（restart-body 432 次，no-kept 与 resume-early 各 1 544 次）：
- `no-read-stack`：读不入栈，生成器插件就是这样。共 828 次分歧：502 次 `es_done` 不可用，因为演算的栈顶还有读；326 次贡献不符，rt.js 留下了按换掉的键读过之后做的 put。

**提供者的回卷（2026-12-27）。** `Ext/Rewind.v` 在 `e5dd5ee` 放开了 `es_rewind` 的"不提供"：改问 `TotF`（程序走到 `Done` 的每条路上都提供组件的每个键），`Kept` 不变，所以提供项总被撤掉，撤它走核心的 `LUndo` 与守卫 `held`。`ExtractRewind.v` 的 `RRewind` 跟着改：`provs = []` 换成 `rtotf`（`AllDoneProv` 在输出为 `tt` 的服务上的判定 `radp`）；留下的项仍只有操作，`rwalk` 不变。rt.js 的 `_rewindKeys` 同时去掉"不提供"（FREER.md 21.5）。组件库加了三个：
- c11 依赖 0、1，提供 3：在 1 上 put、读 0、提供 3、再在 1 上 put。0 换了就撤到第一个 put，提供项要等依赖者卸载；
- c12 依赖 3、1，在 1 上 put，是 c11 的依赖者；
- c13 依赖 0、1，提供 4：先提供 4 再在 0 上 put。0 换了就撤空，从头提供。

长度 3、4 个调度，47 940 次运行，全部一致。其中 rewind 与 done 各 6 064 次，resume 3 088 次，give 168 次，deeper 112 次；c11、c13 各回卷 848 次、续上 432 次、放弃 24 次、更深 16 次。
自检加了 `no-held`：回卷中的 fiber 不看守卫，依赖者还解析着它的提供时就撤。长度 3、两个调度，23 970 次里 11 次分歧，都是 `disabled`：rt.js 撤了提供项之上的 put，演算里依赖者还在，`LUndo` 不可用。
终止性（`Ext/RewindTerm.v`）当时仍只对不提供的 fiber 的回卷证了（同日推广到一切扩展步）；对拍里提供者的回卷都落定了，没有 `stuck`。

**spawn 过的回卷（2026-12-27）。** `Ext/Rewind.v` 同日去掉 `es_rewind` 的"不持有 spawn 项"，加规则 `es_retire`（回卷中的 fiber 走核心的 `LRetireChild`）。`Kept` 不留 spawn 项，所以回卷先处置子 fiber、等它移除，`LUndo` 再撤 spawn 项。`ExtractRewind.v` 的 `RRewind` 去掉 `rnosp`，`PRew` 里的 `LRetireChild` 照 `es_retire` 走；rt.js 的 `_rewindKeys` 去掉"没有 spawn 项"（FREER.md 21.6）。c6（先 spawn c7 再在 1 上 put）现在能回卷：1 换了就撤空，途中处置 c7。组件库加了一个：
- c14 依赖 0、1：在 1 上 put、读 0、spawn c7、再在 1 上 put。0 换了就撤到第一个 put；c7 也依赖 0，自己也在卸载。

长度 3、4 个调度，56 380 次运行，全部一致。其中 rewind 与 done 各 7 800 次，resume 3 968 次，give 196 次，deeper 128 次。
自检加了 `no-retire`：回卷中撤 spawn 项时不处置子 fiber、不等它移除，只丢掉这一项。1 320 次分歧，都是 `disabled`：演算的栈顶是那个 spawn 项，子 fiber 还在，`LUndo` 不可用。同一轮 `no-held` 有 25 次分歧（4 个调度）。

**局限。**
- 操作只有 put 与读，输出都是 `tt`。读到的值演算不建模，续上时 rt.js 交回记下的值，这一点不在对拍之内。
- 不含失败（核心规则，不是 `ViewFail`）。
- `rwalk` 满足 `Tr`/`Corr` 没有证明。所以对拍查的是"rt.js 续上的程序就是沿留下的项读出的那个"，不是"它满足 `es_done` 的前提"。

## 局部 catch 的对拍（2026-12-24）

rt.js 的局部 catch（[FREER.md](../edsl/FREER.md) 第 22 节）对 `theories/Ext/Catch.v` 的扩展步 `CStep`。

```sh
sh catch/run.sh 3              # 长度不超过 3 的脚本, 4 个调度
sh catch/run.sh 4              # 长度 4, 约 38 万次运行
RT_MUTANT=no-undo sh catch/run.sh 3 o,1   # 自检, 见下
```

改了演算之后在仓库根目录重新抽取：`coqc -Q theories Cordis difftest/ExtractCatch.v`。

**服务。** 与局部回卷的对拍相同：`Services/Listeners.v` 的贡献，加上逆为恒等的读。

**可执行的 `CStep`。**
- **程序。** 测试程序写成 `TProg`：核心的指令（put、读、provide、spawn），加上选择点 `TTry j 主体 handler 余下`。spawn 出来的子 fiber 是基本组件、没换过选择点，它自己也能接。组件取成 `(i, sw)`，即基本组件 i，选择点集合 sw 里的都换成 handler。它的程序体由 `tres` 把每个选择点解成主体或 handler，再接上余下。`alt (i, sw) j = (i, j :: sw)`，`home (i, sw) = (i, [])`，`Hdeps`、`Hprovs`、`Hhprovs` 按定义成立。
- **前提。** 12-27 起 `CCatch` 只要求失败、在卸载、没 dispose，保留 parent；`CHome` 对子 fiber 也成立（`Catch.v` 去掉了根、不提供、不持有 spawn 项三条前提）。
- **恢复点。** `cs_catch` 的程序 P 由前提 `∃ evs, Tr … ∧ Corr …` 给出。`cwalk` 沿留下的项（从旧到新）走 `alt c j` 的程序体，逐项检查前提的要求：操作项同 `ExtractRewind.v` 的 `rwalk`，键没声明时要更早留下的项里有它的提供（`co_op`）；提供项要程序在提供同一个键、状态等于提供时的初始状态（`co_prov`）；spawn 项要程序在 spawn 子 fiber 的组件（`co_spawn`）。
- **标签。** 核心标签、`CCatch n j`、`CHome n`。

**对应。** rt.js 多一种事件 `catch i j`，j 是 handler 节点上记的选择点编号（测试程序自己记的，rt.js 不知道它）。rt.js 的 `begin` 之前，fiber 的组件若有换过的选择点，先走 `CHome`。rt.js 的 `clear`（失败的 fiber 视图变了，清掉错误）对应 `OReset`。

**比较的内容。**
- 每一步之后比较 fiber 的状态与绑定，同 rt.js 对拍。
- put、读、provide、`fail`、加载完都要是演算程序的下一条指令。所以 catch 之后，rt.js 走 handler 的指令要与 `cwalk` 读出的程序逐条相同。
- rt.js 落定时，演算里不能还有生命周期标签能走。

**用例。** 组件库在 `catch/run.mjs`：
- 两个提供者 c0、c1；
- c2：put、选择点（主体 put 后失败，handler put）、put；
- c3：嵌套，内层 handler 也失败，由外层接住；
- c4：失败在选择点关掉之后，整个卸载；
- c5：主体与 handler 里都有读；
- c6：没有依赖，在栈深 0 处接住，handler 是空的；
- c7：两个先后的选择点；
- c8：提供键 2 又写了选择点，失败时接住，选择点之前的提供留着（12-27 以前不接）；
- c9：依赖 c8 的键 2；
- c10：提供键 3，在自己的键上 put，主体的 put 撤掉、之前的留下；
- c11：provide 在主体里，失败时撤掉，handler 再提供键 4；
- c12：选择点之前 spawn 一个 c13，主体里再 spawn 一个后失败：主体的子 fiber 先处置，之前的留着；
- c13：子 fiber，自己的选择点接住失败。

动作与脚本的枚举同局部回卷的对拍。

**结果。** 全部一致：
- 长度 3、4 个调度，22 500 次运行，其中 catch 25 648 次，失败 32 180 次；
- 长度 4、4 个调度，383 844 次运行，其中 catch 615 336 次，失败 770 004 次。
- 2026-12-27 放开前提、组件库加到 14 个以后（cordis-rocq 工作区，rt.js 与 `ExtractCatch.v` 都是这次的改动）：长度 3、4 个调度，47 940 次运行，其中 catch 74 756 次，失败 79 976 次。长度 4 没有重跑。

**自检。** 长度 3、两个调度（11 250 次运行），三个故意改坏的版本都被查出：
- `no-undo`：一失败就转去 handler，不撤主体做过的项。4 596 次分歧，都是 `cs_catch` 不可用：留下的项里有主体的 put，`cwalk` 在 handler 那一路上走不过去。
- `wrong-depth`：记的栈深多一项，主体的第一项留下了。4 596 次，同上。
- `catch-provider`：提供者也接。1 490 次，`cs_catch` 不可用（前提要求不提供）。

2026-12-27 放开前提以后（长度 3、两个调度，23 970 次运行）：`no-undo` 15 052 次分歧，都是 `cs_catch` 不可用；`wrong-depth` 15 052 次（13 492 次 `cs_catch` 不可用，1 560 次 rt.js 走的指令与 `cwalk` 读出的程序不同）；`catch-provider` 不再是错（演算允许），换成 `keep-child`：撤到选择点时不处置主体 spawn 的子 fiber、只丢掉 spawn 项，2 370 次分歧，都是 `LUndo` 不可用（演算的栈顶是那个 spawn 项，子 fiber 还在）。

**局限。**
- 失败只有程序失败（`fail`）。演算的操作服务不会拒绝，外部失败不在 `Catch.v` 之内。
- 演算允许的接法比 rt.js 多（22.2）。比如 `endTry` 不弹帧，在演算里也是允许的 catch，所以对拍查不出这类改动：它查的是 rt.js 的每次 catch 都安全，不查 rt.js 接在了约定的地方。后者由 `edsl/test/catch.js` 看结局。
- `cwalk` 满足 `Tr`/`Corr` 没有证明。

## rc.16 一代上的对拍（2026-12-24）

驱动 `cordis/run.mjs` 先认人（edsl/FREER.md 第 28 节）：加载钩子选的那份 Cordis 必须在版本表里，实物是那一代，否则不跑。然后按代际读 Cordis（`DRIVERS` 表）：

| | dsh 4.2.1、rc.14 | rc.15 | rc.16 一代(上游 rc.16、fork) |
|---|---|---|---|
| 状态 | 数 | 数 | 名字本身 |
| 新 fiber 的事件 | `internal/plugin` | `internal/fiber` | `internal/fiber` |
| 开始处置(快照里的 `!`) | `uid === null` | `uid === null` | `isDisposed` |
| 服务表 | `ctx.reflect` | `ctx[Context.services]` | `ctx[Context.services]` |

变异（`DIFFTEST_MUTANT`）按 dsh 的内部写，只在 dsh 上跑，别的代际直接拒绝。rc.15 那一行按源码（`2d9c081`）写，没有跑过。

长度不超过 3 的脚本，13 310 个用例（intersect 2 599 个）。上游 rc.16 是 `8dece7f`，fork 是 `main` 的 `3219692` 起（核心 `4.0.0-rc.16+fork.6`，EDSL 写法的插件在 fork 上全部交给 `@cordisjs/freer`，edsl/FREER.md 第 33 节）：

| 写法 | dsh 4.2.1 | 上游 rc.16 | fork |
|---|---|---|---|
| fn | 656 分歧，5 组：c ×4，undo-order 103 | 672，5 组：c ×4，undo-order 119 | 699，6 组：c ×4，undo-order 119，clear 27 |
| gen | 644，5 组：c ×4，undo-order 91 | 680，5 组：c ×4，retire-early 127 | 707，6 组：c ×4，retire-early 127，clear 27 |
| edsl | 553，4 组：c ×4 | 553，4 组：c ×4 | 553，4 组：c ×4 |
| edsl + intersect | 0 | 0 | 0 |

- **c ×4** 是差异 c（插入时不检查提供冲突），四份 Cordis 一样，各组用例数也一样。
- **undo-order 与 retire-early** 是差异 e，最短见证都是 `s11212`（`insert P, insert Sp, dispose #1`）。dsh 上，父 fiber 在子 fiber 退出前撤销了更早的效应。rc.16 的 gen 写法里，重放先看到子 fiber 被收走，而父 fiber 的下一项撤销还不是 `USpawn`。两者是同一个差距从两头露出来。用例数不同，是因为两代 Cordis 的调度不一样。
- **clear 只在 fork 上**，是 fork 的失败按视图记录（`feat/retry-failure-on-new-view` 与 edsl/FREER.md 33.2 的第一项）：失败的 fiber 在依赖换了实现或消失后不经 reset 就清除失败，换了实现时重试，消失时回到 PENDING。只看换了实现时是 18 例，加上消失是 27 例。fn、gen 写法对照的是不带 ViewFail 的核心演算（VClear 只在 Listeners 实例化里），所以重放判为分歧。EDSL 写法对照的是带 ViewFail 的演算，fork 上全部一致。这一组说明 fork 的这项改动走的方向与 `errors/ViewFail.v` 相同。
- **EDSL 写法在三份上完全相同。** 适配层三个内核给出同样的结果；fork 的内核只用公开接口（edsl/FREER.md 第 33 节）。移植时只有一处要改：rc.16 一代的 ViewFail 一开始在卸载结束时直接清除失败（UNLOADING → PENDING），重放里演算还停在 FAILED，于是有 16 个 fiber-state 分歧（见证 `s657`：`insert P, insert F, dispose #0 @F:0`）。改成先停在 FAILED、再清除（FAILED → PENDING/LOADING），与演算的先 L-Unloaded 再 VClear 一致，分歧就没了（edsl/FREER.md 29.2）。

`edsl/check.sh` 的"difftest 在 rc.16 一代上"把上表重跑一遍（dsh 只跑 edsl 与 intersect，作对照），并断言：

- EDSL 写法只有 insert-refused，各份 Cordis 的分歧数相同（2026-12-29 起含 dsh 0.4 带的 4.3.0：edsl 553、intersect 0、fn 656，与 4.2.1 相同）；
- intersect 没有分歧；
- fn、gen 写法只有 insert-refused、undo-order、retire-early，fork 另允许 clear。

它只断言分歧的种类，不断言用例数：fn、gen 写法的用例数随调度变，不算回退。

## I1 检查的对拍（2026-12-27）

EDSL 分析器（`edsl/racket/sym.rkt` 的 `analyze`）的 I1 检查（每条走到末尾的路径恰好提供每个声明的键一次，
edsl/REFERENCE.md 8.2）对 `theories/Edsl/ProvLinear.v` 的 `i1_errors`。后者是证过的检查：`i1_sound` 说它不报错时，
语句表示的核心程序 `tr env s PDone` 每条到 `PDone` 的路径恰好提供每个键一次，`i1_adp` 由此得出 `AllDoneProv`，即回卷要求的
`TotF` 与核心的 `TotalProv` 对这个组件的那一份；对一切值、表达式、操作与可选键在场情况的解释都成立，`Print Assumptions` 是
`Closed under the global context`。

```sh
sh i1/run.sh 3000 1                    # 3000 个随机程序, 种子 1
I1_MUTANT=loop-once sh i1/run.sh 3000 1   # 自检, 见下
```

改了 `ProvLinear.v` 之后在仓库根目录重新抽取：`coqc -Q theories Cordis difftest/ExtractI1.v`（Windows 上抽取出的是 CRLF，要转成 LF）。

**两边。** 分析器枚举路径：`if`、`try` 两边都走，有界循环取零次与把一条体路径重复 n 次，`par` 的分支依次接起来。`i1_errors`
是组合的：对每个键记提供了几次（到 2 为止），循环取 0 到 n 次、每次任选一条体路径。两者的结论相同，因为一个键在路径末尾的次数是
各段之和，两边从每一段取到的最小值与最大值相同（循环：最小都是 0，最大都是 n 乘体路径的最大值）。对拍不靠这个论证：

- `ana.rkt` 把插件交给分析器，只取 I1 的两种报错。AST 输入先解释回插件（程序体按签名的方法调用），再渲染一遍要与原来的程序体
  逐字相同，以此检查解释忠实。
- `cmp.ml` 把 AST 读成 `Stmt`（表达式与 spawn 的插件读成 `()`），跑抽取的 `i1_errors`，逐个插件比较。

**用例。** `edsl/out/racket`、`edsl/out/ocaml` 的全部 AST（两个前端的同一批插件，先由 `edsl/check.sh` 生成），
`edsl/racket/bad/` 里分析不过的 12 个插件（I1 的反例 `partial`、`loop-provide` 在内），以及随机程序（键 a、b、c，声明其中的一部分，
深度 5，含全部与 I1 有关的结构）。OCaml 版的分析器不在随机程序上跑：它的签名带类型，从 AST 解释回去要绕开类型；它与 Racket 版
在全部插件上逐字相同（`check.sh` 的"两版输出比较"），反例也一样被拒绝。

**结果。** 3000 个随机程序加上全部插件，3725 例全部一致，其中 1323 例两边都报 I1 的错。`edsl/check.sh` 跑 1000 个随机程序。

**自检**（`I1_MUTANT`，在 `cmp.ml` 读 AST 时故意读错一种结构）：`loop-once`（循环至多一次）、`try-body`（只看主体）、
`par-first`（只看第一个分支）、`if-then`（只看 then 分支）都被查出分歧。

**局限。**
- 定理只覆盖语句表示核心程序的部分（`Core`）：`try`、`par`、`await` 在检查与对拍之内，不在定理之内，它们的语义在 `Ext/Catch.v`、
  `Ext/Par.v`、`Ext/RewindOpt.v`。
- `tr` 是这里给的语义；AST 与生成的 JS 是同一个 tagless final 项的两种渲染，两者一致靠两个前端逐字比较与 rt.js 的对拍，没有证明。
- 只覆盖 I1。分析器的别的检查（键已声明、自己的键 provide 之后才用、I2–I5）没有形式化。

## 下一步

1. 沿切片链证明精化：从最小切片开始，证明每段 Cordis 代码对应演算的一步；上面的映射表就是精化关系的草稿。
2. 扩大组件库：可选依赖（`theories/Ext/`）。带载荷的反应已进 rt.js 对拍与 Cordis 一侧（edsl 写法，上文）。
3. 把 checker 在真实插件上记下的调用序列接进来，用同一个 replay 判定。
4. ~~T2 的后半：撤销乱序时让模型侧对可交换的逆选排列，核对乱序之后的执行~~（已做，`DIFFTEST_PERMUTE=1`，上文"受控的完成时机"）。
