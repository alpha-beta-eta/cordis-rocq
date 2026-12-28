# reach：L1、L4 与 Fresh 在真实 Cordis 上

`theories/Counterexamples/ReachSpawn.v` 的两个反例照原样写成插件，在真实 Cordis 上运行，数 D 的组件体执行了几次（演算里的 `L-Begin`）。`fresh.mjs` 再检查 Fresh（`theories/GlitchFresh.v`）：组件体开始执行与转为 ACTIVE 时，整个上游是不是当前的。

| 脚本 | 对应 | 输入 | 结果 |
|---|---|---|---|
| `twice.mjs` | `twice`：A spawn G、P 后加载失败 | 一个：插入 A | D 开始两次 |
| `twice_rank.mjs` | `twice_rank`：没有失败 | 两个：重启 X、插入 D | D 开始两次 |

在 WSL 中运行（加载钩子见 [../README.md](../README.md)）：

```sh
sh run.sh                                                    # 三个脚本, dsh 的 Cordis (../.vendor/)
CORDIS_ENTRY=/mnt/d/cordis-latest/packages/core/src/index.ts sh run.sh   # 上游 Cordis (那个目录的工作区)
sh run.sh fresh_cases.mjs                                    # 只跑一个
```

下面的结果跑在 dsh 的 Cordis `fcc0ad4`（Core 是上游 rc.11）与上游 `2d9c081` 上。脚本读 fiber 的 `committed` 与 `_store`：dsh 的 Cordis 现在（`9e7a095`）仍有这两个字段，上游 `8dece7f` 已改成 `_committed` 与 `_staged`，脚本不改不能在它上面跑。下文提到的 `_setEpoch`、`_inertia` 等内部也按这两份。

## Fresh

Fresh 对到 Cordis：视图是 `fiber.committed`（开始加载时记下的 impl）；"在记下的 pid 下仍可见"是 `fiber._store[name]`（按 `isReady` 严格解析的当前 impl）与它相同；提供者 Active 是状态为 ACTIVE；目标等于视图是提供者自己的 `_store` 与 `committed` 逐键相同；沿上游递归。检查在组件体开始执行时与 `internal/status` 报 ACTIVE 时做。

| 场景（`fresh_cases.mjs`） | 输入 | D 开始次数 | Fresh 违反 |
|---|---|---|---|
| `ReachTwice`，两种输入顺序 | 插入 D、重启 E | 1 | 0 |
| `ReachTwice`，A 加载要 30ms | 重启 E，10ms 后插入 D | 1 | 0 |
| `twice`（spawn，A 失败） | 插入 A | 2 | 0 |
| `twice_rank`（spawn） | 重启 X、插入 D | 2 | 0 |
| A 在 UPDATING 时上游重启 | 更新 A（处理器 100ms）、重启 E、插入 D | 2 | 2（D 开始、D 激活） |
| 同上，D 早已 Active | 更新 A、重启 E | — | D 一直 Active，上游已过时（不是开始或激活，不计） |

- `ReachTwice` 的坏调度在 Cordis 里走不出来：E 离开 ACTIVE 时 `_updateState` 同步 `notify`，A 当场 `_refresh`、转入 UNLOADING、不再 `isReady`，D 解析不到 k1。演算里"目标已失去、还没 `L-Leave`"的那段窗口，Cordis 在同一个同步调用里关掉了。
- 两个 spawn 反例里 D 开始两次，但每次上游都是当前的：违反 L4 的是 spawn 父亲的过时，父亲不在 D 的上游里。
- 窗口在一处重新打开：提供者在 UPDATING 中（`update` 的处理器还没返回）时，`_setEpoch` 见到进行中的阶段（`_inertia`）就返回，A 仍然 `isReady`、仍可解析，目标却已过时（E 在卸载）。这时插入的 D 对着它开始并激活；E 要等 A 卸载才能处置，A 要等处理器返回才能卸载，于是 D 随后又被拆掉、重新开始。DESIGN.md 差异 l 把 UPDATING 算作 Active 的一段，这正是演算里那段窗口。要进入 UPDATING 就要有一个更新输入在途，所以单输入、落定起点的 Fresh（`GlitchFresh`、`GlitchSafe`）不受影响。
- dsh 的 Cordis 没有 UPDATING 与 `ctx.fiber.on('update')`（早于 #398，到 `9e7a095` 仍然如此），最后两个场景里 A 加载失败，不适用；前四个结果与上游相同。

## L1

`l1.mjs` 检查 L1（`theories/Reach.v` 的 `reach_L1`）：系统落定后施加一个输入，再等它落定，看波及集外的 fiber 有没有动过。

- 波及集照 `ConeN` 计算：从种子出发，加入已波及 fiber 的子 fiber，以及注入了某个键、而这个键由已波及 fiber 提供的 fiber；执行中新建的 fiber 都算已波及（`InZ`）。演算里"可能提供"是组件表上的静态声明，Cordis 没有这样的声明，这里用输入前后实际观察到的 provisions 代替。
- "动过"指以下任一情况：走过 `_reload` 或 `_unload`，epoch 变了，状态变了，`committed` 变了，或者被处置了。只走过一次没有效果的 `_refresh` 单独列出，不算违反。

| 脚本 | 内容 | 结果（上游 `2d9c081` 与 dsh 的 Cordis `fcc0ad4` 各跑一遍） |
|---|---|---|
| `l1_cases.mjs` | 随机组件表（4–12 个组件，有秩、带 spawn、异步加载、慢处置），输入是重启、处置、更新或插入，`ROUNDS=2000` | 0 违反，查了 10540 个波及集外的 fiber，没有一次 `refresh`；对照组（在 `internal/status` 上重启自己的 W）两边都被报出 |
| `l1_real.mjs` | 每个真实插件装到 checker 的宿主桩上（`lib/exec.mjs`，dsh 的 Cordis `fcc0ad4`），依次重启默认宿主的 50 个服务，最后重启插件自己 | 28 个插件里 26 个装上，1428 个输入，76659 次检查，1 处违反（dshmarket） |

```sh
ROUNDS=2000 sh run.sh l1_cases.mjs
node --import ../register.mjs l1_real.mjs        # 结果写到 ../reports/l1-real.json；一个目录下有几个版本时取最新的
```

dshmarket 那一处违反是真实存在的：插件在 `ctx.inject(['webServer', 'loader'], …)` 作用域的 effect 里调用 `useTrustedHosts(ctx)`，传进去的是外层插件的 `ctx`。于是 `ctx.inject(['connection', …])` 建出的 fiber 挂在插件下面，它的处置却写在这个 effect 的清理函数里。webServer 一重启，这个 fiber 就被处置，然后重建，而按父子关系它并不在波及集里。演算假定 spawn 出来的 fiber 是 spawn 者的孩子；Cordis 允许在 effect 里通过任何一个捕获到的上下文建 fiber，这一点越出了演算。

两个插件没有装上：cc-safety-net 导出的对象没有 `apply`；michengai__dsh-archive-manager 触发 dsh 的存储校验失败 (`zod` 是桩，dsh 自己的 workspace 域定义被误判为接受 null，不是插件的错)。两者都与 L1 无关。

检查器本身踩过的坑：带 `prototype` 的 `function` 作组件体，会被 Cordis 当成类 `new` 出来，返回的 promise 不等，fiber 立刻 ACTIVE；所以 `wrap` 用箭头函数。

2026-12-15 的结果：上游 cordiverse/cordis `2d9c081` 与 dsh 的 Cordis（dsh `fcc0ad4`）上 `twice.mjs`、`twice_rank.mjs` 都是"D began 2 time(s)"。

2026-12-26 在 veriDSH（`ddbd1481e`，Cordis 4.2.1 加 vHarness 内核）上原样跑：`twice_rank.mjs` 仍是 2 次，`twice.mjs` 是 1 次。后者不是调度变了：Y 已在卸载、被内核标成撤下，醒来 spawn P 时内核拒绝登记，`ctx.plugin(P)` 同步抛错，异常吞在 Y 的 apply 里。分叉点 `87df421be`（不带内核）上两个都是 2 次。详见 [docs/research/vharness.md](../../docs/research/vharness.md) 第 4 节。

两处与演算不同，脚本按时机避开：

- Cordis 的 `provide` 在同名服务已注册时抛错，演算里是等待。所以 `twice.mjs` 里 Y 先等 100ms，等 A 的 P 撤走以后再 spawn 自己的 P。
- `twice_rank.mjs` 里"守卫拦住 X"由 R 的卸载要花 50ms 体现：X 重启后先等依赖者 R 卸载完，才处置自己的效应（包括子 fiber P），这段时间里 P 还可见，新插入的 D 就开始了。

结论见 [LOCALITY.md](../../docs/properties/LOCALITY.md) 第 3.2 节末。
