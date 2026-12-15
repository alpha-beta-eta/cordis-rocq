# reach：L4 与 Fresh 在真实 Cordis 上

`theories/ReachSpawn.v` 的两个反例照原样写成插件，在真实 Cordis 上运行，数 D 的组件体执行了几次（演算里的 `L-Begin`）。`fresh.mjs` 再检查 Fresh（`theories/GlitchFresh.v`）：组件体开始执行与转为 ACTIVE 时，整个上游是不是当前的。

| 脚本 | 对应 | 输入 | 结果 |
|---|---|---|---|
| `twice.mjs` | `twice`：A spawn G、P 后加载失败 | 一个：插入 A | D 开始两次 |
| `twice_rank.mjs` | `twice_rank`：没有失败 | 两个：重启 X、插入 D | D 开始两次 |

在 WSL 中运行（加载钩子见 [../README.md](../README.md)）：

```sh
sh run.sh                                                    # 三个脚本, dsh 自带的 Cordis
CORDIS_ENTRY=/mnt/d/cordis-latest/packages/core/src/index.ts sh run.sh   # 上游 Cordis
sh run.sh fresh_cases.mjs                                    # 只跑一个
```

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
- dsh 自带的那份没有 UPDATING 与 `ctx.fiber.on('update')`（早于 #398），最后两个场景里 A 加载失败，不适用；前四个结果与上游相同。

检查器本身踩过的坑：带 `prototype` 的 `function` 作组件体，会被 Cordis 当成类 `new` 出来，返回的 promise 不等，fiber 立刻 ACTIVE；所以 `wrap` 用箭头函数。

2026-12-15 的结果：上游 cordiverse/cordis `2d9c081` 与 dsh 自带的那份（deepseek-harness `fcc0ad4`）上 `twice.mjs`、`twice_rank.mjs` 都是"D began 2 time(s)"。

两处与演算不同，脚本按时机避开：

- Cordis 的 `provide` 在同名服务已注册时抛错，演算里是等待。所以 `twice.mjs` 里 Y 先等 100ms，等 A 的 P 撤走以后再 spawn 自己的 P。
- `twice_rank.mjs` 里"守卫拦住 X"由 R 的卸载要花 50ms 体现：X 重启后先等依赖者 R 卸载完，才处置自己的效应（包括子 fiber P），这段时间里 P 还可见，新插入的 D 就开始了。

结论见 [LOCALITY.md](../../docs/LOCALITY.md) 第 3.2 节末。
