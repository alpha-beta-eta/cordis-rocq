# vharness.md 的实测脚本

[vharness.md](../vharness.md) 第 4.3、4.4 节的实测都用这里的脚本跑。见证重放与完整宿主两组在论文固定的环境里跑（Node 24.22.3，dsh `fcc0ad46` 的 Cordis 与源码，26 个插件的固定版本，见 [checker/REPRODUCE.md](../../../checker/REPRODUCE.md) 第 1 步）；其余两组只要 WSL 与 Node。esbuild 用 `D:\cordis-fork` 装的那一份（可用 `ESBUILD_FROM` 指向别的 `package.json`）。

## 准备两份 Cordis

- **veriDSH**：在 veriDSH 检出（`ddbd1481e` 或 `63b6da2`，两者的 `vendor/cordis` 与内核相同）上运行 `node scripts/sedsh/prepare.mjs`，装好 `vendor/cordis/src/verified/` 与 wasm（内核 SHA-256 `4103c792…`，与 `vendor/vharness-dist/sdk/dsh/wasm-manifest.json` 一致）。把 `vendor/cordis`、`vendor/cosmokit`、`vendor/vharness-dist` 复制到工作目录的 `vendor/` 下，再放入本目录的脚本。
- **分叉点**：veriDSH 的分叉点 `87df421be` 上的 `vendor/cordis`（`package.json` 写 4.2.0-alpha.4）与 `vendor/cosmokit`，即 veriDSH 的 Cordis 去掉内核接线。

`register.mjs` 把 `@deepseek-ai/cordis` 与 `cordis` 指向工作目录的 `vendor/cordis/src/index.ts`，用 esbuild 现场转译 TS，并包住每个 Wasm 实例的 `vh_dsh_execute` 来计数。

## 依赖成环（第 4.3 节）

```sh
node --import ./register.mjs cycle.mts
```

三个场景：对照（B 依赖 A）、互相依赖、自环。输出各插件的状态、内核调用次数和 `FiberEffects.start`（即 `command(141, …)`，往影子图里加边）的次数。`cycle.mts` 引用 `vendor/cordis/src/verified/cordis.ts`，只在 veriDSH 一份上能跑。

## 至多重启一次（第 4.4 节）

```sh
node --import ./register.mjs /mnt/d/cordis-rocq/checker/reach/twice.mjs
node --import ./register.mjs /mnt/d/cordis-rocq/checker/reach/twice_rank.mjs
```

脚本原样取自 `checker/reach/`，两份 Cordis 上各跑一遍。

## 审计见证重放（第 4.4 节，约 1 分钟）

先按 REPRODUCE.md 第 1 步备好 checker（`$W0/env` 里有插件与 dsh 源码，checker 的 `.vendor` 是 `fcc0ad46`），再：

```sh
sh prepare.sh ~/veridsh-host ~/veridsh-cmp       # 从已构建的 veriDSH 检出取两份 Cordis
CHECKER=<checker 目录> PLUGINS_ROOT=$W0/env/plugins DSH_ROOT=$W0/env/dsh sh replay.sh ~/veridsh-cmp ~/veridsh-cmp/out/replay
```

五份 Cordis 同时跑，预期：`default` 50/50，`veridsh` 与 `base` 各 46/50（少的是同样 4 个），`veridsh-root` 与 `base-root` 各 50/50。版本不对时脚本拒绝运行。`count.mjs` 记下每个子进程的内核实例数与调用数，用来确认内核真的在跑。

少的 4 个都属于 ds-harness-remote 0.6.7 与 dsh-ops 0.5.5：它们用 `ctx.root`，而 dsh 提交 `1511a6ed44`（2026-11-05，随 0.2.3-alpha.1 发布）把它换成了 `ctx[Context.root]`，插件无法正常启动。`-root` 两份只加回这一个别名。

## 完整宿主（第 4.4 节，四个宿主同时跑约 6 分钟，内存约 11 GB）

起 veriDSH 的整个 web 宿主，跑论文附录 A 的 22 个缺陷（`checker/real/defects.sh`，同一套自动判定）与 7 个补充场景。

- veriDSH：把检出 `git clone` 到 `~/veridsh-host`，检出 `ddbd1481e`（rc.5 是 `63b6da2`，放在 `~/veridsh-host5`），用 `~/.cache/cordis-check` 的 Node 24.22.3 与 pnpm 11.28.5 运行 `pnpm install --frozen-lockfile --ignore-scripts` 与 `pnpm run build --serial`（约 5 分钟）。`node apps/cli/lib/vdsh.js --vh-status` 应报内核 SHA-256 `4103c792…`。
- 对照：npm 的 dsh 0.3.0-rc.4 与 rc.5，装在 `~/.cache/cordis-check/dsh-host-03` 与 `dsh-host-035`。

```sh
O=~/veridsh-cmp/out/host
DSH_HOST=dsh-host-03 sh host.sh $O/stock4 &
DSH_HOST=dsh-host-03 DSH_BIN=$HOME/veridsh-host/apps/cli/lib/vdsh.js sh host.sh $O/veri4 &
wait
node compare.mjs $O/stock4 $O/veri4              # 逐步比较, 自动去掉端口, 令牌等每次都变的内容
```

rc.5 换成 `dsh-host-035` 与 `veridsh-host5`。`EXTRA_IMPORT=$PWD/root-alias.mjs` 给宿主进程补回 `ctx.root`，用它上面两个插件才能比。每份用私有的 `/tmp`（绑到输出目录，在磁盘上），记录留在 `runs/`，装好的宿主跑完就删。

预期：原样跑时 dsh 18/22、veriDSH 17/22；补回 `ctx.root` 后 19/22、18/22；25 个场景里 23 个逐步相同。剩下两个：`free-search` 在 veriDSH 上停用过早会丢（等 5 秒的 `free-search-late` 两边相同），`mobile` 在两边都没有结果（探测途中宿主退出，要等满 240 秒）。实际结果在 [results.txt](results.txt)。

停用被抹掉的复现：`scenarios/free-search-race.json`（落定后立刻停用，之后每 3 秒读一次路由，共 6 次）；`free-search-disable.json`、`free-search-loop.json` 是追查时用的。用 `checker/real/run.sh` 跑，例如

```sh
cd ../../../checker/real
DSH_BIN=$HOME/veridsh-host5/apps/cli/lib/vdsh.js DSH_HOST=dsh-host-035 ALLOW_RISK=1 \
  sh run.sh fsr-veri5 /mnt/d/cordis-rocq/docs/research/vharness-repro/scenarios/free-search-race.json dsh-free-search@0.9.82
```
