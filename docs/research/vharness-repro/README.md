# vharness.md 的实测脚本

[vharness.md](../vharness.md) 第 4.3、4.4 节的实测都用这里的脚本跑。环境：WSL，Node 22.22.1，esbuild 用 `D:\cordis-fork` 装的那一份（可用 `ESBUILD_FROM` 指向别的 `package.json`）。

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

## 审计见证重放（第 4.4 节）

`replay.sh` 用封存的 `checker/` 把 `checker/witnesses/` 的 50 个见证在三份 Cordis 上各重放一遍：checker 默认的 dsh `9e7a095`、veriDSH、分叉点。`count.mjs` 由 `NODE_OPTIONS` 注入，记下每个子进程实例化了几个内核、调用了多少次。插件取审计时的版本（`PLUGINS_ROOT`）。

## 完整宿主（第 4.4 节）

不只换 Cordis，而是起 veriDSH 的整个 web 宿主，用 `checker/real/` 的驱动插件跑 A、A′、C 类的场景。

- veriDSH：在 WSL 里 `git clone` 本地的 veriDSH 检出到 `~/veridsh-host`，检出 `ddbd1481e`（rc.5 是 `63b6da2`，放在 `~/veridsh-host5`），用 `~/.cache/cordis-check` 的 Node 24.22.3 与 pnpm 11.28.5 运行 `pnpm install --frozen-lockfile --ignore-scripts` 与 `pnpm run build --serial`（约 5 分钟）。`node apps/cli/lib/vdsh.js --vh-status` 应报内核 SHA-256 `4103c792…`。
- 对照：`checker/real/setup.sh` 装的 `dsh-host-03`（npm 的 dsh 0.3.0-rc.4）；rc.5 的对照另装在 `~/.cache/cordis-check/dsh-host-035`。
- `checker/real/run.sh` 的 `DSH_BIN` 指定 CLI 入口，不给时用 npm 装的 dsh。

```sh
DSH_HOST=dsh-host-03 ALLOW_RISK=1 sh run-ac.sh 03
DSH_BIN=$HOME/veridsh-host/apps/cli/lib/vdsh.js DSH_HOST=dsh-host-03 ALLOW_RISK=1 \
  HOST_NODE_ARGS="--import $PWD/count.mjs" sh run-ac.sh veri
```

记录在 `/tmp/ac-<场景>-<后缀>.txt`，内核计数在 `/tmp/vhcount.log`。去掉端口、令牌后逐行比较两边的驱动记录。

停用被抹掉的复现：`scenarios/free-search-race.json`（落定后立刻停用，之后每 3 秒读一次路由，共 6 次）。`free-search-disable.json`、`free-search-loop.json` 是追查时用的，`free-search-reuse-late.json` 是等 5 秒再做的 A 类见证。用法同上，例如

```sh
cd ../../../checker/real
DSH_BIN=$HOME/veridsh-host5/apps/cli/lib/vdsh.js DSH_HOST=dsh-host-035 ALLOW_RISK=1 \
  sh run.sh fsr-veri5 /mnt/d/cordis-rocq/docs/research/vharness-repro/scenarios/free-search-race.json dsh-free-search@0.9.82
```
