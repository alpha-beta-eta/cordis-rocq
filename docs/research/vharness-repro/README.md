# vharness.md 的实测脚本

[vharness.md](../vharness.md) 第 4.3、4.4 节的三组实测都用这里的脚本跑。环境：WSL，Node 22.22.1，esbuild 用 `D:\cordis-fork` 装的那一份（可用 `ESBUILD_FROM` 指向别的 `package.json`）。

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
