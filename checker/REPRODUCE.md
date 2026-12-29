# 复现论文的实验

给人和 LLM 用的复现说明。论文是 [checker-report](https://github.com/alpha-beta-eta/cordis-rocq/tree/main/checker-report)（《卸载能复原吗？》），实验程序就是本目录。本目录在 cordis-rocq 仓库里，也打成了固定版本的压缩包，现在是第 2 版 `cordis-checker-repro-v2`（[第 1 版](https://github.com/alpha-beta-eta/cordis-rocq/releases/tag/checker-repro-v1)只到第 6 步，两版的差别见文末）；压缩包不含论文稿，也不含 dsh、Cordis 与插件的代码。本目录与 `docs/audit/` 以 [MIT 许可证](LICENSE)发布；dsh、Cordis 与各插件各有自己的许可证。照顺序执行下面的命令，每步都写了预期结果和判定方法。

要复现的结论有三个：

1. checker 在 26 个插件上重放并重新发现 **50 个见证**，归结为 **22 个缺陷**；
2. 只做"装、卸、重装"的基线只能找到 **9 个**；
3. 这 22 个缺陷在未修改的真实 dsh 宿主上**全部复现**。

第 1 到 4 步复现这三个结论。第 5、6 步是论文正文的其余实验，第 7 到 9 步是第 1 版发布之后补做的实验（论文 4.2 到 4.5 节的部分数字，以及附录 D、E）。

## 给执行者（尤其是 LLM）的规则

- **版本全部固定，不要升级。** 不要把任何包换成 latest，也不要用 `npm install` 代替脚本里的 `npm ci`。新版插件大多已修复这些缺陷，换了版本，"没复现"是正常的，也说明不了什么。
- **只看退出码会误判。** `check.sh replay` 全部复现时退出码是 **1**，不是 0（1 = 找到了违反性质的反例）。`real/defects.sh` 相反，22 条全部复现时是 0。
- **"无结论"不是"没复现"。** 装不上、超时、缺输出都算无结论，先修环境再重跑，不要计入结果。
- **不要为了凑数改程序、见证或判定。** 数字对不上时，照"对不上时"一节排查，并如实报告。
- **不要在 checker 运行时同时跑别的重活。** 机器满载会让 fiber 来不及落定，影响判定。
- **这里会执行第三方插件的代码。** checker 在沙箱子进程里跑（禁网、禁派生子进程）；真实宿主用一次性的 `HOME` 和只有回环接口的网络命名空间，后者要 root，不是 root 时脚本会打印 `NOT isolated`。请在 WSL、虚拟机或容器里做，不要在存有凭据的机器上直接跑。

## 版本

| 对象 | 版本 | 记录在 |
|---|---|---|
| checker 的 Cordis | 4.1.0，取自 dsh 提交 `fcc0ad462172522aaf5c93a7b2e01f6b9f0b0159` | [benchmark.json](benchmark.json) |
| 26 个插件 | 2026-11-23 的 npm 版本，含完整性哈希 | [benchmark.json](benchmark.json) |
| 真实宿主 | dsh 0.2.2-rc.5（Cordis 4.1.0） | [real/locks/](real/locks/) 的 lockfile |
| 第二个真实宿主 | dsh 0.2.3-alpha.4，只用于第三轮的 `@linxin666/*` 包 | 同上 |
| 插件的间接依赖 | 447 个包，含完整性哈希 | [real/locks/plugins.json](real/locks/plugins.json) |
| 附录 D 的插件与宿主 | 2026-12-29 的 npm 最新版；dsh 0.3.0-rc.5（Cordis 4.2.1）与 0.4.0-rc.1（Cordis 4.3.0） | [real/defects.sh](real/defects.sh)、[real/locks/plugins-latest.json](real/locks/plugins-latest.json) 与 `real/locks/` 的 lockfile |
| Node / pnpm | 24.22.3 / 11.28.5 | [real/setup.sh](real/setup.sh) |

dsh、Cordis 和插件的代码不在本目录里，由脚本按上表下载并核对哈希。间接依赖是 2026-12-28 重跑成功时固定的；最初的实验（2026-11 至 12 月初）没有记下它们，所以不保证与当时逐个相同。

## 环境

- Linux x86-64 或 WSL2，root（用于网络隔离），约 6 GB 磁盘，建议 16 GB 内存；
- `git`、`curl`、`tar`、`xz`、`openssl`、`unshare`、`ip`；
- 能访问 npm、nodejs.org 与 GitHub。
- `/tmp` 最好在磁盘上。第 4 步在 `/tmp` 里装 18 个宿主，跑完也不删；`findmnt -T /tmp` 若显示 `tmpfs`（WSL2 的 Ubuntu 常是这样），它们全占内存。可以只给自己的 shell 换成磁盘目录，后面各步都在这个 shell 里做：

  ```sh
  mkdir -p "$HOME/repro-tmp"; unshare -m sh -c 'mount --bind "$HOME/repro-tmp" /tmp; exec bash'
  ```

- WSL2 上，最后一个 `wsl` 连接断开十几秒后发行版就会关机，tmpfs 的 `/tmp` 随之清空。所以要在同一个连接里跑完，并把结果存到 `/tmp` 以外。

以下命令都在本目录（`checker/`）下执行，`W` 是任意一个空的工作目录：

```sh
W=$HOME/cordis-repro
```

## 第 1 步：准备（约 5 分钟，取决于网络）

```sh
sh real/setup.sh paper                         # Node, pnpm 与两个真实宿主, 装在 ~/.cache/cordis-check
export PATH=$HOME/.cache/cordis-check/node-v24.22.3-linux-x64/bin:$PATH
git clone --filter=blob:none https://github.com/deepseek-ai/deepseek-harness.git $W/dsh-git
sh benchmark-setup.sh $W/env $W/dsh-git        # 26 个插件, dsh 源码
sh setup.sh $W/env/dsh                         # 把 fcc0ad46 的 Cordis 放进 .vendor/
export PLUGINS_ROOT=$W/env/plugins DSH_ROOT=$W/env/dsh
```

**预期**：26 行 `plugin: … ok`；一行 `host: 0.2.2-rc.5, cordis 4.1.0`；最后一行以 `deepseek-harness fcc0ad46` 开头。最后这行若是别的提交，后面的结果都不算数。

两个 `export` 对后面的 checker 命令是必需的：不设就会去用默认路径下别的版本。

## 第 2 步：重放 50 个见证（约 20 秒）

```sh
sh check.sh replay witnesses/*.json > $W/replay.txt; echo "exit $?"
grep -c '✗ 复现' $W/replay.txt
```

**预期**：`exit 1`，计数 `50`。`✗` 表示"性质被违反"，也就是复现成功；`✓ 未复现` 和 `? 无结论` 都应为 0 行。

## 第 3 步：从头发现（基线与完整配置约 4 分钟）

第 2 步用的是存好的操作序列，这一步让 checker 自己重新找。

```sh
sh ablation.sh $W/out plain full
node ablation-report.mjs $W/out                # 写到 reports/ablation.md
```

**预期**（`reports/ablation.md` 的表）：

| 配置 | 见证 | **已确认缺陷** | 论文的缺陷数 |
|---|---|---|---|
| plain（基线） | 9 | **9** | 9 |
| no-fault-restart | 13 | **13** | 13 |
| no-fault | 32 | **15** | 15 |
| no-restart | 31 | **20** | 20 |
| no-late | 47 | **21** | 21 |
| full（完整） | 50 | **22** | 22 |

以上是 2026-12-28 的实测。只跑 `plain full` 时表里只有这两行。

论文 4.5 节还单独跑了“常规测试加故障注入”，它不在默认的六个配置里：`sh ablation.sh $W/out plain-fault`，**预期** 27 个见证，16 个缺陷。

`full` 一节还应写明与基准的 50 个见证相比，"基准有，这次没有"与"这次有，基准没有"都是 (无)。

每个配置都会写一行"无结论 (装不上): michengai__dsh-archive-manager"，**这是预期结果，不是环境出错**：checker 里 `zod` 是替身，什么都判通过，dsh 的存储层因此拒绝了自己的 workspace 定义。`dsh-mnemon` 能装上，但子包是替身，配置校验失败，没有 ACTIVE 的 fiber，它的"没有见证"也不说明问题。两者在真实宿主上都能正常启动。它们留在 26 个之内，因为样本是事先按下载量定的；不要为了凑整从清单里删掉。

六个配置全跑用 `sh ablation.sh $W/out`，在 16 核 32 线程的机器上约 15 分钟。

**与论文对照**：论文消融表与上表来自同一版本，见证数与缺陷数都应相同；耗时取决于机器，不必一致。（2026-12-28 以前的论文稿用的是改进前的 checker，完整配置是 48 个见证，缺陷数相同；`reports/ablation.md` 里存的也是那一次的结果，跑完会被覆盖。）

## 第 4 步：在真实宿主上复现 22 个缺陷（约 3 分钟）

```sh
sh real/defects.sh
```

它起 18 个一次性的真实宿主（每批 6 个，用 `JOBS=` 调），用真实操作触发每个缺陷：停用再启用插件、占住路由、重启服务、发 HTTP 请求。

**预期**：最后一行 `22/22 defects reproduced on the real host`，退出码 0。

判定写在 [real/defects.mjs](real/defects.mjs)，每条缺陷先验对照（例如正常停用确实会撤销路由），再验缺陷的表现。有两条的表现本来就与 checker 的预测不同，论文里记作 D：

- `A-free-search`：路由不泄漏，但设置接口由占位的插件应答（HTTP 418）；
- `C-dshRemote-pair`：不论安装次序，总是 dsh-remote 拿到服务。

单个场景的宿主输出在 `/tmp/cordis-real-defect-<名字>/`，日志在 `/tmp/cordis-real-logs/<名字>.log`；日志里应有 `== locked: n/n packages match`。

## 第 5 步：宿主改动前后的对照（checker 部分约 4 分钟）

论文 `tab:patch` 的 checker 一栏：让宿主统一托管登记（`CHECK_CONTRIB=1`），重跑全部模板。

```sh
export CHECK_CONTRIB=1
CHECK_OUT=$W/contrib sh check.sh check --all > $W/contrib.log 2>&1
CHECK_OUT=$W/contrib sh check.sh pair ds-harness-remote dsh-remote >> $W/contrib.log 2>&1
unset CHECK_CONTRIB
ls $W/contrib/witnesses | wc -l
ls $W/contrib/witnesses witnesses | grep json | sort | uniq -u   # 只在一边的见证
```

**预期**：`39`。只在一边的有 13 个：消失 12 个（11 个 `*-fault-*` 与 `dsh-windows-mcp-unload`），新出现 1 个（`dsh-mobile-plugin-fault-webServer.register-3`）。真实宿主那一栏是第 6 步的 `c-*`。

模板之外的序列 P1–P5 在 checker 上的部分（约 20 秒）：

```sh
node --no-warnings --import ./register.mjs beyond.mjs    # 会重写 reports/beyond.json
git diff --stat reports/beyond.json                      # 预期: 没有差别 (没有 git 就与原文件比较)
```

## 第 6 步：真实宿主上的其余场景（约 3 分钟）

第三轮定向复现、提交 issue 前的复测、宿主改动后的对照、P1–P5，共 38 个场景。**没有自动判定**：每个场景的输出写到一个文件，照下表读 `== driver log` 与 `== host log tail` 之间的部分。

```sh
sh real/rest.sh $W/rest                   # 只跑几个: sh real/rest.sh $W/rest nr-team web-agents
```

每行都应是 `ran <名字> (exit 0)`，每个日志里都应有 `== locked: n/n packages match`。

| 场景 | 预期 |
|---|---|
| `nr-residue` | 停用后 `/modlens*` 2 条、`/dshm` 1 条路由仍在（处理器编号不变）并应答；再启用后 `dshm` 有一个 fiber FAILED（duplicate exact route） |
| `nr-team`、`web-team` | team 停用再启用后 fiber ACTIVE，但工具 0/1，监听器里没有 `ui-task-board-team`；看板重启后也不恢复 |
| `nr-genui` | 两种次序都只剩一个 `genui` 条目，属于后装的包 |
| `nr-vision`、`misc-vision` | 两次输出相同；激活后 agent a1 有 11 个工具，`vision_ground` 是另一个定义；toolkit 停用后 0 个 |
| `nr-hindsight` | 停用后 fiber DISPOSED，`pgrep` 仍有 1 个进程；末尾"宿主退出后仍在的进程"列出 `deepen.js` |
| `web-ledger` | 工具名被占而失败、停用后，锁文件的 fd 仍开着，35 秒后 mtime 仍被刷新；再启用 FAILED：`already owned by process` |
| `web-agents` | `web-ui-agents` FAILED（duplicate exact route）；停用 `dsh-agents` 后路由 0 条、工具 0/7 |
| `web-archive` | 停用后两个会话目录还在，`lastDeleteRun` 的 `failed` 为 2（inactive context） |
| `web-archive-ctl` | 对照，不停用：两个会话被删，`ok` 为 2 |
| `web-archive-late` | 停用后 15 秒，两个会话仍被删，`ok` 为 2。对时机敏感，不符时单独重跑 |
| `misc-wallpaper` | `/diag` 被占时根路径 418，插件仍 ACTIVE；占位撤走后 404；重启插件后 204。落盘的探针没有被占期间根路径的那次 |
| `misc-market` | 失败并停用后 `log.ndjson` 又写了 2 行（约 27 秒后）；对照 `-ctl` 之后没有新行 |
| `c-whale`、`c-dshmarket`、`c-dsh-remote`、`c-workbuddy`、`c-qqbot` | 被占时全部 ACTIVE；停用后路由未登记，404；再启用换成新处理器 |
| `c-windows-mcp`、`c-mobile` | 停用后 0 条路由；再启用全部是新处理器 |
| `c-free-search` | 被占的路径回 409 `route conflict` |
| `c-restarts`、`b-restarts` | 两边相同：dshmarket 的 fiber 4、5、6、7 |
| `p1-handover` | 停用 dsh-remote 后 `dshRemote -> (无)`，ds-harness-remote 仍全部 ACTIVE |
| `p2-*`（5 个） | 被占时 FAILED，残留 1 条加占位 1 条；重启 webServer 后 0 条且仍 FAILED；重启插件后恢复 |
| `p3-memory`、`p3-dshmarket`、`p3-superagent` | `beforeExit` 1 到 7；fiber 4、5、6、7；第三个是对照，不变 |
| `p4-index` | 1、0、1、1 行 |
| `p5-memory` | 0/13、13/13、13/13，停用后 0/14；`beforeExit` 剩 2 |
| `mobile-restart` | 每次重启后仍是 2 个 ACTIVE 的 fiber，路由全部换新（checker 的这两个见证是误报） |
| `im-late` | 控制器缺席时 `$` PENDING，晚到后恢复为全部 ACTIVE |
| `cascade` | webStartup 重启不影响 image-gen 的 epoch；systemPrompt 重启后它的 epoch 变，web-search-free 只剩 1 个 fiber |

2026-12-28 断网、只用本地备份全部重跑过一遍，以上各条都符合。原记录在 [FINDINGS.md](FINDINGS.md) 与 [CONTRIB.md](https://github.com/alpha-beta-eta/cordis-rocq/blob/main/docs/extensions/CONTRIB.md)。

## 第 7 步：检查器上的补充实验（约 25 分钟）

**分开检验 H1 与 H2**（论文 4.4 节、附录 E）。第 5 步的 `CHECK_CONTRIB=1` 把两项一起打开，这里分开：

```sh
sh h1h2.sh $W/h1h2                        # 五个配置, 每个约 4 分钟; 只跑几个: sh h1h2.sh $W/h1h2 h1-web h2-all
```

| 配置 | 含义 | 预期 |
|---|---|---|
| `contrib` | 两项都加，全部接口 | 39 个见证 |
| `h1-web` | 只加 H1，只改 Web 服务器的三个接口 | 39 |
| `h1-all` | 只加 H1，全部非托管接口 | 39 |
| `h2-all` | 只加 H2，全部表 | 50 |
| `h1h2-web` | 两项都加，只改 Web 服务器 | 39 |

39 的四行都应是 `12 gone`，新出现的 1 个是 `dsh-mobile-plugin-fault-webServer.register-3`。

**两两组合的安装次序**（附录 E）：

```sh
sh pairs.sh $W/pairs                      # 276 对, 归类写到 $W/pairs/pairs.md
```

**预期**：178 对相同，1 对服务归属不同（`ds-harness-remote+dsh-remote`），97 对只有监听器先后不同，其中 20 对涉及依次处理同一份数据的事件；没有无结论的。

**dshmarket 多出的 fiber**（4.3 节末尾）：在副本里只改一处，再看见证是否消失。

```sh
sh dshmarket-fix.sh $W/fix                # 预期: original 2 个重启见证, fixed 0 个
```

## 第 8 步：真实宿主上只含 H1 的对照（约 3 分钟）

```sh
sh real/h1.sh
sh real/pair-repeat.sh                    # dshRemote 冲突, 两种安装次序各 5 次
```

`h1.sh` 造三个宿主（未修改的副本各加一个可注入错误的版本，以及只含 H1 的版本），每个场景在“未修改”与“只含 H1”上各跑一次，自动判定。**预期**最后一行 `9/9 scenarios as expected`，退出码 0：

- 5 个插件靠真实的撞名触发：未修改的宿主残留首条路由，之后再也启用不了；只含 H1 时停用后 404，撤掉占位后能启用。
- `windows-mcp`、`mobile` 正常停用：分别残留首条路由（该场景只看一条）与 288 条（286 条 HTTP 加 2 条升级路由）；只含 H1 时为 0。
- `free-search`、`whale-tap` 注入一个不是重名的错误：分别残留 1 条与 26 条；只含 H1 时为 0。

`pair-repeat.sh` 的**预期**是 `10/10 won by dsh-remote`。

## 第 9 步：新版本的补测（附录 D，约 15 分钟）

```sh
sh real/setup.sh latest                   # 另装 dsh 0.3.0-rc.5 与 0.4.0-rc.1
sh real/latest.sh                         # 只跑几个组合: sh real/latest.sh run latest-022 paper-030
```

它把第 4 步的 22 个场景换成新版插件或新宿主重跑，再与 [real/latest-expected.json](real/latest-expected.json) 比较。组合名是“插件版本-宿主版本”：`paper` 是论文正文的版本，`latest` 是 2026-12-29 的最新版；`022`、`030`、`040` 是 dsh 0.2.2-rc.5、0.3.0-rc.5、0.4.0-rc.1。**预期**：

| 组合 | `latest-022` | `paper-030` | `latest-030` | `paper-040` | `latest-040` |
|---|---|---|---|---|---|
| 复现 | 8/22 | 18/22 | 7/22 | 18/22 | 7/22 |

每行还应写 `same as the record`。单个组合的 `N/22` 之后退出码是 1，属正常；`latest.sh` 自己的退出码 0 才表示与记录一致。

**“没复现”不等于修好**，读结果时注意：

- `latest-022` 的 `B-mobile-plugin` 与 `B-cost-meter` 只是属性改了名：`latest.sh` 在末尾列出停用后仍留下的全局属性。
- `latest-022` 的 `A-dsh-ops` 是插件要求 dsh 0.2.3 以上，在这个宿主上启动不了，不能判定；`A-qqbot` 是插件不再直接注册 Web 路由，场景不适用。
- `paper-040` 在 2026-12-29 稿的附录 D 里是 17 个，少了 `A-free-search`：那一次停用还没生效就去占位，占位失败，场景没有跑成。后来重跑 13 次都复现，所以这里的参照是 18 个；现在的判定遇到占位失败会报 `INCONCLUSIVE`。
- `paper-030`、`paper-040` 没复现的几条，都是旧插件与新宿主不兼容或场景没有跑成。

附录 D 还说 `dsh-ops` 0.5.11 在检查器里注入故障后序号仍会递增：

```sh
mkdir -p $W/ops/dsh-ops/0.5.11 && ( cd $W/ops/dsh-ops/0.5.11 && mv "$(npm pack --silent dsh-ops@0.5.11)" pkg.tgz && tar xzf pkg.tgz )
PLUGINS_ROOT=$W/ops CHECK_TEMPLATES=fault CHECK_OUT=$W/ops-out sh check.sh check dsh-ops
```

**预期**：见证 `dsh-ops-fault-systemPrompt.section-*`，差异里再装后的提示段序号比第一次安装大。

附录 D 当时没有锁定插件的间接依赖。[plugins-latest.json](real/locks/plugins-latest.json) 是打第 2 版包时重跑收下来的，除上面说的 `paper-040` 的 `A-free-search` 外，结果与当时逐条相同。

## 怎样算复现成功

| 结论 | 标准 |
|---|---|
| 见证可重放 | 第 2 步 50/50 |
| 22 个缺陷 | 第 3 步 `full` 的"已确认缺陷"是 22 |
| 基线只找到 9 个 | 第 3 步 `plain` 的"已确认缺陷"是 9 |
| 真实宿主复现 | 第 4 步 22/22 |
| 宿主改动消除路由泄漏 | 第 5 步 39 个见证，第 6 步 `c-*` 各行符合 |
| 其余真实宿主结论 | 第 6 步其他各行符合 |
| H1 与 H2 分别的作用 | 第 7 步 `h1h2.sh` 与第 8 步 `h1.sh` 符合 |
| 安装次序 | 第 7 步 `pairs.sh` 的计数符合 |
| 新版本的情况 | 第 9 步与记录一致 |

前四条满足就复现了论文的主要结论，九条都满足是完整复现。报告时请写明：每步的实际数字、`.vendor/SOURCE` 的内容、机器核数，以及没有做的步骤。

## 对不上时

| 现象 | 原因与处理 |
|---|---|
| 大量 `? 无结论` | 多半是没设 `PLUGINS_ROOT` / `DSH_ROOT`，或 `.vendor/SOURCE` 不是 `fcc0ad46`。重做第 1 步最后两行 |
| 少几个见证，或有"不稳定" | 机器负载。用 `CHECK_JOBS=4` 重跑；`dsh-mobile-plugin` 与 `dsh-prime-memory` 最敏感 |
| `integrity …` 不符 | npm 上的包与记录不同。停下来报告，不要跳过 |
| 下载 404 | 作者撤下了旧版。需要向论文作者要备份（见下） |
| `ERR_PNPM_META_FETCH_FAIL`、`ECONNRESET` | 访问 npm 时断网，插件没有装上，场景没有跑。`defects.sh` 遇到这种失败会自动重试两次；仍然失败就等网络恢复后重跑 |
| `INCONCLUSIVE (ENOENT)` | 那个场景的宿主没跑完，看 `/tmp/cordis-real-logs/` 里的日志 |
| `differs: …`，场景没有跑 | 间接依赖没有按清单安装。不要用 `UNPINNED=1` 绕过，那样测的就是别的版本 |
| WSL 每次启动约 90 秒后所有进程被杀，日志有 `init.scope: Stopping timed out. Killing.` | 之前内存耗尽过（OOM），systemd 每次启动都读到虚拟机里留下的记录，于是停掉整个 `init.scope`。让 WSL 虚拟机退出一次即可：断开所有连接等一两分钟，或确认没有别的任务后执行 `wsl --shutdown` |
| 用本地镜像时 `ECONNREFUSED 127.0.0.1:4873` | 镜像没起，或者环境里有代理变量（WSL 的 `autoProxy` 会自动设），pnpm 连镜像也走代理。先 `unset http_proxy https_proxy all_proxy HTTP_PROXY HTTPS_PROXY ALL_PROXY` |
| `host network: NOT isolated` | 不是 root。结果仍可用，但插件能连外网 |

## npm 上的旧版消失以后

`real/locks/mirror.mjs` 能把 447 个包的 tarball（约 800 MB）存到本地，再当作只读的 npm registry 使用：

```sh
node real/locks/mirror.mjs fetch $W/mirror      # 下载并逐个核对哈希
node real/locks/mirror.mjs serve $W/mirror &    # 起在 127.0.0.1:4873
export npm_config_registry=http://127.0.0.1:4873/ pnpm_config_registry=http://127.0.0.1:4873/
```

之后第 4、6、8 步的插件都从这里安装。第 9 步的新版插件（238 个包）不在这份镜像里，要另存一份：

```sh
PINS=real/locks/plugins-latest.json node real/locks/mirror.mjs fetch $W/mirror-latest
PINS=real/locks/plugins-latest.json node real/locks/mirror.mjs serve $W/mirror-latest &   # 先停掉上面那个, 端口相同
```

`PINS` 只写在这两条命令前面，不要 `export`：它是相对路径，会让第 9 步的脚本找不到清单。这份镜像只含最新版插件，所以只能跑 `latest-*` 三个组合；`paper-*` 用前一份。

## 与第 1 版的差别

- 新增第 7 到 9 步及其脚本：`h1h2.sh`、`pairs.sh`、`dshmarket-fix.sh`、`real/h1.sh`、`real/pair-repeat.sh`、`real/latest.sh`；`ablation.sh` 多了 `plain-fault` 配置，`contrib-host.mjs` 多了 `--h1`。
- 修正 `real/setup.sh`：第 1 版在没有装过宿主的机器上会停在 `Invalid package config …/package.json`，真实宿主装不上，第 4、6 步因此走不通。
- 检查器多了 `CHECK_H1`、`CHECK_H2` 两个开关，不设时行为与第 1 版相同；50 个见证文件没有变。
- `docs/audit/` 按 2026-12-28 的 issue 状态更新，并更正了几处记录。

## 没有覆盖的

- 与 veriDSH 的对照（论文附录 H）不在压缩包里，见 cordis-rocq 仓库的 `docs/research/vharness-repro/`。
- 扩充样本的 37 个包也用检查器补跑过，但见证没有逐条归因，没有收入。
- dsh-web 的 diagrams（只在浏览器里看得到）与 remote-bridge 的防火墙规则（只在 Windows 上，要改本机防火墙）：当时就没有在真实宿主上复现。
- 65 个包的源码审计是读代码得出的，不是可执行的实验，记录在 [PLUGIN-AUDIT.md](../docs/audit/PLUGIN-AUDIT.md)。
- `real/` 下带 `edsl` 字样的脚本属于另一项工作，与论文无关。
- 独立的 `cordis-check` 仓库是本目录的后续版本，命令和见证格式都不同，不能用来重放这里的见证。
