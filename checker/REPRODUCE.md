# 复现论文的实验

给人和 LLM 用的复现说明。论文是 [checker-report](../checker-report/)（《卸载能复原吗？》），实验程序就是本目录。照顺序执行下面的命令，每步都写了预期结果和判定方法。

要复现的结论有三个：

1. checker 在 26 个插件上重放并重新发现 **50 个见证**，归结为 **22 个缺陷**；
2. 只做"装、卸、重装"的基线只能找到 **9 个**；
3. 这 22 个缺陷在未修改的真实 dsh 宿主上**全部复现**。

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

`full` 一节还应写明与基准的 50 个见证相比，"基准有，这次没有"与"这次有，基准没有"都是 (无)。

六个配置全跑用 `sh ablation.sh $W/out`，在 32 核机器上约 15 分钟。

**与论文的已知出入**：论文消融表是改进前的 checker 测的，完整配置是 48 个见证；现在的版本能稳定得到 50 个，耗时也短得多（论文"调度敏感性"一节说明了这些改进）。**比较时看"已确认缺陷"一列，不看见证数和耗时。**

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

## 怎样算复现成功

| 结论 | 标准 |
|---|---|
| 见证可重放 | 第 2 步 50/50 |
| 22 个缺陷 | 第 3 步 `full` 的"已确认缺陷"是 22 |
| 基线只找到 9 个 | 第 3 步 `plain` 的"已确认缺陷"是 9 |
| 真实宿主复现 | 第 4 步 22/22 |

四条都满足就是完整复现。报告时请写明：每步的实际数字、`.vendor/SOURCE` 的内容、机器核数，以及没有做的步骤。

## 对不上时

| 现象 | 原因与处理 |
|---|---|
| 大量 `? 无结论` | 多半是没设 `PLUGINS_ROOT` / `DSH_ROOT`，或 `.vendor/SOURCE` 不是 `fcc0ad46`。重做第 1 步最后两行 |
| 少几个见证，或有"不稳定" | 机器负载。用 `CHECK_JOBS=4` 重跑；`dsh-mobile-plugin` 与 `dsh-prime-memory` 最敏感 |
| `integrity …` 不符 | npm 上的包与记录不同。停下来报告，不要跳过 |
| 下载 404 | 作者撤下了旧版。需要向论文作者要备份（见下） |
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

之后第 4 步的插件都从这里安装。

## 没有覆盖的

- 第三轮插件的定向复现（[real/run-newround.sh](real/run-newround.sh)）、提交 issue 前的复测（[real/run-recheck-web.sh](real/run-recheck-web.sh)、[real/run-recheck-misc.sh](real/run-recheck-misc.sh)）和宿主改动前后的对照（[real/contrib-host.mjs](real/contrib-host.mjs)）：程序与版本都在，但没有自动判定，要对照 [FINDINGS.md](FINDINGS.md) 读输出。
- 65 个包的源码审计是人工做的，不能重跑，记录在 [PLUGIN-AUDIT.md](../docs/audit/PLUGIN-AUDIT.md)。
- `real/` 下带 `edsl` 字样的脚本属于另一项工作，与论文无关。
- 独立的 `cordis-check` 仓库是本目录的后续版本，命令和见证格式都不同，不能用来重放这里的见证。
