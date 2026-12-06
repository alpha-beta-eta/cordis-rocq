# 热门插件的多来源判定 (2026-12-06)

之前 (docs/PLUGIN-AUDIT.md) 的"热门"只看一个数：npm 上月下载量。这一版换成四个来源，各自排名，至少两个来源进前 40 才算热门。

## 四个来源

1. **npm 上月下载量**：取自社区目录 `dsh-plugin-catalog` 2026.1205.32023 (14730 条，awesome-dsh-plugin.com 的同一份数据)，统计窗口 2026-11-05 至 12-04。
2. **npmmirror 同一窗口的下载量** (`registry.npmmirror.com/downloads/range/…`)：dsh 的用户大多经国内镜像装包，这是与 npm 独立的一份计数。对目录里 npm 下载 ≥1500 或 star ≥200 的 3380 个包取了数。
3. **GitHub star**：只算插件独占一个仓库的条目。目录里有不少条目是大仓库的子目录 (archify 10 万、hindsight 6.5 万、OpenViking 4.3 万)，那是父仓库的 star，不计。
4. **推荐文章的提及**：读到正文的 7 篇 (百度智能云、CSDN ×3、composio、zimaspace、scriptbyai) 加 HOL 的榜单，数每个插件被推荐几篇；≥2 篇算进 (排名不按篇数细分)。知乎两篇 403、CSDN 一篇 521，没读到。

脚本在 [checker/popularity/](../checker/popularity/)：`mirror.py` 取镜像下载量，`rank.py` 合并排名，`fetch.py` 下载解压。

## npm 下载量单独看会偏

npm 的计数包括镜像同步每个新版本的 tarball，发版越勤，数越虚。和镜像的计数比 (npm ÷ npmmirror；镜像下载 ≥5000 的 120 个包里，中位数 2.7，四分位 2.0 到 3.4)：

| 插件 | npm 名次 | 镜像名次 | npm ÷ 镜像 | 说明 |
|---|---|---|---|---|
| dsh-agent-compare | 7 | 155 | 128 | 原名单里的，镜像下载只有 3657 |
| dsh-mobile-plugin | 1 | 6 | 66 | 镜像上仍然靠前 |
| dsh-windows-mcp | 4 | 33 | 37 | |
| dsh-remote | 6 | 52 | 32 | |
| dsh-prime-memory | 14 | 106 | 28 | 原名单里的；drscrewdriver 名下的一族 (dsh-browser-cdp、dsh-thinking-levels、dsh-perm-gate …) 都是这样 |
| billion-context | 2 | 2 | 6 | 一个月发了 3539 个版本、包 65 MB，两边都被刷高；排除 |
| dsh-m | 75 | 3 | 0.1 | 反过来只在镜像上高，单一来源，未计入但已下载 |

原名单 26 个里，按新标准仍算热门的是 dshmarket、dsh-context、dsh-plugin-wallpaper-engine、dsh-mnemon、dsh-windows-mcp、dsh-whale-widget、dsh-ops、dsh-connect-workbuddy、dsh-free-search、cc-safety-net、ds-harness-remote、dsh-image-gen、@xmanrui/dsh-im、dsh-mobile-plugin、dsh-pet、dsh-cost-meter、@michengai/dsh-skills-manager、@michengai/dsh-archive-manager。dsh-agent-compare、dsh-remote、dsh-prime-memory、dsh-session-superagent、dsh-onebot-qq、@michengai/dsh-codex-ui 只有 npm 一个来源；dsh-token-diet、deep-view、@tencent-connect/dsh-qqbot 不在目录里。

## 至少两个来源进前 40 的

"来源数"是进前 40 的来源个数 (文章一列 ≥2 篇算一个)；名次一列是全目录里的名次，"—" 是没有这项数据。

| 包 | 仓库 | 来源数 | npm | 镜像 | star | 文章 |
|---|---|---|---|---|---|---|
| dsh-better-sidebar | omdsh-dev/DSH-better-sidebar | 4 | 8 | 7 | 13 | 5 |
| dshmarket | dsh-market/dsh-market | 4 | 3 | 1 | 3 | 5 |
| dsh-context | bowenliang123/dsh-context | 4 | 5 | 5 | 12 | 2 |
| dsh-plugin-wallpaper-engine | elysia395/dsh-wallpaper-engine | 4 | 28 | 23 | 6 | 2 |
| @deepseek-harness-tui/dsh-tui | ccch1mneyyy/dsh-TUI | 4 | 36 | 37 | 7 | 4 |
| @liustack/modlens | liustack/modlens | 4 | 10 | 14 | 14 | 4 |
| dsh-mnemon | omdsh-dev/dsh-mnemon | 4 | 19 | 12 | 34 | 2 |
| @liustack/modsearch | liustack/modsearch | 4 | 33 | 25 | 39 | 2 |
| dsh-vision-router | ysr666/dsh-vision-router | 4 | 38 | 26 | 32 | 2 |
| @linxin666/dsh-client-ui-task-board | zhu1090093659/dsh-web | 3 | 31 | 24 | (父仓库) | 5 |
| billion-context | ranxianglei/billion-context | 3 | 2 | 2 | 5 | — |
| dsh-windows-mcp | helloHub1212/dsh-windows-mcp | 3 | 4 | 33 | 18 | 1 |
| @linxin666/dsh-client-ui-skill-explorer | zhu1090093659/dsh-web | 3 | 26 | 19 | (父仓库) | 5 |
| dsh-whale-widget | MeteorNOX/DeepSeek-Balance-Whale-Widget | 3 | 15 | 10 | 8 | 1 |
| dsh-ops | T-Auto/dsh-ops | 3 | 12 | 8 | 11 | — |
| dsh-connect-workbuddy | dingminhua/dsh-connect-workbuddy | 3 | 20 | 9 | 22 | — |
| @nanmicoder/dsh-agent-teams | NanmiCoder/dsh-agent-teams | 3 | 46 | 29 | 20 | 4 |
| dsh-free-search | DDDMUC/dsh-free-search | 3 | 16 | 13 | 25 | — |
| cc-safety-net | kenryu42/cc-safety-net | 3 | 13 | 20 | 23 | 1 |
| ds-harness-remote | liguobao/ds-harness-remote | 3 | 21 | 15 | 16 | — |
| dsh-image-gen | shanliuling/dsh-image-gen | 3 | 30 | 17 | 24 | — |
| @xmanrui/dsh-im | xmanrui/dsh-im | 3 | 29 | 18 | 17 | 1 |
| dsh-pocket | shaobeichen/dsh-pocket | 3 | 115 | 40 | 19 | 2 |
| dsh-mobile-plugin | WNLUO/dsh-mobile-plugin | 2 | 1 | 6 | 61 | — |
| @linxin666/dsh-web-all | zhu1090093659/dsh-web | 2 | 45 | 32 | (父仓库) | 5 |
| dsh-pet | PC2005-cloud/dsh-pet | 2 | 9 | 4 | (父仓库) | 1 |
| @linxin666/dsh-ssh | zhu1090093659/dsh-web | 2 | 41 | 28 | (父仓库) | 5 |
| dsh-cost-meter | Han-1413141/dsh-cost-meter | 2 | 17 | 11 | 53 | — |
| @changfenhuang/dsh-genui | omdsh-dev/dsh-genui | 2 | 60 | 55 | 37 | 3 |
| @michengai/dsh-skills-manager | MichengAI/dsh-skills-manager | 2 | 23 | 16 | 65 | — |
| @michengai/dsh-archive-manager | MichengAI/dsh-archive-manager | 2 | 27 | 22 | 88 | — |
| @vectorize-io/hindsight-coding-agents | vectorize-io/hindsight | 2 | 22 | 30 | (父仓库) | — |
| @linxin666/dsh-pet | zhu1090093659/dsh-pet | 2 | 37 | 27 | 309 | — |
| dsh-guizang-design | op7418/dsh-guizang-design | 2 | 107 | 38 | 33 | — |

## 这次新下载的

在 `D:\dsh-plugins\<包名>\<版本>\package` (作用域的 `@` 去掉、`/` 换成 `__`)，都是 npm 上 latest，只解压，没有安装或运行。都带 `dsh` 字段和 `cordis.patch.yml`，是 dsh 插件包 (modlens、modsearch 同时是命令行工具，hindsight 同时给十几个 agent CLI 装钩子)。

| 包 | 版本 | 选入理由 |
|---|---|---|
| dsh-better-sidebar | 0.33.0 | 四个来源 |
| @deepseek-harness-tui/dsh-tui | 0.20.2 | 四个来源 |
| @liustack/modlens | 3.27.6 | 四个来源 |
| @liustack/modsearch | 5.10.17 | 四个来源 |
| dsh-vision-router | 3.5.0 | 四个来源 |
| @linxin666/dsh-web-all | 0.4.22 | dsh-web 全家桶的入口 (文章 5 篇)；连同它直接依赖的 20 个 `@linxin666/*` 包，加 skill-explorer、task-board (各三个来源) |
| @nanmicoder/dsh-agent-teams | 0.1.32 | 三个来源 |
| dsh-pocket | 2.13.2 | 三个来源 |
| @changfenhuang/dsh-genui | 0.17.0 | omdsh-dev 的 genui (文章推荐的这个)，与之前改写的 lhuans 的 dsh-genui 不是同一个 |
| @vectorize-io/hindsight-coding-agents | 0.9.1 | npm、镜像 |
| dsh-guizang-design | 0.1.4 | 镜像、star |
| @anionex/dsh-vision-toolkit | 0.1.54 | 文章 3 篇 |
| @openviking/dsh-memory-plugin | 1.0.1 | 文章 2 篇 |
| dsh-m | 0.12.29 | 镜像第 3，单一来源，留作对照 |

## 局限

- 目录只收录有公开仓库的插件；目录外的包 (token-diet、deep-view、qqbot) 看不到 star 与文章。
- star 可以刷：dsh-our-free-model (9.4 万)、dsh-purge (1.5 万) 没有 npm 包、镜像下载很少，这次没收。
- 文章之间互相抄、有推广成分，名字与仓库也常对不上 (dsh-market 有文章指向 2BingLing/dsh-market)；只按能对上仓库的计数。
- 只有一个快照，没有看趋势。
