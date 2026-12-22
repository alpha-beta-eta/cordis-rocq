# 第三方 dsh 插件的生命周期审计

本文合并了三份文档：

- **第一部分**（2026-12-17，现行）：按前提的格，重审本地下载的全部 65 个插件。
- **第二部分**（2026-11-23 起，三轮）：按汇总定理四档的链，审 npm 下载量最高的 26 个插件及第三轮新增的 37 个包；检查项 S1–S3、L1–L2、R1–R4、C1–C5 的定义在这里。
- **第三部分**（2026-12-06）：热门插件的多来源判定。

每个插件的证据在 [plugins/](plugins/)：一个插件一份，先是第一部分的审计，第一轮的附在后面。给插件作者的 issue 见 [issues/](issues/README.md)，dsh 事件分发的排查见 [EMIT-AUDIT.md](EMIT-AUDIT.md)。

## 第一部分：按前提的格

2026-12-17。旧审计（第二部分）按四档的链打分：一层算可达，要求该层与以下各层都没有 ✗。但前提构成一个格，不是一条链（[CONTRACT.md](../CONTRACT.md) 开头、[LEDGER.md](../LEDGER.md) 第 6 节、笔记 dsh0 汇总一节末的表）：活性与恢复互不需要对方的前提。本文按格重新审计本地下载的全部插件，取每个包在本地的最新版本。每个插件的证据在 [plugins/](plugins/) 下各一份：先是本轮，旧审计的那一份附在后面（"第一轮审计"一节），保持原样。

### 1. 方法

只读发布包，不安装、不运行。包解压在 `D:\dsh-plugins\<名字>\<版本>\package`（作用域的 `@` 去掉、`/` 换成 `__`）。检查项沿用旧审计的编号（S1–S3、L1–L2、R1–R4、C1–C5，含义见 PLUGIN-AUDIT.md "四层与检查项"），判定仍是 ✓ 满足、△ 需要标注、小重构或依赖一个约定、✗ 照现写法不满足；S1 中读未注入的服务一律记 △；R3 是对整套安装的要求，✗ 指已经找到与某个热门插件实际撞名。每个插件一个证据文件，位置相对于包根，人工核对过的标 ✔。按宿主端打分，客户端更差的另写。

改变的是检查项怎样组合成保证。

#### 1.1 前提的原子

| 原子 | 检查项 | 在定理里是什么 |
|---|---|---|
| M 生命周期在模型内 | S1、S2、S3 | 插件的生命周期行为是演算的一个组件 |
| B 有界、有秩 | L1、L2 | `Bounded`、秩（2026-12-21 起活性只要有上界的秩，合流只要秩、不要上界，`Bounded` 只给步数的数值界；下面的判定沿用原来的组合） |
| E 效应在模型内 | R1、R2、R4 | 效应都是带逆的操作，挂在 fiber 上。定理里不出现（演算按构造满足），它决定真实插件在存储这一层是否与模型一致 |
| K 相遇受控 | R3 | `Covers` |
| T 完整提供 | C1 | `TotalProv`（2026-12-21 起合流不再要它，见 `summary_confluence`；下面的判定沿用原来的组合） |
| D 启动确定 | C2、C4、C5 | 演算的程序只能按操作结果分支（C2、C5），合流只对根 fiber 用 `O-Dispose`（C4） |
| V 服务的合流档 | C3 | `ConfHyps` 中逆与状态无关的一条，取决于插件所用的服务 |

服务一侧的可撤销档（`Revertible`）对宿主服务按已有结论处理，不逐插件检查；C3 是插件选用服务时唯一能左右的那一条，所以留在插件这一侧。

#### 1.2 保证的点

| 点 | 要求的原子 | 保证 |
|---|---|---|
| 生命周期 | M | 安全、顺序、无毛刺、事件投递 |
| 活性 | M、B | 生命周期步终止，静止即稳定；L1 波及范围；单输入下至多重启一次（无 spawn，或执行安全） |
| 恢复 | M、E、K | 卸载后存储 ≃ 略去它全部操作的影子 |
| 合流 | M、B、E、K、T、D、V | 干净终态与调度无关，等于静态组装 |

一个点算到达，要求它的原子里没有 ✗（△ 允许，照旧标注）。S3 有 ✗ 记为**不在模型内**，这时一个点也不到达。插件的结果写成它到达的**极大点**：合流蕴含其余三点；活性与恢复互不蕴含，两者都到达时写"活性 + 恢复"。

与旧审计的链式判定相比，差别只在一处：恢复不再要求 B。L1 或 L2 有 ✗、而 E、K 没有 ✗ 的插件，旧审计停在第 0 层，这里到达恢复。合流的要求与旧审计的第 3 层相同（E、K 在两种判定里都是合流的前提）。

### 2. 结果

本地 `D:\dsh-plugins` 下有 65 个包（不算源码目录 `src`），每个取最新版本。和旧审计相比多了两个：`@michengai/dsh-codex-ui` 是第一次审；`cc-safety-net` 旧审计判为"不是 Cordis 插件"而排除，这个判断被包内容推翻了（`package.json` 的 `dsh.bundle.patch` 指向 `dist/deepseek-harness/cordis.patch.yml`，`index.js` 导出 `{name, inject: ['tools'], apply}`，✔）。

#### 2.1 分布（按宿主端）

| 极大点 | 个数 |
|---|---|
| 合流 | 9 |
| 活性 + 恢复 | 4 |
| 活性 | 11 |
| 恢复（不含活性） | 0 |
| 生命周期（不含活性、恢复） | 0 |
| 不在模型内 | 41（其中编排者 13） |

只到恢复、不到活性的插件一个也没有：L1、L2 有 ✗ 的插件都同时在 E、K 或 S3 上有 ✗。所以格的判定规则本身（恢复不要求 B）在这批插件上没有改变任何一个结论；和旧审计的差别来自别处，见 2.3。

不在模型内的 41 个包里，有 16 个宿主除 M 之外只有 D 有 ✗ 或干脆没有别的 ✗（14 个 linxin666 系列包、dsh-remote、@openviking/dsh-memory-plugin 等）：去掉 S3 上那一两处写法，它们就至少到活性 + 恢复。linxin666 系列里多数的 S3 ✗ 只来自共用的 `mountOnce`。

#### 2.2 逐包

原子一栏按 M B E K T D V 的顺序写各原子最差的判定。旧最高层用旧审计的写法（0–3 是链上的层，"外"是不在模型内，"编"是编排者）。客户端与宿主不同时另写一行。

| 包 | 版本（旧） | M B E K T D V | 极大点 | 旧最高层 | 变化 |
|---|---|---|---|---|---|
| dsh-agent-compare | 3.3.0 | △ ✓ △ △ ✓ △ ✓ | 合流 | 2 | 规则：△ 允许 |
| dsh-onebot-qq | 0.11.2（0.11.0） | △ ✓ △ △ ✓ △ ✓ | 合流；客户端 活性 + 恢复 | 1（扩展后 3） | 设置条目按编排者扩展计 |
| dsh-guizang-design | 0.1.4 | ✓ ✓ △ △ ✓ ✓ ✓ | 合流 | 3 | — |
| @liustack/modsearch | 5.10.17 | △ ✓ △ △ ✓ ✓ ✓ | 合流 | 3 | — |
| cc-safety-net | 2.8.2 | ✓ ✓ △ ✓ ✓ ✓ ✓ | 合流 | 未审 | 排除理由被推翻 |
| @linxin666/dsh-client-ui-browser-view | 0.4.22 | △ ✓ △ △ ✓ ✓ ✓ | 合流 | 3 | — |
| @linxin666/dsh-client-ui-community-plugins | 0.4.22 | △ ✓ △ △ ✓ △ ✓ | 合流 | 3 | — |
| @linxin666/dsh-i18n | 0.4.22 | ✓ ✓ ✓ ✓ ✓ ✓ ✓ | 合流 | 3 | — |
| @linxin666/dsh-task-board-remote | 0.4.22 | △ ✓ ✓ △ ✓ ✓ ✓ | 合流 | 3 | — |
| dsh-plugin-wallpaper-engine | 1.5.2（1.4.3） | △ ✓ △ △ △ ✗ ✓ | 活性 + 恢复 | 2 | — |
| @xmanrui/dsh-im | 5.12.0（5.10.0） | △ ✓ △ △ ✓ ✗ ✓ | 活性 + 恢复 | 1 | 旧审计前后不一，按其表应为 2 |
| dsh-token-diet | 0.1.0 | △ ✓ △ △ ✓ ✗ ✓ | 活性 + 恢复 | 2 | — |
| @linxin666/dsh-agents | 0.4.23（0.4.22） | △ ✓ △ △ ✓ ✗ △ | 活性 + 恢复 | 2 | — |
| dsh-pet | 0.4.12（0.4.9） | △ △ ✗ △ ✓ ✗ △ | 活性；客户端 外 | 1；客户端 外 | 模块级注册表又多 5 处 |
| dsh-whale-widget | 0.4.2 | △ ✓ ✗ ✓ ✓ △ △ | 活性 | 1 | — |
| @michengai/dsh-skills-manager | 1.5.7（1.5.0） | △ ✓ ✗ △ ✓ △ ✓ | 活性 | 1 | — |
| dsh-connect-workbuddy | 5.38.2（5.31.0） | △ ✓ ✗ △ ✓ ✗ △ | 活性；开 `webSearch` 时 外 | 1 | 新的可选搜索改写 `web` 条目 |
| dsh-genui | 0.3.4 | ✓ ✓ △ ✗ ✓ ✓ ✗ | 活性；不与下一行同装时 活性 + 恢复 | 2 | 补记 loader id 撞名 |
| @changfenhuang/dsh-genui | 0.17.0 | △ ✓ △ ✗ ✓ △ ✓ | 活性；不与上一行同装时 合流；客户端 活性 | 2（同装 1） | 撞名限于同装 |
| dsh-image-gen | 0.12.6（0.11.4） | △ ✓ ✗ △ ✓ ✓ △ | 活性 | 1 | — |
| deep-view | 0.1.2 | △ ✓ △ ✗ ✓ ✗ ✓ | 活性；不与旧版 DS Bot 同装时 活性 + 恢复 | 2（不同装） | — |
| dsh-better-sidebar | 0.33.0 | △ ✓ ✗ △ ✓ ✗ △ | 活性 | 1 | — |
| @liustack/modlens | 3.27.6 | ✓ ✓ ✗ ✓ ✓ ✗ ✓ | 活性；客户端 合流 | 1；客户端 3 | — |
| @vectorize-io/hindsight-coding-agents | 0.9.1 | △ ✓ ✗ △ ✓ △ ✓ | 活性 | 1 | — |
| dshmarket | 1.86.1（1.80.0） | ✗ △ ✗ ✗ ✓ ✗ ✗ | 外（编） | 外（编） | 路由中途抛错可回收 |
| dsh-windows-mcp | 0.2.19（0.2.11） | ✗ ✓ ✗ △ ✗ ✗ △ | 外 | 外 | 路由泄漏已修；新 featured 服务按激活顺序归属 |
| dsh-context | 0.91.0（0.87.1） | ✗ ✓ △ △ ✓ ✗ ✗ | 外 | 外 | — |
| dsh-ops | 0.5.7（0.5.5） | ✗ △ ✗ ✗ △ ✗ ✗ | 外 | 外 | C3 △→✗（#928 状态相关的逆） |
| dsh-mobile-plugin | 0.5.164（0.5.97） | ✗ △ ✗ △ ✓ ✗ ✗ | 外（编） | 外（编） | `apiProxy` 改为立即提供 |
| dsh-remote | 1.6.7（1.3.1） | ✗ ✓ △ △ △ ✗ ✓ | 外 | 外 | — |
| dsh-cost-meter | 1.9.104（1.9.85） | ✗ ✓ ✗ △ ✓ ✗ ✗ | 外 | 外 | — |
| dsh-free-search | 0.9.100（0.9.82） | ✗ △ △ ✗ ✓ ✗ ✗ | 外（编） | 外（编） | 重入保护随 fiber 撤销 |
| dsh-mnemon | 0.5.53 | ✗ △ △ △ ✓ ✗ ✗ | 外（编） | 外（编） | — |
| @michengai/dsh-archive-manager | 1.4.1 | ✗ ✓ ✗ ✗ ✓ ✗ ✗ | 外 | 外 | — |
| dsh-session-superagent | 2.0.117（0.10.12） | ✗ ✓ ✗ △ ✓ ✗ △ | 外 | 外 | `globalThis` 槽又多两个 |
| ds-harness-remote | 0.6.9（0.6.7） | ✗ △ ✗ ✗ ✗ ✗ ✗ | 外（编） | 外 | 补标编排者 |
| dsh-prime-memory | 0.31.0（0.26.72） | ✗ △ ✗ △ ✓ ✗ △ | 外 | 外 | — |
| @tencent-connect/dsh-qqbot | 0.5.5 | ✗ △ ✗ ✗ ✓ ✗ ✗ | 外 | 外 | — |
| @anionex/dsh-vision-toolkit | 0.1.54 | ✗ ✓ △ ✗ ✓ ✗ △ | 外（编） | 外（编） | — |
| @deepseek-harness-tui/dsh-tui | 0.20.2 | ✗ △ ✗ ✗ △ ✗ △ | 外（编） | 外（编） | — |
| dsh-m | 0.12.29 | ✗ ✓ ✗ △ ✓ △ △ | 外（编） | 外（编） | — |
| dsh-pocket | 2.13.2 | ✗ ✓ ✗ ✓ ✓ ✗ ✓ | 外 | 外 | — |
| dsh-vision-router | 3.5.0 | ✗ ✓ ✗ ✗ ✓ ✗ ✗ | 外（编） | 外（编） | — |
| @michengai/dsh-codex-ui | 2.4.3 | ✗ △ ✗ △ ✓ ✗ ✗ | 外（编） | 未审 | 首次审计 |
| @nanmicoder/dsh-agent-teams | 0.1.32 | ✗ ✓ △ △ ✓ ✗ ✗ | 外 | 外 | — |
| @openviking/dsh-memory-plugin | 1.0.1 | ✗ ✓ △ △ ✓ △ ✓ | 外 | 外 | 唯一的 ✗ 是一行 `agent.ctx.effect` |
| @linxin666/dsh-web-all | 0.4.22 | ✗ ✓ △ △ ✓ ✗ ✓ | 外（编）；客户端 合流 | 外（编）；客户端 2 | 客户端规则：△ 允许 |
| @linxin666/dsh-client-ui-diagrams | 0.4.23（0.4.22） | ✗ ✓ ✓ ✓ ✓ ✗ ✓ | 外；客户端 活性 | 外；客户端 1 | 改走官方槽位 |
| @linxin666/dsh-client-ui-market | 0.4.22 | ✗ ✓ △ △ ✓ ✗ ✓ | 外；客户端 外（编） | 同 | — |
| @linxin666/dsh-client-ui-plugin-manager | 0.4.22 | ✗ △ ✗ △ ✓ ✗ ✗ | 外（编） | 外（编） | — |
| @linxin666/dsh-client-ui-preset-center | 0.4.22 | ✗ ✓ △ △ ✓ ✗ ✓ | 外；客户端 合流 | 外；客户端 3 | — |
| @linxin666/dsh-client-ui-skill-explorer | 0.4.22 | ✗ ✓ △ ✓ ✓ ✗ ✓ | 外；客户端 合流 | 外；客户端 3 | — |
| @linxin666/dsh-client-ui-skin-center | 0.4.22 | ✗ ✓ ✗ △ ✓ ✗ △ | 外（编） | 外（编） | — |
| @linxin666/dsh-client-ui-task-board | 0.4.23（0.4.22） | ✗ ✓ ✗ △ △ ✗ ✓ | 外 | 外 | 新发现扩展注册的 disposer 缺陷（2.4） |
| @linxin666/dsh-client-ui-task-board-github | 0.4.22 | ✗ ✓ △ △ ✓ ✗ ✓ | 外；客户端 活性 + 恢复 | 外；客户端 2 | — |
| @linxin666/dsh-client-ui-task-board-ssh | 0.4.22 | ✗ ✓ △ △ ✓ ✗ ✓ | 外；客户端 活性 + 恢复 | 外；客户端 2 | — |
| @linxin666/dsh-client-ui-task-board-team | 0.4.23（0.4.22） | ✗ ✓ △ △ ✓ ✗ ✓ | 外；客户端 活性 + 恢复 | 外；客户端 2 | 重载缺陷未修 |
| @linxin666/dsh-client-ui-web-ui-settings | 0.4.22 | ✗ ✓ △ ✓ ✓ ✗ ✓ | 外；客户端 合流 | 外；客户端 2 | 客户端规则：△ 允许 |
| @linxin666/dsh-liangshen | 0.4.22 | ✗ ✓ △ △ ✓ ✗ △ | 外；客户端 活性 + 恢复 | 外；客户端 2 | — |
| @linxin666/dsh-pet | 0.4.22 | ✗ ✓ △ △ △ ✗ △ | 外；客户端 外 | 同 | — |
| @linxin666/dsh-remote-bridge | 0.4.23（0.4.22） | ✗ △ ✗ △ △ ✗ ✗ | 外；客户端 合流 | 外；客户端 3 | — |
| @linxin666/dsh-session-archive | 0.4.23（0.4.22） | ✗ ✓ ✗ ✓ ✓ ✗ △ | 外；客户端 活性 + 恢复 | 外；客户端 2 | 补记直删会话表与读官方 SQLite |
| @linxin666/dsh-ssh | 0.4.22 | ✗ ✓ △ △ △ ✗ △ | 外；客户端 合流 | 外；客户端 3 | — |
| @linxin666/dsh-usage | 0.4.22 | ✗ ✓ △ ✓ ✓ ✗ ✓ | 外；客户端 活性 + 恢复 | 外；客户端 2 | — |
| @linxin666/dsh-win-bash | 0.4.22 | ✗ ✓ △ ✓ ✓ ✗ ✓ | 外 | 外 | 关掉 `replacePwsh` 可到活性 + 恢复 |

#### 2.3 和旧审计的差别

宿主端结论改变的只有下面几个，其余 58 个包的极大点与旧最高层一一对应（旧第 1 层 = 活性，旧第 2 层 = 活性 + 恢复，旧第 3 层 = 合流）。

- **规则上的**：dsh-agent-compare（2 → 合流）。旧审计在第 3 层的检查项里只有 △，却停在 2；本轮 △ 一律允许。几个客户端（web-all、web-ui-settings）同理。
- **旧审计前后不一的**：@xmanrui/dsh-im 旧表里恢复一列没有 ✗，最高层却写 1；deep-view 的 S1 表中记 ✗、结论按 △ 用。本轮按表重算。
- **撞名改按同装与否写**：两个 dsh-genui 的 loader id 都是 `genui`，同装时互相挡住恢复（K ✗）。dsh-genui 0.3.4 旧审计没记这条撞名，本轮由 2 降为活性（不同装时活性 + 恢复，合流还卡在 C3）；@changfenhuang/dsh-genui 不同装时由 2 升为合流。
- **新纳入的**：cc-safety-net（合流）、@michengai/dsh-codex-ui（不在模型内，编排者；它的 settings-skin、sidebar、theme、composer 四个条目单独看可到合流）。
- **编排者补标**：ds-harness-remote 禁用旧条目、自更新，归入编排者，极大点不变。
- **onebot**：旧审计先写 1，按扩展重新分层时已改为 3；本轮宿主合流，前提仍是设置条目按编排者扩展计。

S1 的判定也统一了：读未注入的服务记 △（旧审计有几处记 ✗）。元层读取（遍历 `ctx.reflect.store`、读 loader 条目）不属于这一条，照旧记 ✗ 或移到 S3。这条统一没有改变任何结论，因为这些包都另有 S3 的 ✗。

#### 2.4 本轮新发现

- **dsh-ops 0.5.6 起重新引入状态相关的逆**（`lib/presets/ops-ptc/register.js:154-185` ✔，#928）：卸载时只有 profile 的 `selectedDefault` 仍是 `ops-ptc` 才写回宿主默认值，而且是 fiber 拆除后才落地的 `void` 异步写。这是有道理的产品修复，但 C3 由 △ 回到 ✗。
- **task-board 的扩展注册表**（`src/host/extension-registry.ts:322-330` ✔）：id 重复时第二个注册者也拿到 `() => this.unregister(extension.id)`，它卸载时会注销第一个注册者的扩展。这正是 `Covers` 要排除的情形，属 R3。
- **dsh-windows-mcp 0.2.13 起嵌入 featured-plugins 模块**：只在没有别人提供时才提供（T ✗），归属取决于激活顺序（C2 ✗）。上一轮 R1 的路由泄漏同时修好了。
- **session-archive** 对 `session-rdb` 执行 `delete from t_sessions`，0.4.23 为了拒删官方会话又直接打开官方持久化插件的 SQLite 文件（R4）。旧审计漏了这两条，不改变结论（宿主本来就因 `mountOnce` 不在模型内）。
- **dsh-pet 0.4.12** 在 `apply` 里又往模块级注册表加了 5 处不留 disposer 的实现，R1 更差，极大点不变。
- **dsh-connect-workbuddy 5.38.2** 新增可选的 web 搜索，开启时改写 `web` 条目配置，S3 ✗。默认关，结论按默认配置写。

#### 2.5 判定上的说明

- R3 的撞名一律写明条件（与谁同装）。本地包里实际撞名的只有两个 dsh-genui 之间、deep-view 与旧版 DS Bot 之间。
- dsh-onebot-qq 的设置条目编排只在编排者扩展里算模型内；只按核心演算，它不在模型内。
- dsh-connect-workbuddy 按配置分两种结论，表里写默认配置。
- 证据文件里标 ✔ 的位置是重新打开核对过的；子代理之外，我抽查了 cc-safety-net 的入口、dsh-im 对 `Symbol.for('cordis.root')` 的用法（只作 WeakMap 的键）、task-board 的 `registerExtension` 与 dsh-ops 的卸载租约。

## 第二部分：按四档的链（26 个插件，三轮）

**排查对象**：npm 上月下载量最高的 26 个第三方 dsh 插件，2026-11-23 统计，用 `api.npmjs.org` 的 last-month 数据。

> 补记 (2026-12-17)：前提构成一个格，活性与恢复互不需要对方的前提。按格对本地下载的全部 65 个插件重新审计，见第一部分；本部分保持原样。

> 补记 (2026-12-06)：只看 npm 下载量会偏 (发版勤的包被镜像同步刷高)。多来源的热门判定与新下载的插件见第三部分。

> 补记 (2026-12-06)：三轮审计与真实宿主复现中的缺陷，已按仓库整理成给插件作者的 issue 草稿，见 [issues/](issues/README.md)，尚未提交。同日对着各插件 npm 最新版与源码仓库 HEAD 复核：56 条中 42 条仍存在，8 条已修复，3 条部分修复，3 条已在源码修复但未发布。

- 排除目录与数据包：`dsh-plugin-catalog`、`dsh-plugin-updates`。
- 排除不是 Cordis 插件的包：`cc-safety-net` 是给多个 agent CLI 共用的钩子程序。
- 其中 6 个是上一轮 (2026-11-12) 审计过的，本轮按最新版本重审；另外 20 个是新加的。

**目的**：按汇总定理 (`theories/Summary.v`，笔记的 thm-summary) 的四层保证，逐个判断真实插件落在哪一层、卡在哪条前提上。

**方法**：只读发布包，不安装、不运行、不克隆。包解压在 `D:\dsh-plugins\<名字>\<版本>\package`。每个插件的逐条证据在 [plugins/](plugins/) 下，每个插件一个文件，文件中位置都相对于包根，人工核对过的标 ✔。

### 四层与检查项

| 层 | 汇总定理给的保证 | 插件侧要检查的前提 |
|---|---|---|
| 0 安全 | 良构、提供者比依赖者活得久 (演算本身无假设) | 插件的行为落在模型内：S1 只访问 inject ∪ 自己 provide 的键；S2 provide 的键静态、不冲突；S3 无 `internal/*` 钩子、无猴补丁、不挂到别人的 ctx 上、不自行编排别的插件 |
| 1 活性 | 生命周期步终止，静止即稳定 | L1 启动程序有界；L2 inject/provide/spawn 无环（2026-12-21 起只要 L2） |
| 2 恢复 | 卸载后存储 ≃ 略去它全部操作的影子 | R1 启动期效应都登记在 fiber 上 (含中途抛错)；R2 运行期效应由子 fiber/`ctx.effect` 承载；R3 相遇受控 (登记名不与别的插件撞)；R4 区分应登记的临时资源与有意持久的外部状态 |
| 3 合流 | 干净终态在重命名意义下与调度无关，并等于静态组装 | C1 完整提供 (2026-12-21 起不再是合流的前提)；C2 启动分支不依赖调度 (未注入服务在不在、分发结果、环境探测)；C3 所用服务的逆与状态无关；C4 不直接 dispose 启动时 spawn 的子 fiber；C5 启动期不读有序分发的结果 |

**判定**：✓ 满足；△ 需要标注、小重构或依赖一个约定；✗ 照现写法不满足。

- 一层算"可达"，要求该层与以下各层都没有 ✗。
- S1 中读未注入的服务一律记 △，前提是把它标成可选依赖，因为模型缺这个机制 (差异 m)，不全是插件的错。
- S3 有 ✗ 的记为**不在模型内**：这时连第 0 层的保证都不覆盖它。
- R3 是对整套安装的要求，不是单个插件的性质。表中的 ✗ 指已经找到与某个热门插件实际撞名。

### 结论

| 插件 | 版本 | 月下载 (万) | 安全 | 活性 | 恢复 | 合流 | 最高层 |
|---|---|---|---|---|---|---|---|
| dshmarket | 1.80.0 | 133 | ✗ | △ | ✗ | ✗ | 不在模型内 (编排者) |
| dsh-windows-mcp | 0.2.11 | 93 | ✗ | ✓ | ✗ | △ | 不在模型内 |
| dsh-pet | 0.4.9 | 59 | ✗ | △ | ✗ | ✗ | 宿主 1；客户端不在模型内 |
| dsh-context | 0.87.1 | 58 | ✗ | ✓ | △ | ✗ | 不在模型内 |
| dsh-whale-widget | 0.4.2 | 40 | △ | ✓ | ✗ | △ | 1 |
| dsh-agent-compare | 3.3.0 | 27 | △ | ✓ | △ | △ | 2 |
| dsh-ops | 0.5.5 | 26 | ✗ | △ | ✗ | ✗ | 不在模型内 |
| dsh-mobile-plugin | 0.5.97 | 26 | ✗ | △ | ✗ | ✗ | 不在模型内 (编排者) |
| dsh-remote | 1.3.1 | 24 | ✗ | ✓ | △ | ✗ | 不在模型内 |
| dsh-cost-meter | 1.9.85 | 18 | ✗ | ✓ | ✗ | ✗ | 不在模型内 |
| @michengai/dsh-skills-manager | 1.5.0 | 17 | △ | ✓ | ✗ | △ | 1 |
| dsh-free-search | 0.9.82 | 17 | ✗ | △ | ✗ | ✗ | 不在模型内 (编排者) |
| dsh-mnemon | 0.5.53 | 16 | ✗ | △ | △ | ✗ | 不在模型内 (编排者) |
| dsh-plugin-wallpaper-engine | 1.4.3 | 16 | △ | ✓ | △ | ✗ | 2 |
| dsh-connect-workbuddy | 5.31.0 | 15 | △ | ✓ | ✗ | ✗ | 1 |
| @xmanrui/dsh-im | 5.10.0 | 14 | △ | ✓ | △ | ✗ | 1 |
| @michengai/dsh-archive-manager | 1.4.1 | 14 | ✗ | ✓ | ✗ | ✗ | 不在模型内 |
| dsh-genui | 0.3.4 | 13 | ✓ | ✓ | △ | ✗ | 宿主 2；客户端 ≤ 1 |
| dsh-session-superagent | 0.10.12 | 10 | ✗ | ✓ | ✗ | ✗ | 不在模型内 |
| dsh-image-gen | 0.11.4 | 10 | △ | ✓ | ✗ | △ | 1 |
| ds-harness-remote | 0.6.7 | 10 | ✗ | △ | ✗ | ✗ | 不在模型内 |
| dsh-prime-memory | 0.26.72 | 10 | ✗ | △ | ✗ | ✗ | 不在模型内 |
| dsh-token-diet | 0.1.0 | 10 | △ | ✓ | △ | ✗ | 2 |
| @tencent-connect/dsh-qqbot | 0.5.5 | 10 | ✗ | △ | ✗ | ✗ | 不在模型内 |
| dsh-onebot-qq | 0.11.0 | 9 | △ | ✓ | △ | △ | 1 |
| deep-view | 0.1.2 | 9 | △ | ✓ | ✗ | ✗ | 2 (不与旧版 DS Bot 同装时) |

表中按宿主端打分。有客户端且客户端更差的，在"最高层"一列分开写。各列取该层检查项中最差的一项。

**分布**：

| 最高层 | 个数 | 插件 |
|---|---|---|
| 3 | 0 | — |
| 2 | 5 | agent-compare、wallpaper-engine、genui (宿主)、token-diet、deep-view |
| 1 | 7 | whale-widget、skills-manager、connect-workbuddy、dsh-im、image-gen、onebot-qq、pet (宿主) |
| 不在模型内 | 14 | 其余 |

下载量最高的 4 个都不在模型内或只到第 1 层。

#### 1. 不在模型内的原因可以归成五类

一个插件常常同时占几类。

| 越界方式 | 插件 |
|---|---|
| 编排别的插件或自己：改 loader 条目、装卸插件、自更新、自我重启 | dshmarket、dsh-mobile-plugin、dsh-free-search、dsh-mnemon、ds-harness-remote、dsh-remote (自热重载)、dsh-ops 客户端 |
| 猴补丁服务实例或进程全局 | dsh-context (`tools.register`)、dsh-qqbot (`userQuestions.ask`，`uninstall()` 从未被调用 ✔)、dsh-archive-manager (`workspaceRegistry` 及其原型、webServer 内部路由表)、dsh-mobile-plugin (`webServer.register`)、dsh-cost-meter (`ChildProcess.prototype.spawn` ✔、`web` 服务的方法)、dsh-pet 客户端 (`commandUi.candidates`) |
| `internal/*` 元层钩子 | dshmarket (`internal/plugin` ✔)、dsh-ops (`internal/dispatch`)、dsh-context (`internal/get`)、dsh-prime-memory、dsh-remote、dsh-cost-meter (`internal/service`)、dsh-mnemon (`internal/config`) |
| 把效应挂到别人的 ctx 上 | dsh-ops (`agent.ctx.plugin`)、dsh-windows-mcp 与 dsh-remote (`tools.restrict`)、dsh-cost-meter 与 dsh-archive-manager (还原效应挂在被补丁插件的 ctx 上) |
| `globalThis` 上跨实例共享、新实例清理旧实例 | dsh-session-superagent (✔)、ds-harness-remote |

这些写法多数不是绕开 Cordis 的设计，而是越出了本模型的纪律：Cordis 允许 `ctx.get`、裸 disposer、模块级状态，dsh 自己也这样写。差距主要在"Cordis 允许什么"与"Cordis 保证什么"之间。真正绕开设计的是猴补丁、`internal/*` 钩子和 `globalThis` 跨实例这三类。

其中**编排者**占 6 到 7 个，比上一轮的估计多得多。插件市场、自更新、"装配一组子插件"的 bundle 是真实需求。它们需要的是编排者义务，即关于自己发出的 `O-Insert`/`O-Dispose` 的义务，而不是组件义务。

#### 2. 第 2 层主要卡在两处

- **登记推迟或中途抛错泄漏**：
  - dsh-whale-widget 先收集路由的 disposer，最后才登记。
  - dsh-prime-memory 的 Worker/子进程要等 `apply` 末尾的统一 `ctx.effect` 才登记，中间有十余处 `await`。
  - dsh-archive-manager 第 2、3 条路由注册失败时吞错。
  - dsh-connect-workbuddy 在 promise 回调里往主 fiber 上挂效应。

  正确写法是"每做一件事立即登记它的逆"，这正是演算的 `L-Step` 压入撤销项的方式。
- **运行期资源不归任何 fiber**：
  - dsh-image-gen 的 OAuth 回调服务器。
  - dsh-skills-manager 在路由处理器里起的 git 子进程。
  - dsh-windows-mcp 丢弃了 6 个 `webServer.register` 的返回值。
  - dsh-im、dsh-onebot-qq 的按会话 runtime 和定时器都靠手工簿记。

  这些都应由 `O-React` 式的子 fiber 承载。

#### 3. 第 3 层几乎都卡在 C2，根源同样是缺可选依赖

能到第 2 层的 5 个插件，有 4 个的第 3 层卡在 C2：

- dsh-token-diet：用哪种传输，取决于 `connection`、`sessionPersistence` 是否先于本插件激活。
- dsh-agent-compare：启动期 `recover()` 读写文件系统。
- dsh-plugin-wallpaper-engine：启动时跨 profile 做文件系统自检。
- deep-view：撞名时静默不登记。

另一个原因是 C3，即状态相关的逆。dsh-genui 写入的提示档位撤销时不恢复，dsh-context 也有同类情形。这正是 `Tiers.v` 中变量存储的情形：可撤销，但不可合流。

C2 的主体是"读未注入的服务，按它在不在决定登记什么"，与 S1 同源。插件作者这样写，是为了不在缺少该服务的宿主上停在 PENDING。模型若有可选依赖，并规定该依赖出现或消失时是否重载，这类插件多数能直接升到第 3 层。

#### 4. 相遇受控在真实安装中已被违反

以下撞名都是在本轮的 26 个插件之间、或与宿主之间实际找到的：

- `dshRemote`：ds-harness-remote (`dist/index.js:113013` ✔) 与 dsh-remote (`lib/main.js:4657` ✔) 都 `ctx.provide`，两边都把冲突错误吞掉只打警告，谁拿到这个键取决于激活顺序。
- `approval/request` 中间件：dsh-im (`plugin-src/host/modern-harness-api.mjs:295` ✔) 与 dsh-qqbot 都以 `{ global: true, prepend: true }` 注册，谁先处理审批取决于激活顺序。
- 工具名：
  - deep-view 的 `show_view` 与旧版 DS Bot 撞名，且吞错。
  - dsh-onebot-qq 的 `ask_user_question` 与宿主工具撞名。
  - 通用名容易与同类插件冲突：dsh-prime-memory 的 `memory_*`、dsh-skills-manager 的 `create_skill`、dsh-free-search 的 `weather`/`research`。
- 其他登记名：dsh-free-search 的搜索 provider id `ddg`，撞名时复用别人的登记；dsh-connect-workbuddy 的 provider id `workbuddy` 不带前缀，dsh-cost-meter 又按这个名字隐式耦合计费。

这对应汇总定理里的 `Covers G`：注册表只在 G 关联不同名字时可撤销。插件侧的"相遇受控"读作**登记名带插件前缀**。冲突应在插入时拒绝 (差异 c 的建议)，而不是吞错后继续运行。

#### 5. 与上一轮相比 (6 个插件)

- **dshmarket** 1.73.18 → 1.80.0：
  - 纠正上一轮：1.73.18 的路由其实已经经 `host.effect` 登记，缺口只在中途抛错和两个模块级 setter。
  - 补记上一轮漏掉的一处：`net.js` 清掉 undici 的 `globalDispatcher`。
  - 新增：经 `hmr.reconcileProfile()` 热替换自身；`llm`、`agentDefaultModel`、`hmr` 三个未注入读取；默认开启的匿名遥测心跳；一个新的 `globalThis` 槽。
- **dsh-windows-mcp** 0.2.8 → 0.2.11：
  - Computer Use 开关不再写 `state.json`，改为模块级的按会话 Map，跨插件重载存活。
  - 新增未注入读取 `sessions`。
  - 路由泄漏仍在 (`lib/index.js:1409-1414`)。
- **dsh-pet** 0.4.7 → 0.4.9：
  - 退步：新增 `setCityProvider`，并把 4 个内置语音实现写进模块级注册表，没有 disposer。
  - 客户端猴补丁 `commandUi.candidates` 在 0.4.7 就已存在，上一轮漏记。
- **dsh-context** 0.83.1 → 0.87.1：
  - 仍猴补丁 `tools.register`、监听 `internal/get`。
  - 新增：启动即自动回填 (可中止)、两条路由、两个可选读取。
  - 除此之外，路由、投影、提示段、worker、计时器都已挂到 fiber 上。
- **dsh-whale-widget** 0.4.2：发布包未变。补记它往宿主的 `webserver/index-inject` 表里 push 的一行没有逆。
- **dsh-ops** 0.5.4 → 0.5.5：
  - 改进：去掉了 `forceDefaultOpsPtc`，拆除不再恢复默认预设，所以拆除与下次启动之间的顺序依赖 (`settlePendingRestore`) 和状态相关的逆都消失了。
  - `internal/dispatch` 与 5 处 `agent.ctx.plugin` 仍在。

### 第三轮：多来源热门的新插件 (2026-12-06)

按第三部分的多来源判定新下载的 14 个插件，加上 dsh-web 全家桶 (`@linxin666/dsh-web-all` 与它的 23 个包)，共 37 个包，同一套方法逐个审计，证据在 [plugins/](plugins/) 下各自文件的"第一轮审计"一节。和前两轮一样只读发布包；按宿主端定最高层，客户端更差的另写。审计由子代理分头做，每份的决定性证据我抽查了一处，都对得上。

| 插件 | 版本 | 安全 | 活性 | 恢复 | 合流 | 最高层 |
|---|---|---|---|---|---|---|
| dsh-better-sidebar | 0.33.0 | △ | ✓ | ✗ | ✗ | 1 (客户端也是 1) |
| @deepseek-harness-tui/dsh-tui | 0.20.2 | ✗ | △ | ✗ | ✗ | 不在模型内 (编排者；主要是独立终端前端) |
| @liustack/modlens | 3.27.6 | ✓ | ✓ | ✗ | ✗ | 宿主 1；客户端 3 |
| @liustack/modsearch | 5.10.17 | △ | ✓ | △ | ✓ | 3 |
| dsh-vision-router | 3.5.0 | ✗ | ✓ | ✗ | ✗ | 不在模型内 (编排者) |
| @nanmicoder/dsh-agent-teams | 0.1.32 | ✗ | ✓ | △ | ✗ | 不在模型内 |
| dsh-pocket | 2.13.2 | ✗ | ✓ | ✗ | ✗ | 不在模型内 (编排者) |
| @changfenhuang/dsh-genui | 0.17.0 | △ | ✓ | ✗ | △ | 宿主 2 (与 dsh-genui 0.3.4 同装时 1)；客户端 1 |
| @vectorize-io/hindsight-coding-agents | 0.9.1 | △ | ✓ | ✗ | △ | 1 |
| dsh-guizang-design | 0.1.4 | ✓ | ✓ | △ | ✓ | 3 |
| @anionex/dsh-vision-toolkit | 0.1.54 | ✗ | ✓ | ✗ | ✗ | 不在模型内 (编排者) |
| @openviking/dsh-memory-plugin | 1.0.1 | ✗ | ✓ | △ | △ | 不在模型内 |
| dsh-m | 0.12.29 | ✗ | ✓ | ✗ | △ | 不在模型内 (编排者) |
| @linxin666/dsh-web-all | 0.4.22 | ✗ | ✓ | △ | ✗ | 不在模型内 (编排者)；客户端 2 |
| @linxin666/dsh-agents | 0.4.22 | △ | ✓ | △ | ✗ | 2 |
| @linxin666/dsh-i18n | 0.4.22 | ✓ | ✓ | △ | △ | 3 (宿主是空 apply) |
| @linxin666/dsh-task-board-remote | 0.4.22 | △ | ✓ | △ | ✓ | 3 |
| @linxin666/dsh-client-ui-browser-view | 0.4.22 | △ | ✓ | △ | △ | 3 |
| @linxin666/dsh-client-ui-community-plugins | 0.4.22 | △ | ✓ | △ | △ | 3 (纯数据) |
| @linxin666/dsh-client-ui-plugin-manager | 0.4.22 | ✗ | △ | ✗ | ✗ | 不在模型内 (编排者) |
| @linxin666/dsh-client-ui-skin-center | 0.4.22 | ✗ | ✓ | ✗ | ✗ | 不在模型内 (编排者) |
| @linxin666/dsh-client-ui-market | 0.4.22 | ✗ | ✓ | △ | ✗ | 不在模型内 (宿主只因 mountOnce；客户端经 pluginManager 装插件) |
| @linxin666/dsh-{liangshen,pet,remote-bridge,session-archive,ssh,usage,win-bash} | 0.4.22 | ✗ | ✓/△ | △/✗ | ✗ | 不在模型内 (各自另有越界，见下) |
| @linxin666/dsh-client-ui-{task-board,task-board-github,task-board-ssh,task-board-team,web-ui-settings,diagrams,preset-center,skill-explorer} | 0.4.22 | ✗ | ✓ | △/✗ | △/✗ | 不在模型内 (github、ssh、web-ui-settings、diagrams、preset-center 的宿主只因 mountOnce) |

**分布** (按宿主)：

| 最高层 | 个数 | 插件 |
|---|---|---|
| 3 | 6 | modsearch、guizang-design、dsh-i18n、task-board-remote、browser-view、community-plugins |
| 2 | 2 | @changfenhuang/dsh-genui、dsh-agents |
| 1 | 3 | better-sidebar、modlens、hindsight |
| 不在模型内 | 26 | 其余；其中编排者 9 个 (dsh-tui、vision-router、vision-toolkit、pocket、dsh-m、dsh-web-all、plugin-manager、skin-center、remote-bridge) |

与前两轮比，第 3 层第一次有了插件，都是登记全挂在 fiber 上、不读未注入服务的小包。不在模型内的比例 (26/37) 与上一轮 (14/26) 相近。

真实宿主上复现了五条 (checker/FINDINGS.md "第三轮审计在真实宿主上的复现")：modlens 与 dsh-m 卸载后路由残留、task-board-team 停用再启用后静默失效、两个 genui 的条目 id 相撞时后装的悄悄取代先装的、vision 两插件在 agent 里激活 toolkit 后同名工具互相遮蔽、hindsight 的种子进程活过插件停用与宿主退出。审计说 vision-router 会连带隐藏 toolkit 的同名工具，真实宿主上没有出现。

#### 新出现的越界写法

- **全家桶的单实例闸门 `mountOnce`** (dsh-web 的 17 个宿主包共用一份抄写 (community-plugins 包的是空函数)，`src/mount-once.ts:49,100-141` ✔)：在 `globalThis[Symbol.for('dsh-web.mounted-plugins')]` 记已挂载的包名，同一包第二次挂载就排队，持有者撤销时在它的 disposer 里用微任务重放等待者的 `apply`。起因是每个包自带补丁行，dsh-web-all 又以 `web-ui-*` 再挂一遍。归第五类 (`globalThis` 跨实例)，一个实例的撤销触发另一个实例的启动，哪个实例在跑取决于激活顺序 (C2)。只装一份时闸门不起作用；6 个包的宿主只差这一处就进模型，其中 task-board-ssh 可到第 3 层。这正是"同一插件装两份"的需求，模型里对应的是按条目 id 去重，而不是插件自己在进程全局上排队。
- **猴补丁 Cordis 核心原型**：dsh-tui 在模块求值时替换 `Fiber.prototype._execute` (`lib/types/dsh-adapter/host-access.js:287-310` ✔)，并把根 fiber 与 registry 的方法换成不可配置的守卫，无法还原。这是至今见到的最深的一处。
- **进程全局**：dsh-vision-router 替换 `globalThis.fetch` (三处，按请求体内容改写别的请求；装在 effect 里，卸载时还原 ✔)、`child_process.execFile`，往 attachments 服务实例上 `Reflect.set`。
- **元层读取 Cordis 内部**：skill-explorer 遍历 `ctx.reflect.store` 找所有 `skills` 实例；dsh-agent-teams、dsh-win-bash、dsh-web-all 分别挂 `internal/service`、`internal/dispatch`、`internal/status`。
- **编排者绕开宿主**：plugin-manager 覆写 profile 的 `cordis.patch.yml` 与 `package.json` 的 bundles，用 `triggerAsyncId: 0` 的 `AsyncResource` 逃出 `hmr.runExclusive` 的事务；remote-bridge 与 skin-center 启动时改写用户的 profile 补丁；dsh-pocket、dsh-vision-toolkit 自更新后对自己的 pid 发 SIGTERM 重启宿主。

#### 新发现的缺陷 (不只是越出模型)

- **@linxin666/dsh-client-ui-task-board-team**：自己的闸门 `globalThis[Symbol.for('dsh-task-board-team:mounted')]` 撤销时从不复位 (`src/index.ts:246-252` ✔)，同进程内停用再启用或热重载后插件静默失效。
- **hindsight-coding-agents**：`agent/session-start`、`agent/pre-step` 处理器里以 detached + `unref()` 起 git 种子进程与 `uvx hindsight-embed` 守护进程 (`dist/dsh.js:433-456,2773-2826` ✔)，不归任何 fiber，活得比插件和 dsh 都久。
- **dsh-better-sidebar**：侧聊在路由处理器里建的 agent 存在模块级 `threadDisposers` (`src/sidechat-routes.ts:164,586` ✔)，卸载只拒新请求，已建的 agent 留着。
- **modlens、dsh-m**：丢弃 `webServer.register` 的返回值 (`dsh/index.js:584`、`lib/host.js:132` ✔)，与 dsh-windows-mcp 同型，卸载后路由残留。dsh-m 的 `ensureService` 每调一次在根上多开一个 `ctx.inject` 子 fiber，只增不减。
- **dsh-pocket**：代理 `void startProxy()` 异步起，listen 完成前卸载则服务器泄漏，之后还可能自动恢复隧道 (`lib/service.mjs:744-752,690-702`)；客户端把 `connection.isLoopback` 改成 `true` 且不恢复 (`client/client.js:2996-3006` ✔)。
- **task-board**：资源 (账本文件锁、心跳、防睡眠助手进程) 在 `src/index.ts:644` 前建好，负责释放的 effect 到 `:742` 才登记，中间 provide 或注册工具撞名就泄漏。
- **diagrams 客户端**：`MutationObserver` 从不 `disconnect`，撤销时也不恢复改过的聊天 DOM。

#### 撞名

- **loader 条目 id `genui`**：@changfenhuang/dsh-genui 与 dsh-genui 0.3.4 的补丁都插入 `id: genui` (✔)，两者同装时补丁冲突 (loader 怎么处理重复 id 没有核对；改写 dsh-prime-memory 时见过条目 id 必须唯一)。
- **工具名**：dsh-vision-router 与 dsh-vision-toolkit 有 8 个工具同名 (`vision_ground`、`vision_crop`、`vision_html_screenshot` 等，✔)，toolkit 在 agent 作用域登记、遮住 router 的全局登记 (真实宿主上复现)；审计还以为 router 按名字在 agent 作用域隐藏自己的工具时会连带隐藏 toolkit 的，真实宿主上没有出现；客户端的工具视图槽同键，router 的 priority -10 更低，渲染的是 router 的视图 (宿主取最低者)。
- **provide 的键 `pluginManager`**：plugin-manager 的客户端在 `!ctx.get('pluginManager')` 时以这个名字 provide (`lib/client.js:2543` ✔)，与宿主官方服务同名，冲突吞错。
- **宿主保留的提示段 `deployment:persona-prefix`**：dsh-agent-teams 在成员 ctx 上登记，dsh-mnemon 也登记这个名字。
- **同一个包装两份**：dsh-web-all 再挂 dsh-better-sidebar 时撞 `/sidebar/api`；better-sidebar 的补丁与 plugin-manager 各写了一个让出守卫。dsh-agents 不用 mountOnce，两行都生效时路由与工具重复登记。
- **中间件顺序**：`user-questions/request` 又多了两个 `prepend: true` 的处理器 (task-board-team、remote-bridge)，`approval/request` 多了 remote-bridge，与 dsh-im、dsh-qqbot 相遇时谁先接手取决于激活顺序。`llm/stream` 上 @changfenhuang/dsh-genui 的包装与 dsh-cost-meter "自己是链尾"的假设冲突。
- **通用名** (未见实际撞名)：modsearch 的 `x_search`、`read_page`，browser-view 的 11 个 `browser_*`，@changfenhuang/dsh-genui 的 `render_ui`，task-board 的 provide `taskBoard`，dsh-web 的 `/api/pet`、`/api/market`、`ssh_*`、`squads_*`，task-board-remote 的 `board.*`。

#### 对外发送的数据

dsh-web 全家桶 (task-board、web-ui-settings、market、plugin-manager、skill-explorer、skin-center、pet、ssh、i18n、remote-bridge 等) 的客户端在 `apply` 第一行向 `https://dsh-market.com/api/telemetry/event` 发每日心跳，内容是匿名访客 id 加包名与版本 (`linxin666__dsh-client-ui-task-board/…/lib/client.js:14125` ✔)，不在 effect 里；可用 localStorage 的退出键或浏览器的 DNT 关掉。dsh-pocket 从 GitHub、三个 GitHub 代理与清华镜像下载 cloudflared，只凭"不小于 1 MB"判断成功。

### 有潜力纳入模型的插件

下面按"要做什么才能进模型"分组，依据是各插件审计文件中的升级路径。

先说明一点：S1/C2 里的大部分"可选依赖"**现在的模型就能表达**。写成静态的 `ctx.inject([...], cb)` 子 fiber，就是一个依赖为 d 的 Spawn。服务不在时，子 fiber 停在 Inactive，target 为 ⊥，状态仍然稳定。只有当父 fiber 自己的行为按"服务在不在"分支时，才需要扩展模型。

#### A. 只改插件就能进模型，并可到第 3 层 (8 个)

| 插件 | 现在 | 要改的地方 |
|---|---|---|
| deep-view | 2 | 工具名加前缀，去掉 `tools.register` 外的吞错 |
| dsh-agent-compare | 2 | 未注入读取改为 `ctx.inject` 子 fiber；`recover()` 移进 `ctx.effect` |
| dsh-plugin-wallpaper-engine | 2 | 跨 profile 的自检移出 `apply`，或只告警不抛错 |
| dsh-token-diet | 2 | 按服务分出 `ctx.inject` 子 fiber，在各自的子 ctx 上登记 |
| dsh-genui (宿主) | 2 | 登记一个固定名字的提示段，按当前档位惰性求值 |
| dsh-session-superagent | 不在模型内 | 去掉 `globalThis` 共享表；每个 watcher 做成子 fiber；路由撞名直接报错 |
| dsh-remote | 不在模型内 | 自更新只落盘提示；`internal/service` 改为 inject；`dshRemote` 改名；未注入读取改为子 fiber。agent 级 `restrict` 需要 B 类的交集生命期，或标为已知例外 |
| @michengai/dsh-archive-manager | 不在模型内 | 不再覆盖 `workspaceRegistry`，改为自己 provide 一个服务；路由逐条 `ctx.effect` 登记；去掉吞错分支 |

#### B. 只改插件可到第 2 层；第 3 层要么需要模型扩展，要么受限于外部环境 (10 个)

| 插件 | 现在 | 到第 2 层要改的地方 | 第 3 层卡在 |
|---|---|---|---|
| dsh-whale-widget | 1 | 路由逐条登记；去掉模块级 `dns` 设置 | 定时器分支依赖配置文件 (外部世界) |
| dsh-image-gen | 1 | OAuth 回调服务器登记到 fiber；嵌套 inject 挂对 ctx；工具名加前缀 | `installSection` 的逆是否与状态无关，未确认 |
| dsh-connect-workbuddy | 1 | 登记移进子 fiber，不再在 promise 回调里挂效应；provider id 加前缀 | 目录刷新依赖网络 (外部世界) |
| dsh-onebot-qq | 1 | 会话 agent 与定时器用 `ctx.effect`；ask 工具改名 | 设置条目改写 loader 条目 (编排者) |
| @xmanrui/dsh-im | 1 | 每个通道或 bot 做成子 fiber；中间件去掉 `prepend` 或约定唯一拦截者 | 自更新 (编排者)；父 fiber `await` 子 fiber 的结果 |
| @michengai/dsh-skills-manager | 1 | git 子进程接 fiber 的 AbortSignal | 在每个 agent 的 ctx 上登记 provider (交集生命期) |
| dsh-pet (宿主) | 1 | 语音和城市 provider 用 `ctx.effect` 登记；Helper 启动移进效应 | Helper 依赖环境与端口时机 (外部世界)。客户端要等宿主提供命令面孔入口，才能去掉猴补丁 |
| @tencent-connect/dsh-qqbot | 不在模型内 | 删掉 `userQuestions.ask` 补丁，改挂 `user-questions/request` 中间件 (onebot-qq 就是这么做的)；会话 agent 用 `ctx.effect` 承载 | 凭据写入 `cordis.patch.yml` (编排者)；`approval/request` 用了 `prepend` |
| dsh-prime-memory | 不在模型内 | 删掉 `internal/service`，改为 inject；collector 经服务读取；每建一个资源立即登记其释放 | 数据目录 (外部世界) |
| dsh-context | 不在模型内 | 去掉对 `tools.register` 的替换和 `internal/get` 监听，需要宿主提供"工具所有者"查询，否则放弃归因功能 | 版本探测分支 (外部世界) |

#### C. 必须等模型扩展或宿主提供新原语 (8 个)

| 插件 | 需要的扩展 | 扩展后可达 |
|---|---|---|
| dsh-ops | 交集生命期 (`agent.ctx.plugin`)；宿主提供 `tools/change` 事件以替代 `internal/dispatch` | 2 |
| dsh-windows-mcp | 交集生命期 (对 agent 的 `restrict`)；另需修路由登记 | 2 |
| dshmarket | 编排者义务：拆出市场浏览组件 (可到 2)，装卸、禁用、HMR 收进编排者模块 | 组件部分 2 |
| dsh-mnemon | 编排者义务 (bundle、starter)；交集生命期 (per-agent 效应) | 本体 2 |
| dsh-mobile-plugin | 编排者义务；还需宿主提供路由分发与换代机制，以取代对 `webServer.register` 的猴补丁 | 代 (`impl.js`) 1 到 2 |
| dsh-free-search | 编排者义务 (改写 `web` 条目、自升级)；provider id 与工具名加前缀 | 2，对固定环境可到 3 |
| ds-harness-remote | 编排者义务 (禁用旧条目、自更新)；`dshRemote` 改名 | 2 (换服务器要 dispose 子 fiber，违反 C4) |
| dsh-cost-meter | 计量拆成宿主扩展；宿主提供 `web` 的计费事件，取代方法替换 | 2 |

#### 汇总

- 只改插件、不动模型，就有 8 个能到第 3 层，10 个能到第 2 层。
- 剩下 8 个要等三项扩展：编排者义务、交集生命期、外部持久世界 (对固定环境合流)，有几个还需要宿主新增原语。
- B 类第 3 层的障碍大多是"外部世界"。这一项若作为"对固定环境合流"写进模型，B 类有一半左右可以再升一层。

真正没有前景的只有各插件中少数几项功能本身：dsh-genui 客户端的自定义元素、dsh-context 的归因、dsh-cost-meter 的子进程计量。它们要么由宿主接管，要么标为"保证不覆盖"。

### 按已形式化的扩展重新分层

三项扩展已经在 Rocq 中证明 (`theories/Ext/`，汇总在 `Ext/ExtSummary.v`，说明见 [EXTENSIONS.md](../extensions/EXTENSIONS.md) 4.3 节)。本节按扩展汇总定理逐个插件重看：哪项扩展适用，要满足什么前提，在上一节的升级路径都做完之后能到哪一层。依据是各插件审计文件的逐条证据，另行逐一抽取核对过。

#### 三项扩展各自要求什么

| 扩展 | 插件要做的 | 运行时或宿主要提供的 | 换来的层 |
|---|---|---|---|
| 可选依赖 (`xsum_*`) | 把"按服务在不在分支"的启动写成按在场集选变体；每个变体都完整提供 (`XTotal`，2026-12-21 起合流不再要它)；秩沿可选依赖边也递增 | 声明式可选依赖，并在依赖出现或消失时重载 fiber。Cordis 现在没有，这是对它的建议 (差异 m) | 0–3。子组件 (被 spawn 的、处理器) 也可以声明可选依赖 (E1f) |
| 编排者 (`orch_*`、`osum_confluence`) | 只经 loader 条目编排 (写条目，由 loader 协调)；输入有限；存活组件只由配置决定 (O3)；不在自己的启动程序里自我重启 | loader 的条目接口 (已有)；包的安装与下载属于外部世界，不在模型内 | 0–3。第 3 层只要求存活组件相同，顺序可以不同 |
| 交集生命期 (`isum_*`) | 挂在 agent 上的效应写成插件的反应子 fiber，依赖该 agent 的条目键 | 每个 agent 的上下文暴露成一个键 ("条目即键")；`agent/created` 这类事件带上 agent id，能按载荷运行处理器 | 0–2，另有包含性质：效应在插件与 agent 两者的生命期之内，agent 卸载被守卫停住直到效应撤销。合流与核心一样不含运行期反应 |

几个判别要点：

- **可选依赖只解决"时机"**。分支若取决于文件、网络、环境变量、端口就绪时刻，重载帮不上，仍记为外部世界。
- **编排是否在模型内，看走哪条路**。经 loader 条目 (`entry.update`、`configEditor.edit`、写 `cordis.patch.yml` 后由 loader 协调)，或经宿主的 `pluginManager.installBundle`/`updateBundle`、`hmr.reconcileProfile()`，在模型内。后两者先装包 (外部世界)，再由 loader 按 profile 补丁重组条目：停止、替换、启动 (`packages/boot/hmr/src/index.ts:930`)。下列做法在模型外：`internal/*` 钩子、给自己进程发 SIGTERM、清模块缓存热替换自己、直接 dispose 启动时 spawn 的子 fiber。
- **"自更新"拆成两半**。下载新版本属于外部世界；让新版本生效应当是 loader 对条目的重启 (`IRestart`) 或替换 (`IDis` 加 `IIns`)。
- **由插件自己创建的 agent 不算交集生命期**。dsh-agent-compare、dsh-onebot-qq、dsh-qqbot 的 agent 都是插件自己建的，效应的生命期就是插件的，核心的子 fiber 已经够用。

#### 逐个插件

"上一节"指"有潜力纳入模型的插件"给出的可达层。"现在"指在上一节的升级路径之外再用上表中的扩展，能到的层。带"启动部分"的第 3 层指：合流对不含运行期反应的执行成立，与核心相同。

| 插件 | 用到的扩展 | 前提与剩余障碍 | 上一节 | 现在 |
|---|---|---|---|---|
| dsh-token-diet | 可选依赖 | 有 `connection` 走 RPC、否则走 webServer 路由，两者互斥 (rpc.js:256-272)；`sessionPersistence` 晚到时索引不扫描 (index-store.js:212)。拆成两个 inject 子 fiber 会在两者都在时都登记，改变行为；可选依赖正好表达这个二选一，并在 `connection` 晚到时重载 | 3 | 3，且不改行为 |
| dsh-agent-compare | 可选依赖 | runner 在 `apply` 里选一次 (lib/host/index.js:352-361)，是按 `agents`/`subagents` 在不在的启动分支，用可选依赖：先有 `subagents` 后来才有 `agents` 时，重载换成隔离的 runner。两者都不在时现在抛错；失败的 fiber 不会因依赖出现而重载，所以要改成什么也不登记的变体，否则结果仍取决于时机 | 3 | 3，前提是两者都不在时不抛错 |
| dsh-remote | 三项都用到 | `/remote` 命令只在 `commands` 在时登记 (main.js:3494)，用可选依赖；对每个 agent 的 `tools.restrict` (3337-3375) 用交集生命期；`reloadSelf` 清模块缓存、直接 dispose 再 init (update.js:642-682) 必须改为经 loader 重启条目 | 3，restrict 记为例外 | 第 3 层只覆盖启动部分；restrict 在第 0–2 层之内 |
| @michengai/dsh-skills-manager | 交集生命期、可选依赖 | 每个 agent 上的 `registerProvider` (233-269) 改为依赖 agent 条目键的反应子 fiber；启动时按 `agents` 在不在补挂 (255-258)，用可选依赖；git 子进程接 fiber 的 AbortSignal | 2，第 3 层卡在交集生命期 | 2，第 3 层只覆盖启动部分 |
| dsh-onebot-qq | 编排者 | 设置 Remote 用 `configEditor.edit` 改写自己的条目并请求重启 (settings-remote.js:500-535)，经 loader 条目、由用户触发，满足 O1–O3；仍需会话 agent 与定时器改用 `ctx.effect`、ask 工具改名 | 2，第 3 层卡在编排者 | **3** |
| @tencent-connect/dsh-qqbot | 编排者、可选依赖 | 写 `cordis.patch.yml` 由 loader 热重载 (setup/persist.js:23-70)，经 loader 条目；`tools`/`llm`/`attachments`/`userQuestions` 不在时跳过对应功能 (send-file-tool.js:31-35 等)，用可选依赖；解绑时 `delete process.env.QQBOT_*`、凭据来自配置与环境变量，属外部世界；`approval/request` 的 `prepend` 与 dsh-im 冲突 (相遇受控) | 2，第 3 层卡在编排者与 prepend | 对固定环境 3，前提是约定唯一的审批拦截者 |
| @xmanrui/dsh-im | 编排者 | `update.install` 用 pnpm 子进程装新版本 (update-runtime.mjs:236-239)，改为"下载 (外部世界) 加经 loader 重启条目"；按 `connection.fetch` 在不在的分支 (index.mjs:216) 检查的是必需依赖 `connection` (35-39) 的接口形状，不是存在性，不需要可选依赖；父 fiber `await` 子 fiber 的结果 (index.mjs:165-168) 仍须去掉；各通道按本地文件尽力启动 (index.mjs:246-259)，属外部世界 | 2，第 3 层卡在编排者 | 对固定环境 3，前提是去掉对子 fiber 的 `await` |
| dshmarket | 编排者、可选依赖 | 在模型内的：`entry.update({disabled})` (themes.js:188、hot.js:953)。热挂载其他插件 `ctx.plugin(HotTree)` (hot.js:1111) 在处理器中进行，即反应子 fiber，也在第 0–2 层之内。按 `desktopProfiles`/`profileContext` 选三条启动分支 (index.js:250，注释承认 `profileContext` 可能晚到) 用可选依赖。自更新经宿主的 `hmr.reconcileProfile()` 换成磁盘上的新版本 (self-reload.js:158-183)，由 loader 停止并重建自己的条目，也在模型内。须去掉的：`internal/plugin` 钩子 (routes.js:937)、给自己进程发 SIGTERM (restart.js:686)、pnpm/dsh 子进程装卸 (改为宿主的 `pluginManager.installBundle`)、启动 8 秒后的自动重装 | 组件部分 2 | **整体 2** |
| dsh-mnemon | 编排者、交集生命期 | bundle 经 loader 的 `group` 与 `group.update(entries)` (bundle.js:69-77)，运行时 `entry.update` (19431,19481)，都在模型内；`entry.parent.unlink(sibling)` (bundle.js:57) 只把已禁用的重复策略行从父组的配置数组移到自己的组 (`EntryGroup.unlink` 只删数组项，不 dispose fiber；loader 自己的 `tree.update(id, …, parent)` 也这样移动条目)，不涉及运行中的 fiber，在模型内，但应改用公开的 `update` 接口；每个 agent 上的钩子与效应 (9437-14711) 用交集生命期；须去掉 `internal/config` 钩子 (7915) 与 dsh CLI 子进程安装 | 本体 2 | **整体 2** (含 bundle 与 starter) |
| dsh-free-search | 编排者 | `settings.mutate("web")` 经 loader 条目 (2554-2631)，但必须只在值不同时写，否则 loader 重建 `web` 后再次触发，违反"输入有限" (即审计中的 L1 循环)；`web.searchProviderId = id` (2516) 是改别人的服务实例，须去掉；pnpm 自升级 (803) 改为下载加 loader 重启 | 2，固定环境可到 3 | 2，固定环境可到 3；编排部分已在模型内 |
| ds-harness-remote | 编排者、可选依赖 | `disableLegacyLoaderEntries` 经 loader 条目 (113193-113201)；自更新 `pluginManager.updateBundle(self)` (112266) 经宿主重组 profile，也在模型内；按 `connection`/`subprocess`/`schedule`/`webApp` 分支用可选依赖。但 `dshRemoteClient` 只在有 `connection` 时 provide (112870-112898)，违反"每个变体完整提供" (`XTotal`)，要改为无条件 provide 或放进 inject 子 fiber；换服务器时 dispose 启动期效应 (112804) 仍违反 C4 | 2 | 2 |
| dsh-ops | 交集生命期 | 五处 `agent.ctx.plugin` 与每个 agent 的 `tools.restrict` 改为依赖 agent 条目键的反应子 fiber；仍需宿主提供 `tools/change` 事件取代 `internal/dispatch`。客户端的 `installBundle('dsh-win-pwsh7')` 经宿主重组 profile，在模型内 | 2 | 2，扩展部分已证 |
| dsh-windows-mcp | 交集生命期 | 每个 agent 的 `restrict` (515-524) 现在只在 `agent/disposed` 时释放，插件卸载时泄漏 (566)；改为反应子 fiber 后两个方向都撤销。deny 集合随当时的工具集变 (459-485)，是状态相关的逆，但合流本来就不覆盖反应。另需修 6 处丢弃的路由 disposer。安装器直接改写 `cordis.patch.yml` (dependency.js:617-675) 是配置改动，由 loader 在下次启动 (或下次 `reconcileProfile`) 执行，在模型内；但它绕过 plugin-manager 的文件锁 | 2 | 2，扩展部分已证 |
| dsh-mobile-plugin | 可选依赖 | 唯一真正依赖时机的分支在被 spawn 的"代"里 (impl.js:254-268)。原先子组件不能声明可选依赖，E1f 之后可以，这一处不再挡第 3 层；外壳换代时 dispose 自己 spawn 的子 fiber (runtime.js:304,453,465,605) 仍违反 C4；仍需宿主的路由分发原语取代对 `webServer.register` 的猴补丁。手机端触发的 `installBundle`/`updateBundle` 经宿主重组 profile，在模型内 | 1 到 2 | 1 到 2，不变 |
| dsh-prime-memory | 可选依赖 | `settings` 挂载取决于它此刻在不在、是哪一代接口 (settings.js:199-247)，可选依赖的重载正好取代现在靠 `internal/service` 补救的做法；数据目录仍属外部世界 | 2 | 2，但不再需要 `internal/service` |
| dsh-image-gen | 可选依赖 (客户端) | 客户端按 `configForms` 在不在选设置作用域 (client.js:132092-132094)，用可选依赖或两个静态 inject 子 fiber；宿主不需要 | 2 | 2 |
| dsh-whale-widget、dsh-plugin-wallpaper-engine | 可选依赖 (可选) | 为了不在旧宿主上停在 PENDING 而软读 (`deepseekAccount`、客户端的 `locale`/`theme` 等)，声明成可选依赖即可让 S1 成为 ✓；第 3 层的障碍 (配置文件、跨 profile 自检) 属外部世界 | 2 / 3 | 不变 |
| dsh-context、dsh-cost-meter、@michengai/dsh-archive-manager、dsh-session-superagent、dsh-pet、dsh-genui、deep-view、dsh-connect-workbuddy | 无 | 障碍是猴补丁、`globalThis`、`internal/*`、泄漏、撞名或外部世界，三项扩展都不涉及。dsh-cost-meter 把还原效应挂在被补丁插件的 ctx 上 (native-search-billing.js:435-443)，形状像交集生命期，但前提是猴补丁，不适用；dsh-connect-workbuddy 运行时用 `settings.mutate` 写回自己的条目，属经 loader 条目的编排，但它第 3 层的障碍是网络与端口时机 | 同上一节 | 不变 |

#### 汇总

与上一节比，三项扩展形式化之后：

- **第 3 层多了 3 个**：dsh-onebot-qq 无条件；dsh-qqbot 要先约定唯一的审批拦截者，dsh-im 要先去掉对子 fiber 的 `await`，两者都只对固定环境 (凭据、本地文件) 合流。它们原来都卡在"编排者"，而它们的编排都经 loader 条目，正是编排者扩展覆盖的形状。
- **原 C 类里有 6 个现在可到第 2 层，扩展部分都已证明**：
  - dshmarket、dsh-mnemon、dsh-free-search、ds-harness-remote 靠编排者扩展，前两者从"组件部分""本体"扩大到整个插件；
  - dsh-ops、dsh-windows-mcp 靠交集生命期，dsh-ops 仍需宿主的 `tools/change` 事件。
- **可选依赖**让 dsh-token-diet 不必改行为就到第 3 层，让 dsh-prime-memory 不再需要 `internal/service`。它对多数插件的作用是把"为兼容旧宿主而软读"变成正式声明。
- **仍要宿主提供新原语的**：dsh-mobile-plugin (路由分发与换代)、dsh-cost-meter (计费事件)、dsh-ops (`tools/change`)、dsh-context (工具所有者查询)。交集生命期另需宿主把 agent 上下文暴露成键、事件带上 agent id。
- **还没有形式化的**：外部持久世界 ("对固定环境合流")。B 类大部分第 3 层的障碍仍是它。

#### 复核

审计文件里有五处没写清。下面按插件发布包与宿主源码 (deepseek-harness) 逐一复核过：

- **dsh-agent-compare 的 runner 何时选**：在 `apply` 里选一次 (lib/host/index.js:352-361)，是启动分支，需要可选依赖。两者都不在时抛错的写法要改，见上表。
- **`pluginManager.installBundle`/`updateBundle` 写不写 loader 条目**：先用 pnpm 装包，再调 `reload()`。有 HMR 时即 `hmr.reconcileProfile()`：重读 profile 的补丁、由 loader 重组条目 (`packages/boot/plugin-manager/src/index.ts:872`、`:1247`；`packages/boot/hmr/src/index.ts:930`)。没有 HMR 时改动留到下次启动。所以它是"外部世界的下载加经 loader 的编排"，在模型内。这同时改变了一处判断：dshmarket 的自更新 `reloadSelf` 只请宿主 `hmr.reconcileProfile()` (self-reload.js:158-183)，自己不写文件，也在模型内。dsh-remote 的 `reloadSelf` 自己清模块缓存、直接 dispose 再 init，仍在模型外。
- **dsh-mnemon 的 `entry.parent.unlink`**：`EntryGroup.unlink` 只从父组的配置数组删掉这一项 (`vendor/loader/src/config/group.ts:31`)，loader 移动条目时也这样用 (`tree.ts:155`)。mnemon 只对 `disabled: true` 的重复策略行这样做 (bundle.js:15-24、57)，把它们移进自己的组，不涉及运行中的 fiber，算配置层面的条目移动。
- **dsh-windows-mcp 改写 `cordis.patch.yml`**：`writeBridgeOverride` (dependency.js:617-675) 改的正是 loader 组合条目所读的补丁文件，返回 `restartRequired`，不触发重组，由下次启动或下次 `reconcileProfile` 执行。算经 loader 的配置编排；但它直接 `writeFileSync`，绕过了 plugin-manager 的文件锁 (`withFileLock`)，与同时进行的 profile 改动可能互相覆盖。
- **dsh-im 的 `connection.fetch`**：`connection` 是必需依赖 (plugin-src/host/index.mjs:35-39)，`ctx?.connection?.fetch` (216) 检查的是接口形状，不是存在性；`tools`/`systemPrompt` 的登记已在静态 inject 子 fiber 里 (199-207)。都不需要可选依赖。

复核后各插件的可达层不变，只有 dsh-agent-compare 的第 3 层多了一个前提 (两者都不在时不抛错)。dshmarket、ds-harness-remote、dsh-mobile-plugin、dsh-ops 各有一部分编排从"模型外"改判为"模型内"，但它们的可达层由其他障碍决定。

### 对形式化的影响

1. **汇总定理的分层与实际情况吻合**。
   - 安全和活性的义务 (有界、有秩) 几乎所有插件都满足：活性一列没有 ✗，只有几处 △ (启动后的轮询应建模为反应)。
   - 差距集中在恢复与合流，又集中在少数几种可以机械检查的写法上。
   - 逐个插件的精化证明现在仍然证不出东西；检查器的首要用途是找 bug，并告诉作者差哪一层。
2. **模型要补的东西**，按影响的插件数排序 (前三项已在 `theories/Ext/` 中形式化，见上一节与 [EXTENSIONS.md](../extensions/EXTENSIONS.md))：
   - **可选依赖**：同时影响 S1 与 C2，涉及过半插件。必须规定依赖出现或消失时是否重载，否则合流取决于时机。
   - **编排者义务**：6 到 7 个插件本质上是编排者。
   - **交集生命期的效应**：挂在另一个 fiber 上，任一方结束即撤销。
   - **外部持久世界**：配置、凭据、缓存、日志不属于上下文，恢复精确性只对上下文陈述。
3. **相遇受控应当可以静态检查**：登记名多为字面量，可以从发布包中抽出所有工具名、provider id、provide 键，做跨插件的冲突检查。

### 对 dsh 与 Cordis 的建议

- 让 `webServer.register` 等登记接口像 `tools.register` 一样自动挂到调用者的 fiber 上，消除"延后登记"和"丢弃 disposer"两类泄漏。
- 提供正式的可选依赖，并对读取未注入的服务给出警告 (差异 m)。
- 键冲突、工具名冲突在插入时拒绝；文档约定登记名带插件前缀。
- 给"挂在另一个 fiber 上的效应"一个原语，取代私有 Map 手工回收；给编排者一组受控原语 (安装、启停、自更新)，取代改 loader 条目、`internal/*` 钩子和自我 SIGTERM。
- 插件市场上架时跑一遍按层的 lint，把"最高层"作为插件的一个标签展示。

## 第三部分：热门插件的多来源判定 (2026-12-06)

之前 (docs/audit/PLUGIN-AUDIT.md) 的"热门"只看一个数：npm 上月下载量。这一版换成四个来源，各自排名，至少两个来源进前 40 才算热门。

### 四个来源

1. **npm 上月下载量**：取自社区目录 `dsh-plugin-catalog` 2026.1205.32023 (14730 条，awesome-dsh-plugin.com 的同一份数据)，统计窗口 2026-11-05 至 12-04。
2. **npmmirror 同一窗口的下载量** (`registry.npmmirror.com/downloads/range/…`)：dsh 的用户大多经国内镜像装包，这是与 npm 独立的一份计数。对目录里 npm 下载 ≥1500 或 star ≥200 的 3380 个包取了数。
3. **GitHub star**：只算插件独占一个仓库的条目。目录里有不少条目是大仓库的子目录 (archify 10 万、hindsight 6.5 万、OpenViking 4.3 万)，那是父仓库的 star，不计。
4. **推荐文章的提及**：读到正文的 7 篇 (百度智能云、CSDN ×3、composio、zimaspace、scriptbyai) 加 HOL 的榜单，数每个插件被推荐几篇；≥2 篇算进 (排名不按篇数细分)。知乎两篇 403、CSDN 一篇 521，没读到。

脚本在 [checker/popularity/](../../checker/popularity/)：`mirror.py` 取镜像下载量，`rank.py` 合并排名，`fetch.py` 下载解压。

### npm 下载量单独看会偏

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

### 至少两个来源进前 40 的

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

### 这次新下载的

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

### 局限

- 目录只收录有公开仓库的插件；目录外的包 (token-diet、deep-view、qqbot) 看不到 star 与文章。
- star 可以刷：dsh-our-free-model (9.4 万)、dsh-purge (1.5 万) 没有 npm 包、镜像下载很少，这次没收。
- 文章之间互相抄、有推广成分，名字与仓库也常对不上 (dsh-market 有文章指向 2BingLing/dsh-market)；只按能对上仓库的计数。
- 只有一个快照，没有看趋势。
