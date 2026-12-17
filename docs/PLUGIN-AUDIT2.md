# 第三方 dsh 插件的生命周期审计：按前提的格

2026-12-17。旧审计 [PLUGIN-AUDIT.md](PLUGIN-AUDIT.md) 按四档的链打分：一层算可达，要求该层与以下各层都没有 ✗。但前提构成一个格，不是一条链（[CONTRACT.md](CONTRACT.md) 开头、[LEDGER.md](LEDGER.md) 第 6 节、笔记 dsh0 汇总一节末的表）：活性与恢复互不需要对方的前提。本文按格重新审计本地下载的全部插件，取每个包在本地的最新版本。旧审计与它的证据（[plugin-audit/](plugin-audit/)）保持原样，本轮的证据在 [plugin-audit2/](plugin-audit2/) 下。

## 1. 方法

只读发布包，不安装、不运行。包解压在 `D:\dsh-plugins\<名字>\<版本>\package`（作用域的 `@` 去掉、`/` 换成 `__`）。检查项沿用旧审计的编号（S1–S3、L1–L2、R1–R4、C1–C5，含义见 PLUGIN-AUDIT.md "四层与检查项"），判定仍是 ✓ 满足、△ 需要标注、小重构或依赖一个约定、✗ 照现写法不满足；S1 中读未注入的服务一律记 △；R3 是对整套安装的要求，✗ 指已经找到与某个热门插件实际撞名。每个插件一个证据文件，位置相对于包根，人工核对过的标 ✔。按宿主端打分，客户端更差的另写。

改变的是检查项怎样组合成保证。

### 1.1 前提的原子

| 原子 | 检查项 | 在定理里是什么 |
|---|---|---|
| M 生命周期在模型内 | S1、S2、S3 | 插件的生命周期行为是演算的一个组件 |
| B 有界、有秩 | L1、L2 | `Bounded`、秩 |
| E 效应在模型内 | R1、R2、R4 | 效应都是带逆的操作，挂在 fiber 上。定理里不出现（演算按构造满足），它决定真实插件在存储这一层是否与模型一致 |
| K 相遇受控 | R3 | `Covers` |
| T 完整提供 | C1 | `TotalProv` |
| D 启动确定 | C2、C4、C5 | 演算的程序只能按操作结果分支（C2、C5），合流只对根 fiber 用 `O-Dispose`（C4） |
| V 服务的合流档 | C3 | `ConfHyps` 中逆与状态无关的一条，取决于插件所用的服务 |

服务一侧的可撤销档（`Revertible`）对宿主服务按已有结论处理，不逐插件检查；C3 是插件选用服务时唯一能左右的那一条，所以留在插件这一侧。

### 1.2 保证的点

| 点 | 要求的原子 | 保证 |
|---|---|---|
| 生命周期 | M | 安全、顺序、无毛刺、事件投递 |
| 活性 | M、B | 生命周期步终止，静止即稳定；L1 波及范围；单输入下至多重启一次（无 spawn，或执行安全） |
| 恢复 | M、E、K | 卸载后存储 ≃ 略去它全部操作的影子 |
| 合流 | M、B、E、K、T、D、V | 干净终态与调度无关，等于静态组装 |

一个点算到达，要求它的原子里没有 ✗（△ 允许，照旧标注）。S3 有 ✗ 记为**不在模型内**，这时一个点也不到达。插件的结果写成它到达的**极大点**：合流蕴含其余三点；活性与恢复互不蕴含，两者都到达时写"活性 + 恢复"。

与旧审计的链式判定相比，差别只在一处：恢复不再要求 B。L1 或 L2 有 ✗、而 E、K 没有 ✗ 的插件，旧审计停在第 0 层，这里到达恢复。合流的要求与旧审计的第 3 层相同（E、K 在两种判定里都是合流的前提）。

## 2. 结果

本地 `D:\dsh-plugins` 下有 65 个包（不算源码目录 `src`），每个取最新版本。和旧审计相比多了两个：`@michengai/dsh-codex-ui` 是第一次审；`cc-safety-net` 旧审计判为"不是 Cordis 插件"而排除，这个判断被包内容推翻了（`package.json` 的 `dsh.bundle.patch` 指向 `dist/deepseek-harness/cordis.patch.yml`，`index.js` 导出 `{name, inject: ['tools'], apply}`，✔）。

### 2.1 分布（按宿主端）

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

### 2.2 逐包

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

### 2.3 和旧审计的差别

宿主端结论改变的只有下面几个，其余 58 个包的极大点与旧最高层一一对应（旧第 1 层 = 活性，旧第 2 层 = 活性 + 恢复，旧第 3 层 = 合流）。

- **规则上的**：dsh-agent-compare（2 → 合流）。旧审计在第 3 层的检查项里只有 △，却停在 2；本轮 △ 一律允许。几个客户端（web-all、web-ui-settings）同理。
- **旧审计前后不一的**：@xmanrui/dsh-im 旧表里恢复一列没有 ✗，最高层却写 1；deep-view 的 S1 表中记 ✗、结论按 △ 用。本轮按表重算。
- **撞名改按同装与否写**：两个 dsh-genui 的 loader id 都是 `genui`，同装时互相挡住恢复（K ✗）。dsh-genui 0.3.4 旧审计没记这条撞名，本轮由 2 降为活性（不同装时活性 + 恢复，合流还卡在 C3）；@changfenhuang/dsh-genui 不同装时由 2 升为合流。
- **新纳入的**：cc-safety-net（合流）、@michengai/dsh-codex-ui（不在模型内，编排者；它的 settings-skin、sidebar、theme、composer 四个条目单独看可到合流）。
- **编排者补标**：ds-harness-remote 禁用旧条目、自更新，归入编排者，极大点不变。
- **onebot**：旧审计先写 1，按扩展重新分层时已改为 3；本轮宿主合流，前提仍是设置条目按编排者扩展计。

S1 的判定也统一了：读未注入的服务记 △（旧审计有几处记 ✗）。元层读取（遍历 `ctx.reflect.store`、读 loader 条目）不属于这一条，照旧记 ✗ 或移到 S3。这条统一没有改变任何结论，因为这些包都另有 S3 的 ✗。

### 2.4 本轮新发现

- **dsh-ops 0.5.6 起重新引入状态相关的逆**（`lib/presets/ops-ptc/register.js:154-185` ✔，#928）：卸载时只有 profile 的 `selectedDefault` 仍是 `ops-ptc` 才写回宿主默认值，而且是 fiber 拆除后才落地的 `void` 异步写。这是有道理的产品修复，但 C3 由 △ 回到 ✗。
- **task-board 的扩展注册表**（`src/host/extension-registry.ts:322-330` ✔）：id 重复时第二个注册者也拿到 `() => this.unregister(extension.id)`，它卸载时会注销第一个注册者的扩展。这正是 `Covers` 要排除的情形，属 R3。
- **dsh-windows-mcp 0.2.13 起嵌入 featured-plugins 模块**：只在没有别人提供时才提供（T ✗），归属取决于激活顺序（C2 ✗）。上一轮 R1 的路由泄漏同时修好了。
- **session-archive** 对 `session-rdb` 执行 `delete from t_sessions`，0.4.23 为了拒删官方会话又直接打开官方持久化插件的 SQLite 文件（R4）。旧审计漏了这两条，不改变结论（宿主本来就因 `mountOnce` 不在模型内）。
- **dsh-pet 0.4.12** 在 `apply` 里又往模块级注册表加了 5 处不留 disposer 的实现，R1 更差，极大点不变。
- **dsh-connect-workbuddy 5.38.2** 新增可选的 web 搜索，开启时改写 `web` 条目配置，S3 ✗。默认关，结论按默认配置写。

### 2.5 判定上的说明

- R3 的撞名一律写明条件（与谁同装）。本地包里实际撞名的只有两个 dsh-genui 之间、deep-view 与旧版 DS Bot 之间。
- dsh-onebot-qq 的设置条目编排只在编排者扩展里算模型内；只按核心演算，它不在模型内。
- dsh-connect-workbuddy 按配置分两种结论，表里写默认配置。
- 证据文件里标 ✔ 的位置是重新打开核对过的；子代理之外，我抽查了 cc-safety-net 的入口、dsh-im 对 `Symbol.for('cordis.root')` 的用法（只作 WeakMap 的键）、task-board 的 `registerExtension` 与 dsh-ops 的卸载租约。
