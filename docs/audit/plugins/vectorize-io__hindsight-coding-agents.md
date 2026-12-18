# @vectorize-io/hindsight-coding-agents 0.9.1

上一轮审计的也是 0.9.1，本地没有更新的版本，发布包未变。本轮重新打开了引用行，改正几处：`apply` 在 `dist/dsh.js:20119-20133` (上一轮写 20125-20135)，`name`/`inject` 在 `:19910-19911`，工具登记在 `:20058-20100`。另有一处与上一轮不同的判断：上一轮说 pre-step 里"最多轮询 12 s 等健康"，实际 `preStep` 只调 `ensureSeeded`，它把 `seedIfCold` 的 promise 存进 `workspace.seeded` 而不等待 (`:19954-19956,19997` ✔)，等待发生在后台 promise 里，不阻塞这一步。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：包本身是给十几个 agent CLI 共用的钩子与 MCP 程序，其中 dsh 部分是 Cordis 插件。bundle patch 插入 `id: hindsight`、`name: "@vectorize-io/hindsight-coding-agents/dsh"` (`cordis.patch.yml` ✔)，对应 `dist/dsh.js` (打包单文件，20190 行)。`name = "hindsight"` (`dist/dsh.js:19866,19910` ✔)，`inject = ["agents"]` (`:19911` ✔)，`tools`、`sessionPersistence` 走 `ctx.inject` 子 fiber (`:20124-20132` ✔)。无 provide，无客户端。只审 `dist/dsh.js` 及它调用到的代码。
- 一句话功能：按工作区解析 `~/.hindsight/coding-agent.json` 得到 Hindsight 记忆库，在 `agent/pre-step` 把召回结果作为一条用户消息注入，在 `agent/turn-stopping` 把会话转写写回记忆库，注册 `hindsight_*` 工具；首次遇到冷仓库时在后台起 git 日志播种进程，按配置拉起本地 Hindsight 守护进程，并把配套 skill 写进 `~/.agents/skills`。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | `agent/*` 事件来自已注入的 `agents`；`tools`、`sessionPersistence` 都在注入子 fiber 内使用 (`dist/dsh.js:20124-20132` ✔)；未见 `ctx.get`。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | △ | 无 `internal/*`、无猴补丁、不碰 loader 与别人的 ctx。带一条自更新路径：`seedIfCold` 里 `void maybeAutoUpdate(this.cfg)` (`:19605` ✔)，满足条件时 detached 起 `npx -y @vectorize-io/hindsight-coding-agents@<latest> update` (`:2634-2682` ✔)；只在包根与 `~/.hindsight/coding-agents` 是同一目录时才动 (`:2479-2491,2640-2641` ✔)，经 dsh profile 安装的副本不满足，而且它更新的是外部运行时，不是 dsh 的 loader 条目。 |
| B | L1 | ✓ | `apply` 只挂 4 个监听与 2 个注入子 fiber (`:20119-20133` ✔)；`tools` 子 fiber 里 `registerTools` 同步读配置、推导 bank id，再逐个 `tools.register` (`:20058-20100` ✔)，有界。 |
| B | L2 | ✓ | 无 provide，无环。 |
| E | R1 | △ | 监听经 `ctx.on`、工具经宿主自动挂 fiber；`sessionStore` 在注入子 fiber `dispose` 时清掉 (`:20127-20132` ✔)。但 `toolTemplate` 在启动时就建出 `RuntimeCore` 并放进**模块级** `workspaces` Map，`liveAgents` 也是模块级 (`:19925-19926,19937-19951` ✔)；卸载不清，重载后复用旧实例。 |
| E | R2 | ✗ | `agent/session-start` 与 `agent/pre-step` 处理器调 `ensureSeeded` → `seedIfCold` (`:19954-19956,19988,19997,19601-19605` ✔)，起的子进程全部 `detached` + `unref()`，不归任何 fiber，会活过插件乃至 dsh 进程：(1) git 日志播种 `node dist/deepen.js --repo … --gitlog-limit 300` (`:433-456` ✔，经 `buildSessionStartContext` 的 `startSeed`，`:19115` ✔)；(2) `serverMode: "daemon"` 且服务不健康时 `node dist/daemon-start.js`，再拉起 `uvx hindsight-embed@…` (`:2773-2790,2806-2823` ✔，`dist/daemon-start.js:31` ✔)；(3) 上面的自更新 npx。代码库调研对 dsh 不启用 (`resolveAgentBin` 无 `dsh` 分支，`:18378-18391` ✔)。 |
| E | R4 | △ | 改用户目录下别的程序也读的目录：冷启动时 `syncCompanionSkill(this.harness, { install: true })` 把 skill 目录整体替换进 `~/.agents/skills` (`:19603` ✔，`:18987-19005` ✔)，卸载插件不删。有意持久：记忆库里的转写与播种文档、`~/.hindsight/coding-agents/.update-check.json` (`:2476-2478` ✔)。临时文件：`$TMP/hindsight-dsh/<session>.json` 回合缓存 (`:3158-3160` ✔)。守护进程是跨 harness 共用的有意持久进程，播种进程是一次性任务 (见 R2)。 |
| K | R3 | △ | 工具名 `hindsight_*` 带前缀；插件名与 loader id 都是 `hindsight`。`agent/pre-step` 以 `{ prepend: true }` 挂中间件并追加注入消息 (`:20122` ✔，`:19990-20011` ✔)，与别的 pre-step 插件相遇时谁看得到这条消息取决于次序。配套 skill 目录注释自承与 Codex 共用一份、卸载任一方都会删掉它 (`:18894-18899` ✔)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | △ | 是否注册工具取决于 `~/.hindsight/coding-agent.json` 与 `process.cwd()`：所有候选目录都关掉记忆时一个也不登记 (`:20058-20069` ✔)。环境固定时与调度无关。 |
| D | C4 | ✓ | 不直接 dispose 子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果 (pre-step 的 `await next()` 在运行期)。 |
| V | C3 | ✓ | 所用服务操作都按名登记，逆与状态无关。 |

## 结论

- 各原子最差：M △，B ✓，E ✗，K △，T ✓，D △，V ✓。
- 极大点：**活性** (M、B 无 ✗；E 的 R2 ✗ 挡住恢复与合流)。
- 与上一轮比：上一轮最高层 1 (活性)，相同。B 本来就没有 ✗，格与链在这个插件上给出同一结论。
- 上一轮的真实宿主补记 (checker/FINDINGS.md，`deepen.js` 在插件停用、宿主进程树被杀后仍在) 仍适用于这个版本。

## 第一轮审计（按四档的链）：@vectorize-io/hindsight-coding-agents 0.9.1

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：包本身是给十几个 agent CLI (Claude Code、Codex、Cursor、opencode……) 共用的钩子与 MCP 程序；其中 dsh 部分是 Cordis 插件。bundle patch 插入 `id: hindsight`、`name: "@vectorize-io/hindsight-coding-agents/dsh"` (`cordis.patch.yml` ✔)，对应 `exports["./dsh"] = dist/dsh.js` (打包单文件，20190 行)。`name = "hindsight"` (`dist/dsh.js:19866` ✔)，`inject = ["agents"]` (`:19911` ✔)，`tools`、`sessionPersistence` 走 `ctx.inject` 子 fiber (`:20125-20135` ✔)。无 provide，无客户端 (package.json 的 `dsh` 字段只有 `bundle.patch`)。`main`/`index.js` 是 opencode 插件，`bin` 是给别的 CLI 用的钩子，不属 dsh 插件。本文只审 `dist/dsh.js` 及它调用到的代码。
- 一句话功能：按工作区解析 `~/.hindsight/coding-agent.json` 得到 Hindsight 记忆库，在 `agent/pre-step` 把召回/反思结果作为一条用户消息注入，在 `agent/turn-stopping` 把会话转写写回记忆库，注册 `hindsight_*` 工具；首次遇到冷仓库时在后台起 git 日志播种进程，按配置拉起本地 Hindsight 守护进程，并把配套 skill 写进 `~/.agents/skills`。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | `agent/*` 事件来自已注入的 `agents`；`tools`、`sessionPersistence` 都在注入子 fiber 内使用 (`dist/dsh.js:20119-20135` ✔)；未见 `ctx.get`/`reflect`。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | △ | 无 `internal/*`、无猴补丁、不碰 loader 与别人的 ctx。但带一条自更新路径：`seedIfCold` 里 `void maybeAutoUpdate(cfg)` (`:19605` ✔)，满足条件时以 detached 方式起 `npx -y @vectorize-io/hindsight-coding-agents@<latest> update` (`:2634-2684` ✔)。该路径只在包根与 `~/.hindsight/coding-agents` (npx 暂存的运行时) 是同一目录时才动 (`:2479-2491`、`:2640-2641` ✔)，经 dsh profile 安装的副本不满足，一般不会触发；且它更新的是外部运行时，不是 dsh 的 loader 条目。 |
| 1 | L1 | ✓ | `apply` 只挂 4 个监听与 2 个注入子 fiber；`tools` 子 fiber 里 `registerTools` 同步读配置、推导 bank id (可能同步调 `git`，`:2297-2312`)，再逐个 `tools.register` (`:20050-20100` ✔)，有界。 |
| 1 | L2 | ✓ | 无 provide，无环。 |
| 2 | R1 | △ | 监听经 `ctx.on`、工具经宿主 `layers.effect` 自动挂 fiber；`sessionStore` 在 `dispose` 时清掉 (`:20128-20135` ✔)。但 `toolTemplate` 在启动时就建出 `RuntimeCore` (含 Hindsight 客户端) 并放进**模块级** `workspaces` Map (`:19925-19951` ✔)，`liveAgents` 也是模块级 (`:19926`)；插件卸载不清，重载后复用旧实例。 |
| 2 | R2 | ✗ | 从 `agent/session-start` 与 `agent/pre-step` 处理器调 `ensureSeeded` → `seedIfCold` (`:19954-19956`、`:19601-19625` ✔)，起的子进程全部 `detached` + `unref()`，不归任何 fiber、会活过插件乃至 dsh 进程：(1) git 日志播种 `node dist/deepen.js --repo … --gitlog-limit 300` (`:433-456` ✔)，仓库有 git 且服务有应答就起；(2) `serverMode: "daemon"` 且服务不健康时，`node dist/daemon-start.js` 再拉起 `uvx hindsight-embed@…` 本地服务 (`:2773-2826` ✔，`dist/daemon-start.js:31` ✔)，并在 pre-step 里最多轮询 12 s 等健康 (`:2698`、`:2834-2840`)；(3) 上面的自更新 npx。代码库调研 (`survey-supervisor.js`) 对 dsh 不启用 (`resolveAgentBin` 无 `dsh` 分支，`:18378-18391` ✔)。 |
| 2 | R3 | △ | 工具名 `hindsight_*` 带前缀 (`:18806` 等)；插件名与 loader id 都是 `hindsight`，较短但带产品名。`agent/pre-step` 以 `{ prepend: true }` 挂中间件并向 `decision.messages` 追加注入消息 (`:20122` ✔，`:19990-20011`)，与 dsh-mnemon 等同样挂 pre-step 的插件相遇时，谁能看到这条注入消息取决于次序。配套 skill 写到 `~/.agents/skills/hindsight-coding-agent{,-setup}`，注释自承与 Codex 共用同一份、卸载任一方都会删掉它 (`:18895-18900`、`:18894` ✔)。 |
| 2 | R4 | △ | 改用户目录下别的程序的配置：每次冷启动 `syncCompanionSkill("dsh", { install: true })` 把 skill 目录整体替换进 `~/.agents/skills` (`:18987-19005` ✔)，那是 Codex 等 agentskills 宿主也读的目录，卸载插件不删。有意持久的外部状态：远端/本地记忆库里的转写与播种文档 (`retain`，`:19795`)、`~/.hindsight/coding-agents/.update-check.json`。临时文件：`$TMP/hindsight-dsh/<session>.json` 回合缓存 (`:3158-3160` ✔)。守护进程是跨 harness 共用的有意持久进程，播种进程是一次性任务 (见 R2)。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | △ | 是否注册工具取决于 `~/.hindsight/coding-agent.json` 与 `process.cwd()`：所有候选目录都关掉记忆时一个工具也不登记 (`:20059-20069` ✔)。这是环境探测，环境固定时与调度无关。`sessionPersistence` 在不在只影响运行期读旧会话。 |
| 3 | C3 | ✓ | 所用服务操作都按名登记，逆与状态无关。 |
| 3 | C4 | ✓ | 不直接 dispose 子 fiber。 |
| 3 | C5 | ✓ | 启动期不读分发结果 (pre-step 的 `await next()` 在运行期)。 |

**最高层**：1。R2 ✗：守护进程、git 播种进程 (以及可能的自更新 npx) 都在事件处理器里以 detached + `unref()` 起，不归 fiber，卸载后仍在跑；模块级 `RuntimeCore` 缓存也不随卸载清除。
**升级路径**：(1) 播种进程改为普通子进程并在一个随工作区的子 fiber (`ctx.effect`) 里登记 kill，或明确交给外部守护进程执行，R2 → △；守护进程本就是跨 harness 共享的，应标注为有意持久，并只在用户显式开启 `serverMode: "daemon"` 时启动 (现即如此)。(2) `workspaces`/`liveAgents` 移进 `apply` 闭包，在 `dispose` 时清空，R1 ✓。(3) dsh 下不写 `~/.agents/skills`，改用 `skills.registerProvider` 从包内提供配套 skill，R4 与 R3 的共享目录问题随之消失。做完 (1)–(3) 可到第 2 层；C2 的配置探测若视为固定环境，可望第 3 层。

- 真实宿主补记 (2026-12-06, `checker/real/run-newround.sh hindsight`)：给 agent 发一条消息跑一轮 (替身记忆服务、有 git 历史的会话目录) 后，`deepen.js` 以宿主为父进程起来；插件停用后仍在，run.sh 杀掉宿主进程树后仍在，直到它的请求连不上替身才自己退出。守护进程那一条 (要 `uvx` 与 LLM 密钥) 没有覆盖。见 checker/FINDINGS.md "第三轮审计在真实宿主上的复现"。
