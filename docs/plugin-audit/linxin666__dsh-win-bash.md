# @linxin666/dsh-win-bash 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。只有宿主半侧 `lib/index.js` (源码 `src/` 随包发布)，`name = "dsh-win-bash"`，`inject = ["tools", "subprocess"]` (`src/index.ts:131,134` ✔)；无 provide，无客户端。包内 `runtime/win32-x64/` 约 17 MB，是带 SHA256 清单的 Git for Windows MinGit/MSYS2 载荷 (56 个 `.exe`/`.dll`，`runtime/win32-x64/checksums.sha256`)。`cordis.patch.yml` 用 `!!js process.platform !== 'win32'` 在非 Windows 上禁用该行 (`cordis.patch.yml:14` ✔)。
- 一句话功能：在 Windows x64 上注册 `win_bash` 工具，每个 agent 一个常驻 bash 进程 (经宿主 `subprocess` 服务启动)；可选后台任务；并在沙箱模式为 `danger-full-access` 的会话里把宿主自带的 `pwsh` 工具从该 agent 的工具视图中隐藏。

宿主端：

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 已注入 `tools`/`subprocess`；另有未注入读取 `sandboxPolicy` (`src/pwsh-replacement.ts:187` ✔，`src/tool.ts:298` ✔)、`agents` (`src/pwsh-replacement.ts:421` ✔)、`jobs` (`src/tool.ts:277` ✔)，都可标为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | (1) **`internal/dispatch` 全局元层钩子**：`ctx.on('internal/dispatch', …, { global: true })` 截看所有 `session/event` 分发以捕捉 `sandbox/mode` 切换 (`src/pwsh-replacement.ts:412-418` ✔，`lib/index.js:1944` ✔)。(2) **把效应挂到别人的 ctx 上**：对每个 agent 调 `scope.ctx.tools.restrict({ deny: ['pwsh'] })` (`src/pwsh-replacement.ts:358-381` ✔，`lib/index.js:1904-1912` ✔)，限制挂在 agent 的 fiber 上，自己用私有 Map `watched` 回收，与 dsh-windows-mcp 同类。默认开启 (`replacePwsh`，`src/index.ts:170` ✔)。不替换宿主服务、无猴补丁。 |
| 1 | L1 | ✓ | `apply` 同步做载荷校验与发布：读清单、逐文件哈希、必要时复制到缓存目录，并以 `spawnSync` 调 `icacls` 读完整性标签 (有超时，`src/integrity.ts:92-105` ✔)；有界但较重 (17 MB)。 |
| 1 | L2 | ✓ | 无 provide，无环。 |
| 2 | R1 | △ | 工具登记在 `ctx.effect` 内，disposer 先注销再 `await shells.disposeAll(...)` (`src/index.ts:153-161` ✔)；pwsh 限制的回收在 `ctx.effect` 内 (`src/pwsh-replacement.ts:431-434` ✔)。但孤儿临时目录清扫是 `void sweepOrphanShellTempDirs()` 脱离 fiber 的异步删除 (`src/index.ts:208-221` ✔)；`registerWinBash` 抛错被吞只打日志 (`:225-230` ✔)，若在 effect 之后抛错，已登记的部分不回滚。 |
| 2 | R2 | △ | 常驻 bash 由工具调用时按 agent 懒启动 (`this.subprocess.spawn(...)`，`src/shell.ts:634-644` ✔)，放在 `ShellRegistry` 的 Map 里，`agent/disposed` 时与卸载时回收 (`src/index.ts:166-168` ✔，`src/shell.ts:707,715`)；手工簿记但可从 effect 达到。进程经宿主 `subprocess` 服务启动，不是裸 `child_process`。pwsh 限制同样在 `agent/created`/`tools/change`/`internal/dispatch` 处理器里运行期增删 (`src/pwsh-replacement.ts:398-418` ✔)。 |
| 2 | R3 | ✓ | 工具名 `win_bash` (`src/tool.ts:26` ✔)、后台任务种类 `win-bash` (`src/background.ts:51` ✔)、loader 行 id `dsh-win-bash`，均带前缀。被它隐藏的 `pwsh` 是宿主工具，不是它登记的名字。 |
| 2 | R4 | △ | 持久：载荷副本发布到 `$DSH_HOME/win-bash/runtime/<key>` 或 `%LOCALAPPDATA%/dsh-win-bash/runtime/<key>` (`src/runtime.ts:74,81,144-170` ✔)，有意跨进程保留以便包可升级；每个 shell 的私有临时目录 `dsh-win-bash-*` (`src/shell.ts:63` ✔)，崩溃残留由下次启动清扫。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | ✗ | 登记与否取决于平台、载荷校验与缓存目录状态 (固定环境，可接受)；但 pwsh 替换在安装时**一次性**读取 `sandboxPolicy` (`src/pwsh-replacement.ts:262` ✔)，该服务晚于本插件出现则此后一律判 `unknown`、不隐藏 pwsh；启动时已存在的 agent 也只在 `agents` 服务在场时才被评估 (`:421-429`)。结果依赖激活顺序。 |
| 3 | C3 | ✓ | 工具 disposer 与 `restrict` 返回的 disposer 与状态无关。 |
| 3 | C4 | ✓ | — |
| 3 | C5 | ✓ | — |

**最高层**：不在模型内。决定性证据是 S3：`internal/dispatch` 全局钩子，以及在每个 agent 的 ctx 上 `tools.restrict`。工具本身 (`win_bash` + 按 agent 的常驻 shell) 写法规整，单看可到第 2 层。
**升级路径**：(1) 让宿主为 `sandbox/mode` 切换发一个可订阅的事件，删去 `internal/dispatch`；(2) pwsh 隐藏改由宿主提供"按会话的工具可见性策略"服务，插件只登记策略而不碰 agent 的 ctx，或干脆关掉 `replacePwsh`。做完这两项进第 0 层，并可到第 2 层；把 `sandboxPolicy`、`agents` 声明为可选依赖并在出现时重评估，可望第 3 层 (载荷与缓存检查视为固定环境)。
