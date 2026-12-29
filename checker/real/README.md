# 在真实的 dsh 宿主上复现见证

checker 的结论是相对于宿主桩而言的。这里用 npm 发布版的 dsh (`@deepseek-ai/dsh@0.2.2-rc.5`，2026-11-18) 起一个真实的 web 宿主 (它带的是 dsh 的 Cordis 在 `dsh-v0.2.2-rc.5` 时的那份，Core 是上游 `v4.0.0-rc.11`，不是 checker 用的 `.vendor/`)，把要检查的插件和一个**驱动插件**装进一个全新的 profile，由驱动插件执行场景。

在 WSL 中：

```sh
sh setup.sh                                                    # 只需一次: Node 24.22.3 (校验 SHA-256), dsh, pnpm
sh run.sh wmcp  scenarios/windows-mcp.json dsh-windows-mcp@0.2.11
sh run.sh whale scenarios/whale.json       dsh-whale-widget@0.4.2
sh run.sh pair-ab scenarios/remote-pair.json ds-harness-remote@0.6.7 dsh-remote@1.3.1
sh run.sh pair-ba scenarios/remote-pair.json dsh-remote@1.3.1 ds-harness-remote@0.6.7

# A 类其余插件: 占住第 2 条路由 (场景由 make-collision.mjs 生成)
node make-collision.mjs dsh-market /dsh-market/telemetry/opened /dsh-market/telemetry > scenarios/dshmarket.json
sh run.sh dshmarket scenarios/dshmarket.json dshmarket@1.80.0
sh run.sh free-search-reuse scenarios/free-search-reuse.json dsh-free-search@0.9.82

# C 类服务晚到: 停用提供服务的条目, 期间启用插件, 再启用提供者; 另试"提供者重启"与"插件重启"对照
sh run.sh remote-late-skills scenarios/remote-late-skills.json dsh-remote@1.3.1
sh run.sh token-diet-late-webserver scenarios/token-diet-late-webserver.json dsh-token-diet@0.1.0
sh run.sh im-late-controllers scenarios/im-late-controllers.json @xmanrui/dsh-im@5.10.0

# 提供者重启: 依次重启 system-prompt (两次), webserver, settings; 再单独连续重启 webserver 三次
sh run.sh restart-providers scenarios/restart-providers.json dshmarket@1.80.0 dsh-image-gen@0.11.4 dsh-free-search@0.9.82
sh run.sh webserver-restarts scenarios/webserver-restarts.json dsh-token-diet@0.1.0 dshmarket@1.80.0

# 级联重启: 重启 web-startup, 再重启 system-prompt; 读 image-gen 根 fiber 的 epoch 看它是否被连带重启
sh run.sh cascade scenarios/cascade.json dshmarket@1.80.0 dsh-image-gen@0.11.4 dsh-free-search@0.9.82

# 第四、五轮: dsh-mobile-plugin 的卸载残留与 webServer 重启; ds-harness-remote 的 webServer 晚到与重启
sh run.sh mobile-unload scenarios/mobile-unload.json dsh-mobile-plugin@0.5.97
sh run.sh mobile-restart scenarios/mobile-restart.json dsh-mobile-plugin@0.5.97
sh run.sh harness-ws scenarios/remote-harness-webserver.json ds-harness-remote@0.6.7

# B 类进程级状态: 空宿主作对照, 再装上 8 个插件逐个停用, 启用; dsh-im 单独一次
sh run.sh proc-base scenarios/process-baseline.json
sh run.sh proc-state scenarios/process-state.json dsh-whale-widget@0.4.2 dsh-session-superagent@0.10.12 dsh-cost-meter@1.9.85 ds-harness-remote@0.6.7 dsh-pet@0.4.9 dsh-prime-memory@0.26.72 @xmanrui/dsh-im@5.10.0 dsh-mobile-plugin@0.5.97
sh run.sh proc-im scenarios/process-im.json @xmanrui/dsh-im@5.10.0

# dsh-ops 的故障注入见证: 占住它第 2 次要登记的提示段名, 让真实的 systemPrompt.section 因重名抛错
sh run.sh ops-section scenarios/ops-section.json dsh-ops@0.5.5
# dsh-ops 与它宿主半侧的 EDSL 改写 (edsl/dsh/ops): 同一个生命周期场景 (五个 agent 各选一个预设、停用、再启用、段名被占),
# 场景由 make-ops-life.mjs 生成; ops-shape / ops-agent 是量原插件结构用的 (hooksOf 带 detail 列出每个 fiber 上的监听器)
node make-ops-life.mjs dsh-ops > scenarios/ops-life.json
node make-ops-life.mjs edsl-ops /mnt/d/cordis-rocq/edsl/dsh/ops/engine.cjs > scenarios/edsl-ops-life.json
sh run-ops.sh life
# 同一对照在原生 Windows 宿主上 (PowerShell, 本目录下, Node 在 PATH 上). 场景文件经 cmd 重定向写, 不带 BOM; 引擎写 Windows 路径:
#   cmd /c "node make-ops-life.mjs dsh-ops > %TEMP%\ops-life.json"
#   cmd /c "node make-ops-life.mjs edsl-ops D:\cordis-rocq\edsl\dsh\ops\engine.cjs > %TEMP%\edsl-ops-life.json"
#   powershell -File run.ps1 ops-life-win $env:TEMP\ops-life.json dsh-ops@0.5.5
#   powershell -File run.ps1 edsl-ops-life-win $env:TEMP\edsl-ops-life.json dsh-ops@0.5.5 link:D:\cordis-rocq\edsl\dsh\ops
# 模式开关 (edsl/PROTOTYPE.md 10.53): 运行时改 standard.enabled、ptc.dynamicTools、global.hideOfficialTools, 再带着开关关掉重装,
# 每步记 fiber、epoch、监听器、提示段与工具; 场景由 make-ops-switch.mjs 生成
node make-ops-switch.mjs dsh-ops > scenarios/ops-switch.json
node make-ops-switch.mjs edsl-ops /mnt/d/cordis-rocq/edsl/dsh/ops/engine.cjs > scenarios/edsl-ops-switch.json
sh run-ops.sh switch

# SES lockdown 下的宿主 (edsl/PROTOTYPE.md 10.54): HOST_NODE_ARGS 加在宿主的 node 命令行上, lockdown-host.cjs 在宿主的模块加载之前
# lockdown; SES_DIR 是装了 ses 的目录, SES_EVAL 给 evalTaming (cordis-plugin-loader 要 unsafe-eval), SES_OVERRIDE 给 overrideTaming (默认 moderate). 同一场景先不 lockdown 作对照
node make-lockdown.mjs dsh-whale-widget dsh-session-superagent dsh-cost-meter ds-harness-remote dsh-pet dsh-prime-memory @xmanrui/dsh-im dsh-mobile-plugin dsh-ops > scenarios/lockdown.json
P="dsh-whale-widget@0.4.2 dsh-session-superagent@0.10.12 dsh-cost-meter@1.9.85 ds-harness-remote@0.6.7 dsh-pet@0.4.9 dsh-prime-memory@0.26.72 @xmanrui/dsh-im@5.10.0 dsh-mobile-plugin@0.5.97 dsh-ops@0.5.5"
sh run.sh lock-base scenarios/lockdown.json $P
SES_DIR=$HOME/ses-trial SES_EVAL=unsafe-eval HOST_NODE_ARGS="-r $PWD/lockdown-host.cjs" sh run.sh lock-ses scenarios/lockdown.json $P

# 模板之外的序列 (P1, P2)
# P1 dshRemote 交接: 同装落定后停用赢家 dsh-remote, 看 ds-harness-remote 是否接手; 再重启它作对照
sh run.sh p1-handover scenarios/remote-handover.json ds-harness-remote@0.6.7 dsh-remote@1.3.1
# P2 故障后重启 webServer: 占住第 2 条路由让插件中途失败, 再重启 webServer, 最后重启插件作对照
node make-fault-restart.mjs dsh-whale-widget /dsh-whale /dsh-whale/image.png /dsh-whale/rua.gif > scenarios/p2-whale.json
sh run.sh p2-whale scenarios/p2-whale.json dsh-whale-widget@0.4.2
# 其余四个同理: p2-dshmarket, p2-dsh-remote, p2-connect-workbuddy, p2-qqbot (路由见各自的 scenarios/p2-*.json)
# P3 连续重启累积: 每次重启后记 fiber 与进程级状态
node make-restarts.mjs dsh-memory 3 webserver tools > scenarios/p3-memory.json
sh run.sh p3-memory scenarios/p3-memory.json dsh-prime-memory@0.26.72
node make-restarts.mjs session-superagent 3 webserver > scenarios/p3-superagent.json   # 对照
sh run.sh p3-superagent scenarios/p3-superagent.json dsh-session-superagent@0.10.12
# P4 index-inject 行: 装上, 停用, webServer 缺席时启用, webServer 回来
sh run.sh whale-index-inject scenarios/whale-index-inject.json dsh-whale-widget@0.4.2
# EDSL 写的演示插件 (edsl/dsh/demo, 经适配层与 dsh 服务端口): 中途撞名时已登记的路由撤销, webServer 重启时重新登记
sh run.sh edsl-demo scenarios/edsl-demo.json link:/mnt/d/cordis-rocq/edsl/dsh/demo
# 适配层跟上 ViewFail 之后, 演示插件 (无可选依赖) 的 P2: 撞名失败后重启 webServer 即恢复
node make-fault-restart.mjs edsl-demo /edsl-demo /edsl-demo/a /edsl-demo/b > scenarios/p2-edsl-demo.json
sh run.sh p2-edsl-demo scenarios/p2-edsl-demo.json link:/mnt/d/cordis-rocq/edsl/dsh/demo
# 交集生命期 (edsl/dsh/gate): 驱动建 agent, 看演示插件的工具在 agent 作用域里是否被限制, agent 或插件结束即撤
sh run.sh edsl-gate scenarios/edsl-gate.json link:/mnt/d/cordis-rocq/edsl/dsh/demo link:/mnt/d/cordis-rocq/edsl/dsh/gate
# dsh-windows-mcp 的 EDSL 改写与原插件, 同一个场景 (只差条目 id): 路由与 agent 上的限制在停用后是否残留
sh run.sh edsl-wmcp scenarios/edsl-wmcp.json link:/mnt/d/cordis-rocq/edsl/dsh/wmcp
sh run.sh wmcp-lifecycle scenarios/wmcp-lifecycle.json dsh-windows-mcp@0.2.11
# dsh-whale-widget 的 EDSL 改写 (edsl/dsh/whale): 与 whale.json, p2-whale.json, whale-index-inject.json 和进程级状态对照
sh run.sh edsl-whale scenarios/edsl-whale.json link:/mnt/d/cordis-rocq/edsl/dsh/whale
# 分层 (docs/extensions/LAYERS.md stage L4): whale 改写的 dns 是层; 两个插件改 dns 解析序的三种写法对照 (层, 覆盖式, 原插件)
sh run-l4.sh
# dsh-pet 0.4.9 与它的 EDSL 改写 (edsl/dsh/pet), 同一个场景: 装上, 停用, /chat 被占时启用, 撤掉占位, webServer 重启, 停用
sh run-pet.sh
# P5 非默认配置: 热更新打开 prime-memory 的封印工具组, 再带配置重启, 最后停用
sh run.sh memory-tool-groups scenarios/memory-tool-groups.json dsh-prime-memory@0.26.72

# E6f (../../docs/CONTRIB.md): 贡献键宿主. 硬链接复制一份宿主, 只改 webserver 一个文件 (owned 登记, 撞名按多重集);
# 之后任一场景加 DSH_HOST=dsh-host-contrib 即在它上面跑, 名字后加 -contrib 以免覆盖基线的 /tmp 目录
node contrib-host.mjs ~/.cache/cordis-check
DSH_HOST=dsh-host-contrib sh run.sh whale-contrib scenarios/whale.json dsh-whale-widget@0.4.2
# 只含 H1 (撞名照旧抛错), 单独检验失败后的撤销: 造 dsh-host-h1
node contrib-host.mjs ~/.cache/cordis-check --h1
DSH_HOST=dsh-host-h1 sh run.sh whale-h1 scenarios/whale.json dsh-whale-widget@0.4.2
# 8 个路由泄漏缺陷在两种宿主上的对照, 自动判定 (含由 fault-host.mjs 注入登记错误的两个场景)
sh h1.sh
# 22 个缺陷的场景换新版插件与新宿主重跑, 与 latest-expected.json 比较 (先 sh setup.sh latest)
sh latest.sh

# 服务依赖图: 读出每个服务的提供者及其 fiber 链上的 inject, 生成 checker 的 lib/host-graph.json
sh run.sh graph scenarios/graph.json dsh-image-gen@0.11.4 dshmarket@1.80.0 dsh-free-search@0.9.82
node make-graph.mjs /tmp/cordis-real-graph/out.json 0.2.2-rc.5 > ../lib/host-graph.json

# dsh-context 0.87.1 与它宿主半侧的 EDSL 改写 (edsl/dsh/context, edsl/PROTOTYPE.md 10.26)
sh run-context.sh
# dsh-genui 0.3.4 与它宿主半侧的 EDSL 改写 (edsl/dsh/genui, edsl/PROTOTYPE.md 10.45): 经档位端点改档位, settings 来回,
# systemPrompt 重启, 条目配置里已有档位时重装, 段名被占; 场景由 make-genui.mjs 生成
sh run-genui.sh
# dsh-image-gen 0.11.4 与它宿主半侧的 EDSL 改写 (edsl/dsh/imagegen, edsl/PROTOTYPE.md 10.46): systemPrompt 与 tools 重启,
# 配置热更新, 订阅登录后停用 (看 OAuth 回调服务器), 工具名被占; 场景由 make-imagegen.mjs 生成
sh run-imagegen.sh
# @tencent-connect/dsh-qqbot 0.5.5 与它宿主半侧的 EDSL 改写 (edsl/dsh/qqbot, edsl/PROTOTYPE.md 10.47): 假 QQ 网关 (qqgate/, 排在
# QQ 插件前面装), 私聊建会话、以它的 agent 提问, 重载两次, tools 重启, 停用; 场景由 make-qqbot.mjs 生成
sh run-qqbot.sh
# dsh-prime-memory 0.26.72 与它宿主半侧的 EDSL 改写 (edsl/dsh/memory, edsl/PROTOTYPE.md 10.48): webServer、tools、llm、commands、
# sessionProjections 重启, llm 与 webServer 缺席, live 节热更新, 经管理接口写开关 (看写进哪个条目), 停用; 场景由 make-memory.mjs 生成
sh run-memory.sh
# 第三轮审计的几条发现 (docs/audit/PLUGIN-AUDIT.md "第三轮"): modlens 与 dsh-m 的路由残留, task-board-team 的闸门, 两个 genui 的条目 id,
# vision-router 与 vision-toolkit 的同名工具, hindsight 的脱离进程; team 在第二个宿主 dsh 0.2.3-alpha.4 (Core 是上游 rc.12) 上跑 (setup.sh 末尾装)
sh run-newround.sh
```

`run.sh` 依次做这几件事：

1. 在 `/tmp/cordis-real-<名字>` 下建全新的 `DSH_HOME` 与 `HOME`，不碰你自己的 dsh；
2. 用 `dsh plugin --profile web add --ignore-scripts` 按给定次序从 npm 装插件，最后装驱动；
3. 在**只有回环接口的网络命名空间**里启动宿主 (`unshare -n`，需要 root，WSL 默认就是)，插件连不上任何外部地址；
4. 等驱动写出 `done`，杀掉整棵进程树，打印驱动的记录和宿主日志的结尾。

原生 Windows 上用 [run.ps1](run.ps1)，参数与 `run.sh` 相同，在 PowerShell 中运行，量只在 Windows 上出现的结构 (例如 dsh-ops 的 Bash 一组)：

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File run.ps1 ops-life-win scenarios\ops-life.json dsh-ops@0.5.5
```

它要 `%LOCALAPPDATA%\cordis-check` 下的 Node 24 (`node-v24.22.3-win-x64`)、`dsh-host` 目录里用 npm 装好的
`@deepseek-ai/dsh` (`--ignore-scripts`)、`bin` 下由 corepack 装的 pnpm。目录在 `%TEMP%\cordis-real-<名字>`，
宿主的 `DSH_HOME`、`HOME`、`USERPROFILE` 都指向那里。Windows 上没有 `unshare -n`，**宿主运行时网络不隔离**；
结束时用 `taskkill /T /F` 杀进程树。

## 驱动插件

[driver/](driver/) 是一个编排者：

- 通过 loader 的条目停用、启用别的插件 (O-Dispose / O-Insert)；
- 发真实的 HTTP 请求；
- 读宿主 webServer 内部的路由表，给每条路由上的处理器函数编号，同一个函数对象编号相同，以此区分新旧实例；
- 读 Cordis 的服务表，看服务归哪个插件。

它不打补丁，也不注入故障。需要故障时，用真实世界里会发生的方式触发：先由驱动占住插件要用的一条路径，相当于另一个插件或同一插件的旧版本占了它。需要服务晚到时，停用再启用提供这个服务的 loader 条目，相当于提供者因配置变更或热重载而重启。驱动自己不 inject 任何服务，每次用到 webServer 时再读，所以停用 webServer 时驱动不会被一起卸载。场景的步骤见 `driver/index.mjs` 开头的注释。

## 第三个宿主: dsh 0.3.0-rc.4

`setup.sh` 末尾另装 `@deepseek-ai/dsh@0.3.0-rc.4` 到 `dsh-host-03` (它带的 Cordis 与 dsh `9e7a095` 里 vendored 的那份逐字节相同，Core 是上游 `v4.0.0-rc.12`)。任一场景加 `DSH_HOST=dsh-host-03` 即在它上面跑；插件声明的 dsh 版本不含 0.3 时宿主拒装，再加 `ALLOW_RISK=1`，`run.sh` 先用 `dsh plugin allow-version ... --accept-risk` 给每个 npm 插件登记版本豁免 (`link:` 的不登记)。

为了在两个宿主上用同一份场景，驱动做了这几处适配：

- 0.3 起插件路由也要登录，没有 cookie 是 401。`get` 遇到 401 就用宿主日志里的启动令牌换 cookie 再取一次；webServer 重启后旧 cookie 作废，也是 401，同样重换。
- `agentTool` 按 agent 的工具清单判断看不看得见 (0.3 是 `tools.getAll(scope)`，0.2.2 是 `tools.definitions(scope)`)；0.3 的 `get(name, scope)` 不套用 restrict，两者不同时另记 `scopedGet`。
- 0.3 起同名提示段可以叠放 (后登记的生效，撤掉后露出前一个)，`systemPrompt` 全局层上段的值是登记的数组；`sectionText` 取最后一项的定义，并记下叠了几层。0.2.2 重名登记抛错，所以"段名被占"一类场景在 0.3 上插件不再 FAILED，这是宿主语义的变化。

EDSL 改写在 0.3 上的重跑结果见 `../../edsl/PROTOTYPE.md` 10.55。
