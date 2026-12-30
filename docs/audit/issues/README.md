# 给插件作者的 issue 草稿

由 [PLUGIN-AUDIT.md](../PLUGIN-AUDIT.md) 三轮审计与 [checker/FINDINGS.md](../../../checker/FINDINGS.md) 的真实宿主复现整理而来，33 个仓库，56 条 issue。已提交的见下文"提交情况"与"回复情况" (后者含两批全部 32 条的逐条状态)，各条的回复记在对应草稿的状态行下 (`> 回复`)。

- 一个目标仓库一个文件，文件头写着包名、审计版本、issues 页地址与最新核对的版本；每条 issue 单独成节，可以分别贴。
- 正文面向插件作者：不提形式化模型，只写现象、复现、原因与建议修法。
- **最新版核对 (2026-12-06)**：每条都对着 npm 最新发布包与源码仓库默认分支 HEAD 重读了相关代码，结果是仍存在 42、已修复 8、部分修复 3、源码已修，未发布 3。仍存在与部分修复的，"原因""建议修法"里的位置已改成源码仓库的路径与行号；已修复的保留原文，只加状态行，不必提交。"源码已修，未发布"的，等作者发版即可，提交前再看一眼。
- "复现"一列：✓ 为在真实的 dsh 宿主 (0.2.2-rc.5；task-board 一族为 0.2.3-alpha.4) 上复现过，复现做在审计时的版本上；— 为读源码发现，未实际运行，正文里也这样写明。
- 只收有具体后果的缺陷。只是越出模型的写法 (`internal/*` 钩子、编排者等)、遥测、设计取舍没有写；各文件末尾的"未写成 issue 的观察"记了起草时排除的条目和理由。

| 仓库 | # | 最新版 | 复现 | 标题 |
|---|---|---|---|---|
| [Anionex/dsh-vision-toolkit](Anionex__dsh-vision-toolkit.md) | 1 | 仍存在 | ✓ | 与 dsh-vision-router 有 8 个同名工具，激活后在 agent 里悄悄遮住对方的全局工具 |
| [bowenliang123/dsh-context](bowenliang123__dsh-context.md) | 1 | 仍存在 | ✓ | `/api/dsh-context/*` 路由登记失败时异常被吞掉，那条接口悄悄缺席，插件仍显示正常 |
| [DDDMUC/dsh-free-search](DDDMUC__dsh-free-search.md) | 1 | 已修复 | ✓ | systemPrompt 等被 inject 的服务重启一次后，apply 的重入保护把重跑挡掉，插件只剩一个空 fiber |
| [DDDMUC/dsh-free-search](DDDMUC__dsh-free-search.md) | 2 | 部分修复 | ✓ | 设置页路由撞名时被当作"复用"，设置写入接口悄悄交给了别的插件 |
| [dingminhua/dsh-connect-workbuddy](dingminhua__dsh-connect-workbuddy.md) | 1 | 已修复 | ✓ | Web 状态路由登记到一半失败时，前面的路由泄漏，插件在宿主重启前再也装不回去 (#86 的另一半) |
| [drscrewdriver/dsh-prime-memory](drscrewdriver__dsh-prime-memory.md) | 1 | 已修复 | ✓ | 每次插件重跑都给 process 多加一个 `beforeExit` 监听器和一个 500ms 定时器，从不移除 |
| [drscrewdriver/dsh-prime-memory](drscrewdriver__dsh-prime-memory.md) | 2 | 仍存在 | — | 启动中途抛错时，已经起来的 Worker、嵌入子进程等不会释放 |
| [dsh-market/dsh-market](dsh-market__dsh-market.md) | 1 | 部分修复 | ✓ | 某条 `/dsh-market/*` 路由登记失败一次后，前面的路由泄漏，市场在宿主重启前再也装不回去 |
| [dsh-market/dsh-market](dsh-market__dsh-market.md) | 2 | 仍存在 | ✓ | webServer 每重启一次，市场就多出一个不会撤销的 settings 子 fiber |
| [elysia395/dsh-wallpaper-engine](elysia395__dsh-wallpaper-engine.md) | 1 | 仍存在 | ✓ | 根路径 `/diag` 已被别的插件占用时，渲染页的诊断上报悄悄交给对方，插件仍显示正常 |
| [Fei2411/deep-view](Fei2411__deep-view.md) | 1 | 仍存在 | ✓ | `show_view` 被占时插件显示正常但没有工具；占用方离开后也不会补登记 |
| [flymysql/dsh-remote](flymysql__dsh-remote.md) | 1 | 已修复 | ✓ | 某条 `/dsh-remote/*` 路由登记失败一次后，前面的路由泄漏，插件在宿主重启前再也装不回去 |
| [flymysql/dsh-remote](flymysql__dsh-remote.md) | 2 | 仍存在 | ✓ | `skills` 服务晚于插件出现或重启过一次之后，远端 skill provider (#120) 不再登记，直到插件重启 |
| [flymysql/dsh-remote](flymysql__dsh-remote.md) | 3 | 仍存在 | ✓ | `dshRemote` 服务名与 ds-harness-remote 冲突，冲突错误被吞成警告 |
| [Han-1413141/dsh-cost-meter](Han-1413141__dsh-cost-meter.md) | 1 | 仍存在 | — | 每次重载 cost-meter，web 服务提供者的 fiber 上都多留两个还原 effect |
| [Han-1413141/dsh-cost-meter](Han-1413141__dsh-cost-meter.md) | 2 | 仍存在 | ✓ | 停用插件后 globalThis 上留下 `Symbol(dsh-cost-meter.billion-context.peers.v1)` |
| [helloHub1212/dsh-windows-mcp](helloHub1212__dsh-windows-mcp.md) | 1 | 已修复 | ✓ | 停用插件后 6 条 `/dsh-windows-mcp/*` 路由仍由旧实例应答，再启用时新实例一条也登记不上 |
| [helloHub1212/dsh-windows-mcp](helloHub1212__dsh-windows-mcp.md) | 2 | 仍存在 | ✓ | 停用插件后，它挂在各个 agent 上的 `tools.restrict` 不撤 |
| [iasiv5/dsh-m](iasiv5__dsh-m.md) | 1 | 仍存在 | ✓ | 停用后 /dshm 路由仍由旧实例应答，再启用时路由注册失败 (duplicate exact route) |
| [iasiv5/dsh-m](iasiv5__dsh-m.md) | 2 | 仍存在 | — | `ensureService` 每次调用都在插件根上新开一个 `ctx.inject(['pluginManager'])` 子 fiber，只增不减 |
| [lhuans/dsh-genui](lhuans__dsh-genui.md) | 1 | 仍存在 | ✓ | 与 @changfenhuang/dsh-genui 同装时，loader 条目 id 都是 `genui`，后装的那个悄悄取代先装的 |
| [lhuans/dsh-genui](lhuans__dsh-genui.md) | 2 | 仍存在 | ✓ | 保存的提示档位与按钮显隐不生效，重启、重装后总是 standard、按钮总是显示 |
| [liguobao/ds-harness-remote](liguobao__ds-harness-remote.md) | 1 | 已修复 | ✓ | webServer 晚于插件出现时插件整体激活失败；webServer 重启一次后 `/ds-harness-remote` 控制接口消失 |
| [liguobao/ds-harness-remote](liguobao__ds-harness-remote.md) | 2 | 源码已修，未发布 | ✓ | 与 dsh-remote 同装时 `dshRemote` 总是拿不到，冲突只记一条警告；dsh-remote 停用后也不会接手 |
| [liustack/modlens](liustack__modlens.md) | 1 | 仍存在 | ✓ | 停用插件后 /modlens/paste、/modlens/config 仍由旧实例应答，再启用时新路由注册不上 |
| [mario841859784/dsh-onebot](mario841859784__dsh-onebot.md) | 1 | 仍存在 | ✓ | 反向模式没填 accessToken 时，插件显示为已启用，实际既没监听端口也没挂上会话监听 |
| [MeteorNOX/DeepSeek-Balance-Whale-Widget](MeteorNOX__DeepSeek-Balance-Whale-Widget.md) | 1 | 仍存在 | ✓ | 某条 `/dsh-whale/*` 路由登记失败一次后，前面的路由泄漏，插件在宿主重启前再也装不回去 |
| [MeteorNOX/DeepSeek-Balance-Whale-Widget](MeteorNOX__DeepSeek-Balance-Whale-Widget.md) | 2 | 仍存在 | ✓ | 模块加载时 `dns.setDefaultResultOrder('ipv4first')` 改了整个宿主进程的解析顺序，停用后也不还原 |
| [MichengAI/dsh-skills-manager](MichengAI__dsh-skills-manager.md) | 1 | 仍存在 | — | 停用插件时，正在进行的 Git 拉取不会中止，最长再跑 15 分钟并继续写磁盘 |
| [MYCF711/dsh-session-superagent](MYCF711__dsh-session-superagent.md) | 1 | 仍存在 | ✓ | 停用插件后 globalThis 上留下 3 个 Symbol 槽；路由表与定时器表跨实例共享 |
| [MYCF711/dsh-session-superagent](MYCF711__dsh-session-superagent.md) | 2 | 仍存在 | — | 停用插件后，首轮错峰的一次性定时器仍会触发一次轮询 |
| [NanmiCoder/dsh-agent-teams](NanmiCoder__dsh-agent-teams.md) | 1 | 仍存在 | — | webServer 重启后，团队活动面板的 4 条路由不再登记，面板一直 404，直到重载插件 |
| [omdsh-dev/DSH-better-sidebar](omdsh-dev__DSH-better-sidebar.md) | 1 | 仍存在 | — | 停用或卸载插件后，侧聊创建/恢复的 agent 仍在宿主里存活，直到进程退出 |
| [omdsh-dev/dsh-genui](omdsh-dev__dsh-genui.md) | 1 | 仍存在 | ✓ | 与 npm 上另一个 dsh-genui (lhuans/dsh-genui) 同装时，loader 条目 id 都是 `genui`，后装的那个悄悄取代先装的 |
| [PC2005-cloud/dsh-pet](PC2005-cloud__dsh-pet.md) | 1 | 仍存在 | — | 内置语音实现只在第一次启用时登记，之后一直用第一次的 ctx；停用插件后也不注销 |
| [shanliuling/dsh-image-gen](shanliuling__dsh-image-gen.md) | 1 | 仍存在 | ✓ | 停用插件后，订阅登录的 OAuth 回调服务器仍在监听，最长 10 分钟 |
| [shanliuling/dsh-image-gen](shanliuling__dsh-image-gen.md) | 2 | 已修复 | — | systemPrompt 子 fiber 里在根 ctx 上 `inject(["credentials"])`，systemPrompt 每重启一次就多一份 credentials 监听器 |
| [shaobeichen/dsh-pocket](shaobeichen__dsh-pocket.md) | 1 | 仍存在 | — | 代理还没监听完成时卸载插件，0.0.0.0 上的代理会留下来，之后还可能自动拉起公网隧道 |
| [shaobeichen/dsh-pocket](shaobeichen__dsh-pocket.md) | 2 | 仍存在 | — | 清空 cloudflaredPath 设置后，插件仍用旧路径，直到重启宿主 |
| [shaobeichen/dsh-pocket](shaobeichen__dsh-pocket.md) | 3 | 仍存在 | — | 客户端把 `connection.isLoopback` 改成 true，作用于所有页面而不只是经代理打开的页面，停用后也不还原 |
| [T-Auto/dsh-ops](T-Auto__dsh-ops.md) | 1 | 仍存在 | ✓ | PTC/discovery 提示段登记失败一次之后，共享的归属表里留下一行死记录，提示段序号此后每次重启都涨 |
| [tencent-connect/dsh-qqbot](tencent-connect__dsh-qqbot.md) | 1 | 源码已修，未发布 | ✓ | QQ 问答通道时有时无：启动时常常装不上，第二次重载后又指向已销毁的会话管理器，停用后补丁也不还原 |
| [tencent-connect/dsh-qqbot](tencent-connect__dsh-qqbot.md) | 2 | 源码已修，未发布 | ✓ | 某条绑定页路由登记失败一次后，前面的路由泄漏，插件在宿主重启前再也装不回去 |
| [tencent-connect/dsh-qqbot](tencent-connect__dsh-qqbot.md) | 3 | 仍存在 | ✓ | tools 服务换实例后 `qqbot_send_file` / `qqbot_describe_image` 工具消失，不会恢复 |
| [vectorize-io/hindsight](vectorize-io__hindsight.md) | 1 | 仍存在 | ✓ | dsh plugin: the git-log seed process keeps running after the plugin is disabled and after dsh exits |
| [WNLUO/dsh-mobile-plugin](WNLUO__dsh-mobile-plugin.md) | 1 | 已修复 | ✓ | 停用插件后 286 条路由和 2 条升级路由仍在，由已卸载实例的分派器转给旧一代处理；再启用时新实例的分派器全部撞名 |
| [xmanrui/dsh-im](xmanrui__dsh-im.md) | 1 | 仍存在 | ✓ | 加载插件时 WhatsApp 依赖在 process 上登记一个 `exit` 监听器，停用插件后不撤 |
| [ybh618618/dsh-token-diet](ybh618618__dsh-token-diet.md) | 1 | 仍存在 | ✓ | webServer 重启一次 (或晚于插件启动) 后，`/token-diet` 通道就没了，直到重启插件 |
| [ybh618618/dsh-token-diet](ybh618618__dsh-token-diet.md) | 2 | 仍存在 | — | 停用插件时，正在等待预算决定的回合不会放行，最多再卡 5 分钟后被拒 |
| [ysr666/dsh-vision-router](ysr666__dsh-vision-router.md) | 1 | 仍存在 | ✓ | 与 @anionex/dsh-vision-toolkit 有 8 个同名工具，同装时在 agent 里被对方悄悄遮住 |
| [zhu1090093659/dsh-web](zhu1090093659__dsh-web.md) | 1 | 仍存在 | ✓ | task-board-team 停用再启用 (或热重载) 后静默失效，只有重启进程才能恢复 |
| [zhu1090093659/dsh-web](zhu1090093659__dsh-web.md) | 2 | 仍存在 | — | task-board 启动中途抛错时，账本锁、心跳计时器与轮询泄漏，之后再启用会因"账本已被本进程占用"而失败 |
| [zhu1090093659/dsh-web](zhu1090093659__dsh-web.md) | 3 | 部分修复 | — | diagrams 客户端停用后 MutationObserver 仍在运行，已渲染的图和被隐藏的代码块不恢复 |
| [zhu1090093659/dsh-web](zhu1090093659__dsh-web.md) | 4 | 仍存在 | — | dsh-agents 与 dsh-web-all 同装时有一行启动失败，停用另一行后小队功能不会接手 |
| [zhu1090093659/dsh-web](zhu1090093659__dsh-web.md) | 5 | 仍存在 | — | remote-bridge 停用或卸载后，主机防火墙里的放行规则留着 |
| [zhu1090093659/dsh-web](zhu1090093659__dsh-web.md) | 6 | 仍存在 | — | session-archive 停用时，正在进行的自动归档/删除周期不会中止，停用后仍可能删除会话 |

## 提交情况 (2026-12-06)

提交前对活跃仓库的每条再做了一次独立复核 (源码刷新到当天 HEAD)，改正了几处建议修法与夸大的描述，并查了重复。结果：

- **先提交 16 条新 issue**，另在 lhuans/dsh-genui#31 下补了一条评论，两个 genui 的 issue 互相加了链接。各条的地址记在对应草稿的状态行下 (`> 已提交：`)。free-search、onebot 两条写成 #173、#37 的后续。
- **不提交**：dsh-remote 的 `dshRemote` 撞名 (与 #369 重复)；cost-meter 的 `globalThis` 槽、pocket 的环境变量 (复核驳倒)。
- **暂不提交**：dsh-market 的空 fiber 累积、dsh-m 的 `ensureService` (影响很小)；vision-router 的同名工具 (维护者有意共存，见其 #92、PR #762)。
- **在最新版上复现后提交 7 条**：dsh-web #2113–#2116 (task-board-team、task-board 账本锁、dsh-agents、session-archive)、dsh-market #1364 (#1309 的后续)、wallpaper-engine #507、vision-toolkit #208。这几个仓库的模板要求在最新版上实测，复现见 checker/FINDINGS.md "提交 issue 前在最新版上的复现"。dsh-web 模板要求截图，这几条是宿主侧问题，以实测输出代替并在正文里说明。
- **仍待定 2 条**：dsh-web 的 diagrams (只在浏览器里看得到) 与 remote-bridge 的防火墙规则 (只在 Windows 上，复现要改本机防火墙)，没有在最新版上复现。
- 此前 (11-26 起) 已用同一账号提过 9 条，其中 8 条已被修复关闭，DeepSeek-Balance-Whale-Widget#358 仍开着。

## 回复情况 (2026-12-28)

两批共 32 条：11-26 至 11-28 的 9 条 (第一批，见 [FIRST-BATCH.md](FIRST-BATCH.md))，12-06 的 23 条 (第二批)。另有 lhuans/dsh-genui#31 下的一条评论，那是别人的 issue，不计。状态是 2026-12-28 用 `gh` 读的，12-29 更新了 Whale-Widget#358；"怎么修的"取自维护者的回复、关闭它的提交或 PR，修复代码和发布包没有逐一核对。

**汇总**

| | 第一批 | 第二批 | 合计 |
|---|---|---|---|
| 已修复或解决关闭 | 9 | 16 | 25 |
| 不修关闭 (not planned) | 0 | 6 | 6 |
| 开着、无回复 | 0 | 1 | 1 |
| 合计 | 9 | 23 | 32 |

**逐条** ("复现"：✓ 在真实宿主上复现过，— 读源码发现)

| issue | 批 | 复现 | 状态 | 维护者的回应 |
|---|---|---|---|---|
| [dsh-windows-mcp#19](https://github.com/helloHub1212/dsh-windows-mcp/issues/19) | 1 | ✓ | 修复关闭 11-26 | 确认，0.2.13 每条路由经 `scoped.effect` 登记 (`a9435c7`)，附回归测试 |
| [dsh-market#1309](https://github.com/dsh-market/dsh-market/issues/1309) | 1 | ✓ | 修复关闭 11-26 | PR #1311 合入 nightly，一句话回复 |
| [dsh-connect-workbuddy#323](https://github.com/dingminhua/dsh-connect-workbuddy/issues/323) | 1 | ✓ | 修复关闭 11-27 | 5.32.0 修复 (`0e750b6`)；**更正了我们对嵌套 `ctx.effect` 撤销时机的说法** (见下文"以后起草时注意")，24 小时无反馈后关闭 |
| [dsh-remote#227](https://github.com/flymysql/dsh-remote/issues/227) | 1 | ✓ | 修复关闭 11-27 | PR #232：逐条 try/catch，已登记的交给子 fiber；测试了第 2 条和最后一条登记失败的情形 |
| [dsh-mobile-plugin#47](https://github.com/WNLUO/dsh-mobile-plugin/issues/47) | 1 | ✓ | 修复关闭 11-28 | 0.5.135 修复；我们先发了更正 (日志其实有 warn、嵌套 effect 机制说错)；维护者说 globalThis 上两个 Symbol 槽与 `__dshZeroNewsCurrent` 没动，"需要的话可以单独跟" |
| [dsh-free-search#173](https://github.com/DDDMUC/dsh-free-search/issues/173) | 1 | ✓ | 修复关闭 11-28 | 同日修复，PR 描述详细解释了 WeakSet 重入保护的问题 (0.9.92) |
| [dsh-image-gen#169](https://github.com/shanliuling/dsh-image-gen/issues/169) | 1 | — | 修复关闭 11-29 | #178：credentials 监听改挂 `promptCtx` |
| [dsh-prime-memory#51](https://github.com/drscrewdriver/dsh-prime-memory/issues/51) | 1 | ✓ | 修复关闭 12-02 | 0.29.5：`beforeExit` 处理器具名、`close()` 登记到 fiber |
| [Whale-Widget#358](https://github.com/MeteorNOX/DeepSeek-Balance-Whale-Widget/issues/358) | 1 | ✓ | 修复关闭 12-28 | 维护者说会随 0.5.0 发布 (12-29 时 npm 最新仍是 0.4.3)：启动时路由重名会撤销已登记的路由 |
| [dsh-market#1364](https://github.com/dsh-market/dsh-market/issues/1364) | 2 | ✓ | 修复关闭 12-06 | PR #1365：路由登记前的初始化收进 `releasePreamble()` |
| [dsh-wallpaper-engine#507](https://github.com/elysia395/dsh-wallpaper-engine/issues/507) | 2 | ✓ | 修复关闭 12-06 | PR #510 (YV3507)：诊断改走插件自己的 `/diag`；没有留言 |
| [dsh-onebot#72](https://github.com/mario841859784/dsh-onebot/issues/72) | 2 | ✓ | 修复关闭 12-06 | 提交 `2e5c0e6` 关闭；没有留言 |
| [dsh-pocket#254](https://github.com/shaobeichen/dsh-pocket/issues/254) | 2 | — | 修复关闭 12-06 | `5e5c6d8`，按建议加 `disposed` 栅栏；已随 v2.13.3 发布 |
| [dsh-pocket#255](https://github.com/shaobeichen/dsh-pocket/issues/255) | 2 | — | 修复关闭 12-06 | `5e5c6d8`，比建议更收：只改经代理打开的页面，卸载时还原；已随 v2.13.3 发布 |
| [dsh-skills-manager#106](https://github.com/MichengAI/dsh-skills-manager/issues/106) | 2 | — | 修复关闭 12-07 | 1.5.8：生命周期接 `AbortController`，停用时中止 Git 子进程，附生命周期测试 |
| [dsh-cost-meter#643](https://github.com/Han-1413141/dsh-cost-meter/issues/643) | 2 | — | 修复关闭 12-07 | 没有留言；由 PR #646 (v1.9.105，多项合并) 关闭，PR 描述里写了"卸载时释放在服务提供者上登记的 effect" |
| [dsh-prime-memory#65](https://github.com/drscrewdriver/dsh-prime-memory/issues/65) | 2 | — | 修复关闭 12-07 | PR #69 合入 prerelease：清理登记挪到各创建点，apply 中途抛错时释放 Worker、嵌入管理器、定时器、数据库连接 |
| [dsh-windows-mcp#26](https://github.com/helloHub1212/dsh-windows-mcp/issues/26) | 2 | ✓ | 修复关闭 12-07 | 0.2.20：插件级 effect 撤销各 agent 的 `tools.restrict`；确认我们给的修法次序 (`disposed` 先置) 是对的 |
| [dsh-m#93](https://github.com/iasiv5/dsh-m/issues/93) | 2 | ✓ | 修复关闭 12-07 | 0.12.30：路由经 inject 子 fiber 的 `effect` 挂接；维护者自己在隔离宿主上做了修复前后对照 |
| [dsh-image-gen#191](https://github.com/shanliuling/dsh-image-gen/issues/191) | 2 | ✓ | 修复关闭 12-07 | 确认是有效 bug；PR #193 合入 (回调服务器加中止信号，监听失败不再吞掉)。另有第三方 PR #192 未合 |
| [dsh-free-search#194](https://github.com/DDDMUC/dsh-free-search/issues/194) | 2 | ✓ | 修复关闭 12-08 | 1.0.0 修了前两项 (bridge 路由逐条 effect；provider 撞名改为直接抛错)，附断言与破坏性验证；第三项 provider id 改名没做 (要迁移用户的 `cordis.patch.yml`)。我们 12-08 回复同意不改名，维护者当天关闭 |
| [dsh-context#291](https://github.com/bowenliang123/dsh-context/issues/291) | 2 | ✓ | 不修关闭 12-07 | 12-06 回复：承认 catch 会静默吞错，但 `/api/dsh-context/*` 是专属前缀，只有抢注才撞得上；要不依赖抢注、写明可观察现象的复现，否则关闭。我们没有回复，次日按 not planned 关闭。他说有真实触发就加 warn 日志 |
| [dsh-pet#457](https://github.com/PC2005-cloud/dsh-pet/issues/457) | 2 | — | 不修关闭 12-07 | 没有留言 |
| [dsh-web#2113](https://github.com/zhu1090093659/dsh-web/issues/2113) | 2 | ✓ | 不修关闭 12-06 | 机器人：没用 Issue 表单 (task-board-team) |
| [dsh-web#2114](https://github.com/zhu1090093659/dsh-web/issues/2114) | 2 | ✓ | 不修关闭 12-06 | 同上 (task-board 账本锁) |
| [dsh-web#2115](https://github.com/zhu1090093659/dsh-web/issues/2115) | 2 | ✓ | 不修关闭 12-06 | 同上 (dsh-agents) |
| [dsh-web#2116](https://github.com/zhu1090093659/dsh-web/issues/2116) | 2 | ✓ | 不修关闭 12-06 | 同上 (session-archive) |
| [dsh-vision-toolkit#208](https://github.com/Anionex/dsh-vision-toolkit/issues/208) | 2 | ✓ | 开着 | 无回复 |
| [dsh-remote#386](https://github.com/flymysql/dsh-remote/issues/386) | 2 | ✓ | 修复关闭 12-09 | PR #391：远端 skill provider 改由 `ctx.inject(['skills'])` 子 fiber 登记，附真实 Cordis 生命周期测试 |
| [modlens#136](https://github.com/liustack/modlens/issues/136) | 2 | ✓ | 修复关闭 12-08 | 3.28.0：三条路由 (含新加的 `/modlens/sponsor.jpg`) 经 `ctx.effect` 登记，`llm/adapters-updated` 监听挪到同一层；保留外层 try/catch，撞名降级为日志。维护者在 0.2.2-rc.5 上照我们的步骤复测，附回归测试 |
| [lhuans/dsh-genui#32](https://github.com/lhuans/dsh-genui/issues/32) | 2 | ✓ | 修复关闭 12-11 | 0.3.5：loader 条目 id 改为 `dsh-genui` |
| [omdsh-dev/dsh-genui#490](https://github.com/omdsh-dev/dsh-genui/issues/490) | 2 | ✓ | 解决关闭 12-14 | 对方改名后本仓库保留 `id: genui`；维护者在 0.2.2-rc.5 上按两种次序安装复测，两个条目都在 |

"复现"一列取自各草稿；dsh-web 四条里 #2114–#2116 起草时是读源码发现的，提交前在最新版上复现过，这里记 ✓。

**不再跟进的** (已没有待我们回复的)

- dsh-context#291：已关，**不再跟进** (12-08 决定)。
- dsh-web 四条：**不重提** (12-08 决定)；diagrams、remote-bridge 两条也不提了。
- mobile-plugin#47：维护者说 globalThis 槽可以单独再提；之前复核时判断它们不算泄漏，**不再跟进** (12-08 决定)。

**几点观察**

- 32 条里 25 条已修复或解决 (其中 omdsh-dev/dsh-genui#490 是对方仓库改名后解决的)。有 3 位维护者指出或更正了我们的说法：workbuddy#323 (嵌套 effect 机制)、dsh-context#291 (抢注触发不现实)、free-search#194 (改名的兼容代价)；mobile-plugin#47 是我们自己更正的。
- 只读源码、没有实际运行就提交的 7 条 (第二批 6 条 + 第一批 image-gen#169)：6 条修了，只有 dsh-pet#457 被不留言关闭。
- 关闭得最快的往往不留言 (wallpaper-engine、onebot、cost-meter)；修复走的是合并多项的 PR，要从 PR 描述里确认。

## 以后起草时注意

- **嵌套 `ctx.effect` 的撤销时机。** 不要写"外层效应体抛错时 Cordis 撤销已收集的内层 effect"。在 Cordis 4.1.0 里，效应体里另调的 `ctx.effect` 登记在 fiber 上，不是外层 effect 的子项；外层体抛错只撤销外层自己收到的 disposer，内层 effect 要等 fiber 卸载才撤销。异常传出 `apply` 时，失败的 fiber 随即卸载，已登记的 effect 当场撤销 (4.1.0 与 4.2.0-alpha.3 实测)；插件自己捕获了异常，fiber 仍是 ACTIVE，它们才留到停用。所以"每条经 `ctx.effect` 登记"的修法要求异常一路抛到 `apply`，中间不能 try/catch。(2026-12-30 更正：本条原写"apply 抛错只让 fiber 进入 FAILED，要等停用才撤销"，不对。)维护者 dingminhua 在 workbuddy#323 里指出了这一点，核对见 [FIRST-BATCH.md](FIRST-BATCH.md) 附录起草稿的"更正"一段；同一说法我们在 mobile-plugin#47 里自己补了更正。
- **要求用 Issue 表单的仓库，必须走表单。** dsh-web 不走表单会被机器人直接关掉，表单要求截图。提交前先看仓库有没有 `.github/ISSUE_TEMPLATE`。
- **复现要能照着做。** 用了自写的占位或驱动插件，就把它的代码贴出来，并写清"做了什么、看到什么" (HTTP 状态、界面、日志原文)。只靠别的插件抢注本插件专属路径才会触发的问题，维护者有理由不认；我们自己判断"可能不大"的，不单独提。

## 仓库活跃度 (2026-12-06，GitHub API)

看的是：是否归档、是否开着 issues、最近推送、近 90 天外部 issue 的回复与关闭情况 (每个仓库取最近 50 条)、外部 PR 的合并情况。31 个仓库都没有归档，都开着 issues。workbuddy、mobile-plugin 已无可提交的，没有查。

- **不活跃，提交前要掂量**：
  - MeteorNOX/DeepSeek-Balance-Whale-Widget：最后提交 2026-10-11；187 个未关闭 issue，近期外部 issue 无一关闭，近 30 个外部 PR 无一合并。
  - ybh618618/dsh-token-diet：最后提交 2026-10-24；仅有的两条外部 issue/PR (11-08) 都没有回复。
  - Fei2411/deep-view：最后提交 2026-11-05，从没有人提过 issue，作者是否回应无从判断。
- **开发活跃、但 issue 积压** (提交没问题，回复可能慢)：omdsh-dev/DSH-better-sidebar (254 个未关闭)、vectorize-io/hindsight (196)、xmanrui/dsh-im (177)、NanmiCoder/dsh-agent-teams (84)、T-Auto/dsh-ops (78)、liguobao/ds-harness-remote (43)、tencent-connect/dsh-qqbot (39)。MYCF711/dsh-session-superagent 每天发版，但唯一一条外部 issue 没有回复。
- **活跃且回应及时** (近 90 天外部 issue 几乎都有回复或已关闭)：其余 20 个，即 zhu1090093659/dsh-web、dsh-market、dsh-context、modlens、dsh-m、skills-manager、image-gen、wallpaper-engine、dsh-remote、windows-mcp、free-search、cost-meter、prime-memory、dsh-pet、vision-toolkit、vision-router、两个 genui、onebot、pocket。

审计中有问题但没有出草稿的插件：@michengai/dsh-archive-manager、dsh-mnemon、dsh-agent-compare、@openviking/dsh-memory-plugin、@deepseek-harness-tui/dsh-tui、@liustack/modsearch、dsh-guizang-design，以及 dsh-web 全家桶里 dsh-pet、dsh-skins、dsh-presets、dsh-community-plugins 四个独立仓库的包。它们的问题要么是设计取舍，要么找不到用户可见的后果。
