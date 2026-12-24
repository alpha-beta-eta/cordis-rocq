# mini-cordis（零）：LLM 之外的 harness

同一个 LLM，在对话界面里只能给出修改建议；放进 coding agent 后，它却能搜索仓库、编辑文件、运行测试，再根据失败输出继续调整。差别来自模型之外：谁执行动作、给模型看什么信息、哪些操作允许发生。

这样的程序称为 **harness**。它维护 session，组织本轮上下文，按权限、审批和错误处理等策略执行模型给出的动作，再把结果整理成下一轮输入。

```text
             [1] tool call                              [2] find and execute
+-------+                +-------------------------------+                +-------+
|  LLM  | -------------> |           Harness             | -------------> | Tools |
|       | <------------- | session / context / policies  | <------------- |       |
+-------+                +-------------------------------+                +-------+
             [4] tool result                           [3] execution result
```

## harness 设计对模型表现的影响

[SWE-agent](https://arxiv.org/html/2405.15793v3) 在 SWE-bench Lite 上使用同一个 GPT-4 Turbo：只有 shell 的 agent 解决率是 11.0%，配有 agent-computer interface 的 SWE-agent 是 18.0%。同一个任务里，文件查看窗口取 100 行时解决率为 18.0%，30 行时为 14.3%，直接展示完整文件时降到 12.7%。信息的形式和数量同样影响结果。

[aider](https://aider.chat/docs/unified-diffs.html) 的代码编辑实验考察了另一种接口。使用 GPT-4 Turbo 修改代码时，SEARCH/REPLACE 格式在 laziness benchmark 上得到 20%，unified diff 格式得到 61%。模型相同，变化来自编辑格式以及应用方式。

tool 描述、结果裁剪、错误反馈和编辑接口都属于 harness 的设计空间。接口的变化会直接反映在任务结果上。

## 修复任务中的 harness 职责

模型收到失败测试信息后，先选择搜索、读取或测试 tool。harness 检查参数、执行调用，再把结果整理回模型。搜索返回几百行日志会淹没重点；编辑 tool 只报告“成功”时，模型难以确认修改是否符合预期，返回内容需要经过筛选。

进入下一轮前，harness 要从测试输出、相关文件、项目约束和之前改动中选出本轮 context。模型修改文件后，loop 再次运行测试并把新的失败信息交回去，直到任务结束，或者在用户取消、工具超时、模型请求失败时按既定方式处理。

真实环境中的 tool 还涉及权限与安全。读取通常可以直接执行，运行命令或写文件可能需要审批；一次审批对应一次操作，用户能看到批准的原因。需要隔离时，harness 把 tool 放进沙箱，沙箱不可用时，受限执行停在失败状态。

## 运行中的 tool 更换

假设任务正在修复失败测试。测试 tool 自己刚修掉一个影响结果判断的缺陷，当前任务要换用新实现。重启整个 harness 会结束当前任务，丢失尚未持久化的执行状态；session 能恢复，也接不上正在进行的执行。直接替换实现会留下旧引用和旧注册，依赖这个 tool 的插件不知道该向谁重新注册。

这里出现的问题是 **dynamic composition**：需要找出哪些 component 依赖待卸载的 component，撤销它留下的修改，确定新实现就绪后哪些 component 需要重新加载，并回答多个 component 交错装卸时最终状态由什么决定。

[DeepSeek Harness（dsh）](https://github.com/deepseek-ai/deepseek-harness) 和它使用的 Cordis 运行时就是为解决这类问题设计的。dsh 把模型适配器、tool registry、会话日志和 agent loop 都做成可替换的 plugin。替换一个 tool provider 时，受影响的 plugin 卸载、清理并重新加载，正在运行的 session 和任务继续。

## Cordis 的问题域

普通的依赖注入框架通常解决启动时的装配：对象创建出来，依赖传进去，应用开始运行。运行中要更换一个提供者时，还需要知道每个 plugin 做过哪些修改以及怎样逐项撤销，每个 plugin 声明了哪些依赖以及依赖变化时谁需要停用。提供者的旧实例和新实例分别是谁、使用方手中的引用何时切换，也必须由运行时记录；清理阶段还要决定使用方是否仍能访问原来的资源，以及提供者何时才能关闭资源。

Cordis 用 **fiber** 追踪每个 component 实例的生命周期，用 **effect** 记录可撤销的修改，用 **service** 和 `inject` 声明彼此依赖。`ctx.effect()` 返回 disposer；清理时 disposer 按逆序执行；依赖缺失时 fiber 停在等待状态，提供者更换后重新激活。替换因此变成局部操作：只处理依赖链上的 component，其余部分继续运行。

形式模型把这些性质写成可撤销的修改（revertible effect）、依赖变化后的重新求值（reactive coeffect），以及 confluence 定理，并给出它们成立所需的条件；完整模型见 [Cordis 论文](https://arxiv.org/pdf/2608.25512v1)。mini-cordis 会把这些条件逐章变成可运行的代码。

## dsh 的选择

dsh 把 “Everything is a Plugin” 用在整个产品上。模型适配器、tool registry、会话日志和 agent loop 都能按配置替换；Web、Desktop、headless、SDK 和 ACP 从同一套核心组合出不同入口。

tool 调用经过明确的阶段：执行前，`tools/pre-execute` 事件瀑布流可以给出 allow、deny 或 ask，ask 触发一次性审批；获准后，`ctx.tools.guard()` 登记的守卫检查这次调用；tool 主体执行完，进入 `tools/post-execute` 和 `tools/result` 阶段。

session 是一份仅追加的事件日志。模型请求和 tool 结果作为事实写入日志，模型可见的历史从日志派生；模型可见的历史能根据日志及其引用的不可变对象重建，用于恢复、回放和检查模型当时看到的输入。

## 其他 harness 的设计边界与取舍

harness 的设计空间里有多条路。dsh 选择进程内动态组合，与它的运行方式和历史有关，其他 harness 采用的边界同样能解决它们面对的问题。

一次性或短任务可以在每次启动时加载固定 tool，更新在下一个任务生效，结束旧进程就能清理干净；进程内替换只在 session 和任务需要跨更新继续运行时才显得必要。独立进程的 MCP server、CLI 工具、技能文件或远程服务把扩展与 harness 隔离，它们的注册在启动或任务边界刷新，代价是 tool 与 harness 共享状态的粒度更粗。

普通 agent loop 通常不需要声明依赖、保存提交视图、处理等待、取消和退出顺序；临时在进程内实现这些机制，容易留下旧引用或半截状态。动态加载第三方 plugin 还增加了信任边界、权限检查和接口兼容问题，dsh 当前版本仍是 Developer Preview，[SAFETY.md](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/SAFETY.zh.md) 说明尚未经过安全审计。dsh 的起点也在影响选择：它建立在 Cordis 的插件框架上，从一开始就把 component 边界放进 session、tools、loop 和界面；在已经成型的单体 harness 上后补这些边界，需要改动大量共享状态和启动流程。

这些选择服务于长期运行的交互式 agent、多个可替换 provider 和插件生态；如果系统的主要目标是每次任务重启、使用固定工具集或强隔离扩展，按进程重启或进程间扩展更容易维护。这些取舍决定了动态重载适合放在系统的哪一层。

## 阅读路径

第 1 章先写出可直接运行的起步版本，完成插件加载、effect 登记和卸载；第 2–3 章把清理改成逆序并补上失败回滚；第 4 章只比较同一插件重装前后的可观察结果；第 5–8 章加入独立的撤销、service、依赖、provider 替换和退出顺序；第 9 章验证安装顺序无关性；第 10–12 章处理异步加载、子 fiber 和运行时的约束；第 13 章回到 dsh 的 `tools` 替换场景。完整运行时由第 1 章的根块引用各章讲解的命名片段展开而成；附录给出真实 Cordis / dsh 实现位置与本系列的对应。

阅读正文需要基本的 TypeScript 类、`Map`/`Set` 和 `Promise`/`async`/`await` 知识；第 2 章第一次使用 generator 时会说明 `yield` 的暂停与恢复。
