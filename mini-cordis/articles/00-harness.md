# mini-cordis（零）：LLM 之外的 harness

同一个 LLM，在对话界面里只能给出修改建议；放进 coding agent 后，它却能搜索仓库、编辑文件、运行测试，再根据失败输出继续调整。差别来自模型之外的程序：谁执行动作、给模型看什么信息、哪些操作被允许。

这样的程序称为 **harness**。它维护 session，组织本轮 context，按权限、审批和错误处理等 policies 执行模型给出的动作，再把结果整理成下一轮输入。

```text
             [1] tool call                              [2] find and execute
+-------+                +-------------------------------+                +-------+
|  LLM  | -------------> |           Harness             | -------------> | Tools |
|       | <------------- | session / context / policies  | <------------- |       |
+-------+                +-------------------------------+                +-------+
             [4] tool result                           [3] execution result
```

## Harness 设计会改变模型表现

[SWE-agent](https://arxiv.org/html/2405.15793v3) 在 SWE-bench Lite 上使用同一个 GPT-4 Turbo：只有 shell 的 agent 解决率是 11.0%，配有 agent-computer interface 的 SWE-agent 是 18.0%。同一个任务里，文件查看窗口取 100 行时解决率为 18.0%，30 行时为 14.3%，直接展示完整文件时降到 12.7%。信息的形式和数量同样影响结果。

[aider](https://aider.chat/docs/unified-diffs.html) 的代码编辑实验考察了另一种接口。使用 GPT-4 Turbo 修改代码时，SEARCH/REPLACE 格式在 laziness benchmark 上得到 20%，unified diff 格式得到 61%。模型相同，变化来自编辑格式以及应用方式。

Tool 描述、结果裁剪、错误反馈和编辑接口都属于 harness 的设计空间。harness 是 agent 系统中可以独立设计和测量的一层。

## 一次修复任务经过哪些环节

模型收到测试失败信息后，先选择搜索、读取或测试 tool。harness 检查参数、执行调用，再把结果整理回模型。搜索返回几百行日志会淹没重点；编辑工具只报告“成功”时，模型难以确认修改是否符合预期。

失败信息进入下一轮前，harness 要选出本轮 context：测试输出、相关文件、项目约束和之前的改动。模型修改文件后，loop 再次运行测试，把新的失败输出交回去，直到任务结束，或者在用户取消、工具超时、模型请求失败时按既定方式处理。

真实环境中的工具还涉及权限与安全。读取通常可以直接执行，运行命令或写文件可能需要审批。一次审批对应一次操作，用户能看到批准的原因。需要隔离时，harness 把工具放进沙箱；沙箱不可用时，受限执行停在失败状态。

## 运行中更换一个 tool

假设任务正在修复失败测试。测试 tool 自己刚修掉一个影响结果判断的缺陷，当前任务要换用新实现。

重启整个 harness 会结束当前任务，丢失尚未持久化的执行状态；Session 能恢复，也接不上正在进行的执行。直接替换实现会留下旧引用、旧注册，依赖这个 tool 的插件不知道该向谁重新注册。

这里出现的问题是 **dynamic composition**：

- 哪些 component 依赖待卸载的 component；
- 哪些修改需要撤销；
- 新实现就绪后，哪些 component 需要重新加载；
- 多个 component 交错装卸时，最终状态由什么决定。

[DeepSeek Harness（dsh）](https://github.com/deepseek-ai/deepseek-harness) 和它使用的 Cordis 运行时就是为解决这类问题设计的。dsh 把模型适配器、tool registry、会话日志和 agent loop 都做成可替换的 plugin。替换一个 tool provider 时，受影响的 plugin 卸载、清理并重新加载，正在运行的 session 和任务继续。

## Cordis 处理什么问题

普通的依赖注入框架通常解决启动时的装配：对象创建出来，依赖传进去，应用开始运行。运行中要更换一个提供者时，还需要额外的信息：

- 每个 plugin 做过哪些修改，怎样逐项撤销；
- 每个 plugin 声明了哪些依赖，依赖变化时谁需要停用；
- 提供者的旧实例和新实例分别是谁，使用方手中的引用何时切换；
- 使用方清理时是否还能访问原来的资源，提供者何时才能关闭资源。

Cordis 用 **fiber** 追踪每个 component 实例的生命周期，用 **effect** 记录可撤销的修改，用 **service** 和 `inject` 声明彼此依赖。`ctx.effect()` 返回 disposer；清理时 disposer 按逆序执行；依赖缺失时 fiber 停在等待状态，提供者更换后重新激活。

这些设计让替换变成局部操作：只处理依赖链上的 component，其余部分继续运行。形式模型把这些性质写成 revertible effect、reactive coeffect 与 confluence 定理，并给出它们成立所需的条件；完整模型见 [Cordis 论文](https://arxiv.org/pdf/2608.25512v1)。mini-cordis 会把这些条件逐章变成可运行的代码。

## dsh 做了哪些不同的选择

dsh 把 “Everything is a Plugin” 用在整个产品上。模型适配器、tool registry、会话日志、agent loop 都能按配置替换；Web、Desktop、headless、SDK 和 ACP 从同一套核心组合出不同入口。

Tool 调用经过明确的阶段：执行前，`tools/pre-execute` 事件瀑布流可以给出 allow、deny 或 ask，ask 触发一次性审批；获准后，`ctx.tools.guard()` 登记的守卫检查这次调用；tool 主体执行完，进入 `tools/post-execute` 和 `tools/result` 阶段。

Session 是一份仅追加的事件日志。模型请求和 tool 结果作为事实写入日志，模型可见的历史从日志派生；模型请求能根据日志及其引用的不可变对象重建，用于恢复、回放和检查模型当时看到的输入。

## 为什么其他 harness 少有这种选择

Harness 的设计空间里有多条路。dsh 选择进程内动态组合，与它的运行方式和历史有关，其他 harness 采用的边界同样能解决它们面对的问题。

- **任务与进程的对应关系不同。** 一次性或短任务可以在每次启动时加载固定 tool；更新在下一个任务生效，结束旧进程就能清理干净。进程内替换只在 session 和任务需要跨更新继续运行时才显得必要。
- **扩展放在进程边界外。** 独立进程的 MCP server、CLI 工具、技能文件或远程服务把扩展与 harness 隔离。它们的注册在启动或任务边界刷新，代价是 tool 与 harness 共享状态的粒度更粗。
- **运行时要承担生命周期的复杂度。** 进程内热替换要求每个修改都提供正确的逆，使用方声明依赖，runtime 保存提交视图、处理等待、取消和退出顺序。普通 agent loop 没有这些机制，临时实现很容易留下旧引用或半截状态。
- **安全与版本成本更高。** 动态加载第三方 plugin 增加了信任边界、权限检查和接口兼容问题。dsh 当前版本仍是 Developer Preview，[SAFETY.md](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/SAFETY.zh.md) 说明尚未经过安全审计。
- **架构起点不同。** dsh 建立在 Cordis 的插件框架上，从一开始就把 component 边界放进 session、tools、loop 和界面；在已经成型的单体 harness 上后补这些边界，需要改动大量共享状态和启动流程。

这些选择服务于长期运行的交互式 agent、多个可替换 provider 和插件生态；如果系统的主要目标是每次任务重启、使用固定工具集或强隔离扩展，按进程重启或进程间扩展更容易维护。理解这些取舍之后，再来看 Cordis 的每个机制，会更容易判断它适合放在哪里。

## 系列怎么读

第 1–3 章只涉及 TypeScript 基础和小工具表；不需要预先了解 Cordis。第 1–3 章从 `run_tests` 的注册与撤销开始，建立 effect、disposer、逆序清理和失败回滚；第 4–9 章加入 service、依赖、provider 替换、退出顺序和稳定状态；第 10–12 章处理异步加载、子 fiber 和运行时的约束；第 13 章回到 dsh 的 `tools` 替换场景。每章末尾附有生成的示例和测试源码，附录给出真实 Cordis / dsh 实现位置与本系列的对应。

```sh
cd mini-cordis
nix shell nixpkgs#nodejs_22 -c npm test
```
