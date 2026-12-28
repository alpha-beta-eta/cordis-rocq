# mini-cordis（零）：LLM 之外的 harness

环境不仅决定人，还决定 LLM。在对话界面中的 LLM 可以聊天；在 coding agent 中的 LLM 能做的事多得多，包括但不限于搜索仓库、编辑文件、运行测试，根据失败输出持续调整，近乎独立地完成一个复杂项目。这种差别来自模型所处的环境：由什么执行动作、模型会收到什么信息、哪些操作被允许。

提供这样环境的程序被称为 **harness**。它最常见的职责是维护 session，组织每一轮的上下文，按权限、审批和错误处理等策略执行模型给出的动作，再把结果整理成下一轮输入。

```text
             [1] tool call                              [2] find and execute
+-------+                +-------------------------------+                +-------+
|  LLM  | -------------> |           Harness             | -------------> | Tools |
|       | <------------- | session / context / policies  | <------------- |       |
+-------+                +-------------------------------+                +-------+
             [4] tool result                           [3] execution result
```

## harness 设计对模型表现的影响

[SWE-agent](https://arxiv.org/html/2405.15793v3) 在 SWE-bench Lite 上使用同一个 GPT-4 Turbo：只有 shell 的 agent 解决率是 11.0%，配有 agent-computer interface 的 SWE-agent 是 18.0%。文件查看窗口取 100 行时解决率为 18.0%，30 行时为 14.3%，直接展示完整文件时降到 12.7%。

[aider](https://aider.chat/docs/unified-diffs.html) 的代码编辑实验考察了另一种接口。使用 GPT-4 Turbo 修改代码时，SEARCH/REPLACE 格式在 laziness benchmark 上得到 20%，unified diff 格式得到 61%。

模型相同，变化来自 tool 描述、结果裁剪、错误反馈和编辑格式。这些都属于 harness 的设计空间，harness 因此值得频繁迭代，最好在运行中也能迭代。

## 运行中的 tool 更换

假设 agent 正在修复失败的测试，而测试 tool 自己刚修掉一个影响结果判断的缺陷，当前任务要换用新实现。重启整个 harness 会结束当前任务，丢失尚未持久化的执行状态；直接替换实现则会留下旧引用和旧注册，依赖这个 tool 的插件不知道该向谁重新注册。

这里出现的问题是 **dynamic composition**：找出哪些 component 依赖待卸载的 component，撤销它留下的修改，确定新实现就绪后哪些 component 需要重新加载，并回答多个 component 交错装卸时最终状态由什么决定。

[DeepSeek Harness（dsh）](https://github.com/deepseek-ai/deepseek-harness) 和它使用的 Cordis 运行时就是为这类问题设计的。dsh 把模型适配器、tool registry、会话日志和 agent loop 都做成可替换的 plugin；Web、Desktop、headless、SDK 和 ACP 从同一套核心组合出不同入口。替换一个 tool provider 时，受影响的 plugin 卸载、清理并重新加载，正在运行的 session 和任务继续。

## Cordis 的问题域

普通的依赖注入框架解决启动时的装配：对象创建出来，依赖传进去，应用开始运行。运行中要更换一个提供者，还需要回答更多问题：每个 plugin 做过哪些修改、怎样逐项撤销；依赖变化时谁需要停用；使用方手中的旧引用何时切换；清理阶段使用方是否仍能访问原来的资源，提供者何时才能关闭资源。

Cordis 用 **fiber** 追踪每个 component 实例的生命周期，用 **effect** 记录可撤销的修改，用 **service** 和 `inject` 声明彼此依赖。替换因此变成局部操作：只处理依赖链上的 component，其余部分继续运行。

形式模型把这些性质写成可撤销的修改（revertible effect）、依赖变化后的重新求值（reactive coeffect），以及 confluence 定理，并给出它们成立所需的条件；完整模型见 [Cordis 论文](https://arxiv.org/pdf/2608.25512v1)。mini-cordis 会把这些条件逐章变成可运行的代码。

## 不是所有 harness 都需要这些

一次性或短任务可以在每次启动时加载固定 tool，更新在下一个任务生效，结束旧进程就能清理干净。独立进程的 MCP server、CLI 工具或远程服务把扩展与 harness 隔离，注册在启动或任务边界刷新，代价是共享状态的粒度更粗。这类系统不需要声明依赖、保存提交视图、处理等待和退出顺序；临时在进程内补这些机制，反而容易留下旧引用或半截状态。

进程内动态组合适合长期运行的交互式 agent、多个可替换 provider 和插件生态，也带来信任边界、权限检查和接口兼容问题。dsh 当前版本仍是 Developer Preview，[SAFETY.zh.md](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/SAFETY.zh.md) 说明尚未经过安全审计。

## 阅读路径

运行时分四个阶段写成，每个阶段是一个能独立运行的文件：

- 第 1 章 `src/mini.ts`：插件加载、effect 登记和卸载；
- 第 2–5 章 `src/effects.ts`：逆序清理、子插件、失败回滚、可观察等价、独立撤销；
- 第 6–9 章 `src/services.ts`：service 与依赖等待、provider 替换、退出顺序、安装顺序无关性；
- 第 10–13 章 `src/runtime.ts`：异步加载、子 fiber 的粒度、运行时的边界，最后回到 dsh 的 `tools` 替换场景。

附录给出真实 Cordis / dsh 实现位置与本系列的对应。阅读正文需要基本的 TypeScript 类、`Map`/`Set` 和 `Promise`/`async`/`await` 知识；第 2 章第一次使用 generator 时会说明 `yield` 的暂停与恢复。
