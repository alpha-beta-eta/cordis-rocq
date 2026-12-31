# mini-cordis（零）：LLM 之外的 harness

在对话界面中的 LLM 可以聊天；在 coding agent 中的 LLM 能做的事则多得多，包括但不限于搜索和编辑文件、运行测试，根据失败输出持续调整，近乎独立地完成一个复杂项目。这种差别来自模型所处的环境：由什么执行动作、模型会收到什么信息、哪些操作被允许。

提供这样环境的程序被称为 *harness*。它最常见的职责是维护 session，组织每一轮的上下文，按权限、审批和错误处理等策略执行模型给出的动作，再把结果整理成下一轮输入。

```text
             [1] tool call                              [2] find and execute
+-------+                +-------------------------------+                +-------+
|  LLM  | -------------> |           Harness             | -------------> | Tools |
|       | <------------- | session / context / policies  | <------------- |       |
+-------+                +-------------------------------+                +-------+
             [4] tool result                           [3] execution result
```

## harness 设计对模型表现的影响

[SWE-agent](https://arxiv.org/html/2405.15793v3) 在 SWE-bench Lite 上使用 GPT-4 Turbo：只提供 shell harness 的普通 agent 的解决率是 11.0%；配有 agent-computer harness 的 SWE-agent 是 18.0%。另外，文件查看窗口取 100 行时解决率为 18.0%，30 行时为 14.3%，直接展示完整文件时降到 12.7%。

[aider](https://aider.chat/docs/unified-diffs.html) 的代码编辑实验考察了另一种接口。使用 GPT-4 Turbo 修改代码时，`SEARCH/REPLACE` 格式在 laziness benchmark 上得到 20%，unified diff 格式得到 61%。

在这两个例子中，模型都是相同的，不同的就是 harness，包括 tool 描述、结果裁剪、错误反馈和编辑格式，这些都属于 harness 的设计空间。

harness 的重要性可见一斑。与很多语言引入宏类似，harness 的重要性与用户可定制性得到了不少重视，它非常需要频繁迭代，适应用户的需要，最好在用户的使用中，*runtime* 也能迭代。

## runtime 的 tool 更换

正如前文所述，开发者在开发 harness 的时候无法预见到所有用户的场景，因此有必要允许用户在 runtime 更新 harness。

当用户希望更新 harness 的一个 tool，传统上来说，重启整个 harness 是最容易做到的，但任务会中断，没保存的执行状态也会丢失。不重启、直接把实现换掉也有问题，一个 tool 不是孤立的功能，很容易出现另一个 *plugin* 持续引用旧的 tool 而没有正确引用到更新后的 tool 的情况。

重启 harness 对用户来说非常不友好，是破坏体验的一个重要因素，而且很大程度地拒绝了用户自定义 harness 为他们的定制化产品。这实际上对 harness 提出了 *dynamic composition* 这种能力的要求：harness，或更准确地说是其中的 plugin 系统，应当可以找出哪些 component（在 Cordis 里就是 plugin）依赖被卸载的 component，安全地撤销卸载前留下的修改，确定哪些 component 需要被重新加载，并回答多个 component 交错装卸时最终状态由什么决定。

[DeepSeek Harness（dsh）](https://github.com/deepseek-ai/deepseek-harness) 和它使用的 [Cordis](https://github.com/cordiverse/cordis) runtime 就是为了解决组合性问题而设计的。dsh 把模型适配器、tool registry、会话日志和 agent loop 都做成可替换的 plugin；Web、Desktop、headless、SDK 和 ACP 从同一套核心组合出不同入口。替换一个 tool provider 时，受影响的 plugin 卸载、清理并重新加载，正在运行的 session 和任务继续。

## Cordis 要解决的问题

一般的依赖注入框架可以解决启动时的装配：对象创建，依赖传进去，应用开始运行。但 Cordis 面临的问题更复杂，在运行中要更换一个 plugin，还需要回答更多问题：每个 plugin 做过哪些修改、怎样撤销修改；依赖变化时谁需要停用；使用方手中的旧引用何时更新到新引用；清理阶段使用方是否仍能访问原来的资源，被更换的 plugin 何时才能关闭资源。

形式上，Cordis 用 *fiber* 追踪每个 component 实例的生命周期，用 *effect* 记录可撤销的修改，用 *service* 和 *inject* 声明依赖。替换因此只影响依赖链上的 component，其余部分不受影响。形式模型用 revertible effect、reactive coeffect 和 confluence 定理刻画这些性质，并给出它们成立的条件（详细可参考 [Cordis 论文](https://arxiv.org/pdf/2608.25512v1)）。

## mini-cordis 系列

mini-cordis 是一个精简的 Cordis 核心，用 TypeScript 从零实现，只保留理解 dynamic composition 所需的机制，以 Cordis 论文为准而非实现代码。读者阅读后，应当理解 Cordis 解决了什么问题，以及它通过哪些抽象来解决问题。本系列适合希望理解 agent harness 或 plugin runtime 内部机制的开发者，也适合了解 Cordis 论文、想参考一个简化实现的读者。

读者不需要预先了解 Cordis 或 plugin 框架；阅读正文只需要基本的 TypeScript 知识，除此之外的必要知识会在正文中解释。需要注意的是，mini-cordis 不是生产框架，真实 Cordis 的隔离作用域、配置更新、事件系统等扩展不在范围内，与真实实现的对应见[附录](appendix-mapping.md)。

## 构建路线

runtime 按章节逐步实现。下表是每个改动 runtime 的章节对应的文件和新增能力：

| 章  | 文件                      | 本章新增                                        |
|-----|---------------------------|-------------------------------------------------|
| 1   | `src/01-effect.ts`        | effect 与卸载                                   |
| 2   | `src/02-order.ts`         | fiber 树、逆序清理、子 plugin、generator effect |
| 3   | `src/03-failure.ts`       | 初始化失败时回滚                                |
| 6   | `src/06-service.ts`       | service、依赖等待                               |
| 7   | `src/07-provider-swap.ts` | provider 替换、使用方停用与重载                 |
| 8   | `src/08-exit-order.ts`    | 退出顺序                                        |
| 10  | `src/10-async.ts`         | 异步加载与取消                                  |
| 11  | `src/11-child-fiber.ts`   | `ctx.inject`；到这里实现完整                    |

第 4、5、9、12、13 章不改 runtime，分别讨论可观察等价、独立撤销、安装顺序无关性、runtime 边界，最后回到 dsh 的 `tools` 替换场景；它们的测试沿用最近一章的文件。
