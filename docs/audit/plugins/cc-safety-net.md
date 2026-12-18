# cc-safety-net 2.8.2

上一轮把它排除在外，理由是"给多个 agent CLI 共用的钩子程序，不是 Cordis 插件" (PLUGIN-AUDIT.md 开头)，没有记版本；本地只有 2.8.2，下载日期与上一轮相同，应当就是上一轮看过的包。**这个判断不对**：包里带一个 dsh 插件。`package.json` 的 `dsh.bundle.patch` 指向 `dist/deepseek-harness/cordis.patch.yml` ✔，补丁插入 `id: cc-safety-net`、`name: ./index.js` ✔；`dist/deepseek-harness/index.js` 导出 `{name: "cc-safety-net", inject: ["tools"], apply: It}` ✔。本轮按首次审计处理。包的其余部分 (`bin`、opencode/pi/amp/openclaw 入口) 是给别的 CLI 的，不审。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主入口 `dist/deepseek-harness/index.js:1` ✔，`apply` 是 `dist/chunks/index-5spfnycf.js` 中的 `It` (`:1` ✔，压缩代码)；`inject = ["tools"]`；无 provide；无客户端。
- 一句话功能：给 dsh 的工具调用加一道守卫：分析 `bash`/`pwsh` 及已声明的插件 shell 工具要执行的命令，拦下破坏性命令与读密钥文件；遇到未声明的、会跑命令的插件工具时，在工具结果后附一条提示，让模型去声明它。

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用 `e.tools.guard` 与 `tools/post-execute` 事件，都属已注入的 `tools` (`dist/chunks/index-5spfnycf.js:1` ✔)；不 `ctx.get`。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无 `internal/*`、无猴补丁、不碰 loader 与别人的 ctx。`globalThis.__CC_SAFETY_NET_EMBEDDED_POLICY__` 只读 (`dist/chunks/index-653r4dtn.js:7` ✔)。 |
| B | L1 | ✓ | `apply` 同步，只登记一个守卫与一个中间件 (`dist/chunks/index-5spfnycf.js:1` ✔)。命令分析里有同步 `spawnSync` 查 git 信息 (`dist/chunks/index-653r4dtn.js:3` ✔)，在运行期守卫里，有界。 |
| B | L2 | ✓ | 只 inject `tools`，无 provide、无 spawn。 |
| E | R1 | ✓ | `tools.guard` 在宿主里是 `this.guards.effect(this.ctx, …)`，返回撤销函数并挂在本插件 fiber 上 (宿主 `D:\deepseek-harness\packages\core\tools\src\index.ts:533-534` ✔)；`ctx.on` 由 Cordis 收集。去重用的 `Set` 在 `apply` 闭包里 (`dist/chunks/index-5spfnycf.js:1` ✔)。 |
| E | R2 | ✓ | 运行期没有游离的定时器、子进程或 promise；守卫与中间件同步或随调用结束。 |
| E | R4 | △ | 有意持久的外部状态：审计日志追加写到 `~/.cc-safety-net/logs` (可由 `CC_SAFETY_NET_AUDIT_HOME` 改，`dist/chunks/index-bv95s5tp.js:1,3` ✔)；配置每次守卫调用时重新读取 (`~/.cc-safety-net` 与项目内的策略文件)，插件不写。 |
| K | R3 | ✓ | 守卫是匿名条目，宿主规定守卫只能拒绝、不能放行 (宿主 `contracts.ts:419-421` ✔)，多个守卫相遇时结果与顺序无关；`tools/post-execute` 中间件先 `await next()` 再把提示放到 `additionalContexts` 前面，不改别的字段。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✓ | `apply` 无分支。 |
| D | C4 | ✓ | 不 spawn 子 fiber。 |
| D | C5 | ✓ | 启动期不读分发结果。 |
| V | C3 | ✓ | 守卫与监听器都按身份登记、按身份撤销，逆与状态无关。 |

## 结论

- 各原子最差：M ✓，B ✓，E △，K ✓，T ✓，D ✓，V ✓。
- 极大点：**合流** (E 的 △ 只是标注审计日志属有意持久)。
- 与上一轮比：上一轮未审 (判为不是 Cordis 插件)。这个判断被包内容推翻：2.8.2 带 dsh bundle patch 与 Cordis 入口。
