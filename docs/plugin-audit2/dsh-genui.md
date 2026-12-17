# dsh-genui 0.3.4

上一轮审计的也是 0.3.4，本地没有更新的版本，发布包未变，引用行逐一重开核对过。与上一轮的判定只有一处不同：宿主 R3 由 ✓ 改为 ✗。上一轮写这个文件时还没有审计 @changfenhuang/dsh-genui；第三轮发现两个包的 `cordis.patch.yml` 都插入 loader 条目 `id: genui`，并已在真实宿主上复现 (见 [../plugin-audit/changfenhuang__dsh-genui.md](../plugin-audit/changfenhuang__dsh-genui.md) 末尾)。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (打包单文件，6548 行)，`name = "dsh-genui"`，`inject = ["systemPrompt", "webServer"]` (`lib/index.js:6412-6413` ✔)，`settings` 走 `ctx.inject` 子 fiber (`:6492` ✔)；无 provide。`cordis.patch.yml` 插入条目 `id: genui` ✔。客户端 `lib/client.js`，`inject = ["slots", "locale"]` (`lib/client.js:1414` ✔)。`lib/genui-runtime.js` 是由路由下发给浏览器的运行时，不是插件入口。
- 一句话功能：向系统提示注入 GenUI 卡片写作说明 (off/mini/standard/plus 四档)，浏览器端把助手回复中的 schemaJson 渲染成交互卡片。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 宿主代码无 `ctx.get`；`systemPrompt`/`webServer` 已注入，`settings` 只在注入子 fiber 内用 (`lib/index.js:6492-6528` ✔)。`settings.describe()` 只在旧宿主回退分支 (`:6197` ✔)。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✓ | 无元层钩子、无猴补丁、不碰别的插件的 ctx。 |
| B | L1 | ✓ | 启动同步、无循环。 |
| B | L2 | ✓ | 无 provide、无 spawn。 |
| E | R1 | ✓ | 三条路由各包 `ctx.effect` (`:6531-6545` ✔)；提示档位由 `ctx.effect` 设为 standard，逆为 `set("off")` (`:6488-6491` ✔)；持久化控制在 `settingsCtx.effect` 内 (`:6505-6527` ✔)。 |
| E | R2 | △ | 运行期 POST `/api/dsh-genui/prompt` 调 `control.set(mode)` 换段 (`:6296` ✔ → `:6255-6264` ✔)。段的 disposer 留在闭包里，卸载时 `set("off")` 释放，可回收；但挂在根 fiber 上，不是子 fiber。 |
| E | R4 | △ | 有意持久：settings 中的提示档位与按钮显隐 (`:6213-6241`)。无进程级全局改动。 |
| K | R3 | ✗ | 路由 `/api/dsh-genui/prompt`、`/dsh-genui/runtime.js(.map)` (`:6365-6371` ✔) 与提示段 `genui:cards` (`:6422` ✔) 带前缀。但 loader 条目 id `genui` (`cordis.patch.yml` ✔) 与 @changfenhuang/dsh-genui 的条目 id 相同，同装时只剩后装的那个，先装的不报错、不出现 (真实宿主复现)。上一轮记 ✓，本轮改判。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✓ | 登记集合固定；只按注入服务的接口形状选分支 (`openPromptSettings`，`:6186-6188` ✔)。 |
| D | C4 | ✓ | 不 dispose 启动子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |
| V | C3 | ✗ | 提示档位是状态相关的逆："设为 standard，卸载设 off" (`:6488-6491` ✔)；settings 子 fiber 启动时再 `control.set(持久值)` (`:6214` ✔)，撤销只恢复 `currentControl` 指针、不恢复档位 (`:6522-6526` ✔)。settings 先离开再回来、或从未出现，终态档位不同。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用 `slots`、`locale`。 |
| M | S3 | △ | 以 `priority: -1` 遮蔽聊天自带的 `conversation.chat.node`/`assistant-step` 条目，再读 `slots.entries(...)` 抓内置组件 (`lib/client.js:1497-1504` ✔，`:122-128` ✔)，并直接改条目对象的 `children` 借用 reasoning-body 槽 (`:74-99` ✔)。 |
| E | R1 | △ | slot/locale 登记随 fiber；`apply` 开头的 `ensureGenuiRuntimeStyles()`、`prefetchGenuiRuntime()` 不在 effect 中 (`:1422-1423` ✔)。 |
| E | R4 | ✗ | 运行时脚本以 `<script type=module>` 注入 `document.head` (`:238` ✔)，定义全局自定义元素 `dsh-genui-card`，写 `globalThis.__dshGenuiCss` (`:183,196` ✔)，样式标签不随 fiber 删除；自定义元素无法注销。 |
| K | R3 | ✗ | 依赖 chat 登记的 `assistant-step` 条目与它的 children 表；与其他也遮蔽它的插件相遇时取决于 priority 与次序。 |

## 结论

- 各原子最差 (宿主)：M ✓，B ✓，E △，K ✗，T ✓，D ✓，V ✗。
- 极大点：宿主**活性**；不与 @changfenhuang/dsh-genui 同装时 K 为 ✓，到**活性 + 恢复**，合流仍卡在 V (C3)。客户端：活性 (E、K ✗)。
- 与上一轮比：上一轮"宿主 2；客户端 ≤ 1"。按格判定宿主少了恢复，原因是 R3 补记了 loader 条目 id 撞名，不是代码变化。
