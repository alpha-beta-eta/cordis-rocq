# @linxin666/dsh-client-ui-diagrams 0.4.23

上一轮审计的是 0.4.22。变化：(1) 客户端改走官方的 `conversation.chat.markdown.fence` 槽位：新增 `MermaidFenceLayer`，按语言键 `mermaid` 注册为 hoc 层，聊天记录里的 mermaid 代码块由它渲染；DOM 观察器只留作文档预览等不经槽位的界面的回退 (`lib/client.js:723-738` ✔)。客户端首次声明 `inject = { slots: { required: false } }`，即可选依赖 (`:724` ✔)。(2) 宿主信任围栏多读一个未注入的 `connection` 服务 (`lib/index.js:75-84` ✔)。(3) 旧轮记的客户端缺陷**仍在**：回退观察器 `new MutationObserver(...)` 不保存引用，撤销函数不 `disconnect` (`lib/client.js:617-622,625-632` ✔)，与注释 "disconnect the observer" (`:479` ✔) 不符。另：宿主 C2 按家族统一规则由旧轮的 △ 改记 ✗。

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (357 行)，`name = "diagrams"`、`inject = ["webServer"]`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:334,336,355` ✔)；无 provide。客户端 `lib/client.js`，`inject = { slots: { required: false } }`、`apply` (`lib/client.js:724,730-738` ✔)。patch 插入行 `ui-diagrams` (`cordis.patch.yml:5-7` ✔)。`lib/assets/mermaid.min.js` 是由宿主路由下发的 mermaid 运行时，不是入口。
- 一句话功能：把聊天记录里的 mermaid 代码块渲染成 SVG；宿主只提供下发 mermaid 运行时的一条路由。

**家族共用的 `mountOnce`** (本包的 bundle 副本)：`globalThis[Symbol.for("dsh-web.mounted-plugins")]` 是进程级已挂载包名 `Set`，`…waiters` 是被拒挂载的等待队列 (`lib/index.js:265,267` ✔)。同一包第二次挂载不执行 apply，而是排队；持有者撤销时在 `queueMicrotask` 里重放仍存活的等待者 (`:296-330`，重放 `:323` ✔)。两个实例经 globalThis 耦合，第二个实例的登记发生在另一个 fiber 撤销之后，记 S3 ✗。

## 宿主

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | △ | 信任围栏在请求时读未注入的 `ctx.get("connection", false)` (`lib/index.js:77` ✔，0.4.23 新增) 与 `ctx.get("remoteWebUiPairing", false)` (`:99` ✔)。可标为可选依赖。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | ✗ | `mountOnce` 跨实例共享 globalThis 并推迟重放 apply (见上，`lib/index.js:296-330,355` ✔)。除此之外无猴补丁、无元层钩子。 |
| B | L1 | ✓ | 同步登记一条路由。 |
| B | L2 | ✓ | 只依赖 `webServer`。 |
| E | R1 | ✓ | 路由在 `ctx.effect` 内登记并撤销 (`lib/index.js:343-348` ✔)。 |
| E | R2 | ✓ | 处理器只读资源文件，读一次缓存进内存 (`:175-184` ✔)。 |
| K | R3 | ✓ | 路由 `/api/dsh-diagrams/vendor/mermaid.js` 带前缀 (`:138` ✔)。 |
| E | R4 | ✓ | 无持久状态 (globalThis 名册已记在 S3)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | ✗ | 本实例是否登记路由取决于同名包的另一实例是否先挂载 (`mountOnce`，`:300-316` ✔)。旧轮记 △，按家族统一规则改 ✗；路由内容相同，可观察结果只差在哪个 fiber 持有它。 |
| V | C3 | ✓ | 路由注册表，名字固定，按句柄撤销。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 客户端

| 原子 | 检查项 | 判定 | 证据 |
|---|---|---|---|
| M | S1 | ✓ | 只用 `slots`，且已声明为可选依赖 (`lib/client.js:724` ✔)。比旧版进一步：旧版不用服务，新版用服务并照规矩声明。 |
| M | S2 | ✓ | 无 provide。 |
| M | S3 | △ | 回退路径仍改写聊天渲染出的 DOM：给 `<pre>` 打 `data-diagram-claimed`、在其后插入图容器、`display:none` 隐藏源块 (`lib/client.js:127,134,150` ✔)；向 `document.head` 注入 `<script>` 加载 mermaid，留下全局 `globalThis.mermaid` (`:160,178,194` ✔)。没有猴补丁。主路径已改走官方槽位。 |
| B | L1 | ✓ | apply 只做一次登记与一次全量扫描。 |
| B | L2 | ✓ | 无必需依赖。 |
| E | R1 | ✗ | 回退观察器 `new MutationObserver(...).observe(root, …)` 不保存引用 (`lib/client.js:617-622` ✔)，撤销函数只清定时器与主题观察 (`:625-632` ✔)，不 `disconnect`；撤销后观察器仍在，只靠 `disposed` 让 `flush` 提前返回 (`:596` ✔)。另：`slots.inject(...)` 的返回值被丢弃、不在 `ctx.effect` 里 (`:732` ✔)，只在槽位服务随调用者 fiber 回收时才不泄漏。已渲染的图与被隐藏的 `<pre>` 撤销时都不恢复。 |
| E | R2 | ✓ | 运行期渲染挂在启动时建立的观察器与 React 层上，没有另起的长期资源 (观察器本身的问题记在 R1)。 |
| K | R3 | ✓ | 槽位层 id `@linxin666/dsh-client-ui-diagrams/fence/mermaid` 带包名 (`:38` ✔)；但语言键 `mermaid` (`:44` ✔) 是同一个槽位里的竞争键，别的 mermaid 插件会与之相遇，需留意。 |
| E | R4 | △ | 运行时 `<script>` 标签与 `mermaid` 全局不随 fiber 删除 (同页面只加载一次)。 |
| T | C1 | ✓ | 无 provide。 |
| D | C2 | △ | 是否注册槽位层在 apply 时按 `ctx.get("slots", false)` 是否已有决定 (`:731-732` ✔)。`slots` 已声明为可选依赖；若宿主在可选依赖出现时重载本插件，结果与顺序无关，否则 `slots` 晚到就只剩回退路径。依赖这一约定，记 △。 |
| V | C3 | ✓ | 槽位按句柄撤销；DOM 改写的残留记在 R1/R4。 |
| D | C4 | ✓ | 无子 fiber。 |
| D | C5 | ✓ | 不读分发结果。 |

## 结论

- 宿主：M ✗ B ✓ E ✓ K ✓ T ✓ D ✗ V ✓。**不在模型内**，唯一原因是 `mountOnce`；去掉它，S1 △ 之外全 ✓，可到合流。
- 客户端：M △ B ✓ E ✗ K ✓ T ✓ D △ V ✓。极大点：**活性** (恢复与合流卡在 R1：观察器不断开)。
- 旧轮最高层："宿主不在模型内 (唯一原因是 `mountOnce`；去掉它可到 3)。客户端 1 (R1 ✗)"。本轮相同：宿主不在模型内，客户端活性。0.4.23 改走官方槽位、声明可选依赖，是方向正确的改动，但旧轮指出的 `disconnect` 缺陷没有修。

## 第一轮审计（按四档的链）：@linxin666/dsh-client-ui-diagrams 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (341 行)，`name = "diagrams"`、`inject = ["webServer"]`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:318-339` ✔)；无 provide。客户端 `lib/client.js`，只导出 `apply`，不声明 inject (`lib/client.js:576-578` ✔)。`lib/assets/mermaid.min.js` (5.5 MB) 是由宿主路由下发给浏览器的 mermaid 运行时，不是插件入口。
- 一句话功能：在聊天记录里把 mermaid 代码块渲染成 SVG 图；宿主只提供一条下发 mermaid 运行时的路由。

**全家桶共用的 `mountOnce`** (本文件详述，其余 linxin666 包引用此处)：`globalThis[Symbol.for("dsh-web.mounted-plugins")]` 是进程级的已挂载包名 `Set`，`…waiters` 是被拒挂载的等待队列 (`lib/index.js:249-311` ✔)。同一包第二次挂载时不执行 apply，而是把 `mount(...args)` 排进队列；持有者撤销时，在 `queueMicrotask` 里重放仍存活的等待者 (`:302-309` ✔)。于是第二个实例的全部登记发生在**另一个 fiber 撤销之后**的微任务里，不在自己的启动步内；两个实例经 `globalThis` 耦合。按 PLUGIN-AUDIT.md 的归类，这属于"globalThis 上跨实例共享"，记 S3 ✗。它不碰对方的资源，比 dsh-session-superagent 轻。注释说明了动机：宿主重载 profile 时先建新条目、后拆旧条目，旧条目撤销时名字就没人接手了 (`:213-223` ✔)。

### 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | △ | 信任围栏读未注入的 `ctx.get("remoteWebUiPairing", false)`，没有时退回 `ctx.remoteWebUiPairing` (`lib/index.js:86-96` ✔)，只在请求时读。可标为可选依赖。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | ✗ | `mountOnce` 跨实例共享 `globalThis` 并推迟重放 apply (见上)。除此之外无猴补丁、无元层钩子。 |
| 1 | L1 | ✓ | 同步登记一条路由。 |
| 1 | L2 | ✓ | 只依赖 `webServer`。 |
| 2 | R1 | ✓ | 路由在 `ctx.effect` 内登记并撤销 (`:325-333` ✔)。 |
| 2 | R2 | ✓ | 处理器只读资源文件 (读一次缓存进内存，`:159-167` ✔)。 |
| 2 | R3 | ✓ | 路由 `/api/dsh-diagrams/vendor/mermaid.js` 带前缀 (`:122` ✔)。插件名 `diagrams` 与 patch 行 id `ui-diagrams` 不一致 (注释称两者相等，`:318`)，但插件名不是登记名。 |
| 2 | R4 | ✓ | 无持久状态、无进程级改动 (mountOnce 的 globalThis 已记在 S3)。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | △ | 本实例是否登记路由，取决于同名包的另一实例是否先挂载 (mountOnce)。 |
| 3 | C3 | ✓ | 路由注册表，名字固定。 |
| 3 | C4 | ✓ | 无子 fiber。 |
| 3 | C5 | ✓ | 不读分发结果。 |

### 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 不用任何服务。 |
| 0 | S3 | △ | 改写别的插件 (聊天) 渲染出的 DOM：在 `<pre>` 后插入图容器、给源块打 `data-diagram-claimed` 并 `display:none` (`lib/client.js:89-114` ✔)；向 `document.head` 注入 `<script>` 加载 mermaid，留下全局 `globalThis.mermaid` (`:121-160` ✔)。没有猴补丁。 |
| 2 | R1 | ✗ | `startEnhancement` 的 `new MutationObserver(...).observe(document.body, …)` 没有保存引用，撤销函数也不 `disconnect` (`:551-567` ✔)，与注释"disconnect the observer"不符；撤销后观察器仍在，只是 `flush` 见 `disposed` 后提前返回 (`:530`)。已渲染的图与被隐藏的 `<pre>` 撤销时都不恢复。 |
| 2 | R4 | △ | 运行时 `<script>` 标签与 `mermaid` 全局不随 fiber 删除 (同页面只加载一次)。 |
| 3 | C2 | ✓ | 启动只做一次全量扫描并开始观察，无分支。 |

**最高层**：宿主不在模型内 (唯一原因是 `mountOnce`；去掉它可到 3)。客户端 1 (R1 ✗)。
**升级路径**：宿主删去 `mountOnce`，重复挂载交给 loader/宿主去重 (或改成冲突时报错)，即全 ✓，到第 3 层。客户端在撤销函数里 `observer.disconnect()`，并移除插入的容器、恢复 `<pre>` 的显示，可到第 2 层；`mermaid` 全局只能标注为保证不覆盖。
