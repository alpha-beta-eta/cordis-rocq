# @linxin666/dsh-client-ui-diagrams 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是。宿主 `lib/index.js` (341 行)，`name = "diagrams"`、`inject = ["webServer"]`，`apply = mountOnce(包名, applyImpl)` (`lib/index.js:318-339` ✔)；无 provide。客户端 `lib/client.js`，只导出 `apply`，不声明 inject (`lib/client.js:576-578` ✔)。`lib/assets/mermaid.min.js` (5.5 MB) 是由宿主路由下发给浏览器的 mermaid 运行时，不是插件入口。
- 一句话功能：在聊天记录里把 mermaid 代码块渲染成 SVG 图；宿主只提供一条下发 mermaid 运行时的路由。

**全家桶共用的 `mountOnce`** (本文件详述，其余 linxin666 包引用此处)：`globalThis[Symbol.for("dsh-web.mounted-plugins")]` 是进程级的已挂载包名 `Set`，`…waiters` 是被拒挂载的等待队列 (`lib/index.js:249-311` ✔)。同一包第二次挂载时不执行 apply，而是把 `mount(...args)` 排进队列；持有者撤销时，在 `queueMicrotask` 里重放仍存活的等待者 (`:302-309` ✔)。于是第二个实例的全部登记发生在**另一个 fiber 撤销之后**的微任务里，不在自己的启动步内；两个实例经 `globalThis` 耦合。按 PLUGIN-AUDIT.md 的归类，这属于"globalThis 上跨实例共享"，记 S3 ✗。它不碰对方的资源，比 dsh-session-superagent 轻。注释说明了动机：宿主重载 profile 时先建新条目、后拆旧条目，旧条目撤销时名字就没人接手了 (`:213-223` ✔)。

## 宿主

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

## 客户端

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 不用任何服务。 |
| 0 | S3 | △ | 改写别的插件 (聊天) 渲染出的 DOM：在 `<pre>` 后插入图容器、给源块打 `data-diagram-claimed` 并 `display:none` (`lib/client.js:89-114` ✔)；向 `document.head` 注入 `<script>` 加载 mermaid，留下全局 `globalThis.mermaid` (`:121-160` ✔)。没有猴补丁。 |
| 2 | R1 | ✗ | `startEnhancement` 的 `new MutationObserver(...).observe(document.body, …)` 没有保存引用，撤销函数也不 `disconnect` (`:551-567` ✔)，与注释"disconnect the observer"不符；撤销后观察器仍在，只是 `flush` 见 `disposed` 后提前返回 (`:530`)。已渲染的图与被隐藏的 `<pre>` 撤销时都不恢复。 |
| 2 | R4 | △ | 运行时 `<script>` 标签与 `mermaid` 全局不随 fiber 删除 (同页面只加载一次)。 |
| 3 | C2 | ✓ | 启动只做一次全量扫描并开始观察，无分支。 |

**最高层**：宿主不在模型内 (唯一原因是 `mountOnce`；去掉它可到 3)。客户端 1 (R1 ✗)。
**升级路径**：宿主删去 `mountOnce`，重复挂载交给 loader/宿主去重 (或改成冲突时报错)，即全 ✓，到第 3 层。客户端在撤销函数里 `observer.disconnect()`，并移除插入的容器、恢复 `<pre>` 的显示，可到第 2 层；`mermaid` 全局只能标注为保证不覆盖。
