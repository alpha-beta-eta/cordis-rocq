# @linxin666/dsh-client-ui-community-plugins 0.4.22

- 是否 Cordis 插件 / 入口 / 宿主 inject / provide / 客户端：是，但宿主条目是空的。入口 `lib/index.js` (126 行)，导出 `name = "ui-community-plugins"`、`inject = []`、`apply` (`lib/index.js:117-124` ✔)；`apply` 是 `mountOnce(包名, (_ctx) => {})`，被包的函数体为空。无 provide，无客户端 (`package.json` 没有 `dsh.client`)。`cordis.patch.yml` 只插入一行 `{ id: ui-community-plugins, name: '@linxin666/dsh-client-ui-community-plugins' }` ✔。
- 一句话功能：dsh-web 全家桶的社区插件索引数据包：`community.json` (161 KB) 供 Workshop 商店与 dsh-market.com 读取，本身不带运行时行为。

## 宿主

| 层 | 前提 | 判定 | 证据 |
|---|---|---|---|
| 0 | S1 | ✓ | 不访问任何服务。 |
| 0 | S2 | ✓ | 无 provide。 |
| 0 | S3 | △ | 全家桶共用的单实例守卫 `mountOnce` (`lib/index.js:48-113` ✔)：进程级 `globalThis[Symbol.for("dsh-web.mounted-plugins")]` 存已挂载包名的 `Set`，`globalThis[Symbol.for("dsh-web.mounted-plugins.waiters")]` 存被拒挂载的等待队列；持有者撤销时用 `queueMicrotask` 重放等待者的 `mount(...args)` (`:100-109` ✔)。这属于"globalThis 跨实例共享"一类，但本包被包的 apply 是空函数，重放没有可观察效果，所以只记 △。同一守卫在全家桶其他包里记 ✗，见 [linxin666__dsh-client-ui-diagrams.md](linxin666__dsh-client-ui-diagrams.md)。 |
| 1 | L1 | ✓ | 空 apply。 |
| 1 | L2 | ✓ | 无依赖。 |
| 2 | R1 | ✓ | 守卫的 `Set.add` 由 `ctx.effect` 登记其逆 (`:99-100` ✔)，等待项也在自己的 fiber 上登记移除 (`:90-94` ✔)。 |
| 2 | R2 | ✓ | 无运行期效应。 |
| 2 | R3 | △ | `Symbol.for("dsh-web.mounted-plugins")` 是全家桶 (含四个卫星仓库) 有意共享的跨包键，注释称其为"跨仓库契约" (`:30-43` ✔)。 |
| 2 | R4 | △ | `globalThis` 上的 `Set`/`Map` 跨实例、跨重载存活 (空 `Set` 不删除)。 |
| 3 | C1 | ✓ | 无 provide。 |
| 3 | C2 | △ | 本实例是否真的执行 apply，取决于同名包是否已有实例持有名字 (激活顺序)；因 apply 为空，终态相同。 |
| 3 | C3 | ✓ | 无服务效应。 |
| 3 | C4 | ✓ | 无子 fiber。 |
| 3 | C5 | ✓ | 不读分发结果。 |

**最高层**：3 (△ 需标注)。它实际上是数据包，`mountOnce` 包着空函数。
**升级路径**：去掉 `mountOnce` (空 apply 无需单实例守卫)，即全 ✓。
