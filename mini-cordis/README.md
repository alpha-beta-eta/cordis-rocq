# mini-cordis

以 mini-cordis 为主线的科普系列，用 TypeScript 从零写一个能热替换插件的插件运行时；附录给出它与真实 Cordis / dsh 实现位置的对应表。

读者不需要预先了解 Cordis 或插件框架。第 0 章说明 harness 为什么影响模型表现、Cordis 要解决什么问题、dsh 做了哪些不同选择，以及其他 harness 为什么采用别的设计边界；第 1 章先给出一个可直接运行的起步版本；第 2–13 章逐步把完整运行时写出来；附录对应真实实现。

## 结构

- `articles/`：第 0–13 章，参考 *Write Yourself a Scheme in 48 Hours* 的节奏写成；示例、测试与运行时片段直接写在对应章节里；
- `articles/appendix-mapping.md`：真实 Cordis / dsh 实现位置到 mini-cordis 的对应表，每条对应都指向已经讲过的章节；
- `tools/tangle.ts`：仓库内的轻量文学编程 tangle 工具；
- `tools/tangle.test.ts`：tangle 工具自身的测试；
- `src/mini.ts`：第 1 章可独立运行的起步版本；
- `src/`、`scenarios/`、`test/`：由 `articles/*.md` 生成的产物。

## 运行方式

需要 Node 22。`npm test` 会先 tangle 再运行所有测试：

```sh
cd mini-cordis
nix shell nixpkgs#nodejs_22 -c npm test
```

手动生成并只跑某一章：

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts --root . articles/*.md && node --test test/02-order.test.ts'
```

## 章节目录

| 章 | 文章 | 测试 | 内容 |
|---|---|---|---|
| 0 | `articles/00-harness.md` | — | harness 的作用、Cordis 动机、dsh 的设计取舍与其他 harness 的边界 |
| 1 | `articles/01-effect.md` | `test/01-effect.test.ts` | 可运行的起步版本 `src/mini.ts`：`effect` 交出 disposer，卸载时执行 |
| 2 | `articles/02-order.md` | `test/02-order.test.ts` | 逆序撤销、generator effect 的顺序 |
| 3 | `articles/03-failure.md` | `test/03-failure.test.ts` | 初始化失败回滚、generator 逐步 yield |
| 4 | `articles/04-observe.md` | `test/04-observe.test.ts` | 只比较可观察结果、quiet 状态 |
| 5 | `articles/05-independence.md` | `test/05-independence.test.ts` | 各撤各的：身份、登记、冲突回滚 |
| 6 | `articles/06-service.md` | `test/06-service.test.ts` | `provide` / `inject`，等待依赖 |
| 7 | `articles/07-provider-swap.md` | `test/07-provider-swap.test.ts` | provider A 换成 B，consumer 停用并重载 |
| 8 | `articles/08-exit-order.md` | `test/08-exit-order.test.ts` | 先停使用者，再撤提供者 |
| 9 | `articles/09-convergence.md` | `test/09-convergence.test.ts` | 安装顺序不影响最终可观察状态 |
| 10 | `articles/10-async.md` | `test/10-async.test.ts` | 异步加载与途中环境变化 |
| 11 | `articles/11-child-fiber.md` | `test/11-child-fiber.test.ts` | 子 fiber 与生命周期粒度 |
| 12 | `articles/12-boundaries.md` | `test/12-boundaries.test.ts` | `ctx.get` 快照、错误 disposer、循环依赖、emission |
| 13 | `articles/13-dsh.md` | `test/13-dsh.test.ts` | 回到 dsh 场景，替换 `tools` provider |

## 文学编程

`tools/tangle.ts` 用标准 Markdown 代码块和 HTML 注释指令，把文章里的代码块抽取成真实文件：

````markdown
<!-- tangle: versions/ch01/src/runtime.ts -->
```ts
export class Context { ... }
```
````

- `<!-- tangle: <目标路径> -->` 写在代码块前，把这个块写入目标文件；多个块指向同一目标时按出现顺序拼接。
- `<!-- tangle-chunk: <名字> -->` 定义一个命名片段；在 tangle 块或片段里单独写 `<<名字>>` 会展开它，引用处的前导缩进会加到片段每一行上。片段可以嵌套，循环引用和缺失片段会报错。
- `<!-- tangle-assemble: <目标路径> <<片段1>> <<片段2>> ... -->` 用一个不可见的 HTML 注释作为组装清单，按顺序取出各章定义的片段，拼成目标文件；清单中的片段名在每个输入文档集合里只需定义一次。
- 目标路径使用相对路径，并限制在 `--root` 内。

例如 `articles/01-effect.md` 开头的 `tangle-assemble` 清单把各章的运行时片段组装成 `src/runtime.ts`，各片段本身出现在讲解对应机制的小节里；示例和测试的完整源码直接放在所属章节。

命令：

```sh
node tools/tangle.ts --root . articles/*.md          # 写出 src/、scenarios/、test/
node tools/tangle.ts --check --root . articles/*.md  # CI 检查产物与 Markdown 源是否同步
```

当前迁移状态：

- 第 1 章给出可直接运行的 `src/mini.ts`，本章测试针对它；
- `articles/01-effect.md` 开头的清单组装 `src/runtime.ts`；完整运行时的片段分布在后续章节，没有单独的完整源码附录；从第 2 章起的测试针对完整运行时；
- 第 1、2、5 章的示例小节直接写出 `scenarios/` 源文件；每章的“测试”小节直接写出 `test/` 源文件；没有章末代码附录；
- 正文里用于说明演进过程的短小示意块不参与 tangle；
- 仅维护 `articles/*.md`。工具本身的检查在 `tools/tangle.test.ts`。

## 实现范围

- `ctx.effect()` 支持同步函数与同步 generator；
- 插件通过字符串数组 `inject` 声明依赖，通过 `ctx.get(key)` 访问 service；
- 子 fiber 先于父 fiber 的 effects 清理；
- 提供冲突在执行 `ctx.provide()` 时检查；
- `committed` 视图按 service key 记录 provider id。

隔离作用域、配置更新、事件系统、provider 接口版本校验和异步 effect 属于真实 Cordis 的扩展。

## 事实基准

除非文中另注，mini-cordis 的对照以如下 baseline 为准：dsh `0.2.3-alpha.4`（commit `da0d9842537f4ce472691d53ad9467eaa5a0b0a8`），内嵌 `@deepseek-ai/cordis` `4.2.0-alpha.3`。

相关实现位置：

- [`vendor/cordis/src/fiber.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/fiber.ts)
- [`vendor/cordis/src/reflect.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/reflect.ts)
- [`vendor/cordis/src/registry.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/registry.ts)
- [`packages/core/tools/src/index.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/packages/core/tools/src/index.ts)
