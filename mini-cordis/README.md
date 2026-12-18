# mini-cordis

以 mini-cordis 为主线的科普系列，用 TypeScript 从零写一个能热替换插件的插件运行时，并逐项对照真实 Cordis 与 dsh。

## 结构

- `articles/`：第 1–13 章，按 *Write Yourself a Scheme in 48 Hours* 的节奏写成；每章末尾附有该章示例模块与测试的 tangle 源码；
- `articles/appendix-runtime.md`：最终 `src/runtime.ts` 的完整 tangle 源码；
- `tools/tangle.ts`：仓库内的轻量文学编程 tangle 工具；
- `tools/tangle.test.ts`：tangle 工具自身的测试；
- `src/`、`scenarios/`、`test/`：由 `articles/*.md` 生成的产物，已加入 `.gitignore`，不手工维护。

## 运行

需要 Node 22（本环境没有全局 Node 时用 nix）。`npm test` 会先 tangle 再运行所有测试：

```sh
cd mini-cordis
nix shell nixpkgs#nodejs_22 -c npm test
```

手动生成并只跑某一章：

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts --root . articles/*.md && node --test test/02-order.test.ts'
```

## 章节

| 章 | 文章 | 测试 | 内容 |
|---|---|---|---|
| 1 | `articles/01-effect.md` | `test/01-effect.test.ts` | `effect` 交出 disposer，卸载时执行 |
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

## 文学编程（文档即代码）

`tools/tangle.ts` 用标准 Markdown 代码块和 HTML 注释指令，把文章里的代码块抽取成真实文件：

````markdown
<!-- tangle: versions/ch01/src/runtime.ts -->
```ts
export class Context { ... }
```
````

- 紧密写在代码块前的 `<!-- tangle: <目标路径> -->` 表示该块要被写入目标文件；没有指令的代码块只作为文章里的示意。
- 多个块指向同一个目标时，按文中出现顺序拼接，块之间空一行。
- `<!-- tangle-chunk: <名字> -->` 定义命名片段，在任意 tangle 块中单独一行写 `<<名字>>` 会展开它；引用处的前导缩进会加到片段每一行上。片段可以嵌套，循环引用和缺失片段会报错。
- 目标路径必须是相对路径，不能逃出 `--root`。

命令：

```sh
node tools/tangle.ts --root . articles/*.md           # 写出 src/、scenarios/、test/
node tools/tangle.ts --check --root . articles/*.md  # CI 检查产物与 Markdown 源是否同步
```

当前迁移状态：

- 第 1–13 章末尾的“本章示例与测试源码 / 本章测试源码”分别生成 `scenarios/` 和 `test/`；
- `articles/appendix-runtime.md` 生成完整的 `src/runtime.ts`；
- 正文里的其他代码块是逐步讲解用的片段，不参与 tangle；
- 生成产物不提交，只维护 `articles/*.md`。工具本身的检查在 `tools/tangle.test.ts`。

## 对真实实现的简化

mini-cordis 是教学模型，不追求 API 全兼容。主要简化：

- `ctx.effect()` 只接受同步函数和同步 generator，不支持返回 Promise 或异步迭代器的 effect；
- 插件用字符串数组声明 `inject`，用 `ctx.get(key)` 访问 service，不实现 `ctx.tools` 属性代理、隔离作用域、配置更新和事件系统；
- 子 fiber 统一先于父 fiber 的 effects 清理，而真实 Cordis 中它是父 fiber 的一个 effect；
- 提供冲突在 `ctx.provide()` 执行时发现，不在安装前预检；
- 没有依赖环检测，没有 provider 接口版本校验；
- `committed` 视图只按 service key 记录 provider id，不复刻真实 Cordis 的完整 epoch/配置机制。

## 事实基准

除非文中另注，mini-cordis 的对照以 `../draft.md` 的 baseline 为准：dsh `0.2.3-alpha.4`（commit `da0d9842537f4ce472691d53ad9467eaa5a0b0a8`），内嵌 `@deepseek-ai/cordis` `4.2.0-alpha.3`。

相关实现位置：

- [`vendor/cordis/src/fiber.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/fiber.ts)
- [`vendor/cordis/src/reflect.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/reflect.ts)
- [`vendor/cordis/src/registry.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/registry.ts)
- [`packages/core/tools/src/index.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/packages/core/tools/src/index.ts)
