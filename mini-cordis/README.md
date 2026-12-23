# mini-cordis

以 mini-cordis 为主线的科普系列，用 TypeScript 从零写一个能热替换插件的插件运行时；运行时由正文里的命名片段组装，附录给出它与真实 Cordis / dsh 实现位置的对应表。

读者不需要预先了解 Cordis 或插件框架。第 0 章说明 harness 为什么影响模型表现、Cordis 要解决什么问题、dsh 做了哪些不同选择，以及其他 harness 为什么采用别的设计边界；第 1 章先给出一个可直接运行的起步版本；第 2–13 章逐项解释完整运行时的机制；附录给出真实实现对应。

## 结构

- `articles/`：第 0–13 章，参考 *Write Yourself a Scheme in 48 Hours* 的节奏写成；示例、测试和运行时命名片段直接写在对应章节里；
- `articles/appendix-mapping.md`：真实 Cordis / dsh 实现位置到 mini-cordis 的对应表，每条对应都指向已经讲过的章节；
- `entangled.toml`：Entangled 的 tangle 配置；
- `src/mini.ts`：第 1 章可独立运行的起步版本；
- `src/`、`scenarios/`、`test/`：由 `articles/*.md` 生成的产物。

## 运行方式

需要 Node 22 和 Entangled。`npm test` 会先用 Entangled 生成源码，再运行所有章节测试：

```sh
cd mini-cordis
nix shell nixpkgs#nodejs_22 nixpkgs#entangled -c npm test
```

手动生成并只跑某一章：

```sh
nix shell nixpkgs#nodejs_22 nixpkgs#entangled -c sh -c 'entangled tangle && node --test test/02-order.test.ts'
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
| 8 | `articles/08-exit-order.md` | `test/08-exit-order.test.ts` | consumer 清理完，provider 再关闭 |
| 9 | `articles/09-convergence.md` | `test/09-convergence.test.ts` | 安装顺序不影响最终可观察状态 |
| 10 | `articles/10-async.md` | `test/10-async.test.ts` | 异步加载与途中环境变化 |
| 11 | `articles/11-child-fiber.md` | `test/11-child-fiber.test.ts` | 子 fiber 与生命周期粒度 |
| 12 | `articles/12-boundaries.md` | `test/12-boundaries.test.ts` | `ctx.get` 快照、错误 disposer、循环依赖、emission |
| 13 | `articles/13-dsh.md` | `test/13-dsh.test.ts` | 回到 dsh 场景，替换 `tools` provider |

## 文学编程

文章用 [Entangled](https://entangled.github.io/) 做 noweb 风格的 tangle。代码块沿用 Pandoc 的 fenced code 属性：带 `file=` 的块写入目标文件，带 `#名字` 的块定义命名片段，普通代码块只用于文章说明。

````markdown
``` {.ts file=src/example.ts}
const answer = 42
```
````

- `file=<路径>`：把代码块写入目标文件；同一目标名下的多个块按出现顺序拼接。
- `#<名字>`：定义命名片段；在代码块中用单独一行的 `<<名字>>` 引用它，可以跨文件引用、拼接重复定义，并保留引用处的缩进。
- 片段本身不会写出文件；只有带 `file=` 的块是输出文件的根。想让一个文件由多个片段组成，在根块里按需要的顺序列出 `<<片段>>` 即可。

`entangled.toml` 把 `articles/*.md` 设为输入，并为 Entangled 注册 TypeScript 语言；`annotation = "naked"` 让生成的源码不带来源注释。生成文件不手工维护，命令为：

```sh
nix shell nixpkgs#entangled -c entangled tangle
```

`articles/01-effect.md` 的 `#runtime` 根块写出 `src/runtime.ts`：它引用后续章节讲解的命名片段（如第 2 章的 `#runtime/header`、第 3 章的 `#fiber/effect`、第 11 章的 `#context/base`）。这样文件顺序由根块决定，片段可以按讲解顺序出现在文章里；这些代码块既显示在正文里，也参与生成。第 1、2、5 章的示例小节写出 `scenarios/` 源文件，每章的“测试”小节写出 `test/` 源文件。所有生成源码都来自正文代码块；`.entangled/` 与生成目录均已忽略。如果删除了生成目录，或 Entangled 报出 undead / 冲突，先删掉 `.entangled/` 再运行 tangle。

## 实现范围

- `ctx.effect()` 支持同步函数与同步 generator；
- disposer 抛错后继续执行剩余清理，最后把第一个错误抛给调用方；
- 插件通过字符串数组 `inject` 声明依赖，通过 `ctx.get(key)` 访问 service；
- 子 fiber 先于父 fiber 的 effects 清理；
- 提供冲突在执行 `ctx.provide()` 时检查；
- `committed` 视图按 service key 记录 provider id。

隔离作用域、配置更新、事件系统、provider 接口版本校验和异步 effect 属于真实 Cordis 的扩展。

## 事实基准

除非文中另注，mini-cordis 的对照以如下基准为准：dsh `0.2.3-alpha.4`（commit `da0d9842537f4ce472691d53ad9467eaa5a0b0a8`），内嵌 `@deepseek-ai/cordis` `4.2.0-alpha.3`。

相关实现位置：

- [`vendor/cordis/src/fiber.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/fiber.ts)
- [`vendor/cordis/src/reflect.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/reflect.ts)
- [`vendor/cordis/src/registry.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/registry.ts)
- [`packages/core/tools/src/index.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/packages/core/tools/src/index.ts)
