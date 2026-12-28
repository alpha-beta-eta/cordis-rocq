# mini-cordis

以 mini-cordis 为主线的科普系列，用 TypeScript 从零写一个能热替换插件的插件运行时；运行时由正文里的命名片段组装，附录给出它与真实 Cordis / dsh 实现位置的对应表。

读者不需要预先了解 Cordis 或插件框架。第 0 章说明 harness 为什么影响模型表现、Cordis 要解决什么问题，以及什么样的 harness 不需要这些机制；第 1–13 章分四个阶段把运行时写出来；附录给出真实实现对应。

## 结构

- `articles/`：第 0–13 章，参考 *Write Yourself a Scheme in 48 Hours* 的节奏写成；示例、测试和运行时命名片段直接写在对应章节里；
- `articles/appendix-mapping.md`：真实 Cordis / dsh 实现位置到 mini-cordis 的对应表，每条对应都指向已经讲过的章节；
- `tools/tangle.ts`：按位置展开的 tangler，把正文代码块写成源码（规则见下文“文学编程”）；
- `src/`、`scenarios/`、`test/`：由 `articles/*.md` 生成的产物。

## 四个阶段

运行时分四个阶段长大，每个阶段是一个能独立运行的文件。每章的测试只导入它所在阶段的文件，练习也只需要改这个文件：

| 文件 | 章节 | 新增能力 | 根块所在 |
|---|---|---|---|
| `src/mini.ts` | 1 | effect 与卸载 | 第 1 章 |
| `src/effects.ts` | 2–5 | fiber 树、逆序清理（子插件也是 effect）、generator、失败回滚 | 第 5 章末尾 |
| `src/services.ts` | 6–9 | service、依赖等待、`committed` 视图、provider 替换、退出顺序 | 第 9 章末尾 |
| `src/runtime.ts` | 10–13 | 异步加载与取消、`ctx.inject` | 第 13 章末尾 |

后一阶段沿用前一阶段的命名片段，变化的部分在后面的章节用 `.redefine` 改写或用 `.append` 追加：例如 `#fiber/schedule` 在第 2 章定义，第 6、10 章各改写一次；`#runtime/members` 在第 6 章追加 service 相关的成员。`#fiber/teardown`、`#fiber/spawn` 等不变的片段三个阶段共用。

## 运行方式

只需要 Node 22.18 或更新版本（直接运行 `.ts`；`nixpkgs#nodejs_22` 满足）。`npm test` 会先生成源码，再运行所有章节测试：

```sh
cd mini-cordis
nix shell nixpkgs#nodejs_22 -c npm test
```

手动生成并只跑某一章：

```sh
nix shell nixpkgs#nodejs_22 -c sh -c 'node tools/tangle.ts && node --test test/02-order.test.ts'
```

Node 运行 `.ts` 时只是去掉类型注解，不做类型检查。类型检查用 Deno（不需要安装 npm 依赖）：

```sh
nix shell nixpkgs#nodejs_22 nixpkgs#deno -c npm run typecheck
```

它覆盖 tangler 和全部生成文件（`tools/`、`src/`、`scenarios/`、`test/`）。

## 章节目录

| 章 | 文章 | 测试 | 内容 |
|---|---|---|---|
| 0 | `articles/00-harness.md` | — | harness 的作用、Cordis 动机、什么样的 harness 不需要这些机制 |
| 1 | `articles/01-effect.md` | `test/01-effect.test.ts` | 起步版本 `src/mini.ts`：`effect` 交出 disposer，卸载时执行 |
| 2 | `articles/02-order.md` | `test/02-order.test.ts` | 逆序撤销、fiber 树、子插件作为 effect |
| 3 | `articles/03-failure.md` | `test/03-failure.test.ts` | 初始化失败回滚、generator 逐步 yield、异步回滚的取舍 |
| 4 | `articles/04-observe.md` | `test/04-observe.test.ts` | 只比较可观察结果、quiet 状态 |
| 5 | `articles/05-independence.md` | `test/05-independence.test.ts` | 各撤各的：身份、登记、冲突回滚；`src/effects.ts` 根块 |
| 6 | `articles/06-service.md` | `test/06-service.test.ts` | `provide` / `inject`，等待依赖 |
| 7 | `articles/07-provider-swap.md` | `test/07-provider-swap.test.ts` | provider A 换成 B，consumer 停用并重载 |
| 8 | `articles/08-exit-order.md` | `test/08-exit-order.test.ts` | 先撤 service，consumer 清理完 provider 再关闭 |
| 9 | `articles/09-convergence.md` | `test/09-convergence.test.ts` | 同步插件的安装顺序不影响最终可观察状态；`src/services.ts` 根块 |
| 10 | `articles/10-async.md` | `test/10-async.test.ts` | 异步加载、过期取消、随机延迟下的顺序无关性 |
| 11 | `articles/11-child-fiber.md` | `test/11-child-fiber.test.ts` | `ctx.inject` 与生命周期粒度 |
| 12 | `articles/12-boundaries.md` | `test/12-boundaries.test.ts` | `ctx.get` 快照、错误 disposer、循环依赖、emission |
| 13 | `articles/13-dsh.md` | `test/13-dsh.test.ts` | 回到 dsh 场景：替换 `tools` provider，包括 tool 调用执行中的替换；`src/runtime.ts` 根块 |

## 文学编程

文章用一个自带的小工具 `tools/tangle.ts` 做 noweb 风格的 tangle，只依赖 Node。代码块沿用 Pandoc 的 fenced code 属性：带 `file=` 的块是输出文件的根，带 `#名字` 的块定义命名片段，普通代码块只用于文章说明。

````markdown
``` {.ts #greet}
const greet = 'hello'
```

``` {.ts file=src/example.ts}
<<greet>>
```
````

| 写法 | 含义 |
|---|---|
| `{.ts #名字}` | 第一次定义片段；同名片段再次出现而不带下面的标记时报错 |
| `{.ts #名字 .redefine}` | 从这里开始，用新内容替换这个片段 |
| `{.ts #名字 .append}` | 从这里开始，在这个片段后面追加（各部分之间空一行） |
| `{.ts file=路径}` | 根块：展开后写入目标文件；同一路径的多个根块按出现顺序拼接 |
| 单独一行的 `<<名字>>` | 在根块或片段里引用一个片段，保留引用处的缩进 |

关键规则是**按位置展开**：`articles/*.md` 按文件名的数字顺序读取，根块展开时使用的是**它所在位置之前**的片段定义，后面的 `.redefine`/`.append` 不会影响它。这就是三个阶段文件能共用片段名的原因：例如 `#fiber/schedule` 在第 2 章定义、第 6 章和第 10 章各改写一次，第 5、9、13 章末尾的根块分别得到当时的版本。

tangler 在写出任何文件之前检查以下错误，有任何一项就不写出：

- 引用了在此位置之前尚未定义的片段，或循环引用；
- 同名片段重复定义而没有标 `.redefine`/`.append`，或对不存在的片段使用这两个标记；
- 某个片段定义没有被任何根块用到（被后来的 `.redefine` 覆盖前也没有人用的旧版本同样算）；
- 输出路径不在 `src/`、`scenarios/`、`test/` 之下，目标是符号链接，或经符号链接指到所在输出目录之外；
- 两个输出路径一个是另一个的上级目录，或者磁盘上已有的目标不是普通文件、上级不是目录；
- 带 `#名字` 或 `file=` 的代码块没有标 `.ts`、被缩进（例如写在列表项里），或者代码块没有闭合。

围栏按 CommonMark 的规则匹配：开头和结尾最多缩进三个空格，结尾必须是与开头同一种字符（`` ` `` 或 `~`）、长度不少于开头的围栏。所以像本节开头那样，用四个反引号包住的语法示例不会被展开。换行符支持 LF 和 CRLF。清理旧文件时，清单里不在上述三个目录下的路径会被跳过。

生成文件不手工维护。tangler 只改写内容有变化的文件，每个文件先写临时文件再改名。全部写完后，按 `.tangle-manifest.json` 里上次生成的文件列表删掉不再生成的旧文件，以及因此变空的子目录。手动生成：

```sh
nix shell nixpkgs#nodejs_22 -c node tools/tangle.ts
```

三个阶段文件的根块分别在第 5、9、13 章的末尾，也就是每个阶段的最后一章。第 1 章的 `src/mini.ts` 直接写在章内；第 1、2、5 章的示例小节写出 `scenarios/` 源文件，每章的“测试”小节写出 `test/` 源文件。

## 实现范围

- `ctx.effect()` 支持同步函数与同步 generator；
- disposer 抛错后继续执行剩余清理，最后把第一个错误抛给调用方；
- 子插件登记为父 fiber 的一条 effect，与其他 effect 按登记的逆序清理；
- 同步 `apply` 抛错时，回滚全部同步则 `plugin()` 抛出原始错误，回滚含异步 disposer 则只记入 `runtime.errors`（第 3 章）；
- 插件通过字符串数组 `inject` 声明依赖，通过 `ctx.get(key)` 访问 service；
- 提供冲突在执行 `ctx.provide()` 时检查；
- `committed` 视图按 service key 记录激活时的 `ServiceRecord`。

隔离作用域、配置更新、事件系统、provider 接口版本校验和异步 effect 属于真实 Cordis 的扩展。

## 事实基准

除非文中另注，mini-cordis 的对照以如下基准为准：dsh `0.2.3-alpha.4`（commit `da0d9842537f4ce472691d53ad9467eaa5a0b0a8`），内嵌 `@deepseek-ai/cordis` `4.2.0-alpha.3`。

相关实现位置：

- [`vendor/cordis/src/fiber.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/fiber.ts)
- [`vendor/cordis/src/reflect.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/reflect.ts)
- [`vendor/cordis/src/registry.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/vendor/cordis/src/registry.ts)
- [`packages/core/tools/src/index.ts`](https://github.com/deepseek-ai/deepseek-harness/blob/da0d9842537f4ce472691d53ad9467eaa5a0b0a8/packages/core/tools/src/index.ts)
