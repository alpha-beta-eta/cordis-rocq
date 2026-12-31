# mini-cordis

以 mini-cordis 为主线的科普系列，用 TypeScript 从零写一个能热替换 plugin 的 plugin runtime；runtime 由正文里的命名片段组装，附录给出它与真实 Cordis / dsh 实现位置的对应表。

读者不需要预先了解 Cordis 或 plugin 框架。第 0 章说明 harness 为什么影响模型表现、Cordis 要解决什么问题，以及什么样的 harness 不需要这些机制；第 1–13 章一章一章把 runtime 写出来；附录给出真实实现对应。

## 结构

- `articles/`：第 0–13 章，参考 *Write Yourself a Scheme in 48 Hours* 的节奏写成；示例、测试和 runtime 命名片段直接写在对应章节里；
- `articles/appendix-mapping.md`：真实 Cordis / dsh 实现位置到 mini-cordis 的对应表，每条对应都指向已经讲过的章节；
- `tools/tangle.ts`：按位置展开的 tangler，把正文代码块写成源码（规则见下文“文学编程”）；
- `src/`、`scenarios/`、`test/`：由 `articles/*.md` 生成的产物。

## 每章的文件

runtime 一章一章长大。每个改动 runtime 的章节写完，都得到一个能独立运行的文件，本章的测试导入它；不改 runtime 的第 4、5、9、12、13 章，测试导入此前最近一章的文件：

| 文件                      | 章  | 本章新增                                                      | 被哪些章的测试使用 |
|---------------------------|-----|---------------------------------------------------------------|--------------------|
| `src/01-effect.ts`        | 1   | effect 与卸载                                                 | 1                  |
| `src/02-order.ts`         | 2   | fiber 树、逆序清理（子 plugin 也是 effect）、generator effect | 2                  |
| `src/03-failure.ts`       | 3   | 失败回滚                                                      | 3–5               |
| `src/06-service.ts`       | 6   | service、依赖等待、`committed` 记录                           | 6                  |
| `src/07-provider-swap.ts` | 7   | 比对 `committed`、provider 替换、停用（`deactivate`）         | 7                  |
| `src/08-exit-order.ts`    | 8   | 退出顺序                                                      | 8、9               |
| `src/10-async.ts`         | 10  | 异步加载与取消                                                | 10                 |
| `src/11-child-fiber.ts`   | 11  | `ctx.inject`；完整实现                                        | 11–13             |

从第 2 章起，文件由命名片段组装：第 2 章定义骨架 `#module`，此后每个改动 runtime 的章节末尾用一行 `<<module>>` 根块写出本章的文件。后面章节用 `.redefine` 改写、用 `.append` 追加片段，例如 `#fiber/schedule` 在第 2 章定义，第 6、10 章各改写一次；新的方法追加到 `#fiber/members`、`#fiber/exit`、`#context/members` 等片段。有几处方法先写一个简化版，后面的章节再改写：第 2 章的 `#failSync()` 不回滚（第 3 章补上），第 6 章的 `onServiceChange()` 只处理 `waiting`（第 7 章补上），第 7 章的 `deactivate()` 不先撤 service（第 8 章补上）。

## 运行方式

只需要 Node 22.18 或更新版本（直接运行 `.ts`）。`npm test` 会先生成源码，再运行所有章节测试：

```sh
cd mini-cordis
npm test
```

手动生成并只跑某一章：

```sh
node tools/tangle.ts && node --test test/02-order.test.ts
```

Node 运行 `.ts` 时只是去掉类型注解，不做类型检查。类型检查用 Deno（不需要安装 npm 依赖，需要先装好 `deno`）：

```sh
npm run typecheck
```

它会先重新生成一次源码，再检查 tangler 和全部生成文件（`tools/`、`src/`、`scenarios/`、`test/`）。

生成整本书的 PDF（pandoc + XeLaTeX，字体用 TeX Live 自带的 Fandol 和 DejaVu，首次运行会下载完整的 TeX Live）：

```sh
./build-pdf.sh            # 输出 mini-cordis.pdf
./build-pdf.sh out.pdf    # 指定输出文件
```

做练习时可以直接改生成的文件，再只运行 `node --test test/NN-*.test.ts`；不要先运行 tangle（`npm test` 也会先 tangle），它会用文章里的代码覆盖你的改动。

## 章节目录

| 章  | 文章                           | 测试                            | 内容                                                             |
|-----|--------------------------------|---------------------------------|------------------------------------------------------------------|
| 0   | `articles/00-harness.md`       | —                              | harness 的作用、Cordis 动机、什么样的 harness 不需要这些机制     |
| 1   | `articles/01-effect.md`        | `test/01-effect.test.ts`        | 起步版本 `src/01-effect.ts`：`effect` 交出 disposer，卸载时执行  |
| 2   | `articles/02-order.md`         | `test/02-order.test.ts`         | 逆序撤销、fiber 树、子 plugin 作为 effect、generator effect      |
| 3   | `articles/03-failure.md`       | `test/03-failure.test.ts`       | 初始化失败回滚、generator 中途失败时的回滚、异步回滚的取舍       |
| 4   | `articles/04-observe.md`       | `test/04-observe.test.ts`       | 只比较可观察结果、quiet 状态                                     |
| 5   | `articles/05-independence.md`  | `test/05-independence.test.ts`  | 各撤各的：identity、注册、冲突回滚                               |
| 6   | `articles/06-service.md`       | `test/06-service.test.ts`       | `provide` / `inject`，等待依赖                                   |
| 7   | `articles/07-provider-swap.md` | `test/07-provider-swap.test.ts` | provider A 换成 B，consumer 停用并重载                           |
| 8   | `articles/08-exit-order.md`    | `test/08-exit-order.test.ts`    | 先撤 service，consumer 清理完 provider 再关闭                    |
| 9   | `articles/09-convergence.md`   | `test/09-convergence.test.ts`   | 同步 plugin 的安装顺序不影响最终可观察状态                       |
| 10  | `articles/10-async.md`         | `test/10-async.test.ts`         | 异步加载、过期取消、随机延迟下的顺序无关性                       |
| 11  | `articles/11-child-fiber.md`   | `test/11-child-fiber.test.ts`   | `ctx.inject` 与生命周期粒度                                      |
| 12  | `articles/12-boundaries.md`    | `test/12-boundaries.test.ts`    | `ctx.get` 快照、错误 disposer、循环依赖、emission                |
| 13  | `articles/13-dsh.md`           | `test/13-dsh.test.ts`           | 回到 dsh 场景：替换 `tools` provider，包括 tool 调用执行中的替换 |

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

| 写法                    | 含义                                                                              |
|-------------------------|-----------------------------------------------------------------------------------|
| `{.ts #名字}`           | 第一次定义片段；同名片段再次出现而不带下面的标记时报错                            |
| `{.ts #名字 .redefine}` | 从这里开始，用新内容替换这个片段                                                  |
| `{.ts #名字 .append}`   | 从这里开始，在这个片段后面追加（各部分之间空一行）                                |
| `{.ts file=路径}`       | 根块：展开后写入目标文件；同一路径的多个根块按出现顺序拼接                        |
| 单独一行的 `<<名字>>`   | 在根块或片段里引用一个片段；片段内容按引用处的缩进整体缩进，片段本身从第 0 列写起 |

关键规则是**按位置展开**：`articles/*.md` 按文件名的数字顺序读取，根块展开时使用的是**它所在位置之前**的片段定义，后面的 `.redefine`/`.append` 不会影响它。这就是每章的文件能共用同一个骨架的原因：例如 `#fiber/schedule` 在第 2 章定义、第 6 章和第 10 章各改写一次，每章末尾的根块得到的都是那一章写完时的版本。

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
npm run tangle
```

第 1 章的 `src/01-effect.ts` 在“可运行的起步版本”小节末尾组装；第 2、3、6、7、8、10、11 章的“完整的 `src/...`”小节写出本章的 `src/` 文件；`scenarios/` 下的 `tools.ts`、`connection.ts`、`settings.ts` 分别由第 1、2、5 章正文里的代码块写出；第 1–13 章的测试根块集中在 `articles/appendix-tests.md`，写出 `test/` 源文件。

## 实现范围

- `ctx.effect()` 支持同步函数与同步 generator；
- disposer 报错后继续执行剩余清理，最后把第一个错误抛给调用方；
- 子 plugin 注册为父 fiber 的一条 effect，与其他 effect 按注册的逆序清理；
- 同步 `apply` 报错时，回滚全部同步则 `plugin()` 抛出原始错误，回滚含异步 disposer 则只记入 `runtime.errors`（第 3 章）；
- plugin 通过字符串数组 `inject` 声明依赖，通过 `ctx.get(key)` 访问 service；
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
