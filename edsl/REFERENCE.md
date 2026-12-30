# 插件 EDSL 参考手册

本文逐条列出 EDSL 的形式、每个形式在什么时候检查什么、运行时做什么。入门先读 [TUTORIAL.md](TUTORIAL.md)；
设计的来由和每个特性的实测记录在 [EDSL.md](EDSL.md)，本文只写结论，并在各条后面注明出处的小节。

本文写的是 Racket 前端（`racket/lang.rkt`）。OCaml 前端（`ocaml/`）实现同一个签名，对同一组插件生成逐字相同的
`.ast`、`.analysis` 与 `.js`，表层写法不同，这里不写。

记法：`k` 是键名，`x` 是绑定名，`e` 是表达式（第 4 节），`s` 是语句（第 3 节），`…` 表示可以重复。

## 1. 文件与工具链

### 1.1 插件模块

插件写在一个 Racket 模块里，第一行指向语言模块：

```racket
#lang s-exp "../racket/lang.rkt"
```

路径相对这个文件。仓库外的插件写 `#lang cordis-edsl`，用 `pack.mjs` 生成（第 1.4 节）。模块顶层只能写下面几种形式，模块里拿不到 Racket 的 `if`、`set!`、`require` 和函数应用：

| 形式 | 作用 |
|---|---|
| `(define-plugin 名字 选项 … 语句 …)` | 定义一个插件（第 2 节） |
| `(define-template (t 参数 …) 语句 …)` | 语句模板（第 3.7 节） |
| `(define-plugin-template (t 参数 …) #:name (片段 …) 选项与语句 …)` | 插件模板（第 3.7 节） |
| `(define-literal 名字 (字面量 …))` | 字面量表，给 `for-literal` 用 |
| `(for-literal ([m 表]) 顶层形式 …)`、`(case-literal v [(字面量 …) 顶层形式 …] … [else …])` | 生成时按字面量展开顶层形式 |

模块导出 `plugins`（按定义次序、只含当前平台要生成的插件）和每个插件的名字。

### 1.2 生成

在 `racket/` 下运行：

```sh
racket gen.rkt <插件模块> [linux|win32|darwin]
```

对模块里的插件跑三个解释（分析、初始 AST、JS 生成），写出 `out/racket/<模块名>[.<平台>].*`：

| 文件 | 内容 |
|---|---|
| `.analysis` | 分析器的原始报告：每个插件一行（路径数、最长路径、读写的键、spawn），以及链接期的秩、环、并列 |
| `.report` | 同一份报告写成作者的话，带 `define-plugin` 的 `文件:行`（`explain.rkt`） |
| `.ast` | 初始 AST，与 Rocq 的 `Prog` 一一对应；链接期检查、证书、波及诊断、升级检查都读它 |
| `.js`、`.js.map` | 生成的插件，调用运行时 `runtime/rt.js`；source map 指回 EDSL 源码 |

分析或链接期有错误时不生成 JS，错误打到标准错误，退出码为 1。不给平台时按 linux 生成，文件名不带平台。

### 1.3 其他工具

都在 `edsl/` 下运行，读生成的文件：

| 命令 | 作用 | 出处 |
|---|---|---|
| `node ../checker/link/cli.mjs check --conflicts warn out/racket/X.ast` | 链接期检查：秩、`Covers`、provide 不相交 | edsl/EDSL.md 15 |
| `node cert.mjs out/racket/X.ast` | 契约证书：每个插件满足前提格里的哪些原子、到达哪个保证点 | edsl/EDSL.md 15 |
| `node reach.mjs out/racket/X.ast` | 波及范围：改了某个组件会重启谁、至多几次、步数界 | edsl/EDSL.md 19 |
| `node upgrade.mjs 旧.ast 新.ast` | 升级检查：逐个插件判定不变、同形状、只差私有步、要重启 | edsl/PERSIST.md 4 |
| `node lint.js out/racket/X.js …` | 载荷 lint（第 7.3 节） | edsl/PROTOTYPE.md 10.15 |
| `sh check.sh`（WSL） | 全部检查 | README.md |

### 1.4 打包成独立的 npm 包

```sh
node <edsl>/pack.mjs <项目目录> [--out <目录>]     # 默认写到 <项目目录>/dist
```

项目可以在仓库外。起点是 `template/`：复制出去，`plugin.rkt` 以 `#lang cordis-edsl` 开头，载荷路径相对项目目录。打包要 `racket`
与 node 都在 PATH 上（Windows 上在 WSL 里跑）；collection `cordis-edsl` 由打包器临时登记，不改你的 Racket 设置，只有想在编辑器里打开文件时
才要自己登记一次（`raco link -n cordis-edsl <edsl>/racket`）。

打包时依次做：按各平台生成（全部检查照常）、契约证书、载荷 lint，任何一步不过都不写出，也不动上一次的输出。`package.json` 的 `edsl` 一项
可以写（都可省）：

| 字段 | 默认 | 含义 |
|---|---|---|
| `source` | `plugin.rkt` | 插件模块 |
| `root` | 项目目录 | 载荷路径相对的目录 |
| `entry` | 唯一没人 spawn 的插件 | 装进 Cordis 的根插件；有几个根插件时必须写 |
| `platforms` | 三个平台都生成 | `linux`、`win32`、`darwin` 的子集；各平台的程序相同时只留一份 |
| `files` | 无 | 载荷运行时读的别的文件（相对 `root`） |

写出的包自带运行时与端口表，不引用仓库；`BUILD.json` 记下用的是 EDSL 的哪个提交、支持哪几份 Cordis。`cordis.patch.yml` 用项目里的，没有就
按包名生成一行。在 `dist/` 里 `npm publish`，或以 `link:<dist>` 装进 dsh。

限制：

- 每个包各带一份运行时，两份之间不共用键。包里的插件依赖别的包导出的 EDSL 键时，打包器拒绝；宿主端口不受影响。一个包导出的键，别的包也看不到。
- 层目标（`dnsOrder`）的所有者在运行时里，两个包都写同一个层目标时不会合成一条链，各按各的撤销。打包器不查这一条。
- 载荷用到的 npm 包要写进 `dependencies`；`runtime`、`hosts`、`out`、`src` 这几个顶层目录名留给运行时。
- 只在 9.4.6 列出的 Cordis 上能跑，别的版本加载时拒绝。

## 2. `define-plugin`

```racket
(define-plugin 名字
  #:host 宿主            ; 可选
  #:platform (平台 …)    ; 可选
  #:inject (k …)
  #:optional (k …)
  #:late (k …)          ; 可选, 只有 Racket 版
  #:local (k …)
  #:provide (k …)
  #:export (k-或-[k 优先级] …)
  #:data 数据声明
  #:config ([字段 类型] [字段 类型 默认值] …)
  #:freer               ; 可选
  #:rewind              ; 可选
  语句 …)
```

选项都可省，次序随意，每个最多写一次。插件名在生成的 JS 里把 `-` 换成 `_`（`tools-host` 导出为 `tools_host`）。

| 选项 | 含义 | 规则 |
|---|---|---|
| `#:inject (k …)` | 必需依赖，都是导出名。缺一个插件就不开始加载 | |
| `#:optional (k …)` | 可选依赖，导出名。不在时照样加载；在场集变了就重新加载 | 层目标不能写在这里 |
| `#:late (k …)` | 调用期依赖：读到的是引用，只在载荷被调用时才取服务；它出现、消失、换实例都不重载，不在时照样加载（第 3.1 节）。只有 Racket 版 | 只能是能 `read` 的宿主端口，不能是层目标 |
| `#:local (k …)` | 私有依赖：祖先私有地提供的名字 | 端口不能写在这里 |
| `#:provide (k …)` | 私有地提供的键，只有本插件 spawn 出的子孙看得见 | 端口不能写在这里 |
| `#:export (k …)` | 提供并导出的键，别的插件可以依赖。可以写 `[k n]` 给优先级（非负整数，默认 0） | 端口不能写在这里 |
| `#:host 宿主` | 读 `hosts/<宿主>.json`，其中的键成为宿主端口（第 5 节） | |
| `#:platform (平台 …)` | 只在列出的平台上生成；平台名只能是 `linux`、`win32`、`darwin` | spawn 别的平台上的插件是链接期错误 |
| `#:data …` | 持久数据（第 3.5 节） | |
| `#:config (…)` | 条目配置的字段：类型同 `#:data`，没有默认值的必填；用 `(x <- read config)` 读（第 3.1 节）。只有 Racket 版 | 不能再声明名叫 `config` 的键；字段不能叫 `edslData`（留给持久数据） |
| `#:freer` | 声明插件用 freer 形式：`try`、`par`、`(read k #:wait)` 只能写在这样的插件里（edsl/PRINCIPLES.md P8）。这样的插件只在 fork 线上跑，通用线装插件时拒绝 | 没用到 freer 形式时照常生成，不算错 |
| `#:rewind` | 局部回卷（规则见 9.4.1）：依赖换了提供者时只撤到不再碰它的地方，再从那里续上。生成 freer 形式的 `body`（第 9.3 节）；也算声明了 `#:freer` | 可以与 `#:provide`、`#:export` 同用（2026-12-27 起）：回卷撤掉自己提供的东西，先等依赖者卸载，续上以后再提供。spawn 过的也回卷（同日起）：先处置子插件、等它移除，续上以后再 spawn。只有根插件回卷，被 spawn 的照常卸载 |

一个名字只能是一种依赖（`inject`、`optional`、`late`、`local` 之一），也只能是私有或导出之一；同一个列表里不能重复。

**导出名的解析（键卫生，edsl/PROTOTYPE.md 10.18）。** 一个导出名有几个提供者时，依赖者用优先级唯一最高的那个；它离开时换成
下一个，依赖者随之重新加载。最高优先级并列时谁都不生效，依赖者等到并列解除，这不算失败。子插件不自己挑导出名的
提供者，而是沿用父插件的选择，所以子插件依赖的导出名，父插件也要声明（否则链接期报错）。同一个插件的两个实例各有
各的私有键。

**并列的统一规则（edsl/PRINCIPLES.md P6）。** 几个提供者或几份贡献争同一个位置时，优先级唯一最高的胜出；最高并列时不替任何人做选择，
由谁接手看读者能不能处理冲突：同名贡献的读者读到冲突值（第 3.2 节），导出名的依赖者等到并列解除（上一段），层的所有者必须给出
实际值，按公开的规则（标记的字典序）决胜并报告并列（第 5 节）。哪一种都不让插件失败。

**宿主端口与 EDSL 键。** 写了 `#:host` 时，端口表里的名字是宿主端口，其余名字仍是 EDSL 自己的键。没写 `#:host` 的
插件，同名的键也是 EDSL 键。

## 3. 语句

插件体是语句序列，从上到下执行，走到末尾即启动完成（`done`）。每条语句是演算里的一步；能撤销的语句同时把逆压进
撤销栈，卸载、中途失败、放弃加载时按后进先出撤销。

运行期的语句分三类（edsl/PRINCIPLES.md P1）：

| 类 | 含义 | 语句 |
|---|---|---|
| 读 | 建立依赖，绑定一个冻结的值；读到的变了即重来 | `read`（第 3.1 节） |
| 贡献 | 对外产生效应，同时把逆压进撤销栈 | `provide`、`put`（3.2），`spawn`、`mount`（3.3），`on`、`each`（3.4），`resource`（3.6） |
| 控制 | 只决定走哪条路，自己不产生效应 | `when`、`if`、`try`、`loop`、`par`（3.7） |

不属于这三类的有三个，各有理由，也各有限定的位置：

- `emit`（3.4）：没有逆，事件发出去就收不回。事件本来是瞬时的；只投递给 Active 的 fiber，处理器连成的事件图无环（I3）。
- `update-data`（3.5）：效果是重启根，不入撤销栈。只能写在反应里（I3：启动程序里写会重启自己）。
- `fail`（3.4）：终止这条路，只能是序列的最后一条。

生成期的形式（3.8）展开完就没了，不算语句。

### 3.1 读

读只有一个形式：`(x <- read 来源 [策略])`（edsl/PRINCIPLES.md P2）。读即依赖：读到的东西变了，组件从读的那一步起重来
或整体重载（`#:late` 的键除外）。几种读的差别只在来源与缺席（或变化）时怎么办：

| 语句 | 含义 | 检查 |
|---|---|---|
| `(x <- read k)` | `k` 是必需依赖、私有依赖或自己提供的键：读它的冻结部分 F。`k` 在 `#:optional` 里：在场时是它的 F，缺席时是"缺席"，用 `(present? x)` 区分 | `k` 要声明过；自己提供的键要先 `provide` 再读（分析）；端口要标了 `read` |
| `(x <- read k #:wait)` | 加载中途等待（规则见 9.4.4）：可选依赖缺席时停在这里等它出现（不挡别的插件开始）。根插件（提供东西的、spawn 过的也是）上就地续上，只撤碰过 `k` 的项；别处整个重新加载。要求头部有 `#:freer` | `k` 要在 `#:optional` 里；不能写在 `par` 的分支里（分析） |
| `(x <- read k)`，`k` 在 `#:late` 里 | 得到一个调用期引用，只能写在 `js`、`resource` 的参数里（可以在其中的 `record`、`list` 里）。载荷用 `x.get()` 取此刻的服务（不在时 `undefined`），或用 `x.forward()` 得到转发对象（每次访问属性时取，不在时抛 `unavailable`）。加载期间一律取不到，不管服务在不在。语法糖，展开成原语 `cell` 加一个依赖块（[PARTS.md](PARTS.md) 第 3 节） | 不能进 `if`、`field`、`present?`、`eq?`、`provide`、`put`、`emit`；不能在 `on`、`each`、`try`、`loop`、`par` 里读；一个键只读一次；不能带 `#:wait` |
| `(x <- read (world e))` | 向外部世界问请求 `e`，绑定回答 | 无 |
| `(x <- read (world e) #:live)` | 持续的外部读取：世界通知回答变了时重新问，变了即重载这个组件（edsl/PROTOTYPE.md 10.58） | 无 |
| `(x <- read entry)` | 所在作用域实例的条目（冻结） | 只能写在 `each` 与 `on #:scope` 的体里 |
| `(x <- read data)` | 根这一段生命的持久数据 | 插件要有 `#:data` |
| `(x <- read config)` | 本条目的配置，按 `#:config` 校验过、补了默认值的记录（冻结） | 插件有 `#:config` 时才是它；没有时 `config` 是普通的键名 |

可选依赖缺席时怎么办由头部的 `#:optional` 决定，读的地方只在要等的时候写 `#:wait`。2026-12-27 以前的写法 `read?`、`await`、
`ext`、`observe`、`(x <- entry)`、`(x <- data)` 在展开期报错并给出新写法。AST 与生成的 JS 照旧分 `read`、`read?`、`await`、`ext`、
`observe`、`entry`、`data`：它们是演算里不同的步。OCaml 版的组合子是带类型的宿主 API，照旧分开命名（`read_opt` 等的类型随键的种类不同）。

`read` 只读冻结部分 F，读不到别人的贡献；所以启动程序看不到共享状态，只能按读到的结果分支。

**外部读取（edsl/PROTOTYPE.md 10.20）。** 回答由运行时的世界给出（`new Manager({ world })`，适配层 `useWorld`）。一次运行里同一个
组件的同一个请求总得到同一个回答（运行时记住回答，拒绝也记住）；回答经结构化克隆后深冻结。外部拒绝即加载失败，种类
是 `external`，与程序自己的失败分开。要按新的外部状态重来，由编排者调用 `reconfigure`：重新问一遍，只重载回答变了的组件。

**条目配置。** 用户在条目的 `config` 里写的值，由 `#:config` 声明、`(x <- read config)` 读：

```racket
(define-plugin server
  #:config ([host string] [port int 8080] [tags (list string) (list)])
  (c <- read config)
  … (field c port) …)
```

- 字段不在，或者是 `null`，取默认值；没有默认值就是缺了。没声明的字段不管，结果里也没有。
- 不合声明时加载失败，种类是 `external`，一次列出全部问题，如 `config: host is missing (string); port must be int, got string`。
  只写值的种类，不写值：填错地方的可能是密钥。配置改对以后插件按新配置重来。
- 子插件读的是同一份条目配置，各自声明自己要的字段。
- 类型说不出的限制（非空、范围）仍由程序或载荷查。
- 它是外部读取的一种，AST 里是 `ext`，请求为 `{ kind: "pluginConfig", fields: [[名字, 类型, 默认值?], …] }`。适配层从条目取配置；
  rt.js 向 `world` 问 `{ kind: "pluginConfig" }`，要它交回整份配置，再校验。OCaml 版没有这个写法，可以直接问同样的请求。
- 单取一个字段的旧请求 `(read (world (record [kind "pluginConfig"] [name n])))` 照旧可用，不查类型。

世界能答什么由宿主决定。`runtime/world.js` 给出两种常用的（edsl/PROTOTYPE.md 10.57），dsh 的世界（`runtime/dsh.js`）都收：

| 请求 | 回答 |
|---|---|
| `(record [kind "file"] [path p] [as "text"/"json"])` | 文件的内容（UTF-8 文本，或解析后的 JSON）。`p` 是绝对路径或以 `~/` 开头；不存在答 `null`；相对路径、超过 1 MiB、不是普通文件、JSON 解析失败都拒绝 |
| `(record [kind "setting"] [ns 条目] [field "a.b"])` | 宿主设置里配置条目 `ns` 当前的值（密钥已脱敏），`field` 取其中一项；条目或字段不在答 `null`。dsh 上用 `#:live` 读时，配置一改就重新问 |
| `(record [kind "tools"] [prefix p])` | 只在 dsh 上：当前登记的工具名（去重排序），给了 `prefix` 只要以它开头的。用 `#:live` 读时随 `tools/change` 重新问 |
| `(record [kind "display"])`、`(record [kind "env"] [name n])` | 只在 dsh 上：有没有图形显示；环境变量的值（没有答 `null`） |
| `(record [kind "source"] [of h] [key k])` | 任何宿主：由资源句柄 `h` 背后的资源模块作答（`read(资源, key)`；`key` 可省）。模块给出 `subscribe(资源, key, notify)` 时，`#:live` 的读在它通知后重新问。资源释放后不再作答；`h` 不是资源模块的句柄、或模块没有 `read`，是程序错误（edsl/PROTOTYPE.md 10.61） |

`#:live` 读到的回答不要含自己的贡献：比如往 `tools` 登记工具的插件 `#:live` 地读整张工具表，每次重载都改变回答，永不停。
用 `prefix` 之类把自己排除在外。分析器查工具表这一种（I3）：`#:live` 地读 `(record [kind "tools"] …)` 的插件（或反应），它自己与它的反应往 `tools` 登记的工具名不能以 `prefix` 开头（没有 `prefix` 即都不能）；名字或 `prefix` 不是字面量、看不出来的也拒绝（反例 `racket/bad/live-self.rkt`）。世界的别的种类（文件、设置、资源）程序语句写不进去，只有载荷写得进，那属于第 6 节的相对保证。spawn 出的子插件登记的工具不算进去。

### 3.2 写与提供

| 语句 | 含义 | 检查 |
|---|---|---|
| `(provide k e)` | 提供键 `k`，冻结部分是 `e` 的值 | `k` 要在 `#:provide` 或 `#:export` 里；每条走到末尾的路径恰好提供每个声明的键一次（分析）；不能写在反应里；不能提供端口 |
| `(put k e)` | 往 `k` 放一份贡献（EDSL 键）或在宿主端口上登记一项 | `k` 要声明过；往可选依赖 put 要写在 `(when (present? x) …)` 里，`x` 由 `read` 读这个可选键（分析）；端口要能 put，值的字段要符合某种形状 |

`provide` 的逆是撤回绑定，`put` 的逆是按令牌撤回这一份贡献。值里的函数都包上可撤销的外壳：撤销对应的 `put` 或 `provide`
时外壳作废，宿主再调用即抛 `revoked`。

**EDSL 键上的贡献（edsl/PROTOTYPE.md 10.19，docs/extensions/CONTRIB.md）。** 一个 EDSL 键的服务值是冻结部分 F 加一个贡献的多重集。
贡献是 record，下面几个字段有约定，其余随意：

| 字段 | 含义 |
|---|---|
| `name` | 字符串；没有 `name` 的贡献只进多重集 |
| `public` | 布尔，默认 `#f`。私有名只给同一个贡献者的读者，公开名给所有人。私有的 `"ls"` 与公开的 `"ls"` 是两个名字 |
| `prio` | 非负整数，默认 0。同名时优先级最高的胜出，最高并列读到的是冲突（值，不让谁失败） |
| `when` | 守卫：同一个键上某些名字是否出现的谓词，见下 |
| `tag` | 不能写：标记由运行时按贡献者填，插件伪造不了 |

字段写成字面量时类型在展开期检查。守卫的语法：

```
g ::= #t | "名字"                       ; 公开名出现
    | (record [has "名字"] [public b])  ; public 默认 #t
    | (record [not g]) | (record [all (list g …)]) | (record [any (list g …)])
```

`resolve`、`chain` 只取决于存活贡献的多重集，与贡献的先后无关。守卫经过 `not` 成环时这些贡献都不生效，读到
`unstratified`（值，不是失败，分析器报成注意，edsl/PROTOTYPE.md 10.51）。

### 3.3 子插件

| 语句 | 含义 |
|---|---|
| `(spawn p)` | 起插件 `p` 的一个子 fiber。子 fiber 随父 fiber 卸载，先于父 fiber 更早的效应撤销 |
| `(spawn (片段 …))` | 按片段拼成的名字 spawn，给插件模板用（第 3.7 节） |
| `(part 名字 #:inject (k …) #:optional (k …) #:late (k …) 语句 …)` | 依赖块：就地写一个有自己依赖的子插件，体里直接用外面的变量。语法糖，展开成私有键、`provide` 与 `spawn`，子插件叫 `插件/名字`。外层从宿主端口读到的服务不能直接用，要在块里声明再读；不能写在 `on`、`each`、`loop`、`par`、`try` 里。目前只有 Racket 前端有；[PARTS.md](PARTS.md) 第 2 节 |
| `(mount p)` | 同 `spawn`，但子插件挂在所在作用域实例的上下文里（dsh 的 `agent.ctx.plugin`）：它自己解析依赖（不沿用父插件的选择，看不到祖先的私有提供），经端口登记的东西落在那个实例的服务上。只能写在 `each` 与 `on #:scope` 的体里，作用域要在端口表里标 `"mount": true`（dsh 只有 `agent`）；edsl/PROTOTYPE.md 10.59 |

子插件经 `#:local` 读祖先私有地提供的键。分析器要求子插件的每个私有依赖在每条 spawn 它的路径上都有祖先私有地提供；
依赖与 spawn 连成的图不能有环（链接期）。`mount` 的边计入这张图，但不算 spawn 路径：经它挂进去的子插件不能有 `#:local`，
父插件也不必声明它依赖的导出名。

### 3.4 事件与反应

| 语句 | 含义 | 检查 |
|---|---|---|
| `(on "ev" (x) s …)` | 挂一个处理器。插件 Active 时每收到一次 `ev`，起一个反应子 fiber 运行 `s …`，`x` 绑定事件载荷（冻结） | 体里不能 `provide` |
| `(on "ev" (x) #:scope 作用域 e s …)` | 带作用域的反应：子 fiber 还依赖作用域实例 `e`（可以用 `x`），实例与插件任一方结束即撤销。体里可以往该作用域的端口 put | 作用域要在宿主端口表的 `scopes` 里 |
| `(each 作用域 (x) s …)` | 按作用域现有的实例集合维持子 fiber，每个实例 `x` 一个。按电平而不是边沿：插件之后才装、早已出现的实例也有 | 同上 |
| `(emit "ev" e)` | 发出事件：每个 Active、挂了 `ev` 处理器的 fiber，每挂一次起一个反应子 fiber | 启动程序与反应里都能写 |
| `(fail "说明")` | 以这条说明失败，只能是序列的最后一条 | |

反应的效应挂在反应子 fiber 上，随插件卸载一并撤销。运行时只把事件投递给 Active 的 fiber；fiber 离开 Active 时，还没开始的
反应子 fiber 立即作废（edsl/EDSL.md 18）。发出者自己在加载，收不到自己的事件。处理器经 `emit` 与 `spawn` 连成的事件图
不能有环（证书的 B 查它）。合流定理不含反应：用了反应的插件，证书写成"合流（反应除外）"。

### 3.5 持久数据（edsl/PERSIST.md）

```racket
#:data ([字段 类型 默认值] …)   ; 根插件
#:data inherit                  ; 子插件：读祖先根的数据
```

类型是 `int`、`string`、`bool`、`(list string)`、`(list int)`；默认值写成字面量，列表写成 `(list v …)`，类型在展开期检查。

| 语句 | 含义 | 检查 |
|---|---|---|
| `(x <- read data)` | 读数据（冻结）。没写过时取默认值 | 要有 `#:data` |
| `(update-data [字段 e] …)` | 写数据 | 只能写在反应里；字段要声明过（`inherit` 的子插件由链接期查） |

写即更新：新数据按声明校验，不合类型的写被丢掉；与当前相同什么也不做；否则记下并重启根，新的一段生命读到新数据。
宿主一侧经 `Manager.writeData(id, patch)` 走同一条路。启动程序里读、运行时写而不重启的写法写不出来。

升级（换上插件的新版本）时，数据按字段名自动迁移：同名同型的字段带过去，其余取新版本的默认值，新版本没有的字段丢掉；
类型变了而丢掉旧值的字段列在 `upgrade` 返回值的 `lost` 里。迁移后校验不过就退回旧版本。`upgrade.mjs` 判定一次升级能否中途换、只差私有步还是要重启。

### 3.6 资源

| 语句 | 含义 |
|---|---|
| `(x <- resource "路径" e …)` | 用资源模块（载荷，第 7 节）获取一份资源，`x` 绑定不透明的句柄 |
| `(x <- resource 原语 e …)` | 用运行时的原语获取资源（第 6 节） |
| `(resource …)` | 同上，不要句柄 |

获取与它的逆一起入栈，卸载时释放。句柄是冻结的空对象，程序只能把它交给载荷（`js` 的参数、别的 `resource` 的参数），
或放进 `provide` 的值里交给子插件；载荷在构造时取到资源本身。资源释放之后句柄作废，再构造即抛错。用到句柄的 `put`
必然在 `resource` 之后入栈，所以闭包作废总在资源释放之前。释放失败时受管状态照常撤销，资源记为泄漏
（`Manager.resources()` 的 `leaked`），只作诊断。

资源模块的 `release` 是不是 `acquire` 的逆，是载荷义务，lint 不查（逃生口）；原语的逆由运行时给出。

### 3.7 控制

| 语句 | 含义 |
|---|---|
| `(when c s …)` | `c` 为真时执行 `s …`，然后接着往下 |
| `(if c (s …) (t …))` | 两个分支各是一个语句列表，外面要再套一层括号 |
| `(try (s …) (else h …))` | 局部 catch（规则见 9.4.2）：`s …` 中途失败（`fail`、操作失败）时撤到 try 之前，改走 `h …`；两条都走完接着往下。要求头部有 `#:freer`，插件生成 freer 形式的 `body`（第 9.3 节）。提供或导出名字的插件、反应里、spawn 过的插件里都能写，都接（edsl/FREER.md 22.5）；`par` 的分支里不能写（I4）。外部失败不接 |
| `(loop (x e) #:max n s …)` | 有界循环（edsl/FREER.md 第 24 节）：对列表 `e` 的每一项 `x` 走 `s …`，再接着往下。`n` 是正的整数常量；`e` 不是列表或长过 `n` 时程序失败（可被 `try` 接住）。循环里不能 `provide`（I1：零次的路径漏了，两次的提供两次） |
| `(par (s …) (t …) …)` | fiber 内的并发（规则见 9.4.3）：至少两个分支交错着走，全走完再往下；一个分支等外部回答时别的分支照走。分支里绑定的名字出不了分支。要求头部有 `#:freer`。提供名字的插件、反应里都能写(提供在走完时生效)；分支里不能写 `try`、`#:wait` 的读（I4）。分支失败时等在途的回答落地再失败 |

条件 `c` 是表达式。条件只能来自操作的结果和字面量：分析时两边都走，所以分析器能枚举每条到达末尾的路径。

### 3.8 生成期的形式

下面的形式在展开期做完，输出（AST、JS）里没有它们，展开出的语句照常过所有检查，报错附上展开栈（edsl/PRINCIPLES.md P7）。
它们不是演算里的步，第 3.1–3.7 节才是运行期的全部语句。

| 形式 | 含义 |
|---|---|
| `(platform-case [(平台 …) s …] … [else s …])` | 按生成的目标平台选一组语句；没有匹配的子句也没有 `else` 时生成失败。输出里没有分支 |
| `(for-literal ([m 表]) s …)` | 对字面量表逐个代入展开；表是 `define-literal` 的名字或写出的字面量列表 |
| `(case-literal v [(字面量 …) s …] … [else s …])` | 按生成时的字面量选一组语句 |
| `(t 实参 …)` | 调用语句模板，按语法代入展开 |

**模板（edsl/PROTOTYPE.md 10.50）。**

- `(define-template (t 参数 …) 语句 …)`：参数写成名字是一个表达式或名字；写成 `(b …)` 是语句块，实参要写成一个括号。
  模板体里的子形式后面跟 `…` 时，对其中的语句块参数逐项展开（同 `syntax-rules`）。卫生；不许递归，只能调用之前定义的模板。
- `(define-plugin-template (t 参数 …) #:name (片段 …) 选项与语句 …)`：顶层的 `(t 实参 …)` 展开成
  `(define-plugin 拼成的名字 选项与语句 …)`。
- `(literal-append 片段 …)`、`(literal-join 分隔 片段 …)`：拼成字符串字面量，片段是字符串、整数或名字（取名字的文字）。
- 语言自己的形式（`read`、`put`、`when`、`js` 等）不能用作模板、字面量表或参数的名字。

## 4. 表达式

| 表达式 | 含义 |
|---|---|
| 字符串、整数、`#t`、`#f` | 字面量 |
| `x` | `<-` 或 `on`、`each` 绑定的名字 |
| `(field e f)` | 取字段 `f` |
| `(record [f e] …)` | 记录 |
| `(list e …)` | 列表 |
| `(present? e)` | 可选依赖是否在场 |
| `(eq? a b)`、`(not a)` | 相等、否定 |
| `(js "路径" e …)` | 载荷闭包（第 7 节）：加载时只求值参数，宿主第一次调用时才构造 |
| `(literal-append …)`、`(literal-join …)` | 生成时拼成的字符串字面量 |

别的写法在展开期报错，报在写错的表达式上。操作的结果只能交给这些组合子，宿主语言看不到它们。

**载荷值进不了控制流。** `(js …)` 在加载时不运行任何载荷代码，它的值是一个函数，对它做条件判断只能得到常量
（真值恒为真，`eq?` 恒为假）。所以不需要在类型上把载荷值与普通值分开（edsl/EDSL.md 5.2）。

## 5. 宿主端口（`#:host`）

`hosts/<宿主>.json` 描述宿主已有的服务，编译期前端与运行时（`runtime/dsh.js`、`runtime/lab.js`）共用这一张表。

```json
{ "ports":  { "名字": { "service": "宿主服务名或 null", "read": true,
                        "put": [ { "required": ["字段" …], "optional": ["字段" …] } … ],
                        "layer": { … } } },
  "scopes": { "作用域": { "ports": { "名字": { "put": [ … ] } } }, "mount": true } } }
```

| 端口的规则 | 检查时机 |
|---|---|
| 只能写在 `#:inject` 或 `#:optional`；不能 provide、不能写进 `#:local` 或 `#:export` | 展开期 |
| 标了 `read` 才能读，读到的是宿主服务本身（交给载荷当能力用） | 展开期 |
| `put` 的值必须写成 `record` 字面量，字段集要符合 `put` 里的某一种形状（必填的都在，其余都在可选里） | 展开期 |
| `service` 为 `null` 的是环境端口（如事件总线）：不对应宿主服务，总在场 | 运行时 |
| 作用域端口只能在 `on #:scope` 或 `each` 的体里 put | 展开期 |
| `mount` 只能写在标了 `"mount": true` 的作用域的 `on #:scope` 或 `each` 体里 | 展开期 |

宿主拒绝登记（如重名）即这一步失败，加载失败。登记返回的 disposer 收进撤销栈。

**层目标（docs/extensions/LAYERS.md）。** 带 `layer` 的端口是宿主声明的层目标，由所有者持有、总在场，只能写进 `#:inject`。put 的值是一层，
实际值由所有者从全部存活的层推导：

| 种类 | put 的写法 | 展开期检查 |
|---|---|---|
| 值层 | `(record [set v] [prio n])` | `v` 是字面量时要在 `values` 里 |
| 包装层 | `(record [wrap (js …)] [prio n])` | `wrap` 不能是字面量 |
| 组合层 | 一种角色：`observe`、`args`、`result`、`around`，或 `claim` 加 `run` | 函数不能是字面量 |
| 对象目标 | `(record [methods (record [成员 层] …)] [prio n])` | 成员要在 `methods` 里，成员的层不能带 `prio` |

`prio` 写成字面量时要是非负整数；`sig` 写成字面量时要与目标声明的 `sig` 相同；`outside` 是标记（字符串）的列表。

## 6. 运行时的原语（edsl/PRIMITIVES.md）

写成 `(x <- resource 名字 参数 …)`。逆由运行时给出，不是载荷义务。参数写成字面量时在展开期检查，其余由 `acquire` 在运行时检查。

| 原语 | 参数 | 获取与释放 |
|---|---|---|
| `interval` | 毫秒（> 0）、回调 | 周期计时器；释放先作废回调再清除，排队的回调不再运行 |
| `timeout` | 毫秒（≥ 0）、回调 | 单次计时器 |
| `process` | 命令（非空字符串）、参数 `(list 字符串 …)`、可选 `(record [cwd …] [env …] [crash 布尔])` | 长寿子进程，获取即启动；释放终止整棵进程树。句柄交给载荷后拿到管道 |
| `calls` | 无 | 调用期作用域：交给载荷，载荷在调用期经它获取的东西随插件卸载释放（7.2 节） |
| `cell` | 无，或另一个调用期引用 | `#:late` 的展开用，一般不直接写。空的单元格，句柄是调用期引用；只在取得它的 fiber 是 Active 时取得到。带参数时是那个引用的视图，两边都 Active 才取得到。释放即关掉 |
| `cell-set` | 单元格、服务 | 同上。把服务放进单元格；已经占着即拒绝，不覆盖。释放时只清掉自己放的 |
| `listen` | 端口（0–65535，0 由系统选）、处理器、可选 `(record [host …])` | HTTP 服务器；端口冲突即加载失败；释放即停止监听并销毁连接 |
| `connect` | URL（`ws://` 或 `wss://`）、可选 `(record [timeout 毫秒] [reconnect (record [delay 毫秒] [tries 次数])] [crash 布尔])` | 出站 WebSocket，连上才算获取到；释放即关闭。带 `reconnect` 时断开后按 delay·2^(n−1) 重试，tries 次都失败才算最终关闭 |
| `watch` | 路径（非空字符串）、处理器、可选 `(record [recursive 布尔])` | 文件监视器；路径不存在即加载失败；释放后不再有事件 |
| `worker` | 脚本路径（相对 `edsl/`）、可选 `(record [data …] [limits (record …)] [crash 布尔])` | Worker 线程；释放即 terminate，线程里的句柄一并关掉，线程里起的子进程一并终止。`limits` 是 Node 的 `resourceLimits`（`maxOldGenerationSizeMb`、`maxYoungGenerationSizeMb`、`codeRangeSizeMb`、`stackSizeMb`） |
| `tcp` | 端口（0–65535）、连接处理器、可选 `(record [host …])` | 裸 TCP 服务器，同 `listen`，只是每个连接（`net.Socket`）交给处理器 |
| `dom-node` | 父选择器、标签、可选 `(record [attrs (record …)] [text 字符串])` | 客户端：建元素挂到选择器找到的元素末尾，释放即摘下；找不到即加载失败。`attrs` 的值是字符串，不收 `on*`（行为经载荷挂在句柄上）。句柄是元素 |
| `dom-listen` | 目标（`"window"` 或 `"document"`）、事件名、处理器、可选 `(record [capture 布尔] [passive 布尔])` | 客户端全局监听器；释放即摘掉，之后排队的事件不再交给处理器 |
| `dom-watch` | 选择器、处理器、可选 `(record [childList …] [attributes …] [characterData …] [subtree …])`（布尔，默认只有 `childList`） | 客户端 DOM 监视器（MutationObserver）；找不到即加载失败；释放即断开 |

三个客户端原语在 `runtime/dom.js`，不依赖 Node，获取时才读 `globalThis.document`（edsl/PROTOTYPE.md 10.60）。生成的模块仍从
`rt.js` 取运行时；在浏览器里跑还要把 rt.js 拆出 Node 部分，没有做。

回调与处理器通常是载荷闭包 `(js …)`，第一次被调用时才构造。

`crash #t`（`process`、`connect`、`worker`）：资源自己结束（进程或线程自己退出，连接最终关闭）即所在 fiber 外部失败。
fiber 卸载，依赖它的跟着卸载；失败对当时的视图有效，依赖换了提供者才清除，`restart` 不起作用，`reset` 清除（edsl/PROTOTYPE.md 10.56）。
不带 `crash` 时资源自己结束不影响生命周期，载荷经 `exited`、`closed` 得知。卸载时释放的不算。

## 7. 载荷

业务逻辑写成 JS 载荷，路径相对 `edsl/` 目录。载荷有三种角色：

| 角色 | 引用方式 | 模块的形状 |
|---|---|---|
| 闭包载荷 | `(js "p.js" e …)` | 导出一个工厂：`module.exports = (参数 …) => 值`。宿主第一次调用这个值时才 `require` 并构造，之后复用。参数里的句柄在构造时换成资源 |
| 资源模块 | `(resource "p.js" e …)` | `module.exports = { acquire(参数 …), release(资源) }`。获取时 `require`，模块顶层代码属于 `acquire` |
| Worker 脚本 | `(resource worker "p.js" …)` | 跑在自己的线程里 |

载荷拿不到 `ctx`，拿不到运行时，只拿到程序交给它的参数。

### 7.1 载荷义务

演算的性质说的是受管状态（绑定、贡献、fiber）。载荷是不透明的，所以涉及载荷的保证都是相对的：

- 闭包载荷与资源模块的模块顶层、工厂都没有外部效应；
- 闭包载荷不在调用期绕开运行时产生外部效应（起进程、开计时器、碰全局），要用就经句柄或调用期作用域；
- 资源模块的 `release` 是 `acquire` 的逆；
- `acquire` 期间不经别的句柄间接用外层的调用期引用（直接交给它的引用此时本来就取不到，[PARTS.md](PARTS.md) 3.2 节）。

闭包运行时做的事对不对，不归生命周期演算管。证书在每个插件的 M 一格标 △，说的就是这一条（edsl/EDSL.md 15）。

### 7.2 调用期作用域

`(c <- resource calls)` 得到的句柄交给闭包载荷后是一个作用域对象，载荷经它获取的东西随插件卸载一并释放：

| 方法 | 作用 |
|---|---|
| `c.process`、`c.timeout`、`c.interval`、`c.listen`、`c.tcp`、`c.connect`、`c.watch`、`c.worker` | 第 6 节的原语，参数相同，由原语表生成（`runtime/rt.js` 的 `scope` 属性，edsl/PRINCIPLES.md P5）。`listen`、`tcp`、`connect` 是异步获取，兑现时作用域已关就立即释放并拒绝；资源自己结束（进程、线程退出，连接最终关闭，单次计时器到时）即移出作用域。客户端原语与 `calls` 不在作用域里 |
| `c.run(cmd, args, opts)` | 起子进程并等它结束，得到 `{ code, signal, stdout, stderr }` |
| `c.release(x)` | 提前释放经这个作用域获取的 `x` |
| `c.within(async (k) => …)` | 开一个子作用域，`fn` 结束（兑现或拒绝）即关闭 |
| `c.signal`、`c.active` | 作用域关闭时触发的 `AbortSignal`；当前持有的项数 |

作用域关闭以后再获取即抛错。作用域里没有所在 fiber，选项 `crash` 在这里被拒。

### 7.3 lint、闸门与 SES

| 机制 | 管什么 | 默认 |
|---|---|---|
| `lint.js` | 从生成的插件找出载荷并顺着相对 `require` 传递，按角色查：效应模块、效应 API（计时器、`WebSocket`、`fs.watch` 等）、全局（`globalThis`、`process.env` 等）、模块级可变状态、顶层语句、动态 `require`/`eval`、npm 包、找不到的文件。资源模块不查前两条，Worker 脚本只查逃出线程的 | `check.sh` 里跑 |
| 模块闸门 `runtime/gate.js` | 运行时拒绝载荷及其依赖（含 npm 包）`require` 效应模块，表与 lint 同一张 | 关；`EDSL_GATE=1` 或 `useGate()` |
| SES Compartment | 闭包载荷在 Compartment 里加载，拿不到宿主的全局与被禁的内建模块；交出的参数 harden；npm 包按策略 | 关；先 lockdown，再 `EDSL_SES=1` |

例外写在那一行行尾或上一行：`// payload-lint-allow 规则[,规则]: 理由`。理由必填，没用上的例外也报错。
lint 不做数据流，闸门有已知漏洞（edsl/PROTOTYPE.md 10.22），都是"诚实但出错的作者"级，不是安全边界。

## 8. 静态检查一览

位置限制不是逐条规定的，而是几条不变量的推论（edsl/PRINCIPLES.md P4）。分析器的报错与 Racket 的展开期报错在末尾标出它出自哪条，
例如 `[I1 提供的线性]`；OCaml 版在类型上拒绝的，报的是类型错误，不带标记。

### 8.1 不变量

| 不变量 | 内容 | 为什么 |
|---|---|---|
| I1 提供的线性 | 每条走到末尾的路径恰好提供每个声明的键一次 | 少了，依赖者一直等；多了，第二次因键已被占用而失败 |
| I2 反应不改冻结部分 | 反应子 fiber 不提供键 | 反应随事件来去，依赖者读到的冻结部分不能随之变 |
| I3 不自反馈 | 组件看不到自己的输出，也不触发自己的重启 | 否则每次重载都改变输入，永不停 |
| I4 局部撤销只撤这一段自己做的项 | catch、回卷、分支失败撤掉的，只能是从选择点起这一段自己做的项 | 同一个 fiber 里交错着走的别的分支还以为自己的项在 |
| I5 先确立在场再用 | 对一个键的操作之前，同一条路径上要先有确立它在场的一步 | 否则这一步找不到键，加载失败 |

### 8.2 限制与出处

| 限制 | 不变量 | 检查时机 |
|---|---|---|
| 每条路径恰好 `provide` 每个声明的键一次（漏了，或在 `loop` 里提供） | I1 | 分析 |
| `provide` 不写在反应里 | I2 | 展开期（Racket）、类型（OCaml）、分析 |
| `update-data` 只写在反应里 | I3：启动程序里写会重启自己 | 展开期（Racket）、分析 |
| `read` 只读冻结部分，读不到贡献；发出者收不到自己的事件 | I3 | 语义本身 |
| 处理器经 `emit` 与 `spawn` 连成的事件图无环 | I3 | 证书的 B |
| `#:live` 读到的回答不含自己的贡献 | I3 | 分析，只查工具表；载荷与 spawn 出的子插件不查（第 3.1 节） |
| `par` 的分支里不写 `try`、`#:wait` 的读 | I4：撤到选择点、停下等键都会牵连别的分支 | 分析 |
| 被 spawn 的插件声明了 `#:rewind` 也不回卷，照常卸载 | 无：实现范围。演算的回卷也只对根（`Ext/Rewind.v` 的 `es_rewind` 要 `parent f = None`）；spawn 过的 2026-12-27 起回卷（`es_retire`） | 只在运行时 |
| 自己提供的键先 `provide` 再读写 | I5 | 分析 |
| 往可选依赖 `put` 写在 `(present? x)` 的测试里 | I5 | 分析 |
| 子插件的私有依赖在每条 spawn 路径上都有祖先提供 | I5（跨插件） | 链接期 |
| 作用域端口、`(read entry)`、`mount` 只在作用域体里 | 无：只有那里才有实例（绑定的作用域） | 展开期 |
| `fail` 只是序列的最后一条 | 无：语法 | 展开期 |
| `try`、`par`、`(read k #:wait)` 只写在头部声明了 `#:freer`（或 `#:rewind`）的插件里 | 无：P8，后端能力在头部说出来 | 展开期（Racket）、生成（OCaml） |

标"实现范围"的一条不出自任何不变量，只是演算与运行时还没做到。原先 `try` 也有三条（不写在提供名字的插件里、不写在反应里、spawn 过的不接），
`Ext/Catch.v` 2026-12-27 放开以后 rt.js 与 fork 核心（`+fork.11`）跟上，三条都去掉了（edsl/PRINCIPLES.md 第 3 节，edsl/FREER.md 22.5）。
`#:rewind` 原先也不能与 `#:provide`、`#:export` 同用；`Ext/Rewind.v` 同日放开、rt.js 与 fork 核心（`+fork.12`）跟上以后去掉了（FREER.md 21.5）。
回卷要求的 `TotF`（每条走到 `Done` 的路径都提供每个键）就是上表第一行的 I1，由分析保证。这一条检查有证明：`theories/Edsl/ProvLinear.v` 的 `i1_errors` 不报错时，语句表示的核心程序每条到 `PDone` 的路径恰好提供每个声明的键一次（`i1_sound`），于是 `AllDoneProv`（`i1_adp`）；分析器的 I1 结论与它在全部插件、反例与随机程序上相同（difftest/README.md"I1 检查的对拍"，`check.sh` 跑）。`try`、`par`、`#:wait` 在检查与对拍之内，不在定理之内。其余检查是声明与形状的检查（键已声明且种类对、
端口的形状、字面量的类型），不出自不变量。

### 8.3 按时机

| 时机 | 检查 | 出错时 |
|---|---|---|
| 展开期（`raco make`） | 键已声明且种类对；端口的 read、put 形状、层；作用域端口只在作用域里；`(read entry)` 只在作用域里；`provide` 不在反应里；`update-data` 只在反应里且字段存在；`#:data`、`#:config` 的类型与默认值；原语的名字、参数个数与字面量参数；贡献字段的类型、不写 `tag`；平台名；模板不递归、参数个数；表达式只能是第 4 节的形式 | Racket 的语法错误，指向源码位置 |
| 分析（`gen.rkt`，`sym.rkt`） | 每条到末尾的路径恰好提供每个声明的键一次；自己的键 provide 之后才用；往可选依赖 put 在在场测试之内；`par` 的分支里没有 `try`、`#:wait` 的读；`#:wait` 的键是可选键；循环按上界展开路径；路径长度（有界）；OCaml 版另查贡献字段（Racket 版在展开期查） | `.report` 里的"错误"，不生成 JS |
| 链接期（整张表） | 依赖与 spawn 无环（给出秩）；子插件的私有依赖在每条 spawn 路径上都有祖先提供；子插件依赖的导出名父插件也声明了；spawn 的插件在这个平台上生成了 | 同上 |
| 链接期，只作诊断 | 导出名有多个提供者或最高优先级并列；同一个键上可能有同名的贡献；经过否定的守卫环；私有名的守卫提到公开名 | `.report` 里的"注意" |
| 证书（`cert.mjs`） | 按前提的格逐条判定 ✓、△、✗，加上用到的扩展与没有证过的组合 | `check.sh` 遇 ✗ 失败 |

## 9. 运行时 API

### 9.1 `runtime/rt.js`

生成的 JS 只依赖 `rt.js`。`rt.js` 实现演算的语义：撤销栈后进先出、按令牌撤回、每条指令一个原子步、只能访问声明过的键。

```js
const { Manager } = require("./runtime/rt.js");
const P = require("./out/racket/tutorial.js");
const m = new Manager({ world: (组件名, 请求) => 回答 });
const id = m.install(P.hello);
m.settle();
```

构造选项：`world`（外部世界，回答可以是 promise，`undefined` 或抛错是拒绝；可以带 `world.subscribe(组件名, 请求, notify)`，
给 `#:live` 的读订阅，交回取消订阅的函数）；`schedule`（`"patient"` 默认，L4 与 Fresh 成立；
`"eager"` 只作对照）；`keys`（`"scoped"` 默认；`"core"` 关掉键卫生，给对拍用）；`voidOnLeave`、`providersFirst`（默认开，关掉只为对照）；`threads`（`par` 的分支挑法：默认轮流，给种子则随机挑，对拍用）。

| 方法 | 作用 |
|---|---|
| `install(plugin, { instance })` | 装上一个根插件，返回 fiber id；实例名默认是插件名，同名实例已在场即抛错 |
| `dispose(id)` | 卸载（处置）这个 fiber，之后 `settle` 走完卸载 |
| `restart(id)` | 强制重新加载 |
| `settle({ seed, limit })` | 一直走到静止；给 `seed` 时按种子打乱调度 |
| `step(id)` | 单步 |
| `emit(event, arg)` | 宿主发出事件 |
| `reconfigure(names?)` | 把记住的外部回答重新问一遍，只重载回答变了的组件，返回它们的名字 |
| `forgetWorld(name)` | 让这个组件下次重新问 |
| `writeData(id, patch)` | 宿主写持久数据，返回 `"rejected"`、`"same"`、`"restart"` 或 `"stored"` |
| `dataOf(id)` | 当前的持久数据 |
| `upgrade(id, plugin)` | 换上新版本，数据自动迁移，返回 `{ ok, lost }` 或 `{ ok: false, why }` |
| `contributions(name, { tag })` | 键上对外可见的贡献值列表：贡献者是 Active 的，给了 `tag` 时加上这个标记自己的（[PUBLISH.md](../docs/extensions/PUBLISH.md)）；导出名取当前胜出者，提供者不在时为 `null` |
| `resolve(key, name, { public, tag })`、`chain(key, name, { public, tag })` | 贡献键的解析与排链，同样只看可见的贡献 |
| `binding(name)` | 绑定本身（`F` 与 `C`） |
| `resources()` | `{ held, released, leaked }` |
| `failure(id)` | `{ kind, why }` 或 `null`；`kind` 是 `operation` 或 `external` 等 |
| `crash(id, why)` | 这个 fiber 外部失败（`crash` 选项走的就是它），返回是否记下；`reset(id)` 清除 Inactive 的 fiber 的失败 |
| `why(id)`、`explain(id)` | 为什么没在运行：结构化的原因树与它的文字形式；停在 `#:wait` 的读上的报告在等哪个键 |
| `dryRun(what, { instance, limit })` | 试运行（edsl/FREER.md 第 23 节）：`what` 是 fiber id 或插件对象，按现在的状态走一次加载，不改状态、不执行效应；交回 `{ outcome, view, steps, effects }`，`outcome` 是 `active`、`failed`、`blocked`、`needs-world`、`waits` 或 `limit`。别的 fiber 不走时预测等于真的加载 |
| `conflicts()` | 当前并列的导出名 |
| `snapshot()` | 绑定与 fiber 状态的规范序列化，用来比较终态 |

其余导出：`useGate()` 打开模块闸门；`useClock(clock)` 换掉计时器的来源（测试用假时钟）；`freeze`、`seal` 等是内部工具。

### 9.2 `runtime/cordis.js`：放到真实的 Cordis 上

```js
const { toCordis, contributions } = require("./runtime/cordis.js");
const fiber = ctx.plugin(toCordis(P.hello));
// …
fiber.dispose();
```

`toCordis(plugin, { instance })` 把生成的插件变成 Cordis 插件。适配层先认所用的 Cordis（版本表 `runtime/cordis-versions.js`，
9.4.6），按代际走两条线之一（9.4.6）：

- **通用线**：dsh 带的 `@deepseek-ai/cordis@4.2.1`（dsh `9e7a095`，0.3.0-rc.4）、`4.3.0`（dsh `a27af8b`，0.4.0-rc.1）与上游 `cordis@4.0.0-rc.16`（`8dece7f`）。交回 `{ name, inject, apply }`。适配层把 Cordis 的语义
  拉回演算：撤销栈后进先出串行执行（Cordis 本来并发执行 disposer）、每条指令之间检查这次加载是否还算数、失败按视图记录、
  可选依赖用外壳 fiber 实现、导出名经选择器解析。freer 程序（头部有 `#:freer` 或 `#:rewind` 的）在这里被拒绝。
- **fork 线**：私有 fork 的核心 `cordis@4.0.0-rc.16+fork.13`，以及换上这个核心的 dsh 兼容包 `@deepseek-ai/cordis@4.2.1+fork.14`。fork 与兼容包更早的版本都认得但拒绝，理由写在版本表里（9.4.6）。
  插件交给 fork 的 `@cordisjs/freer`，交回的组件另带 `optional`、`patient`、`serial`、`resume` 等选项；后进先出、失败按视图记录、
  可选依赖由 fork 的核心做，适配层只用公开接口。导出名仍经选择器解析。

| 导出 | 作用 |
|---|---|
| `contributions(ctx, key, scope?, { tag, all })` | 与 `Manager.contributions` 相同：对外可见的贡献值；给了 `scope` 就看那个作用域提供的键；`all` 列出全部贡献，不论公布没有 |
| 键的服务值（`ctx.get('edsl_' + 键)`，非字母数字换成 `_`）的 `resolve(name, { public, tag })`、`chain(name, { public, tag })` | 贡献键的解析与排链，与 `Manager` 的相同 |
| 同上的 `onChange(listener)` | 可见的贡献变了就调用 `listener()`：贡献者提交、离开时各一次，已经 Active 的增删时各一次；交回撤掉监听的函数。键的提供者卸载后不再通知 |
| `useWorld(world)`、`forgetWorld(name)`、`reconfigure(names?)` | 外部世界，同 `rt.js`；世界的第三个参数是提问的 fiber 的 `ctx`（宿主据此找服务） |
| `usePatient(on)` | 适配层的耐心闸门（edsl/EDSL.md 16）；`EDSL_PATIENT=1` 让整套测试在闸门下跑 |
| `useVoidOnLeave(on)` | 离开 Active 时作废在途事件，默认开 |
| `useGate()` | 模块闸门 |
| `definePort(host, key, port)`、`defineScope(host, name, scope)` | 宿主声明端口与作用域（dsh 的在 `runtime/dsh.js`） |
| `conflicts(root)`、`failureKind(…)`、`resources` | 诊断。`resources` 是对象，不是函数：`{ held, released, leaked }`，`held` 是 `Set`，全进程共用一份 |

通用线上适配层碰 Cordis 的几处内部，集中在按代际分开的内核 `K()` 里（edsl/FREER.md 第 29 节）：dsh 一代是 fiber 的 disposer 列表
`_disposables`、`_setEpoch` 与 `_error`、重载用的 `_revision` 与 `_refresh`、`_effectiveConfig`；上游 rc.16（`8dece7f`）没有 `_setEpoch` 与 `_error`
（epoch 改成 `_runner.epoch` 计数、失败记在 `_failure`，依赖换实例经 `_staged`/`_committed` 判断），碰的是 `_failure`、`_advance` 与
`_advanceInactive`。dsh 的 Cordis 指 `checker/setup.sh` 复制到 `checker/.vendor/` 的那份（dsh `9e7a095`，Core 是上游 `v4.0.0-rc.12`
加 dsh 的补丁，`vendor/README.md`）。两者不是同一代 Cordis：状态一个是数一个是字符串，新 fiber 的事件一个是 `internal/plugin`
一个是 `internal/fiber`，提交配置一个靠 `internal/commit` 事件一个靠 fiber 选项 `commit`（edsl/FREER.md 29.4）。
根上下文按 `ctx[Symbol.for('cordis.root')]` 取（dsh 的 Cordis 自 rc.12 起是符号键，上游同，经代理读 `ctx.root` 会因未 inject 而抛错），
取不到再退回 `ctx.root`（rc.11）。上游 rc.16 的 disposer 列表是 `Set`（#472）；卸载时 disposer 仍并发执行，只是按登记的逆序启动
（上游 `8dece7f` 的 `fiber.ts:786`）。上游还弃用了上面例子里的 `ctx.plugin`（#307 加了 `ctx.use`，同时把 `ctx.plugin` 标为弃用）和 `Context`
上的事件方法 `ctx.on`、`ctx.emit` 等（#478），写法暂时仍能用。

### 9.3 生成的插件对象

```js
const hello = {
  name: "hello", inject: ["tools"], local: [], optional: [], provide: [], exports: {},
  body: function* () { yield I.put("tools", { … exec: I.lazy("tutorial/payload/greet.js", ["Hello"]) }); },
};
```

写了 `#:rewind` 的插件多 `freer: true, rewind: true` 两个字段，`body` 交回 freer 形式的节点，而不是生成器：每条语句是
`return { op: I.put(…), next: (x1) => { 余下 } };`，末尾是 `return { done: true };`（edsl/FREER.md 第 21 节）。
用了 `try`、`par`、`await` 的插件也是 freer 形式，只多 `freer: true`。选择点是 `I.try(handler 节点)` 与 `I.endTry()`（第 22 节）；
并发是 `I.par([分支节点, …])`（第 25 节）；中途等待是 `I.await(键)`（第 26 节）。

写了 `#:host` 的插件还有 `host` 字段。`body` 是生成器，每条语句交出一条指令（`I.read`、`I.readOpt`、`I.put`、`I.provide`、`I.spawn`、`I.on`、`I.each`、`I.entry`、`I.emit`、
`I.data`、`I.updateData`、`I.resource`、`I.ext`、`I.fail`），读的结果由运行时送回生成器。手写这样的对象也能装进 `rt.js`，
但静态检查与证书只覆盖 EDSL 写的。

### 9.4 freer 程序怎样走

本节是 edsl/FREER.md（第 21–37 节，按日期记的实现与实测）的结论，以 2026-12-27 为准；两处不一致时以本节为准。
用了 `#:rewind`、`try`、`par` 或 `(read k #:wait)` 的插件是 freer 程序，生成 9.3 节的节点形式。rt.js 与 fork 线跑它们，
通用线拒绝（9.4.6）。

#### 9.4.1 局部回卷

一个 fiber 回卷，要同时满足：freer 程序；声明了 `#:rewind`，或者此刻停在 `#:wait` 的读上；是根；没被 dispose
（rt.js 的 `_rewindKeys`）。提供东西的、spawn 过的根也回卷（2026-12-27 起）；被 spawn 的插件声明了也不回卷，照常卸载。
回卷时，它的依赖里解析变了的键（ks）上的项要撤掉，fiber 不整个卸载：

| 一步 | 做什么 | 演算（`Ext/Rewind.v`） |
|---|---|---|
| `rewind` | 转去卸载，记下 ks | `es_rewind` |
| `undo`、`retire` | 逐项撤；撤到 spawn 项先处置子 fiber，等它移除 | 核心的 `LUndo`，`es_retire` |
| `done` | 撤销栈里只剩能留下的项时停下，回到 Loading 等着，视图去掉 ks | `es_done` |
| `resume` | 依赖又都能解析、留下的键没变时，从栈顶那一项记下的节点续上 | `es_resume` |
| `give`、`deeper` | 等着时留下的键变了、被 dispose 或 restart，就放弃、接着卸载；放弃途中又有键变了而栈里的项都不碰它，带着新的 ks 再等 | `es_give`、`es_deeper` |

**能留下的项**（`keptBy`）：不碰 ks 的 put 与读（freer 程序的读入撤销栈，逆是恒等），以及资源与 `on` 登记（不论 ks）。
提供项、spawn 项（反应子 fiber、each 成员也是）、`each`、层目标的 put 都不留，回卷一定撤到它们下面；栈顶是 `par` 分支里的项时
也不从那里续上。所以回卷总要撤掉自己的提供（依赖者先卸载，守卫 `held`）与子 fiber。

等着的 fiber 处在 Loading，但不挡去掉的键的提供者卸载，耐心调度也不把它算作在加载。续延要能调第二次：前端生成的代码按构造满足
（没有可变变量），手写的节点不查。外部回答变了不回卷，整个组件重来（`reconfigure`）。

#### 9.4.2 局部 catch

`try` 接程序失败（`fail`、抛错）与操作失败（被拒、解析不了），不接外部失败。接住的是最内层的开着的选择点：撤到它记下的栈深，
回到 Loading，改走 handler，外层的选择点照旧开着；handler 里再失败由外层接，没有外层就整个卸载。被 dispose 的不接。提供者、
反应子 fiber、spawn 过的插件里都接（2026-12-27 起）：撤到的提供项要等没人持有，spawn 项先处置子 fiber。重新加载从主体开始，
上回走过的 handler 不算数。

#### 9.4.3 并发

`par` 的分支在每个 fiber 上真的交错：每步挑一个分支走一条指令（rt.js 默认轮流），一个分支等外部回答或异步获取时别的分支照走，
分支共用撤销栈。到了的回答在交错里排在它落地的那一步。一个分支失败，别的分支不再开始新指令，在途的回答都落地以后整个加载才失败，
`par` 外面的 `try` 照常接；视图变了、restart、crash 也等在途的落地。分支里嵌套的 `par` 依次走。分支里不能写 `try` 与
`#:wait` 的读（I4，8.2）。分支之间不传值，启动程序又看不到贡献，所以分支看不见彼此。

#### 9.4.4 加载中途等待与提供的时机

`#:wait` 的键不在时，fiber 停在这条读上：仍是 Loading，但不算在加载，耐心调度照样开始别的 fiber（包括它在等的提供者），
`why`/`explain` 报告在等哪个键。键出现时，满足 9.4.1 条件的 fiber 就地回卷：只撤碰过这个键的项（例如之前在场测试为假的那一读
和它之后的），重走到这条读；不满足的（被 spawn 的、生成器形式的）整个重新加载。可选键出现、消失、换实现都算视图变了。

freer 程序的 `provide` 在程序走完（Active）时才让别人看见，生成器插件的在执行到那条语句时就让别人看见。

#### 9.4.5 有什么证明

| 特性 | 演算与定理 | 只靠测试或对拍的 |
|---|---|---|
| 局部回卷 | `Ext/Rewind.v`：安全、合流、异步安全、活性；`Ext/RewindTerm.v`：终止；`Ext/RewindResume.v`、`Ext/ForestResume.v`：续点满足前提，fork 续上的就是它；`Ext/RewindKeyFree.v`：留下资源与 `on` 仍是 `Kept` | rt.js 的续点（`difftest/rewind/`，长度 3 全部一致）；带编排步的合流 |
| 回卷要的完整提供 | `Edsl/ProvLinear.v`：分析器的 I1 检查不报错时，每条到末尾的路径恰好提供每个声明的键一次（`AllDoneProv`，即 `TotF`） | 分析器与证过的检查结论相同（`difftest/i1/`）；`try`、`par`、`#:wait` 在检查之内、不在定理之内 |
| 局部 catch | `Ext/Catch.v`：安全、恢复（撤掉的不留痕迹） | 合流与终止没有证明；rt.js 的接法（`difftest/catch/`） |
| 并发 | `Ext/Par.v`：换成另一种交错保持不变式 | 一次加载走出的就是某个交错（`test/par.js`，随机程序） |
| 中途等待 | `Ext/RewindOpt.v`：键出现时就地续上（`ro_grow`，提供者与 spawn 过的根也算），安全、恢复；`Ext/RewindOptResume.v`：续点由计算判定 | rt.js 的停止点满足前提（`test/await.js`） |
| 试运行 | 无 | 别的 fiber 不走时预测等于真的加载（`test/dryrun.js`） |

#### 9.4.6 两条后端线与版本

| | 通用线 | fork 线 |
|---|---|---|
| 跑在哪 | dsh 带的 Cordis 4.2.1 与 4.3.0、上游 rc.16 | 私有 fork 的核心、换上它的 dsh 兼容包 |
| 语义由谁实现 | 适配层自己（必要时碰 Cordis 的内部，经代际内核 `K()`） | fork 的核心与 `@cordisjs/freer`，适配层只做翻译、只用公开接口 |
| freer 程序 | 拒绝：`toCordis` 时抛错；生成器插件 spawn freer 子插件，这条 spawn 是操作失败 | 支持（回卷、catch、中途等待、真并发） |
| 参照 | rt.js 与演算 | 演算；rt.js 是另一份实现，不是规格 |

两条线之间允许的差别逐条登记在 FREER.md 33.5（例如 `par` 区域上 fork 留下的项多于 rt.js），不为与 rt.js 一致而退回。

**版本严格区分。** 版本表是 `runtime/cordis-versions.js`。一份 Cordis 要同时对上两样才用：包名与版本号（取自 `package.json`，
只认表里登记的），以及代际（`Fiber` 原型上的方法探针，必须恰好一条成立，而且是表给这个版本写的那一代）。认不出、对不上、
适配层不支持，`toCordis` 都同步抛错；每次 `apply` 还核对 fiber 是这份 Cordis 的 `Fiber` 的实例。身份来自加载钩子
`edsl/register.mjs`（`CORDIS_ENTRY` 或 dsh 带的那份）、宿主调 `useCordis({ name, version, Fiber })`，或 dsh 宿主上从宿主入口
往上解析；三样都没有时抛错，不猜。截至 2026-12-29 支持的：

| 版本 | 线 |
|---|---|
| `@deepseek-ai/cordis@4.2.1`（dsh `9e7a095` 带的） | 通用线 |
| `@deepseek-ai/cordis@4.3.0`（dsh `a27af8b`，0.4.0-rc.1 带的） | 通用线 |
| `cordis@4.0.0-rc.16`（上游 `8dece7f`） | 通用线 |
| `cordis@4.0.0-rc.16+fork.13`（fork `0abf12c`） | fork 线 |
| `@deepseek-ai/cordis@4.2.1+fork.14`（deepseek-harness `fork-core` 的 `d5727b7`，核心 `+fork.13`） | fork 线 |

上游 rc.14、rc.15 与 fork、兼容包更早的版本都认得但拒绝，每条的理由写在表里。

### 9.5 `runtime/testkit.js`：给作者的测试工具

在真实的 Cordis 上起一个只有桩服务的宿主。打包后从 `dist/testkit.mjs` 取，要先于插件 import；它不随包发布。Cordis 从测试脚本所在的项目
解析（`devDependencies` 里写 `@deepseek-ai/cordis`，`4.2.1` 或 `4.3.0`；要支持 dsh 0.3 与 0.4，两个版本上各测一遍）。

```js
import { createHost, lifecycle } from './dist/testkit.mjs'
import * as plugin from './dist/index.mjs'

await lifecycle(plugin, { services: ['tools', 'webServer'], config: { title: 'Notes' } })

const h = createHost({ services: ['tools'] })
const p = await h.install(plugin, { title: 'Notes' })
await h.call('note_add', { text: 'milk' })
await h.close()
```

`lifecycle(plugin, { services, config, setup, timeout })` 做通用的检查：装上没有失败的；卸载不留东西；重装、每个服务停了再起、服务晚于插件到、
按相反次序到，登记的都与第一次相同。`services` 要写全插件用到的服务；`config` 可以是交回配置的函数，每次安装调一次；`setup(h)` 在每个新宿主上
先跑，用来换桩。不查的：业务结果、撞名、并发的宿主操作。

`createHost({ services, timeout })` 交回的宿主：

| 方法 | 作用 |
|---|---|
| `install(plugin, config)` | 装上并等到静止，交回 `{ state, failure, update(config), dispose(), fiber }`；配置让插件失败时 `update` 不抛错，看 `failure` |
| `start(…名)`、`stop(…名)`、`restart(名)` | 服务来去。自带的桩：`tools`、`webServer`、`commands`、`systemPrompt` |
| `stub(名, 服务对象, { 表名: Map })` | 别的服务自己写桩；给了表，`registered` 与 `clean` 就看得到 |
| `call(工具, 参数)`、`tool(名)` | 直接调用登记的工具；取登记的定义 |
| `request(路径, init)` | 真的发一次 HTTP 请求给登记的路由，得到 `{ status, headers, body }` |
| `emit(事件, …)`、`settle()`、`until(条件, 说明, 毫秒)` | 发宿主事件；等到静止；轮询 |
| `registered()`、`problems()` | 现在登记了什么；失败的与还在等的 fiber |
| `clean()`、`close()` | 断言什么也没留下；卸载全部插件再断言。看的是桩里的登记、运行时持有与释放失败的资源，以及本进程多出来的文件监视、子进程与监听端口（载荷绕开运行时开的也算；计时器不算） |

同一个进程里一次只用一个宿主：资源与句柄是按进程数的。桩只做登记、撤销与重名抛错，没有参数校验、权限与 agent 作用域，代替不了真实宿主上的测试。

## 10. 保证与限度

按构造或经检查成立的：只碰声明的键、provide 的键静态已知（S1、S2）；有界（L1）；效应与逆一起入栈、反应用子 fiber（R1、R2）；
完整提供（C1）；分支只按操作结果（C2）；不能 dispose 子 fiber、读不到分发结果（C4、C5）；无环（L2，链接期）。

另靠约定的（证书里的 △）：载荷纪律（S3）；资源模块与原语的逆（R4）；碰宿主服务时，宿主服务按贡献服务工作（`Covers`、C3）。

证书是自动算出的，不是机械化验证的：前提到性质由 Rocq 证明，插件满足前提这一段靠分析器与"初始 AST 与 `Prog` 一一对应"（分析器里只有完整提供 C1 的检查有证明，并与证过的检查对拍，8.2），
生成的 JS 与运行时只有对拍。详见 edsl/EDSL.md 第 13、15 节与 docs/CONTRACT.md。
