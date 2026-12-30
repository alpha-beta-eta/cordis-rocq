# 插件 EDSL 入门

这篇教程从一个只登记一个工具的插件开始，一步步加上依赖、分支、资源、子插件、事件、外部读取和持久数据，最后检查
插件、读懂契约证书，再把同样的插件放到真实的 Cordis 上运行。每种形式的完整规则见 [REFERENCE.md](REFERENCE.md)。

教程里的插件都在 [tutorial/tutorial.rkt](tutorial/tutorial.rkt)，载荷在 `tutorial/payload/`，正文里的每个运行结果都由
[tutorial/run.js](tutorial/run.js) 与 [tutorial/cordis.mjs](tutorial/cordis.mjs) 断言，`check.sh` 每次都跑。

## 0. 准备

要 Racket、Node（22.15 以上：第 8 节的加载钩子用 `module.registerHooks`）；第 8 节还要先跑一次 `checker/setup.sh` 准备 dsh 的 Cordis 的源码。`check.sh` 在 WSL 里跑，下面的命令也是。

生成插件（在 `edsl/racket/` 下）：

```sh
raco make ../tutorial/tutorial.rkt
racket gen.rkt ../tutorial/tutorial.rkt
```

运行教程（在 `edsl/` 下）：

```sh
node tutorial/run.js out/racket/tutorial.js
```

## 1. 第一个插件

一个插件声明它要用哪些键、提供哪些键，然后写一串语句。先写一个工具表，再写一个往表里登记工具的插件：

```racket
#lang s-exp "../racket/lang.rkt"

(define-plugin tools-host
  #:export (tools)
  (provide tools (record [kind "tools"])))

(define-plugin hello
  #:inject (tools)
  (put tools (record [name "hello"] [public #t]
                     [exec (js "tutorial/payload/greet.js" "Hello")])))
```

- `tools-host` 提供键 `tools`，并用 `#:export` 导出，别的插件才看得见。不导出的键是私有的（第 3 节）。
- `hello` 用 `#:inject` 声明依赖 `tools`，然后往 `tools` 里 `put` 一份贡献。贡献是一个 record，`name`、`public` 这几个字段
  有约定（REFERENCE.md 3.2 节）。
- `exec` 的值是一个**载荷闭包** `(js 路径 参数 …)`：工具真正做的事写在 JS 里。

载荷是一个普通的 CommonJS 模块，导出一个工厂，收程序交来的参数，返回宿主将来调用的函数：

```js
// tutorial/payload/greet.js
module.exports = (word) => (who) => `${word}, ${who}!`;
```

生成以后，`out/racket/tutorial.analysis` 里 `hello` 一行是：

```
hello: paths=1 maxlen=1 read=() read?=() put=(tools) provide=() spawn=() OK
```

分析器把插件的每条走法都列了出来：只有一条路径，长 1 步，只往 `tools` put。生成的 JS 是：

```js
const hello = {
  name: "hello",
  inject: ["tools"],
  local: [], optional: [], provide: [], exports: {},
  body: function* () {
    yield I.put("tools", {"name": "hello", "public": true, "exec": I.lazy("tutorial/payload/greet.js", ["Hello"])});
    return;
  },
};
```

在运行时 `rt.js` 上装上它：

```js
const { Manager } = require("../runtime/rt.js");
const P = require("../out/racket/tutorial.js");

const m = new Manager();
m.install(P.tools_host);
const hello = m.install(P.hello);
m.settle();

const exec = m.contributions("tools").find((c) => c.name === "hello").exec;
exec("world");   // "Hello, world!"
```

`settle()` 一直走到没有步可走。插件名里的 `-` 在 JS 里换成 `_`。

注意 `I.lazy`：加载 `hello` 时，`greet.js` 连 `require` 都没有做，宿主第一次调用 `exec` 时才构造。所以加载期间载荷什么也
做不了，外部世界影响不了插件怎样加载。

卸载：

```js
m.dispose(hello);
m.settle();
m.contributions("tools");   // []
exec("world");              // 抛出 revoked
```

工具撤掉了；宿主手里留着的那个 `exec` 也作废了。`put` 的值里的函数都包了一层可撤销的外壳，撤销这次 `put` 时外壳作废，
所以插件卸载以后，宿主缓存的闭包也调不到。

## 2. 依赖与分支

再加一个设置插件，和一个按设置决定问候语的插件：

```racket
(define-plugin settings
  #:export (settings)
  (provide settings (record [loud #f] [word "Hi"])))

(define-plugin greeter
  #:inject (tools)
  #:optional (settings)
  (s <- read settings)
  (if (present? s)
      ((if (field s loud)
           ((put tools (record [name "greet"] [public #t] [exec (js "tutorial/payload/greet.js" "HELLO")])))
           ((put tools (record [name "greet"] [public #t] [exec (js "tutorial/payload/greet.js" (field s word))])))))
      ((put tools (record [name "greet"] [public #t] [exec (js "tutorial/payload/greet.js" "Hello")])))))
```

- `#:optional (settings)`：`settings` 不在时 `greeter` 照样加载。
- `(s <- read settings)` 读可选依赖：`settings` 写在 `#:optional` 里，所以 `s` 要么是它的冻结部分，要么是"缺席"，用 `(present? s)` 区分。读只有 `read` 一个形式，缺席时怎么办由头部决定。
- `(if c (s …) (t …))` 的两个分支各是一个语句列表，所以外面多一层括号。

运行起来：

```js
m.install(P.tools_host);
m.install(P.greeter);
m.settle();
greet("Ann");                 // "Hello, Ann!"   没有 settings, 走缺席的分支

const s = m.install(P.settings);
m.settle();
greet("Ann");                 // "Hi, Ann!"      settings 来了, greeter 重新加载

m.dispose(s);
m.settle();
greet("Ann");                 // "Hello, Ann!"   settings 走了, 再次重新加载
```

（`greet` 是每次重新从 `tools` 里取出来的 `exec`。）可选依赖的在场集一变，`greeter` 就整个重新加载：先撤掉上一次登记
的 `greet`，再按新的结果走一遍。所以 `tools` 上始终只有一个 `greet`，不会有上一次留下的。

**结果只能交给语言自己的组合子。** `s` 不是一个普通的 Racket 值：你只能把它交给 `field`、`present?`、`eq?`、`if` 这些
语言的形式，写不出 `(string=? (field s word) "Hi")` 这样的宿主代码（第 7 节会看到报错）。这正是分析器能把所有走法
列出来的原因：分支都在语言里，分析时两边都走。`greeter` 的分析结果是 `paths=3`：缺席、在场且大声、在场且不大声。

## 3. 资源、私有键、子插件与依赖块

下面写一个日记插件：它持有一份存储，登记两个工具，一个写、一个列出，两个工具共用这份存储。

```racket
(define-plugin journal-tools
  #:inject (tools)
  #:local (book)
  (b <- read book)
  (put tools (record [name "write"] [public #t] [exec (js "tutorial/payload/write.js" (field b store))]))
  (put tools (record [name "list"] [public #t] [exec (js "tutorial/payload/list.js" (field b store))])))

(define-plugin journal
  #:inject (tools)
  #:provide (book)
  (st <- resource "tutorial/payload/store.js" "diary")
  (provide book (record [title "diary"] [store st]))
  (spawn journal-tools))
```

这里有三样新东西。

**资源。** `(st <- resource "store.js" "diary")` 用资源模块获取一份资源。资源模块成对给出获取和释放：

```js
// tutorial/payload/store.js
module.exports = Object.freeze({
  acquire(name) { return { name, notes: [], open: true }; },
  release(st) { st.notes.length = 0; st.open = false; },
});
```

获取和它的逆（释放）一起压进撤销栈，卸载时自动释放。程序拿到的 `st` 是一个不透明的句柄，看不到资源里面；只能把它
交给载荷，载荷构造时才拿到资源本身：

```js
// tutorial/payload/write.js
module.exports = (st) => (text) => { st.notes.push(text); return `${st.name}: ${st.notes.length} notes`; };
```

**私有键。** `journal` 用 `#:provide`（而不是 `#:export`）提供 `book`，`book` 就是私有的：只有 `journal` 自己 spawn 出的子孙
看得见，别的插件依赖不到它。两个 `journal` 实例也各有各的 `book`。

**子插件。** `(spawn journal-tools)` 起一个子 fiber。子插件用 `#:local (book)` 读祖先私有地提供的 `book`。子插件随父插件卸载，
而且先于父插件更早做的事撤销。

```js
const j = m.install(P.journal);
m.settle();
write("buy milk");
write("call Bob");            // "diary: 2 notes"
list();                       // "buy milk\ncall Bob"
m.resources().held.length;    // 1

m.dispose(j);
m.settle();
// tools 上什么也不剩; resources() 是 held 0、released 1、leaked 0
write("x");                   // 抛出 revoked
```

撤销按后进先出：子插件的两个工具最晚登记，最先撤掉；然后撤回 `book`；最后释放存储。所以闭包作废总在资源释放之前，
不会有工具在释放以后还碰到存储。

直接装 `journal-tools`（没有祖先提供 `book`）会怎样？它一直不开始，`explain` 告诉你原因：

```js
const orphan = m2.install(P.journal_tools);
m2.settle();
m2.explain(orphan);
// journal-tools is not running
//   needs private book: no fiber provides it
```

**依赖块。** `journal-tools` 只在这里用一次，`book` 只为把 `st` 交给它。这种情形可以就地写成一个块：

```racket
(define-plugin notebook
  #:inject (tools)
  (st <- resource "tutorial/payload/store.js" "notebook")
  (part tools
    #:inject (tools)
    (put tools (record [name "jot"] [public #t] [exec (js "tutorial/payload/write.js" st)]))
    (put tools (record [name "jotted"] [public #t] [exec (js "tutorial/payload/list.js" st)]))))
```

`(part 名字 选项 … 语句 …)` 起一个子 fiber 运行里面的语句，块里直接用外面绑定的 `st`。它是语法糖，展开出来就是上面那种写法：一个
名叫 `notebook/tools` 的子插件，一个装着 `st` 的私有键，一次 `provide` 与一次 `spawn`。所以前面说的都照旧：

```js
const n = m.install(P.notebook);
m.settle();
jot("buy milk");              // "notebook: 1 notes"
jotted();                     // "buy milk"
// fiber 有三个: tools-host、notebook、notebook/tools

m.dispose(n);
m.settle();
// tools 上什么也不剩; resources() 是 held 0、released 1、leaked 0
```

块有自己的依赖：不满足时只有这一块等着，变了也只重载这一块，外层的资源不动。这里看不出差别，因为 `tools` 是别的插件导出的键，
子插件依赖它，外层也得声明（第 7 节），它变了外层跟着重来。宿主端口（`#:host dsh` 的 `tools`、`webServer`）没有这条要求，
那时一个插件可以持有一份昂贵的资源，再为每个宿主服务各写一块。块不能写在 `on` 的处理器里，也不能写在 `try`、`loop`、`par` 里。

子插件要在几处 spawn，或者要自己提供键、有配置，就照旧写成独立的插件。

**只在调用时用的服务。** 有的服务加载时用不到，只在工具被调用的那一刻要用，它换了实例也不该重载插件。这样的键写进 `#:late`：

```racket
(define-plugin asker
  #:host dsh
  #:late (llm)
  (l <- read llm)
  (e <- resource "engine.cjs" l)
  …)
```

`l` 是一个**调用期引用**，只能交给载荷，不能用在 `if`、`field` 里。载荷在被调用时用 `l.get()` 取此刻的 `llm`，它不在就得到
`undefined`。`llm` 出现、消失、换实例，`asker` 都不重载。加载期间一律取不到，哪怕 `llm` 已经在了，所以加载的结果与它来得早晚无关；
加载时就要用的服务应当写 `#:inject` 或 `#:optional`。`#:late` 只能用在宿主端口上，能运行的例子是 `racket/parts/late.rkt`
（`test/late.js` 断言它的行为），规则见 [PARTS.md](PARTS.md) 第 3 节。

除了资源模块，运行时还自带一批原语：计时器、子进程、HTTP 服务器、WebSocket、文件监视器、Worker、调用期作用域，
写成 `(x <- resource interval 1000 (js …))` 这样。原语的逆由运行时给出，比资源模块更可靠（REFERENCE.md 第 6 节）。资源模块
的 `release` 是不是真的逆，没有人检查，是作者的义务。

## 4. 事件

```racket
(define-plugin relay
  (on "note/added" (ev)
    (emit "reminder/due" (record [title (field ev title)]))))

(define-plugin reminder
  #:inject (tools)
  (on "reminder/due" (ev)
    (put tools (record [name (field ev title)] [public #t]
                       [exec (js "tutorial/payload/greet.js" "Remember")]))))
```

`(on "ev" (x) …)` 挂一个处理器：插件 Active 时每收到一次事件，就起一个**反应子 fiber** 运行处理器的体，`x` 是事件载荷。
`(emit "ev" e)` 发出事件。这里宿主发出 `note/added`，`relay` 把它转发成 `reminder/due`，`reminder` 每收到一次登记一个工具：

```js
m.emit("note/added", { title: "milk" });
m.settle();
m.emit("note/added", { title: "rent" });
m.settle();
// tools 上有 milk 与 rent

m.dispose(r);   // r 是 reminder
m.settle();
// tools 上什么也不剩
```

反应里做的事挂在反应子 fiber 上，反应子 fiber 是插件的子 fiber，所以卸载插件时一并撤掉。事件只投递给 Active 的插件。
处理器的体里不能 `provide`：反应随事件来去，提供的键只能在启动时给出。

## 5. 外部世界与持久数据

**外部读取。** 插件要读外部的东西（配置文件、环境）时，用 `(read (world 请求))` 向外部世界问：

```racket
(define-plugin motd
  #:inject (tools)
  (m <- read (world (record [kind "setting"] [key "motd"])))
  (when (field m enabled)
    (put tools (record [name "motd"] [public #t] [exec (js "tutorial/payload/greet.js" (field m text))]))))
```

外部世界由宿主交给运行时：

```js
let motd = { enabled: true, text: "Good morning" };
const m = new Manager({ world: (who, req) => (req.key === "motd" ? motd : undefined) });
m.install(P.tools_host);
m.install(P.motd);
m.settle();
// motd 工具: "Good morning, Ann!"

motd = { enabled: false, text: "" };
m.settle();          // 什么也不动: 回答是记住的
m.reconfigure();     // ["motd"]: 重新问一遍, 只重载回答变了的组件
m.settle();
// motd 工具没有了
```

一次运行里同一个请求总得到同一个回答，运行时记住它。所以外部世界在一次运行里是确定的输入，演算的定理原样适用。
要按新的外部状态重来，宿主调用 `reconfigure`；回答没变的组件不动。外部拒绝（返回 `undefined` 或抛错）时加载失败，
`failure(id)` 的 `kind` 是 `external`。

**条目配置。** 用户给插件写的配置也是外部读取，不过有专门的写法：头部用 `#:config` 声明字段，`(c <- read config)` 读。

```racket
#:config ([host string] [port int 8080])   ; host 必填, port 不写时是 8080
(c <- read config)                         ; 之后用 (field c host)、(field c port)
```

缺了必填的字段或类型不对，插件就不加载，报错里列出每个有问题的字段；改对以后它按新配置重来。

**持久数据。** 插件自己的状态要跨重启保留时，声明成数据：

```racket
(define-plugin counter
  #:inject (tools)
  #:data ([count int 0])
  (d <- read data)
  (put tools (record [name "count"] [public #t] [exec (js "tutorial/payload/show.js" "count" (field d count))]))
  (on "count/set" (ev)
    (update-data [count (field ev n)])))
```

`(d <- read data)` 读数据，没写过时取默认值；`update-data` 只能写在反应里。**写即更新**：新数据先按声明校验，然后运行时重启
插件，新的一段生命读到新数据。

```js
const c = m.install(P.counter);
m.settle();                                 // count 工具: "count = 0"
m.emit("count/set", { n: 3 });
m.settle();                                 // "count = 3"; m.dataOf(c) 是 { count: 3 }
m.emit("count/set", { n: "three" });
m.settle();                                 // 仍是 "count = 3": 不合类型的写被丢掉
```

为什么写了就要重启？因为这样插件的每一段生命都只看到一份不变的数据，"重启"与"装上"是同一件事，前面那些关于装、卸、
重新加载的性质都还成立。"启动时读一次、运行时偷偷改而不重启"的写法在这门语言里写不出来。

## 6. 顺序无关

前面每一节都只走了一种顺序。换个安装顺序、换种调度，结果会不会不一样？`run.js` 的最后一项把第 1–4 节的七个插件按 200 种
随机顺序安装，有时装一个就走到静止、有时接着装下一个，调度也按随机种子打乱（`m.settle({ seed })`），再发一个事件，
比较最终状态：

```js
const m = new Manager();
order.forEach((n, i) => { m.install(P[n]); if ((seed >> i) & 1) m.settle({ seed: seed * 31 + i }); });
m.settle({ seed });
m.emit("note/added", { title: "milk" });
m.settle({ seed });
m.snapshot();   // 200 次都相同
```

这就是合流：终态与调度无关。对第 1–3 节的插件，它不是测出来的性质，而是前提成立时 Rocq 里证过的定理；EDSL 让这些前提
按构造成立，测试只是对拍。`relay`、`reminder` 用了反应，合流定理不含反应（证书里写成"合流（反应除外）"，见第 8 节），
对它们这里只是测到了同样的结果。

## 7. 编译器替你挡下的错误

下面四个程序都在 `tutorial/bad/` 里，`check.sh` 确认它们被拒。

**用了没有声明的键**，展开期就报错，指向源码位置：

```racket
(define-plugin hello
  (put tools (record [name "hello"] [exec (js "tutorial/payload/greet.js" "Hello")])))
```

```
tutorial/bad/undeclared.rkt:4:7: put: 键 tools 没有在 #:inject 或 #:local 或 #:provide 或 #:optional 中声明
```

**想用宿主语言检查操作的结果**，写不出来：

```racket
(s <- read settings)
(when (string=? (field s word) "Hi") …)
```

```
tutorial/bad/host-code.rkt:7:8: expr: 不是这门语言的表达式: 只有字面量、<- 或 on 绑定的名字, 以及 field、record、list、present?、js、eq?、not; 操作的结果只能交给这些组合子, 宿主语言的函数在这里用不了
```

**只在一个分支里提供键**，分析器拒绝，不生成 JS：

```racket
(define-plugin settings
  #:optional (defaults)
  #:export (settings)
  (d <- read defaults)
  (when (present? d)
    (provide settings (record [word (field d word)]))))
```

```
../tutorial/bad/partial.rkt:3: 错误: 插件 settings 有一种走法启动完了却没有提供 settings (比如某个分支里漏了 provide): 依赖 settings 的插件会一直等下去. 每种走法都要恰好提供一次 settings. [I1 提供的线性]
```

**依赖成环**，链接期拒绝：

```racket
(define-plugin clock    #:inject (calendar) #:export (clock)    (provide clock (record)))
(define-plugin calendar #:inject (clock)    #:export (calendar) (provide calendar (record)))
```

```
../tutorial/bad/cycle.rkt:3: 错误: 插件 clock、calendar 互相等待 (clock -> calendar -> clock: 依赖对方导出的名字, 或 spawn 对方), 谁都启动不了. 要拆开这个环.
```

另外还有几类错误不必去记：分析器会查出来，报错写成作者看得懂的话。比如自己的键先 put 后 provide；往可选依赖 put，却没有
写在 `(when (present? x) …)` 里；子插件依赖的导出名，父插件没有声明。完整的清单见 REFERENCE.md 第 8 节。

## 8. 检查插件，再放到真实的 Cordis 上

**契约证书。** `cert.mjs` 对每个插件写出它满足哪些前提、每条靠什么成立、因而得到什么保证：

```sh
node cert.mjs out/racket/tutorial.ast
```

`journal` 一份是：

```
## journal: 合流

组件 (2): journal, journal-tools

- M △ S1、S2 按构造 (只碰声明的键, provide 的键静态声明); S3 靠载荷纪律 (lint.js、模块闸门)
- B ✓ Bounded 按构造 (没有递归, 最长启动路径 3 步); 秩经链接期检查 (1–2)
- E △ R1、R2 按构造 (效应与逆一起入栈, on 编译成子 fiber); 1 处资源, 原语的逆是真的逆与载荷里的工厂是义务 (R4)
- K ✓ EDSL 取 G 为全关系, 只碰 EDSL 自己的贡献键
- T ✓ 分析器: 2 个组件每条到 done 的路径恰好提供每个声明的键一次, 自己的键在 provide 之后才用
- D ✓ C2 分支只按操作结果 (read、read?、ext、entry); C4、C5 写不出来 (没有 dispose 子 fiber、读分发结果的形式)
- V ✓ 贡献服务已证 (Contrib.v)
```

✓ 是按构造或经检查成立；△ 是另靠一条约定。`journal` 有两个 △：M 是载荷纪律，每个插件都有，因为载荷是不透明的 JS；E 是
资源模块的 `release` 是不是真的逆。第一行的"合流"是到达的保证点。`relay`、`reminder`、`counter` 用了反应，写成"合流
（反应除外）"：合流定理不含反应。

**其余几样检查：**

```sh
node ../checker/link/cli.mjs check --conflicts warn out/racket/tutorial.ast   # 链接期: 秩, 无环
node reach.mjs out/racket/tutorial.ast                                       # 改了谁会重启谁
node lint.js out/racket/tutorial.js                                          # 载荷纪律
```

`reach.mjs` 的一行，例如 `settings: 波及 2 个组件, 每个至多一次 (greeter)`：重启 `settings` 只会让 `greeter` 跟着重来，而且至多
一次。`lint.js` 找出这张表用到的五个载荷，列出唯一的逃生口 `tutorial/payload/store.js`，报告没有问题。

**真实的 Cordis。** 下面的命令默认用 dsh 的 Cordis（`checker/setup.sh` 从 dsh 仓库复制的那份，dsh `9e7a095` 的 `@deepseek-ai/cordis@4.2.1`），不是上游 Cordis；设 `CORDIS_ENTRY` 指向别的 Cordis 的 `src/index.ts` 就换成那一份，`check.sh` 在 dsh 0.4 带的 `@deepseek-ai/cordis@4.3.0`（`a27af8b`）、上游 rc.16（`8dece7f`）、私有 fork 的核心（`cordis@4.0.0-rc.16+fork.13`）与基于 fork 的 dsh 的兼容包（`@deepseek-ai/cordis@4.2.1+fork.14`）上也各跑一遍（README.md "两条线"）。生成的插件经适配层 `runtime/cordis.js` 变成普通的 Cordis 插件：

```js
import { Context } from '@deepseek-ai/cordis'
const { toCordis, contributions } = require('../runtime/cordis.js')

const root = new Context()
root.plugin(toCordis(P.tools_host))
const greeter = root.plugin(toCordis(P.greeter))
const journal = root.plugin(toCordis(P.journal))
// … 等 Cordis 静止
contributions(root, 'tools')   // greet、list、write
```

`tutorial/cordis.mjs` 把第 2、3 节的过程在真实的 Cordis 上重走一遍，结果相同。在仓库根目录下运行：

```sh
node --no-warnings --import ./edsl/register.mjs edsl/tutorial/cordis.mjs edsl/out/racket/tutorial.js
```

在 dsh 的 Cordis 与上游 Cordis 上，适配层替插件补上 Cordis 本身不给的东西：撤销按后进先出串行执行（Cordis 本来并发执行 disposer）、可选依赖、失败按视图记录、
导出名按优先级选（通用线）。在 fork 线上（fork 的核心与兼容包），前三样由 fork 的核心与 `@cordisjs/freer` 做，适配层只做翻译。

## 9. 接下来

- 写自己的插件：把 `template/` 复制到仓库外，`node <edsl>/pack.mjs .` 打成独立的 npm 包，`node test.mjs` 测它，REFERENCE.md 1.4 与 9.5 节。
- 碰宿主已有的服务（dsh 的 `tools`、`webServer`、agent 作用域）：`#:host dsh`，端口表 `hosts/dsh.json`，REFERENCE.md 第 5 节；
  改写真实插件的例子在 `racket/dsh.rkt`（用到 `part` 与 `#:late` 的是 `edsl-agent-compare`、`edsl-onebot-qq`、`edsl-skills-manager`），每个改写在 edsl/PROTOTYPE.md(EDSL.md 第 10 节)有一小节。
- 多个插件写同一个宿主值（解析序、包装函数）：层目标，docs/extensions/LAYERS.md。
- 调用期才起子进程、开计时器：原语 `calls`，REFERENCE.md 7.2 节。
- 用 OCaml 写：同样的语言在 `ocaml/` 里是一个 tagless final 的签名（`sym.ml`），键与形状由类型检查；`part` 与 `read_late` 在
  `ocaml/blocks.ml`，例子是 `ocaml/part_plugins.ml`。
- 重复的结构：语句模板与插件模板，REFERENCE.md 3.7 节。
- 换版本：`upgrade.mjs` 判定一次升级能不能中途换，edsl/PERSIST.md 第 4 节。
- 这些保证从哪里来、哪些还靠约定：docs/CONTRACT.md、edsl/EDSL.md 第 13、15 节。
