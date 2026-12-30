# EDSL 的 freer 扩展与两条后端线

本文件是 [EDSL.md](EDSL.md) 的第 21–37 节(21–34 节 2026-12-25 从那里挪出来,节号不变;35–37 节直接写在这里)。不带文件名的节号:第 21–37 节指本文件,
10.N 指 [PROTOTYPE.md](PROTOTYPE.md),其余指 EDSL.md。

本文件是按日期记的日志:每节写当时做了什么、怎样查的,后来的改动在原处加注,不改写旧的叙述。**现行的规则见 [REFERENCE.md](REFERENCE.md)
9.4**(回卷、catch、并发、中途等待、证明的范围、两条线与版本),两处不一致时以 REFERENCE.md 为准;版本以 `runtime/cordis-versions.js`
为准,28.1 的表只记到写它的时候。

## 21. 局部回卷(2026-12-23)

`theories/Ext/Rewind.v` 的局部回卷在 rt.js 上的实现,程序写成 freer 形式。Cordis fork 上原先的版本(`c24e2f1`)只能重跑程序、按位置认回留下的效应(docs/SUGGESTIONS.md 8.1 第 2 条);这里从撤到的地方真正续上,并与演算逐步对拍(difftest/README.md"局部回卷的对拍")。

### 21.1 写法

插件声明 `freer: true` 时,`body()` 交回一个节点,而不是生成器:

```js
{ op: I.put("b", 1), next: (out) => /* 下一个节点 */ }   // 一条指令和它的续延
{ done: true }                                         // 加载完
```

节点是值,同一个节点可以再走一次。`_run` 每把一项压进撤销栈,就在这一项上记下交出这条指令的节点(`at`)。回卷之后从栈顶那一项的 `at` 继续,即对它调 `next`。生成器做不到这一点:它只能跑一次,也不能复制。不声明 `freer` 的插件照旧用生成器,行为不变。

演算的程序本来就是这个形状:`POp k a κ` 里的 κ 就是 `next`。

### 21.2 规则

一个 fiber 声明了 `rewind: true` 和 `freer: true`、是根 fiber(2026-12-27 以前还要求不提供、没 spawn 过,21.5、21.6),它的 target 变了时不整个卸载,而是:

| rt.js 的一步 | Rewind.v | 做什么 |
|---|---|---|
| `rewind ks divert\|leave` | `es_rewind` | 转去卸载(`f.rew`),ks 是声明的依赖里解析变了的键 |
| `done` | `es_done` | 撤销栈只剩不碰 ks 的 put 与读(`Kept`)时,回到 Loading 并等着(`f.wait`)。视图去掉 ks,程序换成栈顶的 `at` |
| `resume` | `es_resume` | 等着时,全部依赖都能解析、留下的键没变,就换上完整的视图,照常加载 |
| `give divert`,或 `restart` | `es_give` | 等着时留下的键变了、被 dispose 或 restart,就放弃(`f.give`),转去卸载 |
| `deeper ks'` | `es_deeper` | 放弃途中又有键变了(ks'),而栈里只剩不碰 ks' 的项,就带着 ks ++ ks' 再等 |
| `undo`、`unloaded` | `es_undo`、`es_rew_unloaded`、`es_unloaded` | 撤不到 `Kept` 就一直撤,卸载完回到普通的 fiber |
| `retire #m` | `es_retire` | 撤到 spawn 项时先处置子 fiber m,等它卸载、移除,再 `undo spawn`(21.6) |

2026-12-24 起 rt.js 还留下不碰任何键的资源与 `on` 登记(第 32 节)。`Ext/RewindKeyFree.v` 证明这仍是 `Kept`:资源读作世界键上的操作,`on` 登记不是项。

演算允许的比 rt.js 做的多:ks 可以任取,`Kept` 成立后还可以接着撤,被 dispose 的 fiber 也可以更深地回卷。rt.js 每处都取一个确定的选择:ks 取变了的键,`Kept` 一成立就停,dispose 之后不再回卷。

等着的 fiber 处在 Loading,视图里没有去掉的键,所以不挡那些键的提供者卸载(守卫 `held` 只看视图)。它也不挡耐心调度(第 16 节):"没有 fiber 在加载"不把等着的算进去,否则去掉的键的提供者永远开始不了。

### 21.3 前端

两版前端都可以声明回卷:Racket 写 `#:rewind`,OCaml 写 `~rewind:true`。声明了的插件生成 freer 形式,其余插件的输出一个字节都不变。

- **形式。** 每条指令是 `return { op: 指令, next: (输出) => { 余下 } };`,`done` 是 `return { done: true };`,`fail` 是 `return { op: I.fail(…), next: null };`。
- **处理器。** `on`、`each` 的处理器写成 `(x) => { … }`,也是 freer 形式。运行时给反应子 fiber 带上父插件的 `freer`。
- **顺序组合。** 生成器形式里,`(when c s)` 之后的语句靠带标签的块和 `break` 接上;freer 形式里 `break` 跨不过续延的函数边界,于是把后面的语句写成局部函数 `const L1 = () => { … };`,两个分支走完都 `return L1();`。
- **AST。** 多一项 `(rewind)`。链接检查、证书、波及分析、升级检查照常读它。
- **提供。** 声明了回卷的插件可以提供、导出(2026-12-27 起,21.5)。原先 Racket 版在展开期报错,OCaml 版在生成时报错(`invalid_arg`),因为 rt.js 只回卷不提供的根;演算同日放开(`Ext/Rewind.v` 的 `es_rewind` 换成 `TotF`),两个运行时随后跟上,拒绝去掉。spawn 过的插件同日起也回卷(21.6);被 spawn 的插件声明了也不回卷,只是照常卸载,这一点没有做成静态检查。

21.4 第一条要求续延能调第二次,前端生成的代码按构造满足它:语言里没有可变变量,前缀绑定的值只经续延的参数流到后缀,续延调第二次时看到的是同一组值。示例是 `racket/rewind.rkt` 与 `ocaml/rewind_plugins.ml`(两版逐字相同),`test/rewind.js` 在 rt.js 上跑它们:换了 config 的提供者之后,读 config 之前的 put 留着,之后的重做,反应照常。提供 x 的 `x-maker` 与它的依赖者 `x-user` 也在里面(21.5),读之后 spawn `s-kid` 的 `s-maker` 也在(21.6),`test/freer.mjs` 另在 fork 线上跑它们。

### 21.4 前提与局限

- **续延要能调第二次。** 后缀不能改写前缀捕获的可变状态,状态要放在续延的参数里。手写的节点不检查这一点;前端生成的按构造满足(21.3)。
- **输出。** 撤销栈的每一项除了节点,还记下这条指令的输出,续上时把它交给 `next`。put 的输出是 `undefined`,对应 `Services/Listeners.v` 的输出 `tt`;读的输出是读到的值。对拍覆盖 put 与读(difftest/README.md"局部回卷的对拍"),读到的值除外:演算的输出是 `tt`。
- **读入栈。** 生成器写的插件,读不入撤销栈。freer 插件的读入栈,逆是恒等,和演算一样(演算的读也是 `POp`)。否则,按换掉的键上读到的值做的 put 不在那个键上,`Kept` 会把它留下,留下的就是按旧值做的效应。读入栈之后,这样的 put 压在读的上面,要撤到读之前才算 `Kept`。比较用插件写的名字(`name`),所以键卫生模式下也能回卷。
- **Cordis 上照常从头跑。** `runtime/cordis.js` 遇到节点就用 `fromFreer` 逐条交出指令,和生成器一样跑;Cordis 不能从中间续上。(12-25:`fromFreer` 删去,通用线拒绝 freer 程序,见第 34 节。)
- **恢复点由 rt.js 计算,演算只给前提。** `es_done` 的程序 P 由前提 `Tr`/`Corr` 刻画,规则本身不计算它。对拍用 `ExtractRewind.v` 的 `rwalk` 沿留下的项走程序体,读出前提要求的程序,再要求 rt.js 续上之后每一步的指令都与它相同。`rwalk` 满足前提这一点没有证明。

### 21.5 提供东西的插件也回卷(2026-12-27)

`theories/Ext/Rewind.v` 在 cordis-rocq `e5dd5ee` 把 `es_rewind` 的"不提供"(`cprovs = []`)换成 `TotF`:程序在每条走到 `Done` 的路径上提供组件的每个键。`Kept` 不变,留下的只有不碰变了的键的操作项,所以回卷总要撤掉自己的提供项,撤它走核心的 `LUndo` 与守卫 `held`,依赖者先卸载(PRINCIPLES.md 第 3 节)。两个运行时一起跟上(P8),前端去掉拒绝:

- **rt.js。** `_rewindKeys` 去掉 `p.provide.length > 0`。别的不用改:`keptBy` 不留提供项(提供既不是不碰键的项,也不是 put、读、层);`_undo` 在还有别的 fiber 解析本 fiber 的任何一个提供时一项也不撤,回卷之后的卸载走的就是它;回卷的 fiber 离开 active,`visible` 不再把它的绑定给依赖者,依赖者的 target 变成 ⊥,照常卸载。`TotF` 由分析保证(每条路径恰好提供每个声明的键一次,REFERENCE.md 8.2 的 I1),运行时不查。`test/rewind.js` 加了三项:依赖者先卸载、提供之上的 put 也等着、读之前的 put 留着、续上后依赖者重新加载;等着时提供的键不在、依赖者也不在;生成的 `x-maker`。
- **fork 核心。** `+fork.12`(fork `5eb502f`):`_canRewind` 不再要求没有提供(仍要求没有子 fiber);`_rewind` 先像 `_unload` 那样等依赖者放手,再逐个撤;核心的 `provide` 在加载的日志里留一条 `provision` 记录,切点不晚于第一条,所以留下的前缀里没有提供,嵌在 effect 里的提供也算;回卷之后还有提供在(在日志之外做的)就放弃、整个卸载。fork 的 freer 测试加了三项(依赖者先卸载、提供在读之前也撤掉并从它续上、等着时服务不在)。
- **适配层。** `runtime/cordis.js` 给 `@cordisjs/freer` 的 `rewind` 选项不再看 `provides`。fork 线上 freer 程序的 provide 推迟到走完才真的做(加载中记在 `pubs` 里,22.5),这条指令的 effect 有屏障(碰全部声明的依赖,第 32 节),所以任何依赖变了都撤到它下面,与 `keptBy` 一致;撤它时撤掉真的提供,要等依赖者放手。
- **版本。** 版本表加 `cordis@4.0.0-rc.16+fork.12` 与兼容包 `@deepseek-ai/cordis@4.2.1+fork.13`(deepseek-harness `fork-core` 的 `b2d0b2b`,兼容层同 `.11`,核心换成 `+fork.12`);`+fork.11` 与兼容包 `.12` 改为不支持:声明 rewind 的提供者在那里整个重新加载,rt.js 只撤到不碰变了的键。
- **对拍。** `difftest/ExtractRewind.v` 的 `RRewind` 把 `provs = []` 换成 `rtotf`(`AllDoneProv` 在输出为 `tt` 的服务上的判定);`rwalk` 不变(留下的都是操作)。组件库加了两个提供键的回卷组件与一个依赖者,长度 3 的 47 940 次运行全部一致;自检 `no-held` 被查出(difftest/README.md"提供者的回卷")。
- **终止性。** 起初 `Ext/RewindTerm.v` 只对不提供的 fiber 的回卷证了(`LeafStep`)。同一天度量改成按秩逐层(每个 fiber 一项,放在它的秩那一层),提供者撤提供项改的是上层依赖者的目标,低层不变,所以对一切扩展步都终止(`rewind_terminates`、`rewind_converges`;edsl/PRINCIPLES.md 第 4 节第 11 条)。

### 21.6 spawn 过的插件也回卷(2026-12-27)

`theories/Ext/Rewind.v` 同日再去掉 `es_rewind` 的"不持有 spawn 项"(`NoSp`),只留"是根"。`Kept` 不变,不留 spawn 项,所以回卷总要撤掉自己的子 fiber:核心先 `LRetireChild` 处置子 fiber(守卫 `held` 照旧),子 fiber 照常卸载、移除,`LUndo` 再撤 spawn 项。扩展演算加一条 `es_retire`,就是回卷中的 `LRetireChild`;终止性的回卷项改用核心的 `muW`,它按 `Termination.Wt` 计项,`LRetireChild` 也让它变小(PRINCIPLES.md 第 3 节)。两个运行时一起跟上(P8),前端本来就没有这条拒绝:

- **rt.js。** `_rewindKeys` 去掉"撤销栈里有 spawn 项就不回卷"。别的不用改:`keptBy` 不留 spawn 项(反应子 fiber、each 成员也是 spawn 项);`_undo` 撤到 spawn 项时子 fiber 还在就先把它标成 dispose(日志 `retire #m`),等它移除再撤这一项。续上时撤销栈里没有 spawn 项,程序走过 spawn 时照常起新的子 fiber,作用域从头数(`_recount`,2026-12-30 起;此前接着旧的往后数,见 [PARTS.md](PARTS.md) 5.4 节末)。`test/rewind.js` 加了三项:spawn 在读之后(子 fiber 先处置、移除,读之前的 put 留着,续上后重新 spawn)、spawn 在读之前(也撤,于是撤到它之下)、生成的 `s-maker`;原来"有反应子 fiber 就整个重来"的那项改成回卷、资源不重新获取。
- **fork 核心。** `+fork.13`(fork `0abf12c`):`_canRewind` 不再要求没有子 fiber;`_rewind` 的切点不晚于第一个处置子 fiber 的效应,子 fiber 自己的效应与嵌着它的效应都算(`_holdsChild` 沿效应树找),在日志之外起的子 fiber 本来就不留。子 fiber 的 `dispose` 等它卸载完、从父 fiber 摘下才返回,所以逐个撤时撤到它就是 `es_retire` 之后的 `es_undo`。fork 的测试改了一项(核心: 有子 fiber 时回卷,子 fiber 先下、续上后再起),freer 加了两项(spawn 在读之后、之前)。fork 自己的七个包 512 个测试全过。
- **适配层。** 只改注释:fork 线上 spawn 的子 fiber 留在核心的子 fiber 表里(37.5),核心据此找切点。
- **版本。** 版本表加 `cordis@4.0.0-rc.16+fork.13` 与兼容包 `@deepseek-ai/cordis@4.2.1+fork.14`(deepseek-harness `fork-core` 的 `d5727b7`,兼容层同 `.11`,核心换成 `+fork.13`);`+fork.12` 与兼容包 `.13` 改为不支持:声明 rewind、spawn 过的插件在那里整个重新加载,rt.js 先处置子 fiber 再撤到不碰变了的键。
- **对拍。** `difftest/ExtractRewind.v` 的 `RRewind` 去掉 `rnosp`,回卷中的 `LRetireChild` 映到 `es_retire`。组件 c6(先 spawn 再 put)原来不能回卷,现在能;另加 c14(读之后 spawn)。长度 3 的 56 380 次运行全部一致;自检 `no-retire`(撤 spawn 项时不处置子 fiber)有 1 320 次分歧,都是演算的 `LUndo` 不可用(栈顶是 spawn 项、子 fiber 还在)。
- **仍是根。** 被 spawn 的插件不回卷。非根的 fiber 等着时组件是 `drop c ks`,核心不变式要子 fiber 的组件就是父 fiber spawn 的那个(`Progress.SpawnProv`、`Episode.Corr` 的 `co_spawn`),放开要先改这两条。

## 22. 局部 catch(2026-12-24)

有了 freer 形式(第 21 节),程序可以标一个选择点:`try A else B`。A 中途失败时,fiber 不整个卸载,而是撤到选择点,保留之前的项,改走 B。演算一侧是 `theories/Ext/Catch.v`,rt.js 与它逐步对拍(difftest/README.md"局部 catch 的对拍")。

### 22.1 写法

```racket
(try ((put tools (record [name (field cfg prefix)] …))
      (when (not (field cfg enabled)) (fail "disabled")))
     (else (put tools (record [name "plain"] …))))
```

OCaml 写 `try_ 主体 handler`。两条路走完都接着往下。生成的 JS 是 freer 形式,用两条控制指令:

```js
return { op: I.try((() => { /* handler 的节点 */ })()), next: () => {
  /* 主体; 走完是 */ return { op: I.endTry(), next: () => { /* 余下 */ } };
} };
```

`I.try(handler)` 开一个选择点,`handler` 是节点,而不是函数。`I.endTry()` 关掉最近开的那个。两条都不是演算的步:`freerGen` 在交出下一条指令之前就处理掉它们,不进撤销栈,也不出现在 rt.js 的日志里。

用了 `try` 的插件自动生成 freer 形式,不必另外声明。前端先按生成器形式试渲染一遍,见到 `try` 就改用 freer 形式重来。生成的插件有 `freer: true`,但没有 `rewind: true`。

### 22.2 规则

`_ctl` 在 `I.try` 处记下一帧 `{depth: 撤销栈的长度, handler}`,在 `I.endTry` 处弹掉。每压一项进撤销栈,这一项也记下当时开着的帧(`frames`),这样局部回卷续上时(第 21 节)也能恢复它们。

加载中失败时,如果还有开着的帧,且 fiber 满足下面的条件,就记下最内层的那一帧(`f.catching`):

- 没 dispose;
- 失败是程序失败(`fail`、抛错)或操作失败(被拒、解析不了)。

12-27 以前还要求是根 fiber、不提供、撤销栈里没有 spawn 项;这三条去掉了,见 22.5。

| rt.js 的一步 | Catch.v | 做什么 |
|---|---|---|
| `undo` | 核心的 `LUndo` | 照常一项项撤 |
| `catch` | `cs_catch` | 撤到这一帧记下的栈深时,回到 Loading:错误清掉,程序换成 handler,外层的帧照旧开着 |
| `begin` | `cs_home`,然后 `LBegin` | 重新加载从主体开始:上回走过的 handler 不算数 |

撤到栈深之前被 dispose 的,不再接,一直卸载到底。handler 里再失败,由外层的帧接住(嵌套);没有外层的帧就整个卸载。

演算允许的比 rt.js 做的多。`cs_catch` 不规定在哪个栈深接,只要求留下的项恰好是 handler 那一路的一段前缀(`Tr`/`Corr`);它也不管 `endTry`。rt.js 取一个确定的选择:最内层的开着的帧,撤到它的栈深就接。这样留下的正是选择点之前的项。主体做过的项都撤掉了,哪里也不再持有,所以不留痕迹(`catch_no_trace`)。

### 22.3 前端

- **AST。** 多一种形式 `(try 主体 handler)`。`reach.mjs`、`cert.mjs`、`upgrade.mjs` 把它当作 `seq` 那样往两边走。
- **分析。** 路径开头记一个 `(try)`,主体与 handler 的路径都列出。主体失败的路径也检查声明。
- **拒绝。** 只有 `par` 的分支里的 `try`(第 25 节)。12-27 以前分析器还拒绝 `try in a plugin that provides` 与 `try in reaction`,反例 `racket/bad/try-provide.rkt`、`try-react.rkt` 与 OCaml 版的 `Negative.Try_provide`、`Try_react`;运行时放开以后都删了,两个插件改成了正例 `try-provider`、`try-reactor`(22.5)。
- **示例。** `racket/catch.rkt` 与 `ocaml/catch_plugins.ml`,两版逐字相同。`test/catch.js` 在 rt.js 上跑它们,另有手写节点的检查:撤到选择点、嵌套、关掉之后的失败、重新加载回到主体、提供者、spawn 过的与子 fiber 也接、dispose 了的不接。`test/freer.mjs` 在 fork 线上跑 `try-provider`、`try-reactor`。

### 22.4 前提与局限

- **外部失败不接。** `ext` 被拒、子进程崩溃之类取决于世界与调度。接住它们,加载的结局就随世界与调度变了。程序失败与操作失败在同一个视图下是确定的。
- **合流与终止没有证明。** catch 让加载的结局取决于它的失败。程序失败在固定视图下是确定的,所以合流应当保持,但没有证明。终止要求 handler 不绕回主体:前端写出的选择点只会从主体换到 handler,对拍的实例(`(i, sw)` 里 sw 只增不减)也是这样,但没有给出度量。
- **在 Cordis 上不接。** `fromFreer` 跳过两条控制指令,直接走主体:主体里的失败照常让加载失败。(12-25 删去,见第 34 节。)
- **恢复点由 rt.js 计算,演算只给前提。** 同 21.4 末条:对拍用 `ExtractCatch.v` 的 `cwalk` 沿留下的项走 handler 那一路的程序,读出前提要求的程序,再要求 rt.js 之后每一步的指令都与它相同。`cwalk` 满足前提这一点没有证明。

### 22.5 提供者、子 fiber、spawn 过的也接(2026-12-27)

`theories/Ext/Catch.v` 在 cordis-rocq `2a4193c` 去掉了 `cs_catch` 的三条前提(根、不提供、不持有 spawn 项),证明一字未改就通过:`wf_view` 已经说 fiber 的视图里没有自己拥有的绑定,`Rewind.sw_wf_any` 对留下的 spawn 项保持 `wf_parent`。撤掉的部分走核心的 `LUndo`,守卫照旧:提供项要等没人持有才撤,spawn 项要先处置子 fiber。`cs_catch`、`cs_home` 保留 parent。之后两个运行时一起放开(PRINCIPLES.md P8:同一种语言在两条线上意思相同),前端去掉两条拒绝:

- **rt.js。** `_catchable` 只看没 dispose、失败的种类。撤到选择点本来就经 `_undo`:提供项在有人解析时不撤(加载中的提供者不 visible,通常没人解析),spawn 项先把子 fiber 标成 dispose、等它移除。试运行(第 23 节)同样放开,撤掉的 provide 不再算自己提供的。
- **fork 核心。** 加载句柄的 `canUndo` 原来是"不提供服务、没有子 fiber",现在只要求没处置(fork `6c75e52`,版本 `4.0.0-rc.16+fork.11`)。提供与子 fiber 本来就是日志里的效应(`ctx.provide`、`ctx.plugin` 都经 `fiber.effect`;在 freer 的 effect 里做的嵌在那个 effect 下),`undoTo` 逐个调它们的撤销:提供的撤销等依赖者放手,子 fiber 的撤销等它安定。所以不用另把它们记进日志。fork 的测试加了三项(提供者、有子 fiber、子 fiber 自己接)。
- **适配层。** `runtime/cordis.js` 给 `@cordisjs/freer` 的选项从 `catch: isFreer && top && !provides` 改成 `catch: isFreer`。fork 线上 freer 程序的 provide 本来就推迟到走完(`end`),加载中只记在 `pubs` 里,撤掉时从中删去。
- **版本。** 版本表加 `cordis@4.0.0-rc.16+fork.11` 与兼容包 `@deepseek-ai/cordis@4.2.1+fork.12`(deepseek-harness `fork-core` 的 `3a41d51`,兼容层同 `.11`,核心换成 `+fork.11`);`+fork.8`–`.10` 与兼容包 `.11` 改为不支持:旧的 `canUndo` 下 freer 程序在提供者、spawn 过的插件里不接,与 rt.js 不同。
- **对拍。** `difftest/ExtractCatch.v` 的 `ccatch` 去掉同样三条前提、保留 parent,`cwalk` 多走提供项(`PProvide`,状态等于提供时的初始状态)、spawn 项(`PSpawn`,子 fiber 的组件相同),自己提供的键上的操作按 `Corr` 查更早留下的提供项;`TProg` 多一条 `TSpawn`。组件库多了提供者、自己键上的 put、主体里的 provide、spawn 过的与子 fiber 的选择点(difftest/README.md)。

## 23. 试运行(2026-12-24)

`Manager.dryRun(what, { instance, limit })` 按现在的状态把一次加载走一遍,不改状态,也不执行效应。它交回会走的每条指令、结局和留下的效应。`what` 有两种:

- 已安装的 fiber 的 id:当作它此刻从头加载,它自己现有的绑定不算冲突;
- 一个插件对象:当作此刻装上的根。

### 23.1 做什么,不做什么

| 指令 | 试运行里 |
|---|---|
| `read`、`readOpt`、`entry`、`data`、`await` | 照常解析,交回真的值;freer 插件的读记进效应(同 rt.js 入栈) |
| `put`、`provide`、`spawn`、`on`、`each` | 只记下。`provide` 只与别人的绑定或自己重复的冲突 |
| `emit` | 不投递 |
| `updateData` | 不写 |
| `resource` | 不获取,句柄是占位 `{ dryRun: true }`。DSL 只能把句柄交给载荷,所以占位不影响控制流 |
| `ext` | 用记住的回答(`this.answers`),没有就停下 |
| `par` | 按 rt.js 的默认挑法(轮流)交错 |

选择点照 rt.js 的规则接住失败(`_catchable` 的那些前提),撤到帧的深度,改走 handler。

结局(`outcome`)有六种:

| 结局 | 含义 |
|---|---|
| `active` | 走完 |
| `failed` | 加载失败。效应为空:失败的加载什么也不留 |
| `blocked` | 依赖不在,开始不了 |
| `needs-world` | 要问一个还没记住回答的 `ext` |
| `waits` | `await` 的键不在(第 26 节) |
| `limit` | 走满了步数上限 |

### 23.2 预测成立的条件

条件是:从现在到这个 fiber 加载完,别的 fiber 一步也不走。演算里 fiber 自己的 `LStep` 只看视图与绑定,所以这时预测等于真的加载。别的 fiber 走了,视图或绑定就可能变,预测作废。

这一点没有证明,有测试。`test/dryrun.js` 跑 2000 个随机程序(带 `try`、`provide`、`fail` 与读),比较三样:预测的结局与一次独自加载相同,走完时预测的效应与实际的撤销栈相同,试运行前后状态的规范序列化(`snapshot()`)不变。另查了已安装的 fiber、`needs-world`、资源与 `emit`,以及生成的 `namer`、`nested`。`test/par.js` 末项对带 `par` 的随机程序也查了一遍。

## 24. 有界循环(2026-12-24)

```racket
(loop (n (field cfg names)) #:max 4
  (put tools (record [name n] …)))
```

OCaml 写 `loop ~max:4 e (fun n -> …)`。语义是:对列表 `e` 的每一项走一遍体,再接着往下。`e` 不是列表,或长过上界,就是程序失败(`loop: not a list of at most 4`),可以被 `try` 接住。

**上界是写在源码里的正整数常量。** 启动程序因此仍然有界(第 19 节的 L1,`Bounded`)。演算本来就允许按读到的值决定程序走向(续延 κ 依赖输出),循环只是把有限次的展开写短了。不需要新的演算规则。

**两种生成形式。**

- 生成器形式:`for (const x of xs) { …; continue; }`。
- freer 形式:按下标递归的局部函数 `const L = (i) => { … return L(i + 1); }; return L(0);`。`continue` 跨不过续延的函数边界,所以要这样写。

插件里同时有 `try` 等时会改用 freer 形式。

**分析。** 循环有四类路径:

- 值不对时的失败路径;
- 走零次的路径;
- 每条走到体末尾的路径重复上界那么多次;
- 体里失败的路径,照原样。

所以循环里 `provide` 会被拒:零次的路径漏了 provide,两次的路径提供了两次。反例是 `racket/bad/loop-provide.rkt` 与 `Negative.Loop_provide`。

**示例与测试。** 示例是 `racket/catch.rkt` 的 `lister`(try 包着循环)与 `plain-lister`(生成器形式),OCaml 版逐字相同。`test/loop.js` 检查以下几点:

- 两种形式;
- 超过上界时 `lister` 改走 handler,`plain-lister` 整个失败;
- 列表变了与空列表;
- 值不是列表;
- freer 形式的重跑。

## 25. fiber 内的并发(2026-12-24)

```racket
(par ((a <- ext (record [ask "left"]))
      (put tools (record [name "left"] … (js "payload/echo.js" a))))
     ((b <- ext (record [ask "right"]))
      (put tools (record [name "right"] …))))
(put tools (record [name "gathered"] …))
```

OCaml 写 `par [ a; b ]`。`par` 至少要两个分支。各分支交错着走,全走完再接着往下。分支里绑定的名字出不了分支。

### 25.1 运行时

生成的是 freer 形式:

```js
return { op: I.par([(() => { /* 分支 0 */ })(), (() => { /* 分支 1 */ })()]), next: () => { /* 余下 */ } };
```

每个分支是一个走到 `{ done: true }` 的节点。

**每个 fiber 上真的交错**(12-25 起；原先只在不提供的根 fiber 上，见 34.3)。fiber 记着一组分支(`f.threads`),每步挑一个分支走一条指令。默认轮流;构造选项 `threads: 种子` 改成随机挑,这是对拍用的。一个分支在等外部回答(`ext`、异步获取)时,别的分支照走。各分支共用撤销栈,分支里压的项标上 `par`。

几条规则:

- **到了的回答先落地。** 这一步就是那个分支的那条指令,在交错里排在这里。
- **分支失败。** 这个分支停下,别的分支不再开始新指令。在途的回答都落地之后,整个加载才失败(`f.failAfter`)。之后落地又失败的丢掉,只算先失败的那个。`par` 外面的 `try` 照常接住。
- **视图变了、`restart`、`crash`。** 都等在途的回答落地,再转去卸载。不分支的加载本来就这样等。
- **分支里嵌套的 `par` 依次走。** 一个分支走完再走下一个(`chainFreer`)。这是交错的一种,也是固定的一种。(12-25 以前子 fiber、提供者里也这样依次走。)
- **分支里不能有选择点和等待。** 分支里的 `try` 是程序失败:撤到它的栈深,会连别的分支的项一起撤掉。键不在时分支里的 `await` 也是程序失败:分支停下时别的分支的项撤不回来。
- **回卷不从分支里的项续上。** `keptBy` 要求栈顶不是 `par` 项:续上的位置只记了一个分支。

在 Cordis 上(`fromFreer`)依次走各分支。(12-25 删去,见第 34 节。)

### 25.2 演算

`theories/Ext/Par.v`。一次加载走出的交错,是按指令生效的次序排成的一个顺序程序。在途的指令生效在它落地的那一步;它不读视图和绑定,所以早发出去不改变什么。`ps_pick` 让 Inactive 的 fiber 换成同一个插件的另一个交错(`sib`,所提供的键相同),之后照常加载。(12-25 起对根与子 fiber 都成立,原先只对根,见 34.3。)

交错是边走边定的,所以这一步要事后读:给定一次运行时的加载,交错就是它走出的次序,开始之前换成的就是这个组件。`Catch.v` 的 `cs_home` 是只有一个固定兄弟的特例。

证明的是 `par_wf_run` 与 `par_no_trace`,`prun_core` 说核心的运行都是扩展的运行。换组件时 fiber 什么也不持有,`Rewind.v` 的换记录引理照用。

### 25.3 对拍

运行时那一侧(交错的读法要靠它成立)由 `test/par.js` 对拍。做法:

1. 生成随机程序:`par` 嵌套至多三层,分支里有 put、read、ext、fail 与嵌套 par,par 外有 try。
2. 用随机的分支挑法、随机到来的异步回答跑一次。
3. 从日志取出走出的交错:立即走完的指令记在走的那一步;在途的记在落地的那一步;推迟的失败排在之后落地的回答后面。
4. 把程序里的 `par` 换成按这个交错逐条交出各分支指令的顺序程序,在不交错的运行时下再跑一遍。不交错的部分由 `difftest/rt` 对拍演算。
5. 比较这个 fiber 的每一步日志、结局、撤销栈与绑定。

20000 个随机程序全部一致(`3f9ecb7` 的 `test/par.js 20000`)。其中走了交错的 5002 个,分支等过回答的 1392 个,失败 5371 个,被 try 接住 880 个。`check.sh` 每次跑 2000 个。

### 25.4 前端

- **AST。** 多一种形式 `(par 分支 …)`,`reach.mjs`、`cert.mjs`、`upgrade.mjs` 逐个分支往下走。
- **生成形式。** 用了 `par` 的插件生成 freer 形式(同 `try`)。
- **分析。** 各分支的路径依次接起来。检查只看一条路径上有什么,不看次序,所以这样接与任何交错的结果都相同。
- **拒绝。** 分析器拒绝两种写法:`try inside a par branch`、`await inside a par branch`。反例是 `racket/bad/par-try.rkt`、`par-await.rkt` 与 OCaml 的 `Par_try`、`Par_await`。原先还拒绝 `par in a plugin that provides`、`par in reaction`,随 rt.js 在每个 fiber 上交错放开(34.3)。
- **示例。** `racket/catch.rkt` 的 `gatherer`(两边逐字相同)。`test/par.js` 在生成的模块上查:`left` 等回答时 `right` 先登记,两个都到了再登记 `gathered`。

### 25.5 局限

- **交错的读法由测试支撑,没有证明。** 证明的只是换组件这一步保持不变式。
- **终止与合流不覆盖。** 它们都是关于固定组件的,换组件后的运行是两次换之间的核心运行。
- **没有共享变量,分支之间也不传值。** 分支只能通过各自的效应互相看见。启动程序看不到贡献(第 3.1 节),所以分支之间实际上看不见彼此。

## 26. 加载中途等待(2026-12-24)

```racket
(define-plugin late-namer
  #:inject (tools)
  #:optional (config)
  (put tools (record [name "early"] …))
  (cfg <- await config)
  (put tools (record [name (field cfg prefix)] …)))
```

OCaml 写 `await k (fun x -> …)`,`k` 是可选键。`await` 读可选键 `k`:在场时与 `read` 相同;不在时不失败,fiber 停在这条指令上(`f.awaiting`),等它出现。

### 26.1 运行时

**停着的 fiber 仍是 Loading,但不算在加载。** 耐心调度照样开始别的 fiber,提供 `k` 的那个也就能开始。不这样,等待者与提供者会互相等。`explain` 报告它在等哪个键,以及那个键为什么不在。

**键出现即视图变了。** 根 freer fiber(没 dispose;提供东西的、spawn 过的也是,21.5、21.6)走第 21 节的局部回卷,不必声明 `rewind`:

1. 只撤碰过 `k` 的项,例如之前 `readOpt k` 得到 null 的那一读和它之后的项;
2. 从撤到的地方续上,重走到 `await`,这回读到值。

之前的项留着,token 不变。别的 fiber(生成器形式、提供者)照常卸载、重新加载。

为此 `_changedKeys` 也比较可选键(视图里记作 `?k`),`dropView` 去掉 `k` 时连 `?k` 一起去掉。以前声明了 `rewind`、又有可选依赖的插件,可选键一变就整个卸载;现在也按它回卷。

### 26.2 演算

`await k` 就是对可选键的 `read k`,只是运行时在键缺席时不走这一步。缺席时走这一步会失败,不走则什么也不改变;调度本来就可以不走任何一步。所以停着的运行仍是演算的运行。

键出现后的就地续上是 `theories/Ext/RewindOpt.v`(2026-12-24 补证),它把 `Rewind.v` 与 `Ext/Optional.v` 合在一起。`Optional.v` 里,fiber 的组件是一对 `(c, S)`:基础组件,加上开始加载时在场的可选键。在场集一变就重载。`RewindOpt.v` 在 `Optional.v` 的扩展步之外加一条 `ro_grow`,前提如下:

- fiber 在转去卸载之后、没有失败;
- 是没 dispose 的根(提供东西的、spawn 过的也算:2026-12-27 起,PRINCIPLES.md 第 4 节第 14 条。此前 `ro_grow` 还要求不提供、不持有 spawn 项,rt.js 在提供者与 spawn 过的根上就地续上超出了演算)。

这时它可以停在撤到一半的地方,变成 `(c, present γ c)` 的 Loading:

- 留下的项不动;
- 视图是新的依赖此刻解析出的(`resolve`);
- 续上的程序由前提给出,同 `es_done`、`cs_catch`:新组件按新视图的一段轨迹(`Tr`),恰好产生了留下的项(`Corr`)。

它相当于 `Rewind.v` 的 `es_done` 紧接 `es_resume`,中间按 `Optional.v` 的 `X-Begin` 换在场集。新视图在续上时已经齐了,所以不需要去掉键的那个组件。

| rt.js 的一步 | RewindOpt.v |
|---|---|
| `rewind k divert` | `ro_x`:`Optional.v` 的转去卸载(在场集变了) |
| `undo` | `ro_x`:核心的 `LUndo` |
| `done` 之后 `resume` | `ro_grow` |

证明的定理:

- `ro_wf_run`:安全,什么也不假设;
- `ro_no_trace`:恢复,撤掉的项不留痕迹,前提同 `StateInv.sinvw_step`;
- `rorun_x`:`Optional.v` 的运行都是扩展的运行;
- `ro_grow_empty`:全部撤光时前提总能满足,这一步就是 `Optional.v` 的重载;
- `ro_kept_pid`:留下的、碰新依赖的项,都是在新视图给的那个 pid 下做的。所以碰了换过提供者的键的项,以及碰了消失的可选键的项,都留不下。

`Print Assumptions` 是 closed。

演算不规定撤到哪里。前提本身可以计算判定:`theories/Ext/RewindOptResume.v`(2026-12-24)的 `cresume` 沿保留的项走新组件的程序体并逐项检查,前提成立当且仅当它有结果(`premise_iff`);程序体不随在场集变、保留的键提供者没换时一定有结果(`ro_grow_same_body`)。它不会自动成立,因为程序体按在场集选。rt.js 的停止点满足前提、续点等于 `cresume` 这一点没有证明,由测试支撑:`test/await.js` 跑随机程序(带 put、read、`readOpt k`、多个 `await k`,三成是生成器形式),比较先装等待者、后装提供者,与先装提供者的一次加载,结局相同。3000 个里就地续上 2145 个,重新加载 855 个(`3f9ecb7` 的 `test/await.js 3000`;`check.sh` 每次跑 2000 个)。另查了:

- token 不变、不撤;
- 撤到那一读之前;
- 生成器形式与提供者整个重来;
- 不挡耐心调度;
- `dispose`、`restart`、试运行(`waits`)与 `explain`;
- 分支里的 `await`。

### 26.3 前端

- **形式。** AST 多 `(await k x 体)`,同 `read?` 那样绑定。
- **生成形式。** 用了它的插件生成 freer 形式:就地续上要从节点重走。
- **检查。** 展开期查 `k` 在 `#:optional` 里;OCaml 版由键的类型查(`'o Key.t`)。分析里与 `read?` 一样记进报告行的 `read?=`。
- **示例。** `late-namer`,两边逐字相同。`test/await.js` 在生成的模块上查:先装停在 `await config` 上,`config` 装上后登记,`early` 不撤。

## 27. 在 fork 上跑 freer 程序(2026-12-24)

第 21–26 节的扩展最初只在 rt.js 上。fork(`alpha-beta-eta/cordis`，私有)的包 `@cordisjs/freer` 把它们搬到 fork 的核心上(核心的回卷 `c24e2f1`，包 `a5b0fe5`)。包最初重跑 `apply`、按位置认领留下的效应、读核心的私有成员，这些后来都换成了加载句柄(33.2)。现在各扩展在 fork 上怎样落地，见 33.3 与 34.3；本节只留当时对拍查出的东西。

### 27.3 对拍

`test/fork.mjs` 生成随机 freer 程序(必需键 a、b，可选键 k；put、read、`readOpt k`、`await k`、fail、嵌套的 try、两三个分支的 par)，同一个程序一边在 rt.js 上跑，一边经包在 fork 上跑。每个事件(k 出现，a 或 b 重启，b 消失与回来)之后，比较 fiber 的阶段、a、b 上的贡献、这一步撤掉的项数。比较放宽三处，每处对应一条已知的差别：

1. **b 不在时，失败与等待都记作"在等 b"。** 那时 fork 要等必需服务齐了才重试失败；后来 fork 改成依赖消失即清除(33.2)，与 ViewFail 一致。
2. **带 par 的程序不比撤销数。** rt.js 留下的最后一项落在 par 区域里时整个重新加载；包续在区域之后，撤得少(登记在 33.5)。
3. **撤销数只要求 fork 不多于 rt.js。** rt.js 从最后一项留下的项之后续上，中间若有 catch 过的主体会再走一遍；包从撤到的那条指令续上。

对拍查出、修掉的：包把 par 里的失败当成接不住的(改成 par 外的选择点接住)；包的轮转游标跨 par 区域沿用(改成每个区域从零数)；回卷前后读到的都没变时包从头重跑，被核心按位置接错效应(改成从加载停下处续上)；fork 核心的回卷忽略了提交时不在、后来出现的可选服务(修进 `c24e2f1`)。

### 27.4 没做

- **续点：演算一侧已证，实现一侧靠对拍。** `Ext/RewindResume.v` 证了沿留下的项算出的续点(`resume`)满足 `Ext/Rewind.v` 的 `es_done`、`es_deeper` 的前提；`Ext/ForestResume.v` 证了 fork 续上的就是它(33.9)。rt.js 那样逐项记下节点与输出，得到的续点也等于它(`Ext/RewindFramesResume.v`，不含反应的执行)；rt.js 的代码确实照此记，仍由对拍支撑。包记的是每条指令自己的节点，取出的也是同一个续点(`Ext/RewindSaved.v`)。`Ext/RewindOpt.v` 的 `ro_grow` 的前提不会自动成立，`Ext/RewindOptResume.v` 把它化成计算判定(`cresume`)。
- **rt.js 有两处保守，可以照包的做法改。** 一是 par 区域里的项让 rt.js 不续上，二是 rt.js 从最后一项留下的项之后续上。改了以后，对拍就不必放宽第 2、3 处。

## 28. Cordis 的版本与代际(2026-12-24)

适配层 `runtime/cordis.js` 碰 Cordis 的内部:状态的数值、epoch 的形状、`_setEpoch`、`_error`、`_revision`、`_refresh`、`_effectiveConfig`。这些在各份 Cordis 里不一样。以前适配层不问用的是哪一份,换一份只会在运行中出错或悄悄做错(适配层照 dsh 写,在 fork 上监听不到 fiber、epoch 类型不对,直接出错)。现在先认人,认不出、对不上就拒绝。

### 28.1 两样都要对上

- **版本**:包名 @ 版本号,取自 `package.json`。只认版本表(`runtime/cordis-versions.js` 的 `VERSIONS`)里登记的,不按"大概兼容"放行。
- **代际**:Fiber 原型上有哪些方法(只用 `in` 看,不调用)。每一代有一条探针,一份 Cordis 必须恰好让一条成立,而且是版本表给这个版本写的那一代。版本号对、实物不对(`package.json` 与源码不是同一份,或者两份 Cordis 混用了)同样拒绝。

| 版本 | 代际 | 来源 | 探针 | 适配层 |
|---|---|---|---|---|
| `@deepseek-ai/cordis@4.2.1` | `dsh-4.2` | deepseek-harness 的 `vendor/cordis`(`f0e484b` 起是 4.2.1,到 `9e7a095` 即 dsh 0.3.0-rc.4 没有再改;`checker/.vendor` 复制的是 `9e7a095`) | 有 `resolveConfig`、`_setEpoch`,没有 `_bump` | 支持 |
| `@deepseek-ai/cordis@4.3.0` | `dsh-4.3` | deepseek-harness 的 `vendor/cordis`(`a27af8b`,dsh 0.4.0-rc.1) | 同上,另有 `task`、`signal`(4.2 一代的探针要求没有 `task`) | 支持(第 38 节) |
| `cordis@4.0.0-rc.14` | `upstream-rc14` | 上游 `1d10b98` | 有 `_bump`、`_setEpoch`,没有 `isReady`、`resolveConfig` | 不支持:没有 `_error`、`_effectiveConfig` |
| `cordis@4.0.0-rc.15` | `upstream-rc15` | 上游 `2d9c081` | 有 `isReady`、`_setEpoch`,没有 `_advance` | 不支持:同上,事件 `internal/plugin` 改名为 `internal/fiber` |
| `cordis@4.0.0-rc.16` | `upstream-rc16` | 上游 `8dece7f` | 有 `_advance`,没有 `_setEpoch`、`_noteAccess` | 支持(第 29 节) |
| `cordis@4.0.0-rc.16+fork.6` | `fork-rc16` | 私有 fork 的 `main`(`3219692`–`68c7e4a`) | 同下 | 不支持:同一个请求先 `ext` 后 `observe` 时不订阅(34.7) |
| `cordis@4.0.0-rc.16+fork.7` | `fork-rc16` | 私有 fork 的 `main`(`82c36b2` 起) | 同下 | 不支持:加载句柄没有 `settling`,freer 没有 `acquire`(第 35 节) |
| `cordis@4.0.0-rc.16+fork.8` | `fork-rc16` | 私有 fork 的 `main`(`8a9bd23` 起) | 有 `_advance`、`present`、`fail`、`report`、`hold`、`reconfigure`、`load`、`version`,没有 `rawConfig` | 原先支持;12-27 起不支持,同 `.10`(22.5) |
| `cordis@4.0.0-rc.16+fork.9` | `fork-rc16` | 私有 fork 的 `main`(`e2c953b` 起,fiber 选项 `resolve`) | 同上 | 原先支持;12-27 起不支持,同 `.10`(22.5) |
| `cordis@4.0.0-rc.16+fork.10` | `fork-rc16` | 私有 fork 的 `main`(`8664587` 起,卸载少等一个微任务;兼容包与 `check.sh` 用的是 `95c2dc2`,其后只改了文档与注释) | 同上 | 原先支持;12-27 起与 `.8`、`.9` 一起不支持:`canUndo` 还要求不提供、没有子 fiber(22.5) |
| `cordis@4.0.0-rc.16+fork.11` | `fork-rc16` | 私有 fork 的 `main`(`6c75e52` 起,`canUndo` 只要求没处置) | 同上 | 不支持:回卷还要求不提供(21.5) |
| `cordis@4.0.0-rc.16+fork.12` | `fork-rc16` | 私有 fork 的 `main`(`5eb502f` 起,提供东西的 fiber 也回卷) | 同上 | 不支持:回卷还要求没有子 fiber(21.6) |
| `cordis@4.0.0-rc.16+fork.13` | `fork-rc16` | 私有 fork 的 `main`(`0abf12c` 起,有子 fiber 的 fiber 也回卷) | 同上 | 支持,fork 线的后端(第 33 节) |
| `@deepseek-ai/cordis@4.2.1+fork.9` | `dsh-on-fork` | deepseek-harness 本地分支 `fork-core` 的兼容包(第 37 节,`ee53793`–`49f1c32`),核心是 `+fork.9` | fork 一代的探针,另有 `rawConfig`、`_checkImpl` | 不支持:volatile 配置退回旧值,换隔离域按旧域重载(37.6) |
| `@deepseek-ai/cordis@4.2.1+fork.10` | `dsh-on-fork` | 同上(`3561a75` 起),核心是 `+fork.10` | 同上 | 不支持:freer 程序的作用套上了 4.2 的撤销规则,`par` 里的获取不按后进先出释放(37.7) |
| `@deepseek-ai/cordis@4.2.1+fork.11` | `dsh-on-fork` | 同上(`1909126` 起),核心仍是 `+fork.10` | 同上 | 原先支持;12-27 起不支持:核心是 `+fork.10`(22.5) |
| `@deepseek-ai/cordis@4.2.1+fork.12` | `dsh-on-fork` | 同上(`3a41d51` 起),核心是 `+fork.11` | 同上 | 不支持:核心是 `+fork.11`(21.5) |
| `@deepseek-ai/cordis@4.2.1+fork.13` | `dsh-on-fork` | 同上(`b2d0b2b` 起),核心是 `+fork.12` | 同上 | 不支持:核心是 `+fork.12`(21.6) |
| `@deepseek-ai/cordis@4.2.1+fork.14` | `dsh-on-fork` | 同上(`d5727b7` 起),核心是 `+fork.13` | 同上 | 支持,fork 线,状态名从快照读 |

fork 原先与上游 rc.16 版本号相同,fork 提交 `4bee750` 起改成 `4.0.0-rc.16+fork`,加载句柄(`3219692`)起是 `4.0.0-rc.16+fork.6`,先 `ext` 后 `observe` 也订阅(`82c36b2`)起是 `.7`,加载句柄的 `settling` 与 freer 的 `acquire`(`8a9bd23`)起是 `.8`,fiber 选项 `resolve`(`e2c953b`)起是 `.9`,卸载少等一个微任务(`8664587`)起是 `.10`,`canUndo` 只要求没处置(`6c75e52`)起是 `.11`,提供东西的 fiber 也回卷(`5eb502f`)起是 `.12`,有子 fiber 的也回卷(`0abf12c`)起是 `.13`。`.2`–`.5` 是整理 fork 历史以前的中间版本,已经合进 fork 的提交,不再存在;`+fork` 那几个提交也不登记,按 28.1 的规矩拒绝。semver 比较时忽略 `+` 之后的部分,所以 fork 里 `^4.0.0-rc.16` 的依赖照样满足。`@cordisjs/freer` 在核心没有加载句柄(或句柄没有 `settling`)时直接报错。代际的探针看 `Fiber.prototype`,`.6`–`.13` 是同一代;`settling` 在每次加载的句柄上,不在原型上,由 freer 自己核对。

### 28.2 身份从哪里来

- **经加载钩子运行时**:`edsl/register.mjs` 在 `checker/register.mjs` 之上记下身份(`checker/` 封存,不改它)。
  - 用 `CORDIS_ENTRY` 时,从入口往上找第一个 `package.json`,它的 name 必须是 `cordis` 或 `@deepseek-ai/cordis`。来源里记下那个目录的提交号,工作区有改动时注明。
  - 用 dsh 带的那份时,`checker/.vendor/SOURCE` 里记着复制时 dsh 的提交,`package.json` 从 dsh 仓库的同一个提交取(`git show`),不读 dsh 的工作区。
- **别的宿主**:调 `useCordis({ name, version, Fiber })`,`Fiber` 是宿主用的那份 Cordis 导出的类。
- **dsh 宿主**(2026-12-26 补):插件由宿主的加载器 import,没有加载钩子,也不调 `useCordis`。这时从宿主入口(`process.argv[1]` 的真实路径)往上解析 `@deepseek-ai/cordis` 或 `cordis`,读它的 `package.json`(`hostCordis`)。Cordis 包是纯 ESM,`require` 它拿到的与宿主 import 的是同一个模块实例;插件拿到的 fiber 是不是这一份,`apply` 时照样核对。12-24 起到补上之前,真实宿主上的 EDSL 改写全都在导入时失败(`checker/real` 的 edsl-* 场景两边都是失败对失败),没有被发现。

三样都没有时,`toCordis` 抛错,不猜。所有经适配层的测试、教程、`difftest/run.sh` 都改用 `--import ./edsl/register.mjs`。

### 28.3 什么时候查

- `toCordis` 时查版本表、代际与适配层是否支持,不对就同步抛给宿主,插件根本装不上。
- 每次 `apply` 再查 fiber 是不是这份 Cordis 的 `Fiber` 的实例。两份 Cordis 混用时,加载在第一条指令之前失败。
- `test/fork.mjs` 也先认人:核心必须是 `cordis@4.0.0-rc.16+fork.13`,实物是 fork 一代。它跑的是构建出来的 `packages/core/lib`,版本号却读 `packages/core/package.json`;`.6`–`.13` 的探针分不开,`lib` 比源码旧时认不出来,所以改了 fork 的源码要先重新构建。

### 28.4 检查

`test/versions.mjs` 在加载钩子选的那份 Cordis 上检查:

- 身份就是期望的版本,实物的代际与版本表相同,只有一条探针成立;
- 按入口 `require` 到的 `Fiber` 与 `import` 到的是同一个;
- 适配层支持的版本上插件能加载,不支持的 `toCordis` 抛错,写明缺什么;
- 拿这份 Cordis 的 `Fiber` 自称表里别的版本:别的代际的因代际对不上被拒;同一代的(fork 的 `.6` 与 `.7`)探针分不开,自称不支持的那个因不支持被拒;自称不认得的版本被拒;
- 适配层收到另一个类的 fiber 时被拒。

`check.sh` 对七份都跑一遍:dsh 带的 4.2.1 与 4.3.0(后者按 `a27af8b` 从 dsh 仓库导出,`DSH043_REF` 可以改),上游 rc.14、rc.15、rc.16 各取版本表登记的提交(`1d10b98`、`2d9c081`、`8dece7f`)从 fork 仓库导出到 `~/.cache/cordis-edsl/upstream-<提交>`(12-26 起都钉在登记的提交上,不再用 `D:\cordis`、`D:\cordis-latest` 这类会被拉动的检出,也不跟着镜像分支 `upstream-main` 走;`RC14_REF`、`RC15_REF`、`RC16_REF` 可以改),fork 的工作区(rc.16+fork.13),以及试验台里的兼容包(`4.2.1+fork.14`;兼容包 12-27 起进 `check.sh`,37.7)。上游在 `8dece7f` 之后到 `eb6d328`(2026-12-27 取)有 5 个提交,改核心的是 `78f7e37`(#444,`buildStack`)与 `dec9e9f`(#484,CLI 启动错误),版本号仍是 rc.16,没有登记;fork 的镜像分支 `upstream-main` 走到别处时 `check.sh` 只提示。不在的跳过,并说明跳过了哪一份。

### 28.5 后果与没做

- **(写这一节时)只有 dsh 带的那份能跑生成的插件。** 这是原来就有的事实,现在写明了。第 29 节之后 rc.16 与 fork 也能跑。`difftest/run.sh` 的 EDSL 写法(`DIFFTEST_STYLE=edsl`)在上游 rc.14 上会被拒:rc.14 没有 `_error`,原先跑得通只是因为失败按视图记录那几处没被触发,结果并不可靠。核心组件库的对拍不经适配层,不受影响。
- **适配层移植到 4.x 没做**(已由第 29 节做完)。要支持 rc.16 与 fork,得按代际分开适配层碰内部的那几处:失败按视图记录(rc.16 起由核心的视图重试承担,fork 另有 `feat/retry-failure-on-new-view`)、Active 时的外部失败、重载、配置读取。分开以后,在版本表里把对应版本标成支持,`test/versions.mjs` 就会跑"能加载"那一项。
- **dsh 升级 vendor 时要重新登记。** dsh 换了 Cordis 却没改版本号时,探针多半还能区分出来;探针也认不出时就拒绝,要新加一代。新加一代时,同时补版本表与探针,并在 `test/versions.mjs` 上跑过。

## 29. 适配层按代际分内核(2026-12-24)

第 28 节先认人;这一节让认出来的 rc.16 一代也能用。`runtime/cordis.js` 碰 Cordis 内部的地方收成一个内核接口 `K()`,按代际各写一份,别处只经它碰 fiber。版本表里 `cordis@4.0.0-rc.16`(上游 `8dece7f`)改成支持;当时的 fork 也按 rc.16 一代处理,后来 fork 有了只用公开接口的内核(第 33 节)。rc.14、rc.15 仍不支持:它们与 dsh 一代、rc.16 一代都不同,而且没有在用的宿主。

### 29.1 内核接口

| 方法 | dsh 4.2.1 | rc.16 一代 |
|---|---|---|
| `is(f, 名)`、`live(f)` | 状态是数(`PENDING`=0 … `UNLOADING`=5),live 是 1、2 | 状态就是名字,live 是 `LOADING`、`ACTIVE`、`UPDATING` |
| `gone(f)` | `uid === null` | `isDisposed` |
| `detach(ctx, d)` | 从 `fiber._disposables` 删掉 | `fiber.leak(d)`(公开方法) |
| `failure(f)` | `_error` | `_failure.reason` |
| `viewFail(f)` | 接住 `_setEpoch`(10.5) | 接住 `_advanceInactive`,见 29.2 |
| `crash(f, err)` | 记 `_error`,epoch 置 `__INACTIVE__`,`_unload` | 记 `_failure`,调 `_advance` |
| `reload(f)` | 清 `_error`,`_revision++`,`_refresh()` | `restart()` |
| `config(entry)` | `_effectiveConfig ?? config` | `config` |
| `report(ctx, e)` | `ctx.logger.error` | `fiber._reportError`(rc.16 没有 `ctx.logger`,读未声明的属性会抛错) |
| `selfStatus(ctx, cb)` | `ctx.on("internal/status")`,再摘下 | 上游同左;fork 挂在根上下文上,见 29.3 |

内核按 `cordisProfile()` 的 key 记住,不会在一次运行里换。没有对应内核的代际,`K()` 抛错。

### 29.2 ViewFail 在 rc.16 一代

rc.16 的 epoch 只是一个递增的数,不含依赖实例,所以不能像 dsh 一代那样拿 epoch 当视图。rc.16 一代里,视图是这次加载提交的绑定 `_committed`(依赖名到实现)。

- 每次加载开始时,`viewFail` 记下 `_committed` 里本 fiber inject 的那几项。
- 每个 fiber 的 `_advanceInactive` 只包一层:先交给原来的推进。推进完停在 `FAILED`、没有处置、暂存的绑定 `_staged` 与记下的视图不同,就清除 `_failure`,再推进一次:依赖齐了就重新加载,缺了就停在 `PENDING`。
- 先到 `FAILED` 再清除,与演算的先 L-Unloaded 再 VClear 一致。最初的写法在推进之前清除,卸载完直接从 `UNLOADING` 到 `PENDING`。difftest 的重放据 `FAILED → PENDING/LOADING` 认出 VClear,所以那样写会有 16 个 fiber-state 分歧(difftest/README.md"rc.16 一代上的对拍")。
- 卸载结束时 Cordis 也走 `_advanceInactive`,所以失败的加载卸载期间视图变了,不用像 dsh 一代那样另外等卸载完(`recheckLater`)。

fork 另有"视图齐了就重试"(`feat/retry-failure-on-new-view`)。适配层这一步在依赖消失时就清除失败;fork 那一步看到失败已经清除,什么也不做,两者不冲突。

### 29.3 fork 与上游 rc.16 的一处差别

两者只有一处是适配层看得见的。fork 的 `fix/skip-hooks-of-inactive-fibers`(分支上的提交 `f99ab14`,整理成线性 `main` 后是 `5f4539d`,fix(core): skip listeners of a fiber that is not live)让不再 live 的 fiber 挂的监听器收不到任何事件:fiber 一离开 ACTIVE 就停止投递,不等依赖者卸载。第 18 节的作废在途事件靠本 fiber 自己挂的 `internal/status` 监听器看见"自己进入 UNLOADING",到了 fork 上这条事件就投递不到。`test/emit.mjs` 的"作废"一项在 fork 上因此失败(处理器执行了 1 次)。

所以 fork 的内核(现在是第 33 节的 `FORK_KERNEL`)把 `selfStatus` 挂在根上下文上(根 fiber 一直 live),off 仍由撤销栈调。适配层另外两处 `internal/status` 监听(按名选择的同步)只看别的 fiber,自己不 live 以后收不到正合适,不改。

### 29.4 两代语义不同、测试按代际写的地方

测试只经 `test/gen.mjs` 看 Cordis 的状态与内部:`STATES`、`FIBER_EVENT`(dsh 一代是 `internal/plugin`,rc.16 一代是 `internal/fiber`)、`gone`、`failure`、`commits`。下面几处是 Cordis 自己的语义不同,测试按代际写,不算适配层的差别:

- **restart 一个失败的 fiber。** dsh 一代的 `restart` 不清除失败。rc.16 的 `restart` 清除失败并重新加载,同一份坏配置再失败一次,最后仍是 `FAILED`。`test/cordis.mjs` 只看最后的状态,两代相同。
- **提交配置。** dsh 一代经宿主上下文的 `internal/commit` 事件报告被接受的配置(dsh 的 loader 据此写回磁盘)。rc.16 没有这个事件,改由装插件时给的 fiber 选项 `commit` 回调报告。第 20 节的持久数据照样写进条目根的配置,但 rc.16 上的宿主要在 `ctx.plugin(插件, 配置, { commit })` 里接住它,才写得回磁盘。`test/persist.mjs` 经 `commits(root)` 观察,两代都是提交一次。
- **update 的默认尾巴。** dsh 一代的 `update` 默认重启。rc.16 在 Active 的 fiber 上发 `update` 事件,没有监听器拦下时默认尾巴同样重启。所以第 20 节的写即重启两代相同。

### 29.5 检查

- `check.sh` 的"同一组适配层测试在 rc.16 一代上":`test/cordis.mjs`、`gate`、`scope`、`each`、`config`、`keys`、`contrib`、`ext`、`prim`、`proc`、`calls`、`net`、`watch`、`worker`、`crash`、`mount`、`dom`、`world`、`layers`、`patient`、`emit`、`persist` 与教程第 8 节(后来又加了 `settle`、`freer`、`explore`、`freer-diff`,现在的清单见 README.md),在上游 rc.16(`8dece7f` 导出到缓存,28.4)与 fork 工作区上各跑一遍,任何一项失败 `check.sh` 就失败。dsh 一代照旧跑原来那一段。
- `test/versions.mjs` 在 rc.16 与 fork 上走"能加载"那一支。

### 29.6 没做

- **宿主改写的测试只在 dsh 上跑。** `whale`、`wmcp`、`pet`、`context`、`ops`、`diet`、`view`、`compare`、`wallpaper`、`skills`、`onebot`、`genui`、`imagegen`、`qqbot`、`memory` 拿 dsh 的宿主包与原插件做对照,宿主是 dsh,用的就是 dsh 带的 Cordis。换成 rc.16 没有意义。
- **difftest 的驱动**(写这一节时没移植,随后做了)。`difftest/cordis/run.mjs` 现在先认人,再按代际读 Cordis。EDSL 写法在 dsh、上游 rc.16、fork 上的结果完全相同;fork 的 fn、gen 写法多出一组 clear,来自 fork 自带的视图变了就重试。数字见 difftest/README.md"rc.16 一代上的对拍"。`check.sh` 跑这些对拍,并断言分歧的种类不超出那里列的几种,EDSL 写法在三份上分歧数相同。
- **rc.14、rc.15 不支持。** 见 28.1 的表。

## 30. freer 程序在 Cordis 上分层运行(2026-12-24)

> 2026-12-25 撤下：通用线不再跑 freer 程序，也不再模拟它们(第 34 节)，分层的代码已删。本节只留它对 rt.js 规则的归纳(30.2)与撤下的原因(30.3)，fork 线照这些规则设包的选项(33.3)。

分层把 freer 程序按"第一次碰哪个依赖键"切成几段，每段一个 inject 那个键的子 fiber。键变了，Cordis 只重载那一段与更深的段，借此在只能整个重载的 Cordis 上拼出局部回卷与加载中途等待。

### 30.2 rt.js 的规则

与 rt.js 对拍时归纳出的九条，都是 rt.js(也就是演算)的规则：

1. 必需依赖缺着时程序不往前走，已有的效应不撤；齐了从停下处接着走。
2. 没声明 rewind 的插件只在停在 await 时回卷，加载完以后依赖一变就整个重新加载；spawn 过(还有活着的子 fiber)的不回卷(`_rewindKeys`;2026-12-27 起也回卷,先处置子 fiber,21.6)。
3. 一处失败，整个插件失败，撤掉全部效应；视图变了即清除失败(ViewFail)。
4. par 区域算一步：回卷撤到区域里，或撤完以后区域是栈顶，整个区域撤掉。
5. 局部 catch 只接程序失败与操作失败(`_catchable`)。12-27 以前只在顶层、不提供、没有活着的 spawn 的插件里接;之后子 fiber、提供者、spawn 过的也接(22.5)。
6. 回卷留下的项只有不碰变了的键的 put 与读，以及资源与 `on` 登记(第 32 节)；`each`、`provide` 与层目标的 put 是屏障，回卷一定撤到它们下面。
7. 反应子 fiber 与 each 成员算 spawn，只从走完的程序起。
8. 提供的东西在程序走完(Active)时才让别人看见；提供的插件与嵌套的插件不回卷。
9. 外部回答变了，整个组件重来(`reconfigure` 按组件 restart)。

### 30.3 代价

撤下的原因(34.1)：par 只能按顺序走(`chainFreer`)，等回答的分支挡住别的分支；catch 跨层要推迟一轮；屏障之后退回整层重做；fiber 多，资源获取也比 rt.js 多。

## 31. 用回卷与中途等待改写 dsh-onebot-qq(2026-12-24)

> 2026-12-25：`edsl-onebot-qq-rw` 是 freer 程序，只在 fork 线上跑(第 34 节)。dsh 带的 Cordis 是通用线，拒绝它，`test/onebot-rw.mjs` 在 dsh 上只检查拒绝；三方对照在 fork 线上用宿主剖面跑(33.8)，五项都过。

> 2026-12-30：10.43 的改写换成了调用期引用 `#:late`（PARTS.md 4.1），本节的 split 现在指它；`rw` 不再用载荷 `part.cjs`，调用期的服务放进它自己写的单元格（`resource cell`、`cell-set`），停在 await 上时照旧取不到。

10.43 把 dsh-onebot-qq 0.11.0 的主条目拆成两个 fiber：外层持有 QQ 连接(引擎)，live 子 fiber 读调用期的服务，经私有键交接。拆开是因为生成器程序的依赖一变就整个重新加载。`edsl-onebot-qq-rw`(`racket/dsh.rkt`、`ocaml/dsh_plugins.ml`)照原插件的 `apply` 写成一个 `#:rewind` 的程序，不必拆：

1. 读构造引擎要用的六个服务，可选读 loader，建引擎，挂两个事件监听；
2. `await commands`、`await agentDefaultModel`、`await llm`：调用期的服务改成可选键，还没有时引擎照常起，停在 await 上；
3. 可选读 userQuestions、sessionTitle，交给引擎。

调用期的服务换实例、消失、回来，只撤回到读它的地方，引擎与监听器不动。OCaml 前端为此加了 `await_port`。

### 31.1 对照

分层还在时，`test/onebot-rw.mjs` 在 dsh 上对照过三种写法：split(10.43)、rw、原插件。rw 每一步的连接次数与 `/model` 回复都与 split 相同；原插件在 llm 换实例、commands 换实例时都断线重连。

## 32. 回卷留下不碰键的资源与 on 登记(2026-12-24)

> 2026-12-25：分层已删(第 34 节)，本节说的"适配层"是当时的分层，`onebot-rw.mjs`、`layered-diff.mjs` 的数字是历史记录。规则本身(32.1)仍是 rt.js 的，fork 线上资源与 `on` 怎样留下见 33.3。

第 30 节的对拍加进资源以后，适配层与 rt.js 在这一处分开了：适配层把资源留在执行它的那一层，只有那一层的键变了才释放；rt.js 的 `keptBy` 只留 put 与读，资源在栈里时，什么依赖变了都撤到它下面。适配层照 rt.js 改了（30.2 第 6 条最初的样子）以后，第 31 节的 onebot 改写每换一次 llm、commands 就断线重连一次，比原插件拆成两个 fiber 的写法还差，改写就没有意义了。

rt.js 的限制来自 Rewind.v 的 `Kept`：留下的项都是不碰 ks 的 `UOp`。rt.js 把它读成"只留 put 与读"，比 `Kept` 保守：资源在演算里也是操作，只是在世界键上（32.4）。现在放宽这一点。

### 32.1 规则

回卷留下的项（rt.js 的 `keptBy`）：不碰 ks 的 put 与读，以及资源与 `on` 登记，后两种不论 ks 是什么。其余前提不变：
- freer；
- 声明 rewind 或停在 await 上；
- 根 fiber，不提供；
- 栈里没有 spawn 项（反应子 fiber 与 each 成员都是 spawn 项）；
- 栈顶不是 par 项。

（2026-12-27 起"不提供"与"栈里没有 spawn 项"两条去掉，21.5、21.6：提供项与 spawn 项都不留，回卷时撤掉。）

理由（32.4 有形式化）：
- 资源的参数与 `on` 的处理器只用到程序走到那里时手上的值，它们来自更早的项；回卷只在这些更早的项都留下时才留下资源与 `on`，所以那些值没有变。
- 等着的 fiber 处在 Loading，事件不投递给它；已经起了的反应子 fiber 是 spawn 项，有它们时根本不回卷（21.6 以后回卷，但 spawn 项不留，撤到 `done` 之前它们都已处置、移除）。
- 留下的资源由撤销栈照常释放，回卷放弃（`es_give`）时也一样。

不放宽的：
- `each`：成员是 spawn 项；`each` 项本身跟着作用域键的实例集合变。
- `provide`：提供的插件本来就不回卷。
- 层目标的 put：它碰一个键，应当像 put 那样按键算，这里没做。

### 32.2 实现

- **rt.js**：`keptBy` 认 `KEYFREE`（`resource`、`on`）。异步获取在回答到来时才进撤销栈，原先这一处不记续点（`at`、`out`、`frames`）。资源项从来不会留在栈顶，所以不要紧；现在会了，提出 `_mark`，两处都记。
- **适配层**：`resource`、`on` 不再是屏障（30.2 第 6 条），留在执行它们的那一层。

### 32.3 检查

- `test/rewind.js` 加三项：
  - 资源与 `on` 在读 a 之前：a 换提供者时资源不重新获取，登记留着，emit 照常起反应；有了反应子 fiber 以后再换 a，整个重来，资源释放了重新获取。
  - 资源在读 a 之后：随读 a 撤掉，重新获取。
  - 异步获取的资源：回卷留下它，从它之后继续。去掉 `_mark` 时这一项失败。
- `test/onebot-rw.mjs`：rw 每一步的连接次数与 `/model` 回复又与 split 相同(31.1)。
- `test/layered-diff.mjs` 在新规则下：种子 1–6 各 300 例、种子 7 的 1000 例，三份 Cordis 上全部一致。

### 32.4 形式化

`theories/Ext/RewindKeyFree.v` 证明这条规则不需要新的项，它就是 Rewind.v 的 `Kept`。读法（编码 `Enc`）：
- put 与读是它们的键上的操作；
- 资源的获取是世界键 `kr` 上的操作，同 `errors/theories/Resource.v`：服务把这种操作标成获取，被管理的状态记下句柄；
- `on` 登记不是项：演算里处理器是组件的 `reacts`，只给 Active 的 fiber 跑，回卷不撤它们；
- `each` 登记也不是项，它的成员、反应子 fiber、spawn 是 `USpawn`；provide 是 `UProv`。

在这个读法下：
- `rt_kept`：rt.js 的 `keptBy ks` 成立、`kr` 不在 `ks` 里时，编码出的累加器满足 `Kept ks`。`rt_ks_world`：rt.js 的 `ks` 只列声明的键，世界键不是声明的键，所以条件成立。
- `rt_nosp`：没有 spawn 项（rt.js 的 `_rewindKeys` 当时要求）给出 `NoSp`，即 `es_rewind` 当时的前提（2026-12-27 起 `es_rewind` 不再要它，21.6）。
- `rt_done`：rt.js 走的那一步就是 `es_done`。所以 Rewind.v 的安全、恢复、合流、终止与活性定理都管得到放宽后的规则。
- `rt_kept_old`：旧规则蕴含新规则，以前的回卷照旧发生。
- `rt_needs_world`：世界键若在去掉的键里，带获取的累加器都不是 `Kept`，这个条件去不掉。
- 实例 `Examples/RewindEx.v` 的 `keyfree_instance`：把键 0 读作世界键（它的提供者 A 在 D 回卷期间不变），`es_done` 在 `r2` 留下的那一项就是一次获取，`rewind_instance` 的合流就是留下资源、重做变了的键之后部分的那次回卷。

没有证明的是读法本身，它是建模的主张：资源是世界键上的操作，回卷期间世界键的提供者不变；`on` 登记的行为同组件的静态反应。rt.js 在程序执行 `on` 时才登记，可是事件只到 Active 的 fiber，那时程序已经走完，登记都在。`Print Assumptions` 对各定理都是 `Closed under the global context`。

## 33. fork 线：在 fork 上只用公开接口(2026-12-25)

接 dsh 和上游 Cordis 的 EDSL 离不开适配层：那两份 Cordis 不归我们管，演算要的语义只能在 `runtime/cordis.js` 里补，有几处还得碰 Cordis 的私有成员。私有 fork(`alpha-beta-eta/cordis`)归我们管，所以在 fork 上，演算要的语义写进 fork 的核心和包里，适配层只做翻译、只用公开接口。EDSL 的后端因此分成两条线。

### 33.1 两条线

| | 通用线 | fork 线 |
|---|---|---|
| 跑在哪 | 上游 Cordis(锚定 rc.16，`8dece7f`)、dsh 带的 Cordis 4.2.1(dsh `9e7a095`，0.3.0-rc.4) | 私有 fork(核心 `4.0.0-rc.16+fork.13`)，以及基于 fork 的 dsh(兼容包 `4.2.1+fork.14`，第 37 节) |
| 语义由谁实现 | 适配层自己实现：撤销栈、外部世界、持久数据，必要时碰 Cordis 的内部(第 28、29 节)；freer 程序不支持(第 34 节) | fork 的核心与包实现，适配层只做翻译 |
| 参照 | rt.js 与演算 | 演算；rt.js 是另一份实现，不是规格 |
| 目标 | 在现有的 Cordis 上兼容地跑 | 语义正确，适配层尽量薄 |

- **语言相同，通用线少一块。** 两版前端在两条线上一样，生成器程序两条线上都能跑。freer 程序(`#:rewind`、`try`、`par`、`await`)只在 fork 线上跑，通用线拒绝(第 34 节)。
- **fork 线可以更精确。** 比如 par 区域上留下的效应更多，`reconfigure` 等异步回答到来再比较。这些差别逐条登记成两条线之间允许的差别(33.5)，不为了与 rt.js 一致而在 fork 线上退回去，也不必先改 rt.js。哪边与演算一致，由与演算的对拍决定。
- **只有 fork 能做好的特性**，通用线上拒绝，不模拟、不悄悄降级。清单见 34.3：局部回卷、局部 catch、加载中途等待、par 的真并发。
- **通用线保留它的故障模拟。** 通用线仍在适配层里模拟几样核心层面的语义，靠碰内部：失败按视图清除(rc.16 接住 `_advanceInactive`，dsh 改 `_error`、`_revision`、`_refresh`)，Active 时的外部失败(rc.16 直接写 `_failure` 再 `_advance`)。拿掉以后生成器插件的失败就与演算的 ViewFail 不同。这几处碰内部是在现有 Cordis 上兼容地跑的代价，经代际内核集中在 `K()` 里，版本表核对实物。(原先这里还有 freer 程序的分层，第 30 节；12-25 撤下，见第 34 节。)

站在通用线上，有几样不值得改用 fork 的接口：与 rt.js 共用一份实现、对拍过；生成器插件的撤销是一整个撤销器，fork 的效应落不到栈里的位置上；改用会与 rt.js 对拍出分歧。在 fork 线上这些理由都不成立：共用的实现正是该去掉的重复，检查改为直接与演算对拍(difftest)；撤销器是适配层自己的结构问题，fork 线改结构，让每项撤销都是一个 fiber 效应；与 rt.js 的分歧按上面的原则登记。

### 33.2 fork 里为此改的

fork 的 `main` 上四个提交，用法写在 fork 的 `FORK.md` 与 `docs/guide/advanced/declarations.md`。写这一节时核心版本是 `4.0.0-rc.16+fork.8`(第 35 节;`.7` 是 `82c36b2` 起,加载句柄是 `3219692` 起的 `.6`),现在是 `.10`(28.1 的表)。

**失败按视图记录、`fail`/`report`、串行撤销**(`23f5bff`)：

- **失败按视图记录。** 原先(`feat/retry-failure-on-new-view`)要求必需服务都齐了、至少一个换了实现，才清除失败；现在任何一个服务换了实现或者消失就清除，即 `errors/ViewFail.v`。依赖消失时 fiber 回到 PENDING，不停在 FAILED。
- **`fiber.fail(reason)`**：加载以外的外部失败(资源自己结束，10.56)，失败属于当前执行的视图，同加载失败。**`fiber.report(error)`** 经 `error` 事件报告。
- **`serial: true`**：卸载时逐个撤销，后登记的先撤；默认仍并发。这时 provide 的逆不等子 fiber(`fix/wait-children-reading-ancestor-provision` 那一步)：晚于它的子 fiber 已经先撤完，早于它的按 LIFO 在它之后撤，等它就永远等不到。
- **抛错的加载不回卷。** 依赖在加载中途变了时，核心按"被取代的加载"不记失败，但失败的加载没有续点，整个撤销，不留前缀。
- **排在退役提供者后面的加载**，等的绑定在加载结束前就撤了时，重新加载，不把抛了错的那次加载提交成 ACTIVE。这是 `feat/queue-retiring-provider`(SUGGESTIONS.md 2.1，问题已报为上游 issue cordiverse/cordis#358)留下的错。

撤销按 LIFO 串行原先打算改核心的默认值。查下来上游 `941dc51`(#418)已经在 `8dece7f` 里：组件 `apply` 交出的 disposer 收进同一个效应，按后进先出逐个撤。所以默认值不改，只给要逐项登记效应的包加了可选的 `serial`。上游作者已经选了默认并发(SUGGESTIONS.md 第 4 节第 1 条)，这一项不送上游。

**`hold`、资源自己结束、重读外部世界、持久表的写**(`ac9ba90`)：

| 原先缺的 | fork 里补的 | 对应适配层的 |
|---|---|---|
| 只有异步获取 | `fiber.hold(acquire, release, label)`：同步获取，当场交回值；`acquire` 交回 promise 时抛 `TypeError`；`release` 可以交回 promise，撤销等它 | `resource` 指令的同步分支 |
| 资源自己结束 | `acquire` 收到 `end(reason)`。加载中的 fiber 在下一个效应处失败(没有就在加载完时)，活着的经 `fiber.fail` 失败，都是 `ExternalError`(`what: 'resource'`)。释放之后再调 `end` 不起作用 | `withCrash` / `onCrash`(10.56) |
| 没有 `observe` | `fiber.external(key, read, { watch })`：第一次记住回答时订阅，通知之后下一轮重读，同一轮里的多次通知并成一次；`forget` 时取消订阅 | `watchWorld`(10.58) |
| 没有 `reconfigure` | `registry.reconfigure(component, key?)`：重读记住的回答，变了的就换掉，读过它的 fiber 重启，其余不动；`equals` 默认按纯数据的结构比较(`sameData`) | `reconfigure`(10.35) |
| 没有按条目的配置回答 | `external(..., { scope: 'fiber' })` 只为这一个 fiber 记住回答；`fiber.reconfigure(key?)` 只重读它的回答 | `askConfig`、`reconfigureEntry`(10.43、10.45) |
| 持久表的写不重启 | `PersistentTable.update(key, f, { validate, equals })`：写入后重启快照里有这个键的 fiber，于是它们看得见新值；值没变不写，`validate` 不通过也不写 | `updateData`(第 20 节) |

**嵌套的效应属于外层效应**(`52f2a7e`)：

- 一个效应的 setup **同步**执行期间，同一个 fiber 上登记的效应(`ctx.effect`、`fiber.hold`、`ctx.on`、`ctx.plugin` 等)属于它：列在它的 `getEffects()` 子项里，随它撤销，setup 抛错时随它回滚。原先它们是 fiber 的顶层效应：在回卷日志里位置不对，局部 catch 撤到外层效应时也撤不到它们，所以包的 `effect` 里不能调 `hold`。
- 撤销次序：外层先跑自己的撤销，再按登记的逆序撤子项。这就是把登记次序摊平以后的后进先出：子项登记在外层的撤销函数交回之前。
- 回卷日志只记外层一项，留下外层就留下它的子项。
- 不算嵌套的：setup 里 `await` 之后登记的，以及 setup 派发事件(`emit`、`bail`、`cascade` 等)时监听器登记的。监听器是别的代码，不属于派发它的 setup。实现上 setup 栈是全局的，每次调用监听器压一道屏障。
- `leak()` 一个嵌套的效应(比如交出去的子 fiber)时，从外层的子项里摘掉，外层撤销时不再处置它。

**加载句柄：回卷只给续跑加载的包用**(`3219692`)。fork 原先让任何组件声明 `rewind: true`，续跑时把 `apply` 整个重跑一遍，第 i 次 `ctx.effect` 按 setup 的源码与 label 去对留下的第 i 个效应(第 27 节)。这对普通 TS 组件没有道理：两次运行的局部变量不同(留下的闭包看的是上一次的)，"同一个效应"只能靠源码文本猜。freer 包本来就不重跑：程序是值，包存着节点，从撤到的那条访问续上。所以：

- **普通组件不回卷。** 依赖一变整个重新加载，与上游相同；写了 `rewind: true` 也不起作用。freer 才能做的控制流(就地续上、局部 catch、par)只在 freer 包里。
- **组件选项 `resume`**，只给自己跑加载、能续跑的包用(值可以是谓词，每次要回卷时问它；`@cordisjs/freer` 用它实现"只在停在 await 时回卷")。有这个选项的组件，每次加载有一个加载句柄 `fiber.load`(`Load`)：

| 成员 | 作用 |
|---|---|
| `pending` | 还有几个留下的效应没认领；从头加载时是 0 |
| `current` | 是不是这个 fiber 当前的加载(卸载、重启、回卷都会放弃它) |
| `adopt()` | 按登记次序认领下一个留下的效应：不再 setup，交回它的 disposer；没有可认领的抛 `TypeError` |
| `discard()` | 放弃续跑：抛出核心的信号，留下的效应撤掉，从头加载 |
| `access(name)` | 记一次访问(回卷的切点按它算)，交回 `fiber.version(name)` |
| `mark()`、`undoTo(mark)`、`canUndo` | 选择点：记下日志的位置；撤回到那里(后登记的先撤，逐个等)并忘掉之后的访问；没处置就可以撤(`Ext/Catch.v`;`+fork.10` 以前还要求不提供服务、没有子 fiber，22.5) |
| `atomic(mark)` | par 区域算一步：区域里的访问挪到区域开头(`Ext/Par.v`) |

- 核心只核对两件事：续跑的加载在认领完之前登记了别的效应，或者加载完还有没认领的，都从头加载。认领哪一个、从哪里续，是包的事。
- `fiber.version(name)`：依赖在当前执行里绑定的实现的不透明版本，换了实现就变，不在时 `undefined`。`isControl(error)`：核心给跑加载的包的信号(排在退役提供者后面、续跑被放弃)，包原样抛回，不当作失败。
- **`@cordisjs/freer`** 只经 `fiber.load`、`fiber.version`、`isControl`，不碰核心的私有成员、不按类名认错误。选项 `rewind: true | 'await' | false`(`false` 的程序也有加载句柄，谓词恒为假，局部 catch 照用)、`catch`、`patient`、`end`(程序走完时登记的效应，停在 await 时不登记)；一律 `serial`；`ExternalError` 不包成可以接住的失败；被放弃的加载在下一个 `await` 处停下，par 的分支同样，程序不再往下走。核心没有加载句柄时拒绝。

这与 `Ext/ForestResume.v` 的读法一致(33.9)：演算里续点是 `resume` 从留下的项算出来的(`forest_done_same`)，不是从重跑里认出来的；包从存着的节点续上，按次序认领 n 个留下的顶层节点(`log_cut`)，正是这件事。

### 33.3 适配层在 fork 线上

- **内核** `FORK_KERNEL`：`state`、`isLive`、`isDisposed`、`snapshot`、`leak`、`fail`、`restart`、`report`、`config`，都是公开的。`viewFail` 什么也不做(核心自己清除)。`failure` 把核心的 `ExternalError`(没有 `kind`)记为外部失败，资源自己结束时报它的 `cause`(适配层的 `crash: ...`)，与通用线相同。`selfStatus` 挂在根上下文上(29.3)。
- **可选依赖**用核心的：`build` 交给核心 `{ inject, optional, ... }`，加载时按 `fiber.present` 算在场集。核心在在场集变了(出现、消失、换实现)时整个重新加载，即 Ext/Optional.v 的"一律重载"，不再套外壳 fiber。
- **每个插件都交给 `@cordisjs/freer`**，不走 `makeApply`：
  - freer 程序(`nativeFreer`)：EDSL 的节点译成包的节点。`read`、`readOpt`、`await` 一个声明的依赖时交给包(包记下访问)，读到的服务值再换成程序看到的值(冻结部分，或者端口读出的值)；`try`、`endTry`、`par`、`fail` 原样；其余每条指令是包的一个 `effect`，由 `machine` 执行，这次执行登记的撤销项就是这个 effect 的撤销。异步的资源获取与外部读取接一个 `task` 等回答，获取再接一个 effect 提交。
  - 生成器插件(`genFreer`)：把生成器包成一次性的 freer 链(每个节点的 `next` 只调一次，不回卷、不 catch)，每条有效应的指令是包的一个 `effect`。于是生成器插件的每项撤销也是 fiber 的效应，按 `serial` 逆序撤。开头是一个什么也不做的 `task`：生成器在加载开始以后才第一次 `next`，与 `makeApply` 相同，反应子 fiber 的程序还没开始时可以作废(第 18 节)。
  - `machine` 是从 `makeApply` 里提出来的一次加载的指令执行，通用线的生成器插件与 fork 线共用一份。
  - rt.js 的规则落在包的选项上：嵌套的与提供东西的插件 `rewind: false`，声明 rewind 的 `true`，其余 `'await'`；顶层、不提供的才 `catch`；`each`、`provide`、层目标的 put 的 effect 碰全部声明的依赖(屏障，30.2 第 6 条)，put 碰它的键，资源、`on` 与其余指令不碰键(第 32 节)。
  - `provide`：生成器插件当场让别人看见(与通用线、演算的 `PProvide` 相同)；freer 程序的到 `end` 时才真的提供(30.2 第 8 条，它的 Active 是走完)。当场 provide 撞上退役提供者时，那一项不留在待提供的集合里，否则重新加载走完时会再 provide 一次、撞上自己。
  - 子 fiber 不从 fiber 上摘下。`fiber.leak` 也会把子 fiber 移出核心的子 fiber 表，核心与包于是以为程序没有 spawn，照样回卷、接住失败。不摘时卸载会再调一次处置，处置是幂等的。
  - 每个 fiber 一份状态，跨加载保留：留下的效应(比如 `on` 的登记)的闭包属于创建它的那次加载，"程序走完了没有"要从这份共享状态读。程序走完以后才登记的撤销项(反应子 fiber、each 成员)各是 fiber 上的一个效应。
  - 根 fiber 在 freer 的标记之前登记自己的 `edsl volatile` 效应，回卷留下任何效应就留下它；续跑的加载(`load.pending > 0`)先 `adopt()` 它，不再登记。
- **资源**由核心的 `fiber.hold` 登记释放(`commit` 的 `held`)。获取仍由适配层做，`hold` 的 `acquire` 只交回已经拿到的句柄；释放时的统计(`resources`)与 leak 记录不变。`hold` 在包的 `effect` 的 setup 里调用，属于那个效应(33.2 的嵌套效应)：撤销次序、回卷与局部 catch 都由核心管。资源自己结束交给 `hold` 的 `end`。资源在加载中途结束以后，核心拒绝之后的效应；正在等的另一个异步获取回来时若本 fiber 的资源已经结束，适配层当场释放它，加载以外部失败结束。
- **外部读取**是 `fiber.external(canon(req), read, { scope, watch, equals })`：按 fiber 作答的(`pc`)用 `scope: 'fiber'`，否则 `'component'`；`equals` 按 `canon` 比较。`watch` 的通知到来时，下一轮对整个组件做 `registry.reconfigure`，与通用线、`Reconfigure.v` 相同；只重读通知的那一个键不够。`reconfigure` 在 fork 线上返回 Promise(异步回答到来再比较)。`useWorld`、`forgetWorld` 经 `registry.forget` 忘掉旧回答。
- fork 线的分支在 `runtime/cordis.js` 里只有三处：`build`、外部读取、外部世界的 API；没有拆成单独的文件。

### 33.4 没有改用的

- **持久数据**不改用 `PersistentTable`。语义不同：`PersistentTable` 的快照跨重启保留(`Persist.v` 的模型)，EDSL 的 `#:data` 是条目的配置，每次加载重新读，loader 可以改它。把一个映射到另一个，要么丢掉 loader 的改写，要么丢掉跨重启的快照。基于 fork 的 dsh 用的是兼容包(第 37 节)，持久数据仍是条目的配置，这一条不变。
- **贡献键与 each** 不改用 `@cordisjs/contrib`、`@cordisjs/each`。按演算评估：它们与适配层的实现由同样的规则推出，语义相同，而适配层的实现还与键卫生、选择器绑定、宿主作用域接在一起，改用没有语义上的收获。对照时查出 `@cordisjs/contrib` 一处与演算不同：不带读者的 `chain(name)` 只取一个标签，演算的 chain 取全部标签。这改在 fork 里(带读者时取读者的标签)。

### 33.5 两条线之间登记的差别

- **par 区域上包留得比 rt.js 多。** `freer-diff` 在 fork 线上放宽一处，只对带 par 的程序：一行里 Cordis 留下的 a 可以多于 rt.js(多重集包含 rt.js 的)，其余字段仍须相等。回卷之后留下的最后一项落在 par 区域里时，rt.js 把整个区域撤掉，包留着它、从区域之后续上(27.3 第 2 条)；两边续上以后相同，不同只在停着等的时候。rt.js 的这处保守可以照包的做法改，要连同 `Ext/Par.v` 的规则一起动，没做。
- **`test/patient.mjs`**：闸门关着时 `twice` 场景的组件体在通用线上执行 1 次，fork 线上 2 次(`twice_rank` 两条线都是 2)。生成器插件在 fork 线上开头多一步，Y 赶在 A 的撤销窗口里 spawn 了 P，这正是演算里的窗口(P 已移除、G 还没撤)。通用线上那个窗口只有几个微任务，Y 插不进去。所以这条差别是 fork 线离演算更近。
- **耐心调度。** fork 线上用核心的 `patient`(等任何 fiber 都不在加载、卸载)，适配层的闸门只看 EDSL 的 fiber(第 16 节)。`EDSL_PATIENT=1` 只在 dsh 上跑整套。
- **difftest 的 fn、gen 写法多一组 clear**：多出的是依赖消失时清除失败(见证 `s11195`：insert P, insert F, dispose #0)。核心演算没有 VClear，所以重放判为分歧；这正是对齐 ViewFail 的效果。EDSL 写法不受影响。
- **资源获取比 rt.js 多**(2026-12-27 在 fork `95c2dc2` 上重跑种子 7 的 300 例：rt.js 130 次，Cordis 147 次)，原因：有 provide 或嵌套的例子整个重新加载，几个变化落在加载中途时 Cordis 每一步都重做。

### 33.6 检查

- **fork 自己的测试**：core、persist、freer、contrib、each、layers、supervisor 七个包的测试全过（当时记为 731 个，跑法同样没有排除 `.worktrees/upstream`，数里含上游的核心测试；排除后 `95c2dc2` 上共 504 个），lint 干净(`typecheck` 在 freer 测试里有三处 `internal/error` 的类型错误)。全仓库失败的 39 项与 fork 的 `FORK.md` 记的环境失败相同(WSL `/mnt/d` 上的 fs、package-manager、hmr 的文件监视、http 的 WebSocket)。
- **`edsl/check.sh`** 在两条线上都过，现在的数字见 34.6。fork 线另跑过 `freer-diff.mjs`(当时叫 `layered-diff.mjs`)种子 1–6 各 300 例、种子 7 的 1000 例，全部一致。

### 33.7 一路查出的错

把所有插件压到 fork 的包上、跑 `layered-diff`、`fork.mjs`、difftest 与 EDSL 测试时查出，都已修掉：

- fork 核心：`serial` 下 provide 等子 fiber 等不到；抛错的加载被回卷，留下了前缀(`layered-diff` 种子 3 第 22 例：`[rewind] put 1; resource 2; ext 7`，ext 被拒的同时 b 消失)；排在退役提供者后面的加载在绑定撤走后被当成 ACTIVE 提交；资源在加载中途结束后，加载要到走完才失败；`hold` 的释放不能是异步的，串行撤销的次序会乱。
- fork 核心：效应 setup 里新登记的效应是顶层的(见 33.2)。改成嵌套以后 `mount.mjs` 又查出一处：适配层的 `each` 在 setup 里同步收到 `internal/status`，监听器建的成员子 fiber 被收进了正在跑 setup 的那个效应，agent a1 结束时 a2 的工具也撤了。于是规定监听器不算嵌套。
- `@cordisjs/freer`：被放弃的加载要到下一个效应才停，程序在两者之间照样往下走；核心的排队与续跑信号被包成操作失败，局部 catch 会接住。
- `@cordisjs/contrib`：`chain` 与演算不同(33.4)。
- 适配层：`fiber.leak` 移走子 fiber(`layered-diff` 种子 1 第 4 例)；外部读取只重读通知的键(种子 1 第 270 例，observe)；资源结束后回来的异步获取没人提交，资源丢了(`crash.mjs`，释放计数少一)；`on` 处理器里的局部变量遮住了提出来的 `st`。
- 生成器插件的 `provide` 起初沿用 freer 程序的规则推迟到走完：difftest 的 EDSL 写法在 fork 上多出两组分歧(原先只有 insert-refused 一组,553 个)：`fail`(见证 `s347`：`insert PF`)与 `instr`(见证 `s240`：`insert Pw`，Cordis 先登记了贡献，演算的下一步是 `PProvide`)。演算的 `PProvide` 当场生效，推迟只对 freer 程序成立，改回当场 provide。
- 适配层：条目配置更新(`fiber.update`)后插件重启，`pluginConfig` 却仍读到旧值，因缺配置而失败的也恢复不了；通用线没有这个问题。核心把 `scope: 'fiber'` 的回答一直记在 fiber 上，只有 `reconfigure` 重问，也没有忘掉单个 fiber 的回答的公开接口。改成每次问都与当时的配置比，变了就换一个键(`runtime/cordis.js` 的 `configSlot`)。12-28 在真实宿主上跑 `dsh/testwatch` 时查出，`test/config.mjs` 加了一项。

### 33.8 没做

- **基于 fork 的 dsh。** 原计划改 dsh 宿主那一层走 fork 的接口(条目配置用 `external` 加 `reconfigure`,持久数据用 `PersistentTable`)。实际改用兼容包,dsh 不改源码,见第 37 节。
- **后端没有拆成单独的文件**，版本表的条目也没有写明属于哪条线(现在按代际选内核与 `build` 的分支)。检查在 `check.sh` 里按 Cordis 分段，没有按线重排。
- **宿主改写的测试**在 fork 线上用一个宿主剖面跑(`runtime/dsh-fork.js`，`check.sh` 的 fork 段)，`check.sh` 不起真实宿主。真实的基于 fork 的 dsh 上的对照见第 37 节。剖面给 rc.16 一代的根补上 dsh 插件依赖的 4.2 接口、打开耐心调度。loader 的配置提交由 `plugEntry` 照 dsh 的 loader(dsh `9e7a095` 的 `vendor/loader/src/config/entry.ts` 的 `_commitVolatile`)做：只有 volatile 字段变了时不重启，新值写进执行拿着的那些 `Volatile` 引用，只给条目自己的 fiber 发 `loader/volatile-update`；别的字段也变了就是普通更新，重启。rc.16 一代核心不公开校验后的配置，`plugEntry` 经 fiber 选项 `config` 记下，适配层的 `config` 经条目根的 apply 记下(`entryConfigs`)。比较 volatile 以外的字段用 `unvolatile`，是 dsh 的 `equalExceptVolatile` 在没有 Schemastery 时的近似。持久数据仍是条目的配置，不是 `PersistentTable`(33.4)。这样 genui、imagegen、memory 也在 fork 上跑：两代各 11、9、10 项全过。

### 33.9 形式化

`theories/Ext/EffectForest.v` 与 `ForestResume.v`。演算的撤销栈是平的：一条指令压一项，资源获取是世界键上的一个 `UOp`(32.4)。fork 上一条指令是一个外层效应加它的嵌套效应，每个 fiber 的效应是一片树林。所以要证的是一个精化：把树林按顶层节点读成平的栈(读法 α)，正好是演算的累加器。拆开是四条：

1. **撤销次序**：对任意一串配对良好的登记(setup 的开始与结束成对，嵌套成括号)，树林的撤销次序(外层先撤自己，再按逆序撤子项)等于摊平后登记次序的逆序。所以分组不改变后进先出，演算的 `LUndo` 一项对应实现里一棵子树的若干步(带停顿的模拟)。
2. **切点**：回卷与局部 catch 留下前 n 个顶层节点，等于在摊平的序列上留下一个前缀，切点落在括号边界上。所以 `Rewind.v` 的 `es_done`、`Catch.v` 的 `cs_catch` 要的"留下的项是一段运行的前缀"(`Tr`/`Corr`)在实现上成立，`RewindResume.v` 的续点论证照搬。
3. **失败原子性**：setup 抛错时，回滚之后树林与之前相同。这对应演算里失败的操作不压项。
4. **一条指令一项**：包的每条 effect 指令恰好产生一个顶层节点(它的子项不算)，读法 α 下顶层节点与演算累加器的项一一对应。读服务在演算里也是一项，核心却只把它记进回卷日志，不产生效应；所以读法 α 给每次读补一个没有子项的节点，放在它执行的位置上(2026-12-28 补上这一句，原来漏了读)；外部回答与监听器登记的效应不在里面(屏障与 `await` 两条规则)。

前三条只是关于括号序列与树的组合事实，不碰演算，单独成一个文件。模型：一个 fiber 的运行是事件序列，`Open e`(setup 开始)、`Close e`(setup 返回，`e` 连同收集到的子项登记)、`Abort`(setup 抛错)、`Bar`/`EndBar`(派发调用监听器，或别的 fiber 的 setup 在跑)；`exec` 是核心的记账：打开的 setup 的帧栈(`None` 是屏障)、顶层树林、回滚跑过的撤销。证了的：

- `undo_rev`：树林的撤销次序(先撤自己，再逆序撤子项)等于后序的逆序。`wb_undo`：括号良好、没有屏障与失败的运行(`WB s f`)，`exec` 从空状态建出 `f`，后序就是关闭的次序，所以撤销次序正好是关闭次序的逆序。
- `exec_barrier`：一段监听器的运行只在顶层加它自己的树，不碰本 fiber 打开的帧与它们收集到的。
- `exec_abort`、`abort_atomic`：抛错的 setup 让帧与树林照旧，收集到的按逆序撤掉。
- `wb_cut`、`exec_cut`、`undo_cut`、`log_cut`：留下前 n 个顶层节点，等于运行在括号边界上切成两段，前一段走完时没有打开的 setup；丢掉的先撤；回卷日志(根的序列)在同一处切开。
- `acc_of`、`acc_cut`、`acc_kept`、`undo_blocks`：给每个顶层节点一个演算的项(`it`)，累加器是 `rev (map it f)`，新的在头。`LUndo` 先弹的那些项正是丢掉的节点，剩下的是留下的节点；每个顶层节点的撤销是一块，演算的一次 `LUndo` 对应实现里撤一棵树。

接到续点论证的是 `theories/Ext/ForestResume.v`：

- `pop_dropped`：从树林读出的累加器开始，`LUndo` 弹出与丢掉的顶层节点一样多的项，剩下的正是留下的节点读出的累加器。
- `forest_done`、`forest_deeper`：回卷中的 fiber 持有留下的节点的累加器、它们不碰 `ks`(`Kept`)时，`RewindResume.resume` 算出的程序 P 满足 `es_done`(或 `es_deeper`)的前提，这一步可以走；而且 P 沿着恰好与留下的顶层节点一样多的事件走到，即回卷日志里留下的条数(`log_cut`；一条 effect 声明的键的访问与它合算一条，读各算一条)。fork 的 freer 包从第一条被撤的指令自己的节点续上，`theories/Ext/RewindSaved.v` 证了这正是 P：按包的记法取出的节点(`saved_at`)等于 `resume` 的结果(`forest_saved_done`、`forest_saved_deeper`)，见 [UNDO-ZIPPER.md](../docs/extensions/UNDO-ZIPPER.md) 第 7 节。包确实这样取，由 `test/resume-point.mjs` 核对。
- `forest_done_same`、`forest_deeper_unique`：对留下的项，满足 `Tr` 前提的程序只有 `resume` 算出的那一个。所以 fork 续上的，就是演算的续点。

这些定理在 `RI` 下陈述(`done_resume` 也是)，`RI` 沿不含反应的扩展运行成立(`ri_init`、`ri_nrun`)。`Print Assumptions` 对各定理都是 `Closed under the global context`。覆盖的范围：屏障与失败是作为一段运行的引理给出的，靠 `exec_app` 接到括号良好的段之间；没有把"段里还有屏障或失败"的一般运行写成一个关系。第四条是读法本身，与 32.4 一样是建模的主张，由 `freer-diff`、`fork.mjs` 对拍支撑。

## 34. 通用线不支持 freer 程序(2026-12-25)

局部回卷、局部 catch、fiber 内的并发、加载中途等待(第 21、22、25、26 节)只在 fork 线上。通用线(dsh 4.2.1、上游 rc.16)遇到 freer 程序就拒绝，不再用第 30 节的分层去模拟，也不退回"当生成器整个重载地跑"。

### 34.1 为什么

- **分层是模拟，模拟有边界。** Cordis 的 fiber 只能整个重载，分层把一个程序按"第一次碰哪个键"拆成子 fiber，拼出回卷与等待。拼出来的东西各有缺口：par 只能按顺序走(30.3)，等外部回答的分支挡住别的分支，而对拍只比最后的多重集，看不出来，这就是 33.1 说的悄悄降级；catch 跨层要推迟一轮；屏障之后退回整层重做；fiber 多，资源获取也多。
- **这几样控制流要的是核心层面的东西。** 续点、选择点、区域算一步，fork 的加载句柄(33.2)直接给出，`Ext/ForestResume.v` 证了 fork 续上的就是演算的续点。通用线上没有对应的东西，只能靠 fiber 的结构去近似，每一处近似都要另外对拍、另外登记。
- 所以按 33.1 的原则：只有 fork 能做好的特性，通用线拒绝。

### 34.2 规则

- 前端只在插件用了 `#:rewind`、`try`、`par`、`await` 时生成 freer 形式(Racket 的 `lang.rkt`，OCaml 的 `interp.ml` 见到 `try_`、`par`、`await` 就改用 freer 形式)。所以"是 freer 程序"就是"用了这几样控制流"，适配层看插件的 `freer` 标记。
- 通用线的 `build` 遇到 freer 插件就抛错：`toCordis` 时就报，一条指令也不跑。生成器插件 spawn 一个 freer 子插件时，这条 spawn 是操作失败。
- 有界循环(第 24 节)不受影响：生成器形式里它是 `for … of`。试运行(第 23 节)是 rt.js 的，也不受影响。
- rt.js 照旧实现这几样：它是参照实现，不是哪条线的后端。

### 34.3 fork 线的特性清单

只在 fork 线上的特性，通用线上一律拒绝(34.2)。以后加的只有 fork 能做好的特性，也记在这里。

| 特性 | 写法 | fork 线上靠什么 | 依据 |
|---|---|---|---|
| 局部回卷 | `#:rewind` | 加载句柄：`adopt` 认领留下的效应，`access` 记访问，包从撤到的那条访问续上(33.2) | `Ext/Rewind.v`；`Ext/ForestResume.v` 证了续上的就是演算的续点(33.9) |
| 局部 catch | `try … else …` | `load.mark`、`undoTo`：撤回到选择点，走 handler | `Ext/Catch.v` |
| 加载中途等待 | `await k` | 包的 `resume` 谓词 `'await'`：停下的加载是 ACTIVE，`inspect(fiber).awaiting` 写着在等哪个键；键出现时回卷，从 `await` 续上 | `Ext/RewindOpt.v`；第 26 节 |
| par 的真并发 | `par` | 包的 par 循环：一个分支在等 task(外部读取、异步获取)时，别的分支照走，各分支的 task 同时在途。分支失败时等在途的 task 都落地，再让 par 失败；`par` 外面的 `try` 接得住。回卷时整个区域算一步(`load.atomic`) | `Ext/Par.v`；fork 的测试 "runs the other branches while one waits for a task"(`packages/freer/tests/index.spec.ts`) |

par 的真并发单列一项，因为通用线以前给过它的弱化形式(34.1)，现在直接拒绝。

par 交错的范围，fork 线与 rt.js 曾经不同：

- **rt.js** 原先只在不提供的根 fiber 上交错，子 fiber、提供者里依次走(`chainFreer`，25.1)。
- **fork 的包**在每个 fiber 上都交错，包括子 fiber、提供者，以及 34.4 以后原样交给包的 `on`、`each` 处理器。
- 分支里嵌套的 `par`，两边都依次走。

依次走是交错的一种，所以 `freer-diff.mjs` 比较多重集时两边一致。下面先对照 `Ext/Par.v`(2026-12-25 核实)，再把 rt.js 改成在每个 fiber 上交错：

- **提供者从来都在范围内。** 交错是 `ps_pick`：一个 Inactive 的 fiber 在下一次加载之前换成另一种交错(`sib`)。对提供，它只要求换上的交错提供同样的键(`Hsprovs`)，不要求不提供。核实时它还要求 `parent f = None`，只对根，见下面的推广。
- **rt.js 当时比演算保守。** rt.js 不在提供者里交错，演算没有这一条；核实时 Par.v 文件头的"只在不提供的根上交错"说的是 rt.js 当时的做法，不是定理的前提(文件头已随推广改写)。所以 fork 的包在根提供者里交错，在 Par.v 证的范围之内。
- **推广到子 fiber(12-25 证)。** 原先 `ps_pick` 的前提是 `parent f = None`，换上的记录 parent 置为 `None`，所以 fork 的包在子 fiber(spawn 出来的、`on` 的反应、`each` 的成员)里的交错不在证的范围内。现在 `ps_pick` 去掉这个前提，换上的记录保留原来的父 fiber。所需的是 `Rewind.v` 的 `sw_wf_par`：新记录是根，或者保留原来的父 fiber，`WF` 都成立。理由是父 fiber 的撤销栈没动，里面仍有这个子 fiber 的 `USpawn`；父 fiber 也不会是它自己，因为它不持有 `USpawn`(`Hnosp`)。原来的 `sw_wf` 是它的特例，签名不变。`par_wf_step`、`par_sinvw_step`、`par_no_trace` 的陈述不变，现在对任何 Inactive fiber 的换都成立。
- **所以 fork 的包在每个 fiber 上交错，都在 Par.v 证的范围之内。**
- **rt.js 也改成在每个 fiber 上交错(12-25)。** 原来的限制只是跟着演算当时的范围走，没有运行时自己的理由；`_run` 与 `dryRun` 里各一处条件改成只看是否在分支里。回卷与局部 catch 照旧只在不提供的根上，分支里的项照旧标 `par`。两边范围相同了，这一条差别不用再登记。前端的分析器原先还按旧限制拒绝 `par in a plugin that provides`、`par in reaction`，12-25 一并放开(`racket/sym.rkt`、`ocaml/interp.ml`)。示例是 `catch.rkt` 的 `par-provider`(两个分支交错，走完才提供 `api`)与 `par-reactor`(反应里的 par)，两版逐字相同，`test/par.js` 在生成的模块上查。
- **运行时一侧的对拍。** 分支失败、视图变了，都等在途的回答落地，再失败或卸载。`edsl/test/par.js` 的随机对拍现在把程序轮流放在根、提供者(走完再 provide)、spawn 出来的子 fiber 上跑。2000 个程序全部与走出的交错的顺序程序一致：三种各约 667 个，其中交错了的根 165、提供者 166、子 fiber 170。fork 的包由 fork 的测试与 `freer-diff.mjs` 支撑。

不在清单里的：有界循环(第 24 节)在生成器形式里也能写；试运行(第 23 节)是 rt.js 的。

### 34.4 改了什么

- `runtime/cordis.js`：删去分层(`buildLayer`、`rootFailer`、`freerStep`，以及 `makeApply`、`makeShell` 里与层有关的部分)；`makeApply` 只跑生成器。`touched`、`BARRIER_OPS` 是 fork 线记访问与屏障用的，留下。
- 删去 rt.js 的 `fromFreer` 与适配层的 `asGen`。它们把 freer 程序压平成生成器：`try` 直接走主体，`par` 按顺序走(第 21、22、25 节说的"在 Cordis 上"就是它)。分层以后它只剩一个用处：freer 插件的 `on`、`each` 处理器。fork 线上这些处理器原先也经它压平，`par` 因此按顺序走；现在处理器与插件同形，freer 插件的子 fiber 带 `freer` 标记，处理器原样交给包，`on` 的开头同 `genFreer` 是一个什么也不做的 task(在途事件在程序开始之前可以作废，第 18 节)。`test/catch.js` 里测 `fromFreer` 的一项删去，`loop.js`、`rewind.js` 改用 rt.js 的 `freerGen`。
- 测试：`layered.mjs`、`layered-diff.mjs` 改名为 `freer.mjs`、`freer-diff.mjs`。fork 线上照旧完整地跑；通用线上只检查拒绝(`test/gen.mjs` 的 `LINE` 与 `rejectsFreer`)。`onebot-rw.mjs` 在 dsh 上只检查拒绝 `edsl-onebot-qq-rw`。
- 第 30–32 节在 dsh 与 rc.16 上的数字是历史记录。

### 34.5 没改的

- **通用线仍模拟两样核心语义**：失败按视图清除(ViewFail)，Active 时的外部失败(33.1)。它们不是控制流，生成器插件也要；拿掉的话，通用线上的失败就与演算不同。
- **前端不分线。** 同一个程序照样生成，拒绝发生在装插件时。要在编译期就报，得让前端知道目标是哪条线，没做。
- **onebot 的 `#:rewind` 改写**在 dsh 上跑不了；三方对照在 fork 线上用宿主剖面跑(33.8)。

### 34.6 检查

`edsl/check.sh` 全过。
- **通用线**：`freer.mjs`、`freer-diff.mjs` 在 dsh 与上游 rc.16 上都只检查拒绝。其余适配层测试照旧全过。difftest 的 edsl 写法在 dsh、rc.16、fork 上都是 553(只有 insert-refused)，intersect 0，fn-rc16 672、gen-rc16 680，与删分层以前相同。EDSL 写法本来就不用 freer 程序。
- **fork 线**：`freer.mjs` 8 项过，`freer-diff.mjs` 300/300(种子 1，par 放宽 3 行；另跑种子 7，300/300)，`fork.mjs` 500/500，difftest fn 699、gen 707。处理器原样交给包以后，这几项都没有变。
- `onebot-rw.mjs` 要 `OB_ORIG`，这次没有装原插件，check.sh 跳过了它；它在 dsh 上走的拒绝路径与 `freer.mjs` 相同。

以上是 12-25 的记录。**2026-12-27 重跑**(cordis-rocq `40da125`；fork 检出 `e2e7b18`，`packages/` 下与 `95c2dc2` 只差 persist 的 README，核心 `4.0.0-rc.16+fork.10`；兼容包 `4.2.1+fork.11`；dsh `9e7a095` 带的 4.2.1；上游 `8dece7f`；WSL，node 24.22.3，用时 6 分 53 秒)，`check.sh` 退出码 0，没有跳过任何一段：
- **通用线**：`freer.mjs`、`freer-diff.mjs`、`onebot-rw.mjs` 在 dsh 与上游 rc.16 上只检查拒绝。difftest 的数与上面相同：edsl 写法在 dsh、rc.16、fork 上都是 553，intersect 0，fn-rc16 672、gen-rc16 680。`explore`(`OPS=1`)：dsh 4.2.1 上 `single` K = 18、124 个节点，`pair` K = 69、1628 个；上游 rc.16 上 23、154 与 74、1821；都是 0 违例(`par-freer` 只在 fork 线)。
- **fork 线**(fork 的核心与兼容包，两份的数逐个相同)：`freer.mjs` 10 项过，`freer-diff.mjs` 种子 1 是 300/300(par 放宽 0 行)、`KEYS=scoped` 种子 2 是 300/300(放宽 4 行)，`fork.mjs` 500/500 与 difftest fn 699、gen 707(这两项只在 fork 的核心上跑)。`explore`：`single` K = 43、274 个节点，`pair` K = 120、2925 个，`par-freer` K = 140、18700 个，都是 0 违例。

### 34.7 fork 线对拍补的缺口(12-25)

`freer-diff.mjs` 原先没覆盖宿主定义的作用域上的 on/each、`mount`、层目标的 put、scoped 键模式(EDSL.md 第 9 节第 3 项)。先补了后三样，另外把放开的 par 也接了进来；宿主作用域在本节末尾补上：

- **反应与成员里的 par。** `on`、`each` 的处理器里五分之一带两个分支的 par，同 34.3 放开的写法。
- **层目标的 put。** 四分之一的程序声明宿主 `lab`，put 到值层 `knob`(`runtime/lab.js`，rt.js 与适配层共用同一个所有者)。比较时多比 `knob` 的实际值。宿主插件没有键作用域，这些程序不写 `each`。rt.js 一边每例之后也拆掉，层是共用的宿主状态。
- **scoped 键模式。** `KEYS=scoped` 时两边都开键卫生，绑定按提供者的作用域找。`check.sh` 在每份 Cordis 上另跑一次(种子 2)。
- **生成的示例。** `freer.mjs` 在 fork 线上装 `par-provider`、`par-reactor`，查的与 `test/par.js` 在 rt.js 上的相同，10 项过。

**查出并修掉的，都在 rt.js：**

- 宿主插件的反应子 fiber 与 each 成员没有带上 `host`，`inject` 里的层目标被当成普通键，子 fiber 停着不走。适配层一直带着。
- `_changedKeys` 没有像 `target` 那样跳过层目标，每次回卷都把 `knob` 算成变了的键，于是退回整个重做。
- `keptBy` 不认层目标上的 put(撤销栈里是 `layer` 项)。它也是 put，不碰变了的键就留下(32.1)。

**查出的另外两处：**

- **fork 线上的资源泄漏**，见 34.8，已修。
- **适配层不在运行时查 kSub。** scoped 时父插件没有声明子 fiber 的导出依赖，rt.js 让子 fiber 停在 `undeclared`，适配层照样替它解析。kSub 本来由链接期检查，对拍里的父插件改成声明了。

**宿主作用域上的 on/each 与 `mount`(12-25 补)。** rt.js 没有宿主作用域，演算里它与键作用域相同(`Ext/Intersect.v` 的条目键)。对拍的做法：

- 四成的程序(不声明 `lab` 的)声明测试宿主 `fd`。Cordis 一边用 `defineScope('fd', 'inst', ...)` 定义作用域：实例是对象，各有一个上下文(根下的一个插件，`mount` 的目标)，条目是 `{ n }`，端口 `e` 的 put 记在实例上。
- rt.js 一边仍是键作用域，但宿主实例的身份是对象，结束了不再出现，所以槽里每来一个实例用一个新键 `inst#<序号>`，结束即撤掉提供者，键不再用。
- 脚本里槽 `inst#1`、`inst#2` 的 `add`/`drop` 是实例的来去；`swap` 是同一个实例换条目：Cordis 一边报 `changed`，rt.js 一边同一个键换提供者。
- `on` 一半带作用域 `inst`，事件载荷 `{ n, i }` 的 `i` 指定槽，两边各把它换成自己的实例。槽空着时 Cordis 一边不起子 fiber，rt.js 一边的子 fiber 等一个不会出现的键，两边看得见的结果相同。没声明 `fd` 的程序里，带作用域的 `on` 是键作用域，两边都是 `inst#i`。
- 宿主作用域时，成员与作用域反应的处理器里四成先 `mount` 一个子插件(读 `b` 往 `a` 上 put)。

变异检查：去掉 `changed` 的报告(成员留着旧条目)、去掉 `watch` 的结束报告(作用域反应在实例结束后还在)，都在前几例里查出分歧。

**提覆盖率(12-25)。** 起初默认的特性组合下每 300 例只有 1–5 次快照里有作用域反应、0–7 次有 `mount` 的子 fiber：顶层每步只有 4% 是 `on`，作用域反应还要有事件、实例在场。改成：声明 `fd` 的程序七成在顶层带一个作用域反应，没有 `each` 的一半补一个；作用域处理器里 `mount` 从四成提到六成；有作用域反应时脚本里 emit 从 15% 提到 30%；实例槽一开始在场从一半提到四分之三。之后种子 1–8 每 300 例有 11–34 次作用域反应、35–87 次 `mount`、48–105 次宿主作用域端口上有值，两种键模式都全过。提上去以后查出两处：

- **适配层：新实例从没走完的程序上挂成员。** 宿主作用域的 `appear` 直接同步，没像别的同步那样查 fork 线上"程序走完、不在重新加载"。程序停在 `await` 上时来了新实例，Cordis 一边挂了成员，rt.js 只从 Active 的 fiber 实化(30.2 第 7 条)。改成同一个条件；程序走完时那次同步经 `list` 补上。
- **fork 核心：先 `ext` 后 `observe` 同一个请求时不订阅。** `fiber.external` 只在第一次记住回答时看 `watch`，第一次是不带 `watch` 的 `ext`，后来的 `observe` 命中已有的回答，就没订阅，世界变了收不到。rt.js 的 `_watch` 补订阅，于是世界换版本时对组件重问记住的回答，回答变了整个重来(30.2 第 9 条)。fork `82c36b2` 改成每个记住的回答由第一个带 `watch` 的读取订阅，核心版本升到 `4.0.0-rc.16+fork.7`，`.6` 登记为不支持(28.1)。

另外 `check.sh` 原先没开 `pipefail`，`node 测试 | tail -1` 的退出码是 `tail` 的，测试失败了也往下走(换版本以后 `versions.mjs` 失败了，`check.sh` 仍退出 0)。现在开了；本来就该编不过的 `raco make bad/tmpl-key.rkt` 改成先写到文件再 grep。开了以后别的步都过，之前没有被吞掉的失败。

调试：`ONLY=i` 只跑第 i 例，`STEPS=1` 打出动作、rt.js 的每一步、Cordis 一边 W 的状态与世界的订阅数。

### 34.8 fork 线上的资源泄漏(12-25)

34.7 补对拍时查出：`freer-diff` 种子 5 有一例结束时 Cordis 一边资源 2 占着两份，rt.js 一份。把所有 fiber 卸掉以后仍有一份不放，所以是真的泄漏，不只是多占了一阵。

**经过。** 最小的重现是根 fiber、生成器或 freer 都行、不声明 rewind，程序 `observe; resource 1; resource 2 (async)`。世界换版本，核心的 `rereadWorld` 调 `fiber.restart()`；不等平静就撤掉可选键 k 的提供者，重启的那次加载在等资源 2 的时候被放弃，又开始一次。被放弃的加载撤掉了已提交的资源 1；资源 2 的获取随后回来，可包不再走那次加载的后续，提交它的效应永远不会登记，句柄没人释放。同步获取没有"回来"这一步，不漏；dsh 与上游 rc.16 走 `makeApply`，那里的 Cordis 卸载前先等在途的那次迭代，获取总是先进撤销栈、再由卸载释放，也不漏。

**修法**(`runtime/cordis.js` 的 `nativeFreer`)：异步获取回来时，这次加载已不是当前的(新的一次已开始，或 fiber 不在 LOADING、已处置)，就当场释放；是当前的，交出之前记进这次加载的 `pending`，提交它的效应摘掉，下一次加载开始时还在的都释放。释放计入 `resources.released`。孤儿资源在别的项撤完之后才放(上例是先放 1 再放 2)，次序与后进先出不同；它从没进过撤销栈，这不影响别的项。

**后来。** 这个修法与 PROTOTYPE.md 10.14 定下的规则不一致(那里等在途的获取落地、再按后进先出撤掉),第 35 节换成了加载的收尾态,`pending` 去掉了。

**补偿的两半不一样。** 回来时加载已不是当前的、当场释放的那一半，相当于 DESIGN.md D6"在途操作"的"放弃"：这一步在演算里没有走，获取回来的东西从没成为效应，释放它不碰撤销栈，所以它是演算的执行，只是与 10.14 选的"落地"不同。另一半记进 `pending`：获取已经交给程序，加载在登记提交它的效应之前被放弃，句柄要等下一次加载开始时才释放。这时它比所在那次加载的卸载活得久，也不在撤销栈里，演算没有这样的执行，`all_unloaded_exact` 不覆盖它。第 35 节去掉的主要是这一半。

**检查。** `test/crash.mjs` 新加一项(fork 线上生成器与 freer 各一次，dsh、rc.16 上生成器一次)：回答变了之后不等平静就撤掉 k，每个资源只占一份，卸载后都放了。去掉修法，这一项在 fork 上失败(资源 2 两份)。`freer-diff` 种子 5 现在 300/300。

## 35. 被放弃的加载在收尾(2026-12-25)

34.8 的修法是补偿：获取回来时加载已被放弃，就当场释放，或者记下来留到下一次加载开始时释放。它不按后进先出，与 PROTOTYPE.md 10.14 的规则不一致。10.14 的规则是：在途的获取先落地，进撤销栈，再由卸载按后进先出撤掉，对应演算的 `may_step`，`all_unloaded_exact` 覆盖它。dsh 与上游 rc.16 走 `makeApply`，本来就是这样。

**fork 核心原来就在等。** 加载被放弃(依赖变了重启，或 fiber 被处置)时，fork 核心要等 `apply` 返回才处理放弃(`_advance` 在 `_inertia` 置位时直接返回)。这期间 fiber 仍是 LOADING，`ctx.effect` 照收。漏洞出在 freer 包：异步获取原先写成 task 加 effect 两条指令，task 回来时 `alive()` 已经是假，包就不再走后续，提交获取的那个 effect 永远不登记。核心缺的只是把这段状态露出来。

**改了什么**(fork `8a9bd23`，核心 `4.0.0-rc.16+fork.8`)：

- **核心。** 加载句柄加 `settling`：这次加载已被放弃、`apply` 还没返回时为真。`current` 为真时、`apply` 返回后都是假。
- **freer 包。** 新指令 `I.acquire(run, commit, label?, keys?, release?)`：等 `run` 落地，再把 `commit` 登记成一个效应。加载在等的时候被放弃(`settling`)，落地的照样登记进这次加载，由卸载按后进先出撤掉，程序不再往下走。加载已经结束(既不 `current` 也不 `settling`)，或登记时抛错，交给 `release` 当场释放。`par` 的分支里同样处理；试运行算 `needs-world`。
- **适配层**(`runtime/cordis.js` 的 `nativeFreer`)。异步获取改用 `acquire`，提交与释放分别是机器的 `commit` 和 `discard`。`pending` 集合和 `apply` 开头的补偿释放都去掉了。等的时候资源自己结束的照旧：当场释放，以外部失败结束这次加载。外部读取(`ext`)仍是 task，它不占资源。
- **版本表。** `.8` 支持，`.7` 改成不支持。

**检查。** fork 里 `packages/core/tests/rewind.spec.ts` 新加三项：重启时落地的获取被提交，卸载按后进先出撤掉；等的时候 fiber 被处置；`settling` 只在收尾时为真。`packages/freer/tests/index.spec.ts` 新加五项：`acquire` 的值与撤销次序、重启时与处置时落地的获取、`par` 分支里的获取、试运行。`test/crash.mjs` 34.8 那一项仍要求每个资源只占一份、卸载后都放了，另外要求释放次序处处后进先出：每次撤销都是先放 2 再放 1。34.8 的补偿是先 1 后 2，过不了这一条。dsh 线的生成器、fork 线的生成器与 freer 程序都过。

**形式化**(`errors/theories/Settling.v`、`Compensation.v`)。收尾态的运行时 = 资源账本 + 在途集合 + 停住集合：在途的获取落地时目标已转向，fiber 进停住集合，此后只能 divert 或 restart。证了：每一步都是 `AsyncAcquire.v` 运行时的一步，所以擦掉之后是核心执行(`sstep_project`、`srun_erase`)；停住的 fiber 程序、撤销栈与视图都不变，也就是目标转向之后只落地在途的那一步(`halted_frozen`)；在途的总能落下，停住的总能离开，什么都走不了时两者都空、核心 quiet(`squiet_settled`)；没有 fiber 装着时，入账的获取各计一次(`settling_exact`)。对照的一面是 fork.7 适配层的补偿：获取先交回程序，提交前加载被放弃，就记作孤儿，等同一个 fiber 下一次开始加载时释放。它的核心部分仍是核心执行(`crun_erase`)，可孤儿从没进过日志。`Example.orphan_outlives` 给出一条具体执行：提供者与依赖者两个组件，依赖者的获取交回之后、提交之前被处置。结束时两个 fiber 都已移除，日志为空，获取仍被占着，而核心不会再开始一个不在的 fiber。JS 里重现了(`test/settle.mjs`)：依赖者的异步获取回来以后，隔 k 个微任务处置它，k 从 0 扫到 16(36 节起扫到 60,并加了两步获取)。fork `82c36b2`(核心 `4.0.0-rc.16+fork.7`)加上换成收尾态之前的适配层(cordis-rocq `6d08023`)，生成器插件与 freer 程序都在 k = 0、1 时漏一份，等 2 秒仍占着。适配层在获取回来时查 `fiber.isLive`，处置落在那之后、包的运行循环查 `alive()` 之前，就是这两个位置。fork `8a9bd23`(`.8`)加上 `2aa7b05` 起的适配层，k 取 0 到 16 都不漏；dsh 带的 4.2.1 与上游 rc.16 走 `makeApply`，也不漏。`check.sh` 在每份 Cordis 上都跑它。

## 36. 确定性调度器穷举交错(2026-12-25)

34.8 与 35 的漏洞都落在异步获取“回来”与“提交”之间的几个微任务里，两次都是碰巧撞上的。JS 里 promise 链的次序是确定的，不确定性只来自外面：异步获取什么时候回来，宿主什么时候处置、重启、换提供者。把这两样交给一个调度器，交错就能穷举。`test/explore.mjs` 就是这个调度器。

### 36.1 调度器

- **闸门。** 场景里每个异步获取都是一道闸门，调度器放行它才回来。
- **宿主操作。** 处置依赖者(`disposeD`)、重启它(`restartD`)、处置提供者(`disposeP`)、换一个提供者(`replugP`)。一条调度最多用 `OPS` 个。
- **决定。** 一条调度是决定的序列(JSON)：放行一道闸门；发出一个操作；放行闸门之后隔 k 个微任务发操作；发操作之后隔 k 个微任务放行闸门。k 取 0 到 K。
- **搜索。** 无状态的深度优先：每个节点都从头重放它的调度。`ONLY` 重放一条调度，`SAMPLE` 改为按种子随机抽样。
- **场景。** `single`：不依赖什么，一个获取。`pair`：依赖提供者的键，依次两个获取。`par-freer`(只在 fork 线)：freer 程序，`par` 的两个分支各一个获取，之后再一个。
- **每个节点检查。** 同一个 fiber 的资源后进先出地释放，不重复释放，不释放没获取过的；没有未处理的 rejection。没有闸门在等(平静)时，结果只取决于用了哪些操作：依赖者在、提供者在(或不依赖)就 ACTIVE 且每个资源恰好占一份，否则不 ACTIVE、什么也不占。这是演算的合流：平静状态由组件表决定。平静时全部处置，什么也不占。抽样把同一条调度重放两次，轨迹必须相同。

输出每行一个 JSON(`violation`、`window`、`summary`)。summary 带核心的版本与来源提交、搜索方式、节点数、平静状态数、结果种数及其摘要、违例数、是否截断。有违例或截断时退出码为 1。`check.sh` 在每份 Cordis 上跑 `OPS=1`。

### 36.2 窗口

K 要覆盖“窗口”：放行一道闸门或发出一个操作之后，别的微任务还在跑的那几步。注入点再往后，看到的都是同一个状态。

窗口用 `v8.promiseHooks.onBefore` 量。调度器自己的微任务链上派生的 promise 记下来，别的 promise 反应任务都算外来的。放行之后，调度器沿一条纯 `then` 链一步一个微任务往前走，每一步记下外来任务的累计数。微任务队列先进先出：某一步之前一个外来任务也没跑，队列里就只剩调度器自己了。窗口是最后一次有外来任务的那一步(`settleDepth`)。每步都 `await` 是不行的：`await` 自己的续延也会算成外来的，量出来一直不停。

K 默认自动取：先用 K = 0 把同样的场景走一遍，每个节点上量窗口，取最大值 d，再用 K = d + 1 正式搜索。窗口随核心、场景与 `OPS` 变：fork.8 加上修过的适配层，`OPS=1` 时 `single`、`pair`、`par-freer` 分别是 43、120、140，`OPS=2` 的 `par-freer` 是 168。

**去掉的两样。** 起初用快照量窗口：每一步比较一份可观察状态的快照，快照不变就算停下。这样量出的窗口太小，`pair` 量成 45，真实是 148。状态停在快照看不见的地方(在途的 promise)时，快照不变，系统其实还在走。按快照指纹合并 k 的约简也不可靠：修复之前的 `par-freer` 在 k = 4 漏，完整搜索找到 100 个违例，约简后一个也没找到。两样都删了。所以这以前用快照窗口跑的结果(dsh `pair` K = 21、上游 rc.16 K = 23、fork.8 K = 46)只覆盖了窗口的一部分，不再引用。

### 36.3 找到的缺口：发出与落地之间

35 节之后，fork 线的适配层把异步获取拆成两条指令：一个 effect 调 `mod.acquire` 发出获取，交回 `PENDING` 标记；下一条 `acquire` 指令等它落地，再提交。freer 包在两条指令之间查 `alive()`。加载恰好在这时被放弃，`acquire` 就不会开始，发出的获取没人认领：它回来以后谁也不释放，或者被下一次加载拿去，释放次序不再后进先出。

调度器在 `pair` 上 k = 2 时找到它(15 个违例：平静状态不对、全部处置后仍占着、重启时释放次序错)，在 `par-freer` 上 k = 4 时找到 100 个。`settle.mjs` 原先只有一步获取，补成两步，处置推迟到 0 到 60 个微任务：修复之前生成器两步的情形在 k = 2 漏。

**修法**(cordis-rocq `5ab48a3`，`runtime/cordis.js` 的 `effectOf`)。发出获取的 effect 登记一个撤销项：如果 `acquire` 没有认领这次获取，就等它落地，再释放。撤销项在撤销栈里发出它的那个 effect 的位置上，核心等撤销交回的 promise，所以次序仍是后进先出。`acquire` 开始时先认领；已被撤销项认领的，说明这次加载已被放弃，`acquire` 以操作失败结束。

**形式化**(`errors/theories/Settling.v`)。`pending_loading`：在途的 fiber 总在 Loading。`pending_waits`：保持在途的一步，要么核心不动，要么是别的 fiber 的一步。所以在 `Settling.v` 的运行时里，发出与落地仍是程序的同一步。`Split` 一节去掉这个等待：发出以后 fiber 可以照常 divert、卸载、移除，落地时 fiber 已经不在 Loading，获取就记进 `lost`。`Table.lost_outlives` 是一条具体执行：提供者与依赖者两个组件，依赖者发出获取以后被处置。结束时没有 fiber，日志为空，`lost = [2]`。上面的修法让撤销等落地，就是把 `swaits` 补回来；这一点是论证，没有证明。

### 36.4 结果

窗口与 K 由调度器自动量出。“穷举”指在 K 以内、`OPS` 个操作以内的全部调度，没有截断。

35、36 节的量是在本地的中间提交上跑的，推送前按语义合并过；下面写的是公开历史里含同一改动的提交：`6d08023`(fork.7 的补偿)、`2aa7b05`(35 节的收尾，修复 36.3 之前)、`5ab48a3`(36.3 的修复、调度器与 `Settling.v` 的 `Split`)。合并时同一提交里还有别的改动，所以表里的数是当时的记录，不保证在这些提交上逐个重现；现在的数见 34.6。

**`OPS=1`**(适配层与调度器是后来提交为 cordis-rocq `5ab48a3` 的内容；fork 核心是 `.8`，跑在 `178bd46`，它在 `8a9bd23` 之后只改了测试)：

| 核心 + 适配层 | `single` | `pair` | `par-freer` |
|---|---|---|---|
| fork `.8` + 修过的适配层 | K = 44，280 个节点，0 违例 | K = 121，2949 个节点，0 违例 | K = 141，18832 个节点，0 违例 |
| fork `.8` + 修复之前的适配层(`2aa7b05`) | 0 违例 | k = 2 处 15 个违例 | k = 4 处 100 个违例 |
| fork `82c36b2`(`.7`) + 补偿的适配层(`6d08023`) | k = 0 处有违例 | k = 0 处漏，释放次序也错 | k = 0 处漏，释放次序也错 |

**`OPS=2`**(cordis-rocq `5ab48a3`，fork `178bd46`，核心是 `.8`；dsh 是 deepseek-harness `9e7a095` 带的 `@deepseek-ai/cordis@4.2.1`，上游 rc.16 是 `8dece7f`)：

| 核心 | 场景 | 方式 | 窗口 / K | 节点 | 平静结果 | 违例 | 用时 |
|---|---|---|---|---|---|---|---|
| fork `.8` | `single` | 穷举 | 43 / 44 | 8933 | 12 | 0 | 8 s |
| fork `.8` | `pair` | 穷举 | 148 / 149 | 1642551 | 95 | 0 | 39 min |
| fork `.8` | `par-freer` | 抽样 20000 条(种子 1) | 168 / 169 | 76496 | 136 | 0 | 2 min |
| dsh 4.2.1 | `single` | 穷举 | 17 / 18 | 1807 | 12 | 0 | 1 s |
| dsh 4.2.1 | `pair` | 穷举 | 96 / 97 | 565026 | 95 | 0 | 12 min |
| 上游 rc.16 | `single` | 穷举 | 22 / 23 | 2758 | 12 | 0 | 2 s |
| 上游 rc.16 | `pair` | 穷举 | 101 / 102 | 786701 | 95 | 0 | 14 min |

节点数随 K 大约平方增长(fork `.8` 的 `pair`，K = 1、2、4、8 时是 713、1236、2702、7314)。`par-freer` 的 `OPS=2` 照此估计要上千万个节点，只抽样。

**两代核心的平静结果不一样。** `pair` 三份核心都是 95 种平静结果(轨迹)，fork `.8` 与上游 rc.16 的完全相同，dsh 4.2.1 的不同(`DUMP=1` 打出每种结果对照)。最小的例子：依赖者的获取 A 在途时处置提供者，A 回来以后，dsh 4.2.1 的依赖者停下，不再要 B；rc.16 一代(上游与 fork)的依赖者接着要 B，B 回来以后再按后进先出把 B、A 都放掉。原因在 rc.16 一代的核心：加载进行中 `_advance` 直接返回(fork `178bd46` 的 `packages/core/src/fiber.ts:983`，`if (this._inertia && !this._interrupt) return`)，依赖没了不改 epoch，所以 `load.current`(同文件 866 行)仍是真，加载不算被放弃，程序走完才卸载。重启与处置改 epoch，才进 35 节的收尾。两种都在演算的 `may_step` 之内(目标转向之后，非 `PDone` 的步都可以落地)，平静状态相同，释放都是后进先出。

### 36.5 没做

- 场景只有微任务。资源用宏任务(定时器、I/O)回来的情形，窗口要另量。
- 场景小：最多三个获取、两个操作，没有外部读取(`ext`、`observe`)与世界变化。
- 无状态搜索没有偏序约简，`OPS=2` 的 `par-freer` 没有穷举。按快照合并的约简不可靠(36.2)，可靠的约简要先证它保持上面的检查。
- 撤销项等落地就是 `swaits`(36.3)，这一点没有形式化。

## 37. 基于 fork 的 dsh(2026-12-26)

33.8 原先的计划是改 dsh 宿主那一层,让它走 fork 的接口。实际做法换成了兼容包:在 fork 的核心上补出 4.2 那一面,替换 dsh 的 `@deepseek-ai/cordis`,dsh 不改源码。差多少由 dsh 自己的插件与真实场景量出来。

### 37.1 兼容包

在 deepseek-harness 的本地分支 `fork-core` 上(基于 `9e7a095`,即 0.3.0-rc.4;推到私有仓库 alpha-beta-eta/deepseek-harness,`main` 是 `fork-core`,`upstream` 是它基于的上游提交),放在 `vendor/cordis/fork/`(`ee53793`;测试脚本在 `49f1c32`)。推送前按语义合成了这两个提交,37.5 按轮次说的是合并前的中间状态。

- **补的那一面**:Fiber 的数字 `state`(dsh 有几处手写了 4.2 的数,如 `dsh-app-boot` 的 `FIBER_ACTIVE = 2`)、`uid`、`rawConfig`、`effectiveConfig`、`resolveConfig`、`await()`;`ctx.events/registry/reflect/logger/baseUrl`;4.2 才有的 `internal/plugin`、`internal/update`、`internal/status`、`internal/config`、`internal/commit`。
- **打包**:esbuild 把兼容层、fork 核心与 fork 的 `@cordisjs/freer`(源码)打成一个 `lib/index.js`。freer 导出为 `freer`,和核心是同一个实例。
- **版本号**:现在是 `4.2.1+fork.14`(21.6;核心是 `+fork.13`,兼容层同 `.11`;核心或兼容层改了就加一),37.7 用的是 `4.2.1+fork.11`,37.6 用的是 `4.2.1+fork.10`,37.3 的对照用的是 `4.2.1+fork.9`。dsh 依赖的 `~4.2.1` 照样满足,版本表据此把它和 4.2.1 分开。
- **fork 为此改的**(fork `e2c953b`,核心 `4.0.0-rc.16+fork.9`):
  - 加了一个 fiber 选项 `resolve(config)`:每次加载开头、服务提交以后,由校验过的配置算出这次执行收到的配置,可以读服务。4.2 在加载开头解析配置,dsh 的 loader 的 `!!js` 配置会读服务(webserver 读 `webStartup`);fork 的校验在创建或更新时就做,与依赖无关。兼容包把 `internal/config` 的瀑布放在这里。
  - 核心内部改读 `_state`,不读公开的 `state`。
  - `.10` 又改了两处:核心不靠 fiber 公开的 `then`,卸载少等一个微任务(37.6)。
- **起不来的地方**:一路是缺接口(`resolveConfig`、`reflect.props`、`events.dispatch`、`ctx.mixin`、`logger` 的 setter)和三处语义差别,都已补上。三处语义差别是:
  - 根被处置时撤掉了兼容层装的访问器;
  - loader 就地改 `fiber.inject`,fork 跟踪不到;
  - `await()` 返回可 then 的 fiber,被 async 函数当 promise 接住,而 fork 的 fiber 在 PENDING 时 reject。

### 37.2 EDSL 在兼容包上

- **身份**:版本表加了代际 `dsh-on-fork`(fork 一代的探针,另有 `rawConfig`、`_checkImpl`),fork 一代的探针要求没有 `rawConfig`。
- **内核**:走 fork 线。内核与 fork 的相同,只有状态名从 `snapshot.state` 读,因为兼容层的 `state` 是数。freer 程序用兼容包导出的 `freer`。
- **身份从哪里来**:真实宿主里插件由加载器 import,没有加载钩子,所以补了第三个来源 `hostCordis`(28.2)。补上之前,两个宿主上的 EDSL 改写都在导入时失败,上一轮对照里 edsl-* 场景是失败对失败。

### 37.3 对照

`checker/real` 的 13 个场景脚本(compare、context、diet、genui、imagegen、memory、onebot、ops、pet、qqbot、skills、view、wallpaper),每个都跑原插件和 EDSL 改写,在 npm 装的 dsh 0.3.0-rc.4(`@deepseek-ai/cordis@4.2.1`)与换上兼容包的同一份(`@deepseek-ai/cordis@4.2.1+fork.9`)上各跑一遍,共 26 个场景。

- **运行情况**:两边全部正常退出,宿主都起来了,EDSL 改写都装上了。驱动在 fork 上从快照读失败原因(`checker/` 封存,只加了这一处只读的回退),两边的失败原因一致。
- **行为差别只有一处:原插件 image-gen 的"占位撤掉、tools 重启后"。**
  - 4.2 上它一直停在 FAILED(`tool "edit_image" is already registered`),工具 0/6,路由 0 条。
  - fork 上恢复 ACTIVE,工具 6/6,路由 21 条,提示词的两段都在。
  - 这是 fork 的"失败按视图记录"(`errors/ViewFail.v`):依赖换了实现,失败就清除。EDSL 的改写在两边都恢复,因为适配层在通用线上自己实现了 ViewFail(29.2)。
- **其余差异都不是行为**,有四类:
  - 通用线的 EDSL 插件每个 fiber 下有一个同名的子 fiber,fork 线上没有这一层。
  - 内部字段 `_runner.epoch` 的形状:4.2 上是字符串(修订号加注入服务的 uid),fork 上是从 0 起、由 `_bump` 递增的数(fork `95c2dc2` 的 `fiber.ts`)。
  - `internal/get`、`internal/service` 等监听表:fork 转发这些事件,4.2 的 `_hooks` 里看不到;另外还有监听器的次序不同。
  - 随机的条目 id 与会话 id;edsl-memory 有一个定时器计数早一步从 5 降到 4,两边最后都是 4。
- **两边相同的已知问题**:原插件 context 与它的改写里 `heads`、`snapshot` 两个子插件失败(`Cannot read properties of undefined (reading 'bind')`),4.2 上一样,是插件与 dsh 0.3 不兼容。

### 37.4 没做

- dsh 自己的测试还有 7 个只在兼容包上失败,原因与不补的理由见 37.6。
- 兼容层碰 fork 的内部的地方:
  - `internal/plugin` 的监听器加了 inject 时,写 `fiber._inject` 再调 `setInject`。要换成 fork 的公开接口。
  - 根的 `_disposables` 清掉,内置的访问器才能跨过根的处置。
  - `internal/dispatch` 读事件表的 `_hooks` 判断有没有监听器,4.2 的 `events.dispatch` 调私有的 `_resolve`。
  - 往 fork 导出的 `symbols` 上加 `effect`。
  - 生成器作用的撤销函数经私有的 `_collect` 收进兼容层自己的列表。
  - 换掉私有的 `_waitChildren`(撤掉服务时等子 fiber)与 `_advanceInactive`(没有执行的 fiber 被处置时先撤销剩下的作用)。
  - 构建时替换核心的 `isDetached`(37.5;它从 `events.ts` 导出、标为 `@internal`,但 `events.ts` 与 `component.ts` 经本模块的绑定调用它,从外面换不掉)。这是唯一一处按源码改核心,原文对不上就让构建失败。
- 全局的 `internal/update` 登记了但不转发。loader 只用它写日志。
- `runtime/dsh-fork.js` 的宿主剖面还留着:`check.sh` 不起真实宿主,靠它在 fork 线上跑宿主改写的测试。
- `checker/real/run.sh` 每跑一个场景漏下一个 dsh 宿主进程(npx 起的 `node .bin/dsh web`,`kill_tree` 没杀到)。漏下的进程事后清掉了;`checker/` 封存,没有改。

### 37.5 dsh 自己的测试(2026-12-26)

`fork-core` 克隆到 WSL 自己的文件系统里装依赖,同一份源码树跑两遍 vitest:`@deepseek-ai/cordis` 一遍是 4.2.1 的源码,一遍是兼容包。脚本是 `vendor/cordis/fork/test.sh`(`49f1c32`)。有三处与 Cordis 无关的安排:

- plugin-market 的 `repository-cache.spec.ts` 起一个故意卡死的 git,在本机挂住整轮,两边都移开不跑。
- worker 限到 6 个。按 32 线程全开时,WSL 的虚拟机(24 GB)被拖垮重启。
- typert 生成 `ctx.remote` 的类型要靠类型分析,tsconfig 的路径指到兼容包时它拿不到类型。所以兼容包旁边放一份 `index.d.ts`,转出 4.2 源码的类型:兼容包对外承诺的就是 4.2 的接口。

**结果。** 测试 72189 个。下表各行用 vitest 默认的 5 秒超时,失败数里含超时,随同时在跑的东西变;不含超时的基线见 37.7 末尾(4.2.1 失败 17 个,都是环境)。

| | 失败 | 跳过 |
|---|---|---|
| 4.2.1 | 45 | 292 |
| 兼容包,第一轮 | 882(有测试文件整个没装上) | 292 |
| 兼容包,补上类型声明以后 | 280 | 292 |
| 兼容包,补上服务名与 `reflect.trace` | 255 | 292 |
| 兼容包,逐条查以后 | 158 | 292 |
| 兼容包,查过剩下的 62 个以后(`ee53793`) | 115 | 292 |

现在比 4.2.1 多出 70 个失败(4.2.1 的 45 个在兼容包上也失败)。逐条查以后多出 115 个(两边都失败的 43 个,只在 4.2.1 上失败的 2 个)。补上服务名以后多出 211 个(两边都失败的 44 个,只在 4.2.1 上失败的 1 个),其中 17 个在下面 4.2.1 的重跑里也失败,两次都只在兼容包上失败的是 194 个。补上类型声明以后多出 240 个,都在 107 个文件里;这 107 个文件两边各重跑过一遍:兼容包上稳定复现,少了 9 个、多了 1 个;4.2.1 上多失败 24 个、少 5 个,也是那 17 个的来处。

**由此补上的接口。** 前两项是补上服务名那一轮,其余是逐条查那一轮。

- **关联服务的名字。** 4.2 经 `ctx.remote.session` 读服务 `remote.session`,上游 rc.16 一代改成查 `remote:session`。dsh 按点号登记服务,所以 `remote.<命名空间>` 全读不到,客户端测试成片失败。兼容包把根上的服务表包一层:查 `a:b` 而表里没有、却有 `a.b` 时,给一个转去读写 `a.b` 的访问器。
- **`reflect.trace` 与 `reflect.bind`。** 4.2 公开,fork 里是私有的。authentication-token 的 20 个、remote-connection 的 12 个失败大都因此而起,这一轮的两项补上以后两处各剩 2 个。
- **`internal/dispatch`,以及两处报错的文字。**
  - 4.2 每次分发事件(`internal/*` 除外)先同步发一次 `internal/dispatch`(模式、事件名、参数、`this`),监听器抛出即否决这次分发。fork 没有这个事件。dsh(`9e7a095`)的 `packages/` 下有 15 个文件监听它(14 个是测试与测试的 fixture,源码只有 terminal-bash 一个):session-store 靠它在提交前校验 `session/event`,terminal-bash 靠它拦沙箱模式的切换。兼容包给 fork 的五种分发(emit、emitAsync、bail、bailAsync、cascade,对应 4.2 的 emit、parallel、bail、serial、waterfall)补上这一步。
  - 4.2 拒绝不是插件的值时说 `invalid plugin, ...`,fork 说 `invalid component, ...`。
  - 已处置的 fiber 上建作用,4.2 抛 `CordisError('INACTIVE_EFFECT')`("cannot create effect on inactive context"),fork 抛 `FiberError('NOT_LIVE')`("fiber is not live")。dsh 按 4.2 的类与文字认。
- **fiber 的失败进 logger。**4.2 把加载失败、作用清理失败、监听器返回的拒绝都写进那个 fiber 的 `ctx.logger.error`。fork 的核心不带 logger,这些失败经组件表的 `error` 事件交出,原本由单独的 logger 包接;兼容包没接,失败就丢了。这一处在真实宿主上也一样:37.3 的对照是在补上之前做的,那时 fiber 的失败不进日志。对照读的是 fiber 的状态与失败原因,不靠日志,结论不受影响。
- **手工发的 `internal/plugin`、`internal/status`,与 async 的 `restart`。**
  - 兼容包把这两个事件的监听器转登记到组件表的 `fiber`、`status` 事件上。4.2 里它们也是普通事件,dsh 的测试 `ctx.emit('internal/plugin', fiber)` 模拟 loader 的条目(client/modules 的 10 个失败都因此而起)。现在两处都登记,一起撤销。
  - 4.2 的 `fiber.restart()` 是 async,等重载做完,失败时拒绝;fork 的同步,只排一次重载。核心自己也调 `restart` 而不接返回值,所以交回的 promise 先挂一个空的 catch,免得留下没人接的拒绝。
- **作用的诊断标签。**4.2 在每个作用的撤销函数上挂 `dispose[symbols.effect] = { label, children }`,agent-loop 的测试按标签在 `fiber._disposables` 里找到某个作用直接撤销。fork 的诊断信息在 fiber 私有的表里,`symbols` 也没有 `effect`。
- 试过但撤掉的一项:4.2 在 UNLOADING 的 fiber 上也不许建作用。补上以后没有修好任何测试,也没有弄坏什么,按只补有测试证明需要的,撤掉了。

**fiber 是不是 thenable。** 这一轮没有解决,37.6 解决了。

- 4.2 的 fiber 不可 then,`await()` 交回 fiber 本身。fork 的 fiber 可 then,交回组件实例,PENDING 时拒绝;核心内部也按 `'then' in result` 等子 fiber 收尾,例如作用返回一个子 fiber 时。
- 兼容包的 `await()` 交回一个去掉 `then` 的代理,代价是对象身份与 fiber 不同。
- 另外两种做法各弄坏更多:
  - 在原型上删掉 `then`:核心等子 fiber 时不再等,新坏的测试比修好的多。
  - 只在兑现的那一刻让 `then` 读作 `undefined`:async 函数把 fiber 再交出去一次,就又顺着 fork 的 `then` 解析成组件实例,同样新坏的比修好的多。
- 只差身份的有 18 个。量法是在 WSL 的副本里临时删掉 `then`、让 `await()` 交回 fiber 本身,在 90 个文件上跑一遍(同时弄坏了别的),看哪些转为通过:
  - settings 的 `omitsGeneratedPage` 按身份比较,11 个包各一个;
  - 另有 2 个把 fiber 交给 `toHaveBeenCalledWith` 比较,比较时遍历上下文的代理,报 `cannot get property "$$typeof" without inject`;
  - schedule 4 个按 `fiber.parent.fiber === test.fiber` 找子 fiber;
  - session-title 1 个。
- 要干净解决,得让 fork 核心提供一个不可 then 的 fiber,兼容层里补不好。

**查剩下的 62 个。** 逐条查以后多出的 115 个里,除了 `scripts/` 的 22 个、起 git 的 13 个、只差身份的 18 个,还有 62 个。这一轮在这 62 个所在的文件上一项一项加着量,过了 45 个(全量从 115 个降到 70 个)。每一处语义差别都用探针在两边的核心上跑过。

- **生成器作用按 4.2 的规矩撤销。**
  - 4.2 撤销一个作用时,它 yield 的撤销函数倒着一个接一个跑,任何一步失败(同步抛出或异步拒绝)后面的就不跑了。fork 照样跑完,再把失败合成 `SuppressedError`(上一轮查实的那一处)。
  - 兼容层改由自己收集生成器作用:交给 fork 的生成器先 yield 一个总的撤销函数,再把原生成器 yield 的撤销函数经 fork 的 `_collect` 收进自己的列表。yield 出不是函数的值时,和 4.2 一样抛 `TypeError('Invalid effect')`。
  - 异步生成器的第一段要在 fork 自己推动它的那一刻开始跑。晚几个微任务,subagent 的测试就成片失败:`registerTestAgent` 不等作用,接着就要用第一段登记的 agent。
- **fiber 的 `dispose` 保住身份,且不可 then。**fork 的 `fiber.dispose` 是一个作用的撤销函数,可 then(等 setup 落定,交出内部的 `settle`);4.2.1 的也可 then(兑现为内部的撤销函数,dsh `9e7a095` 的 `vendor/cordis/src/fiber.ts` 中 `wrapper.then`),所以下面的替身对 4.2 也是偏离。异步生成器 `yield fiber.dispose` 会先 await 它,收走的就成了 `settle`,原来的撤销函数留在外层的列表里。兼容层的代理交出这类函数时换成一个不可 then 的替身,每个函数一个,身份稳定,收集时再换回原函数。不换身份是必要的:插件把 `fiber.dispose` 交给外层作用收走,fork 按身份把它从原来的列表里移出来。
- **撤掉服务时不等提供者的子 fiber。** auto-review 整个文件 40 个测试因此挂住。fork 撤掉一个服务时,如果提供者正在卸载,要等它的子 fiber 都处置完(子 fiber 不 inject 也能读这个服务);4.2 只让出一次。测试夹具先 yield 各插件的 `dispose`,再 yield `ctx.provide('shell')`。按 4.2 的次序撤销时,provide 排在这些子 fiber 之前,等它们就是等排在自己后面的撤销,于是死锁。兼容层按 4.2 不等。
- **监听器一直收到事件,直到被撤销。** 弄坏了 cua 的 1 个(见本项末条)。
  - fork 的派发跳过 fiber 已离开 ACTIVE 的监听器(`isDetached`),4.2 的监听器要等它的作用撤销才停。
  - 会话的 jsonl 持久层经 `session/event` 监听器落盘。处置根 fiber 时,持久层在等依赖者卸载(已离开 ACTIVE),agent 中止时写下的 `turn/end`(`aborted`)写进了内存却没落盘,下次启动修复成 `interrupted`。session-auto-resume 的 2 个、agent-initiator、auto-review、claude-code-mods 各 1 个因此而起。
  - `isDetached` 虽从 fork 的 `events.ts` 导出(标为 `@internal`),核心内部经本模块的绑定调用它,兼容层从外面换不掉,所以构建时替换源码。
  - 弄坏的是 cua 的 1 个:一个作用同时登记 `agent/created` 监听器和最后撤销的 `closing = true`。fork 等依赖者卸载完才撤销这个作用,`closing` 置得晚,监听器照样跑,把工具登记上了。
- **PENDING、FAILED 的 fiber 上建作用。** 也免掉了 client/modules 的一个回归。
  - 4.2 只在已处置或 UNLOADING 时不许建作用,fork 只许活的 fiber 建。dsh 在 `internal/plugin` 监听器里给刚建的 fiber 挂清理;client/modules 给加载失败的条目重试时,经 `internal/config` 建作用。
  - 放行以后,fork 的核心照样收下它们,重载、加载失败时撤销的时机与 4.2 一致。
  - 只有一处不同:没有执行的 fiber 被处置时,fork 直接落到 DISPOSED,不碰这些作用,它们就漏了。兼容层照 fork 的 `_unload` 的样子先进 UNLOADING,按 4.2 的规矩倒着撤销,撤完再走核心原来的流程。
- **零碎的接口。**
  - `update` 等重载做完,失败时拒绝;配置不合法时立刻拒绝,保留原来的执行。
  - `fiber.state` 可写(translator 的测试给它赋值)。
  - 处置时发的 `internal/plugin` 里,`registry.has(plugin)` 仍为真(loader 据此判断插件是不是自己处置了自己)。
  - `runtime.fibers.length`。
  - 创建时 `internal/plugin` 的监听器抛出,`ctx.plugin` 处置这个 fiber,抛 `AggregateError`;处置时的,逐个写进 logger。
  - fiber 的失败改从 `_reportError` 送进 logger。原来经根上 `error` 事件的监听器送,根被处置时监听器先失效,清理失败就丢了。
  - vitest 的模块替身读 `.optional` 会抛,包一层读不到就是 `undefined`。
- 试过但不是原因的一处:fork 的 `_unload` 开头多等一个微任务。去掉它反而有测试挂住,已还原。

**剩下的 70 个。** 37.6 减到 7 个;下面是这一轮结束时的归类。

- 14 个在 `scripts/` 下:dsh 写的 Cordis 核心与 loader 的约定测试(上一轮 22 个)。这是两代核心的语义不同。
- 21 个是 client-ui-forge 与 worktree 起 git 的测试,全量下超时。把这两个目录单独拿出来跑,兼容包失败 53 个,4.2.1 失败 165 个:是本机环境的问题,与 Cordis 无关。
- 17 个只差 fiber 的身份(上一轮 18 个),见上。
- 1 个是 cua,见上面监听器一项。
- 17 个是原先 62 个里还没过的:
  - 查实的两处语义差别:
    - 异步 setup 失败以后再调撤销函数,4.2 先回滚,再以 setup 的错误拒绝;fork 在失败时自己回滚一次,之后的调用交回已经兑现的 promise(session-projection 1 个)。要模仿得换掉撤销函数的身份,或者多写一条日志,没有补。
    - 子 fiber 的 `internal/plugin` 里开始处置父 fiber,4.2 不再加载子 fiber,fork 照样加载一次(tool-cordis 1 个)。
  - inspector 5 个:读 Cordis 的树与快照,比较 Fiber、Context 的类名与身份,碰上兼容层的代理。比较失败以后,vitest 打印差异时又读到上下文的代理,报 `cannot get property "asymmetricMatch" without inject`,真正的失败被盖住了。
  - tool-goal 1 个:Loader 卸下条目以后,经服务登记的 session projection 还在。牵涉服务调用时追踪调用者的 ctx,没有追完。
  - 没有查的 9 个:user-patches 的 `!!js`、remote-connection 的 410、ui-plugin-manager 2 个、contract-regressions、office、im、mcp-manager 的流在处置时没有结束、terminal 的 spawn 回滚。

### 37.6 收尾:去掉 `then`,剩下 7 个(2026-12-26)

核心 `4.0.0-rc.16+fork.10`(fork `8664587`),兼容包 `4.2.1+fork.10`(`3561a75`)。`.9` 的兼容包在版本表里改为拒绝,原因是下面标"真问题"的两处。

**核心改的两处。**

- **核心不再靠 fiber 公开的 `then`。** 只有根 fiber 的 `dispose` 还在 `await this`,改成等 `settle()`。这样宿主可以把 `then` 去掉。兼容包就从原型上删掉它,`await()` 交回 fiber 本身,37.5 里的代理与替身都不要了,只差身份的失败随之消失。37.5 说在原型上删掉 `then` 新坏的比修好的多,是因为那时核心还靠它。
- **卸载少等一个微任务。** `_unload` 开头的那次等待只在两种情形保留:这个 fiber 有正在同步执行的 setup(它的撤销函数还没登记),或者有 abort 信号要发。别的时候撤销函数早一步开始,与处置赛跑的工作看到的次序同 4.2。
  - 这一处先做错过一次。`serial` 的组件(freer 程序)没有效应可撤时,`_unload` 里一次等待都不剩,同步走完并开始了新的加载,外层随后又把状态写回 UNLOADING。等它安定的一方就在已经完成的卸载上空转,进程占满 CPU。
  - fork 自己的测试没有查出来(当时记为 853 个,但那次的跑法没有排除 `.worktrees/upstream`,把上游 `8dece7f` 的 349 个核心测试也算了进去;排除后,fork 七个包在 `95c2dc2` 上共 504 个,全过),是 `freer-diff` 的种子 1 第 72 例查出来的。现在保证至少让出一次,核心加了一项测试,改之前确实失败。改后种子 1–5(2、4 用 scoped 键模式)各 300 例全部一致。

**兼容层补的。** 前两项是真问题:在真实的 dsh 里也会出错,不只是测试失败。

- **就地改过的 volatile 配置在依赖换过以后退回旧值。** loader 就地提交以后只写 `rawConfig`;fork 的加载用的是校验过的那一份。现在两处一起换。
- **换隔离域时按旧域的服务重载。** loader 换了条目的隔离域以后调 `_checkImpl`,原来是空的;现在重新取一遍服务。
- 插件自己 yield 或返回的撤销函数逐个登记在 fiber 上,各自开始;fork 收成一个节点,一个等一个。freer 程序不改。
- 加载开头的那个微任务里依赖没了,或者父 fiber 已在卸载,就不执行插件(37.5 的 tool-cordis 一项)。
- 一个作用的 setup 里登记的别的作用不归它所有,除非被 yield。freer 程序不改。
- `update`:配置非法时同步抛出;被后来的更新顶掉的、处置时还没收下的,照常兑现;`effectiveConfig` 只在更新做完、期间没有重载也没有别的更新时才换。
- `ctx.plugin` 交回的包装改成 4.2 的形状(`Object.create(fiber, { then })`),inspector 按这个形状认它;补了 `ValidationError.formatPath`。

**结果。** 相对 4.2.1 多出的失败从 70 个减到 7 个。这个数不是直接从一次全量得来的:

- 全量重跑时机器上同时在跑别的检查,72189 个里失败 135 个、跳过 292 个,比 4.2.1 的 45 个多 90 个。
- 其中 83 个在 client-ui-forge、worktree、exec-host-ssh、sqlite 的 cold、doc-typecheck 里。这几处单独拿出来两边各跑一遍(2234 个,超时放宽到 60 秒):4.2.1 失败 2 个,兼容包失败 1 个,没有只在兼容包上失败的。所以这 83 个是负载下的超时。
- 全量与这一遍跑在修好上面的死循环之前。那处修改只影响 `serial` 且没有效应的组件,dsh 里没有这样的组件;修好以后重跑了真实宿主的 26 个场景,以及按路径筛出的 58 个文件(840 个测试,含上面那 83 个之外仍只在兼容包上失败的 5 个文件),失败 7 个,即下表;没有重跑全量。

**剩下的 7 个。** 都看过原因,不再补。

| 测试 | 原因 |
|---|---|
| app-boot 的 user-patches | 测试钉住"依赖恢复以后仍是 FAILED"。fork 按视图清除失败,是有意的差别,与 37.3 的 image-gen 同一条 |
| `scripts/cordis-core-lifecycle` 3 个 | 更新的监听器悬着时 restart、dispose、再 update,4.2 不等它,fork 的 UPDATING 不可打断 |
| session-projection 的 compatibility | 异步 setup 失败以后再调撤销函数,4.2 以 setup 的错误拒绝,fork 交回已兑现的 promise(37.5) |
| mcp-manager 的流 | reconcile 的通知与 watch 差几个微任务,是先后的竞赛,不是语义差别 |
| `scripts/migrate-sessions-to-v4` | 测试直接 import `vendor/cordis/src`,与兼容包混成两份 Cordis。是换包的办法造成的 |

**真实宿主复跑。** 37.3 的 26 个场景在 `.10` 上重跑,13 个脚本全部正常退出,原插件的结论不变。与 `.9` 那一轮相比,除了监听器的次序和随机的 id,还有两处不同:

- EDSL 的 onebot 改写换成反向模式而缺 accessToken 时,`entry.update` 现在拒绝。这是 4.2 的规矩(重载失败,更新就拒绝);`.9` 那一轮跑在补上它之前。fork 线上少一层子 fiber,失败直接在条目上,所以看得见。
- EDSL 的 ops 改写多显示一个 `internal/status` 监听器,没有追究。

### 37.7 兼容包进 `check.sh`,`4.2.1+fork.11`(2026-12-27)

37.4 以前兼容包只在真实宿主上对照,`check.sh` 不碰它。现在 `check.sh` 在 fork 那一段之后加了一段:

- **先核对试验台**:用 deepseek-harness 分支 `fork-core` 的 `build.mjs` 在试验台 `dsh-host-fork` 里那份包的旁边重新构建一份,去掉 source map 那一行以后与装着的逐字比较,再核对版本号等于 `compat.json` 的。`build.mjs` 要求 fork 检出的就是 `compat.json` 的 `coreCommit`,所以比得上就说明装着的是锚定的核心加上当前的兼容层。
- **再跑同一组适配层测试**:`versions.mjs`,以及 29、33 节在上游 rc.16 与 fork 上跑的那一组(`cordis.mjs` 到 `freer.mjs`、`tutorial/cordis.mjs`、`explore.mjs`、两遍 `freer-diff.mjs`)。`test/gen.mjs` 加了这一代的写法:走 fork 线,状态名按 4.2 的数读,失败原因与是否处置照 fork 读,条目配置的提交照 4.2(`internal/commit`),根上不另补 `runtime/dsh-fork.js` 的剖面。

第一次跑在 `4.2.1+fork.10` 上,两处不过:

- `patient.mjs` 按代际名是否以 `fork` 开头判断 fork 线,兼容包的 `dsh-on-fork` 被当成通用线。是测试的错,改成按代际列出。
- `explore.mjs` 的 `par-freer` 有 24 处违例,在 fork 的核心上是 0。最小的一例不用任何宿主操作:`par` 的两个分支各获取一次(A1、B1),第三个获取还在等时处置,先放 A1 再放 B1,不是后进先出。

逐个关掉兼容层的覆盖分别构建,定位到 `effect`:它把每个作用的 setup 包进 `inOrder`(生成器作用按 4.2 的规矩撤销,README 偏离第 5 条),freer 程序提交的作用也包了进去。兼容层的注释与 README 都说 freer 程序是 fork 自己的写法、不改,这里漏了。修法是 `runtime.resume` 的 fiber(只有 freer 程序有)直接走核心的 `effect`。dsh 自己不写 freer 程序,所以 dsh 的测试与真实宿主上的原插件都碰不到这条路径。

兼容层变了,版本号加一成 `4.2.1+fork.11`(deepseek-harness 分支 `fork-core` 的 `1909126`),核心仍是 `cordis@4.0.0-rc.16+fork.10`;版本表里 `+fork.10` 改为不支持,写明原因。在 `.11` 上这一组全过,`explore` 三个场景的节点数与 fork 的核心相同(274、2925、18700),0 处违例。

**真实宿主复跑。** 试验台换成 `.11` 以后,37.3 的 13 个脚本、26 个场景重跑(`DSH_HOST=dsh-host-fork ALLOW_RISK=1`),全部正常退出。驱动的输出(`checker/real/show.mjs`)与 `.10` 那一轮逐行相同,只有两个 memory 场景差在随机的 8 位条目 id 上。fork 线上 EDSL 插件交给 freer 跑,改写的 13 个场景都走过这次改的路径,结论不变。

**dsh 自己的测试在 `.11` 上复跑(2026-12-27)。** deepseek-harness `fccfc3f`(兼容包 `4.2.1+fork.11`,核心 fork `95c2dc2`),
WSL(以 root 运行)、node v24.24.0。

- 照 `test.sh` 的默认设置(vitest 每个测试 5 秒超时、6 个 worker):测试 72189 个,4.2.1 失败 82、兼容包失败 100,跳过都是 292。
  4.2.1 的 82 个里 64 个是 5 秒超时(报错只有 `STACK_TRACE_ERROR`,耗时都在 5 秒以上),集中在 client-ui-forge、worktree、
  exec-host-ssh 这些要起 git、ssh、宿主的慢测试上。超时多少看同时在跑什么:37.6 记的 4.2.1 失败 45 个、兼容包 135 个
  (后者是两半同时跑的),和这里的 82、100 都含超时,彼此不可比。
- 两边都加 `--testTimeout=60000` 再完整跑一遍(`sh vendor/cordis/fork/test.sh base --testTimeout=60000`,`fork` 同):
  4.2.1 失败 17、兼容包失败 25,跳过都是 292;4.2.1 的 17 个兼容包上也都失败。这 17 个与 Cordis 无关,是环境:root 绕过了
  "没有权限就报错"的几个测试(out-of-process、agent-instructions、storage-sqlite、cordis-include-journal 等),没有桌面会话
  (GIO、文件管理器、open-in-app),真实的 Claude Code SDK(subagent-claude-code 3 个),沙箱(exec-host 3 个、bash-sandbox)。
- 只在兼容包上失败的 8 个:37.6 的 7 个,加上 session-persistence-sqlite 的 `cold.spec.ts` 一个计数断言。它在 5 秒超时那一轮
  只在 4.2.1 上失败(期望 34 得 22),60 秒这一轮只在兼容包上失败;12-27 在 4.2.1 上单独跑 4 次都过。失败随轮次换边,看来是全量负载下的时序,与 Cordis 无关。所以只在兼容包上稳定失败的仍是那 7 个。

以后量这个差距用 60 秒超时:`test.sh` 随后改成默认 `--testTimeout=60000`(`DSH_TEST_TIMEOUT` 可改);4.2.1 上的 17 个是这台 WSL(root)上的基线。

## 38. dsh 0.4 带的 Cordis 4.3.0(2026-12-29)

dsh 0.4.0-rc.1(标签 `dsh-v0.4.0-rc.1`,`a27af8b`)带的是 `@deepseek-ai/cordis@4.3.0`。版本表加上它,代际 `dsh-4.3`,走通用线。4.2.1(dsh `9e7a095`,0.3.0-rc.4)照样支持,`check.sh` 默认测的仍是它。

### 38.1 与 4.2.1 差在哪

比的是 `9e7a095` 与 `a27af8b` 的 `vendor/cordis/src`:

| 改动 | 对适配层 |
|---|---|
| fiber 多了 `signal`(开始卸载时中止)与 `task()`(卸载等在途的 task 落定,再撤效应) | 不用它们。没有用过的 fiber,`_unload` 的步骤与 4.2.1 相同 |
| `ctx.on`、`ctx.once` 的选项不再接受布尔。运行时不报错:`ctx.on(e, f, true)` 不再排到前面 | 端口 `events` 一直交对象。载荷里直接写布尔的要改 |
| 服务名里的 `.` 一律规范成 `:`,`ctx.std` 是 `std:*` 服务的命名空间 | 键的服务名只有字母、数字、下划线,不受影响 |

适配层碰到的内部(`_disposables`、`_setEpoch`、`_error`、`_revision`、`_refresh`、`_effectiveConfig`、`_unload`)没有改,所以两代用同一个 `DSH_KERNEL`。代际仍然分开:4.2 一代的探针要求没有 `task`,4.3 一代要求有 `task` 与 `signal`,`package.json` 与源码不配时照样认得出来。

dsh 宿主一侧,`hosts/dsh.json` 里的端口在 0.4 都还在,登记的方法没有变,`runtime/dsh.js` 不用改。宿主包里 agent 的创建接口变了(`agentLoop.create` 去掉,改用 `agents.create`),EDSL 没有用它,只有真实宿主的测试驱动用,已改成两种都认(`checker/real/driver/index.mjs`)。

### 38.2 检查

- **适配层测试**:`check.sh` 那一组在 4.3.0 上全过;`explore`(`OPS=1`)0 处违反;打包测试装上 npm 的 4.3.0 也过。
- **difftest**(长度不超过 3):edsl 553、intersect 0、fn 656、gen 644 处分歧,数目与种类都与 4.2.1 相同。
- **改写的测试**(宿主服务是桩):17 个都过,宿主包取 dsh 0.4 的源码;其中 `onebot-rw` 是 freer 程序,通用线上只检查拒绝。
- **真实宿主**:34 个场景(原插件 15 个,EDSL 改写与示例 19 个)在 `dsh-host-03`(0.3.0-rc.4)与 `dsh-host-040`(0.4.0-rc.1)上各跑一遍,驱动记下的结果一致。差别只有随机的会话 id、时间,以及宿主自己的监听器名单(0.4 多了 `session-environment`、`session-search-sqlite` 等)。打好的包(`dsh/testwatch`)在 0.4 上与从仓库装的一致。插件声明的 dsh 版本不含 0.4,靠 `ALLOW_RISK=1` 装上。
- 原 dsh-ops 0.5.5 在两个宿主上都加载失败(`cannot get property "root" without inject`),改写都能加载。所以 ops 的两个原插件场景只说明两边失败得一样。

### 38.3 没做的

- 兼容包(第 37 节)仍以 dsh 0.3.0-rc.4 为准,没有跟到 0.4;fork 线上没有 0.4 的宿主。
- `task`、`signal` 没有进语言。载荷要等在途的异步工作,仍用现有的资源写法。
- 0.4 新增的宿主服务(`sessionSearch`、`forge:*` 等)没有加端口。
