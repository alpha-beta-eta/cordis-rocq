# 与扩展直接语义的对应(背景笔记)

2026-11-30。状态:背景,不提出新工作。对照对象:我们的 extended-direct-semantics 仓库,它把 Cartwright 与
Felleisen《Extensible Denotational Language Specifications》第 4 章的组合解释器移植到现代 Racket(根目录),
再按 Kiselyov《Having an Effect》改成局部处理器(`local/`),最后不用 mixin 重写一遍(`fixpoint/`)。

这篇笔记记下演算与那里的框架在哪些地方是同一个东西,好让几个设计选择有个出处。演算按自身的道理取舍,这里的
对应是事后的解释,不是设计依据。

## 1. 程序的形状

那里的计算(framework.rkt,原文图 3):

```
C = Val v | FX (k : V → C) action        值,或一条动作加上挂起的其余计算
handle (Val v) f    = f v
handle (FX k a) f   = FX (λx. handle (k x) f) a      即 bind
```

核心的 `Prog`(`theories/Calculus.v`)与 Async 的 `EProg`(`errors/theories/Async.v`)是同一个形状:

```
Prog  = PDone | PFail | POp k a (κ : Out → Prog) | PProvide k s P | PSpawn c P
EProg = ... | EExt e (κ : R → EProg)
```

`PDone`/`PFail` 是值(成功或失败),其余是带续体的请求。`PProvide`/`PSpawn` 的续体不取回答,相当于回答是 unit。
rt.js 的组件体是 generator:每次 `yield I.put(...)`、`yield I.ext(...)` 交出一个 `FX`,generator 的恢复就是 `k`。

## 2. 中央管理者与调度器

Cartwright–Felleisen 的语言里,所有动作都上交到程序顶层的 Admin,它维护资源 R,最后给出 `answer(值, 资源)`。
我们的 `step`(以及 rt.js 的 Manager)就是这个 Admin:它回答 `POp`,执行 `PProvide`/`PSpawn`,资源是整个状态
(贡献、提供者、fiber 的生命期)。

区别在于 Admin 只服务一个程序,`step` 同时服务许多 fiber,并且还要接受外来的编排输入(insert、dispose、
restart)。演算里大部分工作(合流、恢复、静态组装)都在讲这些外来输入,原框架里没有对应物。

## 3. `unfold` 是一个处理器

`Async.unfold ρ` 回答每个 `EExt`,把其余构造原样搬过去,拒绝的读取变成 `PFail`:

```
unfold ρ (EExt e κ) = match ρ e with Some r => unfold ρ (κ r) | None => PFail end
unfold ρ (EOp k a κ) = POp k a (fun o => unfold ρ (κ o))      其余同理
```

这就是 `local/state.rkt` 的 `handle-state` 的写法:认识的请求自己回答,不认识的原样上交(`forward`)。它是一个
深处理器,写成对程序的折叠。"抵达顶层仍未被回答的请求就是错误",在这里是 `None => PFail`;
`AsyncKind.v` 再从扩展程序上把这种失败与程序自己的 `EFail` 区分开(`external`/`program`/`operation`)。

处理器把效应消解掉之后,剩下的是一个核心程序。所以 Async 不是新演算:核心的每个定理对 `prog'` 原样成立,只需
把组件义务改写到扩展程序上(`ebounded_unfold`、`eadp_unfold`、`spawn_unfold`)。这是"用处理器给效应以语义"
最直接的回报。

## 4. 处理器装在哪里:世界在续体之外

`local/` 最要紧的观察是:同一个处理器装在 `handle-con` 外面(顶层存储,`resource-handler` 层)就不随续体回滚;
装在程序里面(`with-state`、`with-store`)就会回滚。这是单子变换器里 StateT 在 ContT 之下还是之上的区别。

我们的世界选的是"外面":

- 演算里 `world c` 对整次运行固定,`unfold` 在组件装进表之前就用它展开了整个组件体。
- 运行时按 (组件, 请求的规范序列化) 记住回答,拒绝也记住(rt.js 的 `ask`,适配层同)。restart 重跑组件体,
  再问同一个请求,得到的还是同一个回答。
- 重新读世界不是程序能做的事,是编排者的事:`forgetWorld` 之后 restart。演算里对应"用带新世界的组件替换它",
  也就是 dispose 再 insert(Async.v 文件头)。

为什么选外面:合流说的是"同样的输入,同样的结果",世界是输入之一。若世界随 restart 重新读,两次调度在 restart
的位置不同,读到的回答就可能不同,合流便无从谈起。

JS 的 generator 是一次性续体,restart 只能从头重跑组件体,不能重入一个中途捕获的续体。记忆正是在一次性续体上
实现"处理器在续体之外"的办法:重跑与重入给出同样的回答。

## 5. 名字:位置归属与 Fresh

`local/store.rkt` 的多存储一节有两个要点,键卫生(`keys/`)里都有对应:

| extended-direct-semantics | keys/ |
|---|---|
| 区域只回答对**自己的**位置的 `Der`/`Set`,别的上交 | 键 `(n, x)` 属于 fiber `n`,`PProvide x` 只写自己的键,别的 fiber 碰不到(keys/DESIGN.md 1.1) |
| 位置逃出区域后悬空,请求上交到顶层报 `dangling location` | 提供者不再 Active,键不可见,依赖它的视图为 ⊥(核心的 `visible`) |
| 区域不自己数位置,向最外层存储要 `Fresh`,否则回滚后旧位置与新位置别名 | 根的作用域 `[Rt (xinst c)]` 由编排者给出,`X-Insert` 拒绝已被占用的实例 id;作用域与调度无关,所以两次执行的键逐一对应(`ScopedDynamic.v`) |
| 变量 `x` 的意义是请求 `VarReq x`,由最近的闭包处理器回答 | `Local x` 沿父链找最近的私有提供者(词法作用域,与 Cordis 的 `locate` 一致:上游 8dece7f `reflect.ts:119-140`,dsh 9e7a095 `reflect.ts:158-175`),`Global x` 在导出名空间里选择 |

"全局唯一的名字本身是一种效应,由最外层的处理器提供",在我们这里就是:实例 id 由编排者提供,不由 fiber 自己生成。

注意 `keys/` 的 `fresh` 是另一回事:它说的是 fiber 存下的选择是否仍是当前的,不是名字的唯一性。

## 6. 片段的组合

原框架的语言片段是从语言到语言的函数(根目录用 mixin,`fixpoint/` 用生成器的不动点),测试检验两条性质:

1. **组合顺序无关**:5 个片段的 120 种排列给出同样的结果。
2. **稳定指称**(原文 3.5 节):小语言的程序在大语言里值不变。

我们的扩展目录(`errors/`、`keys/`、`theories/Ext/`、`theories/Services/`)也是片段,第 2 条已经有几个实例:

- Async、AsyncKind 等:"Nothing in the core imports this file",扩展程序展开后就是核心程序(第 3 节);
- `kstep_fresh`:选择未变时,扩展步就是核心步;
- rt.js 的 `keys:"core"` 模式与核心演算逐步对拍(difftest/README.md)。

第 1 条现在有一个实例(keys/DESIGN.md 第 7 节):键与外部读取两种次序组合给出同一张核心表(`ka_tables`)。键与可选
依赖、键与交集生命期没有"另一种次序"可比(可选依赖与交集生命期的组件表不带作用域),那里证的是第 2 条的一半:
键的程序在组合里步进不变(`kostep_conservative`、`kistep_conservative`)。可选依赖一侧已连成整段:没有可选依赖时,
组合与键对每个标签序列给出同样的结果(`korun_conservative_init`,2026-12-04);反过来,没有私有名时组合与可选扩展
在对应关系下走同样的步,例外与 `ScopedCons` 相同,另加子 fiber 的在场集合两边不一致时(`KeysOptionalCons.v`,2026-12-08);交集生命期一侧
在链接条件(父组件声明子组件与处理器用到的导出名)下同样连成整段(`kirun_conservative_init`)。

另一半照原框架的办法先做成了测试,不是定理(2026-12-03,difftest/README.md"小语言在组合里"):核心、键、可选依赖、
交集生命期四种小语言的程序,与它们所在的组合锁步走遍有界的全部交错,比较每一步两边是否都走、走完的状态是否一样。
结果:

- 键的程序在两个组合里与键一样走,没有分歧;单步的保守性在这些执行上连成了整段(现在是定理)。
- 核心程序在三个组合里的分歧相同,都是 `ScopedCons.v` 已列出的三处(重名提供、实例 id、过时的选择)。带处理器时只在反应子 fiber 继承不到的名字上分开(`own`)。
- 可选依赖的程序进组合后多两处差别,都在子 fiber 上:父 fiber 不声明的可选名读作缺席;继承来的选择过时就等父 fiber。
  它们来自键的原则(子 fiber 从不选择),不是组合带进来的。要把"可选依赖的程序在组合里不变"写成定理,前提要排除前者,
  并把后者列为允许的差别。

分歧是按原因认出来的,不是对着名单放过;种进去的三种错误(按相反的在场与否选程序体、在另一个载荷处反应、丢掉末尾的
操作)都报为无法解释的分歧。

`fixpoint/` 的结构(语言是一条函数记录,片段从 `prev` 构造新记录,`top` 取不动点)也就是 EDSL 前端的
tagless final:`sym.rkt`/`interp.ml` 是同一套语法的不同解释。

## 7. 没有照搬的

- **程序内部的处理器。** 那里的处理器可以装在程序任意位置并嵌套,位置有意义。我们的世界只有一层,装在编排者
  那里(`useWorld`)。处理器栈(子作用域装自己的世界,只回答认识的请求,其余上交)在演算里写成多层 `unfold`
  即可表达,不需要新构造;运行时的难点是记忆放在哪一层,按第 4 节它必须在 restart 之外。没有具体用例之前不做。
- **第一级续体。** 演算没有 catch/throw,也不需要:fiber 的中断与重来由编排输入表达,不由程序表达。
- **由程序决定的回滚。** 我们也有两种位置的状态,但划分由运行时固定,不由程序选:fiber 自己的东西(资源栈、
  这次加载的贡献)随 restart 撤掉,相当于在续体之中;世界的回答与别的 fiber 的状态不随它变,相当于在续体之外。
  程序不能像 `with-state` 那样自己挑位置。覆盖式改写的问题(LAYERS.md)恰好可以用这个框架来读,见那里第 10 节。
