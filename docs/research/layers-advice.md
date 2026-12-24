# 分层的文献定位:advice、猴补丁与特性组合

2026-12-01。对照对象:[docs/extensions/LAYERS.md](../extensions/LAYERS.md)、[`theories/Services/Layer.v`](../../theories/Services/Layer.v)、
[`edsl/runtime/layers.js`](../../edsl/runtime/layers.js)。对照的特征:F5(共享服务)、F9(合流)、F10(热重载)。
文中 Rocq 名字都在 `theories/Services/` 下 grep 过。

不重复的部分:Nix `mkOverride`、CSS 层叠与"冲突作为值"见 [hygiene.md](hygiene.md) 第 1、3 节;Rewind 与可撤回折叠见
[retractable-folds.md](retractable-folds.md);处理器读法见 [recheck.md](recheck.md) 第 2 节与 LAYERS.md 第 10 节;
Erlang 热加载与 DSU 见 [components-dsu.md](components-dsu.md) 1.6 节。

简短的回答:

1. **advice 的次序大多依赖历史,分层不依赖。** Emacs `nadvice` 的 `depth` 相同时"最近加的在最外层";AspectJ 与
   Spring AOP 对互不相关的切面规定次序"未定义";Nix `mkOrder` 并列时按定义次序(稳定排序)。分层用 `(prio, tag, seq)`
   全序,`chain_perm` 保证链只取决于层的多重集。三者里只有 CLOS 的标准方法组合与分层同类:次序由特化子与类优先
   列表决定,与定义先后无关。
2. **撤掉中间一层:Emacs 精确,CLOS 只在键不同时精确,猴补丁不精确,而且有两种不精确。** `remove-function` 在链上
   任意位置删掉一项再重建链,与分层撤层同类。CLOS 的 `remove-method` 删一个方法也精确,但特化子与限定词都相同的两个方法
   会**互相替换**(`defmethod`、AMOP `add-method`),撤掉后来者不会恢复先来者,这正是 `layer_vs_store` 的变量存储
   (1.5.2 节,复核时更正)。猴补丁的两种工程实现正好落在 `layer_vs_store` 的两侧:
   `unittest.mock.patch` 退出时写回自己保存的原值,乱序退出就写错;shimmer(OpenTelemetry JS 内置了一份)只在真实对象
   仍是自己的包装时才摘,否则什么也不做,被卸载插件的包装留在链里继续生效。
3. **猴补丁:没有找到专门的经验研究。** 能支撑"分层取代猴补丁"的是三类旁证:Smalltalk 动态特性的大规模统计
   (运行期编译、删除方法在系统与工具类项目里远多于应用)、语言与平台为限制全局改写而加的机制(Ruby refinements、
   SES 冻结内置对象)、以及改写内置原型妨碍宿主演进的事例(SmooshGate)。
4. **与 DOP 对照:两种得到"与次序无关"的办法。** Pure DOP 的 unambiguity 要求同一分区内的 delta 互相兼容(改的东西
   不相交),兼容即可交换,不兼容是静态错误;分层不要求可交换,而是加一个规范全序,值层的并列冲突作为运行期的值
   (`eff_val_conflict`)。前者把冲突交给作者,后者把冲突交给所有者的报告。包装层的同优先级并列目前既不报错也不报告,
   这是可以向 DOP 借的一处。
5. **可借用之处。** AspectJ "同一切面内按词法次序" 正是 `seq` 的做法;`declare precedence` 的相对声明可以作为 `prio`
   的另一种来源;Emacs 在函数被重新定义时保留 advice、只换掉最内层(`advice--defalias-fset`),对应 LAYERS 9.1 的
   "装上之前的漂移",提示所有者可以拦截对 base 的外部写入而不是只报告漂移。
6. **方法组合、MOP 与 Racket(1.5 节,补充)。** 值层就是一种用户定义的方法组合:对全序链折叠,可交换运算时与次序无关。
   AMOP 的增删方法协议是"整体重算判别函数加缓存",是所有者重算的先例,不是增量推导的先例。Racket 的 mixin 次序由作者
   写定,trait 同名即报错;最值得借的是 Beta 式 `inner`:由所有者控制何时调用各层,层遮不住基函数(课题 E)。
   包装层本身已经是 mixin(`next` 即 `super`),不能借的是作者次序与单靠 override;可借的是定义域接口检查(并入课题 A)
   与按对象成组的单位(课题 F),见 1.5.6 节。

## 1. 领域概览

### 1.1 AOP 与方法组合里的包装

**AspectJ** [KHHKPG01; AJ-Guide]。around advice 用 `proceed` 调下一个优先级更低的 advice,没有了就执行连接点本身。
优先级规则(编程指南附录 B "Advice precedence"):

- 不同切面:`declare precedence` 里排在前面的切面,其全部 advice 优先;没有声明时子切面优先于父切面;两条都不适用,
  优先级"未定义"。
- 同一切面:两条中有一条是 after advice,则词法上靠后者优先;否则靠前者优先。成环是编译错误。

织入是编译期或加载期的,一般不在运行中撤掉单条 advice。

**Spring AOP** [Spring-AOP] 沿用 AspectJ 的优先级规则,不同切面之间默认"未定义",用 `Ordered` 或 `@Order` 指定,值小者
优先。同一个切面里同类的两条 advice 次序也未定义,文档给的理由是反射拿不到源码里的声明次序。

**Emacs `nadvice`** [Emacs-Adv; Emacs-nadvice]。`add-function`/`advice-add` 往一个位置加一段 advice,属性 `depth` 默认 0,
约定 100 为最内层、−100 为最外层;"两段 advice 的 depth 相同时,最近加上的在最外层"。读 `nadvice.el` 可知:

- `advice--make` 按 depth 把新 advice 插进链里,相等时停在当前位置之外,所以并列按添加的先后;
- `advice--remove-function` 沿链找到匹配项(按 `equal` 比函数,或按 `name`),删掉后重建其余部分,位置不限于最外层;
- `advice--add-function` 遇到已经存在的同一段 advice,先删再加,于是重复添加会把它移到同 depth 的最外层;
- `advice--defalias-fset` 在函数被重新定义时保留已有的 advice,只替换最内层的原函数;如果新定义本身带着 advice 包装
  (有人把 `symbol-function` 取出来又写回),先剥掉包装。

**CLOS 标准方法组合** [CLHS-7.6.6]。around 方法最先运行,最具体的在最外层,`call-next-method` 调下一个;之后是 before
(最具体者先)、primary(`call-next-method` 可调更不具体的)、after(最不具体者先)。适用方法按特化子逐个参数比较排序,
类特化子按实参类的类优先列表比较 [CLHS-7.6.6.1.2];特化子全部相同的两个方法限定词必然不同,"任一个都可以在前"。
`defmethod` 遇到特化子与限定词都相同的方法时**替换**它 [CLHS-defmethod];`remove-method` 删一个方法,不在其中也不报错
[CLHS-remove-method]。

**上下文导向编程(COP)** [HCN08]。层是一组按类分开的部分定义,`proceed` 调下一层;ContextJ 用 `with`/`without` 在动态范围内
激活与停用。论文附录的实现里,激活一层时先把它从活动层列表中删掉再放到最前,所以"活动层的次序总是与执行中的
激活次序一致"。与分层同名,但次序是激活的历史,撤销是动态范围结束时的 LIFO。

### 1.2 猴补丁:证据与危害

我们检索了 Python、Ruby、JavaScript 的猴补丁经验研究,没有找到专门统计猴补丁用法的论文。能用的代表:

- **Callaú 等 [CRTR13]** 统计 1000 个 Smalltalk 项目里的动态特性。方法重编译(`compile:` 一类)是最常用的四种之一;
  删除方法(`removeSelector:`)437 处,系统类项目的过度代表系数 12.33,应用项目 0.26。定性部分提到开发者把动态特性
  包在自己的代码里"改变其行为,例如加上前后条件",即手写的包装。
- **`unittest.mock.patch`** [Py-mock]。`__exit__` 把 `temp_original`(进入时读到的值)写回目标。这就是 `Tiers.v` 的变量存储:
  两个 patch 交错、先进先出地退出,得到的就是 `layer_vs_store` 里的错误终态。测试里通常按 `with` 嵌套,LIFO 成立,
  所以平时不出问题;`start()`/`stop()` 的用法不受这个约束。
- **shimmer** [shimmer; OTel-shimmer]。APM 一类工具用来包装模块函数。`unwrap` 只在目标仍是自己的包装时才恢复原函数,
  README 明说"有人在你之后又打了补丁,就不撤"。这是漂移检查的同类,但没有所有者,于是中间一层撤不掉。
- **SmooshGate** [Smoosh]。MooTools 在 `Array.prototype` 上自己定义了 `flatten`,标准的同名方法一上线就弄坏了网站,
  TC39 最后把标准方法改名为 `flat`。插件改写宿主对象会冻结宿主的接口演进,这与 LAYERS 第 3 节"宿主服务上的方法
  由服务自己实现层"的理由相同。
- **原型污染** [SBS23; MDN-PP]。Shcherbakov 等在 Node.js 核心 API 里找到 11 个可导致代码执行的通用 gadget,在 15 个
  流行应用里报告了 8 个 RCE。这说明全局可写的内置对象本身就是风险面。MDN 给的防御是用 SES 冻结内置对象,并指出
  合法的改写(polyfill)必须在冻结之前运行。
- **Ruby refinements** [Ruby-Ref]。文档的动机是"这种改动的作用域是全局的",refinements 用于减小猴补丁对被改类的
  其他使用者的影响,做法是词法作用域内激活。另外,`Module` 的方法表里没有移除已 `prepend` 或 `include` 的模块的方法
  [Ruby-Module],用 `prepend` 写的包装装上就撤不掉。

### 1.3 特性组合与特性交互

- **FOP/AHEAD** [BSR04]:程序是特性模块按一个全序的组合;Apel 等的特性代数 [ALMK08] 把组合写成结合但不交换的运算。
- **DOP** [SBBDT10]:delta 模块可以加、删、改类与方法,修改方法时用 `original()` 调被修改前的版本。原始 DOP 的应用次序
  写在每个 delta 的 `after` 子句里。**Pure DOP** [SD10] 把次序挪到产品线规格里:delta 集合被划分,分区之间全序,分区
  之内任意次序。**unambiguity** 要求与这个偏序相容的每个全序生成同一个产品;充分条件是每个分区"兼容":一个 delta
  加或删的类不被同分区的另一个 delta 加、删、改,同一个类被多个 delta 修改时,改动的字段与方法互不相同。
- **特性交互** [CKMR03]:来自电信,特性单独正确,组合后行为出错(呼叫转移与呼叫等待一类)。AOP 里叫切面交互,
  Douence 等 [DFS02] 给出检测与消解的框架,指出当时消解只能靠程序员手写。

### 1.4 动态更新语言里的包装

Smalltalk 的方法替换就是改方法字典(1.2 的 `compile:`、`removeSelector:`),替换不叠加,也就没有链;要包装只能把旧方法
另存再编译新方法,与猴补丁同形。Emacs 是少见的例外:advice 属于符号而不属于函数值,重新定义函数时 advice 保留
(1.1)。Erlang 的模块替换一次换整个模块,至多两个版本并存,没有叠加的包装,见 components-dsu.md 1.6 节,这里不再展开。

### 1.5 方法组合、MOP 与 Racket 的类系统(补充)

本节在初稿之后补写。初稿对 CLOS 只读到 HyperSpec 的标准方法组合,没有涉及 MOP 与 Racket。材料:CLHS 与 AMOP 的在线
版本;本地的 Racket 9.3 文档(Guide 第 13 章,Reference 6.1–6.12)、Swindle 的 `tiny-clos.rkt` 源码、Flatt 等的
APLAS 2006 教程 [FFF06]、Rideau 的书稿 [Rid26] 第 9.2 节。

#### 1.5.1 方法组合是"共赢"的贡献

Rideau 把 Flavors 的方法组合概括为:各处声明的方法各自贡献一部分,由组合把它们合起来,而不是胜者抹掉败者 [Rid26 9.2.1]。
这正是贡献模型和分层的立场。CLHS 7.6.6.4 的内建组合类型有 `+`、`and`、`append`、`list`、`max`、`min`、`nconc`、`or`、
`progn` 与 `standard` [CLHS-7.6.6.4]:前九种都是"把排好序的方法结果用一个运算合起来",`:order` 只能取
`:most-specific-first` 或 `:most-specific-last` [CLHS-dmc]。

与值层对照:

- 值层的有效值是在全序链上的折叠(`eff`),所以值层就是一种用户定义的方法组合:取最高优先级,同值去重,不同值报冲突。
  这用 `define-method-combination` 的长形式可以写出来。
- 运算可交换(`+`、`max`、`min`)时,组合结果与方法次序无关,对应 `eff_perm`;不可交换(`progn`、`append`、`list`)时,
  结果依赖特化程度的次序。分层的做法是对不可交换的情形(包装层)也给出规范全序。
- 长形式里,特化子相同、扮演同一角色、而次序又有影响的两个方法,CLHS 规定报错 [CLHS-dmc]。这与 Racket `trait-sum`
  的做法(同名即报错,1.5.5)同类,都是"并列即错误";分层的值层把并列作为值(依赖者看到冲突,所有者报告各方)。

#### 1.5.2 同键替换就是变量存储

CLHS 的 `defmethod`:已有特化子与限定词都相同的方法时,新方法替换它 [CLHS-defmethod]。AMOP 的 `add-method` 写得更直接:
这样的旧方法先经 `remove-method` 删掉,再加新方法 [AMOP-6]。`remove-method` 只删给定的方法,方法不在其中也不报错,
没有任何恢复的动作 [CLHS-rm; AMOP-6]。Swindle 的 `add-method` 同样先滤掉特化子(按 `eq?`)与限定词都相同的方法,
而且根本没有 `remove-method`(`tiny-clos.rkt`,本地源码)。

于是,两个插件对同一个广义函数定义了同键的方法,就落回变量存储:

- 后加者替换先加者;先卸载后加者,广义函数上就没有这个键的方法了,先加者的贡献丢失;
- 先卸载先加者,`remove-method` 删一个已经不在的方法,什么也不做,结果碰巧正确。

这是 `layer_vs_store` 的同一个现象,只是发生在方法表里。分层不出现它,原因是层的身份含组件标记 `tag`
(以及 `seq`),不同组件的层永远不同键。CLOS 里要得到同样的效果,得让每个插件特化在自己的类或用自己的限定词上,
等于手工把 `tag` 放进键里。所以初稿"`remove-method` 与分层撤层同类"一句只在键不同时成立。

#### 1.5.3 MOP 的重算协议

AMOP 第 6 章规定 `add-method` 与 `remove-method` 的步骤:更新方法集合;对每个特化子调用 `add-direct-method`/
`remove-direct-method`;调用 `compute-discriminating-function`,用 `set-funcallable-instance-function` 装上结果;
通知广义函数的依赖者 [AMOP-6]。`compute-effective-method` 从排好序的方法列表算出有效方法 [AMOP-6]。缓存方面,
AMOP 允许记住 `compute-applicable-methods-using-classes` 的结果,条件是参数的类相同、没有增删方法、类优先列表不变
[AMOP-6]。Swindle 的做法更粗:每次 `add-method` 清空这个广义函数的应用缓存;若改的是调用协议本身的广义函数,
就换一个全局标记,清掉所有缓存(`tiny-clos.rkt` 733–751 行的注释)。

与分层对照:

- 所有者对应广义函数,蹦床对应装进去的判别函数,"层变化后重算有效值"对应"增删方法后重算判别函数"。两边都是整体重算,
  再按"没有增删"的条件缓存,没有对单个方法做增量推导。所以 MOP 给 retractable-folds 课题 1(所有者的增量推导)提供的是
  "整体重算加缓存"的先例,而不是增量的先例。
- 依赖维护协议(`add-dependent`、`remove-dependent`、`map-dependents`、`update-dependent`)让关心广义函数变化的对象
  在每次增删方法后得到通知 [AMOP-6]。分层的所有者目前只记漂移,没有对外的变化通知;宿主侧若要缓存有效值,
  这是一个现成的接口形状。
- MOP 允许元层改写这些协议本身(例如另写 `compute-effective-method`)。这对分层是反面的提醒:所有者的折叠是定理的
  对象,不能让插件改,插件能动的只有层。

#### 1.5.4 ContextL 的层

ContextL 是 CLOS 上的上下文导向编程扩展,层可以在动态作用域内激活 [CH05]。按 Igarashi 等的转述,多个层同时激活时,
最后激活的层里的部分方法覆盖先激活的 [IHM12]。我没有读到 DLS 2005 原文中这一点的措辞,标为部分核实。若属实,
ContextL 层的次序依赖激活历史,与 `chain_perm` 相反;它与 Emacs nadvice 同类。

#### 1.5.5 Racket 的类系统

Racket 的类是一等值,mixin 是"以超类为参数的类",trait 是可以逐个方法操作的 mixin 集合 [Racket-Guide-13; FFF06]。
与分层相关的有五点:

1. **mixin 的次序是作者写下的应用次序。** `(hungry-mixin (picky-mixin fish%))` 与反过来写是不同的类。Flatt 等引
   Bracha–Cook:只用 mixin 就能同时表达 Smalltalk 式覆盖与 Beta 式增强,但这取决于选定的组合次序 [FFF06 3.3 节]。
   Scala 的 trait 也一样,组合次序决定 `super` 调用的链 [FFF06 第 6 节]。分层的链与它形似,区别在于次序由层的属性
   决定,不由谁先装决定。
2. **Beta 式的 `inner`/`augment`。** `pubment` 声明的方法不能被子类覆盖,只能增强;方法体自己用 `inner` 调用增强,
   子类用 `augment` 提供增强 [Racket-Guide-13.5]。这是 Goldberg 等的设计 [GFF04],Flatt 等说加入它是为了得到 Beta 那样的
   安全保证:只靠 mixin 的次序表达 Beta 式增强时,这种保证会丢 [FFF06 3.3 节]。Rideau 认为 `inner` 在一般 OO 中是死路,
   因为 Smalltalk 之后的语言都让子类控制何时调用超类 [Rid26 9.2.8]。对插件宿主,控制权的归属恰好要反过来:
   LAYERS 第 7 节的问题是"不调 `next` 的包装遮住里面全部的层",而 `inner` 式的组合由所有者(基函数)决定何时调用各层,
   层遮不住基函数,也遮不住彼此。这给初稿的课题 D 一个更实在的理由,见 4 节课题 E。
3. **trait 的组合与冲突。** `trait-sum` 合并方法;任一方法或字段同名,`trait-sum` 就抛 `exn:fail:contract`,
   要作者用 `trait-exclude`、`trait-alias` 显式消解 [Racket-Ref-6.6]。这比 Schärli 的 trait 更严:后者把冲突留成冲突方法,
   要求类来覆盖。两者都与次序无关;分层的值层同样与次序无关,但把冲突留到运行期,作为值报告。
4. **代理(`racket/surrogate`)。** 宿主对象把方法调用委托给一个动态指定的代理;`set-surrogate` 换代理时先调旧代理的
   `on-disable-surrogate`,再调新代理的 `on-enable-surrogate` [Racket-Ref-6.12]。一次只有一个代理,换代理就是覆盖,
   是变量存储的形状;它有启用、停用的钩子,但多个插件各自换代理时,撤销的问题与 `mock.patch` 相同。
5. **成员名的作用域。** 类成员的外部名默认是全局的;用 `define-member-name` 绑定到 `generate-member-key` 生成的键,
   外部名就只在一个词法范围内可见 [Racket-Guide-13.6]。这与 keys/ 的方向相反(那里默认私有、显式导出),
   但手段相同:名字解析到一个可以私有生成的键。已在 [hygiene.md](hygiene.md) 补注。

#### 1.5.6 分层该从 mixin 借什么

**包装层已经是 mixin。** 包装层 `wrap(next, ...args)` 是"以下一层为参数的函数",mixin 是"以超类为参数的类",`next` 就是
`super`。所有者的 `effWrap` 按全序把各层 `reduceRight` 叠到 base 上;Racket Guide 13.8.1 的 `trait->mixin` 用 `foldr`
把各方法的 mixin 叠到类上,结构相同。所以"每层拿到 `super`、自己决定怎么调"正是现在的 around 包装,也是课题 E 要限制的东西。

**不能借的两样。**

1. **作者决定的次序。** mixin 的次序就是作者写下的应用次序(1.5.5 第 1 条)。插件互不知情,没有人能写下这个次序;
   分层的 `(prio, tag, seq)` 全序与 `chain_perm` 是合流的前提,不能退回作者次序。
2. **只靠 override。** Flatt 等引 Bracha–Cook:只用 mixin 能表达覆盖与 Beta 式增强,但取决于组合次序,Beta 的安全保证随之丢失;
   Racket 因此在 mixin 之上另加 `inner`/`augment` [FFF06 3.3 节]。课题 E 要的"层遮不住基函数"不能从 mixin 得到,
   借的是 mixin 之外的那一块。

**可以借的三样。**

1. **定义域与值域的接口。** `(mixin (dom ...) (rng ...) ...)` 在应用时检查超类实现的接口;`inherit` 与 `define/override`
   在应用时检查方法是否存在,错了立即报,而不是等到调用 [Racket-Guide-13.7]。对应到分层:一层声明它对目标与 `next`
   的要求(例如目标是 `(name, spec) → disposer` 的形状),所有者在 put 时检查,不合则这次 put 失败。LAYERS 已有
   "被拒的 put 让加载失败并撤掉已加的层",可以直接接上;这也与 keys/ 的 K5(依赖必须声明)一致。并入课题 A。
2. **按对象成组,而不是按单个方法。** LAYERS 第 4 节的目标是一个个方法或字段(`tools.register`、`userQuestions.ask`…)。
   mixin 的单位是"对一个类的一组改动",组内方法经 `this` 晚绑定互相调用。审计里有插件成组地改同一个服务
   (dsh-context 既替换 `register`,又观察 `get`)。借过来,就是允许一层覆盖一个服务对象上的若干方法,作为同一个 `tag`
   的一个单位增删、按同一个全序排。语义上现在未必缺什么:蹦床装在真实对象上,`this.a` 也走整条链。成组的好处在于
   接口检查与冲突报告可以按对象做,而不是逐个方法零散地做。见课题 F。
3. **参数化的成员键。** `define-member-name` 与 `member-name-key` 让 mixin 对它用到的方法名参数化
   [Racket-Guide-13.7.3]。对应到分层,是层按键而不是按字面名字指定目标,与 keys/ 的卫生做法一致(hygiene.md 补注)。
   目前目标都由端口表静态给出,这一条没有单独的课题。

## 2. 对照表

| 领域概念 | 演算或实现 | 对应 | 说明 |
|---|---|---|---|
| AspectJ around + `proceed`;CLOS around + `call-next-method`;DOP `original()`;COP `proceed` | 包装层 `wrap(next, ...args)`,`eff_wrap` | 近似 | 都是"调下一层"。DOP 的 `original()` 在生成产品时绑定;AspectJ 在织入时;分层在每次调用时按快照(蹦床) |
| AspectJ 同一切面内按词法次序 | `seq`(本 fiber 本次加载里第几个 put),`lcmp` 的第三键 | 精确 | 都用程序文本中的位置给同一组件的多条包装定序,都与调度无关。AspectJ 对 after advice 反向,分层没有 after |
| AspectJ `declare precedence`;Spring `@Order` | `prio` | 近似 | 都由作者给出。`declare precedence` 是切面之间的相对声明,可成环(编译错误);`prio` 是每层一个数,不会成环 |
| AspectJ、Spring 互不相关的切面:次序未定义 | `lcmp` 按 `tag` 决胜;`chain_perm` | 相反 | 分层把未定义的情形补成规范全序,所以 `eff_wrap` 是层集合的函数 |
| Emacs `depth`(−100 外,100 内) | `prio`(大者在外) | 近似 | 方向相反;Emacs 是有约定范围的数,`prio` 是非负整数 |
| Emacs 同 depth "最近加的在最外层" | `chain_perm`、`eff_perm` | 相反 | 次序依赖添加历史;两个插件先后加载的次序不同,链就不同 |
| Emacs `remove-function` 删链上任意一项 | 撤层;`eff_wrap` 只取存活层 | 精确 | 撤掉中间一项后,其余各项的相对次序不变,这一点两边相同。Emacs 的那个次序本身仍依赖历史 |
| Emacs 重复添加同一 advice:先删再加 | 无 | — | 层按 `(tag, seq)` 区分,同一函数 put 两次是两层 |
| Emacs 重新定义函数时保留 advice、替换最内层 | 所有者的 base,蹦床的身份不变 | 近似 | Emacs 拦截了 `defalias`,外部的重新定义变成"换 base";分层把外部写入记为漂移,不覆盖也不再写(第 3 节) |
| CLOS 按特化子与类优先列表排序 | `chain`、`chain_perm` | 近似 | 都与定义先后无关。CLOS 的序来自实参的类型,对每次调用可能不同;分层的序来自层自身的属性,对一个目标固定 |
| CLOS `defmethod` 同键替换(AMOP `add-method` 先 `remove-method` 旧方法再加) | 变量存储;`layer_vs_store` | 精确(作为反例) | 两个插件定义特化子与限定词都相同的方法,后者替换前者;撤掉后者不恢复前者。分层把组件标记 `tag` 放进层的身份,不同组件的层不会同键 |
| CLOS `remove-method` | 撤层 | 键不同时精确 | 删掉一个方法后,有效方法从剩下的方法重新计算;但被替换掉的方法已经不在了 |
| CLOS 简单方法组合(`+`、`max`、`min`、`append`、`progn`…)与 `define-method-combination` | 值层的折叠 `eff`;`eff_perm` | 近似 | 都是对排好序的贡献做折叠;运算可交换时结果与次序无关。见 1.5.1 |
| AMOP:增删方法后重算并安装判别函数,通知依赖者 | 所有者在层变化后重算有效值(`effVal`/`effWrap`、蹦床) | 近似 | 都是整体重算加缓存,不是增量推导。见 1.5.3 |
| Beta 式 `inner`/`augment`(Racket) | 无 | — | 由所有者决定何时调用扩展,扩展遮不住基函数。见 1.5.5 |
| Racket mixin 组合、Scala trait 线性化 | `chain` | 形似 | 次序是作者写下的应用次序,不是规范全序 |
| mixin 以超类为参数,`super` 调下一层 | 包装层 `wrap(next, ...)`,`effWrap` 的 `reduceRight` | 近似 | 形状相同;mixin 的次序由作者定,包装层的次序由全序定。见 1.5.6 |
| `mixin` 的定义域/值域接口,`inherit` 的存在性检查 | 无;课题 A 的接口检查 | — | 应用时检查,错了立即报 |
| Racket `trait-sum` 遇同名方法报错 | 值层并列冲突 `eff_val_conflict` | 近似 | 都与次序无关;trait 在组合时报错,值层把冲突作为运行期的值 |
| Racket `surrogate`:宿主把调用委托给一个可替换的代理 | 变量存储 | 形似 | 只有一个槽,换代理即覆盖;分层是多重集 |
| CLOS before/after 方法 | 无 | — | 都可以写成包装层;分层只有一种包装 |
| COP 层按激活历史排序,`with`/`without` 动态范围 | `parameterize`(LAYERS 第 0 节的类比) | 形似 | 撤销按 LIFO,与 fiber 内资源的 LIFO 同类,管不到两个插件之间(LAYERS 第 0 节) |
| `mock.patch` 退出时写回进入时读到的值 | `Tiers.v` 的 `SetVar`;`store_revertible`、`store_not_confluent` | 精确 | 同一个机制;乱序退出即 `layer_vs_store` 的前半 |
| shimmer `unwrap` 只在目标仍是自己的包装时恢复 | `Owner._drifted`、`_uninstall` | 近似 | 都是"不是我上次写的就不动"。shimmer 每个包装者各自检查,中间一层撤不掉;分层只有所有者一个写者,中间一层照样精确撤掉 |
| SES 冻结内置对象;polyfill 须在冻结前运行 | 所有者独占(LAYERS 第 3 节第二类的假设);9.1 "base 何时取" | 近似 | 冻结把"别人不写"从假设变成强制,代价是谁也不能再改;polyfill 先于冻结,对应所有者要尽早装上 |
| Ruby refinements:词法作用域内的改写 | 无 | — | 另一条路:限制改写的可见范围,而不是让全局的值可推导 |
| Nix `mkOrder`(`mkBefore` 500、默认 1000、`mkAfter` 1500),稳定排序 | `prio` + `chain` | 近似 | 数值次序相同;并列时 Nix 保留定义次序 [Nix-modules; Nix-sort],分层按 `tag`、`seq` |
| Pure DOP:分区之间全序 | `prio` | 近似 | 分区由产品线规格统一给出,`prio` 由各层自己带 |
| Pure DOP:分区之内任意次序,要求兼容(不相交) | `eff_perm`、`chain_perm` | 近似 | 目标相同(结果只取决于集合),手段不同:DOP 要求可交换,分层加规范全序 |
| DOP 不兼容即 ambiguity,静态拒绝 | `eff_val_conflict`、`lparties` | 相反 | 值层的并列冲突是运行期的值:用 base,报告各方,冲突方之一撤掉后自行恢复 |
| FOP 特性的全序组合;特性代数结合不交换 | `eff_wrap` 是 `chain` 上的 `fold_right` | 近似 | 包装的组合同样不交换;分层不要求交换,由全序决定谁在外 |
| 特性交互、切面交互 | LAYERS 第 7 节最后一条 | 形似 | 分层只保证链与调度无关,不保证两个包装放在一起是对的,这一点与 FOP、DOP 相同 |

## 3. 差异

### 3.1 分层有而这些领域没有的

1. **次序与历史无关,而且是定理。** 上表里只有 CLOS 不看定义先后,其余或依赖添加历史(Emacs、COP、Nix 并列),
   或把并列留为未定义(AspectJ、Spring)。分层的 `chain_perm`、`eff_perm` 把"只取决于层的集合"证成定理,并通过
   `layer_confluence`、`layer_static`、`layer_recovery` 接到整个生命周期上。检索到的 advice 文献讲的是一次织入或一次
   调用里的次序,不讲加载、卸载交错之后的终态。
2. **乱序撤销的精确性有对照定理。** Emacs 的删除也精确,CLOS 的删除在键不同时精确(同键时是替换,见 1.5.2 节),
   但没有人把它与"写回旧值"并列陈述。`layer_vs_store`
   把 `mock.patch` 一类机制的错误写成了定理,L4 在真实宿主上复现(LAYERS 第 8 节的表)。
3. **值层与冲突。** advice 只有包装一种形状。值层(设成某个值、同值去重、不同值即冲突并报告)在 AOP 里没有对应,
   最接近的是 Nix 的 `mkOverride`(hygiene.md 已讲)。
4. **调用途中撤层。** 蹦床取快照,途中遇到已撤的层就跳过。Emacs 删 advice 时重建链,按实现推断,正在执行的调用持有旧链继续走,包括已删的那段;
   AspectJ 不在运行期撤 advice。检索到的材料都没有规定这种情形。
5. **漂移是可观察的。** shimmer 只记一条日志,Emacs 剥掉包装,COP 不处理;分层记录漂移、不覆盖外人的值,而且由对拍
   检查所有者的不变式(L3)。

### 3.2 这些领域有而分层没有的

1. **相对的优先级声明。** AspectJ 的 `declare precedence A, B` 说"A 在 B 外面",不必约定一个全局的数轴。分层只有数字,
   两个互不知情的插件选数时没有协调手段。
2. **按限定词分类的组合。** CLOS 的 before/after/around 让常见的包装不必自己调 `next`,也就不会忘调。分层的包装全是
   around,不调 `next` 的包装遮住里面全部的层(LAYERS 第 7 节)。
3. **包装层并列的静态检查。** Pure DOP 的局部 unambiguity 只看每个分区一次就能判定。分层对值层的并列有报告
   (`lparties`),对包装层的同优先级并列没有:不同组件的两层落在同一个 `prio`,次序就由 `tag` 的字典序决定,
   作者多半没想过这一点,运行时也不提示。
4. **基函数可以被重新定义。** Emacs 拦截 `defalias`,外部的重新定义变成换 base,advice 照旧生效。分层的所有者遇到外部
   写入只能报告漂移并停手,L4 正好碰到这种情形(原插件在模块顶层写了 `dns`)。
5. **作用域。** Ruby refinements、COP 让改写只对一部分调用者可见。分层的目标属于进程,所有调用者看到同一个 `eff`。
   这不是缺点,LAYERS 第 3 节的目标都是进程级的;但若以后要按调用者区分,这些是现成的设计。

## 4. 候选课题

### 课题 A:包装层同优先级并列的报告

**状态(2026-12-01):已完成**,即 LAYERS.md 2.4 与 stage L6。与下面的设想相比:报告的是"与另一个标记同优先级"的层,
同一插件的几层不算;组合目标只看改参数与改结果两组;`commute: true` 照设想关掉报告;接口检查的 `sig` 只有逐字段相等一种比较。

- **目标。** 把 DOP 的局部 unambiguity 搬过来,作为诊断而不是错误:同一目标上,同一 `prio` 有来自不同 `tag` 的包装层时,
  所有者报告"这几层的次序由标记决定"。
- **做法。** 在 `Layer.v` 加 `wparties s x`:`chain s x` 中与另一层同 `prio`、不同 `tag` 的层,按 `ele` 排序。照 `eff_perm`
  的第二部分证 `wparties_perm`(用 `isort_perm_eq`)。`layers.js` 的 `state()` 加一项 `ties`,对拍里与抽取的 `wparties` 比较。
  若某个目标声明自己的包装两两可交换(例如只做计数的观测包装),可以在端口表的 `layer` 里写 `commute: true` 关掉报告,
  这正是 DOP "兼容即可交换" 的另一面。
- **接口检查(补充,借 mixin 的定义域)。** 端口表里每个包装目标写明它的形状(参数个数、返回值的约定,例如
  `(name, spec) → disposer`);层在 `put` 时可以声明它要求的形状。所有者在 put 时比对,不合就拒绝这次 put,走 LAYERS 已有的
  "被拒的 put 让加载失败并撤掉已加的层"。这是 Racket `mixin` 的定义域检查与 `inherit`/`define/override` 的存在性检查
  在分层里的形式(1.5.6 第 1 条)。JS 里形状只能做到参数个数与少量约定,检查是诊断级的,不是类型级的。
- **预期产出。** 一条小引理,一项运行时诊断,一个对拍断言;端口表的形状字段与 put 时的检查,以及一个形状不合被拒的反例。
- **风险。** 低。报告可能很吵:所有包装都不写 `prio` 时都在 0 上并列。可以只在不同 `tag` 时报,同一组件内部的并列
  由 `seq` 决定,本来就是作者写下的次序。形状检查的风险是写不准:宿主服务的签名随版本变,端口表要跟着改。
- **工作量。** 小。

### 课题 B:相对优先级声明作为 `prio` 的来源

**状态(2026-12-01):已完成一半**,即 LAYERS.md 2.6 与 stage L9:只提供 `outside`。成环不让任何 put 失败,而是在全序最大的层处
打破并报告,与下面设想的"环上的层都失败"不同,理由是失败与否会依赖到达次序。`inside` 没有做:一个规范的排序规则只能让一种方向的
声明者自己挪动,两种混用时做不到(LAYERS.md 2.6 末尾)。

- **目标。** 让插件可以写"在 X 之外"(AspectJ `declare precedence` 的形状),而不必选一个数。
- **做法。** 端口表或 put 里允许 `outside: [tag...]`、`inside: [tag...]`。运行时在每次增删层后,对存活层做拓扑排序,
  并列时按 `(prio, tag, seq)` 决胜,得到 `chain`。要证的是:结果仍只取决于存活层的集合(含声明)。声明成环时
  相关的 put 获取失败(像 AspectJ 的编译错误),不能"后来者失败",否则又依赖次序;做法是让环上所有层都失败,
  或在展开期对已知组件集合预先检查。
- **预期产出。** 设计说明;若做,`ContribOrder.v` 里加一个"带约束的规范排序"及其 `perm` 引理。
- **风险。** 中。两层的相对次序可能因第三层是否在场而改变(第三层带来传递约束),这不违反"只取决于集合",但比数字
  难理解。引用的 `tag` 是别的组件的标记,要与 keys/ 的公开名机制对齐。真实插件里有多少需要相对声明,未知;dsh 上目前
  只有一个值层目标,包装目标只在测试宿主 `lab` 上。
- **工作量。** 中。建议等真实宿主上出现第二个包装目标再做。

### 课题 C:所有者拦截外部写入(Emacs 的 `defalias` 做法)

**状态(2026-12-01):已完成**,即 LAYERS.md 3.1 与 stage L8,作为目标可选的策略。下面设想的验收(L4 去掉 `engine.cjs` 的写回)在真实宿主上
实测不成立:拦截之后,原插件模块顶层那次不恢复的写入成为 base,卸载后留下的是它;保留写回则把层的值记成 base。dsh 的 `dnsOrder` 因此留在漂移策略,
写回保留。风险一条("外部写入在层装着时悄悄失效")按设想处理:记下并报告。

- **目标。** 缩小 LAYERS 9.1 的"装上之前的漂移"与 L4 那类问题:外部代码写目标时,所有者把它当作新的 base,而不是
  漂移。
- **做法。** 对能拦截写入的目标(`dns.setDefaultResultOrder` 本身就是函数),所有者装上时把写入口也换成自己的版本:
  外部调用只更新 `base`,再按 `eff` 重新写。无法拦截的目标(直接赋值的属性)仍按漂移处理。要讲清两种策略的语义差别:
  "外部写入成为 base" 意味着层仍然胜过外部写入;"漂移即停手" 意味着外部写入胜过层。前者合流,后者保守。
- **预期产出。** 设计说明与 `layers.js` 的一个可选策略,对拍加一组"外部写入"的随机步。L4 场景可以去掉 `engine.cjs` 里
  手工还原解析序的那一步,作为验收。
- **风险。** 中。外部写入的作者可能本来就想覆盖一切层,改成 base 会让它悄悄失效;这需要报告,而不是静默接受。
  拦截写入口本身也是一次改写,要求所有者确实最早装上(仍是 9.1)。
- **工作量。** 小到中。

### 课题 D(低优先级):before/after 作为包装层的语法糖

- **目标。** 借 CLOS 的限定词,让只需在调用前后做事的插件不必自己调 `next`。
- **做法。** 前端把 `(put spawn (record [before f]))` 展开成 `wrap: (next, ...a) => { f(...a); return next(...a); }`,`after` 同理。
  演算不变,`eff_wrap` 不变。
- **预期产出。** 前端的一个展开规则;LAYERS 第 7 节"不调 `next` 会遮住内层"的情形在这类层上按构造排除。
- **风险。** 低。审计里的包装多数要改参数或返回值(`tools.register` 的归因、`window.fetch`),真正只需 before/after 的
  不多,收益可能很小。
- **工作量。** 小。

### 课题 E:所有者控制的组合(Beta 式 `inner`,补充)

**状态(2026-12-01):已完成**,即 LAYERS.md 2.3 与 stage L5:`Layer.v` 的 `eff_comb` 与 `comb_*` 定理、`layers.js` 的组合目标、
两版前端、测试与对拍。角色按下面统计一节定为五种;dsh-remote 的推迟加合并没有放进去,那个目标留作包装目标。

- **目标。** 给包装目标一种由所有者控制的组合:基函数总会运行,每层只能在规定的位置(之前、之后、对结果的折叠)
  插入,不能截住调用。这样"不调 `next` 遮住内层"在这类目标上按构造不出现,而不只是一种写法上的便利(课题 D)。
- **做法。** 所有者声明目标的组合方式,类似 `define-method-combination`:例如 `before`/`after` 两个角色按全序依次调用,
  主体只有基函数;或者对各层返回值用一个可交换运算折叠(1.5.1)。可截流的 around 层仍保留,但要求声明,并在汇总里
  逐个列出,与载荷 lint 的"逃生口"同样处理。`Layer.v` 里对应的是把 `eff_wrap` 换成按角色分组的折叠,`eff_perm`
  的证明照搬到每一组。
- **预期产出。** LAYERS 的一节设计;`Layer.v` 中按角色的有效函数及其排列不变;`layers.js` 的对应实现与对拍。
- **风险。** 审计里的包装多数要改参数或返回值(课题 D 的风险),纯 before/after 的少;"对结果折叠"能覆盖一部分
  (例如工具列表的追加)。要先在审计的包装目标上数一数各类各有多少。
- **工作量。** 中。课题 D 并入本课题。

### 课题 F:按对象成组的层(借 mixin 的单位)

**状态(2026-12-01):已完成**,即 LAYERS.md 2.5 与 stage L7,按下面统计的结论做成"若干方法链的原子 put",不做 mixin 式的整体组合。
成员的 `seq` 按成员各自计数,这是设想里没有、实现时才发现的必要条件。

- **目标。** 允许一层覆盖同一服务对象上的若干方法,作为一个单位增删、排序、检查,对应 mixin"对一个类的一组改动"
  (1.5.6 第 2 条)。
- **做法。** 先统计:在审计的插件里,找出对同一服务对象改多个方法或字段的情形(dsh-context 的 `tools.register` 与
  `internal/get` 是一例),看成组的有多少、组内方法是否互相调用。若确有需要:端口表增加"对象目标",一层的值是
  `{方法名: wrap}` 的记录;所有者把它拆成各方法链上的同 `tag`、同 `prio`、同 `seq` 的层,于是 `Layer.v` 不变,
  每条链上的 `chain_perm` 照旧成立。成组只体现在 put 的原子性(全部接受或全部拒绝)与按对象的接口检查、冲突报告上。
- **预期产出。** 一份统计;若做,端口表的对象目标、所有者的拆分与原子 put,以及对拍中"部分方法被拒时整组撤回"的反例。
- **风险。** 低到中。统计可能显示成组覆盖很少,那就只记下结论不做。组内方法经 `this` 互调时,蹦床已经保证它们走整条链,
  所以晚绑定不需要额外处理;要注意的是原子 put 失败时已加的那部分要一起撤掉。
- **工作量。** 统计小;实现小到中。

### 排序建议

先做 A(含接口检查):几乎零成本,补上 3.2 第 3 条,也能用现有对拍检验。C 有现成的动机(L4 的发现),可以只写设计说明。
B 等真实宿主上出现更多包装目标再定。E(含 D)与 F 的统计已经做了(见下面的统计一节):E 值得形式化,角色定为观察、改参数、
改结果、认领、包住动态范围的观察五种,dsh-remote 的推迟加合并另作第六种或留作声明过的 around;F 缩小为"对象目标的原子 put",不做 mixin 式整体组合。

### 统计:审计插件里的包装目标(2026-12-01)

课题 E、F 的第一步。来源:PRIMITIVES.md 第 2 节、LAYERS.md 2.2 节的清单,与 docs/audit/plugins/ 中所有提到猴补丁、替换方法的条目;
每一条都回到 `D:\dsh-plugins` 下的插件源码核对(版本见表)。只统计"把函数换成自己的函数"的目标;进程级设置
(whale-widget 的 `dns` 解析序、dshmarket 的 undici dispatcher)是值层,不在表内。

| # | 插件(版本) | 目标 | 成组 | 调原函数 | 改参数 | 改结果 | 截住调用 | 源码 |
|---|---|---|---|---|---|---|---|---|
| 1 | dsh-context 0.87.1 | `tools.register`,每个经 `internal/get` 拿到的 `tools` 实例 | 否 | 总是 | 否 | 是:把返回的 disposer 再包一层,用于清掉归因记录 | 否 | `lib/index.js` 函数 `qo` |
| 2 | qqbot 0.5.5 | `userQuestions.ask` | 否 | 非 QQ 会话时 | 否 | 否 | QQ 会话的提问被截走 | `lib/features/question-channel.js:33-50` |
| 3 | mobile-plugin 0.5.97 | `webServer.register`、`registerUpgrade` | 是,2 个 | 不在自己换代时 | 是:每个插件的 handler 都包上在途计数 | 否 | 自己换代期间的登记转进自己的分发表 | `lib/index.js:152-180`,`lib/shell/runtime.js:149-164` |
| 4 | cost-meter 1.9.85 | `ChildProcess.prototype.spawn`(进程全局) | 否 | 总是 | 启动 billion-context 时加 `--import` 与环境变量 | 否 | 否 | `lib/bootstrap.js` 函数 `Ot` |
| 5 | cost-meter 1.9.85 | `web.search`、`web.fetch`,每个 `web` 实例 | 是,2 个 | 总是 | 否 | 否 | 否:`monitor.run` 包住调用的动态范围,只做计量 | `lib/native-search-billing.js:395-420` |
| 6 | cost-meter 1.9.85 | undici 请求对象的 `onData`,每个请求一次 | 否 | 总是 | 否 | 否 | 否:调用前抓取数据 | `lib/native-search-billing.js:206-219` |
| 7 | archive-manager 1.4.1 | `workspaceRegistry` 实例 | 是:36 个方法,外加原型上的 typert 描述符与 `typertRemote` 字段 | 仅 `unarchiveSession` 调原函数 | 否 | `unarchiveSession` 改返回值 | 否 | `lib/workspace.js:1236-1281` |
| 8 | ds-harness-remote 0.6.7 客户端 | `window.fetch` | 否 | 是,改写路由后调用 | 是 | 有响应前检查(`beforeResponse`) | 否 | `dist/client.js:7570-7579` |
| 9 | ds-harness-remote 0.6.7 客户端 | `fileUpload.post` | 否 | 从不 | — | — | 整个换掉 | `dist/client.js:7782-7797` |
| 10 | dsh-pet 0.4.9 客户端 | `commandUi.candidates` | 否 | 总是 | 否 | 是:给菜单行补标题与图标,已有图标时不覆盖 | 否 | `src/client/command-faces.ts:31-64` |
| 11 | dsh-remote 1.3.1 客户端 | `sidebarRight.openTab`、`openTabIn` | 是,2 个 | 是,但可能推迟到镜像列表加载之后 | 是:镜像会话的 `files` 改成 `NATIVE_EXPLORER` | 否 | 推迟期间同一会话又有新调用时,旧调用被丢弃 | `lib/client.js:6543-6575` |

说明:

- 第 7 条的 36 个方法里,对照宿主源码(`D:\deepseek-harness\packages\workspace\workspace\src\index.ts`)只有 `unarchiveSession`
  是覆盖,其余 35 个是**新增**的方法。这正是"把一个子类(mixin)应用到一个现成实例上"。
- 第 3 条对**所有**插件的路由登记都包上计数,源码注释说明原因是"webServer 没有中间件机制"。
- 第 11 条初稿漏掉了:按 `openTab ?=` 检索没有命中,因为替换写在一个按方法名安装的循环里(`sidebar[method] = routed`)。
  审计 `dsh-remote.md` 第 10 行已有这一条。
- cost-meter 客户端会绕过另一个插件装在 `window.__ModuleLoader__` 上的 `load` 包装(审计 `dsh-cost-meter.md` 第 30 行)。
  装这层包装的插件不在 26 个审计对象里,本表不计。

**按角色归类**(一条可以落进多类):

| 角色 | 条目 | 个数 | 在课题 E 中的形式 |
|---|---|---|---|
| 只观察,不改任何东西 | 5、6 | 2 | before/after;第 5 条要包住动态范围,需要一个"环绕但必须调原函数"的观察角色 |
| 改返回值 | 1、7(`unarchiveSession`)、8、10 | 4 | 对结果的变换,按全序依次作用 |
| 改参数 | 3、4、8、11 | 4 | 对参数的变换,按全序依次作用;第 11 条的变换要先异步取镜像列表 |
| 有条件地截住调用 | 2、3 | 2 | "认领"角色:按全序问每层是否认领,第一个认领者处理,都不认领才走基函数;对应 CLOS 的 `or` 组合 |
| 推迟调用并丢弃过时的调用 | 11 | 1 | 五个角色放不下,见下面的结论 |
| 整个换掉 | 9 | 1 | 不是包装,是函数值上的值层(同优先级的两个替换就是值层冲突) |
| 新增成员 | 7 | 1 | 不是层;审计的升级路径是另 provide 一个服务 |

**对课题 E 的结论。** 11 个目标里,只有第 11 条需要接近不受限的 around:它把调用推迟到镜像列表加载之后,推迟期间同一会话的
新调用会让旧调用作废,所以基函数可能不被调用。这是"异步的参数变换"加"按会话只保留最新的一次",
可以作为第六个角色(异步变换,带合并),也可以保留为声明过的 around 逃生口。
除了它、第 9 条(值层)和第 7 条的新增成员(另立服务)之外,其余都能落进五个角色:观察、改参数、改结果、认领、包住动态范围的观察。
这比初稿估计的乐观:初稿说"审计里的包装多数要改参数或返回值",这一点属实,但改参数和改结果都可以做成所有者控制的变换角色,
不必把 `next` 交给层。真正会截住调用的只有"认领",它有明确的语义(第一个认领者),冲突也可以报告(同一请求被两层认领)。
变换角色不可交换,所以全序仍然必要;课题 E 保证的是"基函数总会运行(认领除外),层不能截住别的层",不是可交换。

**对课题 F 的结论。** 成组的有 4 条(3、5、7、11)。第 3、5、11 条各是 2 个方法,组内不互相调用,拆成各方法链上同 `tag` 的层即可,
成组只影响 put 的原子性。第 7 条是唯一真正的 mixin 式成组(大量新增方法加一个覆盖,方法之间经 `this` 互调),
但它的主体是"新增成员",不该做成层。所以课题 F 的收益比预想的小:做成"对象目标 = 若干方法链的原子 put"就够了,
不必引入 mixin 式的整体组合。

## 5. 与其余报告的关系

- [hygiene.md](hygiene.md) 第 1 节第 4 条:那里比较的是"选一个提供者"的并列(OSGi 的 `service.id`、Nix 的 `mkOverride`);
  本文比较的是"排一条链"的并列。两处的结论相同:文献里的决胜键多半是历史,本仓库用规范键。
- [effects-coeffects.md](effects-coeffects.md) 说猴补丁是环境权限与能力逃逸。本文的 1.2 节给出这一判断在工程上的两个
  后果:`mock.patch` 式的错误终态,shimmer 式的撤不掉。
- [retractable-folds.md](retractable-folds.md) 课题 1 讨论值层所有者的增量推导;本文课题 A 的 `wparties` 是同一个折叠上
  多读一项,不改变那里的结论。

## 6. 参考文献

- **[KHHKPG01]** Gregor Kiczales, Erik Hilsdale, Jim Hugunin, Mik Kersten, Jeffrey Palm, William G. Griswold. An Overview of
  AspectJ. ECOOP 2001, LNCS 2072, pp. 327–353。doi:10.1007/3-540-45337-7_18。依据 DBLP 与 Springer 记录;正文未读。
- **[AJ-Guide]** The AspectJ Programming Guide, Appendix B "Language Semantics", "Advice" 一节的 "Advice precedence"
  (eclipse.dev/aspectj/doc/released/progguide/semantics-advice.html)。
- **[Spring-AOP]** Spring Framework 参考文档(7.1.0), Core / AOP / @AspectJ / "Declaring Advice" 的 "Advice Ordering"。
- **[Emacs-Adv]** GNU Emacs Lisp Reference Manual, "Core Advising Primitives"、"Advising Named Functions"。
- **[Emacs-nadvice]** GNU Emacs 源码 `lisp/emacs-lisp/nadvice.el`(emacs-mirror/emacs 的 master,2026-12-01 读):
  `advice--make`、`advice--remove-function`、`advice--add-function`、`advice--defalias-fset`。
- **[CLHS-7.6.6]** ANSI Common Lisp HyperSpec, 7.6.6.2 "Standard Method Combination";
  **[CLHS-7.6.6.1.2]** "Sorting the Applicable Methods by Precedence Order"(lispworks.com 上的 HyperSpec)。
- **[CLHS-defmethod]** HyperSpec, Macro `defmethod`。**[CLHS-remove-method]** HyperSpec, Standard Generic Function `remove-method`。
- **[HCN08]** Robert Hirschfeld, Pascal Costanza, Oscar Nierstrasz. Context-oriented Programming. Journal of Object
  Technology 7(3), pp. 125–151, 2008。doi:10.5381/jot.2008.7.3.a4。正文与附录读过;页码与 doi 依据检索摘要。
- **[CRTR13]** Oscar Callaú, Romain Robbes, Éric Tanter, David Röthlisberger. How (and why) developers use the dynamic
  features of programming languages: the case of Smalltalk. Empirical Software Engineering 18(6), pp. 1156–1194, 2013。
  doi:10.1007/s10664-012-9203-2。会议版 MSR 2011, pp. 23–32。期刊版正文读过;卷期页码依据检索摘要。
- **[Py-mock]** CPython 源码 `Lib/unittest/mock.py`(main 分支,2026-12-01 读),`_patch.__exit__`。
- **[shimmer]** othiym23/shimmer,`index.js` 与 README(GitHub master,2026-12-01 读)。
- **[OTel-shimmer]** open-telemetry/opentelemetry-js,`experimental/packages/opentelemetry-instrumentation/src/shimmer.ts`
  与 `instrumentation.ts`(main 分支,2026-12-01 读)。
- **[Smoosh]** Mathias Bynens. SmooshGate FAQ. Chrome for Developers 博客(developer.chrome.com/blog/smooshgate)。
  依据检索摘要,页面未逐段读。
- **[SBS23]** Mikhail Shcherbakov, Musard Balliu, Cristian-Alexandru Staicu. Silent Spring: Prototype Pollution Leads to
  Remote Code Execution in Node.js. USENIX Security 2023, pp. 5521–5538。依据 USENIX 页面与 DBLP 的检索摘要;正文未读。
- **[MDN-PP]** MDN Web Docs, "JavaScript prototype pollution"(Web/Security/Attacks/Prototype_pollution),
  "Lock down built-in objects" 一节。
- **[Ruby-Ref]** Ruby 文档, `doc/syntax/refinements.rdoc`(docs.ruby-lang.org/en/master)。读了动机一段;多个 refinement
  作用于同一类时的查找次序没有读到。
- **[Ruby-Module]** Ruby 文档, `Module` 类(docs.ruby-lang.org/en/master/Module.html)的方法索引。`prepend` 多个模块时的次序
  没有核对。
- **[BSR04]** Don Batory, Jacob Neal Sarvela, Axel Rauschmayer. Scaling Step-Wise Refinement. IEEE Transactions on Software
  Engineering 30(6), pp. 355–371, 2004。doi:10.1109/TSE.2004.23。依据检索摘要;第二作者全名未核对。
- **[ALMK08]** Sven Apel, Christian Lengauer, Bernhard Möller, Christian Kästner. An Algebra for Features and Feature
  Composition. AMAST 2008, LNCS 5140, pp. 36–50。doi:10.1007/978-3-540-79980-1_4。依据检索摘要;"结合不交换"依据二手转述。
- **[SBBDT10]** Ina Schaefer, Lorenzo Bettini, Viviana Bono, Ferruccio Damiani, Nico Tanzarella. Delta-Oriented Programming of
  Software Product Lines. SPLC 2010, LNCS 6287。doi:10.1007/978-3-642-15579-6_6。书目依据检索摘要;正文未读,`after`
  子句依据 [SD10] 第 5 节的转述。
- **[SD10]** Ina Schaefer, Ferruccio Damiani. Pure Delta-oriented Programming. FOSD 2010(Eindhoven, 2010-10-10), ACM。
  正文读过;页码未核对。
- **[CKMR03]** Muffy Calder, Mario Kolberg, Evan H. Magill, Stephan Reiff-Marganiec. Feature interaction: a critical review and
  considered forecast. Computer Networks 41(1), pp. 115–141, 2003。doi:10.1016/S1389-1286(02)00352-3。依据 Stirling 大学
  存储库记录;有的来源记为 2002。正文未读。
- **[DFS02]** Rémi Douence, Pascal Fradet, Mario Südholt. A Framework for the Detection and Resolution of Aspect
  Interactions. GPCE 2002, LNCS 2487, pp. 173–188。doi:10.1007/3-540-45821-2_11。依据检索摘要。
- **[Nix-modules]** nixpkgs `lib/modules.nix`(master,2026-12-01 读):`mkOrder`、`mkBefore`、`mkAfter`、`defaultOrderPriority`、
  `sortProperties`。
- **[Nix-sort]** Nix 参考手册 2.24, Built-in Functions, `builtins.sort`("稳定排序")。

1.5 节补充的条目(2026-12-01):

- **[CLHS-7.6.6.4]** ANSI Common Lisp HyperSpec, 7.6.6.4 "Built-in Method Combination Types"。
  http://www.lispworks.com/documentation/HyperSpec/Body/07_ffd.htm 。已读。
- **[CLHS-dmc]** HyperSpec, Macro `define-method-combination`(`:operator`、`:identity-with-one-argument`、`:order`;
  同角色同特化子且次序有影响时报错)。https://www.lispworks.com/documentation/HyperSpec/Body/m_defi_4.htm 。已读。
- **[CLHS-rm]** HyperSpec, Standard Generic Function `remove-method`。已读。[CLHS-defmethod] 见上,已读"替换"一句。
- **[AMOP]** Gregor Kiczales, Jim des Rivières, Daniel G. Bobrow. *The Art of the Metaobject Protocol*. MIT Press, 1991。
  ISBN-10 0262610744 见于镜像站的链接;出版社与年份未在所读页面上核对。
- **[AMOP-6]** AMOP 第 5、6 章的在线镜像:https://clos-mop.hexstreamsoft.com/generic-functions-and-methods/ 与
  https://clos-mop.hexstreamsoft.com/concepts/ 。已读 `add-method`、`remove-method`、`compute-discriminating-function`、
  `compute-effective-method` 与依赖维护协议的条文;`update-dependent` 本身的条文没有逐字读到。镜像中 Strandh 的评注不算规范正文。
- **[FFF06]** Matthew Flatt, Robert Bruce Findler, Matthias Felleisen. Scheme with Classes, Mixins, and Traits
  (invited tutorial). APLAS 2006。书目据本地 Racket 9.3 Guide 的参考文献;正文读本地 PDF。
- **[GFF04]** David S. Goldberg, Robert Bruce Findler, Matthew Flatt. Super and Inner—Together at Last! OOPSLA 2004,
  pp. 116–129, ISBN 1-58113-831-8。DOI 未核对;正文未读,依据 Racket 文档与 [FFF06] 的转述。
- **[Racket-Guide-13]**、**[Racket-Ref-6.6]**、**[Racket-Ref-6.12]** Racket 9.3 本地文档:Guide 第 13 章 "Classes and Objects",
  Reference 6.6 "Traits"、6.12 "Surrogates"。已读。Swindle 的 `tiny-clos.rkt` 同为本地 9.3 发行版中的源码。
- **[Rid26]** François-René Rideau. *Lambda: the Ultimate Object — Object Orientation Elucidated*. 书稿,2026-09-04 版,
  作者注明仍在写作中。读本地 PDF 第 9.2 节。
- **[CH05]** Pascal Costanza, Robert Hirschfeld. Language Constructs for Context-oriented Programming: An Overview of ContextL.
  DLS 2005。作者版 PDF 见 HPI 网站;只核对了题目与会议,正文中层次序的措辞未读,DOI 未核对。
- **[IHM12]** Atsushi Igarashi, Robert Hirschfeld, Hidehiko Masuhara. 关于动态层组合的 FOOL 2012 论文
  (https://prg.is.titech.ac.jp/papers/pdf/fool2012.pdf)。题目未逐字核对;"最后激活的层覆盖先激活的"依据检索摘要。

未核实条目:无整条未核实。只核对了书目、正文未读的:[KHHKPG01]、[SBS23]、[SBBDT10]、[CKMR03]、[DFS02]、[BSR04]、
[ALMK08];[Smoosh] 依据检索摘要。"没有找到专门的猴补丁经验研究"是检索结果的陈述,不是文献不存在的证明。
