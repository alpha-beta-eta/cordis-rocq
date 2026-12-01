# 分层的文献定位:advice、猴补丁与特性组合

2026-12-01。对照对象:[docs/LAYERS.md](../docs/LAYERS.md)、[`theories/Services/Layer.v`](../theories/Services/Layer.v)、
[`edsl/runtime/layers.js`](../edsl/runtime/layers.js)。对照的特征:F5(共享服务)、F9(合流)、F10(热重载)。
文中 Rocq 名字都在 `theories/Services/` 下 grep 过。

不重复的部分:Nix `mkOverride`、CSS 层叠与"冲突作为值"见 [hygiene.md](hygiene.md) 第 1、3 节;Rewind 与可撤回折叠见
[retractable-folds.md](retractable-folds.md);处理器读法见 [recheck.md](recheck.md) 第 2 节与 LAYERS.md 第 10 节;
Erlang 热加载与 DSU 见 [components-dsu.md](components-dsu.md) 1.6 节。

简短的回答:

1. **advice 的次序大多依赖历史,分层不依赖。** Emacs `nadvice` 的 `depth` 相同时"最近加的在最外层";AspectJ 与
   Spring AOP 对互不相关的切面规定次序"未定义";Nix `mkOrder` 并列时按定义次序(稳定排序)。分层用 `(prio, tag, seq)`
   全序,`chain_perm` 保证链只取决于层的多重集。三者里只有 CLOS 的标准方法组合与分层同类:次序由特化子与类优先
   列表决定,与定义先后无关。
2. **撤掉中间一层:Emacs 与 CLOS 精确,猴补丁不精确,而且有两种不精确。** `remove-function` 在链上任意位置删掉
   一项再重建链,`remove-method` 删一个方法,都与分层撤层同类。猴补丁的两种工程实现正好落在 `layer_vs_store` 的两侧:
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
| CLOS `defmethod` 同键替换 | 无 | — | 分层没有"同键覆盖";同一组件对同一目标的多次 put 都保留 |
| CLOS `remove-method` | 撤层 | 精确 | 删掉一个方法后,有效方法从剩下的方法重新计算 |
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
2. **乱序撤销的精确性有对照定理。** Emacs、CLOS 的删除也精确,但没有人把它与"写回旧值"并列陈述。`layer_vs_store`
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

- **目标。** 把 DOP 的局部 unambiguity 搬过来,作为诊断而不是错误:同一目标上,同一 `prio` 有来自不同 `tag` 的包装层时,
  所有者报告"这几层的次序由标记决定"。
- **做法。** 在 `Layer.v` 加 `wparties s x`:`chain s x` 中与另一层同 `prio`、不同 `tag` 的层,按 `ele` 排序。照 `eff_perm`
  的第二部分证 `wparties_perm`(用 `isort_perm_eq`)。`layers.js` 的 `state()` 加一项 `ties`,对拍里与抽取的 `wparties` 比较。
  若某个目标声明自己的包装两两可交换(例如只做计数的观测包装),可以在端口表的 `layer` 里写 `commute: true` 关掉报告,
  这正是 DOP "兼容即可交换" 的另一面。
- **预期产出。** 一条小引理,一项运行时诊断,一个对拍断言。
- **风险。** 低。报告可能很吵:所有包装都不写 `prio` 时都在 0 上并列。可以只在不同 `tag` 时报,同一组件内部的并列
  由 `seq` 决定,本来就是作者写下的次序。
- **工作量。** 小。

### 课题 B:相对优先级声明作为 `prio` 的来源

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

### 排序建议

先做 A:几乎零成本,补上 3.2 第 3 条,也能用现有对拍检验。C 有现成的动机(L4 的发现),可以只写设计说明。B、D
都等真实宿主上出现更多包装目标再定。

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

未核实条目:无整条未核实。只核对了书目、正文未读的:[KHHKPG01]、[SBS23]、[SBBDT10]、[CKMR03]、[DFS02]、[BSR04]、
[ALMK08];[Smoosh] 依据检索摘要。"没有找到专门的猴补丁经验研究"是检索结果的陈述,不是文献不存在的证明。
