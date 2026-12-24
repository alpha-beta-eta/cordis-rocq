# 键的卫生:宏卫生、模块系统与依赖注入的作用域

2026-11-30。对照对象:[keys/](../../keys/README.md) 扩展,原则 K1–K6 见 [keys/DESIGN.md](../../keys/DESIGN.md) 0.3 节;
贡献键见 [docs/extensions/CONTRIB.md](../extensions/CONTRIB.md)。对照的特征:F4(依赖声明)、F5(共享服务)、F6(父子 fiber)、
F9(合流)。文中 Rocq 名字都在 `keys/theories/`(贡献键在 `theories/Services/`、`theories/Ext/`)下 grep 过。

本文不重复 [components-dsu.md](components-dsu.md) 已经讲过的 OSGi DS 的 static/greedy/reluctant 与 DI 的静态装配,
只补那里没有的部分:可见性、导出、多提供者的选择。

简短的回答:

1. **宏卫生。** 有一处精确对应,一处只是形似。精确的是"按实例改名":`Scoped.lift` 把 `PProvide x` 写到键
   `(scope, x)`,这与 KFFD 给每次展开引入的名字打时间戳是同一个做法;`Local x` 取最近祖先,正是 Flatt 的
   sets of scopes 在"候选的作用域集合构成一条链"时的特例。形似的是"词法":作用域是运行时 spawn 树,
   组件的私有依赖由 spawn 处的祖先决定,而不是由组件定义处决定。按宏卫生的标准,这是动态作用域
   (像 `parameterize`、隐式参数、React context),不是引用透明。
2. **模块系统与 OSGi。** K1/K2(默认私有、显式导出)几乎每个模块系统都有:OSGi 的 private package、JPMS 的
   `exports`、Guice 的 `PrivateModule`。K3(按实例)只在 ML 生成式函子、Guice private module、npm 嵌套目录里
   有近似物。K4 是这里与文献分开最明显的一条:OSGi 规范原文规定,`service.ranking` 并列时取 `service.id`
   最小者,即最早注册者;包的导出者并列时取 bundle id 最小者。两者都依赖安装与注册的历史,不满足
   "只取决于候选集合"。
3. **依赖注入。** Guice 的 `PrivateModule` 加 `expose` 与 K1、K2、K3 逐条吻合,但作用域是静态的模块安装,
   不是运行时实例。Guice 的子注入器规定"一个键不能同时被注入器和它的祖先绑定",即禁止遮蔽;keys 允许遮蔽。
   DESIGN 第 4 节待定问题 1 正好是这个选择。
4. **冲突作为值。** 文献里"按优先级取最高、与次序无关"的代表是 Nix 模块系统的 `mkOverride`:并列的定义全部
   保留,值相同就合并,值不同就报错。Spring 的按类型自动装配明说歧义"不会被任意地消解",也报错。
   CSS 层叠与 OSGi 都用出现次序或注册次序决胜。把并列当作"依赖者等待、候选变化后自行恢复"的值,我们在
   检索到的系统里没有找到先例;最接近的是 OSGi DS 对"没有候选"的处理(引用未满足,组件不激活)。
5. **对象能力。** K5(依赖必须声明)就是"没有环境权限":fiber 的 `env` 与 `sel` 是它能触及的全部服务键,未声明
   的名字只落到自己的作用域(`keyof`)。Rees 的 W7 与 Miller 的论文给的是同一个原则。

## 1. 领域概览

### 1.1 宏卫生

- **KFFD [KFFD86]** 提出卫生条件:展开引入的绑定不捕获用户写的引用。算法给每一步展开引入的标识符打时间戳,
  展开完再按戳改名。**Clinger 与 Rees [CR91]** 把它改成线性时间,并处理局部宏对词法变量的引用透明。
  **Dybvig、Hieb、Bruggeman [DHB92]** 的 `syntax-case` 用带标记与替换的语法对象表示,同时允许受控地破坏卫生
  (`datum->syntax`)。
- **卫生的两半。** 一半是"不捕获":宏引入的绑定不抓住用户的引用;另一半是"引用透明":宏模板里的自由
  标识符指向宏**定义处**的绑定,而不是使用处的。下文对照时分开看这两半。
- **Flatt [Fla16]** 不再用改名,而是让每个标识符带一个作用域集合。引用 `x` 的绑定,是那些作用域集合是
  引用集合子集的绑定里**最大的**那个;若候选中没有一个包含其余全部,引用就是**有歧义的**,作为表达式解析
  时报语法错误 [Racket-Ref]。较大的集合遮蔽较小的集合。
- **把卫生当规格。** Herman 与 Wand [HW08] 指出,卫生一直只是一个算法:常识说卫生就是保持 α 等价,但
  Scheme 的 α 等价又要展开之后才有定义。他们给宏加上**绑定规格**,作为宏接口的一部分,于是 α 等价可以
  脱离展开来定义,再把卫生作为合流的推论证明。Adams [Ada15] 用名义逻辑给出另一种形式定义。

### 1.2 模块系统

- **ML 模块。** MacQueen [Mac84] 的结构与签名;签名匹配(sealing)隐藏签名之外的成分。F-ing modules [RRD14]
  把它翻译到 System Fω,生成式函子每次应用都产生新的抽象类型。MixML [DR08] 与 Backpack [KDPM14] 把
  "需要的模块"写成待填的洞,在链接时按名字填上。
- **JPMS。** 只有 `exports` 的包对别的模块可见;模块要先 `requires`(读)对方。若两个以上的模块向同一个
  读者导出同名的包,解析失败 [JPMS-Pkg]。
- **OSGi 模块层。** 不导出也不导入的包称为私有包 [OSGi-Core 3.7.1]。导入由解析器连到一个导出者;有多个
  导出者时依次偏好:已解析的、版本更高的、**bundle id 更小的** [OSGi-Core 3.8]。
- **OSGi 服务层。** 同一接口多个服务时,`getServiceReference` 返回 `service.ranking` 最高者;排名并列时返回
  `service.id` 最小者,规范括注"即最先注册的服务" [OSGi-Core 5.2.8]。`service.id` 按注册时间递增分配,从不
  重用 [OSGi-Core 5.2.5、5.2.6]。DS 的一元引用用同样的规则选绑定的服务 [OSGi-DS 112.3.5]。
- **npm/Node。** `require` 从当前目录的 `node_modules` 起逐级向上找 [Node-Mod];不同版本可以嵌套在各自
  依赖者的 `node_modules` 下,相同版本尽量提升共享 [npm-Folders]。

- **Racket 类成员的外部名(补注,2026-12-01)。** 类成员有内部名与外部名:内部名是词法的;外部名默认全局,`send`、
  `new` 与成员定义都按外部名匹配,所以两个 mixin 偶然同名就会撞上。`define-member-name` 可以把外部名绑定到
  `generate-member-key` 生成的键,于是这个名字只在那个词法范围内可用,相当于把包级私有推广到任意词法范围
  (本地 Racket 9.3 Guide 13.3、13.6 节)。这与 K1、K2 方向相反(默认全局,显式私有),手段与 keys 相同:
  名字解析到一个可以私有生成的键,`(n, x)` 对应生成的成员键。参数化 mixin(Guide 13.7.3)把成员键当参数传入,
  是"按实例改名"在类层面的形式。

### 1.3 依赖注入的作用域

- **Guice 子注入器** [Guice-Inj]:父注入器的绑定对子注入器可见,子的对父不可见;"一个键不能同时被注入器与它
  的某个祖先绑定",即时(just-in-time)绑定也算在内;子注入器的即时绑定尽量建在祖先里。
- **Guice `PrivateModule`** [Guice-PM]:配置默认对外隐藏,只有显式 `expose` 的绑定对其他模块和注入器可见。
  私有模块里的单例在它的环境中唯一,另一个私有模块里同一类型的绑定得到另一个实例。同一注入器里同一个键
  有两个绑定是创建期错误 `BINDING_ALREADY_SET` [Guice-Wiki]。
- **Dagger 子组件** [Dagger-Sub]:子组件继承并扩展父组件的对象图,解析时在自己和各级祖先里找;父组件不能依赖
  子组件的绑定,兄弟子组件之间也不能。
- **Spring 层次上下文**:`HierarchicalBeanFactory` 有父工厂,`containsLocalBean` 只看本层 [Spring-HBF]。按类型
  自动装配时,单值依赖若有多个候选,"这种歧义不会被任意地消解",抛异常,除非标了 `primary` [Spring-Autowire]。

### 1.4 动态绑定与对象能力

- **动态绑定。** 隐式参数 [LSML00] 在静态类型里提供动态作用域的变量;Kiselyov、Shan、Sabry [KSS06] 讨论动态
  绑定与定界控制的交互。React 的 `useContext` 取调用组件之上**最近的** provider [React-Ctx]。这些都是"沿运行时
  调用或组件树向上找最近绑定"。
- **对象能力。** Rees [Ree96] 的安全内核:每个主体有自己的求值环境,环境决定能拿到哪些对象引用,保护主要由
  环境怎样构造来控制。Miller [Mil06] 系统阐述了没有环境权限(ambient authority)的组合。

### 1.5 冲突的消解

- **Nix 模块系统** [Nix-Prio]:定义带优先级(数值小者优先,默认 100,`mkForce` 为 50,`mkDefault` 为 1000);不是
  最高优先级的定义全部丢弃。最高优先级上的定义全部保留,交给选项类型合并 [Nix-Modules];对要求唯一值的类型,
  `mergeEqualOption` 在值都相等时取这个值,不等时报"conflicting definition values" [Nix-Options]。
- **CSS 层叠** [CSS-Cascade 6.1]:依次比较来源与重要性、上下文、特异性,最后是出现次序,"文档次序中最后的
  声明胜出"。
- **Debian alternatives** [UA-Man]:自动模式下链接组指向优先级最高的候选;手册没有规定并列时选谁。

## 2. 对照表

"精确"指同一个数学对象,"近似"指结构相同、条件不同,"形似"指只有名字或直觉相近。

| 领域概念 | keys/ 中的对应 | 程度 | 说明 |
|---|---|---|---|
| KFFD:展开引入的名字按展开步改名 | `Scoped.lift`:`PProvide x` 写 `(scope x, x)`;`keyof` | 精确 | 两边都是"名字 × 新鲜标记"。KFFD 的标记是展开步的时间戳,这里是规范路径 `Rt`/`Sp j`/`Re i t` |
| 时间戳的新鲜性 | `SI` 的 `si_uniq`(在场 fiber 作用域两两不同);`spawn_ok`、`insert_enabled` | 精确 | 同一件事:标记不重复,改名后不撞 |
| KFFD 每步展开一个新戳 | `X-React` 先用父 fiber 的 `tick` 盖戳再反应 | 近似 | 都是运行到这里才发新戳。反应的戳是运行时名字,两次调度不同,见 3.1 |
| 卫生的"不捕获" | K1、K3;`provide_self`、`conflict_scope`;贡献键的 `private_isolated` | 精确 | 别的 fiber 的同名私有提供不会被我的依赖解析到,我的也不会被它们的解析到 |
| 卫生的"引用透明"(定义处的绑定) | 无 | — | 组件定义在全局组件表里,没有定义处环境;`Local x` 由 spawn 处的 `child_env` 决定 |
| sets of scopes:取最大的子集 | `Local x`:`assoc_or y (env x)`,`env` 近者在前 | 精确(特例) | fiber 的祖先作用域是路径的前缀,构成一条链,所以"最大的子集"总是唯一的,即最近祖先。歧义在链上不会出现 |
| sets of scopes:歧义(候选不可比) | 导出名的并列:`select = None`、`tied = true` | 近似 | 都是"没有唯一最好者就不解析"。Racket 按集合包含比较、报语法错误;这里按优先级比较、依赖者等待 |
| 较大集合遮蔽较小集合 | 近者遮蔽远者;`ScopedLexicalExamples.rekeying_preserves_near_and_far_captures` | 精确 | 同一条规则 |
| Herman–Wand 的绑定规格 | 组件声明 `xprivs`、`xexports`、`xdeps`(`Local`/`Global`) | 近似 | 都把"绑定结构"放进接口。差别:HW 由此定义 α 等价并证明卫生;keys 没有陈述"私有名改名不变"的定理,见课题 1 |
| HW:卫生是合流的推论 | `kselect_confluence`、`kspawn_confluence` | 形似 | keys 的合流说的是调度无关,不涉及名字;keys 的"不捕获"由不变式 `SI` 给出,与合流无关 |
| `datum->syntax`(有意破坏卫生) | K2 的导出 | 形似 | 导出是声明的、对整个名字空间可见,更像模块的 `provide`。真正对应"绕过卫生"的是 Cordis 的 `ctx.get` 任意读取(差异 m) |
| 动态绑定、隐式参数、React context | `Local x` 沿父链取最近祖先 | 近似 | 同一种"沿运行时树取最近"。差别:keys 的 spawn 边在组件表里静态声明(`KSpawns`),可能的祖先链可以枚举,见 3.1 |
| ML sealing | K1/K2:`xprivs` 与 `xexports` 分开 | 近似 | sealing 隐藏的是类型与值,keys 隐藏的是运行时键;keys 没有类型层面的抽象 |
| 生成式函子:每次应用新的抽象类型 | K3:同一组件两个实例的私有键不同;`Examples.v` 的两个实例 | 近似 | 都是"同一份定义,多次实例化互不相干"。实例身份在 keys 里由编排给出的 `xinst` 与路径决定 |
| MixML/Backpack 的洞与链接 | `Global x` 依赖在 `X-Begin` 时解析 | 形似 | 都按名字把需要的与提供的连起来;Backpack 在编译期链接,keys 在运行时随候选变化重绑 |
| JPMS `exports`、`requires` | K2、K5 | 近似 | 静态、按模块;没有实例 |
| JPMS:两个模块向同一读者导出同名包则失败 | K4 | 形似(结论相反) | JPMS 把冲突当解析错误,没有优先级 |
| OSGi 私有包 / `Export-Package` | K1/K2 | 近似 | 包级别,按 bundle,不按实例 |
| OSGi 包导出者的偏好(版本,再 bundle id) | `select`(优先级唯一最高者) | 近似 | 第一层相同(取最好者);并列时 OSGi 按 bundle id(安装次序)决胜,keys 谁都不选 |
| OSGi `service.ranking`,并列取最小 `service.id` | `select`、`tied`;`select_perm` | 近似,并列处相反 | OSGi 的结果依赖注册历史;keys 只依赖候选列表的排列类(`select_perm`),因此能有 `kselect_confluence`、`kdynamic_confluence` |
| npm 逐级向上找 `node_modules` | `Local x` 找最近祖先 | 精确(结构) | 同一个"最近祖先"规则,一边在文件树上,一边在 fiber 树上 |
| npm 嵌套不同版本 | K3 | 近似 | 每个子树有自己的副本;npm 按版本区分,keys 按实例区分 |
| Guice 子注入器:父对子可见,子对父不可见 | K1:私有键只在子树可见 | 精确(方向) | 同一个可见方向 |
| Guice:键不能同时被注入器与祖先绑定 | keys 允许遮蔽 | 相反 | 见 3.3 与课题 3 |
| Guice `PrivateModule` + `expose` | K1 + K2;`xprivs`/`xexports` | 精确(静态部分) | 默认隐藏、显式暴露,逐字对应 |
| Guice:私有模块里的单例在其环境中唯一 | K3 | 近似 | Guice 的"环境"是模块安装,静态;keys 是 fiber 实例,运行时产生 |
| Dagger 子组件:继承父图,兄弟互不可见 | K1;`env` 只含祖先的私有名 | 精确(静态部分) | 同上 |
| Spring:单值依赖多候选时抛异常,除非 `primary` | K4 | 形似 | 都与次序无关;Spring 是失败,keys 是等待 |
| 无环境权限(Rees、Miller) | K5;`keyof` 未声明的名字只落到自己的作用域 | 近似 | keys 在模型里做到了;Cordis 的 `ctx.get` 没有做到。keys 不讨论引用能否被传递出去 |
| Nix `mkOverride`:取最高优先级;并列值不同报错 | K4;`select` | 近似 | 都只依赖定义的集合。差别:Nix 值相等的并列合并成一个,不同则失败;keys 按提供者计,两个导出者总是不同,并列即不解析 |
| CSS 出现次序决胜 | 无 | 相反 | 次序依赖,正是 K4 排除的 |
| alternatives 自动模式取最高优先级 | `select` 加改绑(`Examples.single_leaves`) | 近似 | 都是候选变化后自动改指向;alternatives 的并列未规定 |

## 3. 差异

### 3.1 作用域是运行时 fiber 树:"词法"在哪个意义上成立

DESIGN 1.2 说 `Local x` "是词法作用域"。这在 fiber 树上成立:沿 fiber 的父链取最近的提供者,与 Flatt 的规则
在链上的特例一致。但从组件的代码看,同一个组件被两个不同的祖先 spawn 时,`Local x` 解析到不同的提供者
(`ScopedLexicalExamples.children_capture_disjoint_ancestors`)。宏卫生的"引用透明"要求的恰恰相反:模板里的
自由名字由定义处决定。所以按宏卫生的标准,keys 的私有依赖是**动态作用域**,与 `parameterize`、隐式参数、
React context 同类。CONTRIB.md 第 1 节把 `ctx.provide` 比作 `parameterize`,这个说法比"词法"更准确。

但它又不是一般的动态作用域:spawn 边在组件表里静态声明,一个组件可能出现在哪些祖先链下是可以枚举的。
`ScopedLexicalRank.v` 正是这样做的:`ContextOf` 枚举每个组件的祖先上下文,`rekey_table` 为每个上下文造一份
改名后的副本,再在副本上用原来的秩与终止定理。这相当于把动态绑定按调用上下文**展开成词法绑定**,与宏展开
产生改名副本是同一种手法。所以更准确的说法是:"在 fiber 树上是词法的,对组件代码是动态的,但上下文可以
静态枚举。"`ScopedLexicalExamples.unqualified_rank_is_impossible` 说明不展开就不行:按原始名字排秩会出现环。

反应子 fiber 是例外:作用域段 `Re i t` 里的 `t` 是运行时名字,两次调度不同。这对可见性没有影响(只用作新鲜
标记),但凡是想"按作用域给候选排个确定次序"的规则,都会被它破坏,见 4.2。

### 3.2 并列:OSGi 选最早者,keys 谁都不选

OSGi 在三处(服务查找、DS 一元引用、包导出者)都用"最早注册/安装者"决胜。这保证了**可用性**:只要有候选
就有结果。代价是结果依赖历史:同样的一组 bundle,安装次序不同,或者某个服务注销后重新注册(拿到更大的
`service.id`),绑定就不同。这类历史依赖正是 components-dsu.md 所说 reluctant 策略破坏合流的同一类原因。

keys 选了相反的一边:并列时谁都不生效,依赖者等待(`ScopedProgress.bt_none_reason` 把它列为等待的两种原因
之一),由 `tied` 报告。换来的是 `select_perm`(只依赖候选的排列类),以及由此得到的 `kselect_confluence`、
`kdynamic_confluence`、`kstatic_assembly`。代价是可用性:两个同优先级的导出者同时在场时,依赖者一个也拿不到。

这里有一个文献没有、keys 也没有明说的中间选项:**用与历史无关的键决胜**。K4 只要求"只取决于候选集合",
并不要求并列时谁都不选。若候选带一个稳定的标识(例如编排给出的实例 id `xinst`),按它决胜仍然只取决于
候选集合,同时恢复了可用性。CONTRIB 的链就是这样做的:按 `(prio, tag, seq)` 全序排(`chain_perm`)。
OSGi 的问题不在于"并列时也选一个",而在于决胜键 `service.id` 是注册次序。

**补注(复核时加)。** 这里要分清两种"历史"。`service.id` 按**注册**时间递增,注册发生在组件激活时,激活的先后
取决于调度,所以它确实破坏合流。bundle id 按**安装**次序递增,安装是编排输入;实例 id `xinst` 同样由插入次序给出。
合流比较的是"同样的输入、不同的调度",所以按 bundle id 决胜和按 `xinst` 决胜处在同一位置:都与调度无关,
都随输入的次序而变。因此 OSGi 包导出者的决胜规则(Core 3.8)并不违反 K4 的本意,违反的只有服务查找与 DS 一元引用
所用的 `service.id`。结论第 2 条把两者并列,应按本段理解。

### 3.3 遮蔽

| 系统 | 子作用域能否重新绑定祖先已有的名字 |
|---|---|
| 宏卫生、sets of scopes | 能,较大(较近)者遮蔽 |
| npm | 能,子树里嵌套另一个版本 |
| Dagger 子组件、Spring 层次上下文 | 本文未核对 |
| Guice 子注入器 | 不能:"一个键不能同时被注入器与它的祖先绑定" |
| keys | 能,最近祖先(`rekeying_preserves_near_and_far_captures`) |

Guice 禁止遮蔽的理由之一是即时绑定会建在祖先里:允许遮蔽时,子注入器拿到哪个绑定取决于祖先里是否已经
有人先触发了即时绑定。keys 没有即时绑定,`Local x` 的解析只读 `env`,`env` 在 spawn 时定下,不随别的 fiber
的行为变化,所以这一条理由在 keys 里不成立。

### 3.4 静态与运行时

模块系统和 DI 容器(Guice、Dagger、Spring、JPMS、Backpack)都在装配时或编译时一次性解析,失败就是装配失败。
keys 的导出名在运行时随候选的出现、消失、优先级变化而改变解析(`X-Divert`/`X-Leave` 改绑),所以"冲突"
不是一次性的判定,而是一个随时间变化、会自行消失的状态。OSGi 服务层是文献里唯一同样动态的,但它在并列处
用历史决胜,见 3.2。

### 3.5 keys 有而这些领域没有的

- **保守性定理**(K6,`ScopedCons.sim_back`/`sim_fwd`、`back_run`/`fwd_run`):全部导出、没有私有依赖时与核心
  逐步对应,只在三处分开。宏卫生里的对应说法是"没有宏的程序展开后不变",是平凡的;模块系统里我们没有
  看到"加上模块边界之后,没有用到边界的程序意义不变"这样的逐步模拟定理。
- **私有依赖是真依赖**:`Local x` 进了依赖者集合,守卫 `held` 让父 fiber 等子 fiber 退出后才撤销服务
  (DESIGN 1.5)。Guice、Dagger 的作用域只管可见性,不管生命期次序。

### 3.6 这些领域有而 keys 没有的

- **类型层面的抽象**(sealing、生成式函子的抽象类型):keys 只隐藏键,不隐藏服务值的表示。
- **α 等价的定理**(Herman–Wand、Adams):"私有名字换个名字,行为不变"。keys 证明了不冲突(`conflict_scope`、
  `provide_self`),没有证明名字无关。
- **冲突各方的列表**:Racket 的歧义错误、Nix 的报错都列出参与者;keys 的 `tied` 只是布尔值。贡献键已经有
  `parties`(`parties_perm`),keys 还没有。

## 4. 候选课题

### 课题 1:私有名的 α 不变(卫生的规格)

- **目标。** 按 Herman–Wand 与 Adams 的思路,把"插件不需要起全局唯一的名字"(DESIGN 第 3 节)陈述成定理:
  对组件 `c` 的私有名 `x` 与它子树中解析到它的 `Local x` 一并改名为 `x'`,改名前后的执行逐步对应,导出名的
  解析与并列不变。
- **做法。** 照 `ScopedCons.v` 的写法:定义改名 `ρ` 作用在组件表与状态上,证 `kstep` 与 `ρ` 交换。关键是
  `keyof` 与 `child_env` 在改名下的行为。若有 `Local x` 由于遮蔽解析到更远的同名祖先,改名会改变捕获,
  所以前提要写成"改名不引入新的遮蔽",这正是 α 等价里的避免捕获条件。
- **预期产出。** 一个 `ScopedAlpha.v`,加一个反例说明避免捕获条件不能去掉。
- **风险。** `ScopedCons.v` 有两千多行;本课题的对应关系更简单(同构而非投影),但仍要逐条处理
  撤销项与视图。
- **工作量。** 中。

### 课题 2:历史决胜破坏合流的反例,以及与历史无关的决胜

- **目标。** 给 DESIGN 待定问题 2 以文献依据。一半是反例:把 `select` 改成 OSGi 的规则(并列取最早注册者,即 `service.id` 最小者),
  构造同一编排输入下的两种调度,两个导出者激活(即注册)的先后不同,终态解析不同,说明 `kdynamic_confluence` 对 OSGi 的规则不成立。另一半
  是正例:并列按根作用域的实例 id 决胜,`select_perm` 与合流仍然成立。
- **做法。** 反例在 `Examples.v` 风格下计算验证即可。正例要处理 3.1 末尾的问题:反应子 fiber 的作用域含运行时
  名字,按作用域决胜对它不稳定。可以只对根作用域按 `xinst` 决胜,其余仍然并列不解析;或者要求导出者都是根
  fiber 或 spawn 出的子 fiber。
- **预期产出。** 一个反例文件,一段写进 DESIGN 第 4 节的结论;若正例成立,给 Cordis 的建议改为"并列时按实例 id
  决胜,并报告"。
- **风险。** 正例需要重走 `ScopedSpawn.select_corr` 的排列论证,决胜键在两次执行中要对应。
- **工作量。** 反例小,正例中。

### 课题 3:遮蔽的取舍(DESIGN 待定问题 1)

- **目标。** 决定 `Local x` 是允许遮蔽还是要求唯一提供者。
- **文献。** 宏卫生、npm 允许;Guice 禁止,理由是即时绑定使遮蔽依赖历史(3.3)。keys 没有即时绑定,这条理由
  不成立,所以从文献看允许遮蔽是站得住的。
- **做法。** 不改演算;在 EDSL 分析器(`edsl/racket/sym.rkt`)里加一个警告:某条 spawn 路径上 `Local x` 有多于一个
  祖先提供 `x`。这对应 Racket 里"遮蔽合法、但 lint 可以提示"的做法。
- **工作量。** 小。

### 课题 4:冲突各方

- **目标。** `tied` 从布尔值改为冲突各方的列表,只取决于候选集合。
- **做法。** 照 `ContribOrder.parties` 与 `parties_perm`:最高优先级的候选按作用域上的全序排好。合流定理里的
  "并列相同"随之加强为"冲突各方相同"。
- **依据。** Racket 的歧义错误、Nix 的冲突错误都列出参与者;keys 的诊断是给用户看的,只有一个布尔值不够。
- **风险。** 与课题 2 相同:反应子 fiber 的作用域在两次执行中不同,"各方相同"只能按对应关系陈述。
- **工作量。** 小到中。

### 给 Cordis 的建议的文献依据

| DESIGN 第 3 节的建议 | 文献依据 |
|---|---|
| 私有键按实例分作用域,相当于自动 `isolate` | Guice `PrivateModule` 的单例按环境唯一;ML 生成式函子;KFFD 的改名 |
| 导出名冲突时不抛错,按优先级定一个,并列时不生效并报告 | 优先级取最高:Nix、OSGi、alternatives。并列与次序无关:Nix、Spring(都报错)。OSGi 的历史决胜是反面例子(3.2) |
| `ctx.get` 只能读声明过的依赖 | 无环境权限 [Ree96, Mil06];JPMS 要先 `requires` |
| 子插件读父插件服务要写 `local:` | Dagger 子组件、Guice 子注入器都在声明中说明从祖先取;React context 不要求声明,是反面 |
| 迁移:旧插件全部视为导出、优先级相同 | 注意:按 K4,旧插件里现有的重名(如 `dshRemote`)迁移后成为并列,依赖者等待,行为与现在不同。若采纳课题 2 的实例 id 决胜,迁移后仍有结果 |

## 5. 参考文献

核实方式:作者、题目、会议或期刊、年份经网络检索(DBLP 镜像 bibtex.github.io、researchr、出版社与作者主页、
官方规范页)逐条核对。规范与文档类条目注明读过的章节。

- **[KFFD86]** Eugene Kohlbecker, Daniel P. Friedman, Matthias Felleisen, Bruce Duba. Hygienic macro expansion.
  LFP 1986, pp. 151–161。doi:10.1145/319838.319859。内容转述依据二手材料与记忆,未读原文。
- **[CR91]** William Clinger, Jonathan Rees. Macros that work. POPL 1991, pp. 155–162。依据摘要。
- **[DHB92]** R. Kent Dybvig, Robert Hieb, Carl Bruggeman. Syntactic abstraction in Scheme. Lisp and Symbolic
  Computation 5(4):295–326。年份各处记为 1992 或 1993(Springer 记录为 1993 年出刊);作者次序期刊版
  Dybvig 在前,技术报告版 Hieb 在前。`datum->syntax` 的说法依据记忆,**未核实**。
- **[Fla16]** Matthew Flatt. Binding as sets of scopes. POPL 2016, pp. 705–717。doi:10.1145/2837614.2837620。
  选择规则与歧义的说法依据作者的 scope-sets 说明页。
- **[Racket-Ref]** The Racket Reference, 1.2 "Syntax Model"。读的是 Racket 6.12 的镜像,当前版本的措辞未核对。
- **[HW08]** David Herman, Mitchell Wand. A theory of hygienic macros. ESOP 2008, LNCS 4960, pp. 48–62。
  doi:10.1007/978-3-540-78739-6_4。摘要与引言读自作者 PDF。
- **[Ada15]** Michael D. Adams. Towards the essence of hygiene. POPL 2015, pp. 457–469。doi:10.1145/2676726.2677013。
  依据作者主页的摘要。
- **[Mac84]** David MacQueen. Modules for Standard ML. LFP 1984, pp. 198–207。依据他文的引用,未见原文。
- **[RRD14]** Andreas Rossberg, Claudio Russo, Derek Dreyer. F-ing modules. Journal of Functional Programming
  24(5):529–607, 2014。依据摘要。
- **[DR08]** Derek Dreyer, Andreas Rossberg. Mixin' up the ML module system. ICFP 2008, pp. 307–320。
  doi:10.1145/1411204.1411248。依据摘要。
- **[KDPM14]** Scott Kilpatrick, Derek Dreyer, Simon Peyton Jones, Simon Marlow. Backpack: retrofitting Haskell
  with interfaces. POPL 2014, pp. 19–31(另一处记为 19–32)。doi:10.1145/2535838.2535884。依据摘要。
- **[JPMS-Pkg]** Java SE 21 API, `java.lang.module` 包说明, "Step 2: Computing the readability graph"。
  JEP 261 页面未能打开(403),`exports` 的封装性依据 JEP 396 的转述。
- **[OSGi-Core]** OSGi Core Release 8。docs.osgi.org/specification/osgi.core/8.0.0/。读过:3.7.1(私有包)、3.8
  (导出者偏好)、5.2.5–5.2.6(`service.id`、排名默认值)、5.2.8(查找服务时的并列规则)。
- **[OSGi-DS]** OSGi Compendium Release 8, Chapter 112 "Declarative Services Specification"。读过 112.3.5
  (一元引用的服务选择)。
- **[Node-Mod]** Node.js 文档, Modules, "Loading from node_modules folders"。
- **[npm-Folders]** npm 文档, "folders"(v6–v11 各版)。
- **[Guice-Inj]** Guice 7.0.0 Javadoc, `com.google.inject.Injector#createChildInjector`。
- **[Guice-PM]** Guice 7.0.0 Javadoc, `com.google.inject.PrivateModule`。
- **[Guice-Wiki]** Guice wiki, "BINDING_ALREADY_SET"。
- **[Dagger-Sub]** Dagger 文档, "Subcomponents"(dagger.dev/dev-guide/subcomponents)。依据检索摘要,页面未逐段读。
- **[Spring-HBF]** Spring Framework Javadoc, `HierarchicalBeanFactory`。依据检索摘要。
- **[Spring-Autowire]** Spring Framework 参考文档, "Autowiring Collaborators"。
- **[LSML00]** Jeffrey R. Lewis, Mark B. Shields, Erik Meijer, John Launchbury. Implicit parameters: dynamic scoping
  with static types. POPL 2000, pp. 108–118。doi:10.1145/325694.325708。作者次序:PDF 首页如此,DOI 元数据为
  Lewis, Launchbury, Meijer, Shields。
- **[KSS06]** Oleg Kiselyov, Chung-chieh Shan, Amr Sabry. Delimited dynamic binding. ICFP 2006, pp. 26–37。
  doi:10.1145/1159803.1159808。依据摘要。
- **[React-Ctx]** React 文档, `useContext`(react.dev/reference/react/useContext)。依据检索摘要。
- **[Ree96]** Jonathan A. Rees. A security kernel based on the lambda-calculus. MIT AI Memo 1564, March 1996。
  依据摘要。
- **[Mil06]** Mark S. Miller. Robust composition: towards a unified approach to access control and concurrency
  control. PhD thesis, Johns Hopkins University, 2006。依据摘要。
- **[Nix-Prio]** NixOS 手册, "Option Definitions" 中 "Setting Priorities"(nixpkgs `nixos/doc/manual/development/
  option-def.section.md`)。
- **[Nix-Modules]** nixpkgs `lib/modules.nix`, `filterOverrides'`(取当前 master 读)。
- **[Nix-Options]** nixpkgs `lib/options.nix`, `mergeEqualOption`(取当前 master 读)。
- **[CSS-Cascade]** W3C, CSS Cascading and Inheritance Level 4, 6.1 "Cascade Sorting Order"(w3.org/TR/css-cascade-4/)。
- **[UA-Man]** update-alternatives(1) 手册页(man7.org)。

未核实条目:无整条未核实。部分未核实的:[DHB92] 中 `datum->syntax` 的归属;[KFFD86] 的算法细节依据二手
材料;[Mac84]、[Dagger-Sub]、[Spring-HBF]、[React-Ctx] 只核对了书目或依据检索摘要。3.3 表中 Dagger、Spring 是否
允许遮蔽,本文没有核对。
