# 分层:把覆盖式改写成贡献(设计草案)

2026-11-30。状态:L1 已形式化([`theories/Services/Layer.v`](../../theories/Services/Layer.v),不依赖任何公理);L2 已实现(第 5 节末尾);L3 已完成(对拍,见 difftest/README.md "分层的对拍");L4 已完成(第 8 节末尾);L5(2.3 节的组合层)已完成;L6(2.4 节的并列报告与接口检查)已完成;L7(2.5 节的对象目标)已完成;L8(3.1 节的外部写入策略)已完成;L9(2.6 节的相对声明)已完成。前置:[CONTRIB.md](CONTRIB.md)(贡献键,E6a–E6d 已形式化)、[PRIMITIVES.md](../../edsl/PRIMITIVES.md)
(外部资源原语清单)。

## 0. 问题

覆盖式的写法是"读旧值、写新值、撤销时写回旧值"。`Services/Tiers.v` 的变量存储正是它:变量不同时可撤销
(`store_revertible`),对任何相遇关系都不可合流(`store_not_confluent`),因为逆依赖于状态。真实插件里它到处都是
(PRIMITIVES.md 第 2 节):猴补丁服务方法与进程全局、`dns`/undici 这类进程级设置、写 `process.env`、"设为 v"
的配置写入。

我们自己的 whale 改写里就有一个:`edsl/dsh/whale/engine.cjs` 的 `dns` 资源,acquire 记下旧的解析序再设成
`ipv4first`,release 写回旧值。只有它一个人改时没事;两个插件都这样改,先装的后卸,就会把后装的那个
的值写回去,或者把已经卸掉的那个的值留下来。资源的 LIFO 只在一个 fiber 内成立,管不到两个插件之间。

## 1. 思路:谁也不直接写,只往层栈里加一层

对每个要被覆盖的对象(**目标**),由唯一的**所有者**持有它,别人不直接写。插件要覆盖,就往这个目标贡献一层;
目标的实际值由所有者从当前全部层**推导**出来,写到真实对象上。撤销只删自己那一层,所有者重新推导、重新写。
没有人写回旧值,所以逆与状态无关。

这就是贡献键(CONTRIB.md)加上一个折叠:层是贡献,推导是对 `chain`(按全序排好的贡献)的折叠。
`ContribOrder.v` 的 `chain_perm` 已经给出"链只取决于多重集",折叠是链的函数,所以实际值也只取决于存活层的
多重集:

```
eff(s) = fold (chain s) base        chain_perm  ⇒  Permutation s s' → eff(s) = eff(s')
```

合流与恢复都从已有的定理直接读出(`chain_confluence`、`chain_static`、`contrib_recovery`):两次调度、静态组装、
卸载一方之后与影子执行,在每个目标上得到同一个实际值。要新证的只是推论与第 4 节的所有者不变式。

类比:Nix 模块系统的 `mkOverride`(按优先级取值)、Emacs 的 advice(函数上的包装链)、Racket 的 parameterize
(绑定随作用域结束而消失,不靠写回)。

## 2. 两种层

从审计里的覆盖式写法看,只有两种形状。

### 2.1 值层:设成某个值

```
Layer := { tag, prio, set: v }          tag 由运行时或宿主填写(CONTRIB.md H3)
eff(s) := 优先级最高的那些层,值去重后:
            没有     → base(所有者装上时记下的原值)
            恰好一个 → 这个值
            多于一个 → 冲突:按目标的策略(下面)
```

值去重:两个插件都要 `ipv4first`,不算冲突。去重要求值可比较,put 的值是数据,按结构比较即可。

冲突时用 base,并报告冲突各方(`parties`,对置换不变)。这对应 CONTRIB.md 公开名的"都不生效并报告";
要让某一方生效,就给它更高的优先级,冲突随之消失。不提供"先到者生效"或"让后来者的获取失败":谁先谁后
取决于调度,实际值就不再只取决于层的集合。

能用值层的:`dns.setDefaultResultOrder`(whale)、undici `globalDispatcher`(dshmarket)、单个环境变量
(dsh-pet 的 `DSH_PET_PETS`;qqbot 的 `delete process.env.QQBOT_*` 是值层 `unset`)、genui 的提示档位、
free-search 的 `web.searchProviderId`。

### 2.2 包装层:包一层函数

```
Layer := { tag, prio, wrap: (next, ...args) => ... }
eff(s) := chain s 从外到内依次包住 base:  l1(l2(...(base)))
```

能用包装层的就是猴补丁:`tools.register`(dsh-context 用来归因)、`userQuestions.ask`(qqbot)、
`webServer.register`(mobile-plugin)、`ChildProcess.prototype.spawn`(cost-meter)、`window.fetch`
(ds-harness-remote 客户端)、`commandUi.candidates`(dsh-pet 客户端)、`sidebarRight.openTab`(dsh-remote 客户端)。

链的次序是语义:外层先看到调用。`chain_perm` 保证次序只取决于层的集合,不取决于谁先装;但两个互不交换的包装
谁在外,仍要由优先级决定(与 CONTRIB.md 的中间件链相同)。

**排序的全序。** `chain` 要求条目上的全序,而包装函数不可比较(CONTRIB.md 第 8 节第 3 条)。用
`(prio 降序, tag, seq)`:`seq` 是这一层在该插件程序里的位置(第几个对这个目标的 put)。程序是确定的,所以同一个
组件的 `seq` 在两次调度里相同,全序与调度无关。

**蹦床。** 所有者在真实对象上只装一次一个固定的函数(蹦床),之后不再改写。每次调用时,蹦床按当时的链调用。
这样做有两个好处:

1. 真实对象的身份不变。别人在所有者装上之后取到的引用(`const reg = tools.register`)也走链,层的增删对它
   照样生效。
2. 增删层只改链,不碰真实对象,所以链的更新与正在进行的调用互不干扰。

调用期的规则:一次调用在进入蹦床时取链的快照,沿快照往里调;途中到达一个已经撤掉的层时,跳过它直接调下一层
(而不是抛 `revoked`),所以撤掉一层不会打断别人正在进行的调用,也不会让 base 调不到。

### 2.3 组合层:由所有者控制的组合(L5)

包装层的 `next` 在层手里:一层不调 `next`,就遮住它里面的所有层和 base(第 7 节最后一条)。链的次序由 `chain_perm` 定死了,
但一层能不能截住调用,只能靠插件自觉。组合层把控制权交给所有者:目标声明为**组合目标**(`kind: "combine"`),
每层只能在所有者规定的几个位置之一插入,拿不到 `next`。来源是 Beta/Simula 的 `inner` 与 CLOS 的方法组合
(docs/research/layers-advice.md 1.5、课题 E);五种角色由审计插件里的包装目标统计得来(同文"统计"一节)。

| 角色 | put 的形状 | 语义 | 审计中的例子 |
|---|---|---|---|
| 观察 | `{ observe: f, prio? }` | `f(...args)` 在调用基函数(或认领者)之前运行,看到的是变换后的参数;返回值与抛出的异常都被所有者丢弃(异常记入诊断) | cost-meter 的 `onData` 抓取 |
| 改参数 | `{ args: f, prio? }` | `f(...args)` 返回新的参数数组;各层按链的次序从外到内依次作用 | cost-meter 的 `spawn`、mobile-plugin 的 handler 计数 |
| 认领 | `{ claim: p, run: h, prio? }` | `p(...args)` 为真即认领这次调用。认领者中取优先级最高的:恰好一个,由它的 `h(...args)` 代替基函数;多于一个是冲突,仍调基函数并报告各方;没有就调基函数 | qqbot 的 `userQuestions.ask` |
| 改结果 | `{ result: g, prio? }` | `g(r, ...args)` 返回新结果;各层从内到外依次作用(外层最后看到结果)。基函数返回 thenable 时,在它完成之后作用 | dsh-pet 的 `commandUi.candidates`、dsh-context 包装 disposer |
| 环绕观察 | `{ around: f, prio? }` | `f(go, ...args)` 必须在同步执行中调用 `go()` 恰好一次;所有者返回 `go()` 的结果(或抛出它的异常),`f` 的返回值与异常都被丢弃。`f` 没有调用 `go` 时,所有者在 `f` 返回之后自己调用并记入诊断 | cost-meter 的 `web.search` 计量(`monitor.run` 包住动态范围) |

一次调用的次序:环绕观察从外到内套住其余部分;其中先按链的次序变换参数,再调用各观察者,再在认领者与基函数中选一个
执行,最后按链的逆序变换结果。所有层都按同一个全序 `(prio 降序, tag, seq)` 排,只是各角色只看自己那一组。

保证(`Layer.v` 的 L5 部分):

- **只取决于层的集合**(`comb_perm`):与包装层相同,实际函数只看 `chain`。
- **基函数总会被调用,除非恰好一个认领者**(`comb_base_reached`):其他角色都拿不到截住调用的手段;认领的冲突不让
  任何一方截走调用(`comb_claim_conflict`),与值层的冲突用 base 是同一个策略。
- **观察与环绕观察不改变结果**(`comb_inert`):加一层这两种角色,实际函数不变。所有者负责兑现这一点:吞掉它们的异常,
  环绕观察的返回值不用,漏调的 `go` 由所有者补调。

不是所有包装目标都能改成组合目标。审计里有一处放不下:dsh-remote 的 `openTab` 要先异步取镜像列表,推迟期间同一会话的新调用
会让旧调用作废。这样的目标仍声明为包装目标,在汇总里看得见它是逃生口。整个换掉一个函数(ds-harness-remote 的
`fileUpload.post`)是函数值上的值层,不是组合层。

### 2.4 并列报告与接口检查(L6)

两件小事,来自 docs/research/layers-advice.md 课题 A:

- **并列报告。** `chain` 在优先级相同时按标记决胜,所以两个插件的包装层落在同一个优先级上,谁在外由标记的字典序决定,
  次序固定,但没有人选过。所有者把这样的层列出来(`layerState(...).ties`):链上与**另一个标记**的层同优先级的层,按链的次序。
  这是诊断,不是错误,与值层冲突时报告各方(`parties`)是同一种做法。同一个插件的几层同优先级不算:它们按 `seq` 排,是作者写下的次序。
  组合目标只看次序有影响的两组角色(改参数、改结果),各自在组内看;认领者同优先级本来就是冲突。目标在端口表里写
  `commute: true`(层两两可交换,次序无所谓)时不报告。`Layer.v`:`wparties`、`cparties` 与 `ties_nil`(没有报告时,不同标记的层
  只按优先级排)。
- **接口检查。** 借 mixin 的定义域检查:目标在端口表里声明 `sig`(例如 `{ "arity": 1 }`),包装层与组合层的一层可以在 put 时带上
  它要求的 `sig`,每个字段都要与目标的相同,否则这次 put 被拒(加载失败,与值域外的值同一条路)。目标没有声明 `sig` 时,带 `sig` 的层
  也被拒:无从核对。Racket 前端在展开期查字面量的 `sig`。值层没有 `sig`。

### 2.5 对象目标(L7)

审计里有插件成组地改同一个服务对象上的几个方法:mobile-plugin 的 `webServer.register` 与 `registerUpgrade`,cost-meter 的
`web.search` 与 `web.fetch`,dsh-remote 的 `openTab` 与 `openTabIn`(docs/research/layers-advice.md 课题 F 与"统计"一节)。它们是一个单位:
要么都装上,要么都不装。对象目标把几个已声明的目标(值层、包装或组合目标)组成一组:

```json
"obj": { "layer": { "kind": "object", "methods": ["greet", "mix"] } }
```

一次 put 写成 `{ methods: { 成员名: 那个成员的一层 }, prio? }`,原子地落到其中若干个成员上:

- **拆开。** 所有者把它拆成各成员上的层,标记相同,优先级是整个对象的(成员的一层里不能再写 `prio`)。成员的 `seq` 与本 fiber 对这个
  成员的直接 put 一起数,所以同一插件在一个成员上的几层不会在全序里打平。
- **原子。** 先按每个成员自己的端口检查全部成员(形状、角色、值域、`sig`),都通过了才登记;一个成员被拒,整个 put 被拒,哪个成员上都没有
  这一层。撤销时一起撤。
- **不改演算。** 每个目标的实际值只看它自己名下的层(`Layer.v` 的 `eff_local`、`comb_local`),别的成员上的层什么也不改
  (`eff_other`、`comb_other`)。所以对象 put 对一个成员的作用,就是它在那个成员上的那一层;成组只关乎原子性,那是所有者的事。

不做 mixin 式的整体组合(成员之间经 `this` 互调):蹦床装在真实对象上,`this.a` 本来就走整条链。审计里唯一真正 mixin 式的成组是
archive-manager 往 `workspaceRegistry` 上新增 35 个方法,那应当另 provide 一个服务,不是层。

### 2.6 相对声明(L9)

两个互不知情的插件选优先级时没有协调手段。借 AspectJ 的 `declare precedence`:包装层与组合层的一层可以写
`outside: [标记...]`,要求排在这些标记(别的插件的作用域)的层之外,而不必选一个数。

**排序。** 链从里往外搭:每一步,在剩下的层里,取没有被要求排在别的剩下的层之外的那些层中全序最大的,放到最里面;全都被挡住
(成环)时取剩下的最大者,并报告这个环(`layerState(...).cycle`)。于是:

- 只有声明的层往外挪,而且只挪到刚好在它的目标之外;没有声明的层之间保持原来的次序(全序 `(prio, tag, seq)`)。
- 结果只取决于存活层的集合,与谁先装无关(`cchain_perm`);谁也不会因为成环而失败,环与值层冲突一样是一个报告出来的值。
- 没有人声明时就是原来的链(`cchain_plain`);没有打破环、也没有两个相同的层时,每个声明都被满足(`cchain_respects`)。
- 同一个插件的几层之间不看声明:它们按 `seq` 排,是作者写下的次序。

**为什么只有 `outside`。** 课题设想里还有 `inside`。一个规范的排序规则在满足"甲在乙之外"时,总要挪动其中一方:从里往外搭挪的是在外的
一方(往外挪),从外往里搭挪的是在内的一方(往里挪)。`outside` 的声明者在外,所以从里往外搭恰好只挪声明者;`inside` 的声明者在内,
用同一个规则会去挪它的目标。两种声明混用时,没有一个规则能做到只挪声明者。所以这一期只提供 `outside`。从外往里搭的排序
(`ContribOrder.v` 的 `csort`)已经证明,`cchain` 是它在反向全序与反向约束上的结果再反转。

引用的标记是别的插件的作用域(根插件就是插件名)。它与 keys/ 的公开名机制还没有对齐:声明引用的是实例,不是导出名。

## 3. 所有者

目标的所有者是唯一直接写真实对象的人。按目标归谁,分两类:

| 目标 | 所有者 | 独占靠什么 |
|---|---|---|
| 宿主服务上的方法与字段(`tools.register`、`userQuestions.ask`、`webServer.register`、`web.searchProviderId`、`commandUi.candidates`) | 宿主:由服务自己实现层(像 `tools.guard` 那样提供 `layer` 接口) | 按构造:服务不再暴露可写的方法 |
| 进程全局(`dns` 解析序、undici dispatcher、`ChildProcess.prototype.spawn`、`process.env` 的某个变量、`window.fetch`) | 运行时:`rt.js` 在第一次有人往这个目标加层时装上所有者 | **假设**:进程里别的代码不直接写它 |

第二类的独占是假设,与服务规格是同一种前提:我们管不住任意 npm 代码。所有者可以把它变成可观察的:每次重新
推导、写真实对象之前,先核对真实对象仍是自己上次写的值(或仍是自己的蹦床);不是,就说明有外人写过,报告
**漂移**,不覆盖外人的值。

所有者的生命期:

- **装上**时记下 base(真实对象的原值),装上蹦床或写入 `eff`。
- **最后一层撤掉**时写回 base。这一次"写回"是安全的:所有者是唯一的写者,base 是它自己记下的,中间没有别人
  写过(有就报告漂移,不写)。覆盖式的问题恰恰出在多个写者各自写回;单写者写回没有这个问题。
- 蹦床在没有层时等于 base。是否把蹦床摘掉换回原函数:只在真实对象仍是蹦床时摘(没人在它外面又包一层)。

### 3.1 外部写入:漂移,或者成为 base(L8)

所有者之外的代码写目标,有两种处理:

| 策略 | 外部写入之后 | 层装着时谁胜出 | 最后一层撤掉时 |
|---|---|---|---|
| **漂移**(缺省) | 所有者记下漂移,从此不再写 | 外部写入 | 不写回,外人的值留着 |
| **成为 base**(`external: "base"`) | 所有者装上时把目标的写入口换成自己的:外部写入只换 base 并记下(`layerState(...).external`),实际值照旧由层推导 | 层(`eff_val_base`);没有唯一的值时实际值就是 base,外部写入立刻生效(`eff_val_base_shows`) | 写回最新的 base,换回写入口 |

第二种借自 Emacs:重新定义一个带 advice 的函数时,advice 保留,换的只是最内层(docs/research/layers-advice.md 课题 C)。它要求宿主能拦截写入口,
在宿主的目标实现里给出 `intercept(onWrite) -> 恢复函数`,宿主的 `set` 绕过拦截直接写:

- lab 的 `dial` 用访问器拦截对 `state.dial` 的赋值;包装目标同理,外人重新定义函数就是换 base,层照旧包在外面(测试里的 `lab-ext`)。
- dsh 的 `dnsOrder` 能拦截:把 `dns.setDefaultResultOrder` 换成拦截函数(`runtime/dsh.js`),但端口表里**不**开,理由见下面 L8 的结果。

绕过写入口的写入(拆掉访问器、直接写底层)仍按漂移处理;所有者卸下时只在写入口还是自己装的那个时才换回,不去盖外人的值。

两种策略各有代价:漂移让一次外部写入就使层全部失效;成为 base 让外部写入在层装着时悄悄不生效(所以要记下并报告),而且外部写入一旦成为 base,
最后一层撤掉后留下的就是它。

### 3.2 所有者的增量推导

推导的规格是 `eff`:只取决于存活层的集合。实现不必每次从全部层重算(docs/research/retractable-folds.md 课题 1):

- **值层。** `eff_val` 是"取最高优先级、按值去重"的折叠。所有者维护 `优先级 -> (规范序列化 -> 要这个值的层)` 的两级索引
  与当前最高优先级(`layers.js` 的 `ValIndex`),增删一层只动它那一格;最高那一格空了才在剩下的优先级里重新取最大。
  最高那一格恰好一个值即实际值,代表取那一格里最早加入的层的值,与 `effVal` 在按加入次序排列的层上取的是同一个对象;
  冲突各方只在 `layerState` 时从那一格按全序排出。按值计的是层的集合,不是计数:同一个值有两层,撤掉一层,值照旧在。
- **包装层与组合层。** 函数链没有可压缩的摘要,照旧整体推导,但加缓存(AMOP 的"整体重算加缓存",docs/research/layers-advice.md
  1.5.3):所有者缓存 `orderOf` 的结果,增删层时作废。蹦床在调用开始时取缓存的链作快照;作废换的是新数组,旧数组不再改动,
  所以调用的语义不变:途中加的层这次看不到,途中撤掉的层靠 `live` 跳过,base 在调用时读(3.1)。

`effVal`、`effWrap`、`effComb`、`orderOf` 保留为纯的参照。`test/layers.js` 随机增删层(值有同一规范序列化的不同对象),每步核对
所有者的实际值(按身份)、冲突、各方与 `effVal` 相同,缓存的链与打破的环与 `orderOf` 相同,调用与 `effWrap`、`effComb` 相同;
对拍(第 8 节 L3)不改,20 000 次运行、631 121 个快照照旧全部一致。变异检查:增层或撤层时不作废缓存、最高那一格空了不重取最大
(或不重新扫描)、撤掉一层就丢掉同值的全部层、同值的第二层不计入、代表取最晚加入的、冲突各方不排序,各自让测试失败;
对拍跑了其中六个,抓住五个(代表取哪一个对拍看不出:那里的值都是字符串)。

规模上(WSL 中的 node 22,优先级 0–3、三个值):值层增删 10 000 层由 6.8 秒降到 38 毫秒;1 000 层的包装目标调用 1 000 次由
3.2 秒降到 32 毫秒(原先每次调用都重算 `orderOf`,它对层数是平方的)。目标与层都还少,这更多是说明语义规格可以高效实现。

## 4. 要证的命题

在 `theories/Services/` 下加 `Layer.v`,只 import `Contrib`、`ContribConf`、`ContribOrder`:

| 命题 | 内容 |
|---|---|
| `eff_perm` | 值层与包装层的 `eff` 都只取决于层的多重集。值层由 `parties_perm` 加去重得到;包装层由 `chain_perm` 得到 |
| `layer_confluence`、`layer_static`、`layer_recovery` | 汇总定理读到 `eff` 上:两次调度、静态组装、卸载后与影子执行,每个目标的实际值相同。都是 `ContribOrder`/`ContribConf` 定理的推论 |
| `layer_vs_store` | 对照:同样的操作序列,变量存储(`Tiers.v` 第 3 节)在两个写者交错撤销时终态不同,`Layer` 相同。这是本文的动机写成定理 |

启动期不读目标的实际值:读 `eff` 就是对贡献键的 `Read`,与别人的层不可交换(`contribute_read_not_commute`),
所以落在 `contrib_meet` 的排除里(`vmeet` 也排除它:所有者读得到全部层)。运行期经蹦床的调用是分派,不在启动程序中。

**已证(L1,2026-11-30)。** `Layer.v` 与上表的出入:

- 目标由所有者读,看得到全部层,所以 `eff` 只按名字筛选(`on x s`),不经 `visible_to`。值层取 `top` 之后按值去重,
  恰好一个值即生效,否则用 base;`lparties` 只在冲突时非空,是 `top` 按 `ele` 排好的结果。`eff_perm` 一次给出值层、
  包装层与冲突各方三者对置换不变,值层直接由 `top_perm` 得到,不经 `parties_perm`。
- 另有四条刻画值层的引理:没有层时是 base(`eff_val_absent`),单独一层即其值(`eff_val_single`),最高优先级的层都要
  同一个值时不算冲突(`eff_val_agree`,两个插件都要 `ipv4first`),要不同的值时用 base 并报告各方(`eff_val_conflict`)。
- 汇总推论读到 `LayersAgree`(三者同时相同)上:`layer_confluence`、`layer_static`、`layer_recovery` 都在 `vmeet` 下
  (`Covers vmeet`;`contrib_meet` 推出它)。恢复原先在 `contrib_rev` 下,要两个组件的层互不相同;现在经
  `ContribConf.contrib_recovery_perm`(`RecoveryAfter`)只要 `vmeet`,两个组件放同一层也可以。`comb_*` 同样。
- `layer_vs_store` 为了用 `Tiers.v` 的变量存储,多 import 了 `Tiers`。写法:A 设 x,B 设 x,先撤销 A。变量存储
  写回 A 之前的值,即两者都没装时的值,与只有 B 的影子执行不同(前提 `s0 x ≠ b`);层的写法剩下 `[eB]`,
  值层得 B 的值,包装层得 B 包住 base,都与影子执行相同。

所有者本身(第 3 节)不在演算里,它是服务的实现。它的正确性是一个不变式:**任何时刻,真实对象等于当前存活层的
`eff`**(没有漂移时)。这一条不证,用对拍检查:`rt.js` 的所有者在随机调度下每一步核对真实对象与从
`Layer.v` 抽取的 `eff`。

## 5. 在 EDSL 里的样子

目标作为端口进宿主表(`hosts/*.json`),多一个 `layer` 描述:

```json
"dnsOrder": { "layer": { "kind": "value", "values": ["ipv4first", "verbatim"] } },
"spawn":    { "layer": { "kind": "wrap" } }
```

程序里仍是 put:

```racket
(put dnsOrder (record [set "ipv4first"]))                         ; 值层
(put spawn (record [wrap (js "p/meter.cjs" "wrapSpawn")] [prio 5])) ; 包装层,prio 可省
```

- 形状在展开期或类型上检查(值层要 `set`,包装层要 `wrap`,`prio` 可选);`values` 给出时,字面量还要在其中。
- 运行时把 put 改写成带 `(tag, prio, seq)` 的层,交给目标的所有者。撤销 put 就是删这一层,与别的 put 同一条路
  (撤销栈、令牌、`seal`)。
- whale 改写里的 `dns` 资源换成 `(put dnsOrder (record [set "ipv4first"]))`,资源模块删掉,真实宿主上的对照
  照旧应当通过。这是第一个落地的例子。

**已实现(L2,2026-11-30)。** 所有者在 `edsl/runtime/layers.js`,rt.js 与 Cordis 适配层共用(目标属于进程,所有者
在进程里只有一个)。与上面的出入与补充:

- 端口表里层目标除了 `layer`,还照常写 `put` 形状(值层 `{set, prio?}`,包装层 `{wrap, prio?}`),于是前端与适配层原有的
  形状检查不用改;宿主模块登记目标时(`defineTargets`)核对两者一致,且 `service` 为 null(层目标是环境端口,不进 inject)。
- 宿主给出真实对象的读写 `{get, set}`。dsh 只有一个目标 `dnsOrder`(`dns.setDefaultResultOrder`,值域
  ipv4first ipv6first verbatim),留给 L4;`spawn` 之类的包装目标没有加,包装层由测试宿主 `lab`(`hosts/lab.json`、
  `runtime/lab.js`,目标落在一个普通对象上)检验。
- 全序的决胜 seq 由运行时数:本 fiber 本次加载里对这个目标的第几个 put。
- 前端:Racket 在展开期查形状、值层字面量在值域里、wrap 不是字面量、prio 是非负整数、层目标只能写进 `#:inject`、
  不能 read;OCaml 版每个目标是一个 put 端口,形状类型分开(值层与包装层的值互不能交换),值层的 `set` 只收值域里的多态变体,
  写进 `?optional_ports` 类型上拦不住,运行时 put 即失败。两版输出逐字相同(`racket/layers.rkt`、`ocaml/layer_plugins.ml`)。
- 测试:`edsl/test/layers.js`(rt.js,12 项)与 `layers.mjs`(真实 Cordis,5 项):单层、同值不冲突、冲突用 base 并按全序
  报告各方、优先级、`layer_vs_store` 的那个序列(覆盖式写回 base,层的写法剩下 B 的值,与影子执行相同)、链的次序、随机安装
  次序与调度与中途卸载下终态只取决于存活集合、`effVal`/`effWrap` 对置换不变、蹦床的身份与旧引用、调用途中撤层被跳过、漂移
  不覆盖也不写回、被拒的 put 让加载失败并撤掉已加的层、dsh 的 `dnsOrder`。变异检查:seq 倒序、标记不参与排序、蹦床不跳过
  撤掉的层、不查漂移、冲突时后写者胜、不查值域,各自至少让一项失败。

## 6. 降档:目标没有所有者时

不是每个被覆盖的东西都能找到所有者:配置文件、别的进程、外部服务上的设置。这些仍按覆盖式处理,作为"只可撤销"
的资源(PRIMITIVES.md 第 2 节的兜底):

- 可撤销的前提是同一个目标只有一个写者(`store_revertible` 要求变量不同),插件侧读作相遇受控;
- 分析器把用到它的插件标为拿不到合流,与审计的分层一致。

分层与降档不冲突:有所有者的目标走分层,拿到合流;没有的降档,只拿到恢复。

## 7. 不覆盖的

- **`globalThis` 槽、跨实例共享的表**(session-superagent、ds-harness-remote):它们不是覆盖,是新旧实例之间
  共享状态。应当改成一个提供出去的键或服务,不是分层的问题。
- **模块级 setter**(onebot-qq 的 `configureSendSegments` 等):状态应当留在插件的闭包里。
- **集合式的模块级注册表**(dsh-pet 的语音实现表):这是贡献,不是覆盖,直接用贡献键。
- **包装语义本身**:分层保证链与调度无关,不保证两个包装放在一起是对的。一个不调 `next` 的包装会遮住它里面的
  所有层,这是插件的语义,不是生命周期。能改成组合目标(2.3)的目标就没有这个问题:层拿不到 `next`。

## 8. 计划

| 阶段 | 内容 |
|---|---|
| L1 | `Layer.v`:值层与包装层的 `eff`,`eff_perm`,三个汇总推论,`layer_vs_store`。**已完成** |
| L2 | `rt.js`:所有者(值层、包装层的蹦床、漂移检查),端口表的 `layer` 描述,两版前端的形状检查。**已完成** |
| L3 | 对拍:随机调度下所有者的不变式,与从 `Layer.v` 抽取的 `eff` 比较;两个插件交错设同一个目标,对照资源写法的错误终态。**已完成**:20 000 次运行、635 996 个快照全部一致,覆盖式写法 1 333 次终态错误 |
| L4 | whale 的 `dns` 换成值层,在真实宿主上重跑 `edsl-whale` 场景;另做一个两插件都改 `dns` 的场景,对照原插件。**已完成**,见下 |
| L5 | 组合层(2.3):`Layer.v` 的 `eff_comb` 与定理,`layers.js` 的组合目标,两版前端,测试与对拍。**已完成**,见下 |
| L6 | 并列报告与接口检查(2.4)。**已完成**,见下 |
| L7 | 对象目标(2.5)。**已完成**,见下 |
| L8 | 外部写入成为 base 的策略(3.1)。**已完成**,见下 |
| L9 | 相对声明(2.6)。**已完成**,见下 |

**L4 的结果(2026-11-30,npm 发布版 dsh 0.2.2-rc.5,`checker/real/run-l4.sh`)。** whale 改写的外层把 dns 资源换成
`(put dnsOrder (record [set "ipv4first"]))`,资源模块 `dns.cjs` 删掉。`edsl-whale` 场景重跑,与之前相同(装上 ipv4first,
停用后 verbatim,撞名回滚、P2 恢复、26 条路由照旧)。另一个改 dns 的插件有两种写法:`edsl-dns6` 是层(ipv6first,优先级 1),
`edsl-dns4-ow`、`edsl-dns6-ow` 是覆盖式(资源记下旧值再写、释放写回,即原先的 dns 资源)。同一序列(两者装上、都停用、
启用 X、再启用 Y、先停 X、再停 Y),每步读进程的 dns 解析序(宿主启动时是 verbatim):

| 步骤 | 层:whale 改写 + dns6 | 覆盖式:dns4-ow + dns6-ow | 原插件 + dns6-ow |
|---|---|---|---|
| 两者装上 | ipv6first | ipv6first | ipv6first |
| 都停用 | **verbatim** | ipv4first | ipv4first |
| 启用 X | ipv4first | ipv4first | ipv4first |
| 再启用 Y | ipv6first | ipv6first | ipv6first |
| 先停 X | ipv6first | **ipv4first**(Y 还在) | ipv6first |
| 再停 Y | **verbatim** | ipv4first | ipv4first(原插件已停) |

层的一列每一步都等于存活层的 eff。覆盖式的一列正是 `layer_vs_store`:先停 X 时 X 写回它装上前的值,把还在的 Y 的值换掉;
都停之后留下的是某个已卸载插件的值。原插件一列的错误来自两处:它从不恢复(B 类),dns6-ow 又写回了它的值。

**发现:装上之前的漂移(9.1)在真实宿主上出现了。** 第一次运行时层的一列在"两者装上"是 ipv4first、之后一直不动:原插件在
模块顶层调 `setDefaultResultOrder("ipv4first")`,whale 改写的资源 import 它时,dns6 的层已经到了,这次调用把所有者写的值改掉,
所有者记为漂移,从此不再写(按第 3 节,不覆盖外人的值)。修法在载荷一侧:`engine.cjs` import 原插件之后把解析序原样还回去。
import 是 acquire 的一部分,它在 dns 上的效应已经由那一层表达,去掉的只是覆盖式的副本。这说明"进程里别的代码不直接写目标"
这条假设对改写的插件要由改写者兑现:原插件里的覆盖式写法要一处不剩地换成层。

**L5 的结果(2026-12-01)。**

- `Layer.v` 的 L5 一节(不依赖任何公理):`eff_comb` 只看 `chain`,`comb_perm` 由 `chain_perm` 直接得到;`comb_base_reached`
  说除了恰好一个认领者,基函数总在变换后的参数上运行;`comb_no_claim` 说没有认领层时实际函数经过基函数分解
  (参数与结果的变换不依赖基函数);`comb_claim_unique`、`comb_claim_conflict` 刻画认领;`comb_inert` 说加一层观察或环绕观察,
  实际函数不变(证明用 `insert` 上的三条引理,不用排序的唯一性);`comb_confluence`、`comb_static`、`comb_recovery` 是汇总推论。
  模型里观察与环绕观察没有效应,所以"它们的异常被吞下、漏调的 `go` 被补调"是所有者的义务,由测试检查。
- `layers.js`:`kind: "combine"`,端口表的 `put` 列出五种形状(认领要 `claim` 与 `run` 两个函数),put 按字段选形状,一层只能取一种
  角色。蹦床在调用时取快照,途中撤掉的层跳过;所有者的诊断(认领冲突、观察者抛错、环绕观察漏调 `go` 或抛错)在 `layerState` 里。
- 测试宿主 `lab` 加组合目标 `mix`(base 把参数装进 `["base", ...]`),载荷 `payload/mix.js`;两版前端各加 4 个示例插件,输出逐字相同;
  Racket 版在展开期拒绝字面量的角色函数与一层两种角色(`bad/layer-combine.rkt`、`bad/layer-combine-shape.rkt`)。
- 测试:`test/layers.js` 加 10 项(共 22 项),`test/layers.mjs` 在真实 Cordis 上加 1 项(共 6 项)。变异检查:改结果的次序反过来、
  改参数的次序反过来、认领冲突时取第一个、认领不看优先级、漏调的 `go` 不补、观察者的异常往外抛,各自至少让一项失败。
- 对拍(`difftest/layers`):`ExtractLayer.v` 加 `leff_comb`,层的值按 `v mod 5` 取角色,改参数是 `2a + v`(不可交换,才看得出次序)。
  20 000 次运行、609 236 个快照(两层以上组合层的 108 918 个),每个快照对 a = 0..5 各调一次,全部一致。变异检查(300 次运行):
  改结果次序反过来 1 260 处不一致,改参数次序反过来 588 处,认领冲突取第一个 14 处,认领不看优先级 16 处。

**L6 的结果(2026-12-01)。**

- `Layer.v`(不依赖任何公理):`ties` 是链上与另一个标记同优先级的条目,`wparties s x = ties (chain s x)`;`wparties_perm`、
  `cparties_perm` 由 `chain_perm` 得到;`ties_in` 刻画成员;`ties_nil`、`wparties_nil`:没有报告时,不同标记的两层优先级不同。
- `layers.js`:`state().ties`(包装目标与组合目标),端口表的 `commute`、`sig`,put 时的 `checkSig`;lab 的 greet 与 mix 声明
  `sig: { arity: 1 }`。两版前端各加一个带 `sig` 的示例插件(OCaml 版是 `L.wrap ~arity:1`),输出逐字相同;Racket 版在展开期拒绝
  与目标不符的字面量 `sig`(`bad/layer-sig.rkt`),值层带 `sig` 是形状错误(`bad/layer-sig-value.rkt`)。
- 测试:`test/layers.js` 加 5 项,共 27 项。对拍加两项比较(所有者报告的 greet 与 mix 的并列各方对 `lwparties`、`lcparties`):
  20 000 次运行、609 236 个快照(有并列的 38 185 个)全部一致。变异检查:并列不看标记、并列不看优先级、组合目标看整条链、
  不查 `sig`、目标没有 `sig` 也接受,各自至少让一项测试失败;前三个在对拍里分别有 342、798、326 处不一致(300 次运行)。
  `sig` 不在对拍里,只由测试覆盖。

**L7 的结果(2026-12-01)。**

- `Layer.v`(不依赖任何公理):`eff_local`、`comb_local`(实际值、冲突各方、并列只看 `on x s`),`on_other`、`eff_other`、`comb_other`
  (名字不是 x 的层加进来,x 的一切不变)。
- `layers.js`:`kind: "object"`,`putLayer` 拆成"检查"(`prepare`)与"登记"两步,对象 put 先检查全部成员再登记;`seq` 可以是按目标名
  取号的函数,rt.js 与 Cordis 适配层按成员各自计数,只在 put 被接受时计数。`layerState` 对对象目标给出各成员的状态。
- lab 加对象目标 `obj`(成员 greet 与 mix)。两版前端各加一个示例插件:Racket 写 `(put obj (record [methods (record [greet ...] [mix ...])] [prio 2]))`,
  展开期按成员各自的端口检查,成员带 `prio`、不是成员、成员形状不对都拒绝(三个反例);OCaml 版用带类型的成员构造子
  (`L.obj ~greet:(L.wrap_m ...) ~mix:(L.result_m ...)`,greet 只收包装成员,mix 只收组合成员,成员上写不出 `prio`)。输出逐字相同。
- 测试:`test/layers.js` 加 3 项,共 30 项;`test/layers.mjs` 在真实 Cordis 上加 1 项,共 7 项。变异检查:成员共用对象的 seq、put 不原子、
  成员可带 prio,各自至少让一项测试失败。
- 对拍:`run.mjs` 的 put 四选一,对象 put 落到 greet、mix 之一或两者,快照里按 rt.js 层项的 `members` 展开。20 000 次运行、594 893 个快照
  全部一致。对拍用的是 rt.js 报告的 seq,所以"成员共用对象的 seq"在对拍里看不出来,只由测试覆盖。

**L8 的结果(2026-12-01)。**

- `Layer.v`:`eff_val_base`(只要一个值,实际值与 base 无关)、`eff_val_base_shows`(没有唯一的值时实际值就是 base)。所有者把外部写入当作新的
  base,这两条说明层照旧胜出、冲突时外部写入立刻生效。
- `layers.js`:端口表的 `external`(缺省漂移,或 `"base"`),宿主实现的 `intercept`;蹦床与组合在调用时读 base;外部写入的记录。
- 测试:`test/layers.js` 加 5 项,共 35 项(层胜出、冲突时外部写入生效、绕过写入口仍是漂移且卸下时不盖外人的值、包装目标换 base、策略的校验)。
  对拍:lab 加 `dial`,随机插入外人对它的赋值,每步核对真实值等于存活层以最近一次外部写入为 base 的 `eff_val`;每次运行结束核对它回到最近一次
  外部写入。20 000 次运行全部一致。变异检查:外部写入不换 base、不拦截、卸下时不换回写入口,测试与对拍都抓住;蹦床固定用装上时的 base,
  测试抓住(对拍里没有带外部写入的包装目标)。`difftest/layers/run.sh` 顺带改成 `run.mjs` 抛错时打印错误,原先 `set -e` 让它悄悄退出。
- **真实宿主上的对照(L4 的 `dns-layer` 场景,同一序列)。** 课题 C 原先设想的验收是"开了拦截就可以去掉 whale 改写里 `engine.cjs` 手工写回解析序
  的那一步"。实测不对:

  | 步骤 | 漂移 + 写回(现状) | 拦截,不写回 | 拦截 + 写回 |
  |---|---|---|---|
  | 两者装上 | ipv6first | ipv6first | ipv6first |
  | 都停用 | **verbatim** | ipv4first | ipv6first |
  | 启用 whale | ipv4first | ipv4first | ipv4first |
  | 再启用 dns6 | ipv6first | ipv6first | ipv6first |
  | 先停 whale | ipv6first | ipv6first | ipv6first |
  | 再停 dns6 | **verbatim** | ipv4first | ipv4first |

  三列在层装着时都等于存活层的 eff。区别在卸载之后:拦截而不写回时,原插件模块顶层那一次 `ipv4first`(它从不恢复,checker B 类)成为 base,
  全部停用后留下的是它;拦截而照旧写回时,写回先读到的是层的实际值,这一读一写把层的值记成了 base。只有现状那一列在卸载后回到宿主启动时的
  verbatim。所以 `dnsOrder` 留在漂移策略,`engine.cjs` 的写回保留:原插件那次写入的效应已经由 whale 的那一层表达,写回去掉的是它的覆盖式副本,
  这不是外部写入,不该成为 base。成为 base 的策略适合"外人的写入确实是新的基线"的目标,例如宿主自己的配置在运行中被用户改了。

**L9 的结果(2026-12-01)。**

- `ContribOrder.v`(不依赖任何公理):`csort`,在约束下从外往里、每步取未被挡住者中最小的排序,成环时取最小者并记下;
  `csort_perm`、`csort_permutation`、`csort_plain`(没有约束时等于 `isort`)、`csort_respects`(没有打破环时约束都满足)。
- `Layer.v`:`lbefore`(只在不同标记之间)、`cchain`(`csort` 在反向全序与反向约束上的结果再反转,即从里往外搭)、`cbroken_at`、
  `eff_wrap_c`、`eff_comb_c`;`cchain_perm`、`eff_wrap_c_perm`、`comb_c_perm`、`cchain_plain`、`comb_c_plain`、`cchain_respects`
  (假设目标上没有两个相同的层);`cchain_free`(2026-12-05,经 `ContribOrder.csort_free`):没有声明的两层,`chain` 排在前面的那个在 `cchain` 里也在外面,有环被打破时也一样。
- `layers.js`:`orderOf` 给出链与打破的环;包装目标与组合目标都按它排;`state().cycle`;put 时检查 `outside` 是标记的列表。
  两版前端各加一个示例插件(`layer-out`,优先级 0 但声明在优先级 5 的 `layer-hi` 之外),输出逐字相同;Racket 拒绝不是列表的
  字面量(`bad/layer-outside.rkt`)。
- 测试:`test/layers.js` 加 6 项,共 41 项。对拍:greet 与 mix 的一部分层按值声明在另一个插件之外(插件 0、1、2 可以成环),
  `replay.ml` 改用 `eff_wrap_c`、`eff_comb_c` 并核对是否打破了环:20 000 次运行、631 121 个快照(打破环的 142 个)全部一致。
  变异检查:忽略声明(测试与对拍 217 处)、改成从外往里搭(103 处)、成环时取最小者、同一插件的层之间也看声明,都至少让一项测试失败。

## 9. 未决问题

1. **base 何时取。** 所有者在第一层到来时记下 base。如果真实对象此前已被外人改过(比如原插件在模块顶层就改了
   `dns`),base 就是被改过的值。这是漂移检查管不到的"装上之前的漂移",只能由宿主在启动早期装上所有者来缩小。
2. **值层的值域。** `values` 让展开期能查字面量,但值从配置读来时只能运行时查。不在值域里的 put 应当是获取失败,
   而不是冲突。
3. **包装层与调用期作用域。** 包装函数是载荷闭包,在调用期运行;它若在调用期获取资源,需要 5.2 的调用期作用域。
4. **宿主服务的分层接口长什么样。** 第 3 节第一类要宿主改 API(`tools.layer('register', wrap)` 之类)。这是对
   dsh 的建议,与 CONTRIB.md 第 5 节的 H1–H3 一起提。

## 10. 用处理器的语言读

[DIRECT-SEMANTICS.md](../calculus/DIRECT-SEMANTICS.md) 把演算与 extended-direct-semantics 仓库(Cartwright–Felleisen 的
组合解释器、Kiselyov 的局部处理器)对照了一遍。其中与本文相关的几条:

- **覆盖式就是多个写者各自回滚。** 每个插件"记下旧值、写新值、撤销时写回",相当于每个插件都在真实对象上装了一个
  自己的 `with-state`,撤销时各自恢复它装上那一刻的状态。只有一个这样的处理器时没事;两个交错撤销,恢复的就是
  对方已经不再成立的状态。`layer_vs_store`(第 4 节)要证的就是这个对照。
- **所有者是装在外层的唯一处理器。** 那里的顶层存储装在 `resource-handler` 层,所有对存储的请求都由它回答,
  别人只发请求。所有者同理:插件只往目标贡献层,真实对象只由所有者写;base 是它自己记下的,所以最后一层撤掉时
  它写回 base 是安全的(第 3 节)。漂移检查则对应"有人绕过了处理器"。
- **包装链就是处理器链。** 外层的包装先看到调用,不调 `next` 的包装遮住里面所有的层,正像不转发的处理器截住了
  请求(第 7 节最后一条)。蹦床是装一次、身份不变的那个处理器,链本身是它的参数;一次调用按进入时的链快照
  逐层转发,只跳过途中撤掉的层。

区别:那里处理器的嵌套位置由程序决定,这里层的次序由 `chain` 的全序决定,与谁先装无关(`chain_perm`),
这正是分层要的性质。
