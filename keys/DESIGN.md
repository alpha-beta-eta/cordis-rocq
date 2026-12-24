# 键的卫生：默认私有，显式导出（设计）

本目录把贡献键（[../docs/CONTRIB.md](../docs/extensions/CONTRIB.md)）的卫生思路从"键里面"推广到"键本身"：一个插件
`provide` 的服务默认只给它自己的子树用，要给别的插件用必须显式导出；导出的名字有多个提供者时，冲突是一个
确定的值，而不是失败。实现与证明的进度见第 6 节。

定位与 `errors/` 相同：目标是一个自足的演算，规则按原则取舍；Cordis 的现状是证据，不同之处整理成给 Cordis
的建议。本文引用的 Cordis 行为（`isolate`、`locate`、`ctx.get`、provide 冲突）在 dsh 的 Cordis 与上游 Cordis 中相同。

## 0. 为什么

### 0.1 现在的模型怎样对待键

核心演算里键是一个全局名字：

- 组件静态声明提供集合 `provs`，`O-Insert` 要求在场 fiber 的提供集合两两不交，`PSpawn` 做同样的检查；
  于是**提供键的组件同一时刻至多一个 fiber**。
- 依赖按名字解析到唯一的绑定；绑定的提供者是唯一的。
- `Derived.scoped` 把 Cordis 的 `isolate` 建模为对组件表做键重命名（键 = 作用域标签 × 名字，作用域是静态的）。

### 0.2 由此带来的问题

| 问题 | 出处 |
|---|---|
| 不同插件用同一个内部服务名就会冲突；冲突只能在插入或 provide 时报告 | 差异 c；`errors/` 的 #358 分析 |
| 同一个插件不能有两个实例，只要它提供任何键 | 核心的 `wf_disjoint` |
| 子组件提供键时 spawn 可能冲突，于是需要 spawn 义务 B、接纳队列的 `HSpawnRoot` | `errors/FailCrux.v`、`errors/Queue.v` |
| 子 fiber 不经 inject 就沿父链读到父 fiber 的服务，不在依赖者集合里，父 fiber 撤回服务时不等它（上游 `1d10b98` 与 dsh 的 Cordis 都由测试确认） | 差异 e |
| `ctx.get` 可以读任何服务，dsh 非测试代码中 368 处（dsh `fcc0ad4` 时） | 差异 m |
| 两个插件都提供 `dshRemote`：键层面的冲突，贡献键不覆盖 | CONTRIB.md 第 6 节 |

前三条都来自"每个键都在一个全局命名空间里"；后三条都来自"读服务不必声明"。

### 0.3 原则

| # | 原则 |
|---|---|
| K1 | **默认私有**：fiber 提供的键只在它的子树（它 spawn 出的子孙）中可见 |
| K2 | **显式导出**：要给子树之外用，组件必须声明导出这个名字 |
| K3 | **私有键按实例区分**：同一组件的两个实例的私有键互不相干 |
| K4 | **导出名的冲突是值，不是失败**：多个提供者导出同一个名字时，解析结果只取决于在场的提供者集合，与次序无关（与贡献键相同） |
| K5 | **依赖必须声明**：私有的和导出的都一样；没有隐式读取 |
| K6 | **保守**：所有键都导出、每个名字至多一个提供者、没有私有依赖时，就是核心 |

## 1. 模型

### 1.1 名字与键

关键的一步：**运行时的键总是带实例的**，名字到键的映射是一次解析。

- 名字 `x`：程序与组件声明里写的服务名。
- 键 `(n, x)`：fiber `n` 提供的名字 `x`。每个 fiber 有自己的键，所以**绑定永远不冲突**：`PProvide x` 在
  fiber `n` 里写的是键 `(n, x)`，别的 fiber 碰不到。`O-Insert` 与 `PSpawn` 不再需要冲突检查。
- 组件声明：
  - `provs : list Name`（提供的名字），其中 `exports ⊆ provs` 是导出的；
  - `prio : Name → nat`（导出名的优先级，见 1.3）；
  - `deps : list Dep`，`Dep := Local x | Global x`。

### 1.2 解析

一个 fiber 的依赖在 `L-Begin` 时解析成键，记进视图（视图仍然是名字 → pid，pid 是那个键上绑定的标识）。

- **`Local x`（私有依赖）**：沿父链向上，找最近的、组件私有地提供 `x` 的祖先 `a`，解析为键 `(a, x)`。
  这是词法作用域；与 Cordis 现在的 `locate` 沿父链查找一致，区别是必须声明。
- **`Global x`（导出依赖）**：在**导出名空间**里解析，见 1.3。

可见性（核心的 `visible`）照旧：键有绑定，且提供者是 Active。target 照旧是"全部依赖都能解析"时的视图，
否则为 ⊥。

### 1.3 导出名：像贡献键一样

导出名 `x` 的候选是所有**导出 `x` 且键 `(n, x)` 可见**（已绑定、提供者 Active）的 fiber。解析规则与贡献键的 `classify` 同构：

```
select x := 候选中优先级最高者；
            恰好一个  ⇒ 解析为它的键 (n, x)
            没有      ⇒ 未解析
            多于一个  ⇒ 冲突：未解析，并作为诊断报告
```

所以导出名的冲突不让任何 fiber 失败：依赖它的 fiber 只是 target 为 ⊥（等待），与"依赖缺失"同样处理（P2）。
冲突的一方离开，或者优先级改变，解析就落到唯一的一方，依赖者照常加载。规则可以换（CONTRIB.md 列出的
"都不生效并报告"或"唯一最高优先级者生效"），唯一的要求是**只取决于候选集合**。

候选必须是 Active 的：Unloading 的提供者不参与解析。于是 #358 的情形在新提供者是另一个实例时消失：旧提供者已退役、在卸载，
新提供者 Active 之后就是唯一候选，依赖者绑定到它，不需要接纳队列。重新插入同一个实例仍被拒绝：
实例 id 由组件决定，`taken` 扫描所有在场 fiber（包括 Unloading 的），与核心相同。

### 1.4 依赖关系与秩

- 私有依赖 `Local x` 只能指向祖先，静态上要求：每条 spawn 路径上都有祖先组件私有地提供 `x`（在组件表上检查）。
- 秩：`Global x` 的依赖者高于每个导出 `x` 的组件；`Local x` 的依赖者高于提供 `x` 的祖先组件（本来就因 spawn
  边而更高）。`Above` 的定义只需把"提供 → 依赖"一项按两种依赖分别写。

实际的 `ScopedTerm.KAbove` 按原始名字匹配所有提供与依赖。同名私有提供者分属不相交的分支时，
这个近似可能产生不可满足的秩环，虽然每个子 fiber 都能装载并捕获自己的祖先。

[`ScopedLexicalRank.v`](theories/ScopedLexicalRank.v) 为带词法上下文的组件构造重命名表。导出的提供统一编码为
`PublicName y`，仅私有的提供编码为 `PrivateName provider y`，未解析的局部依赖使用 `VacantName y`。
一个名字同时出现在 `xprivs` 和 `xexports` 时，两种可见性共用同一个物理作用域和提供。解析到该祖先的依赖为
`Local (PublicName y)`，仍在词法环境中查找。`Global (PublicName y)` 则在公开候选中选择，可能选中另一位
优先级更高的提供者。

证书要求每个词法上下文由已声明的 spawn 或反应边生成，且每个重命名的子组件引用保持原来的源组件。
`LexicalAbove` 纳入创建边，以及从每个同名 exporter 到公开命名依赖的边。后一种依赖可以是全局依赖，
也可以是在某个有效上下文中由最近的导出祖先满足的局部依赖。仅私有的局部依赖继续沿真实祖先路径得到秩约束。
这是构造重命名表的 `KAbove` 的充分条件。它仍然会为公开名字保守地纳入可能不会获选的 exporter。
`contextual_clones_terminate` 在秩有界时实例化该表的既有终止定理。

重命名保持最近祖先、物理作用域、源名字、程序长度约束和 `AllDoneProv`。已满足加载守卫且目标键空闲时，
导出的 `PProvide` 执行一次上游 `LStep`，在实际作用域下写入唯一的公开键，其余绑定不变。公开候选证明要求
一对状态具有相同的 fiber 枚举、对应的源组件与实际作用域，以及对应键上的可见 PID。由此保持候选、优先级、
并列和选择，子组件保持词法环境与继承的全局选择。源执行的模拟在
[`ScopedLexicalSim.v`](theories/ScopedLexicalSim.v)：两张表锁步执行，进展与合流由此回到源表（见 2.5）。

### 1.5 卸载

私有依赖是真正的依赖：父 fiber 的私有键被子 fiber 解析，守卫 `held` 就让父 fiber 等子 fiber 退出后才撤销这个
服务。这修正了差异 e（子 fiber 异步清理时读不到父 fiber 的服务），不需要额外的规则。

## 2. 与核心、与已有扩展的关系

### 2.1 演算改在哪里

改动集中在两处：

1. **键带实例**：`PProvide x` 写键 `(n, x)`；去掉 `O-Insert`、`PSpawn` 的冲突检查和 `PProvide` 的 `EConflict`
   （只剩"同一 fiber 重复提供"，由 `HProv` 排除）。
2. **解析函数**：`resolve` 对每个依赖按 1.2 / 1.3 求键。它读父链和导出候选的 Active 状态，所以 target 可能
   因为候选的出现、消失或优先级更高者变为 Active 而改变；这与核心里"提供者重新 provide 导致依赖者重新加载"
   是同一种机制（差异 b），依赖者经 `L-Leave` / `L-Divert` 重新加载。

这不能归约为 `Derived.scoped`：那里的作用域是静态标签，这里的作用域是实例（运行时的 fiber 名字）。所以做成
与 `errors/` 同样隔离的扩展，`keys/theories/`，逻辑名 `CordisKeys`，核心不 import 它。

### 2.2 保守性（K6）

所有名字都导出、每个名字至多一个组件导出、没有 `Local` 依赖时：导出名至多一个候选，解析与核心的"按名字找绑定"
一致；键 `(n, x)` 与核心的键 `x` 一一对应（因为至多一个 fiber 提供 `x`）。要证明：这时扩展的每一步就是核心的
一步，核心的定理全部搬过来。

（已完成，见第 6 节 `ScopedCons.v`。"每个名字至多一个提供者"要按运行时理解：在场的 fiber 提供的名字两两不交。
静态的"至多一个组件导出"不够，同一组件的两次反应触发、两个 spawn 位置都会同时在场；也不需要，候选的唯一性
来自运行时的不交。）

### 2.3 要证的

| 性质 | 说明 |
|---|---|
| 安全性 | 不变式比核心简单：不再需要 `wf_disjoint`，每个键的绑定天然唯一 |
| 终止 | 新增的重新加载（候选变化导致 target 改变）都由更低秩的步骤触发，度量结构与核心相同（参考 `errors/VTermination.v`） |
| 进展 | "稳定"的定义里，target 为 ⊥ 的原因多一种：导出名冲突。quiet 状态中冲突是确定的（见合流） |
| 恢复精确性 | 键按实例分开，两个 fiber 的私有键上的操作不会相遇；相遇只发生在导出名解析到的同一个键上 |
| 合流 | quiet 终态中，每个导出名的候选集合由不动点决定（候选的 Active 与否沿秩归纳确定），解析结果因而确定；私有键沿规范名对应（`SpawnConf` 的 `CN`，实例身份正好由它给出） |
| 与 `errors/` 合起来 | 失败按视图记录、外部读取、资源等都与键的结构无关，预期可以直接叠加 |

### 2.4 对已有义务的影响

- spawn 义务 B 与 `HKidParent`、接纳队列的 `HSpawnRoot`、核心的"提供键的组件至多一个 fiber"：**都不再需要**。
  spawn 与插入永远不冲突。
- `HNoRej`（相遇的操作不拒绝）仍然需要，但相遇的范围缩小到"解析到同一个导出键的依赖者"之间。
- 插件义务"有秩、相遇受控、完整提供"不变；新增的静态义务只有 1.4 的"私有依赖有祖先提供"。
  （这是计划；实际新增的是 `kSub` 与按名字的秩，见 2.5。）

### 2.5 证出来的前提与上面的计划有何不同（2026-12-02 审查后）

上面 2.3、2.4 是计划。定理实际的前提如下（审查记录第 5、6 节，docs/review/REVIEW.md 已删除，见提交 7bf8708）。

- **相遇。** 服务假设 `HRI`、`HCom`、`HNoRej` 对 `prog'` 上核心的 `CoPair` 陈述，`c`、`c'` 取遍全部 `XC` 记录。
  核心的 `CoPair` 豁免提供集合相交的一对组件。`prog'` 的组件提供的键都在自己的作用域上，所以作用域相同、都提供了
  名字的两条记录（例如同一个 fiber 先后的两条，只差 `tick` 或 `sel`）不相遇：私有键上，提供者不与自己相遇。
  仍然按名字计的是依赖者一侧：任何以 `Local y` 依赖的组件都算可能读到任何作用域上的私有键 `y`，因为记录的 `env`
  可以任意。相遇因此是"同名的依赖者与提供者、同名的依赖者之间"，比 2.3 说的"解析到同一个导出键的依赖者"大。
- **新增的静态义务**是 `kSub`（子组件的导出依赖父组件也声明，因为子 fiber 继承父 fiber 的选择）和按名字的秩
  `KAbove`。"私有依赖有祖先提供"不是前提：缺祖先时 `Local` 依赖读作永远不可见的 `([], y)`，安全地等待。
- **秩按原始名字算；词法秩经模拟回到源表（2026-12-03）。** `KAbove c c'`：c 提供（私有或导出）某个 c' 依赖的
  名字，或 c spawn c'。两个分支各有同名的私有提供者时可能不存在秩
  （`ScopedLexicalExamples.unqualified_rank_is_impossible`），这时 `ScopedProgress`、`ScopedSpawn`、`ScopedDynamic`
  的定理直接用不上。`ScopedLexicalSim.v` 补上了从词法克隆表回到源表的模拟：源状态与克隆表状态之间有关系 `R`
  （fiber 一一对应，记录经 `psi` 对应，规范键上的绑定一致），从相关的可达状态出发，两边的扩展步同时失败或同时
  成功，并到达相关的状态（`sim_kstep`）。克隆表的秩只要求 `LexicalAbove`：c spawn c'，或 c 导出某个名字而 c'
  公开地使用它。私有提供者与不是它后代的 `Local` 消费者之间没有边，"包装后再遮蔽"（同一组件依赖 `Local y` 又私有地
  提供 y）也不产生 `KAbove c c`。前提是这个秩递增、有界，每个克隆的祖先是合法上下文，加上 `kSub`；得到源表的
  进展（`lexical_quiet_settled`）、生命周期步的终止（`lexical_termination`、`lexical_no_infinite_run`）与编排交错的合流（`lexical_dynamic_agree`、`lexical_dynamic_confluence`、
  `lexical_static_assembly`，结论是源表 `norm` 上的 `AgreeL` 与 `select`、`tied` 相同）。服务义务 `HRI`、`HCom` 对
  克隆表的 `prog'` 陈述，在那里同名的私有提供分属不同的键。`ScopedLexicalSimExamples.v` 对那张两分支的表证明了
  全部前提（`two_branch_progress`、`two_branch_termination`、`two_branch_confluence`）。`lexical_static_assembly` 覆盖从头加载的情形。
  不含编排的两条也转回了源表（2026-12-03）：起点是源表一次编排执行的终点（例如只插入根的前缀），之后两次只走生命周期步。
  `lexical_spawn_confluence` 对应 `kspawn_confluence`（终态 `norm` 上 `Agree`，`select`、`tied` 相同）；
  `lexical_control_confluence` 对应 `kcontrol_confluence`（不 spawn 的表；同样的 fiber 与 base、scope、env、活跃性、
  Active 时的选择，同一个键的所有者，同样的候选），不需要服务义务。起点的不变式在克隆表一侧由编排执行给出：
  `kdrun_inv` 给 `PInv`（12-21 起是不含 `ProvideInv` 的 `PInvW`，不要 `kTotal`）、`SLInv`、`SI`，`kdrun_kcinv` 给 `KCInv`（编排输入是不带反应的核心步，`cinv_step` 适用）。
  生命周期执行由 `klrun_sim` 搬到克隆表。
- **`roots` 只能取全体；克隆结构可以自动给出。** 模拟要求每个组件有一个祖先为空的根克隆，又要求每个克隆的祖先是
  合法上下文，两者合起来推出每个组件都在 `roots` 里（`roots_total`）：定理看上去对任意 `roots` 成立，实际只能取全体。
  `ScopedLexicalPaths.v` 把 `roots` 固定为全体，并一次给出克隆结构：克隆是"组件加祖先列表"，祖先列表不是真实的
  spawn 路径时取空，所以每个克隆都有合法上下文；使用者只要给出每个组件的子组件列表（与 `KSpawns` 等价）。
  组件不对同一个名字既私有提供又导出时，`Local` 依赖不会解析到导出者，`LexicalAbove` 就只剩 spawn 边与
  "导出者到 `Global` 消费者"的边 `GlobalAbove`，与 `roots` 无关（`lexical_above_disjoint`、`path_rank`）。
- **同一棵树里不能导出给自己用。** 由 `kSub` 与秩：一个组件导出 y，与它这个名字的任何 `Global y` 消费者不能有公共
  祖先（例如兄弟）。这不只是证明上的限制：若 p 以 `Global y` 依赖、又 spawn 一个导出 y 且优先级更高的 e，e 一旦
  Active，p 的选择就过时，p 重新加载会撤掉 e，选择又回到原来的导出者，如此往复（推理，没有机械检查）。所以一个插件包内部的服务只能由
  祖先私有地提供、经 `Local` 依赖读取；子插件导出的服务只给别的根树用。这与 Cordis 中"一个插件包同时加载服务插件
  与使用它的插件"的写法不同。

## 3. 给 Cordis 的建议（草拟）

```js
export const name = 'dsh-remote'
export const provide = {
  export: { dshRemote: { priority: 10 } },   // 导出名与优先级
  private: ['state', 'dispatcher'],           // 只给自己的子插件
}
export const inject = ['webServer', 'local:state']   // 导出依赖与私有依赖
```

- 宿主按实例给私有键分作用域（相当于自动 `isolate`），插件不需要起全局唯一的名字；
- 导出名冲突时不抛错：按优先级确定一个，并列时谁都不生效，宿主在诊断中报告；
- `ctx.get` 只能读声明过的依赖；子插件读父插件的服务要写 `local:`，宿主因此知道这条依赖，卸载时会等它；
- 迁移：旧插件的 provide 全部视为导出、优先级相同；新写法逐步采用。

## 4. 待定问题

1. **私有依赖的解析**：最近的祖先（允许遮蔽），还是要求唯一的提供者？前者与 `locate` 一致，后者更容易检查。
2. **导出冲突的默认策略**：都不生效（最安全），还是唯一最高优先级者生效？优先级由组件声明还是由用户配置覆盖？
3. **运行期反应（`O-React`）起的子 fiber** 是否也在父 fiber 的私有作用域里？倾向于是。
4. **一个组件能否既导出又私有地提供同一个名字**：倾向于不允许。
5. ~~导出名的候选只算 Active 的~~ **已定：只算 Active 的**（准确地说，键可见的）。代价是依赖者可能先绑到
   低优先级者、再改绑到高优先级者（`Examples.v` 的 `single_leaves`）；好处是卡住的候选挡不住别人。改绑由
   终止定理兜底。

## 5. 文件与顺序

| 文件 | 内容 |
|---|---|
| `keys/theories/Scoped.v` | 名字、依赖、带实例的键；解析函数；`kstep`；保守性 |
| `keys/theories/ScopedSafety.v` | 不变式、安全性、恢复 |
| `keys/theories/ScopedTerm.v` | 终止（已完成）；进展在 `ScopedProgress.v`（已完成） |
| `keys/theories/ScopedConf.v` | 合流：导出名候选的不动点；私有键沿规范名对应 |
| `keys/theories/Examples.v` | #358（不再冲突）、`dshRemote`（冲突成为值）、同一插件两个实例、差异 e（父 fiber 等子 fiber） |

顺序：先写 `Scoped.v` 与计算的例子，确认模型的行为；再证保守性和安全性；终止、合流最后。

## 6. 状态

**`Scoped.v`（已完成）**：归约到核心，做法与 `theories/Ext/Optional.v` 相同。

- 作用域是规范路径：插入为名字 `n` 的根 fiber 作用域是 `[Rt n]`；作用域为 `s` 的 fiber，体中第 `j` 个 spawn
  是 `Sp j :: s`；第 `i` 个反应处理器的一次触发若创建名为 `t` 的 fiber，作用域是 `Re i t :: s`。spawn 的作用域
  静态可算；反应的作用域靠盖戳：`X-React` 先把父 fiber 组件的 `tick` 设为 `next`，再做核心 `O-React`。
- fiber 的组件是记录 `XC`：基组件、作用域、祖先私有名的环境 `env`（近者在前）、导出依赖的选择 `sel`。核心
  组件表 `prog'` 把它读成键为 `Scope * N` 的组件：`PProvide x` 写 `(scope, x)`；`Local x` 在 spawn 时由
  `env` 定为 `(s, x)`；`Global x` 为 `(sel x, x)`，`sel` 在 `X-Begin` 选定。
- `select`：候选中优先级唯一最高者；没有或并列时为 `None`，并列由 `tied` 作为诊断报告。
- `kstep`：`X-Begin` 要求每个导出依赖都已解析，选定后做核心 `L-Begin`；`X-Step` 要求选择未变；选择变了
  （更高者出现、出现并列）时 `X-Divert` / `X-Leave` 强制卸载，即核心的 `O-Restart`；`X-React` 盖戳后做核心
  `O-React`。

| 定理 | 内容 |
|---|---|
| `kstep_core` | 每一步是 `prog'` 的核心一步、选定选择后的核心 `L-Begin`、某个 fiber 的核心 `O-Restart`，或盖戳后的核心 `O-React`（`O-Restart` 一支只说存在这样的 fiber，没有写出它就是 `X-Divert`/`X-Leave` 所指的 fiber；证明里是） |
| `kstep_fresh` | 选择未变时，扩展步就是核心步 |
| `conflict_scope` | 没有在场 fiber 与之同作用域的组件不会冲突：核心的冲突检查归结为作用域唯一 |
| `wf_recomp`、`kpreservation`、`kwf_reachable` | 扩展执行保持核心 `WF`，核心的次序定理全部成立 |
| `kstep_conservative` | 没有导出依赖时（导出名可以有），扩展步就是核心步（`O-React` 先盖戳） |

**`ScopedSafety.v`（已完成，不用任何公理）**：作用域唯一，核心的冲突检查因此永不触发。

不变式 `SI`：在场 fiber 的作用域两两不同（`si_uniq`）；作用域里的根名字与反应戳都小于 `next`（`si_bound`），
所以由 `next` 造出的作用域是新的；作用域为 `Sp j :: s` 的 fiber 有作用域为 `s` 的在场父 fiber（`si_parent`）；
Loading 的 fiber 运行 `lift x j Q`，且它在场的 `Sp j' :: scope x` 子 fiber 都有 `j' < j`（`si_load`），所以下一次
spawn 是新的。

| 定理 | 内容 |
|---|---|
| `si_step`、`si_kstep`、`si_reachable` | 每个核心步（插入在新的根作用域、反应已盖戳）与每个扩展步都保持 `SI` |
| `insert_enabled` | 插入总是可行 |
| `spawn_ok` | Loading fiber 将要 spawn 的组件不冲突 |
| `react_enabled` | fiber Active、未 dispose、有这个处理器时，反应总是可行（同一处理器可以并发多次） |
| `provide_self` | fiber 自己作用域上的绑定属于它自己：`PProvide` 只会与同一 fiber 先前的同名提供相遇 |

`Examples.v`（计算验证）：同一插件两个实例各自提供私有 `state`、子 fiber 各读各的；两个同优先级导出者并列，
依赖者等待且 `tied` 报告；更高优先级者出现后依赖者绑定到它；已绑定的依赖者在更好的候选 Active 后离开并改绑；
同一反应处理器并发触发两次，两个子 fiber 各自提供私有 `state`。

**`ScopedTerm.v`（已完成，不用任何公理）**：扩展的生命周期步单独不能无限进行（`ktermination`、
`kno_infinite_run`），从任何可达状态出发都如此（`ktermination_reachable`）。和 `theories/Ext/OptTermination.v` 一样是
`theories/Ext/Reselect.v` 的实例：X-Begin 的准备是 `kprep`（子 fiber 要求选择当前，根先 `recomp`），度量是
`Reselect.muR`，不要组件体有界。

- 秩义务 `KAbove`：名字的提供者（私有或导出）低于依赖这个名字的组件（`Local` 或 `Global`）；父组件低于它
  spawn 的组件。于是导出者低于 `Global` 依赖者，改绑只由更低秩的步骤触发。
- 度量 `Reselect.muR` 是 `TermWF` 的度量加两处改动：Loading / Active 的 fiber "在目标上"要求选择仍是当前的、核心目标等于视图
  （`Reselect.rtis`）；卸载将完或 Inactive 的 fiber 是否会再开始，看的是重新选择之后的目标（`bt`）。
- 关键的稳定性：`n` 的一步不改变秩不高于 `n` 的 fiber 依赖的名字上的键的可见性，也不改变这些名字的选择
  （`vis_stable`、`select_stable`）。后者要用作用域唯一（`ScopedSafety.SI`）：只有作用域为 `s` 的 fiber 在 `s`
  上绑定。
- 核心的 `lstep_effects_w`、`tinvw_step` 经表 `progG γ` 复用：X-Begin 重选子 fiber 的选择、X-React 给父 fiber 盖戳，
  子 fiber 的组件不再字面上是父组件创建的那个，只有基组件对得上（`KSpawnProv`）；`progG γ` 把在场子 fiber 的
  组件加进父组件的处理器列表，满足核心的 `Inv2`。

**`ScopedProgress.v`（已完成，不用任何公理）**：没有死锁。扩展的生命周期规则都不适用时，每个 fiber 都
settled（`kquiet_settled`，可达状态见 `kquiet_settled_reachable`）：

- 没有 fiber 在 Loading 或 Unloading；
- Active 的 fiber 目标等于视图，且选择是当前的；
- Inactive 且无错误的 fiber 未 dispose，且重新选择后没有目标（`bt = None`）。原因只有两种（`bt_none_reason`）：
  某个导出依赖没有唯一候选（没有候选，或最高优先级并列，`tied` 报告），或某个依赖键不可见。

核心定理不能像 `Ext/OptProgress.v` 那样经表套用：过时的选择可能仍能解析，核心的 `L-Begin` 可用而 X-Begin
被挡住，扩展的 quiet 状态未必是核心意义上的 quiet。证明是 `theories/Ext/Reselect.v` 的 `rquiet_settled` 的实例
（12-22），归纳沿秩（`KAbove`），不要秩的上界。

**`ScopedConf.v`（已完成，不用任何公理）**：控制层合流，组件不 spawn（与核心 `Confluence.v` 相同的范围）。
从同一状态出发、各自以 quiet 且无失败结束的两次扩展生命周期执行，结果有（`kcontrol_confluence`）：

- 同样的 fiber，基组件、作用域、私有环境都相同；
- 同样的 fiber 是 Active 的；
- 每个键由同一个 fiber 绑定；
- 每个导出名的候选列表相同，因而解析相同、并列（冲突诊断）也相同（`kselect_confluence`）；
- 每个 Active fiber 的导出依赖选择相同。

不动点方程换了形式：quiet 无失败的状态中，fiber 是 Active 的当且仅当重新选择后有目标（`Reselect.ract_bt`，
来自 `ScopedProgress`）。这个目标只读依赖名字上的键是否可见（提供者秩更低）和导出依赖的候选（秩也更低，
`kbt_agree`），所以两个终态的活跃性沿秩归纳一致，其余随之而来。这段归纳是重选扩展共有的，写在
`theories/Ext/Reselect.v`（`rcontrol_confluence`，12-22）：扩展给出沿执行固定的部分（这里是 `kstat`：基组件、
作用域、私有环境）、目标读哪些键（依赖名字）以及 `kbt_agree`，通用定理给出同样的 fiber、活跃性、可见性与键的
所有者；候选与选择由本文件从可见性推出（`cand_from`）。核心的 `active_iff`、`owner_iff` 不能直接用：quiet 的扩展状态中，
Inactive fiber 过时的选择可能仍能解析，状态未必是核心意义上的 settled；只复用 `active_binds`。

**`ScopedSpawn.v`（已完成，不用任何公理）**：带 spawn 的合流，含服务状态（核心 `SpawnConf.v` 的对应）。
从同一状态出发、各自以 quiet 且无失败结束的两次扩展生命周期执行，在把 Inactive fiber 过时的选择规范化之后
（`norm`，只改 Inactive fiber 的 `sel`）按规范名对应（`kspawn_confluence`）：

- 规范名各命名每个 fiber 一次；同样的名字出现，组件（作用域与选择在内）与活跃性相同；
- 对应的 fiber 拥有每个键，每个键的服务状态 ≃；
- 每个导出名的解析相同，并列也相同。

静态义务：父组件声明子组件依赖的每个导出名（`kSub`）。子 fiber 在 spawn 时继承父 fiber 的选择
（`Scoped.inherit`），之后不再重新选择，所以它的组件始终是父 fiber spawn 出的那一个，核心的轨迹不变式
`Episode.Corr` 检查的正是这一点；quiet 状态下子 fiber 的选择是当前的，因为父 fiber 的是（`quiet_child_fresh`）。
最初的版本要求子组件根本不声明导出依赖（`NoGlobalChild`），已由继承取代，见下文。

证明在核心之上加的：终态规范化，使每个 fiber 的选择都是当前的（`Fresh`）；核心的秩归纳只改一处——对应的根
fiber 除选择外都相同，选择相同由更低秩的对应推出（`select_corr`）：导出名的候选秩更低，对应的候选作用域、
优先级与活跃性都相同，两边的候选列表互为排列，而解析与次序无关。导出者可以是子 fiber，两次执行中名字不同，
所以需要排列而不是逐点相等。作用域唯一（`SI`）把 fiber 作用域上的键的所有者认定为该 fiber 本身。

为此先做了两处基础调整（提交 `7a970b9`）：`fresh` 改为字面比较（存下的选择等于现在选择会给出的），使对应的
fiber 组件可以字面相等；`SI` 增加 `si_ne`（在场 fiber 的作用域非空），未解析的导出名读作空作用域，因而不可见。

**子 fiber 继承选择（取代 `NoGlobalChild`）**：

- 规则：根 fiber 在 `X-Begin` 时选择；子 fiber 不选择，spawn 时由 `inherit` 从父 fiber 的选择取得自己导出依赖的
  解析（`child` 的 `sel`），`X-Begin` 只要求它是当前的（`fresh`）。选择过时时，父 fiber 也过时，经 `X-Leave` /
  `X-Divert` 重新加载并带走子树。
- 静态义务 `kSub`：子组件依赖的导出名父组件也声明（父组件为子树声明依赖）。
- 不变式 `SI.si_child`：每个子 fiber 的选择是从父 fiber 当前组件继承的。父 fiber 的选择只在它 Inactive 时改变，
  那时它没有子 fiber。
- 由此 `ScopedProgress.child_fresh`：父 fiber 当前则子 fiber 当前；quiet 状态下的子 fiber 都是当前的，进展定理的
  形式不变。终止、控制层合流、带 spawn 的合流都照常成立，不用任何公理。
- `Examples.v` 的 `inherited`：依赖 `svc` 的父组件 spawn 也依赖 `svc` 的子组件，子 fiber 继承选择并加载。

**根作用域由实例 id 给出**（提交 `006021f`）：根 fiber 的作用域原先是它的运行时名字 `[Rt n]`，而运行时名字随调度
变化（生命周期步也推进 `next`），同样的输入交错不同，同一个根就有不同的作用域与键。改为编排者给出的实例 id：组件
声明 `xinst`（相当于 Cordis 的配置项），根作用域为 `[Rt (xinst c)]`；`X-Insert` 在已有 fiber 占用该作用域时拒绝
（`taken`）。`SI` 不再用 `next` 约束根段，插入的新鲜性来自这项检查；`insert_enabled` 相应地要求实例 id 未被占用。
`Examples.v`：两个实例是两个 id 不同的组件；同一实例插入两次被拒绝（`duplicate_rejected`）。

**`ScopedDynamic.v`（已完成，不用任何公理）**：与编排交错的合流（核心 `Dynamic.v` 的对应）。从初始状态出发，编排
输入（插入基组件、dispose、restart、reset）与扩展生命周期步任意交错，以 quiet 且无失败结束；若两次执行的输入留下
同样的存活组件、次序相同，则把 Inactive 根 fiber 过时的选择规范化后按标签对应，且每个导出名解析相同、并列相同
（`kdynamic_agree`）。推论：同样的输入任意交错（`kdynamic_confluence`）；任何历史的终态与只按次序插入存活组件
的执行一致（`kstatic_assembly`）。根账本 `KLedger` 记录基组件，并记录根 fiber 的作用域是 `[Rt (xinst c)]`、私有
环境为空、戳为 0，于是对应的根组件除选择外都相同，选择相同由 `ScopedSpawn` 的秩归纳给出。

**`ScopedCons.v`（已完成，唯一的公理是函数外延性，与 `kstep_conservative` 相同）**：K6 的完整形式，对基组件表
`bprog`（组件 `c` 的依赖是它依赖的名字，提供集合是它提供的名字）上的核心。前提：没有私有名字（`NoPriv`）、没有
`Local` 依赖（`NoLocal`）、`kSub`。

- 对应关系 `R` 把扩展的状态读成核心的状态：同样的 fiber 与基组件，程序、撤销项、视图里的键 `(s, x)` 都读成名字
  `x`（`unlift`、`pundo`、`pview`）；名字 `x` 的绑定是键 `(s, x)` 上的那个，`s` 是它的所有者的作用域。
- `sim`：在 `ok` 成立处，两边要么都不能走，要么都能走且走完仍然对应。
- `sim_back`：扩展的一步若使在场 fiber 提供的名字两两不交（`Disj`），就是核心的一步，对应关系保持；沿执行为
  `back_run`（每一步都检查 `disjb` 的扩展执行投影成核心的执行，核心的定理因而对它成立）。
- `sim_fwd`：核心的一步除下面三种外都是扩展的一步；沿执行为 `fwd_run`。

两者恰好在三处分开，都是设计使然：

| 核心走而扩展不走（或走法不同） | 原因 |
|---|---|
| 插入时实例 id 已被占用（`btaken`） | 扩展的 `X-Insert` 拒绝；核心只在提供集合冲突时拒绝 |
| spawn 遇到冲突（`spawn_conflict`），核心以 `EConflict` 失败 | 扩展的作用域按实例区分，spawn 从不冲突；扩展走的这一步使 `Disj` 不成立。插入、反应的冲突核心本身就不走 |
| 被替换的 fiber 的惰性一步（`displaced`：视图里某个提供者不再可见） | 扩展要求选择是当前的（`X-Step`），改为重新加载（`X-Divert`），核心也可以这样走 |

证明用到的扩展侧不变式 `KI`：`KInv`，加上操作撤销项记的键就是该 pid 所在的键（`OpKey`，对任意键的核心步成立，
`opkey_step`）、已安装的根 fiber 的选择是 `choose` 的形状（`RootShaped`）、根 fiber 的作用域是实例 id、子 fiber
的作用域更长（`RootScope`）。核心一步怎样改变绑定、撤销栈与 fiber 由通用的 `step_frame` 给出。关键的一步是
`fresh_iff`：已安装的 fiber 的选择是当前的，当且仅当核心视图里每个提供者都仍然可见；`target_fresh`：选择当前时两边
的目标按投影一致；`child_begin`：子 fiber 在核心可以开始时选择就是当前的（用到 `kSub`）。

下一步：

- 与 `errors/` 的失败合起来。

## 7. 与其他扩展的组合（2026-11-30）

键卫生、外部读取（`errors/Async.v`）、可选依赖（`theories/Ext/Optional.v`）、交集生命期（`theories/Ext/Intersect.v`）
都不是新演算：各自造一张核心组件表，扩展的每一步都归约为核心的一步。所以组合就是把造表的方式组合起来，各自的
定理经同一张表搬过来。文件在 `keys/theories/`，要 `errors/` 先编译（`build.sh` 加了 `-Q ../errors/theories CordisErr`）。
规格取自 docs/calculus/DIRECT-SEMANTICS.md 第 6 节：组合的次序无关；小语言的程序在大语言里意义不变。

本节各组合的终止、进展与合流（`KeysAsyncLive`、`KeysOptionalLive`、`KeysIntersectLive`、`KeysTripleLive` 等）
都经 `ScopedTerm`、`ScopedProgress` 等按原始名字算秩（`KAbove` 一类）。2.5 节与审查 K3 指出的限制在这里仍在：
两个分支各私有地提供对方所读的名字时，按名秩不存在，这些定理不适用；按词法秩的版本（`ScopedLexicalSim.v`）
还没有搬到组合上。

本节各组合的终止、进展与合流（`KeysAsyncLive`、`KeysOptionalLive`、`KeysIntersectLive`、`KeysTripleLive` 等）
都经 `ScopedTerm`、`ScopedProgress` 等按原始名字算秩（`KAbove` 一类）。2.5 节与审查 K3 指出的限制在这里仍在：
两个分支各私有地提供对方所读的名字时，按名秩不存在，这些定理不适用；按词法秩的版本（`ScopedLexicalSim.v`）
还没有搬到组合上。

**`KeysAsync.v`（键 × 外部读取）**。组件的程序是名字上的扩展程序（可以问世界）。两种次序都给出核心表：先按世界
展开（`Async.unfold`）得到键的组件表，再用键的构造；或者先把扩展程序提升到带作用域的键（`elift`，即
`Scoped.lift` 对读取原样保留），得到键上的外部读取组件表，再按基组件的世界展开。

| 定理 | 内容 |
|---|---|
| `ka_tables` | 两种次序给出同一张核心表（逐组件 `ka_component`，归结为 `unfold_elift`：展开与提升可交换） |
| `ka_step` | 于是两边的核心步相同；键的全部定理（对任意组件表陈述）与外部读取的全部定理（同样）对组合都成立 |
| `ka_stable` | 不读世界的程序（`embed`）在任何世界下展开为自身：键的组件表原样是组合的组件表 |
| `ka_bounded`、`ka_alldoneprov` | 组件义务对任意世界成立，读取不计步 |

唯一的公理是函数外延性（`POp` 的续延按点相等），与 `kstep_conservative` 相同。

**`KeysOptional.v`（键 × 可选依赖）**。可选依赖是导出名上的：名字的解析有唯一胜出者即在场，没有候选或并列都读作
缺席（rt.js 的读法）。两个扩展都把一个选择放进 fiber 的组件、再检查它仍是当前的；组合把两个选择都放进去。fiber
的基组件是对 `(c, S)`，`S` 是上次 begin 时在场的可选名字；键的组件表 `xprog'` 把它读成 `c` 加上对 `S` 中每个名字的
`Global` 依赖，程序取变体 `obody c (∈ S)`。在场名字的选择放在键扩展放所有选择的地方（`sel`）。

- `X-Begin`：重新选择 `S`（`orecomp`）。根 fiber 取现在的解析；子 fiber 不选择（键的规则，可选名也一样）：在场与否、
  解析到哪里都取父 fiber 的选择（`expected`、`parent_sel`），去掉上次为可选名字取的项、换上这些；然后是键的
  `X-Begin`（根 fiber 选择全部，子 fiber 检查是当前的）。父 fiber 没解析的名字读作不在场；静态义务 kSub 本来就把
  可选名算在内。
- 起初子 fiber 自己取现在的解析。与 rt.js 的逐步对拍（difftest/README.md "键卫生组合的对拍"）查出两者在"父 fiber
  不声明子 fiber 的可选名"时分开：rt.js 读作不在场，起初的演算让子 fiber 自己选。按键的原则（子 fiber 从不选择）
  改了演算。
- `X-Step`、`X-Divert`、`X-Leave`：在场集合当前（`ofresh`）时是键的规则，否则强制卸载，同可选依赖扩展。

| 定理 | 内容 |
|---|---|
| `kostep_cases` | 每一步是键的一步、重新选择在场集合之后键的 `X-Begin`，或强制卸载（它是核心的一步） |
| `kopreservation`、`kowf_reachable` | 沿每次执行保持核心不变式 `WF`（经键扩展的安全性，不用任何公理） |
| `kostep_conservative` | 没有可选依赖、且状态满足 `Unchosen γ` 时，组合的这一步就是 `xprog'` 上键的一步，`xprog'` 即这些组件的键组件表（`xprog'_noopt`） |
| `unchosen_reachable`、`korun_conservative_init` | 没有可选依赖时，每个可达状态都满足 `Unchosen`：spawn 出的和反应的子 fiber 都从 `(c, [])` 起步，不变式是 `CatalogExtension.v` 的封闭切片（组件都没选过、程序只 spawn 没选过的组件）。所以组合与键对每个标签序列给出同样的结果，拒绝也一样：`korun init ls = krun init (map olab ls)` |

写的时候发现一处：子 fiber 重新加载后再 begin，若只是把可选名字的选择追加上去，选择列表每次变长，键的 `fresh` 永远
不成立，子 fiber 再也不 begin。所以 `orecomp` 先去掉旧的可选项。假设：可选名字不同时是必需依赖（同时声明的子 fiber
不会 begin，这是安全的）。

**`KeysIntersect.v`（键 × 交集生命期）**。处理器族 `E -> C`，反应 `K-React n i e` 是键的 `X-React`，在处理器按 `e`
实例化的表上（`tableE (Some e)`）；其余标签在没有处理器的表上。

键扩展里子 fiber 不选择导出依赖，而是继承父 fiber 的；父 fiber 声明不了一个还不存在的 agent 的条目，反应子 fiber
因此继承不到它，永远不 begin。组合让反应子 fiber 自己选它没继承到的：作用域是反应作用域（`Re i t :: s`）的 fiber 在
begin 时，把父 fiber 没解析的导出依赖取为现在的解析（`own`）。spawn 出的子 fiber 照旧继承；继承到的项从不重选，
反应的效应看到的仍是父 fiber 为它声明的那些名字的选择。

| 定理 | 内容 |
|---|---|
| `kistep_cases` | 每一步是某张表上键的一步，可能在 `own` 之后 |
| `kstep_tablesE` | 反应以外的规则不读处理器：两张表上的键步相同（按定义展开即得） |
| `kipreservation`、`kiwf_reachable` | 沿每次执行保持 `WF`（不用任何公理） |
| `kistep_conservative` | 状态中没有未解析的继承项（`Resolved γ`：反应子 fiber 用到的导出依赖都从父 fiber 继承到了）、处理器不看载荷时，键的这一步是组合的一步 |
| `resolved_reachable`、`kirun_conservative_init` | 在链接条件 `Linked` 下（组件 spawn 的子组件、它的处理器在任何载荷下，经导出名空间依赖的名字都是它自己声明的，即把 `kSub` 也用到处理器上），每个可达状态都满足 `Resolved`；所以处理器不看载荷时，组合对键的每个标签序列（反应放在任一载荷上）给出与键同样的结果，拒绝也一样。不变式是 `CatalogExtension.v` 新加的带守卫的切片（`gstep_preserved`）：根插入时什么都没选，到 begin 时才"就绪"（选择覆盖全部导出依赖），只有就绪的组件才保证子组件留在切片里；另需"选到的作用域非空"，它来自 fiber 的作用域都非空 |

**与 rt.js 的对照**（edsl/EDSL.md 10.18 说"还没有形式化的组合"的两条）：

- 可选依赖：rt.js 按导出名解析，没有唯一候选时读作缺席，与 `present` 相同；子 fiber 取父 fiber 视图里的选择，与
  `expected` 相同。对拍还查出 rt.js 一处：继承来的可选名的选择过时之后，rt.js 读作不在场、子 fiber 照样开始，演算要它
  等（父 fiber 也过时，带着子树重来），与必需的导出依赖相同；已改 rt.js（`staleInherited`）。
- 交集生命期：rt.js 只让作用域实例键由反应子 fiber 自己选，这里放宽为反应子 fiber 没继承到的任何导出依赖；多出来的
  那些在 rt.js 里解析不了（fiber 不 begin），链接期的 kSub 检查本来就禁止。

**沿执行的测试（2026-12-03）。** `kostep_conservative`、`kistep_conservative` 是单步的。difftest/README.md"小语言在组合里"
把键、核心、可选依赖、交集生命期的程序与组合锁步走遍有界的全部交错：键的程序在两个组合里没有分歧；核心程序只差
`ScopedCons.v` 的三处；可选依赖的程序另差子 fiber 的两处（父 fiber 不声明的可选名读作缺席；继承来的选择过时就等），
都是本节规则的直接后果。这是测试，不是定理；后来两个前提都证了沿执行保持（2026-12-04）：`Unchosen` 无条件（`unchosen_reachable`），`Resolved` 在链接条件下（`resolved_reachable`）。

**组合上的终止、进展与合流（2026-12-04）。**

`KeysAsyncLive.v`（不用任何公理）：在一个世界下组合就是表 `table_u kprog world` 上的键扩展（`ka_tables`），键的定理直接适用；
要做的只是把义务一次对所有世界给出，写在扩展程序上。秩义务 `KAAbove` 与 `kSub` 里的 spawn 按 `ESpawnIn` 读：读取之下的
spawn 不论世界怎么回答都算（`Async.spawn_unfold`）。

| 定理 | 内容 |
|---|---|
| `ka_rank`、`ka_sub`、`ka_nospawn`、`ka_total` | 展开表的 `KAbove`、`kSub`、不 spawn、每条到 `Done` 的路径都提供，由扩展程序上的同名义务推出，对任意世界 |
| `ka_termination`、`ka_termination_reachable`、`ka_no_infinite_run` | 任意世界下生命周期步单独终止（`ktermination`） |
| `ka_quiet_settled`、`ka_quiet_settled_reachable` | 任意世界下没有死锁（`kquiet_settled`） |
| `ka_control_confluence` | 任意世界下控制层合流（`kcontrol_confluence`） |
| `ka_spawn_confluence` | 给定世界下带 spawn 的合流（`kspawn_confluence`）；服务义务 `HRI`、`HCom` 读表，所以对那个世界陈述 |

`KeysIntersectLive.v`（唯一的公理是函数外延性，来自 `own_resolved`）：键的定理对有限的处理器列表陈述，反应子 fiber 是处理器族的实例 `h e`，没有有限列表
列得出。照 `Ext/IntersectLive.v` 的做法，用从状态读出的表：每个基组件的处理器是它的 fiber 现在的子 fiber 的基组件
（`kidsB`）；`tableR rs` 是处理器列表为 `rs` 的键表，`KeysIntersect` 的表是 `tableR` 的特例，反应以外的规则不读处理器。
不变式 `IKInv`：状态的表上的 `KTInv`、基组件层的 spawn 来历 `IKSpawnProv`（子 fiber 由父程序 spawn，或是父组件某个
处理器族的实例）、`KeysIntersect` 的带守卫切片 `RS`（继承项都已解析）。`RS` 使 `own` 是恒等，生命周期步于是就是键步。

| 定理 | 内容 |
|---|---|
| `react_R`、`kstep_R`、`ktinv_R` | 处理器列表延长后反应是同一步；其余规则与处理器无关；`KTInv` 在只差处理器的表之间搬运 |
| `ikinv_step`、`ikinv_reachable` | 链接条件 `Linked` 下，组合的每一步保持 `IKInv`，可达状态都满足 |
| `kitermination`、`kitermination_reachable`、`kino_infinite_run` | 秩义务 `IKAbove`（沿提供、spawn 与每个处理器实例上升）与 `Linked` 下，组合的生命周期步单独终止 |
| `kiquiet_settled`、`kiquiet_settled_reachable` | 同样的前提下，组合没有生命周期步可走的状态是 `ksettled` 的 |

不在链接条件下时 `own` 会改反应子 fiber 继承到的项，`ScopedSafety.si_child`（子 fiber 的选择继承自父 fiber）不成立，
键的定理用不上，这里什么都不说。合流不覆盖：交集生命期自己就不覆盖。

**三者同时组合（`KeysTriple.v`，唯一的公理是函数外延性）。** 组件有可选的导出依赖与处理器族。构造是两种造表方式的
组合：fiber 的基组件是对 `(c, S)`，载荷 `x` 处的键表是 `KeysOptional.xprog'` 作用在按 `x` 实例化处理器族的组件上
（`oprogE x`）；反过来读是 `KeysIntersect.tableE` 作用在对组件上（`iprogT`）。规则：`T-Begin` 先重选在场集合
（`orecomp`），再让反应子 fiber 自己选没继承到的（`own`），再做键的 `X-Begin`；`T-React n i e` 是 `Some e` 处的表上
键的 `X-React`；其余标签照 `KeysOptional`（在场集合当前时是键的规则，否则强制卸载），用没有处理器的表。

| 定理 | 内容 |
|---|---|
| `tables_agree` | 两种次序造出同一张表 |
| `ktstep_cases` | 每一步是某张表上键的一步（可能在 `orecomp`、`own` 之后），或核心的一步（强制卸载） |
| `ktpreservation`、`ktwf_reachable` | 沿每次执行保持 `WF` |
| `ktstep_intersect`、`ktrun_intersect_init`、`ktunchosen_reachable` | 没有可选依赖时，组合逐步就是对组件上的 `KeysIntersect`（`iprogT_noopt`：`(c, [])` 就是 `c` 的交集组件），在每个 `Unchosen` 状态上；`Unchosen` 沿执行保持；所以从初始状态起对每个标签序列结果相同，拒绝也一样 |
| `ktstep_optional` | 处理器不看载荷、状态 `Resolved` 时，组合的这一步就是 `KeysOptional` 的一步（反应放在任一载荷上） |
| `ktresolved_reachable`、`ktrun_optional_init` | 链接条件 `TLinked`（`Linked` 的 kSub，对必需的导出依赖、在任何在场集合下）与 `OptNotReq`（可选名不同时是必需依赖，即 `orecomp` 的假设）下，可达状态都 `Resolved`；所以处理器不看载荷时，组合对 `KeysOptional` 的每个标签序列给出同样的结果，拒绝也一样 |

`KeysOptionalLive.v`（不用任何公理）：键 × 可选依赖。`orecomp` 会改 fiber 的基组件（`(c, S)` 的 `S`），`X-Step`、
`X-Divert`、`X-Leave` 还查在场集合当前（`ofresh`），所以键的定理不能照搬，证明照键的写，新鲜性检查换成 `ofr`
（`fresh` 与 `ofresh` 的合取），目标换成 `bt'`（在下一次 begin 会给的基组件 `obase` 上选择）。子 fiber 的基组件在
`orecomp` 时会变，固定的表记不下它从哪里来，所以照 `KeysIntersectLive` 用从状态读出的表：处理器列表补上现有子 fiber
的基组件（`tableK (rsP γ)`）。不变式 `OKInv`：这张表上的 `KTInv`，加基组件层的 spawn 来历 `OSpawnProv`，对任一包含
程序体 spawn（任何在场集合下）与处理器的关系 `Sp` 陈述（`OSpawns` 是最小的那个）。

| 定理 | 内容 |
|---|---|
| `kostep_cases'` | 每一步是键的一步、`orecomp` 之后键的 `X-Begin`，或在场集合过时时的强制卸载 |
| `si_orecomp` | `OptNotReq` 下 `orecomp` 保持 `SI`：子 fiber 的选择仍是从父 fiber 继承的 |
| `okinv_step`、`okinv_reachable` | `OptNotReq` 下每一步保持 `OKInv`，可达状态都满足 |
| `expected_stable`、`stable_fiber'` | 秩不高于走步 fiber 的 fiber，其期望的在场集合、`ofr`、`bt'`、目标都不变：根读可选名的 `select`（提供者秩更低），子读父 fiber 的选择（一步不改） |
| `refiber_stable` | 重选一个 Inactive fiber（`orecomp`、`recomp`）不改各 fiber 的 `bt'`，也不改其他 fiber 的 `ofr` |
| `obprep`、`prep_o`、`kostep_rl`、`kotermination`、`kotermination_reachable`、`kono_infinite_run` | `OptNotReq` 与秩义务 `OAbove`（沿提供、到必需与可选的依赖者、沿 `Sp` 上升）下，`kostep` 的生命周期步单独终止：`kostep` 的生命周期步就是 `Reselect.rlstep`（准备 `obprep` 先 `orecomp` 再 `kprep`），终止由 `Reselect.rtermination_by` 给出，不要组件体有界 |
| `koquiet_settled`、`koquiet_settled_reachable` | 再加静态义务 `OSub`（父组件把所 spawn 的组件的必需导出名声明为必需），没有生命周期步可走的状态是 `kosettled` 的：没有 Loading、Unloading，Active 的在目标上且两种选择都当前，Inactive 的没有被 dispose，没有错误的话两种都选后没有目标 |

`KeysTripleLive.v`（唯一的公理是函数外延性，来自 `own_resolved`）：三者组合的生命周期步在每个 `Resolved` 状态上就是
没有处理器的组件（`oprogE None`）上 `KeysOptional` 的一步（`ktstep_core_kostep`），所以用上面的结果，`Sp` 取
`TSpawns`（程序体在任何在场集合下 spawn 的，加处理器族的每个实例）；载荷 `e` 处的反应是处理器列表延长了的表上键的
反应。不变式 `TTInv`：`oprogE None` 与 `TSpawns` 上的 `OKInv`，加 `KeysIntersect` 的切片 `RS`。

| 定理 | 内容 |
|---|---|
| `ttinv_step`、`ttinv_reachable` | `TLinked` 与 `OptNotReq` 下每一步（反应也算）保持 `TTInv` |
| `kttermination`、`kttermination_reachable`、`ktno_infinite_run` | 再加秩义务（`oprogE None`、`TSpawns` 上的 `OAbove`），组合的生命周期步单独终止 |
| `ktquiet_settled`、`ktquiet_settled_reachable` | 同样前提下（`TLinked` 给出 `OSub`），没有生命周期步可走的状态是 `kosettled` 的 |

`KeysOptionalConf.v`（不用任何公理，2026-12-05）：键 × 可选依赖的控制合流，范围同 `ScopedConf`（组件不 spawn，起点满足 `CInv`），
另要求起点的 fiber 都是根。沿执行固定的是基组件的第一个分量（`OStatic`）；quiet 状态上 fiber 的在场集合就是它会选的（`ofr`），
由可选名的解析读出，其提供者秩更低（`OAbove`），所以 `ScopedConf` 的秩归纳照走，目标换成 `bt'`。12-22 起同样是
`Reselect.rcontrol_confluence` 的实例：固定部分 `ostat`，不变式 `KOR`（`KOI` 加每个 fiber 都是根），目标读必需依赖与
可选名上的键（`kobt_agree`）。

| 定理 | 内容 |
|---|---|
| `kostep_koi`、`klrun_koi` | 生命周期步保持 `CInv ∧ OKInv`，并保持 `OStatic`（fiber、基组件的第一个分量、作用域、私有环境、dispose 标记、父 fiber） |
| `koshape`、`ocand_from`、`kobt_agree` | quiet 且无失败的状态上，fiber 要么 Inactive 且 `bt'` 无定义，要么 Active、在目标上且两种选择当前；可见性一致时候选一致；必需依赖与可选名上的键可见性一致时 `bt'` 同样有定义 |
| `kocontrol_confluence`、`koselect_confluence` | 两个结束于 quiet 且无失败的执行：同样的 fiber，同样的基组件第一个分量、作用域、私有环境与活跃性，Active 的 fiber 基组件（含在场集合）与选择相同；同样的键所有者、候选、解析与平局 |

`KeysOptionalSpawn.v`（不用任何公理，2026-12-05）：键 × 可选依赖带 spawn 的合流，对应 `ScopedSpawn.kspawn_confluence`。
范围：spawn 出的组件与反应组件不声明可选名（`ONoOpt`，父组件可以），这时子 fiber 上的 `orecomp` 是恒等，子 fiber 的组件
不变，核心的轨迹不变式照旧成立。根在 Inactive 时重选在场集合会改基组件的第二个分量，所以重写纤维的关系（`ORF`）与
根保持的东西（`OKRootKeep`）只固定第一个分量；供给、导出与优先级都只读第一个分量，核心不变式不受影响。

| 定理 | 内容 |
|---|---|
| `orf2_pinv`、`orf2_sl`、`orf2_orecomp` | 只改 Inactive fiber、保留基组件第一个分量的重写保持 `PInv`、`SLInv`；`orecomp` 就是这样的重写（子 fiber 上是恒等） |
| `kostep_inv`、`kolrun_inv` | 生命周期步保持 `PInv ∧ SLInv ∧ OKInv`（`PInv` 12-21 起是 `PInvW`，不要 `oTotal`），根保留基组件第一个分量、作用域、私有环境、tick 与 dispose 标记 |
| `final_onorm`、`fresh_onorm`、`pfresh_onorm` | quiet 且无失败的状态，把 Inactive 根换成下一次 begin 会选的在场集合与选择（`onorm`）后是核心的终态，每个 fiber 的选择当前，每个根的在场集合当前 |
| `corr_stepO`、`final_agreeO` | 按秩归纳：对应的根先由更低秩的导出者得到相同的在场集合，再得到相同的选择 |
| `kospawn_confluence` | 两个结束于 quiet 且无失败的执行，`onorm` 之后在改名下一致（同样的组件与活跃性、对应的绑定者、≃ 的服务状态），每个导出名解析相同、平局相同 |

`KeysOptionalDynamic.v`（不用任何公理，2026-12-22）：键 × 可选依赖与编排交错的合流，对应 `ScopedDynamic` 与
`Ext/OptDynamic.v`，范围同 `KeysOptionalSpawn`（`ONoOpt`）。输入插入的是 `oprog` 的组件，`kostep` 以空在场集合插入
（`olab`），作用域由实例 id 给出。根的在场集合会在 begin 时重选，所以根账本只记基组件的第一个分量和插入给出的形状
（`krec`：作用域 `[Rt (oinst c)]`、私有环境为空、tick 为 0），生命周期步保持的正是 `OKRootKeep` 固定的那些。若两次执行
的输入留下同样的存活组件、次序相同，`onorm` 之后按标签对应，每个导出名解析相同、平局相同（`kodynamic_agree`）；推论
`kodynamic_confluence`、`kostatic_assembly`。最后的比较是 `KeysOptionalSpawn.final_agreeO`。

`KeysOptionalSpawnB.v`（不用任何公理，2026-12-08）：去掉 `ONoOpt`，子组件也可以声明可选名。子 fiber 第一次 begin 时
`orecomp` 把父 fiber spawn 的 `(c, [])` 换成按父 fiber 的选择读出的 `(c, S)`，选择也跟着继承，核心有两处精确的检查不再成立，
做法同 `Ext/OptSpawn.v`：

- `Progress.SpawnProv`（子 fiber 的组件是父 fiber 的程序 spawn 的或是反应组件）：每个状态 `γ` 上把核心引理用在表
  `TG [γ]` 上，它只在反应列表上与键的程序不同，加进 `γ` 里子 fiber 的组件（`kidsX`）；生命周期规则不读反应列表。秩沿它照样
  上升，因为子 fiber 的基是父 fiber 的基 spawn 的（`OSpawnProv`）。
- `Episode.Corr` 的 `co_spawn` 一项（子 fiber 的组件就是轨迹里的 spawn 事件）：轨迹不变式改在基组件上读
  （`ProjEpisode.v`），`bse` 去掉可选名的在场集合与选择。

终态上每个 Inactive fiber 都规范化（`onormB`）：根重选在场集合与选择，子 fiber 重选在场集合（选择跟着父 fiber，而父 fiber
的选择是当前的）。这之后每个 fiber 的组件由它的基、父 fiber 的组件、以及导出者秩更低的名字上的 `select` 决定。

| 定理 | 内容 |
|---|---|
| `oib_rf`、`oib_kostep`、`kolrun_invB` | 不变式 `OIB`（`TG [γ]` 上的 `PInvB`、`SLInv`、`OKInv`）沿生命周期步保持，重选 Inactive fiber 的在场集合与选择也保持 |
| `final_onormB`、`efresh_onormB`、`si_onormB` | quiet 且无失败的状态 `onormB` 之后是基组件意义下的终态，每个 fiber 的在场集合与选择当前，子 fiber 的选择是父 fiber 的继承 |
| `fill_root`、`fill_child`、`roots_matchB` | 秩归纳的两步：对应的根（基组件第一个分量、作用域、私有环境、tick 相同）由更低秩的对应得到相同的在场集合与选择；组件相同的父 fiber 下基相同的子 fiber 组件相同 |
| `kospawn_confluenceB`、`kospawn_confluenceB_init` | 两个结束于 quiet 且无失败的执行，`onormB` 之后在改名下一致，每个导出名解析相同、平局相同 |

核心一侧（`ProjEpisode.v`）把秩归纳拆出一个一般形式 `final_agreeG`：根怎样配对（`RootsMatchG`）、配对的根与子 fiber 怎样
补上组件（`FillRootAt`、`FillChildAt`）都作为参数，原来的 `final_agreeB` 是它的特例。

`KeysTripleConf.v`（唯一的公理是函数外延性，来自 `ktstep_core_kostep`，2026-12-08）：三者组合的生命周期执行就是
`oprogE None` 与 `TSpawns` 上 `kostep` 的生命周期执行（`ktlrun_kolrun`，沿途 `TTInv` 保持），所以上面的合流直接适用：
`ktspawn_confluence`、`ktspawn_confluence_init`。前提就是 `KeysOptionalSpawnB` 在 `oprogE None`、`TSpawns` 上的那些，
spawn 出的组件与处理器实例都可以声明可选名。同核心一样，合流说的是生命周期执行，反应（`TReact`）不在里面。

`KeysOptionalCons.v`（唯一的公理是函数外延性，同 `ScopedCons.v`，2026-12-08）：可选依赖一侧的保守性。没有私有名、
依赖都是导出名时，组合与 `Ext/Optional.v`（组件读作可选依赖的组件，`oxp`）在对应关系 `ScopedCons.R` 下走同样的步；
组合的基表就是可选扩展的表（`bprog_oxp`）。分开的地方是 `ScopedCons` 的三处（核心报冲突、实例号已占用、被取代的
fiber 的惰性步），再加一处：子 fiber 的在场集合读父 fiber 的选择（`expected`），可选扩展读现在可见的（`present`）。
根上两者一致（名字有唯一胜出者即可见，`present_eq`）；子 fiber 上，父 fiber 不声明子 fiber 的可选名时子 fiber 读作缺席，
父 fiber 的选择过时时子 fiber 留着旧的，这两种情形两边不同（对拍先查出的就是它们）。`Agree` 要求步所在的 fiber 两边一致。

`ScopedCons.sim` 原来要 `KI`，其中 spawn 的来历（`KSpawnProv`）在 `orecomp` 换掉子 fiber 的组件后不成立；它实际只用到
"子 fiber 依赖的导出名父 fiber 都声明了"。现在一步的三个结果只要弱一些的 `KW`（`WF`、`SI`、`OpKey`、根的选择与作用域
的形状、`CSub`），`KI` 推出它（`ki_kw`）。组合一侧的不变式 `OCI` 是表 `tableK (rsP γ)` 上的 `KI`、`OSpawnProv` 与
`CSub`，沿每一步保持（`oci_step`）；`CSub` 在 `orecomp` 下保持，因为子 fiber 新选的可选名都在父 fiber 的选择里，
而已装上的 fiber 的选择正好列出它的导出依赖。

| 定理 | 内容 |
|---|---|
| `oci_step`、`oci_kw` | `OptNotReq` 与 `OSub` 下 `OCI` 沿组合的每一步保持，并给出 `ScopedCons.KW` |
| `present_eq`、`expected_root` | 对应的状态上，组合里有唯一胜出者的可选名就是可选扩展里可见的；根 fiber 总是一致 |
| `kosim` | `ScopedCons.ok` 成立、步所在的 fiber 一致时，组合的一步与可选扩展同一标签的一步对应（都走且保持对应，或都不走） |
| `ko_back`、`ko_fwd` | 两个方向：组合保持 `Disj` 的一步是可选扩展的一步；可选扩展除排除的三种外的一步是组合的一步 |
| `koback_run` | 组合的执行只在一致的 fiber 上走、每个状态保持 `Disj` 时，是可选扩展的执行 |
| `koback_run_plain`、`kofwd_run` | 子组件不声明可选名（`ChildPlain`）时每个 fiber 都一致，两个方向沿执行都成立，例外只有 `ScopedCons` 的 |

外部读取没有写进三者的组合：它是按世界展开程序体，与两种造表方式都可交换（同 `KeysAsync.unfold_elift`），但没有写出。

**没有做的**：

- `Resolved` 不在链接条件下时的刻画。可达状态里的未解析项就是 `inherit` 对父 fiber 没解析的名字给出的 `[]`，`own`
  正为它而设；但 `own` 一旦改写这些项，`si_child` 就不成立，键扩展没有现成的不变式可以对着它陈述刻画，没有做。
- 外部读取进三者组合（见上）；Cordis 适配层一侧的组合（对拍只驱动 rt.js）。

**与 rt.js 逐步对拍**（`difftest/ExtractKeysExt.v`、`difftest/keysext/`，见 difftest/README.md "键卫生组合的对拍"）：
`kostep` 与 `kistep` 各一个组件库，长度 4 的 268 600 次与 72 424 次运行全部一致。
