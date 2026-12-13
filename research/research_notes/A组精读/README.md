# A 组精读：综合

A 组文献（[reading-list.md](../../reading-list.md) A 组）的精读笔记共四份。本页把它们合成一份设计依据，服务于两件事：P1 可替换性的"不同形状"版本，以及 P2 无毛刺。

| 笔记 | 读的文献 | 回答的问题 |
|---|---|---|
| [p2_consistency.md](p2_consistency.md) | A01 REScala、A02 TVC、A03 opacity | P2 怎么陈述，按什么顺序证 |
| [representation.md](representation.md) | A04 Mitchell、A10f Ahmed–Dreyer–Rossberg、A10d Hur 等、A10e Koutavas–Wand、A10j Sumii–Pierce、A09 Devriese 等 | P1 的关系怎么定义，完备性那一半 |
| [simulation.md](simulation.md) | A10b Namjoshi、A10c Leroy、A10g Abadi–Lamport、A10h Lynch–Vaandrager、A10a Browne 等、A10i Sangiorgi | 不同形状要用哪种模拟，名字怎么对应 |
| [full_abstraction_dsu.md](full_abstraction_dsu.md) | A05 Abadi、A06 Patrignani 等、A07 Abate 等、A08 Hayden 等 | 全抽象与鲁棒保持，更新正确性 |

几份扫描件（A04、A10a、A10g，以及 B02、C01）重做了 OCR，放在下载目录里，文件名带 `_ocr` 后缀。A10i Sangiorgi 只有 PostScript 版，读的是从中抽出的文字，数学符号是乱的。

## 1. P1 不同形状：结论

### 1.1 证法

- **模拟的种类。** 用 Leroy 定义 12 的 star 图：对一个对称关系证一次，另一个方向由翻转引理得到。这相当于把 Namjoshi 的 well-founded bisimulation 用到本演算上。
  - 外部步要两边同时对应，内部步可以停顿。
  - 内部步只有一种：被替换插件自己的 fiber 在私有键或纯读取上走的 `LStep`、`LUndo`。是不是内部步，要看状态，不能只看标签。
- **不需要的东西。**
  - backward simulation 和 prophecy 变量都不需要，因为所有选择都是外部标签，两边在同一时刻对应。
  - 会演化的世界、步数索引、关系集合也都不需要。私有键就是 Ahmed 说的"岛"：在 `PProvide` 时分配，只有拥有者能碰，值不外流，也没有重入。
- **度量。** 度量可以不要：内部步不产生 fiber，每走一步都让有限的程序或撤销表变小，所以停顿不会无穷。追平靠 `ProgS` 的归纳结构。保留一个 nat 度量的成本很低，也为以后转移无穷执行上的性质留了接口。

### 1.2 关系的形状

- **公共键。** 公共键上的状态关系固定为 `Observe.v` 的 `Indist`。
- **私有部分。** 私有部分要关联整个配置，也就是程序位置加上拥有者实例的全部私有存储，而不是逐键关系的乘积。
- **名字。** 关系里携带一个单调增长的部分双射 β，在 fiber 名、pid、token 之间建立对应。β 只关联由对应的公开步取得的名字，私有的 pid 与 token 不进入 β。
- **token。** 先假设操作结果与 token 无关，也就是 `Dynamic.v` 已有的假设 `HTI`。如果服务的状态里确实存了 token，就要把 R 改成以 β 为下标，这正是 Kripke 逻辑关系的形状。
- **输出。** 输出可以只要求相关，不必相等。代价是必须按键索引，因为一个键上的输出喂给的是同一个键上的后续程序。

### 1.3 能保持什么

| 观察 | lockstep 版（`Subst.v`） | 不同形状版 |
|---|---|---|
| 失败、共享键上的服务状态 | 精确 | 精确 |
| 外部标签迹 | 相等（`run_same_labels`） | 在 β 下相等 |
| `quiet`、`settled` | 同时成立 | 另一侧追平内部步之后才对应 |
| 公共可观察（`Indist`） | 是 | 是 |

### 1.4 分期

两份笔记的建议合在一起，分四期：

1. **S0（同形状，改基础设施）。**
   - 把 `Subst.v` 改成按键索引的 `R : K → St → St → Prop`，允许输出相关而不相等。
   - 关系里带上 β，取 β 为恒等即可还原现有的 `step_rel`。
   - inilog 要知道每个 pid 属于哪个键。
   - 这一期没有停顿，用已有证明的骨架检验改名设施。
2. **S1（私有操作的跳过）。**
   - `ProgS` 加入两侧的私有 `POp` 跳过，`AccS` 加入私有 `UOp` 的跳过。
   - 证明 star 图与翻转引理，推到执行，再给出推论。
3. **S2（私有 provide 与纯读取）。**
   - 私有 `PProvide` 的跳过，pid 不进入 β。
   - 纯读取只能在受限条件下删去：结果不被使用，并且紧接着就是同一个键上的操作。否则旧视图失败的时机会把它暴露出来。
4. **推论。**
   - 在静止状态上按规范名对齐（CN）的弱版本，作为里程碑或最终推论。
   - `upgrade_as_restart`：Hayden 的合并程序在演算里是现成的，把新旧两行放进同一张表即可。

规模估计为 1900–2750 行，`Subst.v` 现在是 585 行。

### 1.5 主要风险

- **遍历 `names` 的派生量。** `relied`、`has_child`、`conflict` 都遍历 `names`，而两侧的 `names` 长度不同了。它们要改成借助 `WF` 来陈述，lockstep 版用不到这一步。
- **token 存进服务状态。** 这种服务要走以 β 为下标的 R（1.2 节）。
- **私有操作的前提。** 要假设私有操作不会失败。还需要一条引理：私有 pid 不会被别的 fiber 解析到。
- **卸载的时机。** 卸载可能从一段私有块的中间开始。

### 1.6 另一半（完备性）与全抽象

- **soundness 方向。** `Subst.v` 给出的是 soundness 方向：关系相关，则不可区分。
- **反方向。** 对 `ProgR` 而言反方向不成立，多一次被忽略的读取就是反例。
  - 对组件模拟，反方向很可能成立，前提是上下文能产生任意公共结果。证法可以照 Koutavas–Wand 的 Theorem 5.4。
  - 对状态依赖、R 取 `Indist` 的精化版，反方向也很可能成立。
- **反向翻译。** `ClosureProj.v` 已经是一个反向翻译，形状接近 RSCHC。
  - 现在只有安全这一层对任意上下文鲁棒。
  - "鲁棒的 Summary"是一个候选陈述：好插件不论别人怎样，都保住自己的保证。
- **加入派发后的反例。** 一旦加入派发，`subst_prepend` 就不再成立（`bus_no_commute`）。

## 2. P2 无毛刺：结论

- **对应关系。** 版本对应 pid。
- **P2c（闭包一致）。** 每个 fiber 上游闭包里的每个键都解析到唯一的、仍然绑定着的 pid。这就是 FRP 意义下的 glitch freedom。它可以由 `provider_outlives` 对深度归纳证明，对任何调度、任何输入都成立。
- **ReachTwice 不是毛刺。** 它推翻的只是 L4 和多输入下的 Fresh。
- **TVC。** TVC 在原文里是 POPL'08 的 Theorem 3.1 与 Corollary 3.2（技术报告 Theorem B.18），是纸面证明，没有机械化。

| 性质 | 内容 | 难度 |
|---|---|---|
| P2c | 闭包一致 | 低：`provider_outlives` 加深度归纳 |
| P2a | 激活时一致 | 低：`step_coherent` 与 `pinv_step` 的具名推论 |
| P2b | 落定时一致 | 低：由 `settled` 推出 |
| P2-tvc | 每段生命归于单一视图 | 中：`EPInv` 要扩展到 Unloading |
| Fresh | 单输入时的严格当前性 | 中：应能从 `ReachOnce` 的 `UInv` 读出 |
| P2s | 多输入在途时可串行化（opacity 式） | 高：带幽灵输入标签的无环图 |

建议的顺序：P2c → P2a/P2b → P2-tvc → Fresh → P2s。

## 3. P4 的线索

- **持久部分。** P4 需要模型里有一个不随撤销消失的持久部分。
- **迁移。** 有了持久部分，Hayden 的 conformable spec 就成为 `R` 取迁移函数 τ 的图的 Subst。

## 4. 两条主线怎么排

| 项 | P2c | P1 S0 |
|---|---|---|
| 成本 | 小，几百行，几乎全用现有不变式 | 中，要重写 `Subst.v` |
| 意义 | 立刻把 `PROPERTIES.md` 2.2 节的"近似"变成定理 | 是 S1、S2 的前提 |

两者互不依赖。
