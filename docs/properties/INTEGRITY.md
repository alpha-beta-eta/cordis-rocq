# 完整性：谁能改一个键，能怎样改

[LOCALITY.md](LOCALITY.md) 问"一次改动的后果传到哪里"，本文问"一个插件自己的步骤能改什么"。结论有三层：

1. **谁能改。** 插件只能改自己和子 fiber 的记录，以及自己声明的键（`deps` 或 `provs`）。对组件和服务都没有前提。
2. **能怎样改。** 可以再给每个键规定"别人可用的操作"。组件体都遵守时，只要提供者没有走步，这个键就一直绑定着，状态只沿这些操作和它们的撤销移动。
3. **不必逐对检查。** 有了这样的规定，操作之间是否独立由服务作者对开放的操作查一次，组件各自守规，就得到恢复与合流。

| 定理 | 一句话 | 文件 |
|---|---|---|
| `key_step` | 一步只有四种方式改变一个键的绑定，并且只有声明它的 fiber 能做 | `Integrity.v` |
| `fiber_frame` | 一步不改别的 fiber 的记录；唯一的例外是父 fiber 请子 fiber 退出 | `Integrity.v` |
| `integrity`、`integrity_reachable` | 插件 U 走的整段执行，不改 U 以外的 fiber 和 U 没有声明的键 | `Integrity.v` |
| `key_blame` | 任意执行中，绑定变了，就能指出是哪一步、哪个声明了它的 fiber 改的 | `Integrity.v` |
| `outsider_step`、`outsider_run` | 提供者不走步时，键保持绑定，状态只沿开放的操作移动 | `KeyPolicy.v` |
| `outsiders_keep` | 开放的操作及其撤销都保持的事实，别人破坏不了 | `KeyPolicy.v` |
| `outsiders_keep_item` | 别人放进去的东西，旁人拿不走 | `KeyPolicy.v` |
| `base_safe`、`entry_safe`；`base_overwritten`、`entry_retracted` | 只许追加的键：两条保证与两个边界 | `Examples/KeyPolicyEx.v` |
| `policy_covers` | 组件都守规，则可能相遇的操作对都在策略允许的对里 | `PolicyMeet.v` |
| `policy_recovery`、`policy_confluence`、`policy_static` | 汇总定理的恢复与合流两档，前提换成"服务查一次，组件各查各的" | `PolicyMeet.v` |
| `policy_open_confluence`、`policy_link` | 只问装着的组件；加新组件时不问任何操作对 | `PolicyMeet.v` |

都不用公理。

## 1. 单步

`key_step`：一步之后，键 k 的绑定要么不变，要么某个声明 k 的 fiber n 走了 `L-Step` 或 `L-Undo`，并且改法是下面四种之一（`KeyMove`）：

| 改法 | 之前 → 之后 | 谁 |
|---|---|---|
| 操作 | 绑定仍在，pid 与拥有者不变，状态换成操作的结果 | 声明 k 的 fiber |
| 撤销一次操作 | 同上，状态换成逆作用的结果 | 同上，逆取自它自己的累加器 |
| 提供 | 无 → 新绑定，拥有者是 n | `provs` 里有 k 的 fiber |
| 撤回 | 绑定 → 无 | 拥有者 |

已有的 `Ordering.value_moves` 只讲前两种，并且只说"值变了"；这里补上绑定的新建与删除，也给出了具体的操作。

`fiber_frame`：已有名字的 fiber 中，只有这一步所在的 fiber 会变；此外 `L-RetireChild` 会给子 fiber 打上 `disposed` 标记，子 fiber 的其余记录不变。新 fiber 只能取当时的计数器作名字，来历由 `new_origin` 给出：编排者插入，或这一步所在的 fiber 生成。

## 2. 整段执行

**插件取组件的集合 U**，对 spawn 与反应处理器封闭。不取 fiber 的集合，因为执行中会生成新 fiber，声明也写在组件上。

`RunOf U γ γ'` 是每一步都由 U 走的执行：步骤在 U 的某个 fiber 上，或者插入 U 的一个组件。在 U 的 fiber 上的 `O-Dispose`、`O-Restart` 等编排者动作也算在内，它们的后果同样落在 U 里。

`Integ U γ γ'` 说：

- U 以外的 fiber 记录不变，空着的旧名字仍然空着；
- 新 fiber 都属于 U，留下的 fiber 不换组件；
- U 的组件都不声明的键，绑定完全不变：是否绑定、pid、拥有者、状态；
- 计数器只增，旧的日志不变。

`integrity_reachable`：从任何可达状态出发，`RunOf U γ γ'` 推出 `Integ U γ γ'`。到达 γ 的那段执行可以是任何人走的。

证法与 seL4 的完整性证明（Sewell 等，ITP 2011）相同：关系自反（`integ_refl`）、传递（`integ_trans`）、单步成立（`integ_step`），再对执行归纳。多出来的一条不变式是 `Fam`：U 的 fiber 的子 fiber 也在 U 中，用在 `L-RetireChild` 上。

**别的插件穿插走步时**用 `key_blame`。它不需要 U：任意执行里，键 k 的绑定要么首尾相同，要么可以指出其中一步，由一个声明 k 的 fiber 用四种方式之一改了它。反过来读：一段执行里没有声明 k 的 fiber 走步，k 就原样不动。

### 权限，不是权威

这条定理约束插件**直接**能改什么（Miller 所说的权限），不约束它能**引起**什么（权威）。插件改了一个共享的键以后，读这个键的插件可能随之去改别的键；那一步算在后者头上。间接的后果由 [LOCALITY.md](LOCALITY.md) 的 L1、L2 与 C-loc 界定。

定理说的是键和 fiber，不是宿主的全部状态：不经服务操作的写入（直接改全局对象、写文件）不在模型里，要由插件契约禁止（[CONTRACT.md](../CONTRACT.md)）。

## 3. 按键限定别人可用的操作

### 3.1 为什么需要

第 2 节对共享的键没有约束力。插件只要在 `deps` 里写上 k，就能在 k 上做服务提供的任何操作，包括覆盖提供者的数据。`base_overwritten` 是一个最小的例子：依赖者声明了键 0，把提供者设的底表清空，完整性定理照样成立。

原来的区分只有两档：私有键（别人什么都不能做）和公共键（别人什么都能做）。多数服务要的是中间一档，例如别人可以登记条目，但不能改配置。

### 3.2 策略

策略 `A : K -> Op -> Prop` 给每个键规定提供者以外的组件可用的操作。组件 c 守规（`Policed A c`）是指：它的组件体在自己不提供的键 k 上，只可能做 `A k` 里的操作。

- **不改演算的规则。** 策略是加在组件表上的静态条件，核心定理全部照用。
- **提供者不受限。** 提供者的子 fiber 是另外的组件，不提供 k，所以同样受限。
- **依据是操作本身，不是返回值。** `Policed` 考虑组件体的所有分支；只用操作名写策略时，逐处检查操作名就够了。

这一想法来自 Devriese、Birkedal 与 Piessens（EuroS&P 2016）：他们给每个对象配两个转移关系，对象整体允许的转移 φ，和当前代码有权做的转移 φ_pub ⊆ φ。这里 `A k` 生成的就是 φ_pub。

### 3.3 保证

**撤销必须算进去。** 别人开放的不只是操作，还有这些操作的撤销，因为别人随时可能卸载。所以一次开放的移动（`OpenMove`）是 `A k` 中的一次操作，或者它可能给出的一个逆。

- `outsider_run`：表里的组件都守规，一段执行里提供者没有走步，那么 k 始终绑定，pid 与拥有者不变，状态从头到尾由若干次开放的移动连成。
- `outsiders_keep`：状态上的谓词 J 若被每个开放的操作和每个逆保持，就被这段执行保持。

第二条对"条目不被删掉"没有用：撤销一次追加就是删掉一个条目，J 不被所有的逆保持。但那只会是作者自己在删。`outsiders_keep_item` 把这一点说出来：

> 设 fiber m 的累加器里有一个 token 为 t₀ 的撤销项。m 与提供者都没有走步时，J 只要被 token 不是 t₀ 的开放移动保持，就被整段执行保持。

依据是两条已有的事实：撤销项只由持有它的 fiber 执行；不同 fiber 的撤销项 token 不同（`Recovery.pv_tok`）。服务作者要证的只是"带别的 token 的操作和撤销不碰这个条目"。操作只增删自己 token 名下条目的服务都满足。

### 3.4 例子：只许追加的键

`Examples/KeyPolicyEx.v` 的键有一张底表和若干条目。`Append` 开放，`SetBase` 留给提供者。

- `base_safe`：提供者不走步时，底表不变。
- `entry_safe`：提供者和条目的作者都不走步时，条目还在。
- `base_overwritten`（边界）：表里有一个依赖者用 `SetBase`，底表就被清空。
- `entry_retracted`（边界）："只许追加"不等于"条目只增不减"。作者卸载，它自己的条目就消失。这正是恢复精确性要求的，不应当禁止。

### 3.5 没有做的

- **运行时的强制。** 策略现在是静态条件。要在运行时拦截，服务得知道调用者是谁，或者提供者交出一个削弱过的句柄；前者要改 `run` 的接口。
- **读的限制。** 操作的返回值不受策略约束，机密性不在本文范围内（[authority_noninterference.md](../research/close-reading-bcd/authority_noninterference.md) 第三节第 3 条）。

## 4. 用策略代替逐对的检查

### 4.1 问题

恢复精确性与合流都要求：两个组件可能在同一个键上做的操作彼此独立（`Summary.Covers`）。这是对**组件对**的条件，作者一个人查不了，新插件要和已装的每一个插件对一遍。

策略把它拆成互不相干的两半。这里的策略是一对：`A k` 是不提供 k 的组件可用的操作（第 3 节），`B k` 是提供者可用的。

| 谁 | 查什么 | 查几次 |
|---|---|---|
| 服务作者 | 策略允许的操作满足 `RevPolicy`（恢复）或 `ConfPolicy`（合流） | 每个服务一次 |
| 插件作者 | 自己的组件守规（`InPolicy`）：提供的键上只用 `B`，其余的键上只用 `A` | 每个组件一次，不看别的插件 |

服务作者要查的操作对（`Meet`）是 `A k` 与 `A k`、`A k` 与 `B k`。**`B k` 与 `B k` 不必查**：同一个键不会同时有两个提供者，所以提供者专用的操作之间可以不独立。

### 4.2 结论

- `policy_covers`：表里的组件都守规，`Covers Meet` 就成立。汇总定理的各条随之得到：`policy_recovery`、`policy_confluence`、`policy_static`。
- `policy_open_confluence`：只要求装着的组件守规、有秩、对 spawn 与反应封闭，表里没装的组件可以任意。
- `policy_link`：已装的 S 与新来的 P 各自合格时，合起来合格的附加条件只有一条，P 中的新组件不在 S 的组件之下。与 `OpenWorld.link_checked` 相比，`Compat` 里关于操作对的那一项没有了。

秩仍然是跨组件的条件，策略管不到它。

服务规格也只问策略允许的操作。服务可以带着不可交换的操作，只要不开放。

### 4.3 例子

`Examples/PolicyMeetEx.v`：

- **只许追加的键。** 提供者什么都能做，别人只能追加。`log_rev_policy` 查一次，得到恢复精确性（`log_recovery`）。`SetBase` 与自己不独立（`setbase_clash`），但它只归提供者用，所以没有妨碍。两个依赖者都用 `SetBase` 的表，则没有任何关系能同时满足 `Covers` 与撤销独立（`bad_uncovered`）。
- **计数。** 服务有"加 z"和"翻倍"两种操作，两者不可交换（`double_clash`）。策略只开放"加 z"，于是任何守规的表都合流（`tally_confluence`）。

### 4.4 没有做的

- 恢复精确性只有"整张表守规"的版本，没有只问装着的组件的版本。
- 没有和 `RecoveryDep` 的收窄（依赖者对提供者不需要独立性）叠加。
- 没有接进 EDSL 或链接期检查 `checker/link/`。

## 5. 文献

- T. Sewell 等，*seL4 Enforces Integrity*，ITP 2011。单步关系加传递性的证法。
- M. S. Miller，*Robust Composition*，2006。权限与权威的区分。
- D. Devriese、L. Birkedal、F. Piessens，*Reasoning about Object Capabilities with Logical Relations and Effect Parametricity*，EuroS&P 2016。公开转移。

前两篇的精读在 [authority_noninterference.md](../research/close-reading-bcd/authority_noninterference.md)，第三篇在 [representation.md](../research/close-reading-a/representation.md) 的 A09。
