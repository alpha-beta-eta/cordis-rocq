# 模型扩展:可选依赖、编排者、交集生命期

[PLUGIN-AUDIT.md](../audit/PLUGIN-AUDIT.md) 的"对形式化的影响"一节列出了真实 dsh 插件需要、而核心模型没有的机制。本文按影响的插件数排序,给出前三项的设计:

1. 可选依赖;
2. 编排者义务;
3. 交集生命期的效应。

第四项"外部持久世界"不在本文范围内。它的起点是 [`NoMigration.v`](../../theories/NoMigration.v):在服务的逆与状态无关 (`UniformInv`)、满足 `RevAfter`、组件完整提供时,核心演算撤回 provision 时状态 ≃ 初始状态,卸载之后能留下来的东西只能在演算跟踪的效应状态之外。

第 2.4 节的监督者是编排者的一种,也在本文,升级与监督非根 fiber 见 2.7 节。第 2.5 节让编排输入由 fiber 发出,第 2.6 节的 group 对账是这样的一个发出者。第 7、8 节是后来加的两项:局部回卷、持久表与原子升级。

各项都已形式化,不依赖公理 (个别用到函数外延性的地方另行说明)。正文按结果写,逐日的进度见提交历史;节号与阶段编号 (第 6 节) 在别处有引用,保留不变。

## 0. 隔离与方法

**隔离。**

- 扩展放在 `theories/Ext/`,逻辑名 `Cordis.Ext.*`,列在 `_CoqProject` 末尾,由 `build.sh` 一并编译。
- 依赖是单向的:扩展 import 核心,核心不 import 扩展。可以用 `grep -rn "Cordis.Ext\|Ext\.Optional" theories/*.v theories/Services theories/Examples` 检查,结果应为空。
- 核心文件 (`theories/*.v`,包括 `Summary.v` 的四层汇总定理)、[DESIGN.md](../calculus/DESIGN.md)、[RULES.md](../calculus/RULES.md) 和博客笔记 `dsh0.rkt` 都不因扩展而改动。

**方法:归约到核心。** 能归约的地方,扩展的一步定义为"在为该状态选定的组件表下走一步核心 `step`",外加少量不碰服务状态、不碰累加器的簿记步。

- 核心的定理都对任意组件表 `prog` 陈述,所以单步性质 (`preservation`、`Ordering` 中的各条、`quiet_settled`) 对扩展直接成立。
- 只有核心没有的步需要新证明。

每项扩展的结论按汇总定理的四层分列:

| 记号 | 含义 |
|---|---|
| **保守** | 由核心定理加一个小引理导出,不重证 |
| **推广** | 需要新的证明,但沿用核心的证明结构 |
| **不覆盖** | 扩展后不再成立,或不在本扩展范围内 |

## 1. 可选依赖 (`Ext/Optional.v`、`Ext/OptProgress.v`,已形式化)

### 1.1 动机

审计中过半插件的 S1 (读未注入的服务) 和 C2 (启动分支依赖服务在不在) 来自同一种写法:

```ts
const llm = ctx.get('llm')   // 没有 inject
if (llm) { ... 登记 A ... } else { ... 登记 B ... }
```

作者这样写,是为了在缺少该服务的宿主上不停在 PENDING。核心模型只有必需依赖,这种写法只能记为越界 (差异 m)。

### 1.2 语义

**组件声明** (`XComponent`):

| 字段 | 含义 |
|---|---|
| `xdeps` | 必需依赖,同核心 |
| `xopt` | 可选依赖:有就用,没有不等 |
| `xprovs`、`xreacts` | 同核心 |
| `xbody : (K → bool) → Prog` | 启动程序,按可选依赖是否在场选择变体 |

**在场集 S**:加载开始时 (`L-Begin`),`xopt` 中提供者处于 Active 的键 (`present`)。

- 启动程序取 `xbody (∈ S)`,覆盖 C2。
- S 中的键进入视图 ω,程序可以对它执行 `POp`,覆盖 S1。
- 不在 S 中的可选键与未声明的键一样,读取会失败。

**在场集变化时一律重载。** 加载中或已 Active 的 fiber,只要当前的在场集不再等于加载时的 S (`fresh` 为假),扩展目标就是 ⊥,fiber 中途放弃或离开,之后按新的在场集重新加载。

- 出现和消失两个方向都重载。
- 否则 S 取决于提供者恰好何时激活,终态与调度有关,合流必然失败。
- "可选依赖出现时不重载"的写法不建模。它只能保住第 0–2 层;运行期才去读的服务应放进反应 (`O-React`)。
  这样写合流就不成立:`theories/Counterexamples/Reluctant.v` 把它写成 `rstep` (只在选中的可选键消失时重载,即 OSGi DS 默认的 reluctant 策略),在 `Ext/Examples.v` 的系统上,同样的输入、两种调度都停在无失败的 quiet 状态,B 的在场集与登记的工具却不同 (`reluctant_not_confluent`)。

**可选依赖不阻止激活。** fiber 是否 Active 只取决于必需依赖。

**组件义务**,在核心义务之外再加两条:

1. `xopt c` 与 `xprovs c` 不相交。否则 fiber 一激活,自己就出现在自己的在场集里,随即重载、撤回、再加载,无限循环。这一条由第 2 条推出:提供者到可选依赖者也是 `XAbove` 的边,自己提供自己的可选依赖会让秩严格小于自己。
2. 秩沿可选依赖边也严格递增 (`XAbove`)。否则两个互为可选依赖的组件可能互相触发重载,永不停止。

### 1.3 规则

fiber 的组件记为二元组 (c, S),S 是加载开始时的在场集。核心组件表 `prog'` 把 (c, S) 读作:

```
deps  (c,S) = xdeps c ++ (S ∩ xopt c)
provs (c,S) = xprovs c
body  (c,S) = lift (xbody c (∈ S))     -- lift:spawn 出的子组件记为 (c', [])
reacts(c,S) = [(c', []) | c' ← xreacts c]
```

| 标签 | 规则 |
|---|---|
| `X-Begin n` | `θₙ = Inactive None`:先把 n 的组件换成 (c, present γ c) (`recomp`),再走核心 `L-Begin` |
| `X-Step n` | 在场集未变 (`fresh`) 时走核心 `L-Step`,否则不能走。核心 `L-Step` 在 target 变化后仍可落地 (DESIGN.md 差异 h);在场集变化之后的落地不在扩展之内 |
| `X-Divert n` | 在场集未变时走核心 `L-Divert`;变了时,`Loading _ acc ω` 直接进入 `Unloading acc ω None` |
| `X-Leave n` | 同上,对 `Active acc ω` |
| 其他标签 | 核心规则;`O-Insert c` 插入 (c, []) |

**与核心的对应:**

- `xstep_core`:扩展的每一步是以下三者之一:
  - 核心的一步;
  - 换组件 (`recomp`) 再走核心 `L-Begin`;
  - 核心的 `O-Restart`。在场集变化而核心目标未变时的 `X-Divert`/`X-Leave` 就是 `O-Restart`:fiber 未退役,否则核心目标已是 ⊥,走的是核心 `L-Divert`/`L-Leave`。
- `xstep_fresh`:反过来,在场集未变的 fiber 上,`X-Step`/`X-Divert`/`X-Leave` 就是核心规则。
- `xstep_conservative` (保守性):在每个 fiber 的在场集都是当前的状态上 (`AllFresh`),扩展的一步就是 `prog'` 下核心的一步。没有任何可选依赖 (`NoOpt`) 而所有组件都是 (c, []) (`Plain`) 是它的特例 (`plain_allfresh`)。
- `xrun_conservative`:`NoOpt` 时整段扩展执行就是核心执行 (从初始状态出发是 `xrun_conservative_init`),扩展可达的状态都是 `Plain` 的 (`plain_xreachable`)。证明用核心的 `CatalogExtension.catalog_step_preserved`,不逐条规则证。

### 1.4 哪些定理成立

| 层 | 状态 | Rocq |
|---|---|---|
| 0 安全 | **保守**。`WF` 只在 fiber 已安装时读依赖,且提供集合与 S 无关,所以给 Inactive 的 fiber 换组件保持 `WF` (`wf_recomp`)。其余步由核心 `preservation` 保持。于是核心 `Ordering` 的单步定理 (`provider_outlives`、`withdraw_waits`、`unload_waits`、`parent_waits_child` 等) 在每个扩展可达状态上成立,对其中的核心步直接适用 | `wf_recomp`、`xpreservation`、`xwf_reachable` |
| 1 活性:不死锁 | **保守**,经过一处转换,见下文 | `xquiet_settled`、`xquiet_settled_reachable` |
| 1 活性:终止 | **推广**,已证。见 1.4.1 | `xtermination`、`xno_infinite_run`、`xtermination_reachable` |
| 2 恢复 | **保守**,已证。重选在场集不碰存储和累加器,保持核心的不变式 `R` (`R_transfer`) 与 `Prov` (`prov_recomp`);其余步就是核心步,用核心的 `R_step`。覆盖任意扩展执行 (含编排与 `O-React`)。良态只对某个变体体里出现的操作要求 (`Recovery.OpUsed`,对 `prog'`) | `xrecovery_exact`、`xrecovery_from_init` (`Ext/OptRecovery.v`) |
| 3 合流:控制状态,不含 spawn | **推广**,已证。见 1.5 | `xcontrol_confluence` |
| 3 合流:服务状态,不含 spawn | **推广**,已证。见 1.5 | `xstate_confluence` |
| 3 合流:含 spawn | **推广**,已证,子组件也可以有可选依赖。见 1.5 | `xspawn_confluence` |
| 3 合流:与编排交错 (论文定理 80) | **推广**,已证,子组件也可以有可选依赖。见 1.5 | `xdynamic_agree`、`xdynamic_confluence`、`xstatic_assembly` |

#### 1.4.1 终止 (`Ext/OptTermination.v`)

核心的度量不能照用:它读核心目标,而可选依赖刚出现的 fiber 核心目标没变,却必须重载。可选依赖、键、键 × 可选依赖三者是同一种"重选扩展",度量与下降的论证写在通用文件 `Ext/Reselect.v` 里。它是 `TermWF.v` 的良基度量,只改两处:加载中或 Active 的 fiber 要选择 (这里是在场集) 仍是当前的、且核心目标等于视图,才算"在目标上"(`rtis`);卸载将尽或 Inactive 的 fiber 会不会再加载,按重选之后的目标判断 (`bt`)。度量按秩分层,每一步按字典序下降 (`Reselect.phiR_drop`),程序不必有界。

**成立的原因。** 一个 fiber 的一步,不改变秩不高于它的 fiber 所读的键 (必需与可选) 的可见性,也就不改变它们的在场集 (`vis_stable`、`present_stable`)。这依赖秩沿可选依赖边也递增,是可选依赖自己的部分,作为 `Reselect` 的前提 `HS` 交出去 (`stable_fiber`);重选只改被重选的 fiber 的组件,也交出去 (`prep_recomp`)。核心的 `lstep_effects_w`、`tinvw_step` 经表 `OptProgress.progG` 使用 (`Reselect.tab`),不变式是 `XTInv`:`XInv` 加上核心的 `SpawnOwn`。

**结论。** `xtermination`:满足 `XTInv` 的状态在扩展生命周期步下可及 (Acc)。`xno_infinite_run`:不存在无限的扩展生命周期步序列。`xtermination_reachable`:任意扩展执行 (含编排与反应) 到达的状态都是如此;不带不变式的形式 `xno_infinite_run_reachable` 供汇总定理 `xsum_live` 使用。不要变体有界。

**不死锁定理的转换。** 核心 `quiet_settled` 要求 `Inv2`,其中一条是"子 fiber 的组件是父组件可能创建的"。X-Begin 把子 fiber 的组件从 (c, []) 换成 (c, S) 以后,这条不再字面成立,按基组件 c 仍然成立 (`XSpawnProv`)。于是核心定理用在表 `progG γ` 上:它把 γ 中现存子 fiber 的组件加进处理器列表,生命周期规则不读处理器列表,所以生命周期步与 `prog'` 相同 (`step_G`);良基性由基组件上 `XAbove` 的良基给出 (`above_G`、`wf_G_above`)。`xquiet_settled` 只要 `XAbove` 良基 (`Hwf`),有秩且有上界时由 `xrank_wf` 得到。

结论:扩展意义下静止的状态,按核心的意义是稳定的 (`settled`);而且每个 Active 的 fiber 的在场集都是当前的 (`fresh`)。所需的不变式 `XInv` (`WF`、`Prov`、pid 唯一、`XSpawnProv`) 在扩展可达状态上成立 (`xinv_reachable`)。

### 1.5 合流

四档都已证,对应核心第 3 层的各部分。在核心的条件 (秩、服务的合流假设、终态无失败) 之外,对基组件再要求:

- 秩沿可选依赖边也递增 (`XAbove`);
- 不含 spawn 的两档要每个变体都不 spawn (`xNoSpawn`),变体不必有界;
- 只有控制状态一档 (`xcontrol_confluence`) 还要每个变体完整提供 c 可能提供的每个键 (`xTotal`),以及秩的上界 (`Hbnd`,只用来经 `xrank_wf` 得到 `XAbove` 良基);服务状态、含 spawn、与编排交错各档都不要。

服务假设 (`HRI`、`HCom` 等) 对表 `prog'` 的 `CoPair` 陈述,即对两个可能相遇的组件的任意变体中的操作陈述;`Hwb`、`HUI`、`HTI` 只对某个变体体里出现的操作 (`OpUsed`,对 `prog'`) 要求。同一个组件 c 的两个变体 (c, S1)、(c, S2) 提供同样的键,核心的 `CoPair` 豁免提供集合相交的一对,所以它们不算相遇。

| 档 | 结论 | Rocq |
|---|---|---|
| 控制状态 | 从同一个满足 `CInv` 的状态出发,两次只含扩展生命周期步 (`XLRun`)、终于静止且无失败的执行:fiber 集合与基组件相同;Active 集合相同,每个键由同一个 fiber 提供;每个组件的当前在场集相同,所以对应的 Active fiber 运行同一个变体 | `xcontrol_confluence` (`Ext/OptConfluence.v`) |
| 服务状态 | 同一个键上绑定的服务状态 ≃;起点只要 `PInvW` 与 `NoSpawnInv` | `xstate_confluence`、`xconfluence_no_total` (`Ext/OptState.v`) |
| 含 spawn | 从满足 `XP`、`SLInv` 的状态出发 (初始状态满足,`xp_init`、`xspawn_confluence_init`),两个规范化终态在重命名意义下一致 (核心的 `Agree`);被 spawn 的组件、处理器也可以有可选依赖 | `xspawn_confluence` (`Ext/OptSpawn.v`) |
| 与编排交错 (论文定理 80) | 见本节末 | `xdynamic_agree`、`xdynamic_agree_perm`、`xdynamic_confluence`、`xstatic_assembly` (`Ext/OptDynamic.v`) |

**规范化。** 终态中 Inactive fiber 的在场集 S 可能过时,两个终态的组件在那里未必相等,所以比较的是规范化的终态 `norm γ`:每个 Inactive fiber 的 S 换成终态的在场集,其余一概不变。规范化保持不变式、绑定与稳定性 (`final_norm`),之后每个 fiber 的在场集都是当前的 (`Fresh`、`fresh_norm`)。

**控制状态的证明。** `CInv` 与"fiber 集合和基组件不变"(`XStatic`) 沿扩展执行保持 (`cinv_step`、`lstep_static`;换组件只改 Inactive fiber 的 S,`cinv_recomp`)。静止时,一个 fiber 是 Active 当且仅当它的**必需**依赖都由 Active 的 fiber 提供 (`xactive_iff`):一个方向取自核心的 `active_iff`,另一个方向是否则 `X-Begin` 可走。这个方程只涉及基组件,沿秩只有一个解 (`xfix_unique`)。一个键可见当且仅当它由 Active 的 fiber 提供 (`visible_iff`,对任何状态成立),所以在场集相同;再由 `xquiet_settled`,Active fiber 的 S 就是当前在场集。

**服务状态的证明。** 走核心 `StateConf.confluence_no_total` 的路线:对基组件的秩做一次归纳,比较活跃性、Active fiber 的在场集与轨迹 (`xagree`,在场集由更低秩上的绑定读出,`vis_move`),不规范化终态,最后套核心的 `state_agree`。要 `xTotal` 的旧路线仍留在文件里:`PInv` 对 Inactive fiber 换组件保持 (`RF`、`rf_pinv`),规范化终态以后套核心的终态比较 (`final_states_agree`)。

**含 spawn 的证明。** 子 fiber 可以有可选依赖时,`X-Begin` 把它的组件从父程序写死的 spawn 目标 (c', []) 改成 (c', S),核心按组件的完整值检查子 fiber 的两处都不再成立:`Progress.SpawnProv` (属于 `Inv2`) 与 `Episode.Corr` 的 `co_spawn` 情形 (属于 `EPInv`)。子 fiber 的组件必须记下在场集,不能靠换编码绕过,所以证明把这两处换成只比较基组件的检查,核心不改:

1. **按基组件读的轨迹不变式** (`ProjEpisode.v`)。把核心的 `EPInv`、`PInv` 及用到它们的合流部分照抄一份,只把 `Corr` 读在投影状态上 (`proj`:组件换成基 `bse c`)。它对任意组件类型与 `bse` 成立,只要 spawn 目标是它自己的基 (`Hbse`)、`bse` 不改变秩 (`Hbse_rank`);`bse` 取恒等时就是核心。内容有 `pinv_stepB`、`NamesFixedB`,只要 `SInv` 的 `sl_stepS`、`rk_stepS`、`sl_insertS`、`sl_disposeS`,以及终态比较 `final_agreeB` 与它的一般形式 `final_agreeG` (根的配对 `RootsMatchG`、补组件的 `FillRootAt` 与 `FillChildAt` 作为参数;键 × 可选的合流 `keys/theories/KeysOptionalSpawnB.v` 用的是一般形式)。`PInvB` 不含 `ProvideInv`,所以这一路都不要 `xTotal`。
2. **只差处理器列表的表。** 核心引理用于表 `TG [γ]`:它就是 `prog'`,处理器列表里加上 γ 中现有子 fiber 的组件,满足核心的 `Inv2`,与 `prog'` 走相同的步 (`step_tbl`);两张这样的表之间不变式可以转换 (`sinv_conv`、`tr_conv`、`corr_conv`);秩沿它仍然递增 (`XSpawnProv`、`above_TG`)。
3. **不变式 `XP`**:`XSpawnProv` 加上表 `TG [γ]` 上的 `PInvB`,由核心步 (`xp_core`) 与保持基组件的换组件 (`xp_rf`) 保持,于是 `XP`、`SLInv` 与"根按基组件保留"(`XRootKeep`) 沿扩展执行保持 (`xlrun_inv`)。
4. **终态比较** (`final_agreeX`)。两个终态共用表 `TG [γ1; γ2]`,套用 `final_agreeB`。对应的 fiber 基组件相同 (根由 `RootsMatchX` 给出,子 fiber 由父 fiber 轨迹中的 spawn 事件给出),在场集由更低秩上的对应得到 (`present_corr`),再由 `Fresh` 得到完整组件相同 (`fill`)。

旧版限定子组件无可选依赖,还用到函数外延性;新版两者都不需要。

**与编排交错。** 执行 `XDRun` 从初始状态出发,按顺序消耗核心的 `Dynamic.Input` (按插入序号指称根),其间任意穿插扩展生命周期步。

- `xdynamic_agree`:两次执行的输入留下相同的幸存**基**组件序列 (`xscomps`) 时,规范化后的终态在重命名意义下一致,根以它在幸存者中的位置 (核心的 `slab`) 为标签。
- `xdynamic_agree_perm`:幸存基组件序列互为排列时,规范化后的终态在某个单射 π 下一致,即可选依赖下安装顺序无关。
- `xdynamic_confluence`:输入相同时的特例。`xstatic_assembly`:任意执行的终态,与只按原插入顺序各插入一次幸存组件的执行的终态一致。
- 这一组只要秩,不要秩的上界 (规范化用只要秩的 `OptProgress.xquiet_settled_r`)。

与核心证明的区别:根台账 `XLedger` 按基组件记录;扩展生命周期步经四个性质 (`XFrame`:计数器不减、新 fiber 取新名字、父指针不变、根按基组件保留) 保持台账 (`xledger_frame`,重选在场集的那一步另证 `xstep_frame`);编排步照抄核心的 `ledger_orch`,组件换成基组件 (`xledger_orch`);终态比较用 `final_agreeX`,规范化保持台账 (`xledger_rf`)。

### 1.6 对审计的影响

可选依赖落地后:

- S1 中"读未注入的服务"只要声明为 `xopt`,就成为 ✓;
- C2 中"按服务在不在决定登记什么",只要分支写成 `xbody` 的变体、且依赖出现时重载,就成为 ✓。

审计中卡在 C2 上的 dsh-token-diet (按 `connection`、`sessionPersistence` 是否在场选传输) 即属此类。按 [PLUGIN-AUDIT.md](../audit/PLUGIN-AUDIT.md) 的估计,多数这类插件能升一层;合流的推广 (1.5) 已经完成,被 spawn 的子插件也可以这样写。

### 1.7 可替换性 (`Ext/SubstOptional.v`)

两张带可选依赖的表,逐行声明相同的必需、可选、提供的键与反应,对每个在场集两边的变体按 `SubstSkip.v` 相关 (`XCompS`),可选键都不是单侧键。那么扩展执行双向对应 (`xsubst`、`xsubst_back`),以静止结束的版本也成立 (`xsubst_quiet`、`xsubst_quiet_back`)。

- 只要求两边变体对 `S ⊆ xopt` 的在场集相关也可以:变体只读本行的可选键 (`XLocal`) 时,`Ext/SubstOptSub.xcomps_sub` 由此推出 `XCompS`;不加 `XLocal`,从 init 出发的执行也双向对应 (`XCompSub`;`xsubst_sub`、`xsubst_quiet_sub`、`xsubst_back_sub`、`xsubst_quiet_back_sub`)。证法把每行规范化 (`xnorm`、`xcomps_norm`),从 init 出发的执行只经过规范行,再用 `CatalogExtension` 搬运。
- 非单侧键的可见性在相关状态上两边一致,所以在场集与"在场集仍是当前的"两边一致 (`present_S`、`fresh_S`),重选在场集保持关系 (`recomp_S`)。右边为追上左边而走的内部 `L-Step` 不改可见性与组件,一路保持当前 (`irun_x`)。
- 静止版本里追平只走 `L-Undo`;扩展的静止推出核心的静止 (`xquiet_core`),右边追平到核心静止以后,扩展的静止由左边带过来 (`xquiet_transfer`)。

详见 [PROPERTIES.md](../properties/PROPERTIES.md) 1.7 节。

## 2. 编排者义务 (`Ext/Orchestrator.v`,已形式化)

### 2.1 模型

审计里的编排者 (dshmarket、dsh-mobile-plugin、dsh-free-search、dsh-mnemon、ds-harness-remote、dsh-remote 的自热重载、dsh-ops 客户端) 做三件事:安装和卸载别的插件、自更新、装配一组子插件 (bundle)。

它们装上的插件**不随编排者卸载而消失**:安装写在配置里,下次启动仍在。这与 spawn 不同,spawn 出的子 fiber 是父 fiber 的效应。所以编排者不建模为父 fiber,而是建模为一个**输入源**:

- 它发出 `Dynamic.Input` 的序列 (`IIns c`、`IDis i`、`IRestart i`、`IReset i`),按插入序号指称根 fiber;
- 这些输入交给核心的 `DRun`;
- 它依据的"状态"是外部持久的配置,不是服务。

编排者作为插件,自身的生命周期部分仍是普通组件。

### 2.2 编排者义务

| 义务 | 内容 | 用于 |
|---|---|---|
| O1 只编排根 | 只对自己 (或宿主) 插入的根 fiber 发 `IDis`/`IRestart`/`IReset`,从不 dispose 启动时 spawn 的子 fiber | 合流 (`SLInv`) |
| O2 有限 | 在一次会话中只发出有限多个输入;或者说,最后一个输入之后不再发出 | 活性 |
| O3 结果确定 | 存活的组件 (按多重集) 只由配置决定,不由调度决定 | 合流 |
| O4 不在启动中自我重启 | 自己的启动程序中不发 `IRestart self`/`IDis self`;自更新放在反应或外部进程中 | 活性 (模型外;模型里自我重启的循环是违反 O2 的一种,没有定理用到 O4) |
| O5 走受控原语 | 不改 loader 条目、不用 `internal/*` 钩子、不自我 SIGTERM | 第 0 层 (否则不在模型内) |

### 2.3 哪些定理成立

全部由核心定理导出,不改核心,不依赖任何公理。

| 层 | 状态 | Rocq |
|---|---|---|
| 0 安全 | **保守**,只需 O5 | `orch_wf` |
| 1 活性 | **保守**,需要 O2 | `orch_live` |
| 2 恢复 | **保守**,只需 O5 | `orch_recovery` |
| 3 合流 | **推广**,需要 O1、O3 | `dynamic_agree_perm`、`install_order`、`self_update` |

**第 0–2 层。** 编排执行 (`DRun`:编排输入与生命周期步任意交错) 本身就是演算的一次执行 (`drun_labels`),所以汇总定理的前三层直接适用:
- `orch_wf`:可达状态良构。
- `orch_live`:最后一个输入之后,生命周期步终止,静止即稳定。
- `orch_recovery`:未安装的 fiber 不留痕迹:影子存储存在,且每个到达该状态的影子执行(包括这次执行给出的)都与它一致。

**第 3 层:存活组件相差一个排列。**
- `O3` 读作 `SameOutcome`:两次编排留下的存活组件是同一个多重集,顺序可以不同。
- `dynamic_agree_perm`:两次编排满足 `SameOutcome` 时,终态在重命名意义下一致。陈述是"存在单射 π 使 `AgreeL ...`";
  单射要写进结论,因为 `AgreeL` 本身不排除把两个根粘成一个名字 (REVIEW.md E1,已改)。
  - 第二次执行的根按排列重新标号:标准库的 `Permutation_nth_error_bis` 给出一个单射 π,有界单射即满射 (`bInjective_bSurjective`)。
  - 其余交给核心的 `SpawnConf.final_agree`。
  - 核心的 `dynamic_agree` 要求存活组件顺序相同,这里去掉了这个要求。
- 第 3 层的前提是核心合流的那些:秩 (不要程序有界、秩上界与完整提供),服务的 `Hwb`、`HUI`、`HTI` 只对组件体里出现的操作 (`OpUsed`) 要求。`install_order`、`self_update` 同样。
- `install_order`:插件市场按下载完成的任意顺序安装同一组插件,终态一致。
- `self_update`:自更新 (dispose 旧版本、插入新版本,穿插在任意时刻) 的终态与直接安装存活组件一致。这就是核心的 `static_assembly`。

O1 内建在 `Input` 中:输入只能按插入序号指称根。O4、O5 在模型之外:违反它们的插件不是输入源,而是在修改运行时。

### 2.4 监督者 (`Ext/Supervisor.v`,已形式化)

监督者是编排者的一种:在预算内对它监督的根发 `IReset` 或 `IRestart` (预算按根计,对应 OTP 的重启强度,
只计次数,不计时间窗口)。失败的根只能用 `IReset` 重试:核心的 `O-Restart` 只作用于 Loading 或 Active 的根;
`IRestart` 用于重启正在运行的根。策略 `pol` 是任意的,不要求只在失败时出手。

- `SRun`:生命周期步、用户的输入 (按序)、监督者按任意策略在当前状态上挑的重置与重启,三者任意交错;每次重置或
  重启从被指称的根的预算里扣。
- `srun_drun`:每个监督执行都是一次编排执行,去掉重置与重启 (`strip`) 之后的输入就是用户的输入,每个根上多出的
  重置与重启不超过预算 (O2)。第 0、1 层因此直接成立 (`sup_wf`、`sup_live`)。
- `sup_agree`、`sup_static`:两次监督执行只要用户的输入留下同样的存活组件,终态 quiet 且无失败,就在重命名意义下
  一致,并与静态组装一致,与重试的次数、时机无关。原因是存活组件 (`scomps`) 只看插入与 dispose
  (`scomps_strip`、`slab_strip`),剩下的就是核心的 `dynamic_agree`。"失败是合流唯一的例外"缩小成"重试之后仍失败"。
- `sup_agree_perm`:同样的前提,用户输入留下的存活组件只需互为排列,结论带一个单射 π。
- `sup_rest_for_one`:这样的终态里,声明的键都由 Active 的 fiber 提供的 fiber 就是 Active。提供者重启后,依赖者
  不必由监督者点名就会回来:沿依赖边的 rest_for_one 由目标完成。前提只要秩与完整提供。
  `sup_rest_for_one_vis` 是可见性形式:只要 `Above` 良基,任何监督执行到达的静止终态里 (允许别处有失败),
  没有失败、声明的键都可见的 fiber 就是 Active;不要秩、`Total` 与终态无失败。

这一节不覆盖升级与监督非根 fiber,见 2.7。

### 2.5 发出编排输入的 fiber (`Ext/Emit.v`,已形式化)

2.1 节把编排者建模为演算外的输入源,谁发出输入不在模型里,所以 O4、O5 只能写在模型外。这里让发出者是一个 fiber。

- **持久配置是一份输入记录**:已经执行的 (`h`,历史) 加上已经写下、还没执行的 (`p`,待执行队列)。队列先进先出,
  队首在它的规则可用时执行,与生命周期步任意交错。暂时执行不了的输入停在队首等待,不丢弃。例如提供集合还与正在
  卸载的旧实例相交的插入 (cordis#358):旧实例被移除之后它才执行。没有跳过的规则,所以永远执行不了的输入
  (dispose 已移除的根、序号越界、`IRestart` 失败的根) 会永远堵住它后面的输入。
- **用户**向队列写任意输入 (`er_write`)。
- **fiber 发出**:Active 且未退役的 fiber 可以对事件 `e` 作出反应,把 `emit c e (h ++ p)` 写进队列 (`er_emit`),
  `c` 是它的组件。`emit` 读的是记录,也就是插件市场或 group 读自己的配置文件时读到的东西。

由此按构造成立的 (这是对 fiber 怎样发出的语法性说明,没有定理以它们为前提;用户的 `er_write` 可以写任意输入,
所以去掉 `er_emit` 的 Active 条件,本节的定理照样成立):

| 义务 | 怎样成立 |
|---|---|
| O1 只编排根 | 同前,`Input` 只能指称根 |
| O4 不在启动中自我重启 | 发出是 Active fiber 的反应;启动程序里没有发出的原语 |
| O5 走受控原语 | 编排手段只有四种输入 |

仍是义务的,现在是对 `emit` 的陈述:O2 (发出有限次) 与 O3 (留下的存活组件)。两者都只是非形式的义务:Rocq 中没有
O2 的定义,也没有 `ERun` 终止的定理 (`emit_live` 只说生命周期步终止);`emit_agree` 的 O3 比较的是**历史** `h`
(已执行的输入),不约束待执行队列。O4 的本意 (不在启动中自我重启以免打转) 也没有因此得到:Active 的 fiber 每次激活
都可以发出重启自己的输入,这样的循环现在算违反 O2。

| 结论 | Rocq |
|---|---|
| 带发出的执行就是历史上的一次编排执行,记录只在末尾追加 | `erun_drun` |
| 第 0–2 层 | `emit_wf`、`emit_live`、`emit_recovery` |
| 两次执行的历史留下同样的存活组件 (顺序可不同) 时,终态在重命名意义下一致 | `emit_agree` |

**对审计的影响。** 2.2 节判"模型外"的编排者,多数卡在 O4、O5:改 loader 条目的内部结构、`internal/*` 钩子、
给自己发 SIGTERM。按本节的形状改写之后 (发出只在反应里,手段只有四种输入),它们就在模型内,只剩 O2、O3 要检查。
插件本身没有变,所以 PLUGIN-AUDIT.md 的分层不变。

### 2.6 group 的对账 (`Ext/Reconcile.v`、`Ext/Nested.v`,已形式化)

group 改配置时,Cordis 按 id 对成员列表做差分:还要的成员留下,其余的卸载,缺的插入 (论文 §5.2.1)。
论文说这条捷径只按终点衡量,终点由定理 80 保证,但没有单独证明它。这里在**扁平读法**下证明:成员是经记录插入的根,
group 是一个发出编排输入的 fiber (2.5 节),收到新成员列表 `L` 就写下把记录带到 `L` 的输入。

- `mem c`:`c` 是这个 group 的成员组件。成员组件带着它的 spec,所以改了配置就是另一个组件,在模型里是卸载旧组件、插入新组件。
  Cordis 不是这样做的:上游 `8dece7f` 的 group(`packages/group/src/index.ts:82-106`)对保留的 id 用 `fiber.update`
  就地换配置,dsh `9e7a095` 的 loader(`vendor/loader/src/config/group.ts:86-103`)把每个 id 都交给 `Entry.update`。
  就地更新的 fiber 不在本节的结论之内。
- `reconcile R L`:按插入顺序走记录 `R` 中存活的成员;`L` 中每个组件保留第一个存活的根,其余 dispose;
  再插入 `L` 中没有保留下来的组件。

| 结论 | 内容 | Rocq |
|---|---|---|
| 结果确定 (O3) | 对账之后,存活组件是 `R` 中不属于本 group 的存活组件,接上 `L`,相差一个排列。只要求 `L` 没有重复 | `reconcile_outcome` |
| 不打转 (O2) | 对同一个 `L` 再对账一次,什么也不写。group 收到它已经实现的配置时不编排;dsh-free-search 的写回循环 (PLUGIN-AUDIT.md) 正是缺这一条。要求 `L` 没有重复且只含成员 (非成员不会被保留,每次都会重新插入) | `reconcile_fix` |
| 对账发出即完成 | 记录以这次对账结尾的执行,终态 quiet 且无失败时,与从头加载"非成员的存活组件加 `L`"在重命名意义下一致;终态的待执行队列任意 | `reconcile_complete` |

最后一条就是论文"a reconciliation is complete once its instantiations and retirements have been issued"在扁平读法下的证明。

**嵌套读法,按依赖编码 (已形式化)。** 实现里成员是 group fiber 的效应 (论文定义 52,#369 的三层 fiber):group 停下时
成员随之卸载,group 回来时成员也回来。这里不用父子边,而用依赖边表达同样的嵌套:group 提供一个键 `gk`,每个成员都声明依赖它
(`Hmem`)。成员仍是根,所以上面三条结论原样成立,而成员的生命期沿依赖边嵌在 group 之内 (`Structured.v` 的 `installed_closed`
说的就是生命期沿父子边和依赖边嵌套)。

| 结论 | 内容 | Rocq |
|---|---|---|
| 成员在 group 之内 | 任一良构状态 (所以发出执行到达的任一状态) 下,已安装的成员把 `gk` 解析到一个绑定,它的所有者 (group) 已安装,并且还持有撤回它的项。核心的 `unload_waits` 于是保证:还有成员解析它时,group 不撤销任何一项,成员在 group 的全部效应都还在时卸载 | `member_within_group` |
| 随 group 停、随 group 回 | 发出执行的终态 (quiet、无失败) 里,成员 Active 当且仅当有 Active 的 fiber 提供 `gk`,且它声明的其他键都由 Active 的 fiber 提供。group 停下,成员就停;group 回来,成员也回来,不需要任何输入点名它们。(定理只刻画终态,"停""回"是把它用在两个终态上的读法;"group"指提供 `gk` 的 fiber,只有 `gk` 只由 group 提供时才是 group,定理不假设这一点) | `group_scope` |

与 spawn 子 fiber 的差别只在卸载次序:这里所有成员先停,group 才开始撤销;spawn 的子 fiber 则在父 fiber 按 LIFO 撤到对应的
`USpawn` 项时逐个退出。两者的终点应当相同，但这是推理，没有定理把两种读法联系起来。

**按 spawn 嵌套的严格版本 (`Ext/Nested.v`、`Ext/NestedEx.v`,已形式化)。** 成员是 group fiber 的 spawn 子 fiber。障碍在于:按 id 对账要从累加器中间撤掉子 fiber,而 `WF` 要求子 fiber 在父累加器里有对应的 `USpawn` 项,`SLInv` 要求 Active fiber 的 spawn 项都活着 (差异 q),`EPInv` 要求累加器对得上 body 的轨迹。办法是让 group 的组件随成员列表一起变,并让撤下的子 fiber 当场离开 group:

- group 组件是一族 `G l`:`G l` 的 body 依次 spawn `l` 中的成员,然后结束;依赖、提供、处理器都相同。`HG` 只对**可容许**的列表 (`Adm l`) 这样要求,每个 group 步都要落到可容许的列表上。`Adm` 由使用者给出,必须分层:核心的 `Hrank` 要求成员的秩高于 group,`G` 不能对所有列表都是 group,否则 `G []`、`G [G []]`… 会让秩无限下降。例如按深度分层,秩取"上界减深度"。
- **Detach** (撤下 Active 的 group `n` 中位置 `j` 的成员 `m`),一步完成:`m` 退役;它的 `USpawn` 项从累加器中删去;`m` 的父指针改为 `None`,成为已退役的孤儿根,自己卸载,没有谁等它;group 的组件改为 `G (remn j l)`。这里与 Cordis 不同:两个 Cordis 里,手动 dispose 的效应 (子 fiber 的 dispose 也是父 fiber 上的一个效应) 在异步撤销完成之前仍留在所有者的列表里,所有者卸载时会等它 (上游由 #353 修 cordis#305 起,上游 `fiber.ts:1048-1064`;dsh 由 `c5b1a79` 起,dsh `fiber.ts:513-529`、`:548`),演算的孤儿没有谁等。#305 的漏洞在这里不出现:守卫 `held` 看的是所有还解析某个 provision 的已安装 fiber,不是所有者的列表,孤儿卸载完之前,它依赖的提供者不撤回。
- **Adopt** (加入新成员 `c`):像 `O-React` 那样在未退役、Active 的 group 的累加器栈顶 spawn `c`,组件改为 `G (l ++ [c])`。
- **成员也可以是 group。** 嵌套的 group 改了组件,它的父 group 的成员列表里记的还是旧组件,所以 group 步之后沿祖先链一直往上 **retag** 到根 (`Up`):每个祖先换成"把这个子 fiber 所在位置换成它的新组件"的列表。要求每个祖先都是 Active 的 group,retag 前后的列表都可容许。

证明经过一个带洞的不变式 `PInvH γ x c`:除了父 fiber 对子 fiber `x` 的两项检查 (`SpawnProv` 与 `CompAt`) 把 `x` 看成组件 `c`,就是 `PInv`。Detach、Adopt 得到洞在 group 处的 `PInvH` (`detach_invH`、`adopt_invH`),retag 把洞上移一层 (`retag_inv`),到了根洞就没了 (`pinvh_root`)。所以始终是核心的 `PInv`,不需要 `Ext/OptSpawn.v` 那样的表,也用不上 `ProjEpisode.v` 的基组件读法 (所有 `G l` 共用一个基组件时,被 spawn 的 `G l0` 不是自己的基)。孤儿不在记录里,所以核心的根账本推广为 `GLedger`:每个插入序号记录根的**当前**组件,允许多出已退役的根;quiet 且无失败的终态里没有退役的 fiber,孤儿已经移除 (`settled_shape`、`quiet_no_orphan`)。

| 结论 | 内容 | Rocq |
|---|---|---|
| 不变式 | Detach、Adopt 加上沿祖先链的 retag 保持 `PInv` 与 `SLInv`(`detach_inv` 等只要 `HG`);`nested_reachable` 还带着核心 `pinv_step` 对生命周期步要的假设 (`Hrank`、`Total` 与服务假设) | `detach_inv`、`adopt_inv`、`retag_inv`、`nested_reachable` |
| 合流 | 编排输入、group 步、生命周期步任意交错的两次执行,终态 quiet 且无失败,存活根的当前组件依次相同时,在重命名意义下一致 | `nested_agree` |
| 静态组装 | 这样的终态与从头依次插入存活根的当前组件一致 | `nested_static` |
| 对账发出即完成 | `greconcile i anc l L`:group 在插入序号 `i` 的根之下,沿路径 `anc`。`L` 中每个组件保留第一个成员,其余在当前位置 Detach,再按 `L` 的次序 Adopt 没有保留下来的组件,每一步带着上一步 retag 之后的路径。记录以它结尾的执行,终态 quiet 且无失败时,与从头加载一致,其中 group 是 `G (kept ++ N)`,它上面各层 group 的列表里也换成这个组件 | `nested_complete` |
| 不是空真 | 深度 2 的实例:根 group `G [G [a; b]]`,内层从 `[a; b]` 对账到 `[b; c]`,脚本由计算执行 (`grun`,`grun_sound` 把它变成 `GDRun`),所有假设都满足,服务没有操作 | `ex_complete` (`Ext/NestedEx.v`) |
| 新列表 | `kept ++ N` 是 `L` 的一个排列 (只要求 `L` 没有重复),`kept` 取自 `l` | `reconcile_perm`、`kept_sub` |

终点是 `G (kept ++ N)`,不是 `G L`。两者 spawn 次序不同,把它们联系起来要重排彼此独立的 `USpawn` 项,没有做。

不覆盖:
- **祖先不全是 Active group 的 group**,例如被普通组件 spawn 的 group;祖先正在卸载或加载时,group 步要等它回到 Active。
- **在 group 之间转移活着的 fiber** (上游的 `fiber.leak()`,cordis#370)。Detach 加 Adopt 是"卸了再装";转移要一步"换父指针、不退役",新父的名字可能比它大,破坏 `SLInv` 的 `sl_par`,新父的 body 轨迹也要接上一个不是自己 spawn 的子 fiber。

### 2.7 升级与监督非根 fiber (`Ext/Escalate.v`、`Ext/EscalateEx.v`,已形式化)

- 监督者看着当前状态行动,所以按 fiber 在当前状态里的名字指称它,O1 管不到它。动作两种:`EFix a j` 对任意 fiber (根或子 fiber)
  做 `O-Reset` 或 `O-Restart`,从监督节点 j 的预算里扣;`EGive i` 放弃第 i 个插入的根 (`O-Dispose`),这是唯一改变幸存者的动作。
- `ledger_keep`:fiber 的组件、父 fiber、处置标记不变时根台账不动,所以监督子 fiber 不需要新台账。
- 第 0–2 层原样成立 (`erun_wf`、`erun_live`、`erun_recovery`);修复次数不超过各节点预算之和 (`erun_budget`)。
- `esc_agree`、`esc_static`、`esc_same_gives`:用户输入加被放弃的根留下的幸存者相同,终态就在改名下一致,并与静态组装一致。
  幸存者只需互为排列的版本是 `esc_agree_perm`。前提是编排者第 3 层的那些 (服务前提只对 `OpUsed`),另加完整提供 (`Total`,经核心的 `pinv_step`)。
  各层的重试与中间层的升级都看不见,看得见的只有顶层放弃根。
- OTP 的升级写成策略 (`otp_fix`、`otp_give`):失败的 fiber 由监督链上第一个还有预算的节点付账,上层节点可以重启祖先 fiber
  (整棵子树重来),整条链用完才放弃根。付账的节点与被重启的层级没有挂钩,所以 `otp_fix` 比 OTP 宽。
  策略只在遇到失败时动作 (`otp_acts_only_on_failure`,对任何程序成立);旧的 `otp_no_fail` 要程序的每个可达状态都无失败,
  在 `Schedule` 的表上这个前提为假 (REVIEW3 B2)。
- 放弃集合取决于调度,合流一档下也是 (REVIEW3 B1)。`gives_depend_on_schedule`:操作不交换的表上 (`schedule_not_HCom`),
  一种调度什么都不放弃,另一种放弃依赖者。`gives_depend_on_schedule_conf`:服务没有任何操作、`esc_agree` 的前提全部成立,
  两个根各 spawn 一个提供同一个键的子 fiber,先到者留下,另一个根反复因 spawn 冲突失败被放弃;用户输入、策略、预算都相同,
  两种调度放弃的分别是根 1 和根 0。所以原因是冲突的先到先得,与操作是否交换无关。排除 spawn 冲突以后是否确定,还不知道。
- 实例:`retries_invisible` (重试次数不同、终态一致)、`child_escalates` (子 fiber 失败升级为重启父 fiber,再放弃根)。
- 不覆盖:监督者重新插入被它放弃的根 (会挪动用户输入所指的序号,要借 `Ext/Reload.v` 按插件命名);时间窗口。

## 3. 交集生命期的效应 (`Ext/Intersect.v`、`Ext/IntersectLive.v`,已形式化)

### 3.1 编码

插件 P 给 agent A 的上下文挂一个效应 (例如 `tools.restrict`、`agent.ctx.plugin`;上游已弃用 `ctx.plugin`,新写法 `ctx.use`),要求 P 与 A 任一方结束时撤销。核心已有的机制可以表达它:

- 效应是 P 的一个**反应子 fiber** (`O-React`)。
- 这个子 fiber 声明依赖 A 的条目键 (例如 `agent A`,用差异 r 的"条目即键"编码)。

两个方向的撤销:

- **P 结束**:P 卸载时先等运行期子 fiber 退出 (`parent_waits_child`)。
- **A 结束**:A 离开 Active,子 fiber 的目标变为 ⊥,子 fiber 卸载。同时核心的卸载守卫 (`held`,同 Cordis 的 `_unload`) 保证:只要子 fiber 还解析 A 的条目,A 就一项也不撤销、也不请子 fiber 退出 (`unload_blocked`)。所以效应总在 agent 上下文的任何部分消失之前撤销,而不只是在条目本身撤回之前。

### 3.2 核心缺的一样:带参数的反应

agent id 是运行时数据,而 `reacts : list C` 是静态列表,不能为每个 agent 列一个组件。

**新标签 `I-React n i e`** (`Intersect.istep`)。组件的处理器是一族 `E → C` (`ireacts`),e 是事件载荷 (如 agent id)。
- `I-React n i e` 就是核心的 `O-React n i`,用的组件表 `progE (Some e)` 把每个处理器族实例化在 e 处。
- 其余标签都是核心步,用不带处理器的表 `progN`。
- 两张表只差在处理器列表,而除 `O-React` 外没有规则读它 (`step_tables`)。

| 层 | 状态 | Rocq |
|---|---|---|
| 0 安全 | **保守**:`WF` 不读处理器列表 | `ipreservation`、`iwf_reachable` |
| 包含 | **保守**:效应的生命期在父 fiber 与它所解析的每个提供者的生命期之内;提供者的 provision 仍被解析时,它的卸载整体停住,一项也不撤销 | `effect_within`、`unload_blocked_i`、`withdraw_blocked_i`、`parent_waits_i` |
| 1 活性 | **推广**:秩沿提供、spawn 与每个处理器实例递增 (`IAbove`)。核心的 `termination_wf`、`quiet_settled` 用于按状态选的表 `tbl`:它的处理器列表含当前这一步的实例与现存子 fiber 的组件,因而满足核心的 `Inv2`;基层不变式 `ISpawnProv` (子 fiber 由父程序 spawn,或是父组件某个处理器族的实例) 逐步传下去。只要秩与上界,不要程序有界;`iquiet_settled` 只用不变式 `IW` (WF、Prov、pid 唯一、`ISpawnProv`),每个可达状态都满足 (`iw_reachable`) | `itermination`、`itermination_reachable`、`iquiet_settled`、`iquiet_settled_reachable` (`IntersectLive.v`) |
| 2 恢复 | **保守**:独立性对任意两个组件 (含任意处理器实例) 可能在同一键上执行的操作陈述,即核心的 `CoPair progN`,它本来就遍历所有组件。同一处理器族的不同实例两两相遇受控,通常由登记名带 agent id 得到。良态只对组件体里出现的操作要求 (`Recovery.OpUsed`,对 `progN`) | `irecovery_exact`、`ieffect_exact` |
| 3 合流 | **不覆盖**:与核心一样,合流不含 `O-React` | — |

`ieffect_exact` 是交集生命期的恢复结论:效应 fiber 出现之前到它不再安装之后 (agent 结束、插件卸载,或被直接 dispose),每个绑定都 ≃ 同一次执行中略去该效应全部操作的结果,不论其他 fiber 同时做了什么。

以上定理都不依赖任何公理。

**agent 的编码** (上面的定理对任意组件表成立;这一编码写成了 `Ext/Examples.v` 的 `AgentEx`):
- agent a 的上下文提供键 `entry a`;
- 插件 P 的处理器族是 `fun a => Restrict a`;
- `Restrict a` 依赖 `entry a`。
- 取秩 rank(P) = rank(Agent a) = 0、rank(Restrict a) = 1,`IAbove` 的要求即成立。

**撤销后不复活。** A 结束后子 fiber 停在 Inactive,直到 P 卸载才被移除。若 A 的条目键再次出现 (同一 id 的 agent 重建),子 fiber 会重新加载。对 dsh 的 agent 这不会发生,因为 agent id 不复用。需要"一次性"语义时,P 在"agent 结束"事件的处理器里 `O-Dispose` 这个子 fiber 即可,不加规则。

### 3.3 按电平的反应 (`Ext/Each.v`,已形式化)

`I-React` 按边沿:事件来了才实例化,插件之后才装、事件早已发过的实例没有效应。EDSL 的 `each`(PROTOTYPE.md 10.34)按电平:作用域每个在场的实例一个成员。它不是新规则,是带守卫的 `I-React n i e`:实例的条目键 `ent e` 有可见的提供者,`n` 还没有 `e` 的成员 (`EGuard`)。

- 每个带 `each` 的执行都是 `Intersect.v` 的执行 (`ereach_ireach`),3.2 的安全、包含、终止、不死锁原样成立 (`ewf_reachable`、`einv_reachable`、`equiet_settled`;终止与不死锁都不要程序有界,不死锁从 `IReachable` 出发)。
- 守卫不会造第二个成员 (`each_once`);成员不提供键 (`NoProv`) 时,落定的状态上守卫满足的步一定能走 (`guard_runs`)。
- 电平 (`each_level`,同样从 `IReachable` 出发,不要程序有界):静止且没有 `each` 步可走时,每个带处理器族 `h` 的 Active fiber 对每个条目可见的实例 `e` 都有成员 `h e`,而且已落定。与"整族装上、缺席实例的成员停在 Inactive"在这样的状态下看不出区别。

不依赖任何公理。

### 3.4 与可选依赖组合 (`Ext/OptIntersect.v`,已形式化)

组件可以同时有可选依赖 (第 1 节) 和处理器族。两个扩展都是造核心表,组合就是把构造叠起来:`xtab x` 是处理器在 `x` 处实例化了的可选依赖表 (`None` 时没有处理器);`I-React n i e` 是可选扩展在 `xtab (Some e)` 下的 `O-React n i`,其余标签是可选扩展在 `xtab None` 下的规则。这些表只差处理器列表,除了 `O-React` 没有规则读它 (`xstep_tables`)。

- 每一步都是某张表 `prog' (xtab x)` 的核心步、重选在场集后的核心 `L-Begin`,或核心 `O-Restart` (`oistep_core`);
- 安全:`WF` 沿每个执行成立 (`oiwf_reachable`);包含与 3.2 的 `isum_wf` 相同 (`oi_contained`);
- 保守性:处理器不看负载时组合就是可选扩展 (`oi_of_optional`);在场集都是当前的状态上 (`Optional.AllFresh`,对 `xtab None`;没有可选键、fiber 都没选可选键是它的特例),一步就是交集扩展在同一组件类型上的一步 (`oi_of_intersect`)。

活性与恢复**没有**为组合重证:两个扩展各自成立,但不能靠换表搬过来,因为反应子 fiber 由可选扩展没有的规则造出,在场集由交集扩展没有的规则重选。合流不覆盖,同核心。保守性两条用函数外延性 (换表),其余不依赖公理。

## 4. 例子与通用结论

### 4.1 例子 (`Ext/Examples.v`)

两个用按名注册表搭的小系统,用计算检查结果,做法同核心的 `Examples/Basic.v`。每个例子还分别证明了它所在扩展对组件表的活性义务 (有界、秩),说明这些假设能同时满足 (仓库里没有把它们拼成
`XObligations`/`IObligations` 的引理,审查时另行检查过能拼起来)。恢复档与合流档的服务假设、编排者、Emit、监督者、
`Nested.v` 都没有例子。

**可选依赖 (`OptEx`)。** 插件 B 可选依赖 A 提供的 `llm`:
- 有 `llm` 时,B 往自己的注册表登记 7 ↦ 1,并往 `llm` 写一项;
- 没有时,只登记 7 ↦ 0。

两种调度:
- `a_first`:A 先激活,B 一开始就选"有 `llm`"的变体。
- `b_first`:B 先激活,选了"没有 `llm`"的变体。A 随后激活时,B 的核心目标没变 (核心的 `L-Leave` 不适用),但扩展的 `X-Leave` 适用 (`b_must_reload`)。B 卸载、撤销登记、按新的在场集重新加载。

两者终于同一个可观察状态 (`schedules_agree`),此时没有生命周期规则可走。义务:`rank_ok` (秩沿可选边递增)、`bounded`、`total` (每个变体都完整提供)。

**交集生命期 (`AgentEx`)。** 插件对 agent 3 的事件反应,以载荷 3 实例化处理器,挂上一个限制 (在 agent 的注册表里登记一项)。
- agent 结束时:它的卸载被守卫停住 (`agent_held`),限制先离开、撤销登记 (`effect_gone`),agent 才拆除自己 (`agent_gone`)。
- 插件结束时:限制随插件撤销并移除,agent 照常运行,上下文完整 (`plugin_gone`)。

义务:`rank_ok` (秩沿处理器实例递增)、`bounded`。

**可运行的原型** (`programs/cordis3.rkt`)。复制 `cordis.rkt` 的核心部分,加上三项扩展:
- 可选依赖:在场的可选依赖进入视图,已有的"视图不符就卸载"规则因此在在场集变化时重载;程序可以是"在场集到程序"的函数。
- 编排者:不加规则,测试中演示按任意顺序安装、自更新。
- 交集生命期:`react!` 带载荷,运行处理器族的实例。

它与 `cordis.rkt` 互不依赖,核心改动时两边都要改。测试覆盖上面两个例子,以及各种调度顺序下结果一致。博客笔记 dsh1 讲解它。

### 4.2 谁能改变一个值 (`Ext/ExtOrdering.v`)

核心的 `Ordering.decl_step`、`value_moves` (论文定理 70(3) 后半) 对两项改变了步骤关系的扩展照样成立:
- **可选依赖** (`xdecl_step`、`xdecl_reachable`、`xvalue_moves`):一个绑定在保持 pid 的一步中,值要么不变,要么被某个 fiber 的 `L-Step` 或 `L-Undo` 改变,而这个 fiber 的当前组件声明这个键 (`prog'` 下的 `Declares`:按在场集过滤后的依赖,或提供;`declares_x` 推出"基组件读取或提供"的旧形式)。重选在场集只动 Inactive 的 fiber,它不持有撤销项,也不改任何绑定。
- **带参数的反应** (`idecl_step`、`idecl_reachable`、`ivalue_moves`):实例化后的组件表声明的键相同。

### 4.3 扩展版汇总定理 (`Ext/ExtSummary.v`)

仿照核心的 `Summary.v`:对每项扩展,把组件表 (或编排者) 要满足的义务打包,给出它们换来的各层保证。服务规格沿用核心的两档:可撤销档 `RevertibleU Σ prog G` 与可合流档 `ConfHypsU Σ prog G`,只对扩展的核心表里某个组件体出现的操作要求 (`Recovery.OpUsed`;可选依赖对 `prog'`,交集生命期对 `progN`),且 `G` 覆盖程序允许的操作对 (`Covers`)。

| 层 | 可选依赖 | 编排者 | 交集生命期 |
|---|---|---|---|
| 0 安全 | 无假设 (`xsum_wf`) | 无假设 (`orch_wf`) | 无假设,另有包含性质 (`isum_wf`) |
| 1 活性 | `XObligations` (`xsum_live`) | `Obligations` (`orch_live`) | `IObligations` (`isum_live`) |
| 2 恢复 | 可撤销档 (`xsum_recovery`) | 可撤销档 (`orch_recovery`) | 可撤销档 (`isum_recovery`) |
| 3 合流 | 可合流档、`XObligations` (其中秩的上界一条不用) (`xsum_confluence`) | 可合流档、秩 (`RankInc`)、`SameOutcome` (`osum_confluence`) | 不覆盖 |

各项义务的含义:
- `XObligations`:秩有界,并沿提供、spawn、处理器与可选依赖递增 (不要变体有界)。
- `XTotal`:每个变体都完整提供。定义保留,`xsum_confluence` 已不要它。
- `IObligations`:秩有界,并沿提供、spawn 与每个处理器实例递增 (不要程序有界)。
- 编排者的义务就是核心的 `Obligations` (秩加上界;第 3 层只用其中的秩),外加 O3 (`SameOutcome`:存活组件是同一个多重集)。

每条都是扩展文件中已证定理的推论,这个文件只负责打包假设、检查它们拼得起来 (指与定理的前提拼得起来;文件中没有
具体实例)。它们都不依赖任何公理。与核心 `Summary.v` 的差别:可选依赖的第 3 层比较的是规范化的终态 `norm γ`,
前提是两次执行的存活基组件相同 (推广了"输入相同"),且没有 `summary_static` 的对应;编排者的第 3 层结论是
"存在单射 π 使 `AgreeL ...`" (REVIEW.md E1,已改)。

这张表就是将来插件检查器对准的目标:对一个插件 (或一组插件) 逐项检查表中的义务,就知道它落在哪一层。

## 5. 与论文 v1 的关系

论文 (arXiv:2608.25512v1) §4.4 给出四个扩展:异步、失败、隔离、配置。它们在本仓库的核心中已有对应 (DESIGN.md 3.1 节),都不是本文的三项。重合与互补在下面几处。

| 论文 | 本文 | 关系 |
|---|---|---|
| §5.2.1 Reconciliation:由定理 80,加载器"whatever instantiations and retirements … and in whatever order"都停在从头加载最终配置的状态 | 编排者扩展的 `dynamic_agree_perm`、`install_order` | **补上证明**。核心的 `dynamic_agree` 要求存活组件顺序相同,覆盖不到"任意顺序";`dynamic_agree_perm` 只要求存活组件是同一个多重集 |
| §4.4 Configuration:修订是退役、卸载、移除、重新插入的组合,终点等于从头加载修订后的配置 | `self_update` (即核心的 `static_assembly`) | **一致**。论文在同一名字上重新插入,这里用新名字,按插入序号标号;合流本来就在重命名意义下成立 |
| §5.2.1:组件修改自己的配置或禁用自己时,改动写回它的条目 | 编排者 O4:自更新走持久配置,不在自己的启动程序里自我重启 | **一致**。论文覆盖了作为效应的实例化 (定义 52:迭代取 O-Insert,逆是 O-Retire,group 与 include 是建立在它之上的普通组件),即本仓库的 spawn;没有覆盖比创建者活得久的持久安装 (插件市场),也没有对"一个插件改别的插件的条目"提出义务。O1–O5 与 2.5 节是本文按审计加的 |
| §5.2.1:loader 按字段挑最不打扰的做法 (group 按 id 差分成员),只按终点衡量 | group 的对账 (2.6 节) | **补上证明**。`reconcile_complete`;嵌套读法按依赖编码 (`member_within_group`、`group_scope`);按 spawn 嵌套的严格版本 `nested_complete`,终点是 `G (kept ++ N)` |
| §4.4 Configuration:"one such component bound to two payloads is two components" | 交集生命期:处理器族的实例 `h e` 各是一个组件 | **同一想法,用在别处**。论文把载荷绑定在插入时 (配置),这里绑定在反应时 (事件载荷)。论文没有 `O-React`,交集生命期是新的 |
| §4.4 Configuration、定理 70:L-Unload 的守卫让撤回排在它引起的停用之后 | 核心的 `held`,交集生命期的 `unload_blocked_i` | **依赖它**。效应在 agent 上下文的任何部分拆除之前撤销,正是因为整个卸载被守卫停住 |
| §5.1.4 Algorithm 6:经代理读未声明的键抛 `UNDECLARED_ACCESS`,而 `ctx.get` "never fails" | 可选依赖 | **论文未覆盖**。审计中的 S1/C2 写法正是绕道 `ctx.get`;可选依赖给它一个有保证的形式 |
| §5.2.1:组件只在部分配置下装上它声明的键时,加载结果"answers to those configurations as well" | 可选依赖的控制状态合流要求每个变体都完整提供 (`xTotal`;服务假设齐全时各档都不要) | **相关**。在场集相当于一种由环境决定的配置,完整提供要对每一种成立 |

## 6. 路线

各阶段都已完成。阶段编号在 ROUTES.md、EDSL.md 里有引用,保留。

| 阶段 | 内容 | 落点 |
|---|---|---|
| E1a | 可选依赖:规则,与核心的对应,保守性,安全,不死锁 | `Ext/Optional.v`、`Ext/OptProgress.v` |
| E1b | 可选依赖:终止、恢复 | `Ext/OptTermination.v`、`Ext/OptRecovery.v` |
| E1c | 可选依赖:合流,不含 spawn:控制状态与服务状态 (1.5) | `Ext/OptConfluence.v`、`Ext/OptState.v` |
| E1d | 可选依赖:合流,含 spawn | `Ext/OptSpawn.v` |
| E1e | 可选依赖:合流,与编排交错 | `Ext/OptDynamic.v` |
| E1f | 可选依赖:子组件与处理器也可以有可选依赖 (1.5) | `ProjEpisode.v`,重做 `Ext/OptSpawn.v`、`Ext/OptDynamic.v` |
| E2 | 编排者义务与四层打包;置换版 `dynamic_agree` | `Ext/Orchestrator.v` |
| E2a | 发出编排输入的 fiber:O1、O4、O5 按构造成立 (语法性的,没有定理依赖它们,2.5) | `Ext/Emit.v` |
| E2b | group 的对账,扁平读法 (2.6) | `Ext/Reconcile.v` |
| E2c | group 的对账,嵌套读法按依赖编码 (2.6) | `Ext/Reconcile.v` |
| E2d | group 的对账,按 spawn 嵌套的严格版本,成员也可以是 group,深度由可容许列表 `Adm` 分层 (2.6) | `Ext/Nested.v`,实例 `Ext/NestedEx.v` |
| E2e | 监督者的升级与监督非根 fiber (2.7) | `Ext/Escalate.v`、`Ext/EscalateEx.v` |
| E3 | 带参数的反应与交集生命期 | `Ext/Intersect.v`、`Ext/IntersectLive.v` |
| E3″ | 按电平的反应:作用域每个在场实例一个成员 (EDSL 的 `each`,3.3;成员按组件 `h e` 认,`h` 在在场实例上单射时才是每实例一个) | `Ext/Each.v` |
| E3′ | 例子;`Decl`/`value_moves` 在扩展执行上 | `Ext/Examples.v`、`Ext/ExtOrdering.v` |
| E4 | 扩展版汇总定理:在核心汇总定理之上加入三项扩展的义务 | `Ext/ExtSummary.v` |
| E5 | 按扩展给 26 个插件重新分层 | [PLUGIN-AUDIT.md](../audit/PLUGIN-AUDIT.md) "按已形式化的扩展重新分层" |

## 7. 局部回卷 (`Ext/Rewind.v`、`Examples/RewindEx.v`,已形式化)

有界模型 `tla/Rewind.tla` 的 Rocq 版 (docs/research/incremental.md 课题 B)。只对根开放。2026-12-27 以前还要求不持有 spawn 项、不提供键;现在只要求组件的程序在每条走到 `Done` 的路径上提供它的每个键 (`TotF`,核心 `Total` 的单组件形式,不提供的组件平凡满足)。保留的项仍只有操作 (`Kept`),所以提供键的 fiber 回卷时撤掉它的提供项,经核心的 `LUndo`,先等依赖者卸载;等待与放弃中的 fiber 不持有提供项 (`NoUP`),续上的程序仍在每条路径上提供每个键 (`tr_pif`)。rt.js 与 fork 核心 (`+fork.12`, fork `5eb502f`) 随后跟上, 提供键的根也回卷 (edsl/FREER.md 21.5); 终止性 (`Ext/RewindTerm.v`) 随后也推广到提供者 (下面)。同日又去掉"不持有 spawn 项": `Kept` 不留 spawn 项, 回卷经新规则 `es_retire` (核心的 `LRetireChild`) 先处置子 fiber, 子 fiber 卸载、移除以后 `LUndo` 再撤 spawn 项; 换记录的引理要的 `NoSp` 在 `es_done` 处由 `Kept` 推出 (`kept_nosp`), 终止性的回卷项改用核心的 `muW` (按 `Wt` 计项, `LRetireChild` 也让它变小)。rt.js 与 fork 核心 (`+fork.13`, fork `0abf12c`) 跟上 (edsl/FREER.md 21.6)。仍要求是根: 非根的 fiber 等着时组件是 `drop c ks`, 与核心不变式 `SpawnProv`、`Corr` 的 `co_spawn` 不合。

- **编码。** 表 `drop c ks` 是去掉键 `ks` 的同一组件 (提供与体不变,前提 `Hdeps`、`Hprovs`、`Hbody`);等待中的 fiber 跑它,所以每个状态仍是同一个 `prog` 上的核心状态,核心保持性引理直接可用。阶段表记每个 fiber 的 `PRun`、`PRew ks`、`PWait c ks`、`PGive c`。回卷阶段就是核心的 `Unloading`;TLA 的 `Rewind`、`RewUndo`、`Give` 是核心步,`RewDone`、`Resume` 是新步,`Deeper` 写成 `es_give; es_undo*; es_deeper`。`es_deeper` 要求进展:新去掉的键 `ks'` 非空,且都是 c 的依赖、不在已去掉的 `ks` 里 (对应 TLA `Deeper` 的 `Changed # {}`),于是每深一层,当前组件的依赖严格变少 (`deeper_progress`)。恢复点由前提给出 (`Tr`/`Corr`:`drop c ks` 的一段轨迹产生了保留的项),规则只陈述它正确,不计算它;计算见下面 `Ext/RewindResume.v` 一条。
- **撤销按栈序。** 撤到变化键上最早的那项操作之下,之后的操作 (包括未变键上的) 都撤掉再重做;`ks` 在 Rocq 里也不必是变化的键。
- **安全。** `ext_tinv_run`、`ext_wf`:TInv 与阶段不变式沿扩展执行保持 (要程序体有界,不要秩;不含载入界的 `ext_tinvw_run` 连有界也不要),可达状态 WF。`lrun_erun`:核心执行就是始终在 `PRun` 的扩展执行。`rewind_no_trace`:从 `SInv` 的状态出发,沿任何扩展执行 (含编排步与反应) `INV` 保持,撤掉的项在效应状态里不留痕迹;不要秩、程序体有界,也不要 `NoSpawn`。
- **异步安全 (`Section Async`,2026-12-25)。** vHarness (IPADS,arXiv 2612.20556) 为 agent harness 提的三条异步安全性质,在这里从程序一侧陈述:程序体只能经请求作用于外界,每个执行了的操作记为 `UOp k p t g`,令牌 `t` 是新的,撤销这一项就是取消这个请求。(1) `async_once` (工具调用与结果配对):从 `init` 出发的任意扩展执行 (含编排、反应与回卷) 到达的状态里,记着的请求都已发出 (`t < next`),且只记一处:只有一个 fiber 记着它,在它的累加器里只出现一次 (`toks` 无重复);配合 `rewind_no_trace`,每个请求在任何时刻要么恰好被记一次,要么已撤销、不留痕迹。(2) `async_no_revival`、`async_stale` (作废的授权不再生效):从任意 `WF` 且满足阶段不变式的状态出发,之后状态里任何令牌早于起点计数器的记录,在起点就由同一个 fiber 记着;所以回卷与任何撤销都不能让取消了的请求复活,也不能把它挪到别的 fiber,回卷之后再做的都是新令牌下的新请求。(3) `async_withdraw` (热重载不破坏活跃依赖):`L-Undo` 撤回 `UProv k p` 时,没有别的 fiber 还解析到 `p`,没有任何 fiber 记着 `(k, p)` 上的请求,绑定随之消失,之后没有 fiber 的视图再提到键 `k`。前提只有表的三条 (`Hdeps`、`Hprovs`、`Hbody`),不要秩、程序体有界或服务假设;携带的不变式是 `AInv` (`TInvW`、每个累加器令牌严格递减的 `TokOrd`、`NoMigration.OpSrc`)。为此 `NoMigration.Pushed` 多记了一条:新压栈的操作项令牌等于 `next γ`。与 vHarness 的区别:那边是 handler 一侧的内核,外面的 JS 可以不经它行事;这里程序体是 `Prog`,除了请求没有别的办法作用于外界,三条性质对每个程序成立。
- **合流。** `rewind_confluence` (及 `ConfHyps` 版 `rewind_confluence_hyps`):从同一个状态出发的回卷执行与核心执行,都静止、无失败、前者全部回到 `PRun` 时,在场集、各 fiber 的组件与是否 Active、键的所有者、绑定状态 (≃) 都一致。这对应 TLA 的 `Canonical`,但是相对陈述:要另一次核心执行作对照,起点阶段必须全是 `PRun`;TLA 在带编排的每个落定状态上无条件检查 (REVIEW3 C3)。要秩 (无上界)、`NoSpawn`、`Total` 与服务前提 (只对 `OpUsed`),不要程序体有界。为此 `Confluence.v`、`StateConf.v` 抽出了以终态不变式为前提的 `control_confluence_st`、`state_confluence_st`。
- **活性。** `rewind_settles`:从满足 `TInvW` 与阶段不变式的状态出发,总有一段不带编排的扩展执行到达全部 `PRun` 且静止的状态;`rewind_settles_run`:起点满足 `TInvW`、全为 `PRun`,经任意扩展执行 (可带编排,含反应) 到达的状态都如此;`rewind_settles_orch`:从 `init` 出发的任意扩展执行。做法是让等待中的 fiber 放弃、撤空、卸载 (它们没有提供项,`held` 挡不住),然后取核心 `exists_quiet` 到静止状态的运行:从只有运行与回卷两种阶段的状态出发,它就是扩展运行 (`lift_lrun`,回卷中的 fiber 只走 `LUndo`、`LUnloaded`),静止状态里没有 `Unloading` 的 fiber (`Progress.quiet_settled_r`),所以没有 fiber 还在回卷;前提是对 `drop` 封闭的表有秩与上界,不要 `NoSpawn` 与完整提供。这是 TLA `RQuietSettled` 的存在形式。`deeper_bound`、`deeper_bound_from`、`deeper_bound_wait`:fiber 一次不回到 `PRun` 的回卷里,再深一层的次数不超过它原来组件的依赖个数。
- **终止 (`Ext/RewindTerm.v`)。** 对一切回卷,提供键的 fiber 也在内。不带编排的扩展执行都有穷 (`rewind_terminates`:`ERel` 良基;`rewind_no_infinite`),走不下去的状态全部回到 `PRun` 且静止 (`rewind_stuck`),合起来是 `rewind_converges`,对从全为 `PRun`、满足 `TInvW` 的起点经任意扩展执行 (可以带编排与反应) 到达的状态成立;`rewind_converges_orch` 从 `init` 出发。这是 TLA `RSettled`、`RConverges` 在没有编排时的形式,不要公平性:极大的执行不会停在仍有步可走的状态,无穷执行根本不存在。
  - 度量按秩逐层 (`Phi`):每个 fiber 一项 `nuE`,放在它的组件的秩那一层,层与层从低到高按字典序比。fiber `n` 的一步不改秩不超过它的别的 fiber (`EffW`:核心步沿用 `TermWF.muW_other` 的论证;撤提供项改的是声明这个键的 fiber 的 target,它们在上面;`es_done`、`es_resume`、`es_deeper`、`es_unloaded` 只换 `n` 的记录),`n` 那一项变小或消失 (`phi_drop`、`ext_drop`)。`nuE` 的分级与原来相同。
  - 走不下去:等着的总能放弃,放弃中的总能撤 (没有提供项,`PvG`) 或卸载完;没有这两种阶段时核心生命周期步都是扩展步 (`Rewind.lift_step`),所以状态静止,静止状态里没有 `Unloading` (`Progress.quiet_settled_r`)。
  - 2026-12-27 以前只对叶子 (不提供键的 fiber) 证了:关系是 `LeafStep`,叶子的项在秩之外,另要 `NoSpawnLeaf` 与编排里没有叶子的反应。
  - 理由:回卷的 fiber 不提供键,谁也不依赖它,它的步不改别人的目标 (`LFrame`)。度量按字典序:先是非叶 fiber 上 `TermWF.PhiW` 的向量 (`PhiA`、`nonleaf_drop`),再是叶 fiber 上按阶段的三元组 `nuE` 按名字排成的表 (`Bs`,按 `ListDec`;`leaf_measure`)。`es_deeper` 让依赖数下降,`es_resume` 回到目标等于视图的 `PRun`;再回卷要目标再变,那只能来自非叶 fiber 的步,它让 `PhiA` 下降 (`ext_drop`)。
  - 前提:秩与上界、`Hdeps`、`Hprovs`、`Hbody`,以及 `Hrank_drop` (去掉声明的键不改秩;`drop c ks` 提供与 spawn 的同 `c`,在 `Above` 下面的东西与 `c` 的相同,所以从上往下量的秩,即 `Rb` 减去往上最长的 `Above` 链的长度,同时满足 `Hrank` 与它)。不要程序有界、`HK`、`Total`、`NoSpawn`。实例 `RewindEx.rewind_instance_converges`。
- **实例。** `RewindEx.v`:D 在键 0、1 上登记,键 1 的提供者重启,D 只撤到键 1 的操作之下,保留键 0 的那一项 (`kept_nonempty`),等待、恢复、重新登记;`rewind_instance` 给出全部前提。`rewind_loop_gone`:REVIEW3 C4 的无进展循环在收紧后的规则下不再是一步。
- **rt.js 的留下规则 (`Ext/RewindKeyFree.v`,2026-12-24)。** rt.js 的回卷除了不碰变了的键的 put 与读,还留下资源与 `on` 登记 (edsl/FREER.md 第 32 节)。它不需要新的项:按 `errors/theories/Resource.v` 把获取读作世界键 `kr` 上的操作,`on` 登记读作组件的静态 `reacts` (不是项),each 成员、反应子 fiber 读作 `USpawn`,provide 读作 `UProv` (编码 `Enc`)。`rt_kept`:rt.js 的 `keptBy ks` 成立、`kr` 不在 `ks` 里,编码出的累加器就是 `Kept ks`;`rt_ks_world`:`ks` 只列声明的键、`kr` 不是声明的键时这个条件成立;`rt_nosp`:没有 spawn 项给出 `NoSp`;`rt_done`:rt.js 走的那一步就是 `es_done`,所以第 7 节的定理都管得到。`rt_kept_old`:旧规则蕴含新规则。`rt_needs_world`:`kr` 若在 `ks` 里,带获取的累加器都不是 `Kept`,条件去不掉。实例 `RewindEx.keyfree_instance`:把键 0 读作世界键,`es_done` 在 `r2` 留下的那一项就是一次获取,`rewind_instance` 就是留下资源的回卷。建模的主张 (没有证明的部分) 是编码本身:资源是世界键上的操作,回卷期间世界键的提供者不变;`on` 登记的行为同组件的静态反应。
- **算出的恢复点 (`Ext/RewindResume.v`,2026-12-24)。** `resume` 把恢复点算出来:`evs_of` 从保留的项读出轨迹事件 (`UOp` 读操作日志,`UProv` 读初始状态),`walk` 沿这些事件从旧到新走程序体,每个续延的参数取程序自己那条操作在重放状态上的输出,与 `Tr` 一样;它只看键与程序,不比较操作,所以 `Op` 不需要可判定相等。`walk_tr`:任何轨迹的程序都是 `walk` 的结果 (与 `tr_det` 合起来,轨迹允许的程序只有这一个)。`tr_narrow`:`c` 的轨迹,若保留的项不碰 `ks` (`Kept ks`),就是 `drop c ks` 读去掉 `ks` 的视图的轨迹,与 `tr_widen` 方向相反。不变式 `RT`:处在 `PRew`、`PGive` 的 fiber,它的项对应自己组件与视图的一段轨迹;`RI` (`PInv`、阶段不变式、`RT`) 被每个不带编排的扩展步保持 (`ri_step`),也被反应以外的编排步保持 (`ri_nstep`),初态成立 (`ri_init`)。于是 `done_resume`、`deeper_resume`:`RI` 状态里,`es_done`、`es_deeper` 的其余前提成立时,`resume` 有结果且满足轨迹前提;`es_done_computed`、`es_deeper_computed` 给出这一步本身,`ri_done_computed`、`ri_deeper_computed` 对从 `init` 出发、不含反应的任意扩展执行 (`NRun`) 成立 (2026-12-28 以前陈述为不带编排的执行,那里连插入也没有,只是空真地成立)。前提是 `Episode.pinv_step` 的那些 (秩、`Total`、合流的服务假设),因为运行中 fiber 的轨迹来自 `EPInv`;不要 `NoSpawn`,不要载入界。实现那一侧剩下的只是"自己的续点等于 `walk`",由对拍检查 (`difftest/ExtractRewind.v` 的 `rwalk` 就是带检查的 `walk`)。
- **嵌套的效应 (`Ext/EffectForest.v`,2026-12-25)。** fork 的核心 (`52f2a7e` 起) 把一个效应 setup 期间登记的效应挂成它的子项 (edsl/FREER.md 33.2),每个 fiber 的效应是一片树林。这个文件证明,按顶层节点读,树林就是演算的平的撤销栈:撤销次序是关闭次序的逆序 (`undo_rev`、`wb_undo`),分组不改变后进先出;监听器与别的 fiber 的 setup 登记的效应留在顶层,不碰打开的 setup (`exec_barrier`);setup 抛错时什么也不留,收集到的按逆序撤 (`exec_abort`,失败原子性);留下前 n 个顶层节点是在括号边界上切开运行,回卷日志 (根) 在同一处切开 (`exec_cut`、`log_cut`);按根读出的累加器里,`LUndo` 先弹的正是丢掉的节点,每个顶层节点的撤销是一块 (`acc_kept`、`undo_blocks`)。只关于括号序列与树,不依赖演算的文件。没证的是读法本身:每条有效应的指令恰好一个顶层节点。`rc.16+fork.6` 起续跑经加载句柄按次序认领留下的顶层节点 (edsl/FREER.md 34.8), 不再由核心按位置对上。
- **接到续点 (`Ext/ForestResume.v`,2026-12-25)。** 把树林的切点接到 `RewindResume.v`:从树林读出的累加器弹出与丢掉的节点一样多的项,剩下的是留下的节点的累加器 (`pop_dropped`);在那里 `resume` 算出的程序就是 `es_done`、`es_deeper` 要的,它沿着恰好与留下的顶层节点一样多的事件走到,也就是 fork 回卷日志里留下的条数,fork 正从那里续上 (`forest_done`、`forest_deeper`);满足 `Tr` 前提的程序只有它一个 (`forest_done_same`、`forest_deeper_unique`)。定理在 `RI` 下陈述,`RI` 沿不含反应的扩展运行成立 (`ri_init`、`ri_nrun`)。
- **帧给出同一个续点 (`Ext/RewindFramesResume.v`,2026-12-28)。** rt.js 不重放,而是在每项旁边记下当时的程序与输出。在不含反应的执行上,这样取出的续点等于 `resume` 的结果 (`frame_done`、`frame_deeper`),见 [UNDO-ZIPPER.md](UNDO-ZIPPER.md)。fork 的 freer 包只记每条指令自己的节点,从第一条被撤的指令续上,这也是同一个续点 (`Ext/RewindSaved.v` 的 `saved_done`、`saved_deeper`)。
- **没做。** 带编排步的合流 (只有安全)。合流仍以全部 `PRun` 为前提。算出的恢复点只对不含反应的执行证了 (反应可能破坏 `PInv`);`Ext/RewindOpt.v` 的 `ro_grow` 的前提不会自动成立,由计算判定 (第 11 节);`Ext/Catch.v` 的 `cs_catch` 仍以 `Tr`/`Corr` 为前提。

## 8. 持久表与原子升级 (`Ext/Persist.v`,已形式化)

[docs/research/components-dsu.md](../research/components-dsu.md) C2 第 2–4 步。取窄的一条:持久表放在演算旁边,核心不改。

- **模型。** 持久表 `pt : K -> V`。写入 `PWrite k f` 只改一个条目,不记逆、不重启、不碰演算状态。版本 c 在插入时读自己的键 `pkeys c`,
  运行的是 Reload 的组件 `(c, snap pt (pkeys c))`;插入要等可能提供这些键的 fiber 离开 (`conflict`),这是插入时读与首次 provide 时读一致的理由,但只是论证:模型允许在两者之间写这些键 (REVIEW3 B5)。
  演算自己重启 fiber 时沿用插入时的快照,重读要 `PReload p`。原子升级 `PUpg p c' τ` 用 τ 迁移 c' 的键上的条目,处置旧根,以迁移后的快照插入 c';
  c' 拒收时什么都不发生,持久表也不变。`PMig ks τ` 是单独的迁移。`pstep` 把这些输入翻译成 Reload 的输入。
- **定理。** `persist_wf`、`persist_live`、`persist_recovery`:第 0、1 层与效应部分 Sₑ 上的恢复精确性。`write_invisible`、`table_keeps`、`reads_table`。
  `upgrade_decompose`、`upgrade_same_runs`:被接受的升级与 `[PDis p; PMig (pkeys c') τ; PIns c']` 编译出同样的输入,执行完全相同 (Hayden 定理 1 的对应物;
  在这种编码下按定义成立)。只在升级是最后一个输入时成立,不是同余:原子升级保留插件序号 p,拆开的做法给新版本一个新序号,
  后面的输入指称 p 时两边不同 (REVIEW3 B3)。"原子"指决定全有或全无;演算里两种做法都有一段新旧版本都不在的窗口。`upgrade_atomic_noop`、`decompose_rejected`:两者只在拒收时不同。`PValid`、`pupgrade_valid`:GJB96 有效性作为 τ 的义务;"写入守 schema"没有形式化,是对当前表的裸前提 (REVIEW3 B6)。
  `persist_static`、`persist_cold`、`persist_agree`:合流以持久表为输入,每个幸存者都读到终态的表时等于按终态的表冷启动;`persist_agree` 只要两边的表在幸存版本读的键上一致,别的键可以不同。合流一档的服务前提只对组件体里出现的操作要求,程序前提只有秩 (不要完整提供)。
  `persist_agree_surv`:两次执行只要幸存者相同就一致,不要 `Fresh`,也不要表相同 (REVIEW3 B7)。
- **实例。** `PersistEx`:`ex_upgrade`、`ex_handover`、`ex_rollback`、`ex_stale` (最后一次读取之后的写入破坏 `Fresh`);
  `upg_not_congruence`、`upg_renamed` (B3)、`write_breaks_old_ok` (B6)、`stale_but_same` (B7)。
- **没做。** 运行中的读取 (PROPERTIES.md 4.7 节 R5);演算内部发生的持久写入;C2 原计划的绑定内 Sₑ × Sₚ 拆分;持久值上比 `=` 粗的 ≃。

## 9. 局部 catch (`Ext/Catch.v`,已形式化)

程序标一个选择点 `try A else B`:A 中途失败时撤到选择点,保留之前的项,改走 B (edsl/FREER.md 第 22 节)。只要求 fiber 没 dispose。2026-12-27 以前与局部回卷一样只对不提供键、不持有 spawn 项的根开放;证明其实用不到这三条:`wf_view` 本来就说 fiber 的视图里没有自己拥有的绑定,保留的 spawn 项由 `Rewind.sw_wf_any` 保住 `wf_parent`,撤掉的提供与子 fiber 走的是核心的 `LUndo` 与它的守卫。所以子 fiber (反应、spawn 出的)、提供键的、持有 spawn 项的 fiber 都可以接,换上的记录保留原来的 parent (edsl/PRINCIPLES.md 第 3 节)。rt.js 与 fork 核心 (`+fork.11`, fork `6c75e52`) 随后跟上, 在这些 fiber 上都接 (edsl/FREER.md 22.5)。

- **编码。** 表 `alt c j` 是在选择点 j 换成 handler 的同一组件 (前提 `Hdeps`、`Hprovs`);`home c` 是全部选择点都走主体的组件 (`Hhprovs`)。`cs_catch` 把失败中的 `Unloading acc w (Some e)` 换成 `alt c j` 的 `Loading P acc w`,错误清掉;恢复点 P 由前提给出 (`Tr`/`Corr`:`alt c j` 的一段轨迹产生了保留的项),同 `es_done`。`cs_home` 让非活动的 fiber 回到 `home c`,parent 不变:重新加载从主体开始。
- **安全与恢复。** `catch_wf_step`、`catch_wf_run`:扩展执行保持 WF,对表只要 `Hdeps`、`Hprovs`、`Hhprovs`。`catch_sinvw_step`、`catch_no_trace`:从 `SInvW` 的状态出发,沿任何扩展执行 (含编排与反应) `INV` 保持;撤掉的 A 的项哪里也不再持有,不留痕迹。前提同 `StateInv.sinvw_step`。`crun_core`:核心执行是扩展执行。
- **证法。** 换一个 fiber 的记录、保留它的项。`Ext/Rewind.v` 里不看程序体的换记录引理 (`sw_wf_any`、`sw_item`、`sw_acc`) 原样用上;看程序体的那几条假定体不变,这里体变了,它们要的"每个保留项的操作出现在体里"改由前提给出:`Corr` 把操作记进轨迹 (`corr_logged`),`Tr` 在 `alt c j` 的体里跑它 (`tr_opat`)。
- **实例与对拍。** `difftest/ExtractCatch.v`:组件取 `(i, sw)`,`alt (i, sw) j = (i, j :: sw)`,`home (i, sw) = (i, [])`;rt.js 与它逐步对拍 (difftest/README.md"局部 catch 的对拍")。
- **没做。** 合流与终止 (catch 让结局取决于失败;终止要 handler 不绕回主体,对拍的实例 sw 只增,但没有度量);外部失败 (`errors/`)。

## 10. fiber 内的并发 (`Ext/Par.v`,已形式化)

程序写 `par A B`,各分支交错着走,一个分支等外部回答时别的分支照走 (edsl/FREER.md 第 25 节)。一次加载走出的交错是一个顺序程序:按指令生效的次序排,在途的指令生效在落地的那一步。

- **编码。** 关系 `sib c c'`:`c'` 是同一插件的另一个交错 (`Hsprovs`:所提供的键相同)。`ps_pick` 让 Inactive 的 fiber 换成任一个兄弟:根或子 fiber(子 fiber 保留它的父 fiber),提供与否都行(2026-12-25 推广,原先只对根)。之后的加载是这个组件的核心加载。交错边走边定,所以这一步事后读:开始之前换成的就是这次走出的那个。`Ext/Catch.v` 的 `cs_home` 是只有一个固定兄弟的特例。
- **安全与恢复。** `par_wf_step`、`par_wf_run`;`par_sinvw_step`、`par_no_trace`,前提同 `StateInv.sinvw_step`;`prun_core`。
- **证法。** 换组件时 fiber 什么也不持有,`Ext/Rewind.v` 的 `sw_wf`、`sw_item`、`sw_acc` 照用,同 `Catch.v` 的 `Home` 一节。子 fiber 用 `sw_wf_par`:换上的记录保留父 fiber,父 fiber 的撤销栈没动,里面仍有这个子 fiber 的 `USpawn`。
- **运行时一侧由对拍支撑。** 交错的读法要运行时做到三点:分支失败时不再开始新指令,等在途的落地再失败;视图变了等落地再卸载;rt.js 与 fork 的包都在每个 fiber 上交错(根、子 fiber、提供者;rt.js 12-25 以前只在不提供的根上,edsl/FREER.md 34.3)。`edsl/test/par.js` 把每次加载的日志与它走出的交错的顺序程序对拍:随机分支挑法与随机到来的回答,程序轮流放在根、提供者、子 fiber 上,全部一致。
- **没做。** 终止与合流 (关于固定组件);分支之间传值;分支里的选择点与等待 (都是程序失败)。

## 11. 可选依赖上的局部回卷 (`Ext/RewindOpt.v`,已形式化)

加载中途等待 (edsl/FREER.md 第 26 节):`await k` 是对可选键的 `read k`,运行时在键缺席时不走它。键出现 (或可选键消失) 时,fiber 不必整个重载,只撤碰过它的项。这是局部回卷 (第 7 节) 与可选依赖 (第 1 节) 的组合。

- **编码。** 基础是 `Optional.v`:组件 `(c, S)`,`prog'` 把在场的 `S` 加进依赖、按 `S` 选程序体。扩展步是 `Optional.v` 的 `xstep` (`ro_x`),加上 `ro_grow`:没 dispose 的根 (2026-12-27 以前还要求不提供、没 spawn 过,证明用不到这两条,同 `cs_catch`:新视图解析到的绑定的所有者是活动的,回卷的 fiber 在卸载;留下的 spawn 项由 `sw_wf_any` 保持 `wf_parent`),在转去卸载之后、没有失败时,可以停在撤到一半处,变成 `(c, present γ c)` 的 `Loading P acc w'`。其中 `w'` 是新依赖此刻 `resolve` 出的视图,`P` 由前提给出 (`Tr`/`Corr`,同 `es_done`)。它是 `es_done` 紧接 `es_resume`,中间换在场集;续上时新视图已经齐了,不需要去掉键的那个组件。
- **安全与恢复。** `ro_wf_step`、`ro_wf_run` 不假设什么;`ro_sinvw_step`、`ro_no_trace` 的前提同 `StateInv.sinvw_step`;`rorun_x` 是保守性。`ro_grow_empty`:全部撤光时前提总成立,这一步就是 `Optional.v` 的重载。`ro_kept_pid`:留下的、碰新依赖的操作,都是在新视图给的 pid 下做的。
- **证法。** `ro_grow` 是换记录、保留项:`Rewind.v` 的 `sw_wf_any`、`sw_item`、`sw_acc` 与 `Catch.v` 的 `corr_logged`、`tr_opat` 照用;新视图的义务来自 `resolve_spec`、`visible_spec`。`Optional.v` 的步是 `prog'` 的核心步,或者对非活动 fiber 重选在场集再 `L-Begin`:`WF` 用 `wf_recomp`,其余用这里的 `rc_sinvw`。
- **没做。** 组合的合流、终止与活性 (各自单独成立);外部失败。rt.js 的停止点 (第一个不再有项碰变了的键的地方) 满足前提这一点,由 `edsl/test/await.js` 的随机对比支撑 (先等后到与先到结局相同)。实现的续点与 `cresume` 相同这一点,同样只由对拍支撑。所有可达状态里旧组件的轨迹都存在 (`Ext/RewindResume.v` 的 `RT`) 这一点没证:`RewindOpt.v` 只保持 `SInvW`,不保持 `EPInv`,所以它在 `ro_grow_same_body` 里是前提。
- **续点由计算判定 (`Ext/RewindOptResume.v`,2026-12-24)。** 与 `es_done` 不同,`ro_grow` 的前提不会自动成立:程序体按在场集选 (`xbody`),在场集变了,新程序体可以根本不以保留的项开头。所以这里证的是判定与充分条件。`cwalk` 沿保留的项从旧到新走新组件的程序体,逐项检查 `Tr`、`Corr` 的要求 (指令是该项的键上的操作、与日志里的操作相同,键是新组件的依赖、在新视图里解析到该项的 pid),要操作有可判定相等 (`Op_eq_dec`,同 `difftest/ExtractRewind.v` 的 `rwalk`)。`premise_iff`:保留的项都是操作时,前提对 `P` 成立当且仅当 `cresume` 返回 `P`;`ro_grow_computed`、`ro_grow_resume`、`ro_grow_same_body` 以此为前提 (`OnlyOps`):rt.js 从不留提供项与 spawn 项;`only_ops`:`WF` 状态里不提供、不持有 spawn 项的根自动如此。`ro_grow_computed` 是去掉轨迹前提、改用 `cresume` 的 `ro_grow`,`ro_grow_resume` 说每个 `ro_grow` 都续在算出的点上。充分条件 `regrow`、`ro_grow_same_body`:保留的项对应旧组件与旧视图的一段轨迹,新程序体与旧的相同,每个保留项的键都是新组件的依赖、新视图把它解析到该项的 pid,则它们也对应新组件与新视图的同一段轨迹,`cresume` 有结果,`ro_grow` 可走。最后一个条件反过来就是 `ro_kept_pid`,所以它也是必要的。`Print Assumptions` 是 closed。

第 7、9、10、11 节的扩展 (以及试运行与有界循环) 在私有 fork 上也有实现:包 `@cordisjs/freer`,跑在 fork 核心的 `rewind: true` 之上,与 rt.js 随机对拍一致。见 edsl/FREER.md 第 27 节。
