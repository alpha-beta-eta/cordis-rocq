# keys：键的卫生

设计与进度见 [DESIGN.md](DESIGN.md)。构建：先构建核心与 `errors/`（组合要用），再运行 `sh keys/build.sh`。

公理：2026-12-27 对 `theories/` 中全部 1189 条 `Theorem`/`Lemma`/`Corollary` 等逐条 `Print Assumptions`，69 条用函数外延
（`functional_extensionality_dep`），没有别的公理。按文件：
`Scoped.v` 2、`ScopedCons.v` 7、`KeysAsync.v` 6、`KeysOptional.v` 5、`KeysIntersect.v` 7、`KeysIntersectLive.v` 8、
`KeysTriple.v` 14、`KeysOptionalCons.v` 8、`KeysTripleLive.v` 8、`KeysTripleConf.v` 4。其余都不依赖公理。

插件提供的服务默认只给自己的子树用（私有键按实例区分），要给别的插件用必须显式导出；导出名有多个提供者时，
冲突是一个确定的值（与贡献键相同），不让任何 fiber 失败。

与现有形式化隔离：代码位于 `keys/theories/`，逻辑名 `CordisKeys`。对核心的保守性定理见 `ScopedCons.v`。

| 文件 | 内容 |
|---|---|
| `theories/Scoped.v` | 作用域、名字解析、导出名选择、`kstep`；归约到核心（`kstep_core`）、保持 `WF`、作用域不同则不冲突、无导出依赖时保守 |
| `theories/ScopedSafety.v` | 作用域唯一的不变式；插入、spawn、反应永不冲突；自己作用域上的绑定属于自己 |
| `theories/ScopedTerm.v` | 终止：扩展的生命周期步单独不能无限进行，含改绑带来的重新加载（`Ext/Reselect.v` 的实例：X-Begin 先按 `kprep` 重选绑定，度量是 `TermWF` 的良基度量 `Reselect.muR`，不要组件体有界；keys/ 的各终止定理都经这里） |
| `theories/ScopedLexicalRank.v` | 词法秩证书：保留私有并导出的一次提供，保持局部与全局寻址、提供完备性及对应状态的候选选择，给出改名后那张表的 `KAbove` 与终止 |
| `theories/ScopedLexicalSim.v` | 词法克隆表模拟源表（审查 K3）：锁步执行（`sim_kstep`），由此按 `LexicalAbove` 的秩得到源表的进展（`lexical_quiet_settled`）、终止（`lexical_termination`）与编排交错的合流（`lexical_dynamic_agree` 等），以及从编排起点出发、只走生命周期步的合流（`lexical_spawn_confluence`、不 spawn 时的 `lexical_control_confluence`）；服务义务对克隆表陈述；克隆结构的前提迫使 `roots` 取全体（`roots_total`） |
| `theories/ScopedLexicalPaths.v` | 通用的路径克隆：只要给出每个组件的子组件列表，克隆结构、它的五个等式与合法上下文都由此给出，`ScopedLexicalSim.v` 的定理只剩秩、有界、`kSub` 与服务义务（`path_quiet_settled`、`path_termination`、`path_no_infinite_run`、`path_dynamic_agree`、`path_spawn_confluence`、`path_control_confluence` 等）；提供与导出不相交时，秩只需沿 `GlobalAbove`（`path_rank`） |
| `theories/ScopedProgress.v` | 没有死锁（`Ext/Reselect.v` 的 `rquiet_settled` 的实例；秩按原始名字算；按词法秩的版本见 `ScopedLexicalSim.v`、DESIGN 2.5）：quiet 的状态都 settled；Inactive fiber 等待的原因只有没有候选、并列、键不可见 |
| `theories/ScopedConf.v` | 控制层合流（组件不 spawn，要完整提供 `kTotal`；`Ext/Reselect.v` 的 `rcontrol_confluence` 的实例）：同样的 fiber 与活跃性、同样的键所有者、同样的候选与解析、同样的选择。不要 `kTotal` 的版本在 `ScopedSpawn.kcontrol_confluence_nt`（服务假设下） |
| `theories/ScopedSpawn.v` | 带 spawn 与服务状态的合流（子 fiber 继承父 fiber 的选择；前提见 DESIGN 2.5）：按规范名对应，组件、活跃性、键所有者、服务状态、解析与并列都一致；组件不 spawn、起点没有 spawn 项时改名是恒等，得到不要 `kTotal` 的控制合流 `kcontrol_confluence_nt`（候选换成解析与并列，另加服务状态一致） |
| `theories/ScopedDynamic.v` | 与编排交错的合流：同样的存活组件次序 ⇒ 终态按标签对应、解析与并列一致；静态组装 |
| `theories/ScopedCons.v` | 对核心的保守性（K6）：所有名字导出、没有私有依赖、且满足 `kSub` 时，扩展与基组件表上的核心走同样的步，只在三处分开（核心报冲突处、实例 id 重用、选择过时的 fiber 的惰性一步）；`sim_back`/`back_run`、`sim_fwd`/`fwd_run` |
| `theories/KeysAsync.v` | 与外部读取的组合（DESIGN.md 第 7 节）：先展开再提升与先提升再展开给出同一张核心表；不读世界的程序意义不变 |
| `theories/KeysAsyncLive.v` | 键 × 外部读取的终止、进展与合流：组合在每个世界下就是展开后那张表上的键扩展（`ka_tables`），秩、`kSub`、有界等义务在扩展程序上一次给出，对所有世界成立（秩按原始名字算） |
| `theories/KeysOptional.v` | 与可选依赖的组合：导出名上的可选依赖，在场集合与选择都放进 fiber 的组件；保持 `WF`；无可选依赖时就是键的步 |
| `theories/KeysOptionalConf.v` | 键 × 可选依赖的控制合流（组件不 spawn，起点的 fiber 都是根，要 `oTotal`；`Reselect.rcontrol_confluence` 的实例；不要它的版本是 `KeysOptionalSpawnB.kocontrol_confluence_nt`）：同样的 fiber 与活跃性、Active 的同样在场集合与选择、同样的键所有者与候选 |
| `theories/KeysOptionalSpawn.v` | 键 × 可选依赖带 spawn 的合流（spawn 出的组件与反应组件不声明可选名）：规范化 Inactive 根之后在改名下一致，解析与平局相同 |
| `theories/KeysOptionalSpawnB.v` | 同上，子组件也可以声明可选名：规范化每个 Inactive fiber 之后在改名下一致，解析与平局相同；组件不 spawn、起点没有 spawn 项时得到不要 `oTotal` 的控制合流 `kocontrol_confluence_nt` |
| `theories/KeysOptionalDynamic.v` | 键 × 可选依赖与编排交错的合流（范围同 `KeysOptionalSpawn`）：同样的存活组件次序 ⇒ `onorm` 之后终态按标签对应、解析与平局一致；静态组装 |
| `theories/KeysOptionalCons.v` | 可选依赖一侧的保守性：没有私有名时组合与 `Ext/Optional.v` 在对应关系下走同样的步，例外是 `ScopedCons` 的三处与子 fiber 的在场集合两边不一致时 |
| `theories/KeysOptionalLive.v` | 键 × 可选依赖的终止与进展：X-Begin 先重选在场集合、各步检查在场是否最新，终止也是 `Ext/Reselect.v` 的实例（X-Begin 的准备 `obprep` 先重选在场、再按 `kprep` 重选绑定），新鲜性检查是 `ofr`，目标是选完两者后的 `bt'`（不变式 `OKInv`；秩按原始名字算；不要组件体有界） |
| `theories/KeysTripleConf.v` | 三者组合的合流：在继承项都已解析的状态上，组合的生命周期步就是 `KeysOptional` 的步（`KeysTripleLive.ktstep_core_kostep`），合流取自 `KeysOptionalSpawnB.v` |
| `theories/KeysIntersect.v` | 与交集生命期的组合：处理器族，反应子 fiber 自己选它没继承到的导出依赖；保持 `WF`；无未解析继承项、处理器不看载荷时就是键的步 |
| `theories/KeysIntersectLive.v` | 键 × 交集生命期的终止与进展：反应子是处理器族的实例，键的定理用到从状态读出的表上（各基组件的处理器取它当前子 fiber 的基组件，`kidsB`；不变式 `IKInv`；秩按原始名字算） |
| `theories/KeysTriple.v` | 三者同时：基组件是对 `(c, S)`，两种造表次序给出同一张表（`tables_agree`，DIRECT-SEMANTICS 第 6 节的次序无关） |
| `theories/KeysTripleLive.v` | 三者组合的终止与进展：继承项都已解析时，生命周期步是 `KeysOptional` 的步（`ktstep_core_kostep`），反应是在扩展了当前子组件的表上的键反应（不变式 `TTInv`；秩按原始名字算） |
| `theories/Examples.v` | 两个实例、导出名并列、更高优先级者胜出、改绑、同一处理器并发触发，均为计算验证 |
| `theories/ExamplesConf.v` | 端到端实例：对 `Examples.v` 的表证明 `kdynamic_confluence` 的全部前提，代入两种交错的真实执行（并列、优先级、私有键）；私有地提供名字的组件不与自己相遇（`no_copair`） |
| `theories/Takeover.v` | 赢家离开后另一方接手（docs/PROMISES.md）：quiet 的可达状态上严格最高优先级的候选被选中（`select_top`），未失败、导出依赖都已解析且私有依赖可见的 fiber 是 Active 的（`quiet_takeover`）；执行中没有处置的根一直在场（`root_persists`）；处置赢家之后依赖者还是原来那个，终点上剩下的一方是严格最高的候选、依赖者没有失败时绑到它（`takeover`、`takeover_sel`，并列时 `takeover_tied`）；实例 `TakeoverEx`（秩按原始名字算，不要上界） |
| `theories/KeysPatient.v` | 键卫生下的 L4（docs/properties/LOCALITY.md 第 3.2 节）：只靠耐心的调度会让依赖者开始两次，加上 rt.js 的 `providersFirst` 也一样（`Counter.twice_patient`，计算验证）；耐心且受保护的调度（`KPatient`：开始时，该 fiber 与每个 Active fiber 的导出依赖上，还可能上来的导出者都低于某个在场的候选）下，从满足 `KTInv` 的任何状态出发，生命周期执行每个 fiber 至多开始一次（`kreach_L4_patient`，含 spawn；秩按原始名字算，要上界）；组件不 spawn 时条件可判定（`kpatient_b`）；实例 `Counter.guarded_once` |
| `theories/ScopedLexicalExamples.v` | 两个不相交的私有子树、原始按名秩的反例、遮蔽、私有并导出的单次提供、局部捕获与公开优先级的实际读取 |
| `theories/ScopedLexicalSimExamples.v` | 两个分支各私有地提供对方所读的名字：按名秩不存在，但 `ScopedLexicalSim.v` 的全部前提成立，得到进展、终止与合流（`two_branch_progress`、`two_branch_termination`、`two_branch_confluence`）；同一张表经 `ScopedLexicalPaths.v` 只给出子组件列表（`TwoBranchPaths`，含 `paths_spawn_confluence`）；两个不 spawn 的根各私有地提供对方所读的名字，按名秩不存在（`name_rank_impossible`），控制层合流仍成立（`TwoRoots.two_roots_control`） |
