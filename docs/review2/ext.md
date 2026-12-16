# 第二轮陈述审查:errors/、keys/、theories/Ext/、theories/Services/(0847a9a..HEAD)

2026-12-16,针对 HEAD `dde98c0`。范围:`git diff --name-status 0847a9a HEAD -- errors keys theories/Ext theories/Services`
列出的新增或改动文件,`Ext/Reload.v`、`Ext/SubstOptional.v` 除外。方法同 docs/REVIEW.md:对照文档读陈述,用 coqc 查
`About`/`Print Assumptions`,对可疑前提写小证明。**[已验]** 表示用 coqc 检查过,**[推断]** 表示读代码得出。
检查文件都在 `checks/ext/`(下文简写为 `ext/`)。

## 总结

| 编号 | 位置 | 严重程度 | 一句话 | 建议 |
|---|---|---|---|---|
| X1 | `errors/theories/Reconfigure.v`;errors/README:55、docs/EDSL.md:3048–3050、3091 | 夸大 | `chg`、`rep` 是自由参数,与世界、回答、`Async.prog'` 没有任何形式联系;`reconfigure_agree` 对 `chg ≡ true`、任意 `rep` 都成立,只是 `dynamic_agree_perm` 加一个置换引理。文档说"证明要求两个世界对每个请求回答相同",定理并不要求。另外两边都要 `NoFailed`,而这是在 errors/ 里:配置读取被拒(`EExt` 得 `None` 变成 `EFail`)的执行被排除 **[已验]** | 改文档,写明 `rep`/`chg` 与世界的联系是建模约定、`unfold_agree` 是另一条独立的引理;或者把表取成 `(组件, 世界)` 上的 `prog'`,由 `AskAgree` 定义 `chg`、推出 `rep_same`。注明 `NoFailed`,或者改用 `DynamicF.vdynamic_agree` 允许失败 |
| X2 | `Ext/GHygiene.v`;docs/EDSL.md:2827、3047 | 文档不一致(夸大) | 汇总定理(`ghyg_confluence`、`ghyg_static`、`ghyg_recovery`)都不带 `GuardsOwn`,讲的是把读取换成 `hread` 的服务 `GH`。`GuardsOwn` 下 `GH` 与 `GContrib` 的执行对应没有证(CONTRIB.md:189 自己写明了)。EDSL 却说"`GHygiene.v` 证明……可交换,条件是 `GuardsOwn`" **[已验]** | EDSL 两处改成 CONTRIB 的说法:证的是 `GH` 上的结论,`GuardsOwn` 只经 `hread_closed` 说明 `GH` 与 `gresolve` 在守条件的状态上一致 |
| X3 | `keys/theories/KeysAsyncLive.v`、`KeysIntersectLive.v`、`KeysOptionalLive.v`、`KeysTripleLive.v`(及 `KeysTripleConf`);keys/DESIGN 第 476–545 行 | 前提偏强(未写明) | 组合版本的秩义务 `KAAbove`、`IKAbove`、`OAbove` 都和 `ScopedTerm.KAbove` 一样按原始名字匹配(`In y (privs ++ exports) /\ In y (map dname deps)`)。审查 K3 的限制(两个分支各有同名私有提供者的程序没有秩)在组合上原样存在;词法模拟只修了纯键的定理 **[推断,按定义]** | DESIGN 的组合各节、README 注明"秩按原始名字算,K3 的限制仍在",与 `ScopedProgress` 一行的写法相同 |
| X4 | keys/README.md 的文件表 | 文档不一致 | 表里没有 `KeysAsyncLive.v`、`KeysIntersectLive.v`、`KeysOptionalLive.v`、`KeysTriple.v`、`KeysTripleLive.v` 五行(都在 `_CoqProject` 里);`KeysTripleConf.v` 一行说"用上一行的结果",上一行是 `KeysOptionalCons.v`,实际用的是 `KeysTripleLive` 与 `KeysOptionalSpawnB` **[已验]** | 补五行,改"上一行"为具名引用 |
| X5 | `Ext/Each.v` 头注释第 4 行、`each_once`;EXTENSIONS:594 | 夸大(轻微) | "每个在场实例一个子 fiber"是按组件相等认成员的(`member γ n (h e)` 只看 `fcomp g = h e`)。`h e1 = h e2` 时两个实例共用一个子 fiber,与"整族装上"的读法(两个 fiber)不同;`EOn` 或程序体 spawn 出的同一组件的子 fiber 也算成员 **[推断]** | 头注释写明实例按 `h e` 区分,"每实例一个"要求 `h` 在在场实例上单射;或者在 fiber 上记下载荷 |
| X6 | `Services/ContribGuard.v` 头注释第 30–32 行 | 夸大(轻微,注释) | "秩到顶的节点在否定环上或依赖于否定环"没有定理;只证了反方向(有分层就没有坏节点,`stratified_no_bad`) **[推断,检索过文件]** | 注释改为"有分层时没有坏节点";要保留原句就补引理 |
| X7 | `Ext/Nested.v` 的 `gprovs` | 无问题(说明) | 只要存在一个可容许列表,`HG` 加 `Total` 就迫使 `gprovs = []`(`gbody` 里没有 `PProvide`)。文档没有声称 group 能提供键,所以无害,只是参数多余 **[已验]** | 可删去 `gprovs`,或在注释里写明 |
| X8 | errors/ 与 keys/ 的 `.vo` | 构建状态(不是陈述问题) | `errors/theories` 的 5 个 `Subst*.vo` 与当前 `theories/SubstSkip.vo` 不一致(`c1aa0f0` 在它们编译之后改了 `SubstSkip.v`);keys/ 从 `ScopedSpawn.vo` 起与当前 `theories/Confluence.vo` 不一致(`72c1607` 改了 `Confluence.v`,keys 的 `.vo` 是 12-13 的)。把源文件复制到临时目录、对 HEAD 的核心重编:errors 的 5 个 `Subst*` 与 keys 全部 28 个文件都能通过 **[已验]** | 重跑 `errors/build.sh`、`keys/build.sh`。仓库里没有重编 |

第一轮的 N1、N2 **确实修好了 [已验]**:`NestedEx.ex_complete` 把 `nested_complete` 用到一个 `Kb = 2`、深度 2、两步对账的真实执行上,
全部前提由实例给出,`Closed under the global context`。

重点问题的答案:

- **允许失败的版本是否真的允许失败。** 是的。`DynamicF.vrestart_invisible`、`vback_to_old` 的前提里没有 `NoFailed` 或等价物,
  与 `vdynamic_agree` 相同 **[已验]**;`SubstFailConf.vconfluence_failures_subst`、`SubstVF.vrel_failed` 也不要求无失败
  **[已验]**。例外是 `Reconfigure.v`(X1):它建在核心的 `dynamic_agree_perm` 上,要 `NoFailed`。
- **各 Subst\* 是平移还是真有失败相关的内容。** `SubstVF` 有:关系多了记下的视图(`FR`),`vrel_failed` 给出标记相同、视图在
  改名下对应,`clear_back` 处理清除。`SubstFailConf` 有:把失败合流(标记相同)搬到新表,`rho` 一条没搬,文档写明了。
  `SubstOptionalVF` 是 `SubstVF` 与 `SubstOptional` 的组合,另有 `clear_S`。`SubstQueue`、`SubstAsync` 是平移(队列、外部读取,
  与失败无关),文档也是按平移写的;`SubstAsync.one_sided_read` 只说明 `ProgS` 不能把单侧读取与不读的程序关联起来。
- **Live 版本的公平性前提。** keys 的 `*Live.v` 没有公平性前提:"Live" 指"从状态读出的表",前提是 `Linked`/`TLinked`、
  `OptNotReq`、秩义务、`OSub`。没有像 N1 那样的全函数族,看不出矛盾 **[推断]**。但仓库里没有任何实例用到
  `kitermination`、`kotermination`、`kttermination`、`koquiet_settled`、`ktquiet_settled` 等(只在定义它们的文件里出现)
  **[已验,grep]**,所以没有机械证据表明它们不是空真。秩义务见 X3。
- **实例是否满足定理的全部前提。** `NestedEx`、`FailExamples` 是的(都 `Closed`,直接调用主定理)**[已验]**。`ScopedLexicalSimExamples`
  的三个实例在重编的副本上 `Closed` **[已验]**。

## X1. `Reconfigure.v`:世界与回答没有进入陈述。夸大。[已验]

- 文档:
  - errors/README.md:55:"只替换回答变了的组件,与全部替换、与新世界里的冷启动在改名下一致;回答相同的世界展开成同一个程序"。
  - docs/EDSL.md:3048–3050:"只替换回答变了的组件、其余不重载,与全部替换(即在新世界里重新开始)等价,已证……**证明要求两个世界对
    程序可能问的每个请求回答相同**"。
  - `Reconfigure.v` 头注释:"an unchanged component is its own new version (`rep c = c`), which is the case when the new world
    unfolds its program to the same core program (`unfold_agree`)"。
- 实际:节 `Reconfigure` 的参数是任意核心表 `prog : C -> Component`、`chg : C -> bool`、`rep : C -> C`,唯一的联系是
  `rep_same : chg c = false -> rep c = c`。`Async`、世界、`prog'` 都不出现;`unfold_agree` 在另一个节里,结论是两个 `EProg` 展开
  相等,没有被 `reconfigure_*` 用到。`reconfigure_agree` 的证明就是 `dynamic_agree_perm` 加 `reconfigure_outcome`(一个纯列表的
  置换引理)。另外结论带着 `NoFailed Σ γ1`、`NoFailed Σ γ2`。
- 证据:`checks/ext/q4.v` 取 `chg := fun _ => true`、`rep` 任意,`rep_same` 空真,`reconfigure_agree Kd Σ prog (fun _ => true) rep
  rep_same_vacuous` 通过类型检查。也就是说,"回答变了"的判断与定理无关,定理对任何 `rep` 都成立。`checks/ext/q3.v` 的 `About` 列出了
  两个 `NoFailed` 前提;`Print Assumptions reconfigure_agree` 是 `Closed`,`unfold_agree` 用函数外延(与文档一致)。
- 后果:EDSL 的"证明要求两个世界回答相同"不对,定理不要求;那是 `unfold_agree` 的前提,而 `unfold_agree` 只是让读者相信
  "`rep c = c` 是合理的约定"。在 errors/ 里,外部读取被拒正是失败的来源之一,而定理把有失败的执行排除了。
- 建议:
  1. 文档改为:"选择性替换与全部替换的终态一致,对任何把组件映到新版本的 `rep`(未变的组件映到自己)成立;`rep` 由世界决定是建模
     约定,`unfold_agree` 说明回答相同的世界给出同一个核心程序。"并注明 `NoFailed`。
  2. 想让陈述真正讲世界:取表 `C × World`,`prog (c, w) := prog' xprog w c`,`rep (c, w) := (c, w')`,`chg (c, w) := negb (AskAgreeb w w' (xbody c))`,
     由 `unfold_agree` 推出 `chg = false` 时两版组件相等(需要的是组件相等,而不是名字相等,所以还要改 `rep_same` 的形式或让表按组件取商)。
  3. 允许失败:换成 `DynamicF.vdynamic_agree`(它没有置换版本,要先补 `vdynamic_agree_perm`)。

## X2. `GHygiene.v`:`GuardsOwn` 不是任何汇总定理的前提。文档不一致。[已验]

- 文档:docs/EDSL.md:2827:"`Ext/GHygiene.v` 证明私有名的读取与别的插件的贡献可交换,条件是私有贡献的守卫只提私有名(`GuardsOwn`)"。
  EDSL.md:3047:"`GContrib` 的键卫生一层已证(`Ext/GHygiene.v`,条件是私有贡献的守卫只提私有名)"。
- 实际:`ghyg_confluence`、`ghyg_static`、`ghyg_recovery` 的服务是 `GH`(私有名在 `own q s` 上求值),前提是 `GReadsOwn`、
  `Obligations`、`TotalProv`(恢复另要 `GContribSingle`),**没有 `GuardsOwn`**。`GuardsOwn` 只出现在 `ghprog_closed`(改写后的贡献守条件)
  与 `hread_closed`(守条件的状态上 `hread = gresolve`)。"`GuardsOwn` 下 `GH` 与 `GContrib` 的执行逐步相同"没有证,CONTRIB.md:189 写明了。
- 证据:`checks/ext/q5.v` 的 `About ghyg_confluence`:前提里有 `GReadsOwn …` 与 `Summary.Obligations …`,没有 `GuardsOwn`;四条定理都 `Closed`。
- 读法:`GH` 上的可交换是无条件的,因为 `hread` 本来就不看别的标记;要把结论说成"对真实的 `gresolve` 成立",缺的正是执行对应。
- 建议:EDSL 两处照 CONTRIB.md:185–189 改写;或者补执行对应(`GuardsOwn`、初始状态守条件 ⇒ `GH` 与 `GContrib` 的执行逐步相同),
  再把 `ghyg_*` 搬到 `GContrib`。

## X3. keys 组合版本的秩仍按原始名字算。前提偏强(未写明)。[推断]

- 文档:keys/DESIGN 第 476–545 行的组合各节(`KeysAsyncLive`、`KeysIntersectLive`、`KeysOptionalLive`、`KeysTripleLive`)描述秩义务为"沿提供、
  spawn 与每个处理器实例上升",没有提按名。README 只在 `ScopedProgress` 一行注明"秩按原始名字算;按词法秩的版本见 `ScopedLexicalSim.v`"。
- 实际:
  - `KeysAsyncLive.v:46` `KAAbove c c' := (exists y, In y (kprivs c ++ kexports c) /\ In y (map dname (kdeps c'))) \/ KASpawns c c'`;
  - `KeysIntersectLive.v:130` `IKAbove` 同形;
  - `KeysOptionalLive.v:256` `OAbove` 同形,另加可选名;`KeysTripleLive` 用 `OAbove`。
  与 `ScopedTerm.KAbove`(`ScopedTerm.v:318`)一样,不看作用域:两个分支各私有地提供对方读的名字时有环,秩不存在
  (同 `ScopedLexicalExamples.unqualified_rank_is_impossible`)。第 10–12 节的词法模拟只针对纯键的表,没有搬到组合上。
- 建议:在 DESIGN 的组合各节与 README 补一句"秩按原始名字算,K3 的限制仍在";以后需要时把 `ScopedLexicalSim` 的克隆做到组合的表上。
  没有在组合上构造反例。

## X4. keys/README 的文件表漏行。文档不一致。[已验]

- `keys/_CoqProject` 有 `KeysAsyncLive.v`、`KeysIntersectLive.v`、`KeysTriple.v`、`KeysOptionalLive.v`、`KeysTripleLive.v`,README 的表里没有
  (`grep -n "Live\|Triple" keys/README.md` 只命中第 29 行 `KeysTripleConf.v`)。DESIGN 有这些文件的节。
- keys/README:29 `KeysTripleConf.v`:"组合的生命周期执行就是 `KeysOptional` 的,用上一行的结果"。上一行是 `KeysOptionalCons.v`;
  `KeysTripleConf.v` 头注释写的是经 `KeysTripleLive.ktstep_core_kostep` 归到 `KeysOptional`,再用 `KeysOptionalSpawnB` 的合流。
- 建议:补五行,第 29 行改为具名引用。

## X5. `Each.v`:按组件认成员。夸大(轻微)。[推断]

- 文档:`Each.v:4–5` "keeps one child fiber per present instance of the scope";EXTENSIONS:594 "作用域每个在场实例一个成员";头注释
  "This is what installing the whole family would give"。
- 实际:`member γ n c := exists m g, fibers γ m = Some g /\ fparent g = Some n /\ fcomp g = c`;守卫 `EGuard` 要求 `~ member γ n (h e)`;
  `each_level` 的结论是存在 `fcomp g = h e` 的子 fiber。`Intersect.progE` 里载荷只用来选组件 `h e`,fiber 不记载荷。所以:
  - `h e1 = h e2`(e1 ≠ e2)时,一个子 fiber 同时满足两个实例的 `each_level`,守卫也拦住第二个;"整族装上"的读法里是两个 fiber。
  - 由 `EOn`(边沿反应)或程序体 `PSpawn` 产生的、组件恰好是 `h e` 的子 fiber 也算成员。
- 对单射的 `h`(EDSL 里 `h e` 通常带着 e)没有影响。
- 建议:头注释写明"实例按组件 `h e` 区分;`h` 在在场实例上单射时才是一实例一成员";或者在子 fiber 上记载荷。

## X6. `ContribGuard.v`:坏节点的刻画只证了一半。夸大(注释)。[推断]

- 文档:`ContribGuard.v:30–32` "A node whose rank hits the cap is on, or depends on, a cycle through a negation."
- 实际:证了的是 `stratified_no_bad`(存在分层函数 ⇒ 没有坏节点)与 `pos_no_bad`;"坏 ⇒ 在否定环上或依赖于否定环"没有引理
  (文件里检索 `cycle`,只出现在注释里)。`effective_sound` 只对好节点成立。CONTRIB.md:159–171 的表没有这样声称,只是头注释。
- 建议:注释改为"有分层时没有坏节点(`stratified_no_bad`);到顶表示没有分层能涵盖这个节点",或者补引理。

## X7. `Nested.v`:`gprovs` 被迫为空。无问题(说明)。[已验]

- `HG : forall l, Adm l -> prog (G l) = mkComponent gdeps gprovs (gbody l) greacts`,`gbody l` 只有 `PSpawn` 与 `PDone`。核心的 `Total`
  要求每个声明的键在每条到 `Done` 的路径上都有 `PProvide`,所以只要有一个 `Adm l`,`gprovs = []`。
- 证据:`checks/ext/q6.v` 证明了 `gprovs_forced_empty`(由 `HG`、`Total`、`Adm l` 推出 `gprovs = []`),`Closed under the global context`。
- 文档没有声称 group 能提供键,`NestedEx` 也取 `gprovs = []`。这个参数只是多余。
- 顺带:`NestedEx` 的服务没有操作,也没有键,所以 `Nested` 的定理在有键、有依赖的 group 上没有实例覆盖。EXTENSIONS:437 写明了
  "服务没有操作"。

## X8. `.vo` 过期。构建状态,不是陈述问题。[已验]

- `ext/t_*.v` 逐个加载:errors 的 `SubstVF`、`SubstQueue`、`SubstAsync`、`SubstOptionalVF`、`SubstFailConf` 报
  "makes inconsistent assumptions over library Cordis.SubstSkip";`Reconfigure`、`DynamicF`、`LiveCell`、`HandleScope`、`AsyncAcquire`、
  `FailExamples` 正常。原因:`theories/SubstSkip.v` 在 `c1aa0f0`(12-14 21:37)改过(`catch_up` 改名为 `catch_up_undo`,内部引理改用 `UndoL`),
  errors 的这几个 `.vo` 是 21:35 编译的。
- keys:`ext/k_*.v` 逐个加载,`ScopedSpawn`、`ScopedLexicalSim`、`ScopedLexicalSimExamples`、`KeysAsync`、`KeysTripleConf`、`ExamplesConf`
  报与 `Cordis.Confluence` 不一致(`Confluence.v` 在 `72c1607`(12-14)改过,keys 的 `.vo` 是 12-13 的)。
- 在 `ext/errcopy/`、`ext/keyscopy/` 复制源文件,对仓库里当前的核心 `.vo` 重编:errors 的 5 个 `Subst*` 全部通过;keys 按 `_CoqProject`
  顺序 28 个文件全部通过。所以源码与 HEAD 一致,只是仓库里的 `.vo` 过期。
- 本报告中 errors `Subst*` 与 keys 的 `Print Assumptions` 都是在这两个副本上做的。

## 逐条核对过、没有问题的

**errors/**

- `DynamicF.vrestart_invisible`、`vback_to_old` **[已验,checks/ext/q1.v、q3.v]**:前提与 `vdynamic_agree` 相同(义务 B 五条、`HNoRej`、`HProv`、
  `RootIns`),没有 `NoFailed`;结论是带 `failmark` 的 `AgreeL`。`vback_to_old` 的 `IDis (length (icomps ins))` 指的正是新插入的 `c`。
  与 errors/DESIGN:164、PROPERTIES:345 一致。`Closed`。
- `SubstVF.v`:`vsubst_skip`、`vsubst_skip_back`(经 `comps_flip`)、`vrel_failed`(标记相同、视图在改名下对应)、`vcatch_up`、
  `vsubst_skip_quiet`(右边追平以后也没有可清的失败,`clear_back`)。与头注释、PROPERTIES:160–162 一致。`Closed`。
- `SubstFailConf.vconfluence_failures_subst` **[已验]**:前提全是旧表 `prog1` 上的(含 `NoSpawn`,与 `vconfluence_failures` 一致),新表只要
  `CompS`;没有 `NoFailed`;共享键的拥有者只比较 `G k = false` 的键,`rho` 一条没搬,头注释与 PROPERTIES:167–170 都写明了。`Closed`。
- `SubstQueue.v`、`SubstAsync.v`、`SubstOptionalVF.v`:陈述与头注释、PROPERTIES 一致,`Closed`。`SubstOptionalVF` 用的 `OptionalViewFail.ovstep`
  里,`L-Unloaded` 记视图,`VClear` 是 `clear_failure`(看下一次 `LBegin` 会选的视图)。
- `LiveCell.v` **[推断]**:`write_fresh` 是 `dependent_relies` 加"累加器非空 ⇒ installed";`write_view_step` 实际只用到"前后都 installed ⇒ 视图不变",
  token 不起作用,结论比注释说的更一般,不算问题。`write_handle` 就是 `child_keeps_handle`。
- `HandleScope.v` **[推断]**:`RunWhile` 只在每步之前检查,所以 `child_keeps_handle` 在 m 最后一步卸载时也给出结论,这是对的(那一步
  之前提供仍被依赖)。`child_keeps_handle` 不要求 o 是 m 的父 fiber、键是私有的,比 README 说的更一般。
- `AsyncAcquire.v` **[推断]**:`rstep` 的三条规则与头注释一致;`commit_enabled` 靠 `load_step` 总能走;`rquiet_settled` 正确。`ODispose`
  这类别的 fiber 的步由 `loading_frame` 保证不动 Loading 的 fiber。
- `FailExamples.v` **[已验]**:`read_fails_every_schedule`、`spawn_fail_agree` 直接调用 `vconfluence_failures`、`vspawn_confluence`,`Closed`;
  确有 fiber 失败。

**theories/Ext/**

- `Nested.v` / `NestedEx.v` **[已验,checks/ext/q2.v]**:`nested_complete` 的前提是 `HG`(只对 `Adm`)、`HK`、`Hrank`、`Hbnd`、`Total`、服务假设;
  `ex_complete` 全部给出,`Closed`。N1(前提矛盾)与 N2(`greconcile` 路径)都修好了。
- `OptSpawn.v`、`OptDynamic.v`:12-02 以后只改了 import(`ProjEpisode` 移到核心)和一处注释,陈述没变。
- `Each.v` 除 X5 外:`ereach_ireach`、`ewf_reachable`、`einv_reachable`、`equiet_settled`、`each_once`、`each_level` 的陈述与头注释一致,`Closed`。
- `GHygiene.v` 除 X2 外:`hread_gresolve`、`hread_closed`、`ghyg_hyps`、`ghyg_covers`、`priv_needs_closed`(反例计算)与 CONTRIB.md:173–190 一致,`Closed`。

**theories/Services/**

- `Layer.v`:12-02 以后只新增 `cchain_free`。`free` 的意思是"没有谁要求它等"(`ContribOrder.v:390`),`Layer` 里由 `louter = []` 推出;结论
  "`chain` 排在前面的在 `cchain` 里也在外面,有环被打破时也一样"与 LAYERS.md:438、EDSL.md:3090 一致,`Closed`。
- `ContribGuard.v` 除 X6 外:`effective_perm`、`gresolve_perm`、`pos_effective_fix/least/mono`、`effective_sound`、`stratified_no_bad`
  (正边不升、负边严格降)、`neg_two_fixpoints`、`gcontrib_confluence` 与 CONTRIB.md:159–171 一致。

**keys/**(只看了头注释、定义与主定理陈述)

- `KeysIntersectLive`、`KeysOptionalLive`、`KeysTripleLive`、`KeysTripleConf` 的公理与 DESIGN 一致:`KeysOptionalLive` 无公理,其余只用
  函数外延 **[已验,checks/ext/q7.v,在重编的副本上]**。
- `ScopedLexicalSimExamples` 的 `two_branch_confluence`、`paths_spawn_confluence`、`two_roots_control` 都 `Closed` **[已验]**。

## 没有看的

- errors/ 改动过的旧文件:`Async.v`、`AsyncKind.v`、`FailConf.v`、`FailCrux.v`、`IdealFail.v`、`OptionalViewFail.v`(只看了 `ovstep` 与 `clear_failure`)、
  `Queue.v`、`Resource.v`、`SpawnConfF.v`。它们的改动大多是 REVIEW 第 9 节(F1 的标记)作者自己的修改,没有独立复核。
- theories/Ext 小改动:`ESR.v`、`Emit.v`、`ExtSummary.v`、`Hygiene.v`、`IntersectLive.v`、`OptTermination.v`、`Orchestrator.v`、`Reconcile.v`、
  `Supervisor.v`(REVIEW 第 8 节的修改)。
- theories/Services 的其余改动:`ContribOrder.v`(除 `csort_free`)、`EventBus.v`、`Listeners.v`、`Registry.v`。`ContribGuard.v` 只看了头注释与主定理,
  没有读 1575 行的证明结构。
- keys/:`KeysOptionalConf`、`KeysOptionalCons`、`KeysOptionalSpawn`、`KeysOptionalSpawnB`、`KeysTriple`、`ScopedLexicalSim`、`ScopedLexicalPaths`
  的前提逐条核对;各 `*Live` 前提的可满足性没有构造实例(X3 与上面"Live 版本"一段)。
