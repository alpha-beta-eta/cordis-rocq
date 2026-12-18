# 第二轮陈述审查:无毛刺、含反应的合流、事件投递

2026-12-16,针对 `dde98c0`。范围:`theories/Glitch*.v`、`React{Conf,Surv,Two,Race}.v`、`Events{,Surv,Order}.v`、
`Examples/Emit{Unload,InFlight}.v`、`Services/EventBus.v` 自 `0847a9a` 以后的改动(只有 `68a53e7` 加的 `RegBus` 一节)。
对照 README、PROPERTIES(P2、P3)、EVENTS、REACT-CONFLUENCE、LEDGER、DIGEST、PROMISES、ROUTES。

**[已验]**:用 `coqc -Q theories Cordis` 检查过(检查文件都在
`checks/glitch/`,`Print Assumptions` 都是
"Closed under the global context");**[推断]**:只读了代码,没有机械检查。仓库没有改动。

## 总结

| 编号 | 位置 | 严重程度 | 一句话 | 建议 |
|---|---|---|---|---|
| G1 | `Emit`:`Events.emit_exact`;EVENTS.md:7、:50,PROPERTIES.md:3,README:62 | **夸大** | "每条有效登记恰好收到一次"只是对标签列表 `emit_labels` 说的;发出可能根本执行不了:可达状态下,反应者已被处置但还是 Active 时,`EmitStep` 不存在,所有登记都收不到 [已验] | `deliver` 改查 `is_active && negb disposed`,并证 `EmitStep` 存在(反应组件不提供键时);或者文档写明是对标签列表的陈述 |
| G2 | `GlitchSerial.episode_serial`;README:60,DIGEST:69,PROPERTIES.md:267–271 | **夸大** | "读到一份已提交的快照并一直保持"/opacity 只对版本(pid)成立。操作读的是此刻的存储,可以读到另一个后来失败的 fiber 未提交的写,并据此提交 [已验] | 写明"快照"指视图里的 pid;不要叫 opacity,或注明值层面不成立 |
| G3 | `GlitchCut.v` 头注释与 README:61–62,PROPERTIES.md:3、:279,ROUTES.md:312 | **夸大** | 串行次序没有构造出来:没有"输入次序""episode 看到某输入""前缀"的定义,定理只有逐个输入的切换引理。README 把"按切换点排序给出串行次序,每个 episode 看到它的前缀"当成已证结论 | README 改为"每个输入在 o 上有一个切换点";串行次序标为论证或未证,和 DIGEST:72、ROUTES:330 的口径统一 |
| G4 | `EventsOrder.emit_fifo`;EVENTS.md:3、:154,PROPERTIES.md:285,README:62 | **夸大(结论平凡)** | "投递先进先出"的定理只是计数器单调:对任意两段执行、区间里的任意数都成立,与发出无关 [已验] | 文档写明这是模型按构造给出的(投递在发出时原子地 spawn);实质性的结论是 `emit_order` 与"处理不保序" |
| G5 | `Glitch.closure_bound`、`closure_coherent`;PROPERTIES.md:221、:239,README:54–55 | 夸大(轻) | P2c 的"闭包"不起作用:闭包里每一项都是某个 fiber 视图里的一项,P2c 就是 `WF.wf_view`;"每个键一个版本"在这之后按定义成立 [已验]。说"证明对 Up 归纳,每层用 `provider_outlives`"也不对 | 文档写明 P2c 的内容是 `wf_view`(由 `held` 守卫维持),闭包与唯一性都是平凡的推论 |
| G6 | PROPERTIES.md:254;GlitchFresh.v 头注释 | 文档不一致(轻) | "多输入时 Fresh 不成立,`ReachTwice` 是反例"没有写成定理。我核实了它确实是反例 [已验] | 把 `twice_not_fresh` 补进 `ReachTwice.v` 或 `GlitchFresh.v` |
| G7 | README:233(`Unified.v` 一行) | 文档不一致(轻) | 说统一陈述含 "P2s",`Unified.GlitchP` 只收了事务粒度的 `episode_serial`,没有 `GlitchCut` | 写成 "P2s (episode granularity)" |
| — | 定理 A/B、`ReactTwo`、`ReactRace` | 无问题 | 反例只违反"静止时送达"这一条,其余前提全部满足 [已验] | — |
| — | Fresh 的定义 | 无问题 | 不平凡:`ReachTwice` 的坏调度里 D 开始时的视图不是 Fresh [已验] | 见 G6 |
| — | `EventsSurv.emit_survival_quiet` | 无问题 | "在静止状态发出时不要求上游落定"与陈述一致 | — |

最重要的是 G1:`emit_exact` 证的是标签列表的性质,没有一条定理说这串标签能走完。下面给出可达的执行:被处置但还是 Active 的反应者让整次发出卡住。G2、G3 是同一类问题:P2s 的两档都说得比定理多。

---

## G1. `emit_exact`:"恰好收到一次"只是对标签列表说的,发出本身可能走不动(夸大)

**文档原话。**
- EVENTS.md:7:"一个事件发出时,当时 Active、登记了这个事件的每个插件,每登记一次就恰好收到一次"。
- EVENTS.md:50:"`O-React` 只在 n 下面加一个 Inactive 的子 fiber……所以按快照逐个执行与一次性执行结果相同"。
- PROPERTIES.md:3:"每条有效登记恰好收到一次且只送给 Active(E2)已证"。
- README:62:"`theories/Events.v` shows each live registration of an Active fiber gets exactly one"。

**实际陈述。** `Events.emit_exact`(Events.v:647)在 `EInv γ` 下给出一张表 `L`,使 `emit_labels γ k = map OReact L`,
令牌不重,`In (t,n,i) L <-> RegBy … /\ Active γ n`。`Active` 只是 `is_active`(Events.v:604)。`deliver`(Events.v:75)
也只查 `is_active`。但 `O-React` 的规则(Calculus.v:437)还要求 `disposed f = false`,并且反应组件与现有 fiber 不冲突
(`conflict γ c = false`)。`EmitStep γ k γ'` 是 `run γ (emit_labels γ k) = Some γ'`,没有任何定理说它存在。
`emit_order`、`emit_fifo`、`emit_survival*` 都把这串反应执行成功当作前提。

**证据 [已验]。** `G3.v`:用 `Examples/EmitUnload.v` 的组件表,把那里最后的 `ORestart 2` 换成 `ODispose 2`。
`ODispose` 只置 `disposed`,生命不变(Calculus.v:328–331),所以 A(fiber 2)仍是 Active:

```
Lemma emit_stuck_disposed :
  exists γ, run_labels … (init Bus) ls2 = Some γ /\
    (exists f, fibers Bus γ 2 = Some f /\ is_active Bus (life Bus f) = true /\ disposed Bus f = true) /\
    emit_labels Nat.eq_dec γ 0 = [OReact 2 0] /\
    step … γ (OReact 2 0) = None /\
    (forall γ', ~ EmitStep Nat.eq_dec prog γ 0 γ').
```

这个状态是从 `init` 出发的可达状态。`emit_labels` 给 A 一个反应(`emit_exact` 的结论成立),可这个反应走不了,
整次发出也就没有后继状态。键上若还有别的 Active 反应者,它们同样什么都收不到。所以"不漏"在执行层面不成立,
EVENTS.md:50 的"按快照逐个执行与一次性执行结果相同"也不对:中途一个反应失败,`run_labels` 整体返回 `None`。

冲突一侧 **[推断]**:处理器组件若提供键,同一处理器的第二条登记触发的 `O-React` 会与第一个子 fiber 冲突,`EmitStep`
同样不存在。

静止状态不受影响 **[推断]**:Active 又被处置的 fiber 还能走 `L-Leave`,所以状态不静止。`emit_survival_quiet` 是从静止状态
发出的,没有这个问题。

**建议。**
1. `deliver` 改查 `is_active (life f) && negb (disposed f)`,与 `O-React` 的前提对齐(`emit_exact` 的 `Active` 一并改)。
2. 补一条 `emit_runs`:在 `EInv`、反应组件 `provs = []`(或者没有冲突)之下,`exists γ', EmitStep γ k γ'`。
   EVENTS.md:50 的论证正好就是它的证明思路。
3. 在补上之前,文档把 E2 写成"`emit_labels` 里每条有效登记恰有一个反应",别写成"每个插件收到"。

---

## G2. `episode_serial`:"已提交的快照"只对 pid 成立(夸大)

**文档原话。**
- README:60:"`theories/GlitchSerial.v` shows every life serializes at its begin: it reads a committed snapshot and keeps it"。
- DIGEST:69:"它在开始加载处串行化,读到一份已提交的快照并一直保持"。
- PROPERTIES.md:267:"opacity 要求每个事务,不论提交、中止还是仍在进行,读到的都是某个串行历史上的同一个点。这里的串行化点是这段生命的 `L-Begin`。"
- GlitchSerial.v 头注释:"The opacity counterpart"。

**实际陈述。** `episode_serial`(GlitchSerial.v:93)说:`L-Begin` 时视图等于目标、其中每个键可见;此后只要装着,视图不变,
每个 pid 仍是该键的绑定,累加器里依赖键上的操作记下的 pid 等于视图里的 pid。说的都是 **pid**。操作本身作用于此刻的
`bst b`(Calculus.v:247–262),别的 fiber 在同一个键上的操作可以穿插进来,其中包括还在加载、后来失败并撤销的 fiber。
所以按值看,事务会读到未提交的写,这正是 opacity 要排除的。

**证据 [已验]。** `G5.v`:计数器服务(操作加一并返回旧值,逆是减一)。P 提供键 0,初值 0。B 依赖它,加一以后 `PFail`。
A 依赖它,读一次,只有读到 1 才进入 Active,否则失败。调度:B 开始并加一(值 1),A 开始、读到 1、进入 Active;B 随后失败,
撤销它的写。

```
Lemma reads_uncommitted :
  tag (runN init pre) 3 = 1 /\                    (* A 插入后尚未开始 *)
  tag (runN init (pre ++ sched)) 3 = 3 /\         (* A Active *)
  tag (runN init (pre ++ sched)) 2 = 5 /\         (* B Inactive (Some _),失败 *)
  … bst (binds 0) = Some 1.                       (* 只剩 A 自己的那次加一 *)
```

A 依据一个被中止事务的写提交了。在 B 被中止的任何串行历史里,A 都会读到 0 并失败。这个服务不满足合流档的交换假设,
但 P2s 的文档明说"对服务没有任何假设"。

**建议。** README、DIGEST、PROPERTIES 2.5 写明"快照"指视图(读到哪些 provision 的哪个版本),不是存储的值。
"opacity counterpart"改成"版本层面的 opacity",并注明值层面要靠服务假设(例如同一键上的操作两两可交换),这里没有证。

---

## G3. `GlitchCut`:串行次序没有构造出来(夸大)

**文档原话。**
- README:61–62:"`theories/GlitchCut.v` that each input cuts over at a single point, … so ordering inputs by cut-over gives a serial order every episode sees a prefix of"。
- PROPERTIES.md:3:"P2s 已证……输入粒度的历史形式(每个输入在一个切换点生效)";PROPERTIES.md:279 列为已证要点的一条:"由此得到串行次序:……在某一刻开始的 episode 恰好看到在这之前切换了的输入"。
- ROUTES.md:312:"P2s 的事务粒度与输入粒度"(列在已做里)。
- 口径较准的:DIGEST:72、ROUTES.md:330("与真实串行执行比较状态的形式未证")。

**实际陈述 [已验,`About`/读陈述]。** `GlitchCut.v` 里只有四条:
- `restart_cut`:`ORestart o` 之后,每个后继状态要么 o 绑定的键 pid 都 `< t`、状态不落定、o 不能再重启,要么 o 绑定的键 pid 都 `>= t`,并且之后一直如此。
- `fresh_cut`:`OReset`/`OInsert`/`OReact` 之后,o 绑定的键 pid 都 `>= t`。对新建或重置的 fiber,这一点本来就成立(它此刻什么都没有提供),所以这里的"切换点"是空的:输入的效果要等 o 真的 provide 了才看得见。
- `restart_uniform`:同一状态里所有闭包对 o 自己的键的读,要么都旧、要么都新。
- `restart_settled`:重启之后只要经过一个落定状态,此后对 o 的读都是新的。

没有任何定义说"输入的次序""episode 看到了某个输入""前缀",也没有一条把它们拼起来的定理。"串行次序"那一段只是头注释里的
文字论证。另外:
- `restart_cut` 只管 o 自己绑定的键。被重启连带重载的下游 fiber m 什么时候切换,没有陈述。"不会只看到半个输入"在级联情形下要用
  P2c 再推一步,我认为成立,但没有写成定理 **[推断]**。
- 实时次序只对重启有(`restart_settled`);dispose 不在范围内,头注释已说明。

**建议。** README:62 删掉 "so ordering inputs … sees a prefix of",或改成 "which suggests a serial order (argued, not proved)"。
PROPERTIES 第 3 行与 ROUTES:312 写"输入粒度:每个输入在被作用的 fiber 上有一个切换点(串行次序是论证,未形式化)"。
要真正算已证,得定义 `Sees E x`(episode E 的闭包里有 x 的作用 fiber 在切换后的 pid)和输入次序,再证前缀性质。

---

## G4. `emit_fifo`:"投递先进先出"的定理是计数器单调(夸大,结论平凡)

**文档原话。** EVENTS.md:154:"先发出的事件的每个投递,名字都小于后发出的事件的每个投递(`emit_fifo`)。名字记下的就是到达的先后。"
EVENTS.md:3、PROPERTIES.md:285、README:62 都把"投递先进先出"列为结果。

**实际陈述。** `emit_fifo`(EventsOrder.v:360):`EmitStep γ1 k1 γ1'`、`run γ1' ls = Some γ2`、`EmitStep γ2 k2 γ2'`、
`next γ1 <= x < next γ1'`、`next γ2 <= y < next γ2'`,则 `x < y`。x、y 不必是投递的子 fiber,只是两个区间里的数。

**证据 [已验]。** `G4.v` 的 `fifo_any`:把两次 `EmitStep` 换成任意两段 `run_labels`,结论照样成立,证明只用到
`Dynamic.step_next`(计数器单调)。

**评价。** 在这个模型里,投递就是发出那一刻原子地 spawn 子 fiber,所以"投递先进先出"按构造成立,不是性质。
有内容的是 `emit_order`(一次发出的子 fiber 按 hook 顺序取连续名字,接在 `emit_exact` 上)和 `begin_any_order`
(处理不保序)。**建议**:EVENTS 第 8 节写明 FIFO 是模型的构造(同步分发、原子 spawn),定理只是把它记下来;
README 与 PROPERTIES 的摘要把重点放在"处理不保序"。

---

## G5. P2c:闭包不起作用,唯一性按定义成立(夸大,轻)

**文档原话。** PROPERTIES.md:221:"每个 fiber 上游闭包里的每个键都解析到唯一的、仍然绑定着的 pid。这是 FRP 意义下的 glitch freedom……可由 `provider_outlives` 对深度归纳证明"。
PROPERTIES.md:239:"证明只是对 `Up` 归纳,每层用 `provider_outlives`"。README:54–55:"Glitch freedom in the FRP sense (one version of each key across a fiber's whole upstream, in every reachable state)"。

**实际陈述。** `closure_bound` 的证明里,`up_trans` 一支只是 `exact IH`,`provider_outlives` 只用在基本情形。

**证据 [已验]。** `G2.v`:
- `up_is_some_view`:`Up γ n k p -> exists m fm, fibers γ m = Some fm /\ In (k,p) (view_of (life fm))`,一行 `induction 1; eauto`。
- `p2c_from_wf_view`:`WF γ -> Up γ n k p -> Up γ m k p' -> p = p'`,只用 `WF.wf_view` 加上 `binds` 是函数。

所以 P2c 就是:任何 fiber 视图里的每一项都是该键此刻的绑定(`wf_view`)。"闭包"和"唯一"都是它的平凡推论。
P2c 并不空:`wf_view` 是靠 `held` 守卫(撤回要等读者先卸载)维持的不变式,FRP 意义下"b 依据的 a 与我看到的 a 是同一版本"
确实由它得出。PROPERTIES 2.2 的说法("每个键只有一个绑定,所以……")也没错。但 2.3、2.5 把它写成需要对深度归纳的独立结论,
这夸大了。

**建议。** PROPERTIES 2.5 改成:"P2c 的内容是 `WF.wf_view`:视图里的每个 pid 都是当前绑定,由 `held` 守卫维持;闭包上的形式
与唯一性是它的直接推论。"删掉"每层用 `provider_outlives`"。

---

## G6. Fresh 的多输入反例没有机械化(文档不一致,轻)

**文档原话。** PROPERTIES.md:254:"多输入时不成立,`ReachTwice.v` 的调度就是反例";GlitchFresh.v 头注释同义。

**实际。** `ReachTwice.v` 只陈述 L4 的反例(`two_inputs`),没有关于 `Fresh` 的定理。

**证据 [已验]。** `G1.v`:

```
Lemma twice_not_fresh :
  target ΣT progT g2 4 = Some [(1, 3)] /\ stepT g2 (LBegin 4) <> None /\
  ~ Fresh ΣT progT g2 [(1, 3)].
```

在坏调度里,D(fiber 4)开始时视图里的 `(k1, 3)` 可见(A 还是 Active),但 A 的目标是 `None`(E 正在卸载),
所以 `target A = Some (view A)` 不成立。这同时说明 Fresh 的"当前"不平凡。在 `WF` 下,它等价于"闭包里每个拥有者都是
Active、未被处置,并且自己视图里的键都可见",也就是上游没有谁在被拆 **[推断]**。

**建议。** 把 `twice_not_fresh` 加进 `ReachTwice.v`(或 `GlitchFresh.v`),PROPERTIES 引用它。

---

## G7. README 说统一陈述含 P2s(文档不一致,轻)

README:233:"glitch freedom (P2c, P2-tvc, P2s, Fresh)"。`Unified.GlitchP`(Unified.v:137–166)收的是 `glitch_free`、
`tvc_reachable`、`episode_serial`、`fresh_begin`/`fresh_done`(含 `_safe` 版本),没有 `GlitchCut` **[已验:读陈述;
`unified_glitch` 的证明只引用这四个文件]**。**建议**:写成 "P2s at episode granularity"。

---

## 逐条核对过、没有问题的

**无毛刺**
- `Glitch.settled_current`(P2b)、`activation_current`(P2a)、`inactive_missing`、`view_coherent`、`glitch_free`(陈述本身,问题只在文档,见 G5)。
- `GlitchTVC.tvc_step`、`tvc_reachable`、`single_version`、`tvc_bound`:不变式几乎按构造成立(`load_step` 经视图解析依赖键),文档也这么说("更弱也更通用")。
- `GlitchFresh.fresh_of`、`fresh_begin`、`fresh_done`;`GlitchPatient.fresh_begin_patient`、`fresh_done_patient`("开始过"的前提在文档里写明);`GlitchSafe.fresh_begin_safe`、`fresh_done_safe`、`fresh_begin_react_safe`、`fresh_done_react_safe`、`fresh_begin_nofail`、`fresh_done_nofail`。前提(`TInv`、`settled`、单输入、`Lifecycle`、`SafeRun`/无 spawn)可以满足,Fresh 的定义不平凡(G6 的 `twice_not_fresh`)。
- `GlitchSerial.view_const`、`episode_serial` 的 pid 层面(问题只在文档,见 G2)。
- `GlitchCut.restart_cut`、`fresh_cut`、`restart_uniform`、`restart_settled` 的陈述与 PROPERTIES 2.5 的逐条描述一致(问题在"串行次序",见 G3)。

**含反应的合流**
- `ReactConf.react_agree`(定理 A)、`react_confluence`、`react_static`(A1):前提 `scomps` 相等、两端静止且 `NoFailed`、`RxMatch` 与 REACT-CONFLUENCE 第 7 节的表一致;草案里的"反应组件不提供键"确实不需要,第 7 节第 2 条已说明。
- `ReactSurv.survive_no_hit`、`hit_loses`、`react_survival`(定理 B 的单次执行形式):`Cone` 在 `γ1` 中读取,`Hit` 按名字定义,名字不重用,所以良定义;← 方向不要求静止,与文档一致。
- `ReactTwo.two_survive`、`two_agree`:`QRun` 要求每次送达时静止且 `NoFailed`;`two_survive` 不要求终态 `NoFailed`,REACT-CONFLUENCE 第 9 节的表也没写,一致。
- `ReactRace.upstream_race` 与定理 B 的对应 **[已验]**:`URun` 与 `QRun` 只差送达条件(`UpS` 换掉 `quiet`,`NoFailed` 与 `CN` 相同);`two_survive_U` 实例化了 `two_survive` 的全部前提(服务没有操作,服务前提空真,组件前提 `hypU_*` 都已证);`G6.v` 的 `race_not_quiet` 核实两次送达时状态都不静止(闲着的 spawner 还能 `L-Begin`),也就是只破坏了这一条。两端静止且无失败,子 fiber 5 一边在、一边不在。

**事件投递**
- `Events.hook_exact`、`reg_holder_unique`(唯一的组件前提是 provide 出空表,与 EVENTS 第 8 节一致);`emit_only_active`(按 `is_active` 的意义成立,见 G1)。
- `EventsSurv.bus_not_token_irrelevant`、`EventBus.regbus_well_behaved`、`regbus_inv_uniform`、`regbus_revert_indep`、`regbus_shifted`、`regbus_token_relevant`、`regbus_not_commute`(`68a53e7` 的全部改动)。"定理 A 用不上"指它的前提不成立;"两次执行终态真的不同"没有写成定理,但 hook 顺序取决于登记顺序,这一点很显然 **[推断]**。
- `EventsSurv.emit_survival`、`emit_survival_quiet`:"在静止状态发出时不要求上游落定"与陈述一致,只多了活性的义务(`rank`、`Rb`、`Hrank`、`Hbnd`),`About` 已核对;发出那串反应能走完是前提(参见 G1)。
- `EventsOrder.reacts_run`、`emit_order`、`begin_any_order`("处理不保序":两个 Inactive 且有目标的 fiber 可以按任意顺序开始)、`no_child_uninstalled`、`unloaded_no_child`、`retired_never_runs`、`owner_down_no_begin`。
- `Examples/EmitUnload.cordis_delivers_unloading`、`Examples/EmitInFlight.late_processing`:都是从 `init` 出发、逐步 `vm_compute` 核对的可达执行;`emit_targets_c` 只是 Cordis 规则下的投递对象列表,不在演算里执行,EVENTS 4.1 节已说明。

## 检查文件

| 文件 | 内容 |
|---|---|
| `checks/glitch/G0.v` | `ReachTwice` 的 `g2` 上的 `target`、`binds` 计算 |
| `checks/glitch/G1.v` | `twice_not_fresh`(G6) |
| `checks/glitch/G2.v` | `up_is_some_view`、`p2c_from_wf_view`(G5) |
| `checks/glitch/G3.v` | `emit_stuck_disposed`(G1) |
| `checks/glitch/G4.v` | `About` 各主定理;`fifo_any`(G4) |
| `checks/glitch/G5.v` | `reads_uncommitted`(G2) |
| `checks/glitch/G6.v` | `race_not_quiet`;`Check two_survive_U`;`Print Assumptions upstream_race` |
