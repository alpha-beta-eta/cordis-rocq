# 定理对应表

演算的各条结论在 Rocq 里的名字与文件。演算本身以 [RULES.md](RULES.md) 为准，本表是它的定理索引；博客笔记 `dsh0.rkt` 的附录 D 引用本表，不另外维护。

- 第一列是 `dsh0.rkt` 中定理的标签，笔记按它引用；同一标签占几行时，后面的行是它的反例或延伸。`thm-integrity`、`thm-policy`、`ex-policy`、`thm-policy-meet`、`ex-policy-meet` 五个标签笔记里还没有，正文在 [INTEGRITY.md](../properties/INTEGRITY.md)。
- 文件都相对 `theories/`。一行列出几个文件时，名字分布在这些文件里。
- 改名、删定理、挪文件时同步本表，再运行 `python docs/calculus/check-theorems.py`：它检查每个名字都在所列文件中有定义（`Theorem`、`Lemma`、`Definition` 等，或是 `Record` 的字段），有缺的就列出来并以非零状态退出。
- `…` 表示该行还有未列出的条目（见 RULES.md 第 6 节）。
- 下表列出的定理都不依赖公理；`EffectFun.v` 与 `Twisted.v` 中关于论文 3.1 节其余构造的几个引理用了函数外延性，正文不用（见 README "Axioms"）。

| 标签 | 结论 | Rocq | 文件 |
|---|---|---|---|
| `thm-preservation` | 保持性 | `preservation`, `wf_reachable` | `Preservation.v` |
| `cor-wf` | 有子 fiber 或绑定的 fiber 已安装（直接由良构性的这两条读出） | `wf_parent`, `wf_bind` | `Preservation.v` |
| `thm-outlive` | 提供者比依赖者活得久 | `provider_outlives` | `Ordering.v` |
| `thm-ordering` | 顺序与解析一致 | `begin_requires_deps`, `unload_waits`, … | `Ordering.v` |
| `thm-moves` | 值只被声明或提供该键的 fiber 改变 | `value_moves`, `decl_reachable` | `Ordering.v` |
| `thm-integrity` | 完整性：插件走的执行只改自己的 fiber 和自己声明的键；任意执行中改动可以归到声明该键的 fiber | `key_step`, `fiber_frame`, `integ_refl`, `integ_trans`, `integ_step`, `integrity`, `integrity_reachable`, `key_blame` | `Integrity.v` |
| `thm-policy` | 按键限定别人可用的操作：提供者不走步时，状态只沿开放的操作及其撤销移动 | `Policed`, `OpenMove`, `outsider_step`, `outsider_run`, `outsiders_keep`, `outsiders_keep_item` | `KeyPolicy.v` |
| `ex-policy` | 只许追加的键；没有策略时底表被覆盖，条目随作者卸载而消失（边界） | `base_safe`, `entry_safe`, `base_overwritten`, `entry_retracted` | `Examples/KeyPolicyEx.v` |
| `thm-policy-meet` | 用策略代替逐对的独立性检查：服务查一次、组件各自守规，得到恢复与合流；加组件不问操作对 | `InPolicy`, `RevPolicy`, `ConfPolicy`, `policy_covers`, `policy_recovery`, `policy_confluence`, `policy_static`, `policy_open_confluence`, `policy_link` | `PolicyMeet.v` |
| `ex-policy-meet` | 只许追加的键与计数；提供者专用的操作不必与自己独立，开放给依赖者则没有覆盖（边界） | `log_rev_policy`, `log_recovery`, `setbase_clash`, `bad_uncovered`, `tally_conf_policy`, `tally_confluence`, `double_clash` | `Examples/PolicyMeetEx.v` |
| `thm-glitch` | 无毛刺 | `closure_bound`, `closure_coherent`, `view_coherent`, `glitch_free`, `settled_current`, `activation_current` | `Glitch.v` |
| `thm-noreuse` | 撤回之后不再使用 | `no_use_after_withdraw`, `disposed_stays` | `NoReuse.v` |
| `thm-nesting` | 生命期嵌套 | `installed_closed`, `gone_forever`, `popped_child_gone` | `Structured.v` |
| `thm-omission` | 略去一次操作 | `omission` | `Service.v` |
| `thm-revert-list` | 撤销独立与交换对逆的复合保持 | `apply_all_respects`, `shifted_all`, `commute_all` | `Recovery.v` |
| `thm-recovery` | 恢复精确性 | `recovery`, `recovery_exact`, `recovery_from_init` | `Recovery.v` |
| `cor-runtime` | 运行期效应的撤销精确 | `effect_exact`, `effect_exact_inactive` | `Runtime.v` |
| `thm-recdep` | 依赖者对提供者不需要独立性 | `recovery_dep`, `recovery_from_init_dep`, `summary_recovery_dep` | `RecoveryDep.v` |
| `thm-recafter` | 只在操作之后要求撤销独立 | `remove_owned`, `shift_at_sinv`, `comm_at_sinv`, `hind_hra`, `recovery_after`, `recovery_from_init_after`, `recovery_exact_after`, `summary_recovery_after`, `frozen_recovery`, `listeners_recovery`, `ex_not_hind`, `ex_not_hind_dep`, `ex_recovery` | `RecoveryAfter.v` |
| `cor-nomig` | 卸载之后没有要迁移的状态 | `opsrc_reachable`, `withdraw_initial`, `withdraw_initial_reachable` | `NoMigration.v` |
| `thm-progress` | 进展 | `progress_a`, `quiet_settled_a`, `acyclic_wf`, `acyclic_rank`, `progress`, `quiet_settled`, `down_stuck` | `Progress.v` |
| `thm-waits` | 无死锁 | `waits_above`, `client_above`, `blocked_waits`, `rank_progress`, `quiet_settled_by_waits` | `Waits.v` |
| `thm-blame` | 归因链 | `inactive_missing`, `blame_chain`, `blame_chain_reachable` | `Glitch.v`, `Structured.v` |
| `thm-explain` | 不静默失败 | `explain_rank`, `no_silent_failure`, `explain_sound`, `no_silent_failure_root`, `explains_blame`, `why_b`, `b_explained` | `Explain.v`, `Examples/ExplainEx.v` |
| `thm-termination` | 终止 | `termination_wf`, `phiW_drop`, `no_infinite_run_wf`, `termination_of_wf`, `phi_drop`, `NoInfiniteRun` | `TermWF.v`, `Termination.v` |
| `thm-control` | 控制层合流（无 spawn） | `control_confluence` | `Confluence.v` |
| `thm-delete` | 删步 | `replay_remove`, `replay_remove_on` | `ServiceSeq.v` |
| `thm-control` | 控制层合流：完整提供去不掉（反例） | `control_confluence_needs_total` | `Counterexamples/ConfNoTotal.v` |
| `thm-predict` | 静态预测 | `predict_settled`, `predict_static` | `Predict.v` |
| `thm-state` | 服务状态合流（无 spawn） | `state_confluence` | `StateConf.v` |
| `thm-spawn` | 带 spawn 的合流 | `spawn_confluence` | `SpawnConf.v` |
| `thm-dynamic` | 编排与生命周期交错的合流 | `dynamic_confluence`, `static_assembly` | `Dynamic.v` |
| `cor-restart` | 重启不留痕迹 | `restart_invisible`, `back_to_old` | `Dynamic.v` |
| `thm-compose` | 服务的组合 | `sum_hyps`, `service_confluence` | `Compose.v` |
| `thm-react` | 含反应的合流 | `pinv_stepR`, `final_agreeR`, `react_agree`, `react_confluence`, `react_static` | `ReactConf.v` |
| `thm-react-two` | 静止时送达 | `survive_no_hit`, `hit_loses`, `react_survival`, `two_survive`, `two_agree` | `ReactSurv.v`, `ReactTwo.v` |
| `ex-race` | 只要求上游锥静止不够（反例） | `upstream_race`, `two_survive_U` | `Counterexamples/ReactRace.v` |
| `thm-scoped` | 带作用域的组件表（隔离） | `scoped_bounded`, `scoped_total`, `scoped_above`, `scoped_rank`, `scoped_nospawn`, `scoped_copair` | `Derived.v` |
| `cor-scoped` | 带作用域的组件表保持前提 | `scoped_ind` | `Derived.v` |
| `thm-checked` | 带检查的提供：路径长度 | `checked_bounded`, `checked_total` | `Derived.v` |
| `thm-provok` | 通过提供检查的组件 | `provok_total`, `provinv_reachable`, `checked_no_self_fail`, `summary_confluence_checked`, `summary_static_checked` | `ProvCheck.v` |
| `thm-fail-local` | 失败局部 | `fail_step_local`, `unload_local`, `retire_local` | `Structured.v` |
| `thm-reach` | 一次输入的波及范围 | `reach_L1`, `reach_changed`, `owner_frame`, `free_frame`, `reach_L2_L3`, `measure_frame`, `reach_L1_multi`, `reach_L1_unsettled`, `reach_L1_react`, `reach_react`, `reach_L2_L3_react` | `Reach.v`, `ReachState.v`, `ReachMulti.v`, `ReachReact.v`, `ReachStateR.v` |
| `thm-tight` | 紧性 | `reach_L5`, `reach_L5_dispose`, `cone_actual_in` | `ReachTight.v` |
| `thm-mono` | 插件集合上的单调与框架 | `act_mono`, `add_keeps`, `remove_only_off`, `add_frame`, `remove_frame`, `impact_exact`, `settled_frame` | `Locality.v` |
| `thm-cost` | 步数的界 | `fiber_bound`, `fiber_pre`, `cost_bound`, `reach_L3_bound` | `ReachFiber.v`, `ReachCost.v` |
| `thm-once` | 每个 fiber 至多开始一次 | `reach_L4`, `reach_L4_react`, `reach_L4_exists`, `reach_L4_reachable`, `reach_L4_tfirst`, `reach_L4_rank`, `reach_L4_lowest`, `reach_L4_patient`, `patient_exists`, `reach_L4_exists_spawn`, `reach_L4_safe`, `reach_L4_nofail`, `reach_L4_react_safe` | `ReachOnce.v`, `ReachExists.v`, `ReachRank.v`, `ReachPatient.v`, `ReachSafe.v` |
| `ex-twice` | fiber 开始两次（反例） | `two_inputs`, `twice`, `twice_rank`, `twice_unsafe`, `twice_not_patient`, `twice_rank_not_patient` | `Counterexamples/ReachTwice.v`, `Counterexamples/ReachSpawn.v`, `ReachSafe.v`, `ReachPatient.v` |
| `thm-once` | 每个 fiber 至多开始一次：“不 spawn”去不掉（反例） | `rank_spawn_twice` | `Counterexamples/ReachRankSpawn.v` |
| `thm-fail` | 失败等于缺席 | `predict_failed`, `fail_absent`, `fail_two`, `fail_dependent` | `FailAbsent.v` |
| `thm-recover` | 原因消失后自动恢复 | `root_stays`, `recover_visible`, `active_iff_visible`, `root_predict`, `root_predict_rank`, `recover_auto`, `failed_step`, `failed_stays`, `b_recovers` | `Explain.v`, `Examples/ExplainEx.v` |
| `thm-cloc` | 按闭包的保证 | `closure_agree`, `closure_binds`, `closure_agree_run`, `predict_failed_loc`, `fail_absent_loc`, `fail_two_loc`, `fail_dependent_loc`, `failok_global`, `closure_state`, `closure_stateR`, `closure_quiet` | `ClosureLoc.v`, `FailLoc.v`, `ClosureProj.v` |
| `thm-liveloc` | 按闭包的活性 | `finitely_many_U`, `local_progress`, `eventually_settled`, `eventually_settled_wf`, `settles_for_good` | `LiveLoc.v` |
| `thm-liveloc` | 按闭包的活性：秩的上界去不掉（反例） | `live_loc_needs_bound` | `Counterexamples/LiveLocBound.v` |
| `thm-recloc` | 按 fiber 的恢复 | `summary_recovery_loc`, `recovery_loc_from_init`, `recovery_loc_present` | `RecoveryLoc.v` |
| `thm-recloc` | 按 fiber 的恢复：一组 fiber | `recovery_gl`, `recovery_key_gl`, `recovery_exact_gl`, `recovery_gl_from_init` | `RecoveryGroupLoc.v` |
| `thm-open` | 开放世界的检查 | `open_confluence`, `open_static`, `link_checked`, `link_confluence`, `incremental` | `OpenWorld.v` |
| `thm-subst` | 可替换性 | `step_rel`, `run_rel`, `rel_quiet`, `rel_settled`, `rel_nofailed`, `rel_indist`, `subst_one`, `subst_midrun`, `subst_skip`, `subst_skip_back`, `subst_one_skip`, `catch_up`, `subst_skip_quiet`, `summary_live_subst`, `summary_recovery_subst`, `summary_confluence_subst`, `drun_back`, `settled_back`, `confluence_back` | `Subst.v`, `SubstSkip.v`, `SubstSummary.v`, `SubstConclude.v` |
| `ex-subst` | 可替换性的例子 | `subst_prepend`, `subst_handles`, `subst_counter`, `subst_bare`, `bare_conclusions`, `bare_instance` | `Examples/SubstOn.v`, `Examples/SubstHandle.v`, `Examples/SubstCounter.v` |
| `thm-migrate` | 迁移 | `rel_migrate`, `migrate_midrun`, `migrate_one`, `migrate_observe`, `handles_migrate` | `Migrate.v`, `Examples/MigrateHandle.v` |
| `thm-events` | 事件投递 | `hook_exact`, `reg_holder_unique`, `emit_exact`, `emit_only_active`, `emit_runs`, `emit_runs_reachable`, `bus_react_survival`, `emit_survival`, `emit_survival_quiet`, `emit_order`, `emit_fifo`, `begin_any_order`, `retired_never_runs`, `late_processing`, `emit_always_runs` | `Events.v`, `EventsSurv.v`, `EventsOrder.v`, `Examples/EmitInFlight.v` |
| `thm-safety` | 汇总：安全 | `summary_wf` | `Summary.v` |
| `thm-liveness` | 汇总：活性 | `summary_live`, `summary_settled_a` | `Summary.v` |
| `thm-sum-recovery` | 汇总：恢复 | `summary_recovery`, `summary_recovery_key` | `Summary.v` |
| `thm-sum-confluence` | 汇总：合流 | `summary_confluence`, `summary_static` | `Summary.v` |
| `thm-clean` | 汇总：卸干净 | `summary_clean0_a`, `summary_clean0` | `Summary.v` |
| `thm-summary` | 汇总 | `summary_wf`, `summary_live`, `summary_recovery`, `summary_confluence`, `summary_static` | `Summary.v` |
| `ex-registry` | 注册表 | `registry_well_behaved`, `register_revert_indep`, `register_commute`, `register_same_not_indep`, `register_lookup_indep`, `register_lookup_same_not_indep` | `Services/Registry.v` |
| `ex-bus` | 有序事件总线 | `eventbus_well_behaved`, `reg_revert_indep`, `on_not_commute`, `on_emit_not_indep` | `Services/EventBus.v` |
| `ex-tiers` | 规格的两部分互不蕴含 | `registry_revertible`, `registry_confluent`, `listeners_not_revertible`, `listeners_revertible`, `listeners_confluent`, `store_revertible`, `store_not_confluent` | `Services/Tiers.v` |
| `thm-unified` | 统一陈述 | `unified_clauses`, `unified`, `store_clauses`, `store_no_contract` | `Unified.v`, `Examples/UnifiedStore.v` |
| `thm-closure` | 带见证的效应在组合下封闭 | `witnessed_submonoid`, `pdiamond_witnessed`, `pbind_witnessed` | `EffectFun.v`, `Bridge.v` |
| `thm-denote` | 程序解释为带见证的效应 | `denote_witnessed` | `Bridge.v` |
| `thm-lone` | 单独加载与解释一致 | `lone_denote` | `Bridge.v` |
| `sec-observe` | 观察等价 | `indist_admissible`, `admissible_indist`, `wb_indist`, `bus_no_commute` | `Observe.v` |
