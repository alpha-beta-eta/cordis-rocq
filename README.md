# cordis-rocq

A Rocq formalization of *A Programming Paradigm for Spatiotemporal Composability*
(Shi, Zhang, Cui, arXiv:2608.25512v1), Chapters 3–4, redesigned around the plugin runtime Cordis and
its use in dsh (DeepSeek Harness). The aim is to verify the lifecycle properties
of dsh plugins; plugins' business logic is out of scope.

## Where to read

Start with one of the four entry points, by reader. The first three draw on one ledger of hypotheses,
[docs/LEDGER.md](docs/LEDGER.md): what each hypothesis is, who is responsible for it, how it is checked,
which properties use it, and the counterexample when it is dropped.

- [docs/PROMISES.md](docs/PROMISES.md), for users: what is promised on install, uninstall, restart, upgrade,
  name clashes and failures.
- [docs/CONTRACT.md](docs/CONTRACT.md), for plugin authors: obligations by tier, the guarantees they buy,
  the tools that check them.
- [docs/DIGEST.md](docs/DIGEST.md), for researchers: the transferable ideas, each with its theorem, the
  counterexample marking its boundary, and prior work.
- [docs/SUGGESTIONS.md](docs/SUGGESTIONS.md), for Cordis maintainers: the changes the calculus suggests, with
  the principle, the theorem and the reproduction behind each, checked against current upstream.

[docs/ROUTES.md](docs/ROUTES.md) indexes the project's routes (formalization, notes, extensions, audit, EDSL,
lint, popularization, implementation verification): what each has done, what is left, and which documents
hold the details.

### The calculus and its properties (`docs/`)

- [DESIGN.md](docs/calculus/DESIGN.md): principles, differences from the paper and from Cordis (with proposals for
  Cordis), roadmap. [RULES.md](docs/calculus/RULES.md): the calculus and its proved properties.
- [PROPERTIES.md](docs/properties/PROPERTIES.md): big properties beyond safety, liveness, recovery and confluence:
  substitutability (`Subst*.v`), glitch freedom (`Glitch*.v`), event delivery (§3, `Events*.v`) and state kept
  across reloads (§4, `Ext/Reload.v`, `Migrate.v`).
- [LOCALITY.md](docs/properties/LOCALITY.md): what one change or one bad plugin reaches: a run steps only fibers in the
  input's cone (L1–L5), guarantees per dependency-closed set (C-loc, Live-loc, Rec-loc, F), monotonicity (M0–M3).
- [REACT-CONFLUENCE.md](docs/properties/REACT-CONFLUENCE.md): confluence with run-time reactions.
- [EXTENSIONS.md](docs/extensions/EXTENSIONS.md): extensions kept apart from the core in `theories/Ext/`: optional
  dependencies, orchestrators and supervisors, intersection lifetimes, local rewind, a persistent table with
  atomic upgrade.
- Contributions instead of overwrites: [OPLIB.md](docs/extensions/OPLIB.md) (a restricted operation library that meets
  the service hypotheses by construction), [CONTRIB.md](docs/extensions/CONTRIB.md) (contribution keys),
  [LAYERS.md](docs/extensions/LAYERS.md) (overwrites as layers folded in canonical order, `theories/Services/Layer.v`).
- [DIRECT-SEMANTICS.md](docs/calculus/DIRECT-SEMANTICS.md): background, the correspondence with extensible direct
  semantics.
- The four rounds of independent review of the theorem statements against these documents, with their coqc
  checks, have been removed (they are in commit 7bf8708).

### dsh and its plugins

- [docs/audit/](docs/audit/PLUGIN-AUDIT.md): the plugin audit (all 65 local plugins against the lattice of
  premises; the earlier four-tier audit of the 26 most downloaded; how popularity was judged), per-plugin
  evidence in [docs/audit/plugins/](docs/audit/plugins/), issues for plugin authors and their replies in
  [docs/audit/issues/](docs/audit/issues/README.md), and how dsh dispatches events
  ([EMIT-AUDIT.md](docs/audit/EMIT-AUDIT.md)).
- [checker/](checker/README.md): cordis-check runs real dsh plugins on the real Cordis, enumerates lifecycle call
  sequences, and reports the shortest sequences that break a tier of the summary theorem
  ([REPORT.md](checker/REPORT.md), details in [FINDINGS.md](checker/FINDINGS.md)); also a static scan
  (`scan.mjs`), a linearizability test (`linear.mjs`) and a start-up prediction (`predict.mjs`).
- [difftest/](difftest/README.md): differential testing of the calculus against Cordis; plugins from one
  specification run on the real Cordis and on `step` extracted from `Calculus.v`. About 270 000 scripts; the
  only divergences are differences c and e, each with a three-step witness.

### Writing plugins

- [edsl/](edsl/README.md): a plugin EDSL whose plugins meet the component obligations by construction:
  [TUTORIAL.md](edsl/TUTORIAL.md), [REFERENCE.md](edsl/REFERENCE.md), the design record
  [EDSL.md](edsl/EDSL.md), persistent data and upgrade checks [PERSIST.md](edsl/PERSIST.md), and the host
  resource primitives the audited plugins need [PRIMITIVES.md](edsl/PRIMITIVES.md).

### Separate builds

- [errors/](errors/README.md): error handling in the model (failures scoped to their view, an admission queue,
  superseded loads, insert-time conflicts, deterministic external reads, failing releases).
- [keys/](keys/README.md): key hygiene: a provided service is private to the provider's subtree unless
  exported; several providers of an exported name resolve to the highest priority.
- [tla/](tla/README.md): bounded TLA+ models of the calculus and of Cordis-like implementations (two-phase
  `L-Begin` needs an epoch recheck; concurrent disposers break recovery; local rewind).

### Notes and explanations

- [docs/research/](docs/research/README.md): where the calculus meets PL techniques: seven survey reports, follow-ups, the
  close readings in `close-reading-a/` and `close-reading-bcd/`, the reading list, and the [Rust survey](docs/research/rust/README.md).
- [manager/](manager/README.md): a progressive plugin manager in Racket, thirteen layers (M0–M12) from a bare registry to Cordis.
- [popsci/](popsci/): popular articles on the ideas behind Cordis.

## Build

Rocq 9.1:

```sh
sh build.sh          # theories/
sh errors/build.sh   # errors/, after the core
sh keys/build.sh     # keys/, after the core and errors/
```

## Layout

Files of `theories/`; errors/README.md and keys/README.md list those of the separate builds.

| File | Contents |
|---|---|
| `Prelude.v` | composition, monoids |
| `Twisted.v`, `EffectFun.v`, `Independence.v` | §3.1 and §3.4.1 (map below) |
| `Service.v` | service specifications: well-behaved operations, revert-independence, commutation, omission |
| `Reversible.v` | recovery as causal consistency (Lanese–Phillips–Ulidowski): from the Loop Lemma and the Square Property, rewriting a trace by swaps of independent steps and cancellations keeps it runnable and its end ≃; on a service store, `Witnessed` is the Loop Lemma and `RevertIndep` the Square Property, and `omission` is an instance (`rews_cofinal`, `store_loop`, `store_square`, `omission_lpu`) |
| `Observe.v` | observational equivalence: indistinguishability is the coarsest admissible equivalence (§3.3.2) |
| `Services/Registry.v`, `Services/EventBus.v` | a name-keyed registry; an ordered event bus with tokens |
| `Services/RegistryConf.v`, `Services/Listeners.v` | the registry under the confluence hypotheses; listener registration up to order |
| `Services/FrozenContrib.v` | frozen reads and a contribution bag with bundled confluence hypotheses |
| `Services/Contrib.v`, `Services/ContribConf.v`, `Services/ContribOrder.v`, `Services/ContribGuard.v` | contribution keys (docs/extensions/CONTRIB.md, stages E6a–E6c, and guards): a multiset of tagged entries resolved by name, private names resolved among their own tag's entries (`resolve_perm`, `resolve_private_local`, `contrib_well_behaved`); the confluence hypotheses under `contrib_meet` and the wider `vmeet` (`contrib_hyps`, `vmeet_hyps`, `contrib_confluence`); a chain in a canonical order fixed by the host, a function of the multiset alone (`chain_perm`, `chain_confluence`, `chain_static`); guarded contributions (`gresolve_perm`, `gresolve_private_local`, `gcontrib_hyps`) |
| `Services/TokenContrib.v`, `Services/TokenRefine.v`, `Services/Layer.v` | contributions owned by token and their refinement to by-value ones; overwrites as layers: see Service coverage below |
| `Examples/LiveReadSchedules.v` | a checked startup scheduling counterexample for live contribution reads |
| `Calculus.v` | the lifecycle calculus: programs, fibers, bindings, the step function |
| `Examples/Basic.v` | computed runs |
| `Preservation.v` … `Termination.v` | well-formedness, ordering, recovery, progress, termination |
| `RecoveryLPU.v` | recovery exactness in a second form, as causal consistency: the calculus projected onto `Reversible.v`'s store instance, the real store ≃ the end of the trace with the fiber's steps erased (`erase_cofinal`, `recovery_lpu`, `shadows_agree`) |
| `TermWF.v` | termination without bounded bodies: a rank increasing along `Above` with a bound is all it takes; per fiber a lexicographic (level, program, count), per rank a list under remove-or-decrease, a lexicographic vector over ranks (`termination_wf`, `no_infinite_run_wf`, `no_infinite_run_reachable_wf`, `termination_of_wf`) |
| `Waits.v` | waiting and rank: deadlock freedom as one rule-independent lemma (`WaitsOn`, `client_above`, `waits_above`, `blocked_waits`, `rank_progress`, `quiet_settled_by_waits`) |
| `Confluence.v` | confluence of control states (no spawn) |
| `ServiceSeq.v` | replaying operations on one service: removal, permutation; the service hypotheses are asked only of the operations replayed (`_on` lemmas), the old names being the case of all operations |
| `StateInv.v`, `Episode.v` | confluence parts 1–2: the single-run invariant; ideal traces; the episode invariant without `ProvideInv` (`PInvW`), kept by every non-reaction step with no `Total` |
| `StateConf.v`, `SpawnConf.v` | confluence parts 3–4: service states without spawn; systems with spawn; neither needs `Total` (`confluence_no_total`, `state_confluence`, `spawn_confluence`, `final_agree_w`, `bind_move`) |
| `Refiber.v` | changing the components of Inactive fibers, keeping lives, parents, disposal and whatever determines the provided keys: well-formedness, items, `TInvW`, `PInvW` and `SLInv` are kept (`RFk`, `rfk_wf`, `rfk2_pinv`, `rfk_sl`); shared by the re-selection extensions |
| `Counterexamples/ConfNoTotal.v` | confluence and `Total`: without the service hypotheses control confluence fails without it (`control_confluence_needs_total`, the service result depends on the token); under the service hypotheses every layer above needs no `Total` (`StateConf.confluence_no_total` and onward) |
| `Dynamic.v` | confluence part 5: orchestration interleaved with lifecycle steps; static assembly |
| `RootLedger.v` | the root ledger for extensions that re-choose a root's component: it records a relation between the inserted input and the root's component; kept by lifecycle frames and orchestration steps, and at the end each root's label picks out a related surviving input (`Ledger`, `ledger_frame`, `final_slab`, `root_at`); shared by `Ext/OptDynamic.v` and keys' `ScopedDynamic.v` |
| `CatalogExtension.v` | exact Core prefix replay across catalog additions outside a slice closed under startup spawns and reactions; replay across a single catalog switch; a guarded slice, closed only from components that are ready, kept by every step (`gstep_preserved`); `Examples/CatalogSwitch.v` computes a switch with a continuation spawn and a reaction |
| `Runtime.v` | runtime effects: a reaction is a child fiber; disposing it is exact |
| `Compose.v` | bundled service hypotheses, the generic confluence theorem, sums of services |
| `ComposeU.v` | sums of services with the hypotheses asked only of the operations the table uses on each side (`ConfHypsP`, `sum_hyps_p`, `sum_hyps_u`) |
| `Bridge.v` | §3 to §4: §3.1 read up to ≃ and partially; programs as effect functions (⟦·⟧); key commutativity (Def 44) implies the calculus's hypotheses |
| `Examples/Composed.v` | a registry and listeners side by side |
| `Derived.v` | derived forms: isolation as a key renaming of the table; the availability check |
| `Summary.v` | the summary theorem: service specification (two tiers) and component obligations |
| `Unified.v` | one statement for all the properties, each clause under the premise its proof uses: none for safety, glitch freedom, substitution and fault isolation (whose premises on the set are in the clause); a rank for L1, L4 and Fresh; a rank with a bound for termination (`Obligations`, no bounded bodies since 12-21); `Above` well-founded for quiet-is-settled and for the clean end (nothing left once every insertion was disposed, failures allowed); the recovery tier (`RevertibleU G1`, `Covers G1`) for recovery; the confluence tier (`ConfHypsU G2`, `Covers G2`, a rank `RankInc`; no `TotalProv`, no bounded bodies, no bound on the rank) for confluence, with `G1` and `G2` chosen apart, both tiers asked only of operations some component body performs. Execution conditions (one input at a settled state; no spawn or a safe run) are in the clauses. The earlier single premise `Contract` (both tiers under one relation) is a corollary; the event bus and reload with data as instances (`unified_clauses`, `unified`, `unified_events`, `unified_reload`) |
| `Examples/UnifiedStore.v` | a table over a variable store, which meets the recovery tier only: two writers pair on one key (`Covers` is not empty), every clause but confluence holds (`store_clauses`), and the old `Contract` fails (`store_no_contract`) |
| `ProvCheck.v` | a per-component check on what programs provide (`ProvOK`): it gives `TotalProv`, and a checked program never fails by itself with `EConflict` or `EUnresolved` (`provok_total`, `checked_no_self_fail`); confluence no longer needs the check (`summary_confluence_checked` restates `summary_confluence`) |
| `RecoveryDep.v` | recovery with a narrower service obligation: a dependent's operations on a provider's provision need not be revert-independent of the provider's own (`CoPairD`, `LoadFree`, `recovery_from_init_dep`, `summary_recovery_dep`); `Recovery.v` now names the two places its invariant uses independence (`ShiftOK`, `CommOK`) |
| `RecoveryAfter.v` | recovery from the confluence tier: revert-independence asked only at states reached after the operation ran, with its failure half (`RevAfterFull` in place of `Hind`), besides well-behaved operations with state-independent inverses; nothing asked of the commutation of inverses (`recovery_after`, `recovery_from_init_after`, `summary_recovery_after`; the frozen bag and listeners as instances, `frozen_recovery`, `listeners_recovery`) |
| `RecoveryGroup.v` | recovery for a decidable group of fibers under the same hypotheses as `Recovery.v`: once no fiber of the group holds a pending operation, the store agrees up to ≃ with a shadow that skipped every operation and undo of the group; the invariant keeps the group's pending inverses as an interleaving tagged by fiber (`Tagged`, `RN_step`, `recoveryN_exact`, `recoveryN_from_init`, `summary_recovery_group`); key by key (`recoveryN_key`, `recoveryN_from_init_key`); the per-step argument is proved once for a group together with a key set (`RNL_step_at`: the group operates only inside the set, obligations only there, the two stores equal outside it), and `RN_step_at` and `RecoveryLoc.RL_step_at` are its instances |
| `RecoveryAfterGroup.v` | group recovery from the confluence tier (independence only after the operation, `RevAfterFull`, in place of `Hind`): removing fiber-wise ordered, upward-closed sets of items from the history (`remove_closed`, `recoveryN_after`, `recoveryN_from_init_after`, `summary_recovery_group_after`); per-key forms for the group and for one fiber (`recoveryN_key_after`, `recovery_key_after`) |
| `Structured.v` | structure of executions: lifetimes nest along parent and dependency edges; a failure changes no other fiber's target except through retired children; every fiber resting Inactive without failure at a settled state (with `ActiveBinds`, e.g. under `TotalProv`) has a blame chain (`installed_closed`, `gone_forever`, `fail_step_local`, `unload_local`, `retire_local`, `blame_chain`) |
| `Predict.v` | the final Active set computed from the component table, by recursion on rank (`predict_settled`, `predict_static`) |
| `Locality.v` | docs/properties/LOCALITY.md M0–M2 on the prediction: monotone in the component list, conflicts or not; adding or removing components changes predictions only in their cone (components declaring a key the cone may provide); with one provider per key, a removal's impact set is exactly the predicted-on part of the cone within the list; two settled states whose components agree outside `P` agree on activity outside `P`'s cone (`act_mono`, `act_frame`, `add_frame`, `remove_frame`, `impact_exact`, `settled_frame`) |
| `Reach.v` | docs/properties/LOCALITY.md L1: after one input (insert, dispose, restart, reset) at a settled state, along any run of lifecycle steps a fiber outside the input's reach keeps its record and its target and has no lifecycle rule; the reach is computed on the state from the component table (fibers declaring a key the reach, or a component it may spawn, may provide; children; the seed), and fibers created on the way count as reached (`reach_L1`, `reach_changed`, `outside_frozen`); the start is `SelfFree` (no component spawns itself, or parents are named before children, `Summary.ParLt`, which every reachable state meets), the premise of the whole L1–L3 family; at a reachable settled start nothing is asked of the table (`reach_L1_reachable`) |
| `ReachMulti.v` | docs/properties/LOCALITY.md L1 with orchestration inputs (insert, dispose, restart, reset) anywhere in the run and starts that need not be settled: the seed holds the fibers the inputs act on, the fibers fed by components the run may insert, and the fibers not settled at the start (`outside_frozen_multi`, `reach_L1_multi`, `reach_L1_unsettled`) |
| `ReachMR.v` | docs/properties/LOCALITY.md L1 with orchestration inputs and reactions in one run: outside the reach a fiber only gains reaction spawns, keeps its target and has no lifecycle rule enabled (`outside_frozen_mr`, `reach_L1_mr`, `reach_L1_mr_unsettled`) |
| `ReachState.v` | docs/properties/LOCALITY.md L2, L3: along the same runs, bindings owned outside the reach keep pid and owner, keys no component reachable from the reach declares keep their bindings exactly, and each outside fiber's contribution to the termination measure is frozen, so every step is paid for by the reach; only the undeclared keys need `Decl` at the start (`owner_frame`, `free_frame`, `measure_frame`, `reach_L2_L3`) |
| `ReachTight.v` | docs/properties/LOCALITY.md L5: after a restart or a disposal at a state where the actual reach is settled (elsewhere runs may be in flight; `Above` well-founded, no numeric rank), every Active fiber of the actual reach (read off bindings and parents, inside L1's reach) moves in every run that ends quiet, reactions at any fiber allowed in the run (it may grow by reaction spawn items, `Grown`, but not stay so throughout, `GRun`); insertions and resets have no such fiber (`reach_L5_idle`); the guard `held` is what pins a provider under a dependent that does not move (`reach_L5`, `reach_L5_dispose`, `cone_actual_in`) |
| `ReachOnce.v` | docs/properties/LOCALITY.md L4: after one input at a settled state, with no spawn in component bodies, every fiber name performs `L-Begin` at most once in any lifecycle run, under any schedule; failures allowed. Before the input fiber begins again nothing else can begin; after, nothing can leave (`reach_L4`). A reaction at a settled state is such an input too (`reach_L4_react`) |
| `Counterexamples/ReachTwice.v` | docs/properties/LOCALITY.md L4 with two inputs: a concrete instance meeting every hypothesis of `reach_L4` where a second input (restarting a provider's provider) arrives before the first (inserting a dependent) has settled; under one schedule the dependent begins twice, under another once, and both end quiet in the same fibers and bindings (`two_inputs`) |
| `Counterexamples/ReachTwiceLocal.v` | L4's settled start cannot be narrowed to the reach: with `Counterexamples/ReachTwice.v`'s inputs swapped, the second input's reach (only the inserted dependent) is vacuously settled and the dependent still begins twice (`twice_local`) |
| `Counterexamples/ReachSpawn.v` | docs/properties/LOCALITY.md L4 with spawn: one input at a settled state where a fiber begins twice; the inserted parent spawns a provider and fails, and another component spawns a fresh provider once the first is removed (`twice`, `spawn_hyps`); with spawn even a lowest-rank-first run can begin a fiber twice, a held parent later retiring a child it spawned (`twice_rank`) |
| `ReachPatient.v` | docs/properties/LOCALITY.md L4 with spawn: a run is patient when it takes `L-Begin` only where no other lifecycle step applies; every patient lifecycle run, from any state meeting `TInv`, begins each fiber at most once, spawn allowed (`reach_L4_patient`); a patient run to a quiet state always exists, so the existential form holds with spawn (`patient_exists`, `reach_L4_exists_spawn`, `reach_L4_reachable_spawn`); neither counterexample of `Counterexamples/ReachSpawn.v` is patient (`twice_not_patient`, `twice_rank_not_patient`); the invariant: Active and Loading fibers agree with their targets, Unloading ones have failed, and the children a busy fiber holds are idle (`PInv`, `pinv_step`) |
| `ReachSafe.v` | docs/properties/LOCALITY.md L4 with spawn for safe runs: a run is safe when a load that fails leaves the failing fiber holding no spawn item (`SafeStep`, `SafeRun`); one input at a settled state, then any safe lifecycle run under any schedule, begins each fiber at most once, spawn allowed (`reach_L4_safe`; a reaction as the input, `reach_L4_react_safe`); a run with no load failure is safe (`nofail_safe`, `reach_L4_nofail`); the run of `ReachSpawn.twice` is not safe (`twice_unsafe`); the down phase is `ReachOnce`'s, which never needed the absence of spawn (`ReachOnce.no_new`), the up phase drops `UInv`'s conditions on spawn (`UInvS`, `uinv_step`) |
| `ReachCost.v` | docs/properties/LOCALITY.md L3 with a number: for any run whose steps are all taken by fibers in a list `Z` or created during the run (`InRun`), the length is at most `Lb c0 (S Rb)`, a recursion over ranks in the counts `c0 r` of fibers of `Z` of rank `r`, with `M = 2A + 6Kb + 24` for `A` bounding their undo lists (`cost_bound`); after one input at a settled state, with `Z` covering the reach, every lifecycle run is bounded by the reach's counts per rank and a bound `Rb` on the ranks of the components of `Z` and those they may spawn, nothing else of the table (`HbZ`; `reach_L3_bound`, no `Decl` asked of the start); per rank, steps lower the inside measure, lower-rank steps raise it by at most `M` per inside fiber, and those fibers come only from lower-rank spawns (`at_rank`, `mu_le`, `phi_le`, `cnt_step`) |
| `ReachFiber.v` | docs/properties/LOCALITY.md L3 per fiber, the counterpart of the paper's Theorem 73: in any lifecycle run from a state meeting `TInv` where fiber `n` holds at most `A >= Kb` undo items, `n` takes at most `Cy * (V(n) + 2) + 2(A - Kb)` steps, `V(n)` the steps after which its target has turned and `Cy = 3Kb + 4` one load cycle (begin, `Kb` effects and the closing step, divert or leave, `2Kb` undo steps, unloaded) (`fiber_bound`); the potential counts the steps `n` may take before its next turn, a cycle charged in full at `L-Begin`: its own steps lower it, other steps raise it by at most `Cy` and only by turning its target (`psi_own`, `psi_other`, `psiL_cmp`, `psi_le`); for a fiber allocated at the start of the run, every turn happens at a step of strictly lower rank, so `n` takes at most `Cy * (L + 2) + 2(A - Kb)` steps with `L` the steps taken below its rank (`turns_lower`, `fiber_lower`); closer to the paper, every turn happens at a step of a fiber whose component may provide a key `n` depends on, or at `n`'s disposal (at most once), so `V(n) <= 1 + Σ_{m ≺ n} S(m)` and `S(n) <= Cy * (Σ_{m ≺ n} S(m) + 3) + 2(A - Kb)` (`visible_nofeed`, `turns_pre_le`, `fiber_pre`); all but `turns_lower` and `fiber_lower` ask only that no component is above itself (`Hab`), not a rank |
| `ReachRank.v` | docs/properties/LOCALITY.md L4 under rank-ordered scheduling (incremental topic D, item 2): if a fiber begins only when no lower-rank fiber can take `L-Leave` (they may still load, unload or undo), every fiber begins at most once, when no component body spawns, from any state meeting `TInvW` (old spawn items allowed) and with any inputs in flight; the providers of a beginning fiber are firm (Active, target equal to view, `begin_firm`), and firm widens to held (firm, or doomed: target `None` for good, `TD`), kept by every lifecycle step (`reach_L4_rank`, `reach_L4_lowest`, `hold_step`) |
| `Counterexamples/ReachRankSpawn.v` | `reach_L4_rank` needs component bodies without spawn, even from a start without spawn items: a rank-ordered run from `Counterexamples/ReachSpawn.v`'s first instance begins a fiber twice (`rank_spawn_twice`) |
| `ReachExists.v` | docs/properties/LOCALITY.md L4, existential form: from any reachable state, however many inputs are in flight, without spawn in component bodies, some lifecycle run reaches a quiet state with every fiber beginning at most once; the run first takes every step but `L-Begin` until none applies, then anything (`reach_L4_exists`, `reach_L4_reachable`); every run of that shape, not just one, begins each fiber at most once (`reach_L4_tfirst`) |
| `ReachReact.v` | docs/properties/LOCALITY.md §7 step 4: L1 with reactions anywhere in the run, each counted as an input whose reach is its handler's; outside the reach a fiber keeps its record up to reaction spawn items on an Active undo list, keeps its target, and has no lifecycle rule (`reach_L1_react`, `reach_react`) |
| `Counterexamples/ReactRace.v` | docs/properties/REACT-CONFLUENCE.md §10: delivering a reaction with only the target's upstream cone settled does not decide its survival; two executions from the same inputs end quiet without failure, the reaction kept in one and lost in the other (`upstream_race`); its decision procedures are reused by other examples |
| `ReachStateR.v` | docs/properties/LOCALITY.md L2, L3 with reactions anywhere in the run: bindings owned outside the reach keep pid and owner, keys no component reachable from the reach or a fired handler declares keep their bindings exactly, and an outside fiber at which no reaction fires keeps its part of the termination measure (`state_frame_react`, `measure_frame_react`, `reach_L2_L3_react`) |
| `FailAbsent.v` | docs/properties/LOCALITY.md F: at a settled state with failures, a fiber that has not failed is Active iff `predict` says so on the components that did not fail; so a failed fiber counts as absent (`fail_absent`), and two settled states with the same components differ in activity only inside the cone of what failed in either (`fail_two`, `fail_dependent`); these need a rank on the whole table and every Active fiber to provide what it declares |
| `FailLoc.v` | F on a set `U` closed under providers: a rank, complete provision and settledness asked of `U` only, failures and anything else allowed outside and on `U` (`predict_failed_loc`, `fail_absent_loc`, `fail_two_loc`, `fail_dependent_loc`; the global versions are the instance `U` = everything, `failok_global`) |
| `Examples/FailLocEx.v` | F on `U` where the global F says nothing: a component that never provides what it declares, a failed one, and one on a cycle that no rank allows; the innocent fiber agrees with a run without the failing component (`innocent_agrees`) |
| `ClosureLoc.v` | docs/properties/LOCALITY.md C-loc, activity part: for a set of components closed under providers, two states where only that set is settled, unfailed and keeps its provisions agree on its activity and on the bindings of keys only it may provide, whatever the components outside do (`closure_agree`, `closure_binds`); on reachable states the provisions follow from `TotalProv` on the set (`closure_agree_run`) |
| `LocalityBinds.v` | docs/properties/LOCALITY.md §5 leftovers: outside the cone, settled failure-free states agree on bindings of keys only outside components may provide (`settled_frame_binds`, from `closure_binds` with U the cone's complement); removing one instance of a component changes predictions only in its cone, and nowhere if another instance remains (`remove_one`, `remove_one_dup`) |
| `ClosureProj.v` | docs/properties/LOCALITY.md C-loc, service-state part: a run projected onto a set of components closed under providers, co-providers and spawning, and holding every component that may operate on its keys, is a run of that set alone, up to steps outside it that only extend the projection; two runs whose surviving roots in the set are the same sequence and whose fibers in the set end settled and unfailed agree on the set, service state included (`closure_state`), and with reactions anywhere, given the same surviving reactions on fibers in the set (`closure_stateR`); settledness follows from the runs ending quiet on the set and everything above it, given a rank there with no bound (`closure_quiet`); the two runs need not share inputs, only the sequence of surviving roots of the set |
| `RecoveryLoc.v` | docs/properties/LOCALITY.md Rec-loc: recovery for one fiber asks the service only about the keys its component may operate on: operations there well behaved, and pairs with an operation of that component covered, except those where it declares the key and the other side provides it (the `RecoveryDep.v` narrowing, merged in); outside those keys the store equals the shadow store exactly; the fiber need only have been present with its component at some point of the run, and may be gone at the end (`recovery_loc_from_init`, `recovery_loc_seen`, `recovery_loc_present`, `summary_recovery_loc`); from any well-formed start and key by key (`recovery_exact_loc`, `recovery_key_loc`); the step lemma `RL_step_at` is the one-fiber case of `RecoveryGroup.RNL_step_at` |
| `StateInvLoc.v` | the replay invariant localized to a set of keys, with independence after the operation asked only of `CoPairD` pairs: a dependent's items on a binding come after its provider's (`OrdInv`, `SInvL`, `sinvl_step`, `sinvl_reach`) |
| `RecoveryAfterLoc.v` | recovery from independence after the operation, narrowed as in `RecoveryDep.v` (`recovery_dep_after`, `recovery_from_init_dep_after`, `hra_hri`) and to the keys of one component as in `RecoveryLoc.v` (`recovery_loc_after`, `recovery_loc_from_init_after`, `recovery_loc_seen_after`) |
| `RecoveryGroupLoc.v` | recovery for a group of fibers asked only where the group reaches: a component set `cg` holds the component of every fiber of the group (`GI`, carried along the execution), a key set holds every key those components may operate on, and the service obligations of `RecoveryLoc.v` are asked of every component of `cg`; the store agrees up to ≃ with the shadow that skipped the group, and equals it outside the key set (`recovery_gl`, `recovery_key_gl`, `recovery_exact_gl`, `recovery_gl_from_init`, `along_gi`); the step lemma is `RecoveryGroup.RNL_step_at`, the supplier `RecoveryLoc`'s per-fiber lemmas for each fiber of the group (`shift_gl`, `comm_gl`) |
| `Counterexamples/RecoveryLocPair.v` | `recovery_loc_after` cannot narrow further to the pairs with an operation of that component: all of those shift, two other fibers' pair does not, and the store and the shadow differ (`loc_pairs_not_enough`) |
| `OpenWorld.v` | docs/properties/LOCALITY.md M3: the obligations of a list of components (`CheckedIn`); a list that passes and is closed under spawning has confluence and static assembly for inputs drawn from it, whatever the rest of the table (`open_confluence`, `open_static`); two lists that pass and are compatible pass together, in the shape of Cardelli's linking lemma (`link_checked`, `link_confluence`), and incremental assembly agrees with assembly from scratch (`incremental`) |
| `LiveLoc.v` | docs/properties/LOCALITY.md Live-loc: for a set closed under providers, co-providers and spawning, with `Bounded` and a rank asked of it alone, its fibers take finitely many lifecycle steps in any execution, without fairness (`finitely_many_U`); a set closed upward is settled or has a lifecycle step of its own (`local_progress`); a set closed both ways settles under fairness toward it, whatever runs outside (`eventually_settled`), and so under weak fairness per action, staying settled (`eventually_settled_wf`, `stays_settled`, `settles_for_good`) |
| `Counterexamples/LiveLocBound.v` | Live-loc cannot drop the bound on the rank inside the set: an endless spawn chain, bodies bounded and `Above` well founded, every other hypothesis of `finitely_many_U` met, takes infinitely many steps in the set (`live_loc_needs_bound`, `cprog_rank_unbounded`) |
| `TwoPhase.v` | a runtime that prepares an operation and later commits it, landing (`L-Step`) or aborting (`L-Divert`), simulates the calculus, so the summary theorem's safety, liveness and recovery tiers hold of it (`rstep_sim`, `rrun_reachable`, `rt_wf`, `rt_live`, `rt_recovery`) |
| `NoMigration.v` | when a provision is withdrawn its state is back at its initial value, for well-behaved operations with state-independent inverses (`UniformInv`), both asked only of operations some body performs, and the confluence tier's `RevAfter`; no program hypothesis: unloading leaves nothing to migrate (without these, e.g. for the variable store, it fails) (`OpSrc`, `acc_step`, `withdraw_no_items`, `withdraw_initial`) |
| `ProjEpisode.v` | the core's episode invariant and the confluence proof that uses it, with the trace invariant read on base components, so that an Inactive fiber's component may change without changing its base (`PInvB`, `pinv_stepB`, `final_agreeB`); shared by `ReactConf.v`, `ClosureProj.v` and the optional-dependency extensions |
| `HandlerTables.v` | tables that differ from a program only in their handler lists, with the children present in a state added as handlers: the same lifecycle steps, and the core invariants carry over between them (`tblR`, `RG`, `step_tbl`, `inv2_TG`, `pinvB_conv`); shared by `Ext/OptSpawn.v` and keys' `KeysOptionalSpawnB.v` |
| `ReactConf.v`, `ReactSurv.v`, `ReactActive.v`, `ReactTwo.v` | docs/properties/REACT-CONFLUENCE.md: confluence with reactions anywhere, given the same surviving roots and the same surviving reactions (Theorem A, `react_agree`, `final_agreeR`); in one execution, a reaction delivered with its upstream cone settled survives to a quiet end iff no later label hits the cone (Theorem B, `react_survival`), and with the cone only Active (`react_survival_active`); two executions whose reactions are delivered at quiet states with no failed fiber agree (`two_survive`, `two_agree`) |
| `Subst.v`, `SubstSkip.v`, `SubstSummary.v`, `SubstConclude.v`, `Migrate.v`; `Examples/SubstOn.v`, `Examples/SubstHandle.v`, `Examples/SubstCounter.v`, `Examples/MigrateHandle.v` | docs/properties/PROPERTIES.md P1 (and P4 R6 for `Migrate.v`): related catalogs run in lockstep (`step_rel`, `run_rel`, `subst_one`), also when one side takes private steps the other skips (`subst_skip`, `subst_skip_back`); which summary hypotheses carry over to a replaced row and which conclusions come back (`obligations_subst`, `summary_confluence_subst`, `settled_back_wf`, `confluence_back`); switching a row in mid-run with a data migration (`migrate_midrun`); instances on listeners, handles and counters (`subst_prepend`, `subst_handles`, `subst_counter`, `handles_migrate`) |
| `Glitch.v`, `GlitchTVC.v`, `GlitchSerial.v`, `GlitchCut.v`, `GlitchFresh.v`, `GlitchPatient.v`, `GlitchSafe.v`, `NoReuse.v` | docs/properties/PROPERTIES.md P2: in every reachable state each key in a fiber's upstream closure carries one pid, the key's current binding (P2c, `closure_bound`, `glitch_free`); each life reads a single version (P2-tvc, `tvc_reachable`); episodes serialize at their begin (P2s, `episode_serial`); each input cuts over at one point (`restart_cut`, `fresh_cut`); strict currency per schedule class (Fresh, see the map below); a withdrawn pid is never used again (`no_use_after_withdraw`) |
| `Explain.v`, `Examples/ExplainEx.v` | docs/PROMISES.md: no silent failure, every fiber not Active at a settled state has a finite reason chain ending at a root cause (`no_silent_failure`, `no_silent_failure_root`); once the cause is gone the fiber comes back (`recover_visible`, `recover_auto`); a computed instance (`why_b`, `b_recovers`) |
| `Events.v`, `EventsReg.v`, `EventsSurv.v`, `EventsOrder.v`; `Examples/EmitUnload.v`, `Examples/EmitInFlight.v`, `Examples/WriteNoRestart.v` | docs/properties/PROPERTIES.md P3: an emit is a list of reactions over the registration bus; hooks are exactly the live registrations, and an emit delivers once to each registration of an Active fiber (`hook_exact`, `emit_exact`, `emit_only_active`); an emit runs to the end when the registered handlers provide nothing (`emit_runs_reg`); survival of emitted reactions (`emit_survival`); delivery is first in, first out, processing is not (`emit_fifo`, `begin_any_order`); Cordis delivers to an unloading fiber, and an event delivered before its plugin left Active may be handled after (`cordis_delivers_unloading`, `late_processing`); data written at runtime without a restart leaves two different quiet ends (P4 R3, `write_no_restart`) |
| `Services/Tiers.v` | the two tiers on three services: registry, listeners, a variable store |
| `Ext/Optional.v`, `Ext/OptProgress.v` | extension: optional dependencies, by reduction to the core (`xstep_core`, `xstep_conservative`, `xwf_reachable`, `xquiet_settled`) |
| `Ext/OptConfluence.v`, `Ext/OptState.v` | optional dependencies: confluence without spawn, control states and service states (`xcontrol_confluence`, `xstate_confluence`) |
| `Ext/OptSpawn.v` | optional dependencies: confluence with spawn, spawned children with optional dependencies too; handlers may declare them, but as in the core confluence runs contain no `O-React` (`xspawn_confluence`) |
| `Ext/Reselect.v` | re-selection extensions (optional dependencies, keys, both): lifecycle steps terminate, by the well-founded measure of `TermWF.v`, with no bound on programs (`rtermination`); a state where no lifecycle rule applies is settled (`rquiet_settled`); two such final states with no failed fiber, of runs from one start, agree on fibers, activity, visibility and owners (`rcontrol_confluence`). Keys and keys × optional use all three |
| `Ext/OptRecovery.v`, `Ext/OptTermination.v` | optional dependencies: recovery exactness and termination, the latter an instance of `Reselect` (`xrecovery_exact`, `xrecovery_from_init`, `xtermination`, `xtermination_reachable`) |
| `Ext/SubstOptional.v` | optional dependencies: substitutability; two tables whose rows declare the same keys and whose variants are related as in `SubstSkip.v` for every presence set have extended executions that correspond both ways, presence agreeing on related states (`present_S`, `xsubst`, `xsubst_back`); a run ending quiet is matched by one ending quiet (`xsubst_quiet`, `xsubst_quiet_back`) |
| `Ext/SubstOptSub.v` | when variants read only their row's optional keys (`XLocal`), relating them on presence sets within `xopt` suffices (`xcomps_sub`); without `XLocal`: relating variants on presence sets within `xopt` (`XCompSub`) suffices for the runs from init, through normalized rows and `CatalogExtension` (`xcomps_norm`, `xsubst_sub`, `xsubst_quiet_sub`, `xsubst_back_sub`, `xsubst_quiet_back_sub`) |
| `Ext/Orchestrator.v` | extension: orchestrators as input sources; tiers 0–2 for orchestrated runs; confluence up to a permutation of the survivors (`orch_wf`, `orch_live`, `orch_recovery`, `dynamic_agree_perm`, `install_order`) |
| `Ext/Reload.v`, `Ext/Persist.v` | docs/properties/PROPERTIES.md P4: persistent data as part of the component name, every write an update, which restarts; a quiet end agrees with installing the survivors with their last data, and upgrades are checked (`update_static`, `upgrade_static`, `upgrade_valid`, `reload_recovery`); a persistent table by key, written without an inverse or a restart and carried across an atomic upgrade (`persist_static`, `upgrade_decompose`, `upgrade_atomic_noop`, `persist_recovery`) |
| `Ext/Supervisor.v` | supervisors as orchestration: resets and restarts within a budget per root; a failure-free quiet end does not depend on the number or timing of retries, and at such an end a fiber whose keys are provided by Active fibers is Active (a failed root is retried by `IReset`; `IRestart` applies to running roots only) (`srun_drun`, `sup_agree`, `sup_agree_perm`, `sup_static`, `sup_rest_for_one`; by visibility, with `Above` well-founded only, `sup_rest_for_one_vis`) |
| `Ext/Escalate.v`, `Ext/EscalateEx.v` | escalation when a budget runs out, and supervising fibers that are not roots: tiers 0–2 for supervised executions, and agreement when user inputs and give-ups leave the same survivors, under any policies and budgets (`erun_wf`, `erun_live`, `erun_recovery`, `esc_agree`, `esc_static`, `esc_same_gives`); computed instances, and with two services that do not commute the given-up roots depend on the schedule (`retries_invisible`, `child_escalates`, `gives_depend_on_schedule`) |
| `Ext/Emit.v` | orchestration from inside the calculus: an Active fiber reacts by writing inputs to a persistent record (history plus a FIFO queue); O1, O4, O5 hold by construction (syntactically; no theorem depends on them, since the user may write any input); tiers 0–2 and confluence up to a permutation carry over (`erun_drun`, `emit_wf`, `emit_live`, `emit_recovery`, `emit_agree`) |
| `Ext/Reconcile.v` | a group's keyed diff of its members, read flat: the survivors after it are the non-members followed by the new list; reconciling again writes nothing (when the new list has no duplicates and only members); once issued, the end agrees with loading from scratch; nested by a key the group provides, members stop and come back with the group (`reconcile_outcome`, `reconcile_fix`, `reconcile_complete`, `member_within_group`, `group_scope`) |
| `Ext/Nested.v` | a group's keyed diff read strictly nested: members are spawned children of the group's fiber, and may be groups, to the depth an admissibility predicate `Adm` allows (it must be stratified for the rank obligation to hold; a nested group's change is written back up its ancestors); detaching a member (it becomes a retired orphan root) and adopting a new one keep the core invariants; with group steps interleaved anywhere, quiet ends agree with loading the surviving roots' current components from scratch; the reconciled group is `G (kept ++ N)`, a permutation of the new list (`detach_inv`, `adopt_inv`, `nested_agree`, `nested_static`, `nested_complete`, `reconcile_perm`) |
| `Ext/NestedEx.v` | a concrete instance of `Ext/Nested.v` (`Kb = 2`, a group nested in a group) meeting every hypothesis; the inner group's two-step reconciliation runs by computation to a quiet state, and `nested_complete` applies (`ex_run`, `ex_complete`) |
| `Ext/Hygiene.v` | hygiene for contributions (docs/extensions/CONTRIB.md, stage E6d): the host tags every contribution and read with the component, so a component may read its own private names at startup; the service hypotheses hold, coverage follows from the program shape, and the summary theorem reads through `resolve`; the argument is proved once over any read of `RSvc` that is permutation-invariant and unmoved by other tags' contributions (`HygieneR`), and this is its instance at `resolve` (`hyg_hyps`, `hyg_revertible`, `hyg_covers`, `hyg_confluence`, `hyg_static`, `hyg_recovery`) |
| `Ext/GHygiene.v` | hygiene for guarded contributions: when a tag's private guards name private names only, its private reads are computed on its own private entries (`gresolve_private_local` in `Services/ContribGuard.v`); the hygienic read does so always and equals `gresolve` on such states; the service hypotheses, coverage and summary theorems are `Hygiene.HygieneR` at `hread`, with `gresolve` agreeing at every name (`hread_closed`, `ghyg_hyps`, `ghyg_covers`, `ghyg_confluence`, `ghyg_recovery`, `priv_needs_closed`) |
| `Ext/ESR.v` | eventually stable reconciliation in Anvil's shape: after the last input, every schedule terminates, the quiet end is settled and, when neither it nor the static assembly has a failed fiber, matches the static assembly (`esr`, `esr_unique`, `drun_lrun`) |
| `Ext/Intersect.v`, `Ext/IntersectLive.v` | extension: payload-indexed reactions; an effect lives within its parent and its providers; safety, recovery, termination, no deadlock (`effect_within`, `ieffect_exact`, `itermination`, `iquiet_settled`) |
| `Ext/OptIntersect.v` | optional dependencies together with intersection lifetimes, by composing the two constructions: every step is a core step of a derived table, `WF` holds along every execution, an effect lives within its parent and providers, and the composite is either extension where the other has nothing to do (`oistep_core`, `oiwf_reachable`, `oi_contained`, `oi_of_optional`, `oi_of_intersect`); liveness, recovery and confluence are not re-proved for it |
| `Ext/Each.v` | the EDSL's `each`: a guarded payload-indexed reaction per present instance; every execution is one of `Intersect.v`, and at a quiet state every visible instance has exactly one settled member (`ereach_ireach`, `each_once`, `each_level`) |
| `Ext/ExtOrdering.v` | who may move a value, on extended runs (`xvalue_moves`, `ivalue_moves`) |
| `Ext/Examples.v` | worked examples: an optional dependency under two schedules; an agent with an attached effect |
| `Ext/Rewind.v`, `Ext/RewindTerm.v`, `Examples/RewindEx.v` | local rewind (docs/research/incremental.md topic B): a fiber whose dependency changed undoes its items back past the earliest one touching a changed key, waits, and resumes; from a common start a quiet rewinding run and a quiet run of full reloads, neither with a failed fiber, end in the same control state with related service states (`rewind_confluence`); some run always settles (`rewind_settles`), and without orchestration every run stops (`rewind_terminates`, `rewind_converges`); a computed instance that keeps an operation (`rewind_instance`) |
| `Ext/ExtSummary.v` | the summary theorem for the three extensions: obligations bundled, four tiers each (`xsum_*`, `osum_confluence`, `isum_*`) |
| `Ext/OptDynamic.v` | optional dependencies: confluence under interleaved orchestration, also when the surviving base components are a permutation; static assembly; a rank with no bound (`xdynamic_agree`, `xdynamic_agree_perm`, `xdynamic_confluence`, `xstatic_assembly`) |
| `Counterexamples/Reluctant.v` | a counterexample: with OSGi DS's reluctant policy (reload only when an optional key goes, not when it appears) two schedules from the same inputs end quiet in different states (`reluctant_not_confluent`) |

## Metatheory map

| Property | Rocq |
|---|---|
| Well-formedness is preserved | `Preservation.v`: `preservation`, `wf_reachable` |
| Steps keep dependency order; resolution stays coherent; a binding's value moves only by fibers declaring or providing its key | `Ordering.v`: `begin_requires_deps`, `provider_outlives`, `withdraw_waits`, `unload_waits`, `parent_waits_child`, `step_coherent`, `value_moves`, `decl_reachable` |
| Recovery is exact (unloading undoes a fiber's effects) | `Recovery.v`: `recovery_exact`, `recovery_from_init` |
| Recovery for a group of fibers unloaded in any order (uninstalling all plugins leaves what the others alone produce) | `RecoveryGroup.v`: `recoveryN_exact`, `summary_recovery_group` |
| Group recovery from independence after the operation; recovery key by key | `RecoveryAfterGroup.v`: `recoveryN_from_init_after`, `summary_recovery_group_after`, `recoveryN_key_after`, `recovery_key_after`; `RecoveryGroup.v`: `recoveryN_key`, `recoveryN_from_init_key` |
| Recovery without independence from a dependent's operations towards its provider's | `RecoveryDep.v`: `loadfree_step`, `shift_ok_dep`, `comm_ok_dep`, `recovery_from_init_dep` |
| The same narrowings with independence only after the operation: `CoPairD` pairs only; keys of one component only, not narrower | `RecoveryAfterLoc.v`: `recovery_dep_after`, `recovery_from_init_dep_after`, `recovery_loc_after`; `Counterexamples/RecoveryLocPair.v`: `loc_pairs_not_enough` |
| Disposing a runtime effect is exact, whatever other fibers did | `Runtime.v`: `effect_exact`, `effect_exact_inactive` |
| Isolation keeps boundedness, complete provision and rank; independence carries over from the stronger `CoPairAny` on the base table | `Derived.v`: `scoped_bounded`, `scoped_total`, `scoped_rank`, `scoped_ind` |
| Progress (quiet states are settled) | `Progress.v`: `quiet_settled` (via `down_stuck`: where only `L-Begin` may apply, nothing is Loading, Unloading or disposed), `progress`, `progress_reachable` |
| No deadlock as an instance of one lemma: waiting climbs `Above`, and a set where everyone waits on someone higher in a well-founded order is empty | `Waits.v`: `waits_above`, `client_above`, `blocked_waits`, `rank_progress`, `quiet_settled_by_waits` |
| Eventually stable reconciliation (Anvil's ESR) with static assembly as the desired state, no fairness needed | `Ext/ESR.v`: `esr` |
| Termination of lifecycle runs | `TermWF.v`: `termination_wf`, `no_infinite_run_wf`, `no_infinite_run_reachable_wf` (the form the summary theorems use: no invariant attached); the paper's form `Acc LStepRel`, `termination_of_wf`. The numeric measure of `Termination.v` (`phi_drop`) asks bounded bodies and serves the numeric bounds |
| Termination without bounded bodies, from a bounded rank alone | `TermWF.v`: `termination_wf`, `no_infinite_run_wf`, `no_infinite_run_reachable_wf` |
| Confluence, control states, no spawn | `Confluence.v`: `control_confluence`, `exists_quiet` |
| Confluence, service states, no spawn | `StateConf.v`: `state_confluence` |
| `Total` is needed for control confluence alone; under the service hypotheses no layer above needs it | `Counterexamples/ConfNoTotal.v`: `control_confluence_needs_total`; `StateConf.v`: `confluence_no_total`, `state_confluence`; `SpawnConf.v`: `spawn_confluence`; `Dynamic.v`: `dynamic_agree`; `Summary.v`: `summary_confluence` |
| Confluence with spawn, up to renaming | `SpawnConf.v`: `spawn_confluence` (conclusion `Agree`) |
| Final states with corresponding roots agree, however reached | `SpawnConf.v`: `final_agree` (conclusion `AgreeL`) |
| Confluence under interleaved orchestration; agreement with static assembly (Thm 80) | `Dynamic.v`: `dynamic_confluence`, `dynamic_agree`, `static_assembly` |
| Conservative Core catalog extension, with a computed continuation-spawn and reaction example | `CatalogExtension.v`: `catalog_run`, `catalog_switch`, `catalog_quiet`; `Examples/CatalogSwitch.v` |
| Confluence from bundled hypotheses; sums | `Compose.v`: `service_confluence`, `sum_hyps` |
| Sums with the hypotheses only on used operations | `ComposeU.v`: `sum_hyps_u` |
| Independence asked only of operations two fibers may perform at one key (Thms 45, 47) | `Recovery.v`: `CoPair`, `Hind`; `ServiceSeq.v`: `replay_shuffle_ex`, `replay_blocks` |
| Well-behavedness, uniform inverses and token irrelevance asked only of operations some component performs | `Recovery.v`: `OpUsed`; `StateInv.v`: `pend_used`; `ClosureProj.v`: `OpU`, `usedU` |
| Operations at distinct keys are independent (Thm 45) | `Bridge.v`: `distinct_keys` |
| Key commutativity (Def 44) implies the calculus's independence hypotheses | `Bridge.v`: `paper_revert_indep`, `paper_commute`, `paper_confhyps`, `paper_hind` |
| A program denotes a witnessed effect function on the store (Def 30, up to ≃) | `Bridge.v`: `denote`, `denote_witnessed` |
| ⟦·⟧ commutes with the steps: an op or provision step is one stage of `denote`; its undo applies that stage's inverse | `Bridge.v`: `op_stage`, `op_undo`, `prov_stage`, `prov_undo` |
| A fiber loading by itself to Active reaches the store `denote` gives; its new undo items compose to `denote`'s inverse | `Bridge.v`: `lone_denote` |
| Dispatch on the ordered bus admits no equivalence under which registrations commute | `Observe.v`: `bus_no_commute` |
| Summary: specification + obligations give safety, liveness, recovery, confluence; liveness needs a rank with a bound, no bounded bodies; quiet is settled when `Above` is well-founded; confluence needs a rank but no bounded bodies, no bound on the rank and no `TotalProv`; nothing left once every insertion was disposed, from `Above` well-founded alone, failures allowed | `Summary.v`: `summary_wf`, `summary_live`, `summary_settled`, `summary_settled_r`, `summary_recovery`, `summary_confluence`, `summary_static`, `summary_clean0` |
| One statement gives every property, each clause with its own premise and execution condition: safety, liveness, recovery, confluence, reach (L1), at most one restart (L4), fault isolation (C-loc), glitch freedom (P2c, P2-tvc, P2s at episode granularity, Fresh), substitutability and migration (P1, P4); events (P3) and reload (P4) as instances | `Unified.v`: `unified_clauses`, `unified`, `unified_events`, `unified_reload`; `Examples/UnifiedStore.v` |
| `TotalProv` and no self-caused `EConflict`/`EUnresolved` follow from a syntactic check of each program | `ProvCheck.v`: `provok_total`, `provinv_reachable`, `provok_no_self_fail`, `checked_no_self_fail` |
| Lifetimes nest along parent and dependency edges; a freed name stays free | `Structured.v`: `installed_closed`, `gone_forever`, `popped_child_gone` |
| Failure is local: the failing step and the unload after it move no target but those of retired children | `Structured.v`: `fail_step_local`, `unload_local`, `retire_local` |
| Why a fiber is not running: a finite chain ending at a key nobody provides or a failed provider | `Structured.v`: `blame_chain`, `blame_chain_reachable` |
| For spawn-free tables, the final Active set of a lifecycle run is predicted from the start state's components, assuming no fiber fails | `Predict.v`: `predict_settled`, `predict_static` |
| The prediction is monotone in the components; a change moves it only inside its cone, and under unique providers exactly the cone's predicted-on part goes off on removal | `Locality.v`: `act_mono`, `act_frame_in`, `add_keeps`, `add_frame`, `remove_only_off`, `remove_frame`, `cone_off`, `impact_exact`, `settled_frame` |
| Outside the cone bindings agree too; removing one instance moves predictions only in its cone | `LocalityBinds.v`: `settled_frame_binds`, `remove_one`, `remove_one_dup` |
| One input at a settled state moves only its reach: outside it no fiber changes, retargets or steps along any lifecycle run | `Reach.v`: `reach_L1`, `reach_changed`, `outside_frozen`, `reach_step` |
| Inputs during the run and unsettled starts: the unsettled fibers and the inputs' targets seed the reach | `ReachMulti.v`: `outside_frozen_multi`, `reach_L1_multi`, `reach_L1_unsettled` |
| Inputs and reactions in one run: the reach seeds hold the inputs' targets and fibers fed by insertable components; fired handlers add seeds | `ReachMR.v`: `outside_frozen_mr`, `reach_L1_mr`, `reach_L1_mr_unsettled` |
| Outside the reach bindings keep pid and owner, undeclared keys keep their values, and the termination measure is frozen | `ReachState.v`: `owner_frame`, `free_frame`, `measure_frame`, `reach_L2_L3` |
| After one input, the length of every lifecycle run is bounded by the counts of reach fibers per rank and a bound on the ranks the reach can spawn into | `ReachCost.v`: `reach_L3_bound`, `cost_bound` |
| Per fiber, the steps a fiber takes are at most a constant times one plus the turns of its target, and, for a fiber allocated at the start of the run, its target turns only at steps of its ≺-predecessors or at its disposal | `ReachFiber.v`: `fiber_bound`, `fiber_lower`, `fiber_pre` |
| After a restart or a disposal every Active fiber of the actual reach moves before quiescence | `ReachTight.v`: `reach_L5`, `reach_L5_dispose`, `reach_L5_idle`, `cone_actual_in` |
| After one input (or one reaction), without spawn, each fiber begins at most once, under any schedule | `ReachOnce.v`: `reach_L4`, `reach_L4_react` |
| With two inputs in flight, at-most-once depends on the schedule | `Counterexamples/ReachTwice.v`: `two_inputs` |
| L4's start must be settled as a whole, not only on the reach | `Counterexamples/ReachTwiceLocal.v`: `twice_local` |
| Without spawn in component bodies, under rank-ordered scheduling at-most-once holds, from any state meeting `TInvW` and whatever inputs are in flight; also for every teardown-first run, where component bodies may spawn if no load holding a spawn item fails after the first begin | `ReachRank.v`: `reach_L4_rank`, `reach_L4_lowest`; `ReachExists.v`: `reach_L4_tfirst`; `ReachSafe.v`: `reach_L4_tfirst_safe` |
| Under rank-ordered scheduling, spawn in component bodies breaks at-most-once even from a start without spawn items | `Counterexamples/ReachRankSpawn.v`: `rank_spawn_twice` |
| With spawn, at-most-once fails already for one input: a loading parent's rollback takes away a child its dependent began against | `Counterexamples/ReachSpawn.v`: `twice`, `spawn_hyps` |
| With spawn, at-most-once holds for every patient run (`L-Begin` only where nothing else can step), and such a run to quiet always exists | `ReachPatient.v`: `reach_L4_patient`, `reach_L4_exists_spawn` |
| With spawn, at-most-once holds for one input under every schedule, when no load fails while holding a spawned child | `ReachSafe.v`: `reach_L4_safe`, `reach_L4_nofail` |
| In a patient run, spawn allowed, a fiber begins against a fresh view, and one that began in the run activates against a fresh view | `GlitchPatient.v`: `fresh_begin_patient`, `fresh_done_patient` |
| After one input, in a safe run with spawn, a fiber begins and activates only against a fresh view; without spawn every run is safe | `GlitchSafe.v`: `fresh_begin_safe`, `fresh_done_safe`; `fresh_begin`, `fresh_done` |
| Wherever every Active fiber is current, a fiber begins and activates only against a fresh view: each schedule class above only supplies that | `GlitchFresh.v`: `fresh_begin_of`, `fresh_done_of` |
| Some schedule always begins each fiber at most once: tear down, then build up | `ReachExists.v`: `reach_L4_exists`, `reach_L4_reachable` |
| Reactions during the run move only their handlers' reach; the reacting fiber stays Active with the same view | `ReachReact.v`: `reach_L1_react`, `reach_react` |
| With the reacting fiber's upstream cone only Active, the reaction's child survives to a quiet end iff the cone is up to date and nothing hits it; a stale view comes only from disposal | `ReactActive.v`: `react_survival_active`, `up_iff`, `target_active`, `disposed_loses` |
| An emission runs to the end when the handlers some registration names provide no key | `EventsReg.v`: `emit_runs_reg`, `emit_runs_reachable_of` |
| L2, L3 and L5 with reactions in the run | `ReachStateR.v`: `reach_L2_L3_react`; `ReachTight.v`: `reach_L5` |
| A failed fiber counts as absent; failures change activity only inside their cone | `FailAbsent.v`: `fail_absent`, `fail_two`, `fail_dependent`; on a provider-closed set, `FailLoc.v`: `fail_absent_loc`, `fail_two_loc`; `Examples/FailLocEx.v` |
| A set closed under providers decides its own activity and bindings | `ClosureLoc.v`: `closure_agree`, `closure_binds`, `closure_agree_run` |
| A set closed under providers, spawning and its footprint decides its own final state, service state included | `ClosureProj.v`: `closure_state`, `closure_stateR`, `closure_quiet` |
| Recovery of one fiber needs the service obligations only at the keys its component may operate on | `RecoveryLoc.v`: `recovery_loc`, `recovery_loc_seen`, `recovery_loc_present`, `summary_recovery_loc`, `recovery_exact_loc` |
| Recovery of a group of fibers needs the service obligations only at the keys the group's components may operate on | `RecoveryGroupLoc.v`: `recovery_gl_from_init`, `recovery_exact_gl`, `recovery_key_gl` |
| Obligations checked per list of components, and linking two checked lists | `OpenWorld.v`: `open_confluence`, `open_static`, `link_checked`, `link_confluence`, `incremental` |
| A closed set with obligations of its own takes finitely many steps, makes progress, and settles under fairness toward it | `LiveLoc.v`: `finitely_many_U`, `local_progress`, `eventually_settled`, `eventually_settled_wf`, `settles_for_good` |
| The bound on the rank inside the set cannot go | `Counterexamples/LiveLocBound.v`: `live_loc_needs_bound` |
| Reluctant optional references are not confluent | `Counterexamples/Reluctant.v`: `reluctant_not_confluent` |
| Causal consistency: rewriting by independent swaps and inverse cancellations keeps the end ≃ | `Reversible.v`: `rews_cofinal`, `omission_lpu` |
| A two-phase runtime (land or abort) simulates the calculus | `TwoPhase.v`: `rstep_sim`, `rt_wf`, `rt_live`, `rt_recovery` |
| Nothing to migrate at withdrawal (under well-behavedness and `UniformInv` for the operations bodies use, and `RevAfter`) | `NoMigration.v`: `withdraw_initial`, `withdraw_initial_reachable` |
| Switching a row in mid-run with a change of representation: migrate the state, then the run stays in lockstep with the unswitched one | `Migrate.v`: `rel_migrate`, `migrate_midrun`, `migrate_one`, `migrate_observe`; `Examples/MigrateHandle.v`: `handles_migrate` |
| A supervisor's retries do not change a failure-free outcome; rest_for_one along dependency edges, at the end | `Ext/Supervisor.v`: `sup_agree`, `sup_static`, `sup_rest_for_one` |
| A group's reconciliation is complete once issued, and idempotent (the new list holds only members) | `Ext/Reconcile.v`: `reconcile_complete`, `reconcile_fix` |
| The same with members as spawned children of the group, detached from the middle of its accumulator; groups nested to a stratified depth | `Ext/Nested.v`: `nested_complete`, `nested_static`; a depth-2 instance with a two-step run: `Ext/NestedEx.v`: `ex_complete` |

## Service coverage

| Service | Rocq |
|---|---|
| Registry: registrations, and lookups that cannot meet a registration of the same name, meet every confluence hypothesis | `Services/RegistryConf.v`: `registry_hyps` |
| Listener registration, up to order | `Services/Listeners.v`: `listeners_hyps`, `listeners_confluence` |
| Ordered event bus: registrations do not commute; unregister-by-callback is not an inverse | `Services/EventBus.v`: `on_not_commute`, `on_by_callback_not_witnessed` |
| Exact contribution ownership and recovery with equal contributions, plus operation-level refinement of the logical bag | `Services/TokenContrib.v`: `token_contrib_recovery`, `accepted_run_erases_to_contrib`, `live_undo_refines_yielded_logical_inverse` |
| By-value contributions recover with equal contributions too: under `contrib_meet` with any initial bags, from `ContribConf.contrib_recovery_perm`; separately, a run over `Contrib` and the same labels over `TokenContrib` stay related at every step, the shadow store included, so token recovery erases to by-value recovery (provisions start empty) | `Services/TokenRefine.v`: `contrib_meet_recovery`, `contrib_noread_recovery`, `sim_step`, `sim_run`, `contrib_meet_recovery_tok` |
| Overwrites as layers: the effective value (value layer or wrapper chain) and the conflict parties depend on the live layers alone, through confluence, static assembly and recovery; the variable store undone out of order ends at the wrong value, the layers do not; on a combine target nothing but a unique claimer keeps the base from running, and observers do not change the effective function | `Services/Layer.v`: `eff_perm`, `eff_val_agree`, `eff_val_conflict`, `layer_confluence`, `layer_static`, `layer_recovery`, `layer_vs_store`; combine targets: `comb_perm`, `comb_base_reached`, `comb_no_claim`, `comb_claim_conflict`, `comb_inert`, `comb_confluence`, `comb_static`, `comb_recovery`; ties reported as a diagnostic: `wparties`, `cparties`, `wparties_perm`, `ties_nil`; a target sees its own layers alone, so an object put that lands on several targets does to each exactly its own layer: `eff_local`, `eff_other`, `comb_local`, `comb_other`; an owner that takes external writes as the new base keeps the layers winning: `eff_val_base`, `eff_val_base_shows`; a layer may ask to sit outside another plugin's layers, and the chain built from the inside out still depends on the live layers alone, is the old chain without declarations, keeps every declaration when no cycle is broken, and keeps the layers that declare nothing in their old order, cycle or not: `cchain_perm`, `cchain_plain`, `cchain_respects`, `cchain_free` (`ContribOrder.v`: `csort_perm`, `csort_plain`, `csort_respects`, `csort_free`) |
| Registry and listeners together | `Examples/Composed.v`: `composed_confluence` |
| The two tiers are independent: registry meets both; listeners are confluent but revertible only for distinct callbacks; a variable store is revertible but meets the confluence hypotheses (`ConfHyps`) for no relation, since its inverse depends on the state | `Services/Tiers.v`: `registry_revertible`, `registry_confluent`, `listeners_not_revertible`, `listeners_revertible`, `listeners_confluent`, `store_revertible`, `store_not_confluent` |

## §3.1 and §3.4.1 map

Numbers refer to arXiv:2608.25512v1. The paper states §3.4.1 for effect iterators; the
Rocq states it for effect functions.

| Paper | Rocq |
|---|---|
| Def 1, 𝔗Γ, twisted composition | `Twisted.v`: `Twisted`, `tcomp`, `tunit`, `twisted_monoid` |
| Def 2, ∂Γ | `Twisted.v`: `Dctx` |
| Def 3, Thm 4, Thm 5 | `Twisted.v`: `track`, `track_fst`, `track_hom` |
| Def 6, Thm 7 | `Twisted.v`: `recover`, `recover_track_at` (pointwise), `recover_track` (g ∘ f = id) |
| Eq (11), soundness invariant | `Twisted.v`: `tracks`, `tracks_tcomps`, `recover_tracks`, `recover_tracks_init`, `reverts_along_global`, `sound`, `track_sound` |
| Def 8, 𝔈Γ, 𝔈*Γ, ⌜f, g⌝ | `EffectFun.v`: `Eff`, `Witnessed`, `induced`, `induced_witnessed` |
| Def 9, ⋄ | `EffectFun.v`: `diamond`, `diamond_unfold` |
| Thm 10 | `EffectFun.v`: `eff_monoid`, `induced_hom` |
| Thm 11 | `EffectFun.v`: `witnessed_submonoid`, `induced_witnessed`; up to ≃ and partially: `Bridge.v`: `pdiamond_witnessed` |
| Def 36, Lemma 38 (core): 𝔈*Γ read up to ≃, in `Maybe` | `Bridge.v`: `PWitnessed`, `pdiamond_witnessed`, `pbind_witnessed`, `pdiamonds_witnessed`; Def 8 recovered: `witnessed_total_iff`, `pdiamond_total` |
| Def 12, Thm 13 | `EffectFun.v`: `effect`, `effect_diamond`, `effect_eta`, `effect_hom` |
| Thm 14 | `EffectFun.v`: `effect_fwd_fst`, `effect_inv_fst` |
| Thm 15 | `EffectFun.v`: `effect_revert`, `effect_revert_sound`, `effect_witnessed_iff` |
| Notes' Comment (sequence of effects) | `EffectFun.v`: `diamonds`, `effect_diamonds`, `sequence_recovery` |
| Thm 16 | `EffectFun.v`: `lifo_apply_sound`, `lifo_revert` |
| Def 40, 𝔐(e) | `Independence.v`: `Generated`, `Gen`, `M`, `Gen_induced` |
| Lemma 41 | `Independence.v`: `generated_commute`, `M_diamond_gen` (notes), `M_diamond` (paper) |
| Def 42 | `Independence.v`: `Independent`, `PairwiseIndependent`, `induced_independent` |
| Thm 43, claims (1)–(2) of the proof | `Independence.v`: `omit_state`, `omit_inverse` |
| Thm 43 | `Independence.v`: `any_order_recovers` |

## Axioms

The calculus and its metatheory use no axioms (`Print Assumptions` reports them
closed under the global context). In §3.1, `Twisted.recover_track` and
`EffectFun.sequence_recovery` use functional extensionality, and so do the conservativity results of two
extensions: `Ext/Optional.v`'s `xstep_conservative` (with `xrun_conservative`) and `Ext/OptIntersect.v`'s
`oi_of_intersect` and `oi_of_optional`.
