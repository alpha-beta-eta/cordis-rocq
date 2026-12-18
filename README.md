# cordis-rocq

A Rocq formalization of *A Programming Paradigm for Spatiotemporal Composability*
(Shi, Zhang, Cui, arXiv:2608.25512v1), Chapters 3–4, redesigned around the plugin runtime Cordis and
its use in dsh (DeepSeek Harness). The aim is to verify the lifecycle properties
of dsh plugins; plugins' business logic is out of scope.

- Three entry points to the results, one per reader, over one shared ledger of hypotheses
  ([docs/LEDGER.md](docs/LEDGER.md): each hypothesis, who owns it, how it is checked, which properties use it,
  the counterexample when it is dropped): [docs/PROMISES.md](docs/PROMISES.md) for users (what is promised
  on install, uninstall, restart, upgrade, name clashes and failures), [docs/CONTRACT.md](docs/CONTRACT.md)
  for plugin authors (obligations by tier, the guarantees they buy, the tools that check them), and
  [docs/DIGEST.md](docs/DIGEST.md) for researchers (the transferable ideas, each with its theorem, the
  counterexample marking its boundary, and prior work).
- [docs/ROUTES.md](docs/ROUTES.md): the project's routes (formalization, notes, extensions, audit, EDSL,
  lint, popularization, implementation verification), what each has done and what is left.
- [docs/DESIGN.md](docs/DESIGN.md): principles, differences from the paper and
  from Cordis (with proposals for Cordis), roadmap.
- [docs/RULES.md](docs/RULES.md): the calculus and its proved properties.
- [docs/EMIT-AUDIT.md](docs/EMIT-AUDIT.md): how dsh dispatches events, checked
  against the confluence theorem's assumptions.
- [docs/PLUGIN-AUDIT.md](docs/PLUGIN-AUDIT.md): the 26 most downloaded third-party
  dsh plugins, graded against the four guarantee tiers of the summary theorem, and what
  the model lacks, and re-graded under the three formalized extensions; per-plugin evidence in
  [docs/plugin-audit/](docs/plugin-audit/).
- [docs/PLUGIN-AUDIT2.md](docs/PLUGIN-AUDIT2.md): all 65 locally downloaded plugins re-audited
  against the lattice of premises (liveness and recovery need neither the other's premises);
  per-plugin evidence in [docs/plugin-audit2/](docs/plugin-audit2/).
- [docs/PRIMITIVES.md](docs/PRIMITIVES.md): the external resources the audited plugins touch, split
  into those whose inverse is a contribution (candidate host primitives for the EDSL's `resource`) and
  those whose inverse overwrites state (left to host interface changes).
- [docs/LAYERS.md](docs/LAYERS.md): design for overwrites as layers: each target has one owner,
  plugins contribute layers (a value or a function wrapper), and the effective value is a fold over
  the canonically ordered layers, so it depends on the set of live layers alone. Stage L1 (the
  effective values and their corollaries) is formalized in `theories/Services/Layer.v`; so is stage L5,
  combine targets on which the owner, not the layer, controls the call (layers take one of five roles
  and only a unique claimer can keep the base from running).
- [docs/REVIEW.md](docs/REVIEW.md): an independent reading of the theorem statements against these docs (2026-12-02): what each theorem says, where hypotheses make it weaker than claimed, and proposed fixes. [docs/REVIEW2.md](docs/REVIEW2.md): the second round (2026-12-16), over everything added since: no headline theorem is vacuous, one example is (S1); the rest are statements weaker than their docs, bundled premises, and trivial conclusions, with the coqc checks in [docs/review2/](docs/review2/). [docs/REVIEW3.md](docs/REVIEW3.md): the third round (2026-12-18), over the 12-17 additions, also asking whether each conclusion can be strengthened: nothing vacuous; one open question already has a (negative) answer (B1), and several premises turn out removable, with proofs in [docs/review3/](docs/review3/).
- [docs/LOCALITY.md](docs/LOCALITY.md): a gap shared by the paper and the first version of this formalization: no
  theorem bounded what one change or one bad plugin reaches. Confluence compares end states only, so a schedule that
  restarts everything satisfies it; the summary theorem's hypotheses are global. Now proved (state 2026-12-16): a run
  steps only fibers in the input's cone (L1–L3, with numeric bounds), each fiber begins at most once under stated
  schedules (L4), the actual cone is tight (L5), guarantees per dependency-closed set (C-loc, Live-loc, Rec-loc, F),
  failure as absence, monotonicity (M0–M3).
- [docs/PROPERTIES.md](docs/PROPERTIES.md): big properties missing besides safety, liveness, recovery and
  confluence and besides locality: substitutability of equivalent plugins, glitch freedom, event delivery,
  state kept across reloads; plus two corollaries of existing theorems. A first version of substitutability is
  formalized in `theories/Subst.v`: two catalogs related row by row, with bodies of one shape whose operations no
  observer tells apart, run every execution in lockstep, also when the row is swapped mid-run. Relations are
  indexed by key, so a plugin's private key may hold a different representation on each side
  (`theories/Examples/SubstHandle.v`). `theories/SubstSkip.v` lets one side take extra operations on keys it
  owns privately, an extra pure read just before an operation on the same key, or a private key it alone provides:
  executions correspond in both directions up to a renaming of names, a star-diagram simulation.
  `theories/SubstSummary.v` carries the summary theorem's hypotheses to the catalog with the row replaced, leaving
  the new row a few checks of its own (its bound, its solo provides, the operation pairs it adds).
  `theories/SubstConclude.v` carries two conclusions back instead, with no check on the new row: a quiet state is
  settled, and two quiet executions from the same inputs agree on the shared keys.
  `theories/Ext/SubstOptional.v` gives the two-way correspondence for tables with optional dependencies:
  which optional keys are present agrees on related states, and runs ending quiet match runs ending quiet. Glitch freedom
  in the FRP sense (one version of each key across a fiber's whole upstream, in every reachable state), and
  currency at activation and once settled, are in `theories/Glitch.v`; `theories/GlitchTVC.v` adds that every
  life, aborted ones included, reads a single version of each key it depends on, and `theories/GlitchFresh.v`
  that after one input a fiber begins and activates only against an upstream that is current (with spawn and any inputs in flight, for patient
  schedules, in `theories/GlitchPatient.v`; with spawn and one input, for safe runs, in `theories/GlitchSafe.v`); `theories/GlitchSerial.v`
  shows every life serializes at its begin: it reads a committed snapshot of versions (which provision of each key, not the stored values, which another life may still change and roll back) and keeps it, none withdrawn, while installed;
  `theories/GlitchCut.v` that each input cuts over at a single point, before which every read of the fiber it acts on is old
  and after which every read is new (a serial order of inputs that every episode sees a prefix of is argued from these, not proved). Event delivery ([docs/EVENTS.md](docs/EVENTS.md)) models an emit as a list of reactions: `theories/Events.v` shows each live registration of an Active fiber not being disposed gets exactly one, and that the emit runs to the end when every registration names a handler of its component and handlers provide nothing (`emit_runs_reachable`), and `theories/EventsSurv.v` that the reaction-survival theorem holds for the bus (with no upstream premise when the emit starts at a quiet state) while the reaction-confluence theorem does not apply, since tokens and hook order are observable; `theories/EventsOrder.v` that handlers may start in any order, while deliveries are named in hook order and first in, first out (by construction, since delivery spawns the handler child at once), and that an in-flight event is dropped when its reactor retires the handler, though `theories/Examples/EmitInFlight.v` shows it can still be handled before that, while a dependent holds the unloading reactor. Reload ([docs/RELOAD.md](docs/RELOAD.md)) folds a plugin's persistent data into its component name: `theories/Ext/Reload.v` shows that updates and upgrades, interleaved in any way, end where a cold start of the survivors with their last data ends, that a rejected upgrade leaves the old version running (it is dropped before it is applied), and `theories/Examples/WriteNoRestart.v` that data written without a restart leaves an end that depends on when restarts happened, and `theories/Migrate.v` that a key whose representation changes can be switched in mid-run once the state on it is migrated (the stored state, the continuations of episodes in flight, the inverses held for undo): the run then stays in lockstep with the one that never switched (`theories/Examples/MigrateHandle.v`). The rest is design.
- [docs/EXTENSIONS.md](docs/EXTENSIONS.md): extensions kept apart from the core (`theories/Ext/`,
  which the core never imports): optional dependencies (formalized: rules, correspondence with the
  core, safety, no deadlock, recovery, termination, confluence with spawn and under orchestration), orchestrator obligations (with supervisors as a kind of orchestrator, and their escalation, `Ext/Escalate.v`), intersection lifetimes, local rewind (`Ext/Rewind.v`: a fiber undoes, in stack order, down to its earliest operation on a changed key, keeps what lies below, and ends where a full reload ends) and a persistent table by key with an atomic upgrade (`Ext/Persist.v`) (all formalized). Recovery exactness also has a version that asks revert-independence only after the operation (`theories/RecoveryAfter.v`) and a reading as causal consistency (`theories/RecoveryLPU.v`: the real state matches the endpoint of the trace with the fiber's steps erased; linking that endpoint to the shadow store still uses `recovery_from_init`).
- [checker/](checker/): cordis-check, which runs real dsh plugins on the real Cordis, enumerates
  lifecycle call sequences, and reports the shortest sequences that break a tier of the summary
  theorem; first-round report on the 26 audited plugins in [checker/REPORT.md](checker/REPORT.md),
  per-plugin details in [checker/FINDINGS.md](checker/FINDINGS.md). It also holds a static scan of the plugins for
  uninjected reads and name collisions (`scan.mjs`, agreeing with the audit on 24 of 26 plugins) a linearizability
  test for service operations with awaits (`linear.mjs`), and a prediction, before start-up, of which plugins will
  stay pending and why (`predict.mjs`, checked against a real Cordis run).
- [tla/](tla/): a bounded TLA+ model of the calculus and of Cordis-like implementations, checked with TLC: a
  two-phase `L-Begin` refines the calculus only with an epoch recheck at commit (without it, the stale-view TOCTOU of
  DESIGN D6), and concurrent disposers break recovery once a fiber's undo items do not commute (difference e). A
  local-rollback variant (`Rewind.tla`) stays safe and reaches the same final state as a full reload, provided a
  rewinding fiber may always fall back to a full unload.
- [iris/](iris/): the unloading guard implemented in HeapLang (reference count, CAS, explicit free) and proved safe in
  Iris: a client reference keeps the state allocated, and a client running in parallel with the withdrawing owner never
  gets stuck (`client_and_owner_safe`). Own build; the core does not depend on Iris.
- [difftest/](difftest/): differential testing of the calculus against Cordis. Plugins generated from
  one specification run on the real Cordis (dsh's vendored copy and upstream); every lifecycle event is
  replayed on `step` extracted from `Calculus.v`, and the states are compared. About 270 000 orchestration
  scripts; the only divergences are differences c (insert-time conflicts) and e (concurrent disposers),
  each with a three-step witness. A first step toward the refinement of DESIGN D6.
- [keys/](keys/): hygiene for keys, kept apart from the core (own build, `keys/build.sh`): a provided
  service is private to the provider's subtree, scoped by instance, unless exported; an exported name
  with several providers resolves to the unique highest priority, so a conflict is a value, not a
  failure (done, with functional extensionality as the only axiom, used by conservativity and by the
  equality of the composed tables (`ka_tables`, `ka_stable`):
  reduction to the core, safety where insertion, spawn and reaction never
  conflict, termination with rebinding, progress, confluence without and with spawn and under
  interleaved orchestration with static assembly, and conservativity: with every name exported,
  no private dependency and `kSub`, the extension and the core on the base table make the same moves, except
  where the core reports a conflict, an instance id is reused, or a fiber with a stale selection
  steps inertially). Ranks are by name, and a service exported inside a tree cannot be used by that
  tree's own fibers ([keys/DESIGN.md](keys/DESIGN.md) 2.5).
- [errors/](errors/): error handling brought into the model, kept apart from the formalization above
  (own build, `errors/build.sh`): failures scoped to their view (done: safety, progress, termination under a new measure, and confluence that includes failed fibers, with spawn under a static obligation that makes spawns never conflict, and under interleaved orchestration with static assembly, under a new obligation that operations which may meet do not reject each other), an admission queue for conflicts with retired fibers (done), a superseded load does not fail (done: a refinement of the core,
  so safety, progress and termination carry over), insert-time conflicts (the cordiverse/cordis#358
  counterexample, computed), deterministic external reads (done: a core instance) and failing resource releases (done: nothing leaks silently); and which failures
  confluence can include.
- [layers/](layers/): the calculus presented in seven Racket layers (services, lifecycle,
  dependencies, confluence, spawn, reactions, orchestration), each a self-contained file that
  adds one concept, with runnable checks of what the layer earns and diffs between layers.
- [manager/](manager/): plan for a progressive plugin manager in Racket, thirteen layers from a
  bare registry to Cordis itself, each a working manager with one more user-visible feature.
- [docs/OPLIB.md](docs/OPLIB.md): the contribution model, a restricted operation library
  (read a frozen part, put a contribution) that meets the service hypotheses by construction.

Build (Rocq 9.1):

```sh
sh build.sh
```

## Layout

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
| `Examples/LiveReadSchedules.v` | a checked startup scheduling counterexample for live contribution reads |
| `Calculus.v` | the lifecycle calculus: programs, fibers, bindings, the step function |
| `Examples/Basic.v` | computed runs |
| `Preservation.v` … `Termination.v` | well-formedness, ordering, recovery, progress, termination |
| `Waits.v` | waiting and rank: deadlock freedom as one rule-independent lemma (`WaitsOn`, `client_above`, `waits_above`, `blocked_waits`, `rank_progress`, `quiet_settled_by_waits`) |
| `Confluence.v` | confluence of control states (no spawn) |
| `ServiceSeq.v` | replaying operations on one service: removal, permutation; the service hypotheses are asked only of the operations replayed (`_on` lemmas), the old names being the case of all operations |
| `StateInv.v`, `Episode.v` | confluence parts 1–2: the single-run invariant; ideal traces |
| `StateConf.v`, `SpawnConf.v` | confluence parts 3–4: service states without spawn; systems with spawn |
| `Dynamic.v` | confluence part 5: orchestration interleaved with lifecycle steps; static assembly |
| `CatalogExtension.v` | exact Core prefix replay across catalog additions outside a slice closed under startup spawns and reactions; replay across a single catalog switch; a guarded slice, closed only from components that are ready, kept by every step (`gstep_preserved`) |
| `Runtime.v` | runtime effects: a reaction is a child fiber; disposing it is exact |
| `Compose.v` | bundled service hypotheses, the generic confluence theorem, sums of services |
| `Bridge.v` | §3 to §4: §3.1 read up to ≃ and partially; programs as effect functions (⟦·⟧); key commutativity (Def 44) implies the calculus's hypotheses |
| `Examples/Composed.v` | a registry and listeners side by side |
| `Derived.v` | derived forms: isolation as a key renaming of the table; the availability check |
| `Summary.v` | the summary theorem: service specification (two tiers) and component obligations |
| `Unified.v` | one statement for all the properties, each clause under the premise its proof uses: none for safety, glitch freedom, substitution and fault isolation (whose premises on the set are in the clause); bounded bodies and a rank for L1, L4 and Fresh; the obligations for liveness; a rank with a bound for the clean end (nothing left once every insertion was disposed, failures allowed); the recovery tier (`Revertible G1`, `Covers G1`) for recovery; the confluence tier (`ConfHyps G2`, `Covers G2`, obligations, `TotalProv`) for confluence, with `G1` and `G2` chosen apart. Execution conditions (one input at a settled state; no spawn or a safe run) are in the clauses. The earlier single premise `Contract` (both tiers under one relation) is a corollary; the event bus and reload with data as instances (`unified_clauses`, `unified`, `unified_events`, `unified_reload`) |
| `Examples/UnifiedStore.v` | a table over a variable store, which meets the recovery tier only: two writers pair on one key (`Covers` is not empty), every clause but confluence holds (`store_clauses`), and the old `Contract` fails (`store_no_contract`) |
| `ProvCheck.v` | a per-component check on what programs provide (`ProvOK`): it gives `TotalProv`, and a checked program never fails by itself with `EConflict` or `EUnresolved` (`provok_total`, `checked_no_self_fail`, `summary_confluence_checked`) |
| `RecoveryDep.v` | recovery with a narrower service obligation: a dependent's operations on a provider's provision need not be revert-independent of the provider's own (`CoPairD`, `LoadFree`, `recovery_from_init_dep`, `summary_recovery_dep`); `Recovery.v` now names the two places its invariant uses independence (`ShiftOK`, `CommOK`) |
| `RecoveryGroup.v` | recovery for a decidable group of fibers under the same hypotheses as `Recovery.v`: once no fiber of the group holds a pending operation, the store agrees up to ≃ with a shadow that skipped every operation and undo of the group; the invariant keeps the group's pending inverses as an interleaving tagged by fiber (`Tagged`, `RN_step`, `recoveryN_exact`, `recoveryN_from_init`, `summary_recovery_group`) |
| `Structured.v` | structure of executions: lifetimes nest along parent and dependency edges; a failure changes no other fiber's target except through retired children; every fiber resting Inactive without failure at a settled state (with `ActiveBinds`, e.g. under `TotalProv`) has a blame chain (`installed_closed`, `gone_forever`, `fail_step_local`, `unload_local`, `retire_local`, `blame_chain`) |
| `Predict.v` | the final Active set computed from the component table, by recursion on rank (`predict_settled`, `predict_static`) |
| `Locality.v` | docs/LOCALITY.md M0–M2 on the prediction: monotone in the component list, conflicts or not; adding or removing components changes predictions only in their cone (components declaring a key the cone may provide); with one provider per key, a removal's impact set is exactly the predicted-on part of the cone within the list; two settled states whose components agree outside `P` agree on activity outside `P`'s cone (`act_mono`, `act_frame`, `add_frame`, `remove_frame`, `impact_exact`, `settled_frame`) |
| `Reach.v` | docs/LOCALITY.md L1: after one input (insert, dispose, restart, reset) at a settled state, along any run of lifecycle steps a fiber outside the input's reach keeps its record and its target and has no lifecycle rule; the reach is computed on the state from the component table (fibers declaring a key the reach, or a component it may spawn, may provide; children; the seed), and fibers created on the way count as reached (`reach_L1`, `reach_changed`, `outside_frozen`) |
| `ReachMulti.v` | docs/LOCALITY.md L1 with orchestration inputs (insert, dispose, restart, reset) anywhere in the run and starts that need not be settled: the seed holds the fibers the inputs act on, the fibers fed by components the run may insert, and the fibers not settled at the start (`outside_frozen_multi`, `reach_L1_multi`, `reach_L1_unsettled`) |
| `ReachMR.v` | docs/LOCALITY.md L1 with orchestration inputs and reactions in one run: outside the reach a fiber only gains reaction spawns, keeps its target and has no lifecycle rule enabled (`outside_frozen_mr`, `reach_L1_mr`, `reach_L1_mr_unsettled`) |
| `ReachState.v` | docs/LOCALITY.md L2, L3: along the same runs, bindings owned outside the reach keep pid and owner, keys no component reachable from the reach declares keep their bindings exactly, and each outside fiber's contribution to the termination measure is frozen, so every step is paid for by the reach (`state_frame`, `measure_frame`, `reach_L2_L3`) |
| `ReachTight.v` | docs/LOCALITY.md L5: after a restart at a settled state, every Active fiber of the actual reach (read off bindings and parents, inside L1's reach) moves in every lifecycle run that ends quiet; the guard `held` is what pins a provider under a dependent that does not move (`reach_L5`, `cone_actual_in`) |
| `ReachOnce.v` | docs/LOCALITY.md L4: after one input at a settled state, with no spawn in component bodies, every fiber name performs `L-Begin` at most once in any lifecycle run, under any schedule; failures allowed. Before the input fiber begins again nothing else can begin; after, nothing can leave (`reach_L4`). A reaction at a settled state is such an input too (`reach_L4_react`) |
| `ReachTwice.v` | docs/LOCALITY.md L4 with two inputs: a concrete instance meeting every hypothesis of `reach_L4` where a second input (restarting a provider's provider) arrives before the first (inserting a dependent) has settled; under one schedule the dependent begins twice, under another once, and both end quiet in the same fibers and bindings (`two_inputs`) |
| `ReachSpawn.v` | docs/LOCALITY.md L4 with spawn: one input at a settled state where a fiber begins twice; the inserted parent spawns a provider and fails, and another component spawns a fresh provider once the first is removed (`twice`, `spawn_hyps`); with spawn even a lowest-rank-first run can begin a fiber twice, a held parent later retiring a child it spawned (`twice_rank`) |
| `ReachPatient.v` | docs/LOCALITY.md L4 with spawn: a run is patient when it takes `L-Begin` only where no other lifecycle step applies; every patient lifecycle run, from any state meeting `TInv`, begins each fiber at most once, spawn allowed (`reach_L4_patient`); a patient run to a quiet state always exists, so the existential form holds with spawn (`patient_exists`, `reach_L4_exists_spawn`, `reach_L4_reachable_spawn`); neither counterexample of `ReachSpawn.v` is patient (`twice_not_patient`, `twice_rank_not_patient`); the invariant: Active and Loading fibers agree with their targets, Unloading ones have failed, and the children a busy fiber holds are idle (`PInv`, `pinv_step`) |
| `ReachSafe.v` | docs/LOCALITY.md L4 with spawn for safe runs: a run is safe when a load that fails leaves the failing fiber holding no spawn item (`SafeStep`, `SafeRun`); one input at a settled state, then any safe lifecycle run under any schedule, begins each fiber at most once, spawn allowed (`reach_L4_safe`; a reaction as the input, `reach_L4_react_safe`); a run with no load failure is safe (`nofail_safe`, `reach_L4_nofail`); the run of `ReachSpawn.twice` is not safe (`twice_unsafe`); the down phase is `ReachOnce`'s, which never needed the absence of spawn (`ReachOnce.no_new`), the up phase drops `UInv`'s conditions on spawn (`UInvS`, `uinv_step`) |
| `ReachCost.v` | docs/LOCALITY.md L3 with a number: for any run whose steps are all taken by fibers in a list `Z` or created during the run (`InRun`), the length is at most `Lb c0 (S Rb)`, a recursion over ranks in the counts `c0 r` of fibers of `Z` of rank `r`, with `M = 2A + 6Kb + 24` for `A` bounding their undo lists (`cost_bound`); after one input at a settled state, with `Z` covering the reach, every lifecycle run is bounded by the reach's counts per rank and the rank bound `Rb` of the whole table (`reach_L3_bound`; the bound squares with every rank of the table even when the reach sits at rank 0); per rank, steps lower the inside measure, lower-rank steps raise it by at most `M` per inside fiber, and those fibers come only from lower-rank spawns (`at_rank`, `mu_le`, `phi_le`, `cnt_step`) |
| `ReachFiber.v` | docs/LOCALITY.md L3 per fiber, the counterpart of the paper's Theorem 73: in any lifecycle run from a state meeting `TInv` where fiber `n` holds at most `A >= Kb` undo items, `n` takes at most `Cy * (V(n) + 2) + 2(A - Kb)` steps, `V(n)` the steps after which its target has turned and `Cy = 3Kb + 4` one load cycle (begin, `Kb` effects and the closing step, divert or leave, `2Kb` undo steps, unloaded) (`fiber_bound`); the potential counts the steps `n` may take before its next turn, a cycle charged in full at `L-Begin`: its own steps lower it, other steps raise it by at most `Cy` and only by turning its target (`psi_own`, `psi_other`, `psiL_cmp`, `psi_le`); for a fiber allocated at the start of the run, every turn happens at a step of strictly lower rank, so `n` takes at most `Cy * (L + 2) + 2(A - Kb)` steps with `L` the steps taken below its rank (`turns_lower`, `fiber_lower`); closer to the paper, every turn happens at a step of a fiber whose component may provide a key `n` depends on, or at `n`'s disposal (at most once), so `V(n) <= 1 + Σ_{m ≺ n} S(m)` and `S(n) <= Cy * (Σ_{m ≺ n} S(m) + 3) + 2(A - Kb)` (`visible_nofeed`, `turns_pre_le`, `fiber_pre`) |
| `ReachRank.v` | docs/LOCALITY.md L4 under rank-ordered scheduling (incremental topic D, item 2): if a fiber begins only when no lower-rank fiber has another lifecycle step, every fiber begins at most once, when no component body spawns, from any state with no spawn item and with any inputs in flight; the providers of a beginning fiber are firm (Active, target equal to view) and stay so (`reach_L4_rank`, `reach_L4_lowest`, `begin_firm`, `firm_step`) |
| `ReachExists.v` | docs/LOCALITY.md L4, existential form: from any reachable state, however many inputs are in flight, without spawn in component bodies, some lifecycle run reaches a quiet state with every fiber beginning at most once; the run first takes every step but `L-Begin` until none applies, then anything (`reach_L4_exists`, `reach_L4_reachable`); every run of that shape, not just one, begins each fiber at most once (`reach_L4_tfirst`) |
| `ReachReact.v` | docs/LOCALITY.md §7 step 4: L1 with reactions anywhere in the run, each counted as an input whose reach is its handler's; outside the reach a fiber keeps its record up to reaction spawn items on an Active undo list, keeps its target, and has no lifecycle rule (`reach_L1_react`, `reach_react`) |
| `ReachStateR.v` | docs/LOCALITY.md L2, L3 with reactions anywhere in the run: bindings owned outside the reach keep pid and owner, keys no component reachable from the reach or a fired handler declares keep their bindings exactly, and an outside fiber at which no reaction fires keeps its part of the termination measure (`state_frame_react`, `measure_frame_react`, `reach_L2_L3_react`) |
| `ReachTightR.v` | docs/LOCALITY.md L5 with reactions anywhere in the run: no run of lifecycle steps and reactions to a quiet state keeps an Active fiber of the actual reach grown from its record throughout (`reach_L5_react`) |
| `FailAbsent.v` | docs/LOCALITY.md F: at a settled state with failures, a fiber that has not failed is Active iff `predict` says so on the components that did not fail; so a failed fiber counts as absent (`fail_absent`), and two settled states with the same components differ in activity only inside the cone of what failed in either (`fail_two`, `fail_dependent`); these need a rank on the whole table and every Active fiber to provide what it declares |
| `FailLoc.v` | F on a set `U` closed under providers: a rank, complete provision and settledness asked of `U` only, failures and anything else allowed outside and on `U` (`predict_failed_loc`, `fail_absent_loc`, `fail_two_loc`, `fail_dependent_loc`; the global versions are the instance `U` = everything, `failok_global`) |
| `Examples/FailLocEx.v` | F on `U` where the global F says nothing: a component that never provides what it declares, a failed one, and one on a cycle that no rank allows; the innocent fiber agrees with a run without the failing component (`innocent_agrees`) |
| `ClosureLoc.v` | docs/LOCALITY.md C-loc, activity part: for a set of components closed under providers, two states where only that set is settled, unfailed and keeps its provisions agree on its activity and on the bindings of keys only it may provide, whatever the components outside do (`closure_agree`, `closure_binds`); on reachable states the provisions follow from `TotalProv` on the set (`closure_agree_run`) |
| `LocalityBinds.v` | docs/LOCALITY.md §5 leftovers: outside the cone, settled failure-free states agree on bindings of keys only outside components may provide (`settled_frame_binds`, from `closure_binds` with U the cone's complement); removing one instance of a component changes predictions only in its cone, and nowhere if another instance remains (`remove_one`, `remove_one_dup`) |
| `ClosureProj.v` | docs/LOCALITY.md C-loc, service-state part: a run projected onto a set of components closed under providers, co-providers and spawning, and holding every component that may operate on its keys, is a run of that set alone, up to steps outside it that only extend the projection; two runs under the same inputs whose fibers in the set end settled and unfailed agree on the set, service state included (`closure_state`), and with reactions anywhere, given the same surviving reactions on fibers in the set (`closure_stateR`); settledness follows from the runs ending quiet on the set and everything above it, given a rank there (`closure_quiet`) |
| `RecoveryLoc.v` | docs/LOCALITY.md Rec-loc: recovery for one fiber asks the service only about the keys its component may operate on: operations there well behaved, and pairs with an operation of that component covered, except those where it declares the key and the other side provides it (the `RecoveryDep.v` narrowing, merged in); outside those keys the store equals the shadow store exactly (`recovery_loc_from_init`, `recovery_loc_present`, `summary_recovery_loc`) |
| `OpenWorld.v` | docs/LOCALITY.md M3: the obligations of a list of components (`CheckedIn`); a list that passes and is closed under spawning has confluence and static assembly for inputs drawn from it, whatever the rest of the table (`open_confluence`, `open_static`); two lists that pass and are compatible pass together, in the shape of Cardelli's linking lemma (`link_checked`, `link_confluence`), and incremental assembly agrees with assembly from scratch (`incremental`) |
| `LiveLoc.v` | docs/LOCALITY.md Live-loc: for a set closed under providers, co-providers and spawning, with `Bounded` and a rank asked of it alone, its fibers take finitely many lifecycle steps in any execution, without fairness (`finitely_many_U`); a set closed upward is settled or has a lifecycle step of its own (`local_progress`); a set closed both ways settles under fairness toward it, whatever runs outside (`eventually_settled`), and so under weak fairness per action, staying settled (`eventually_settled_wf`, `stays_settled`, `settles_for_good`) |
| `TwoPhase.v` | a runtime that prepares an operation and later commits it, landing (`L-Step`) or aborting (`L-Divert`), simulates the calculus, so the summary theorem's safety, liveness and recovery tiers hold of it (`rstep_sim`, `rrun_reachable`, `rt_wf`, `rt_live`, `rt_recovery`) |
| `NoMigration.v` | when a provision is withdrawn its state is back at its initial value, for services with state-independent inverses (`UniformInv`) and the confluence tier's `RevAfter`, and complete provision: unloading leaves nothing to migrate (without these, e.g. for the variable store, it fails) (`OpSrc`, `acc_step`, `withdraw_no_items`, `withdraw_initial`) |
| `ProjEpisode.v` | the core's episode invariant and the confluence proof that uses it, with the trace invariant read on base components, so that an Inactive fiber's component may change without changing its base (`PInvB`, `pinv_stepB`, `final_agreeB`); shared by `ReactConf.v`, `ClosureProj.v` and the optional-dependency extensions |
| `Services/Tiers.v` | the two tiers on three services: registry, listeners, a variable store |
| `Ext/Optional.v`, `Ext/OptProgress.v` | extension: optional dependencies, by reduction to the core (`xstep_core`, `xstep_conservative`, `xwf_reachable`, `xquiet_settled`) |
| `Ext/OptConfluence.v`, `Ext/OptState.v` | optional dependencies: confluence without spawn, control states and service states (`xcontrol_confluence`, `xstate_confluence`) |
| `Ext/OptSpawn.v` | optional dependencies: confluence with spawn, spawned children with optional dependencies too; handlers may declare them, but as in the core confluence runs contain no `O-React` (`xspawn_confluence`) |
| `Ext/OptRecovery.v`, `Ext/OptTermination.v` | optional dependencies: recovery exactness and termination (`xrecovery_exact`, `xrecovery_from_init`, `xtermination`, `xtermination_reachable`) |
| `Ext/SubstOptional.v` | optional dependencies: substitutability; two tables whose rows declare the same keys and whose variants are related as in `SubstSkip.v` for every presence set have extended executions that correspond both ways, presence agreeing on related states (`present_S`, `xsubst`, `xsubst_back`); a run ending quiet is matched by one ending quiet (`xsubst_quiet`, `xsubst_quiet_back`) |
| `Ext/Orchestrator.v` | extension: orchestrators as input sources; tiers 0–2 for orchestrated runs; confluence up to a permutation of the survivors (`orch_wf`, `orch_live`, `orch_recovery`, `dynamic_agree_perm`, `install_order`) |
| `Ext/Supervisor.v` | supervisors as orchestration: resets and restarts within a budget per root; a failure-free quiet end does not depend on the number or timing of retries, and at such an end a fiber whose keys are provided by Active fibers is Active (a failed root is retried by `IReset`; `IRestart` applies to running roots only) (`srun_drun`, `sup_agree`, `sup_static`, `sup_rest_for_one`) |
| `Ext/Emit.v` | orchestration from inside the calculus: an Active fiber reacts by writing inputs to a persistent record (history plus a FIFO queue); O1, O4, O5 hold by construction (syntactically; no theorem depends on them, since the user may write any input); tiers 0–2 and confluence up to a permutation carry over (`erun_drun`, `emit_wf`, `emit_live`, `emit_recovery`, `emit_agree`) |
| `Ext/Reconcile.v` | a group's keyed diff of its members, read flat: the survivors after it are the non-members followed by the new list; reconciling again writes nothing (when the new list has no duplicates and only members); once issued, the end agrees with loading from scratch; nested by a key the group provides, members stop and come back with the group (`reconcile_outcome`, `reconcile_fix`, `reconcile_complete`, `member_within_group`, `group_scope`) |
| `Ext/Nested.v` | a group's keyed diff read strictly nested: members are spawned children of the group's fiber, and may be groups, to the depth an admissibility predicate `Adm` allows (it must be stratified for the rank obligation to hold; a nested group's change is written back up its ancestors); detaching a member (it becomes a retired orphan root) and adopting a new one keep the core invariants; with group steps interleaved anywhere, quiet ends agree with loading the surviving roots' current components from scratch; the reconciled group is `G (kept ++ N)`, a permutation of the new list (`detach_inv`, `adopt_inv`, `nested_agree`, `nested_static`, `nested_complete`, `reconcile_perm`) |
| `Ext/NestedEx.v` | a concrete instance of `Ext/Nested.v` (`Kb = 2`, a group nested in a group) meeting every hypothesis; the inner group's two-step reconciliation runs by computation to a quiet state, and `nested_complete` applies (`ex_run`, `ex_complete`) |
| `Ext/Hygiene.v` | hygiene for contributions (docs/CONTRIB.md, stage E6d): the host tags every contribution and read with the component, so a component may read its own private names at startup; the service hypotheses hold, coverage follows from the program shape, and the summary theorem reads through `resolve` (`hyg_hyps`, `hyg_revertible`, `hyg_covers`, `hyg_confluence`, `hyg_static`, `hyg_recovery`) |
| `Ext/GHygiene.v` | hygiene for guarded contributions: when a tag's private guards name private names only, its private reads are computed on its own private entries (`gresolve_private_local` in `Services/ContribGuard.v`); the hygienic read does so always and equals `gresolve` on such states; the service hypotheses, coverage and summary theorems follow as for `Hygiene.v`, with `gresolve` agreeing at every name (`hread_closed`, `ghyg_hyps`, `ghyg_covers`, `ghyg_confluence`, `ghyg_recovery`, `priv_needs_closed`) |
| `Ext/ESR.v` | eventually stable reconciliation in Anvil's shape: after the last input, every schedule terminates, the quiet end is settled and, when neither it nor the static assembly has a failed fiber, matches the static assembly (`esr`, `esr_unique`, `drun_lrun`) |
| `Ext/Intersect.v`, `Ext/IntersectLive.v` | extension: payload-indexed reactions; an effect lives within its parent and its providers; safety, recovery, termination, no deadlock (`effect_within`, `ieffect_exact`, `itermination`, `iquiet_settled`) |
| `Ext/Each.v` | the EDSL's `each`: a guarded payload-indexed reaction per present instance; every execution is one of `Intersect.v`, and at a quiet state every visible instance has exactly one settled member (`ereach_ireach`, `each_once`, `each_level`) |
| `Ext/ExtOrdering.v` | who may move a value, on extended runs (`xvalue_moves`, `ivalue_moves`) |
| `Ext/Examples.v` | worked examples: an optional dependency under two schedules; an agent with an attached effect |
| `Ext/ExtSummary.v` | the summary theorem for the three extensions: obligations bundled, four tiers each (`xsum_*`, `osum_confluence`, `isum_*`) |
| `Ext/OptDynamic.v` | optional dependencies: confluence under interleaved orchestration; static assembly (`xdynamic_agree`, `xdynamic_confluence`, `xstatic_assembly`) |
| `Ext/Reluctant.v` | a counterexample: with OSGi DS's reluctant policy (reload only when an optional key goes, not when it appears) two schedules from the same inputs end quiet in different states (`reluctant_not_confluent`) |

## Metatheory map

| Property | Rocq |
|---|---|
| Well-formedness is preserved | `Preservation.v`: `preservation`, `wf_reachable` |
| Steps keep dependency order; resolution stays coherent; a binding's value moves only by fibers declaring or providing its key | `Ordering.v`: `begin_requires_deps`, `provider_outlives`, `withdraw_waits`, `unload_waits`, `parent_waits_child`, `step_coherent`, `value_moves`, `decl_reachable` |
| Recovery is exact (unloading undoes a fiber's effects) | `Recovery.v`: `recovery_exact`, `recovery_from_init` |
| Recovery for a group of fibers unloaded in any order (uninstalling all plugins leaves what the others alone produce) | `RecoveryGroup.v`: `recoveryN_exact`, `summary_recovery_group` |
| Recovery without independence from a dependent's operations towards its provider's | `RecoveryDep.v`: `loadfree_step`, `shift_ok_dep`, `comm_ok_dep`, `recovery_from_init_dep` |
| Disposing a runtime effect is exact, whatever other fibers did | `Runtime.v`: `effect_exact`, `effect_exact_inactive` |
| Isolation keeps boundedness, complete provision and rank; independence carries over from the stronger `CoPairAny` on the base table | `Derived.v`: `scoped_bounded`, `scoped_total`, `scoped_rank`, `scoped_ind` |
| Progress (quiet states are settled) | `Progress.v`: `quiet_settled` (via `down_stuck`: where only `L-Begin` may apply, nothing is Loading, Unloading or disposed), `progress`, `progress_reachable` |
| No deadlock as an instance of one lemma: waiting climbs `Above`, and a set where everyone waits on someone higher in a well-founded order is empty | `Waits.v`: `waits_above`, `client_above`, `blocked_waits`, `rank_progress`, `quiet_settled_by_waits` |
| Eventually stable reconciliation (Anvil's ESR) with static assembly as the desired state, no fairness needed | `Ext/ESR.v`: `esr` |
| Termination of lifecycle runs | `Termination.v`: `termination`, `no_infinite_run`, `termination_reachable`, `no_infinite_run_reachable` (the form the summary theorems use: no invariant attached) |
| Confluence, control states, no spawn | `Confluence.v`: `control_confluence`, `exists_quiet` |
| Confluence, service states, no spawn | `StateConf.v`: `state_confluence` |
| Confluence with spawn, up to renaming | `SpawnConf.v`: `spawn_confluence` (conclusion `Agree`) |
| Final states with corresponding roots agree, however reached | `SpawnConf.v`: `final_agree` (conclusion `AgreeL`) |
| Confluence under interleaved orchestration; agreement with static assembly (Thm 80) | `Dynamic.v`: `dynamic_confluence`, `dynamic_agree`, `static_assembly` |
| Conservative Core catalog extension, with a computed continuation-spawn and reaction example | `CatalogExtension.v`: `catalog_run`, `catalog_switch`, `catalog_quiet`; `Examples/CatalogSwitch.v` |
| Confluence from bundled hypotheses; sums | `Compose.v`: `service_confluence`, `sum_hyps` |
| Independence asked only of operations two fibers may perform at one key (Thms 45, 47) | `Recovery.v`: `CoPair`, `Hind`; `ServiceSeq.v`: `replay_shuffle_ex`, `replay_blocks` |
| Well-behavedness, uniform inverses and token irrelevance asked only of operations some component performs | `Recovery.v`: `OpUsed`; `StateInv.v`: `pend_used`; `ClosureProj.v`: `OpU`, `usedU` |
| Operations at distinct keys are independent (Thm 45) | `Bridge.v`: `distinct_keys` |
| Key commutativity (Def 44) implies the calculus's independence hypotheses | `Bridge.v`: `paper_revert_indep`, `paper_commute`, `paper_confhyps`, `paper_hind` |
| A program denotes a witnessed effect function on the store (Def 30, up to ≃) | `Bridge.v`: `denote`, `denote_witnessed` |
| ⟦·⟧ commutes with the steps: an op or provision step is one stage of `denote`; its undo applies that stage's inverse | `Bridge.v`: `op_stage`, `op_undo`, `prov_stage`, `prov_undo` |
| A fiber loading by itself to Active reaches the store `denote` gives; its new undo items compose to `denote`'s inverse | `Bridge.v`: `lone_denote` |
| Dispatch on the ordered bus admits no equivalence under which registrations commute | `Observe.v`: `bus_no_commute` |
| Summary: specification + obligations give safety, liveness, recovery, confluence; nothing left once every insertion was disposed, from a rank alone, failures allowed | `Summary.v`: `summary_wf`, `summary_live`, `summary_recovery`, `summary_confluence`, `summary_static`, `summary_clean0` |
| One statement gives every property, each clause with its own premise and execution condition: safety, liveness, recovery, confluence, reach (L1), at most one restart (L4), fault isolation (C-loc), glitch freedom (P2c, P2-tvc, P2s at episode granularity, Fresh), substitutability and migration (P1, P4); events (P3) and reload (P4) as instances | `Unified.v`: `unified_clauses`, `unified`, `unified_events`, `unified_reload`; `Examples/UnifiedStore.v` |
| `TotalProv` and no self-caused `EConflict`/`EUnresolved` follow from a syntactic check of each program | `ProvCheck.v`: `provok_total`, `provinv_reachable`, `provok_no_self_fail`, `checked_no_self_fail`, `summary_confluence_checked`, `summary_static_checked` |
| Lifetimes nest along parent and dependency edges; a freed name stays free | `Structured.v`: `installed_closed`, `gone_forever`, `popped_child_gone` |
| Failure is local: the failing step and the unload after it move no target but those of retired children | `Structured.v`: `fail_step_local`, `unload_local`, `retire_local` |
| Why a fiber is not running: a finite chain ending at a key nobody provides or a failed provider | `Structured.v`: `blame_chain`, `blame_chain_reachable` |
| For spawn-free tables, the final Active set of a lifecycle run is predicted from the start state's components, assuming no fiber fails | `Predict.v`: `predict_settled`, `predict_static` |
| The prediction is monotone in the components; a change moves it only inside its cone, and under unique providers exactly the cone's predicted-on part goes off on removal | `Locality.v`: `act_mono`, `act_frame_in`, `add_keeps`, `add_frame`, `remove_only_off`, `remove_frame`, `cone_off`, `impact_exact`, `settled_frame` |
| Outside the cone bindings agree too; removing one instance moves predictions only in its cone | `LocalityBinds.v`: `settled_frame_binds`, `remove_one`, `remove_one_dup` |
| One input at a settled state moves only its reach: outside it no fiber changes, retargets or steps along any lifecycle run | `Reach.v`: `reach_L1`, `reach_changed`, `outside_frozen`, `reach_step` |
| Inputs during the run and unsettled starts: the unsettled fibers and the inputs' targets seed the reach | `ReachMulti.v`: `outside_frozen_multi`, `reach_L1_multi`, `reach_L1_unsettled` |
| Inputs and reactions in one run: the reach seeds hold the inputs' targets and fibers fed by insertable components; fired handlers add seeds | `ReachMR.v`: `outside_frozen_mr`, `reach_L1_mr`, `reach_L1_mr_unsettled` |
| Outside the reach bindings keep pid and owner, undeclared keys keep their values, and the termination measure is frozen | `ReachState.v`: `state_frame`, `measure_frame`, `reach_L2_L3` |
| After one input, the length of every lifecycle run is bounded by the counts of reach fibers per rank and the rank bound of the whole table | `ReachCost.v`: `reach_L3_bound`, `cost_bound` |
| Per fiber, the steps a fiber takes are at most a constant times one plus the turns of its target, and, for a fiber allocated at the start of the run, its target turns only at steps of its ≺-predecessors or at its disposal | `ReachFiber.v`: `fiber_bound`, `fiber_lower`, `fiber_pre` |
| After a restart every Active fiber of the actual reach moves before quiescence | `ReachTight.v`: `reach_L5`, `cone_actual_in` |
| After one input (or one reaction), without spawn, each fiber begins at most once, under any schedule | `ReachOnce.v`: `reach_L4`, `reach_L4_react` |
| With two inputs in flight, at-most-once depends on the schedule | `ReachTwice.v`: `two_inputs` |
| Without spawn in component bodies, under rank-ordered scheduling at-most-once holds, from any state without spawn items and whatever inputs are in flight; also for every teardown-first run | `ReachRank.v`: `reach_L4_rank`, `reach_L4_lowest`; `ReachExists.v`: `reach_L4_tfirst` |
| With spawn, at-most-once fails already for one input: a loading parent's rollback takes away a child its dependent began against | `ReachSpawn.v`: `twice`, `spawn_hyps` |
| With spawn, at-most-once holds for every patient run (`L-Begin` only where nothing else can step), and such a run to quiet always exists | `ReachPatient.v`: `reach_L4_patient`, `reach_L4_exists_spawn` |
| With spawn, at-most-once holds for one input under every schedule, when no load fails while holding a spawned child | `ReachSafe.v`: `reach_L4_safe`, `reach_L4_nofail` |
| In a patient run, spawn allowed, a fiber begins against a fresh view, and one that began in the run activates against a fresh view | `GlitchPatient.v`: `fresh_begin_patient`, `fresh_done_patient` |
| After one input, in a safe run with spawn, a fiber begins and activates only against a fresh view | `GlitchSafe.v`: `fresh_begin_safe`, `fresh_done_safe` |
| Some schedule always begins each fiber at most once: tear down, then build up | `ReachExists.v`: `reach_L4_exists`, `reach_L4_reachable` |
| Reactions during the run move only their handlers' reach; the reacting fiber stays Active with the same view | `ReachReact.v`: `reach_L1_react`, `reach_react` |
| L2, L3 and L5 with reactions in the run | `ReachStateR.v`: `reach_L2_L3_react`; `ReachTightR.v`: `reach_L5_react` |
| A failed fiber counts as absent; failures change activity only inside their cone | `FailAbsent.v`: `fail_absent`, `fail_two`, `fail_dependent`; on a provider-closed set, `FailLoc.v`: `fail_absent_loc`, `fail_two_loc`; `Examples/FailLocEx.v` |
| A set closed under providers decides its own activity and bindings | `ClosureLoc.v`: `closure_agree`, `closure_binds`, `closure_agree_run` |
| A set closed under providers, spawning and its footprint decides its own final state, service state included | `ClosureProj.v`: `closure_state`, `closure_stateR`, `closure_quiet` |
| Recovery of one fiber needs the service obligations only at the keys its component may operate on | `RecoveryLoc.v`: `recovery_loc`, `recovery_loc_present`, `summary_recovery_loc` |
| Obligations checked per list of components, and linking two checked lists | `OpenWorld.v`: `open_confluence`, `open_static`, `link_checked`, `link_confluence`, `incremental` |
| A closed set with obligations of its own takes finitely many steps, makes progress, and settles under fairness toward it | `LiveLoc.v`: `finitely_many_U`, `local_progress`, `eventually_settled`, `eventually_settled_wf`, `settles_for_good` |
| Reluctant optional references are not confluent | `Ext/Reluctant.v`: `reluctant_not_confluent` |
| Causal consistency: rewriting by independent swaps and inverse cancellations keeps the end ≃ | `Reversible.v`: `rews_cofinal`, `omission_lpu` |
| A two-phase runtime (land or abort) simulates the calculus | `TwoPhase.v`: `rstep_sim`, `rt_wf`, `rt_live`, `rt_recovery` |
| Nothing to migrate at withdrawal (under `UniformInv`, `RevAfter`, complete provision) | `NoMigration.v`: `withdraw_initial`, `withdraw_initial_reachable` |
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
| By-value contributions recover with equal contributions too: a run over `Contrib` and the same labels over `TokenContrib` stay related at every step, the shadow store included, so token recovery erases to by-value recovery under `contrib_meet` (provisions start empty) | `Services/TokenRefine.v`: `sim_step`, `sim_run`, `contrib_meet_recovery`, `contrib_noread_recovery` |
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
`EffectFun.sequence_recovery` use functional extensionality.
