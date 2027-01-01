# cordis-rocq

A Rocq formalization of *A Programming Paradigm for Spatiotemporal Composability*
(Shi, Zhang, Cui, arXiv:2608.25512v1), Sections 3–4, redesigned around the plugin runtime Cordis and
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
  Cordis), roadmap. [RULES.md](docs/calculus/RULES.md): the calculus and its proved properties (authoritative over the blog note
  `dsh0.rkt`); [THEOREMS.md](docs/calculus/THEOREMS.md): each result's Rocq names and files, checked by
  `check-theorems.py`.
- [PROPERTIES.md](docs/properties/PROPERTIES.md): big properties beyond safety, liveness, recovery and confluence:
  substitutability (`Subst*.v`), glitch freedom (`Glitch*.v`), event delivery (§3, `Events*.v`) and state kept
  across reloads (§4, `Ext/Reload.v`, `Migrate.v`).
- [LOCALITY.md](docs/properties/LOCALITY.md): what one change or one bad plugin reaches: a run steps only fibers in the
  input's cone (L1–L5), guarantees per dependency-closed set (C-loc, Live-loc, Rec-loc, F), monotonicity (M0–M3).
- [INTEGRITY.md](docs/properties/INTEGRITY.md): a plugin changes the state only through the keys it declares
  (`Integrity.v`), a per-key policy on the operations open to others (`KeyPolicy.v`),
  and such policies in place of pairwise independence checks (`PolicyMeet.v`).
- [REACT-CONFLUENCE.md](docs/properties/REACT-CONFLUENCE.md): confluence with run-time reactions.
- [EXTENSIONS.md](docs/extensions/EXTENSIONS.md): extensions kept apart from the core in `theories/Ext/`: optional
  dependencies, orchestrators and supervisors, intersection lifetimes, local rewind, a persistent table with
  atomic upgrade.
- Contributions instead of overwrites: [OPLIB.md](docs/extensions/OPLIB.md) (a restricted operation library that meets
  the service hypotheses by construction), [CONTRIB.md](docs/extensions/CONTRIB.md) (contribution keys),
  [LAYERS.md](docs/extensions/LAYERS.md) (overwrites as layers folded in canonical order, `theories/Services/Layer.v`).
- [PUBLISH.md](docs/extensions/PUBLISH.md): contributions visible to others only while their fiber is Active
  (formalized, `theories/Ext/Publish*.v`; done in `edsl/runtime/rt.js`, not yet on Cordis).
- [UNDO-ZIPPER.md](docs/extensions/UNDO-ZIPPER.md): the undo stack with frames as a zipper path, to justify recorded
  resume points (all three stages done: `Ext/RewindFrames.v`, `Ext/RewindFramesResume.v`, `Ext/RewindSaved.v`).
- [DIRECT-SEMANTICS.md](docs/calculus/DIRECT-SEMANTICS.md): background, the correspondence with extensible direct
  semantics.
- The four rounds of independent review of the theorem statements against these documents, with their coqc
  checks, have been removed: the first three are in commit 5e5c0b8, the last public commit before their
  removal; the record of the fourth was never published.

### dsh and its plugins

- [docs/audit/](docs/audit/PLUGIN-AUDIT.md): the plugin audit (all 65 local plugins against the lattice of
  premises; the earlier four-tier audit of the 26 most downloaded; how popularity was judged), per-plugin
  evidence in [docs/audit/plugins/](docs/audit/plugins/), issues for plugin authors and their replies in
  [docs/audit/issues/](docs/audit/issues/README.md), and how dsh dispatches events
  ([EMIT-AUDIT.md](docs/audit/EMIT-AUDIT.md)), and which plugins PUBLISH.md's visibility rule would affect
  ([publish/](docs/audit/publish/README.md)).
- [checker/](checker/README.md): cordis-check runs real dsh plugins on the real Cordis (the copy vendored in dsh), enumerates lifecycle call
  sequences, and reports the shortest sequences that break a tier of the summary theorem
  ([REPORT.md](checker/REPORT.md), details in [FINDINGS.md](checker/FINDINGS.md)); also a static scan
  (`scan.mjs`), a linearizability test (`linear.mjs`) and a start-up prediction (`predict.mjs`).
  **Frozen since 2026-12-23:** plugin auditing continues in
  [cordis-check](https://github.com/alpha-beta-eta/cordis-check) (the dynamic checker) and
  [cordis-check0](https://github.com/alpha-beta-eta/cordis-check0) (notes and the static scanner). The code stays
  runnable, since `edsl/check.sh` uses `checker/link/` and `checker/setup.sh`, but gets no new work.
- [difftest/](difftest/README.md): differential testing of the calculus against Cordis; plugins from one
  specification run on the real Cordis (by default the copy vendored in dsh) and on `step` extracted from `Calculus.v`. About 270 000 scripts; the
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

## Build

Rocq 9.1:

```sh
sh build.sh          # theories/
sh errors/build.sh   # errors/, after the core
sh keys/build.sh     # keys/, after the core and errors/
```

## Layout

Files of `theories/`, by topic; errors/README.md and keys/README.md list those of the separate builds. The main
theorem names are in the Metatheory map below; each file's header says the rest.

**Foundations (§3) and services.**

| File | Contents |
|---|---|
| `Prelude.v` | composition, monoids |
| `Twisted.v`, `EffectFun.v`, `Independence.v` | §3.1 and §3.4.1 (map below) |
| `Reversible.v` | recovery as causal consistency (Lanese–Phillips–Ulidowski): swaps of independent steps and cancellations keep a trace runnable and its end ≃ |
| `Observe.v` | observational equivalence: indistinguishability is the coarsest admissible equivalence (§3.3.2) |
| `Bridge.v` | §3 to §4: §3.1 read up to ≃ and partially; programs as effect functions (⟦·⟧); key commutativity (Def 44) implies the calculus's hypotheses |
| `Service.v` | service specifications: well-behaved operations, revert-independence, commutation, omission |
| `Services/Registry.v`, `Services/EventBus.v`, `Services/RegistryConf.v`, `Services/Listeners.v`, `Services/Tiers.v` | a name-keyed registry; an ordered event bus with tokens; the registry under the confluence hypotheses; listeners up to order; the two tiers on three services |
| `Services/FrozenContrib.v`, `Services/Contrib.v`, `Services/ContribConf.v`, `Services/ContribOrder.v`, `Services/ContribGuard.v`, `Services/TokenContrib.v`, `Services/TokenRefine.v`, `Services/Layer.v`, `Examples/LiveReadSchedules.v` | contributions instead of overwrites (docs/extensions/CONTRIB.md, LAYERS.md): frozen reads, contribution keys, canonical chains, guards, token ownership and its refinement to by-value, overwrites as layers; see Service coverage below |
| `Compose.v`, `ComposeU.v`, `Examples/Composed.v` | bundled service hypotheses, the generic confluence theorem, sums of services (hypotheses asked only of used operations in `ComposeU.v`) |

**The calculus and its core metatheory.**

| File | Contents |
|---|---|
| `Calculus.v`, `Examples/Basic.v` | the lifecycle calculus: programs, fibers, bindings, the step function; computed runs |
| `Preservation.v`, `Ordering.v`, `Recovery.v`, `Progress.v`, `Termination.v` | well-formedness, ordering, recovery, progress, termination |
| `TermWF.v` | termination without bounded bodies, from a bounded rank along `Above` |
| `Integrity.v`, `KeyPolicy.v`, `PolicyMeet.v`, `Examples/KeyPolicyEx.v`, `Examples/PolicyMeetEx.v` | docs/properties/INTEGRITY.md: who may change a key, and by which operations; policies in place of pairwise checks; an append-only key and a tally |
| `Waits.v` | deadlock freedom as one rule-independent lemma: waiting climbs `Above` |
| `Runtime.v`, `Derived.v` | runtime effects (a reaction is a child fiber; disposing it is exact); derived forms (isolation, the availability check) |
| `Structured.v`, `Predict.v`, `ProvCheck.v` | lifetimes nest, failures are local, blame chains; the final Active set predicted from the table; a per-component check on provision |
| `Explain.v`, `Examples/ExplainEx.v` | docs/PROMISES.md: no silent failure, recovery once the cause is gone |
| `NoMigration.v`, `TwoPhase.v`, `RecoveryLPU.v` | nothing to migrate at withdrawal; a two-phase runtime simulates the calculus; recovery as causal consistency on `Reversible.v`'s store |
| `Confluence.v`, `ServiceSeq.v`, `StateInv.v`, `Episode.v`, `StateConf.v`, `SpawnConf.v`, `Dynamic.v` | confluence parts 1–5: control states; replaying operations; the single-run and episode invariants; service states; spawn; orchestration and static assembly |
| `Counterexamples/ConfNoTotal.v` | control confluence needs `Total`; under the service hypotheses no layer above does |
| `ProjEpisode.v`, `HandlerTables.v`, `Refiber.v`, `RootLedger.v`, `CatalogExtension.v`, `Examples/CatalogSwitch.v` | proof infrastructure shared by extensions: the episode invariant on base components, tables differing only in handlers, re-choosing Inactive fibers' components, the root ledger, catalog extension and switches |
| `ReactConf.v`, `ReactSurv.v`, `ReactActive.v`, `ReactTwo.v`, `Counterexamples/ReactRace.v` | docs/properties/REACT-CONFLUENCE.md: confluence with reactions (Theorems A and B) and the upstream race |
| `RecoveryDep.v`, `RecoveryAfter.v`, `RecoveryGroup.v`, `RecoveryAfterGroup.v`, `RecoveryGroupLoc.v`, `RecoveryLoc.v`, `StateInvLoc.v`, `RecoveryAfterLoc.v`, `Counterexamples/RecoveryLocPair.v` | recovery variants: narrower obligations for dependents, independence only after the operation, groups of fibers, per key, localized to a component's keys |
| `Summary.v`, `Unified.v`, `Examples/UnifiedStore.v` | the summary theorem (service specification in two tiers, component obligations); one statement for all properties, each clause under its own premise |

**What one change or one bad plugin reaches** (docs/properties/LOCALITY.md).

| File | Contents |
|---|---|
| `Locality.v`, `LocalityBinds.v` | M0–M2 on the prediction, and bindings outside the cone |
| `Reach.v`, `ReachMulti.v`, `ReachMR.v`, `ReachReact.v` | L1: outside the reach nothing moves; inputs and reactions anywhere in the run, unsettled starts |
| `ReachState.v`, `ReachStateR.v`, `ReachCost.v`, `ReachFiber.v`, `ReachTight.v` | L2, L3 (measure frame, per-rank and per-fiber bounds), L5 |
| `ReachOnce.v`, `ReachExists.v`, `ReachRank.v`, `ReachPatient.v`, `ReachSafe.v`; `Counterexamples/ReachTwice.v`, `ReachTwiceLocal.v`, `ReachSpawn.v`, `ReachRankSpawn.v` | L4 under each schedule condition, and its counterexamples |
| `FailAbsent.v`, `FailLoc.v`, `Examples/FailLocEx.v` | F: a failed fiber counts as absent, globally and on a provider-closed set |
| `ClosureLoc.v`, `ClosureProj.v` | C-loc: a closed set decides its own activity, bindings and service state |
| `LiveLoc.v`, `Counterexamples/LiveLocBound.v` | Live-loc, and why the rank bound inside the set cannot go |
| `OpenWorld.v` | M3: obligations per list of components, linking, incremental assembly |

**Big properties** (docs/properties/PROPERTIES.md).

| File | Contents |
|---|---|
| `Subst.v`, `SubstSkip.v`, `SubstSummary.v`, `SubstConclude.v`, `Migrate.v`; `Examples/SubstOn.v`, `SubstHandle.v`, `SubstCounter.v`, `MigrateHandle.v` | P1 substitutability, and data migration (P4 R6) |
| `Glitch.v`, `GlitchTVC.v`, `GlitchSerial.v`, `GlitchCut.v`, `GlitchFresh.v`, `GlitchPatient.v`, `GlitchSafe.v`, `NoReuse.v` | P2 glitch freedom: one pid per key, one version per life, serial episodes, cut-over per input, Fresh per schedule class |
| `Events.v`, `EventsReg.v`, `EventsSurv.v`, `EventsOrder.v`; `Examples/EmitUnload.v`, `EmitInFlight.v`, `WriteNoRestart.v` | P3 event delivery, and P4 R3 |

**Extensions** (`theories/Ext/`, docs/extensions/EXTENSIONS.md).

| File | Contents |
|---|---|
| `Ext/Optional.v`, `Ext/OptProgress.v`, `Ext/OptTermination.v`, `Ext/OptRecovery.v`, `Ext/OptConfluence.v`, `Ext/OptState.v`, `Ext/OptSpawn.v`, `Ext/OptDynamic.v`, `Ext/Reselect.v` | optional dependencies: reduction to the core, the four tiers, spawn, orchestration; `Reselect.v` is shared with keys |
| `Ext/SubstOptional.v`, `Ext/SubstOptSub.v` | substitutability under optional dependencies |
| `Counterexamples/Reluctant.v` | OSGi DS's reluctant policy is not confluent |
| `Ext/Orchestrator.v`, `Ext/Supervisor.v`, `Ext/Escalate.v`, `Ext/EscalateEx.v`, `Ext/Emit.v`, `Ext/ESR.v` | orchestrators, supervisors and escalation, orchestration emitted by fibers, eventually stable reconciliation |
| `Ext/Reconcile.v`, `Ext/Nested.v`, `Ext/NestedEx.v` | a group's keyed diff of its members, flat, nested by a key, and nested by spawn |
| `Ext/Intersect.v`, `Ext/IntersectLive.v`, `Ext/Each.v`, `Ext/OptIntersect.v` | payload-indexed reactions (intersection lifetimes), the EDSL's `each`, and the composite with optional dependencies |
| `Ext/Hygiene.v`, `Ext/GHygiene.v` | hygiene for contributions and guarded contributions (CONTRIB.md E6d) |
| `Ext/Publish.v`, `Examples/PublishEx.v` | what a fiber has published: the operations it holds while Active (PUBLISH.md). It changes only when the fiber commits or leaves (`pub_step`, `pub_ops_step`), all at once (`commit_publishes`, `leave_hides`), and in a settled state it is everything held (`pub_settled`) and accounts for each binding's state (`published_settled`). A load that has not committed changes nothing published on keys it does not own (`loading_invisible`) |
| `Ext/PublishRewind.v`, `Ext/PublishContrib.v`, `Examples/RewindGoneEx.v` | publication under local rewind and on contribution keys. A rewind publishes nothing until it commits again (`pub_estep`); a run that ends with fibers still waiting for a dependency that never comes back (`Stalled`) publishes what full reloads would (`rewind_published`, `contrib_rewind_published`), although its raw table differs (`gone_raw`); private names read as from the raw table (`seen_private`) |
| `Ext/Reload.v`, `Ext/Persist.v` | P4: persistent data in the component name; a persistent table with atomic upgrade |
| `Ext/Rewind.v`, `Ext/RewindTerm.v`, `Examples/RewindEx.v` | local rewind (docs/research/incremental.md topic B): safety, confluence, liveness, termination |
| `Ext/Catch.v` | local catch (`try A else B`, edsl/FREER.md 22): safety and recovery |
| `Ext/RewindKeyFree.v` | rt.js's rewind rule, which also keeps resource acquisitions and `on` registrations (edsl/FREER.md 32), is an instance of `Kept`: resources are operations on a world key, registrations are no items; so `es_done` and the theorems of `Ext/Rewind.v` apply |
| `Ext/EffectForest.v` | nested effects of the fork's core (fork `52f2a7e` on, edsl/FREER.md 33.2) read as the calculus' flat stack: the undo order of a forest is the reverse of the order the effects were closed (`undo_rev`, `wb_undo`); a listener's effects stay at top level (`exec_barrier`); a setup that throws leaves nothing (`exec_abort`); keeping the first top-level nodes is a cut at a bracket boundary, and the accumulator read off the roots loses exactly the items `LUndo` pops first (`exec_cut`, `acc_kept`, `undo_blocks`) |
| `Ext/RewindResume.v` | the resume point of `es_done` and `es_deeper`, computed: `resume` walks the body along the kept items; in every state an extended run without reactions reaches, the computed point meets the `Tr`/`Corr` premise (`ri_done_computed`, `ri_deeper_computed`), so the premise constrains nothing an implementation must check |
| `Ext/RewindFrames.v`, `Examples/RewindFramesEx.v` | the undo stack as a zipper path (UNDO-ZIPPER.md, Z1): beside each undo item, the program its step was taken at and the output received. On every run these frames match the items and lead from the component's body to the program left (`path_step`, `path_run`; only `WF` assumed, reactions included); an undo moves back to the recorded program (`path_undo`), and after any number of undos the newest frame left gives the program to resume from (`path_suffix`). |
| `Ext/RewindFramesResume.v`, `Examples/RewindFramesResumeEx.v` | that program is the one `resume` computes (UNDO-ZIPPER.md, Z2): on every extended run without reactions, each suffix of the frames leads to the program of the trace its items correspond to (`path_tr`), and where `es_done` or `es_deeper` applies the newest frame gives `resume`'s result, the only program the trace premise allows (`frame_done`, `frame_deeper`; from `init`, `run_frame_done`, `run_frame_deeper`) |
| `Ext/RewindSaved.v`, `Examples/RewindSavedEx.v` | the fork's freer package resumes from another record of the same path (UNDO-ZIPPER.md, Z3): the node of each instruction of the rewound load, no outputs. With `n` items kept it goes on at the node of instruction `n`, the first one undone, or where the load stood (`saved_at`). That is what `focus` reads off the newest frame kept (`saved_focus`) and what `resume` computes, however many times the fiber rewinds deeper meanwhile (`saved_done`, `saved_deeper`; from `init`, `run_saved_done`, `run_saved_deeper`; on the forest of effects, `forest_saved_done`, `forest_saved_deeper`). Choice points, `par` and `await` are not covered |
| `Ext/ForestResume.v` | `Ext/EffectForest.v` joined to the resume point: popping one item per dropped top-level node leaves the accumulator of the kept nodes (`pop_dropped`); there `resume` returns the program `es_done` / `es_deeper` takes, reached by walking exactly as many events as there are kept nodes, i.e. kept entries of the fork's rewind log (`forest_done`, `forest_deeper`), and it is the only program the trace premise allows (`forest_done_same`, `forest_deeper_unique`) |
| `Ext/RewindOpt.v` | local rewind on optional dependencies (`await`, edsl/FREER.md 26): an unloading root resumes as its component with the present optional keys; safety and recovery |
| `Ext/RewindOptResume.v` | `ro_grow`'s resume point, decided by computation: with a decidable equality on operations, `cwalk` follows the new body along the kept items and checks each; the trace premise holds of `P` exactly when `cresume` returns `P` (`premise_iff`, `ro_grow_computed`, `ro_grow_resume`). It cannot hold of itself, since the body is chosen by the presence; `ro_grow_same_body` gives it when the body stays the same and the kept keys keep their providers |
| `Ext/Par.v` | concurrency inside a fiber (`par`, edsl/FREER.md 25): an inactive root picks another interleaving; safety and recovery |
| `Edsl/ProvLinear.v` | the EDSL analyzer's I1 check (every path to the end provides each declared key exactly once, edsl/REFERENCE.md 8.2) over a syntax of EDSL statements: a compositional check `i1_errors` and the core program a statement denotes; `i1_sound`, `i1_adp`: a passing check gives `AllDoneProv` (`TotF`); compared with the analyzer in `difftest/i1/` |
| `Ext/ExtOrdering.v`, `Ext/Examples.v`, `Ext/ExtSummary.v` | who may move a value on extended runs; worked examples; the summary theorem for the three extensions |

## Metatheory map

| Property | Rocq |
|---|---|
| Well-formedness is preserved | `Preservation.v`: `preservation`, `wf_reachable` |
| Steps keep dependency order; resolution stays coherent; a binding's value moves only by fibers declaring or providing its key | `Ordering.v`: `begin_requires_deps`, `provider_outlives`, `withdraw_waits`, `unload_waits`, `parent_waits_child`, `step_coherent`, `value_moves`, `decl_reachable` |
| Integrity: a run taken by a plugin changes only its own fibers and the keys it declares; in any run, a changed binding is traced to a fiber declaring its key | `Integrity.v`: `integrity_reachable`, `key_step`, `key_blame` |
| Under a per-key policy, others move a key only along the open operations and their undos, and never remove what somebody else put there | `KeyPolicy.v`: `outsider_run`, `outsiders_keep`, `outsiders_keep_item`; `Examples/KeyPolicyEx.v` |
| Recovery and confluence from a policy: the service's open operations are checked once, each component against the policy alone, no pair of components | `PolicyMeet.v`: `policy_covers`, `policy_recovery`, `policy_confluence`, `policy_open_confluence`, `policy_link`; `Examples/PolicyMeetEx.v` |
| Recovery is exact (unloading undoes a fiber's effects) | `Recovery.v`: `recovery_exact`, `recovery_from_init` |
| Recovery for a group of fibers unloaded in any order (uninstalling all plugins leaves what the others alone produce) | `RecoveryGroup.v`: `recoveryN_exact`, `summary_recovery_group` |
| Group recovery from independence after the operation; recovery key by key | `RecoveryAfterGroup.v`: `recoveryN_from_init_after`, `summary_recovery_group_after`, `recoveryN_key_after`, `recovery_key_after`; `RecoveryGroup.v`: `recoveryN_key`, `recoveryN_from_init_key` |
| Recovery without independence from a dependent's operations towards its provider's | `RecoveryDep.v`: `loadfree_step`, `shift_ok_dep`, `comm_ok_dep`, `recovery_from_init_dep` |
| The same narrowings with independence only after the operation: `CoPairD` pairs only; keys of one component only, not narrower | `RecoveryAfterLoc.v`: `recovery_dep_after`, `recovery_from_init_dep_after`, `recovery_loc_after`; `Counterexamples/RecoveryLocPair.v`: `loc_pairs_not_enough` |
| Disposing a runtime effect is exact, whatever other fibers did | `Runtime.v`: `effect_exact`, `effect_exact_inactive` |
| Isolation keeps boundedness, complete provision and rank; independence carries over from the stronger `CoPairAny` on the base table | `Derived.v`: `scoped_bounded`, `scoped_total`, `scoped_rank`, `scoped_ind` |
| Progress (quiet states are settled), when `Above` has no cycle (`Acyclic`; a well-founded `Above` or a rank implies it) | `Progress.v`: `quiet_settled_a` (via `down_stuck_in`: where only `L-Begin` may apply, nothing is Loading, Unloading or disposed), `progress_a`, `progress_reachable_a`; the forms under a well-founded `Above`, `quiet_settled`, `progress`, `progress_reachable`, are corollaries |
| No deadlock as an instance of one lemma: waiting climbs `Above`, and a set where everyone waits on someone higher in a well-founded order is empty | `Waits.v`: `waits_above`, `client_above`, `blocked_waits`, `rank_progress`, `quiet_settled_by_waits` |
| Eventually stable reconciliation (Anvil's ESR) with static assembly as the desired state, no fairness needed | `Ext/ESR.v`: `esr` |
| Termination of lifecycle runs, from a bounded rank alone, no bounded bodies | `TermWF.v`: `termination_wf`, `no_infinite_run_wf`, `no_infinite_run_reachable_wf` (the form the summary theorems use: no invariant attached); the paper's form `Acc LStepRel`, `termination_of_wf`. The numeric measure of `Termination.v` (`phi_drop`) asks bounded bodies and serves the numeric bounds |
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
| Dispatch on the ordered bus admits no equivalence under which registrations of different callbacks commute | `Observe.v`: `bus_no_commute` |
| Summary: specification + obligations give safety, liveness, recovery, confluence; liveness needs a rank with a bound, no bounded bodies; quiet is settled when `Above` is acyclic; confluence needs a rank but no bounded bodies, no bound on the rank and no `TotalProv`; recovery also key by key while the fiber is installed; nothing left once every insertion was disposed, from `Above` acyclic alone, failures allowed | `Summary.v`: `summary_wf`, `summary_live`, `summary_settled_a`, `summary_recovery`, `summary_recovery_key`, `summary_confluence`, `summary_static`, `summary_clean0_a` (`summary_settled`, `summary_settled_r`, `summary_clean0`, `summary_clean0_r` are corollaries) |
| One statement gives every property, each clause with its own premise and execution condition: safety, liveness, recovery, confluence, reach (L1), each fiber begins at most once (L4), fault isolation (C-loc), glitch freedom (P2c, P2-tvc, P2s at episode granularity, Fresh), substitutability and migration (P1, P4); events (P3) and reload (P4) as instances | `Unified.v`: `unified_clauses`, `unified`, `unified_events`, `unified_reload`; `Examples/UnifiedStore.v` |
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

The calculus and its metatheory use no axioms. Checked on 2026-12-27 by `Print Assumptions` on every
`Theorem`, `Lemma`, `Corollary`, `Fact`, `Proposition` and `Remark` of `theories/` (3 953 of them, those inside `Module`s included): all
are closed under the global context except 18, which use functional extensionality
(`functional_extensionality_dep`) and nothing else:

- §3.1, outside the calculus: `Twisted.track_hom`, `tracks_tcomps`, `recover_track`;
  `EffectFun.eff_monoid`, `effect_hom`, `effect_eta`, `effect_diamonds`, `sequence_recovery`.
- The conservativity of two extensions: `Ext/Optional.v`'s `xstep_conservative`, `xrun_conservative`,
  `xrun_conservative_init`, `plain_xreachable` and the helpers `recomp_fresh`, `cs_xstep`;
  `Ext/OptIntersect.v`'s `oi_of_intersect`, `oi_of_optional` and the helpers `itab_tables`, `xtab_stable`.

The same run (`docs/calculus/check-assumptions.py`) also lists the hypotheses a proof never uses. Those found
on 2026-12-27 were removed; the ones left are deliberate: a lemma whose statement must have the shape of a
hypothesis it is passed for (`hind_hra`, `bus_ri`, `wb_all`, `ui_all`, `ti_all`, `revert_indep_after`,
`hwb_all`, `hui_all`, `hri_all`, `unc_closed`, `closed_row`, `HRI_T`, `HCom_T`), data such as a token or a
type that the statement mentions, and two theorems that keep a premise only to name what they are about:
`Service.omission` (the run that yields `g`; `exec_shift` is the general form) and `EventsOrder.emit_fifo`
(the two emits whose deliveries are compared).
