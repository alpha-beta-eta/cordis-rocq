(** * Local rewind (docs/research/incremental.md topic B; tla/Rewind.tla)

    A fiber whose dependency changed need not unload completely. It undoes
    its items in stack order, back past the earliest one that touches a
    changed key, keeps the earlier items, waits while the changed keys
    reload, and resumes from the point it rewound to. Items after that
    point are undone and redone even when they touch only unchanged keys.
    In [es_rewind] / [es_done] the set [ks] is arbitrary: nothing requires
    it to be the changed keys (confluence holds for any choice); only
    [es_deeper] must add new keys. This file adds that to
    the calculus as an extension and proves it agrees with a full reload.

    Model. A table [drop : C -> list K -> C] gives, for a component and a
    set of keys [ks], the same component with [ks] taken out of its
    declared keys: [Hdeps] ([deps] filtered by [ks]), [Hprovs] and [Hbody]
    (same provides, same body). A waiting fiber runs [drop c ks], so every
    state stays a state of the core calculus over the same [prog], and the
    core preservation lemmas apply to each core step. A phase map [Ph]
    records, per fiber, where it stands:

    - [PRun]: the core rules ([es_run]: the fiber's lifecycle labels;
      [es_orch], only when [orch = true]: insert, dispose, and reset /
      react / restart of a running fiber).
    - [es_rewind] (TLA [Rewind]): a root fiber starts unloading ([LDivert] / [LLeave]); phase [PRew ks]. It may
      provide keys if its program provides each of them on every path to
      [Done] ([TotF], the core's [Total] for one component; a fiber that
      provides nothing has it). [es_undo] (TLA [RewUndo]) is the core
      [LUndo]. [es_rew_unloaded]: it may also unload completely. A rewind
      keeps operations only ([Kept]), so a fiber that provides keys undoes
      its provide items, under the core guard [held]: its dependents unload
      first (while it unloads its bindings are not visible, so their
      targets are ⊥). Waiting and giving-up fibers hold no provide item
      ([NoUP]), and the program a rewind resumes still provides each key
      on every path ([tr_pif]), so [ProvideInv] is kept. A rewinding
      fiber may hold spawn items: [es_retire] is the core [LRetireChild]
      (the child is disposed, again under [held]), the child then unloads
      and is removed on its own, and [es_undo] takes the spawn item once
      the child is gone. [Kept] allows no spawn item, so they are all
      undone before [es_done]; until 2026-12-27 a rewinding fiber held none.
    - [es_done] (TLA [RewDone]): when the remaining items touch no key of
      [ks] ([Kept ks acc]), the fiber becomes [Loading] again as
      [drop c ks], with the view less [ks]; phase [PWait c ks]. The program
      it resumes is given by a premise: a trace [Tr] of [drop c ks]
      reading the current view that produced the kept items ([Corr]). An
      implementation records checkpoints; here only their correctness is
      stated.
    - [es_resume] (TLA [Resume]): once [deps c] resolve again to a view
      that agrees with the kept one off [ks], the fiber is [c] again,
      Loading with the new view; phase [PRun].
    - [es_give] (TLA [Give]): a waiting fiber can always fall back to a
      full unload ([ORestart] / [LDivert]); phase [PGive c]. Undo is core.
      [es_unloaded] ends the full unload and restores the component [c].
    - [es_deeper] (TLA [Deeper]): from [PGive c], after some undos, the
      fiber may stop early as in [es_done], now waiting as
      [drop c (ks ++ ks')]. It must make progress, as TLA's [Deeper] needs
      [Changed(c) # {}]: [ks'] is not empty and every key of it is a
      declared key of [c] not already in [ks], so the keys dropped from
      [cdeps c] strictly grow. In TLA, [Deeper] turns a waiting fiber back
      into a rewinding one while it stays [Loading]; here the rewind phase
      is the core [Unloading], so TLA's [Deeper; RewUndo*; RewDone] is
      [es_give; es_undo*; es_deeper].

    Statements.
    - Safety (tier 0). [ext_wf]: every state reachable from [init] by
      extended runs with orchestration is [WF]; besides the table
      hypotheses [Hdeps] and [Hprovs] nothing is assumed, as for
      the core [wf_reachable] ([ext_wf_step]: [WF] and [PhI] are kept by
      every extended step). [ext_tinv_run]: [TInv] and [PhI] are kept by
      every extended run, with or without orchestration, assuming only
      [HK] (bounded bodies, as the core [tinv_step]); no rank.
    - Conservativity. [lrun_erun]: a core lifecycle run is an extended run
      that never leaves [PRun].
    - Recovery. [rewind_no_trace]: along any extended run (orchestration,
      reactions included) from an [SInv] state, [INV] holds: the effect
      state of every binding equals the replay of the operations still
      held, so the undone items leave no trace. Assumes only what
      [StateInv.sinv_step] assumes ([Total], [Hwb], [HUI], [HRI]; no
      bound on the bodies, no rank, no [NoSpawn]); [ext_sinv] is the step
      lemma.
    - Async safety ([Section Async]): the three conditions vHarness
      states for agent harnesses, on the program side. [async_once]: a
      recorded request was issued and is recorded once; [async_no_revival],
      [async_stale]: a cancelled request never comes back;
      [async_withdraw]: a provision is withdrawn only when nothing uses it.
      Only the table hypotheses.
    - Confluence, a relative form of TLA [Canonical].
      [rewind_confluence]: under the hypotheses of core confluence
      ([Confluence.control_confluence], [StateConf.state_confluence]), an
      extended run with rewinds and a core [LRun] from the same [PInv]
      state, both ending quiet, without failures and (for the first) with
      every fiber back in [PRun], agree on the fibers present, their
      components and activity, the owners of the keys, and the binding
      states up to [≃]. [rewind_confluence_hyps] states it under
      [Compose.ConfHyps]. No counterexample was needed: it holds under
      the core hypotheses plus the table hypotheses; like core confluence
      it needs a rank but neither a bound on it nor bounded bodies. This is not
      literally TLA's [Canonical], which is a property of each settled
      state checked on all runs with [Insert]/[Dispose]. Here (1) the end
      state is compared with that of another, quiet and failure-free,
      core run from the same start (a premise, not a conclusion);
      (2) [AllRun] at the end (the phase part of TLA's [RSettled]) is a
      premise; (3) the run starts with every phase [PRun] and has no
      orchestration steps other than the restarts inside [es_give], so it
      cannot be chained after an orchestration step taken while some
      fiber is rewinding.

    - Liveness, existence form (TLA [RQuietSettled]). [rewind_settles]:
      from any state with [TInvW] (no load bound) and [PhI] there is
      an extended run without
      orchestration to a state with every fiber in [PRun] that is [quiet]
      for the core rules. Every waiting or giving-up fiber gives up
      ([es_give] by [ORestart], or [LDivert] when disposed), undoes its
      items (none is a provide item, so [held] never blocks) and unloads
      completely ([settle_all]). A rewinding fiber may provide keys and be
      held by its dependents, so it is left to the core: a run of
      [Confluence.exists_quiet] from a state where every fiber runs or
      rewinds is an extended run ([lift_lrun]), and a quiet state has no
      [Unloading] fiber ([Progress.quiet_settled_r]). Assumes what that needs
      (a rank on the table with a bound [Rb]; no bound on the bodies, no
      [NoSpawn], no [Total]), besides the table hypotheses. [rewind_settles_run]: the
      same from every state reached by [ERun b] (with or without
      orchestration) from a [TInvW] start in [PRun]; [rewind_settles_orch]:
      from every state an extended run from [init] reaches, reactions
      included.
    - Bounded deepening. [deeper_progress]: an [es_deeper] step drops at
      least one key the fiber still declares. [deeper_bound]: along a
      stretch of an extended run in which fiber [n] is never in [PRun]
      ([DRun], one rewind), the number of [es_deeper] steps at [n] is at
      most the number of declared keys of [n]'s component at the start
      ([deeper_bound_from], [deeper_bound_wait]); [WF] and [PhI] suffice.
      [RewindEx.rewind_loop_gone]: the cycle [es_give; es_deeper []] that
      the earlier rule allowed is no longer an extended step.

    Proof. The new transitions only swap one fiber's record while keeping
    its items ([Section Swap], [sw_main]); every other step is core. The
    invariants of confluence and recovery ([PostW], the [_post_w] lemmas)
    leave out the load bound, and so does termination ([Ext/RewindTerm.v]
    runs on [TInvW]); [Post] and [RCInv], with [HK], keep it for
    [ext_tinv_run]. Along
    a run, [EStatic] keeps the original component of each fiber
    ([orig]) and its presence, which is what [Confluence] needs of a run.
    The core theorems are applied through two refactored forms that take
    the final states' invariants instead of an [LRun]:
    [Confluence.control_confluence_st] and [StateConf.state_confluence_st]
    (the original theorems are now their corollaries; no signature changed).

    Termination (TLA [RSettled], [RConverges]) is in [Ext/RewindTerm.v],
    for every rewind, fibers that provide keys included: every extended
    run without orchestration is finite
    ([rewind_terminates]), and where one cannot go on every fiber is back
    in [PRun] in a quiet state ([rewind_stuck], [rewind_converges]); no
    fairness assumption is needed.

    Not covered. Liveness is stated for runs without
    orchestration: reactions spawn children and break [NoSpawnInv], part
    of the [CInv] that core termination needs. Confluence still takes
    [AllRun] as a premise.
    Confluence is stated for runs without external orchestration
    ([orch = false]; restarts inside [es_give] are allowed); other
    orchestration is covered by safety and recovery. Rewinding fibers are
    roots; until 2026-12-27 they also provided nothing and held no spawn
    item, as in the TLA model. The resume point is relational
    ([Tr]/[Corr]) here; [Ext/RewindResume.v] computes it and proves that,
    in every state reached without orchestration, the computed point
    meets the premise. Instance: [Examples/RewindEx.v]. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf Compose.
From Stdlib Require Import Sorting.Sorted.
From Cordis Require NoMigration.
Import ListNotations.

Section Rewind.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation View := (@View K).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation kmem := (kmem K_eq_dec).

  (** ** The table holds each component with some declared keys dropped *)
  Variable drop : C -> list K -> C.
  Definition kdrop (ks : list K) (l : list K) : list K := filter (fun k => negb (kmem k ks)) l.
  Definition wdrop (ks : list K) (w : View) : View := filter (fun kp => negb (kmem (fst kp) ks)) w.
  Hypothesis Hdeps : forall c ks, cdeps (drop c ks) = kdrop ks (cdeps c).
  Hypothesis Hprovs : forall c ks, cprovs (drop c ks) = cprovs c.
  Hypothesis Hbody : forall c ks, cbody (drop c ks) = cbody c.
  Variable Kb : nat.

  Local Notation Tr := (Episode.Tr K_eq_dec Σ prog).
  Local Notation Corr := (Episode.Corr K_eq_dec Σ prog).
  Local Notation rho := (Episode.rho K_eq_dec Σ).
  Local Notation epl := (Episode.epl K_eq_dec Σ prog).

  (** Correspondence and ideal traces only look at the logs and at spawned
      children. *)
  Lemma corr_frame (γ γ' : State) c w acc evs :
    (forall t, oplog γ' t = oplog γ t) -> (forall p, inilog γ' p = inilog γ p) ->
    (forall m, In (USpawn Σ m) acc -> fibers γ' m = fibers γ m) ->
    Corr γ c w acc evs -> Corr γ' c w acc evs.
  Proof.
    intros Eo Ei Ef H; induction H as [|k p t g a acc evs H IH Ho Hk|k p s0 acc evs H IH Hi|m c' acc evs H IH Hf].
    - constructor.
    - apply co_op; [apply IH; intros; apply Ef; right; assumption | rewrite Eo; exact Ho | exact Hk].
    - apply co_prov; [apply IH; intros; apply Ef; right; assumption | rewrite Ei; exact Hi].
    - apply co_spawn; [apply IH; intros; apply Ef; right; assumption|].
      intros fm Hm; rewrite (Ef m (or_introl eq_refl)) in Hm; exact (Hf fm Hm).
  Qed.

  Lemma epl_frame (γ γ' : State) c l :
    (forall t, oplog γ' t = oplog γ t) -> (forall p, inilog γ' p = inilog γ p) ->
    (forall m, In (USpawn Σ m) (acc_of l) -> fibers γ' m = fibers γ m) ->
    epl γ c l -> epl γ' c l.
  Proof.
    intros Eo Ei Ef; destruct l as [z|P acc w|acc w|acc w z]; cbn [Episode.epl acc_of] in *; auto;
      intros (evs & T & Co); exists evs; split;
      [ apply (tr_ext K_eq_dec Σ prog c (rho γ w)); [intros k; unfold Episode.rho; destruct (lookup_view _ _ _); auto|exact T]
      | exact (corr_frame γ γ' c w acc evs Eo Ei Ef Co)
      | apply (tr_ext K_eq_dec Σ prog c (rho γ w)); [intros k; unfold Episode.rho; destruct (lookup_view _ _ _); auto|exact T]
      | exact (corr_frame γ γ' c w acc evs Eo Ei Ef Co)].
  Qed.

  (** ** Replacing one fiber, keeping its accumulator *)
  Section Swap.
    Variables (γ : State) (n : nat) (f f' : Fiber).
    Hypothesis Hn : fibers γ n = Some f.
    Hypothesis Hpar : parent f = None.
    Hypothesis Hpar' : parent f' = None.
    Hypothesis Hdisp : disposed f' = disposed f.
    Hypothesis Hacc : acc_of (life f') = acc_of (life f).
    Hypothesis Hinst : is_installed (life f') = is_installed (life f).
    Hypothesis Hpv : cprovs (fcomp f') = cprovs (fcomp f).
    Hypothesis Hbd : cbody (fcomp f') = cbody (fcomp f).
    Hypothesis Hnosp : forall m, ~ In (USpawn Σ m) (acc_of (life f)).
    Hypothesis Hview : forall k p, In (k, p) (view_of (life f')) ->
      exists b, binds γ k = Some b /\ pid b = p /\ owner b <> n.
    Hypothesis Hkeys : is_installed (life f') = true -> map fst (view_of (life f')) = cdeps (fcomp f').

    Local Notation γ' := (set_fiber Σ γ n f').

    Lemma sw_fib m : fibers γ' m = if Nat.eqb m n then Some f' else fibers γ m.
    Proof. reflexivity. Qed.

    (** The new record is a root, or keeps the parent of the old one
        ([Ext/Par.v] swaps a child that way). Either way [wf_parent]
        holds: the parent's accumulator is untouched, and the parent is
        not [n] itself, since [f] holds no [USpawn]. *)
    Lemma sw_wf_par (Hpg : parent f' = None \/ parent f' = parent f) : WF γ -> WF γ'.
    Proof.
      intros W; split; cbn [set_fiber with_fibers Calculus.fibers Calculus.binds Calculus.next].
      - intros m fm; unfold fupd; destruct (Nat.eqb_spec m n) as [->|]; [intros _; exact (wf_names _ _ _ _ W n f Hn)|].
        apply (wf_names _ _ _ _ W).
      - apply (wf_pids _ _ _ _ W).
      - intros m fm x; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-] Hin; rewrite Hacc in Hin; exact (wf_spawn_lt _ _ _ _ W n f x Hn Hin).
        + apply (wf_spawn_lt _ _ _ _ W).
      - intros m fm q; unfold fupd; destruct (Nat.eqb_spec m n) as [->|Hmn].
        + intros [= <-] Hq; destruct Hpg as [Hp|Hp]; rewrite Hp in Hq; [discriminate|].
          destruct (wf_parent _ _ _ _ W n f q Hn Hq) as (fq & Hfq & Hi & Hin).
          destruct (Nat.eqb_spec q n) as [->|].
          * rewrite Hn in Hfq; injection Hfq as <-; exfalso; exact (Hnosp n Hin).
          * exists fq; auto.
        + intros Hm Hq; destruct (wf_parent _ _ _ _ W m fm q Hm Hq) as (fq & Hfq & Hi & Hin).
          destruct (Nat.eqb_spec q n) as [->|].
          * rewrite Hn in Hfq; injection Hfq as <-; exfalso; exact (Hnosp m Hin).
          * exists fq; auto.
      - intros m1 m2 f1 f2 Hne; unfold fupd.
        destruct (Nat.eqb_spec m1 n) as [->|], (Nat.eqb_spec m2 n) as [->|]; try contradiction.
        + intros [= <-] H2; unfold fprovs; rewrite Hpv; exact (wf_disjoint _ _ _ _ W n m2 f f2 Hne Hn H2).
        + intros H1 [= <-]; unfold fprovs; rewrite Hpv; exact (wf_disjoint _ _ _ _ W m1 n f1 f Hne H1 Hn).
        + apply (wf_disjoint _ _ _ _ W m1 m2 f1 f2 Hne).
      - intros m fm k p; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; apply Hview.
        + apply (wf_view _ _ _ _ W).
      - intros m fm; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; exact Hkeys.
        + apply (wf_view_keys _ _ _ _ W).
      - intros k b Hb; destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & Hi & Hk & Hin).
        unfold fupd; destruct (Nat.eqb_spec (owner b) n) as [E|].
        + rewrite E in Hfo; rewrite Hn in Hfo; injection Hfo as <-.
          exists f'; repeat split; [rewrite Hinst; exact Hi | unfold fprovs in *; rewrite Hpv; exact Hk
                                   | rewrite Hacc; exact Hin].
        + exists fo; auto.
      - intros m fm k p; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-] Hin; rewrite Hacc in Hin; exact (wf_uprov _ _ _ _ W n f k p Hn Hin).
        + apply (wf_uprov _ _ _ _ W).
      - intros m fm; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; rewrite Hacc; exact (wf_uprov_unique _ _ _ _ W n f Hn).
        + apply (wf_uprov_unique _ _ _ _ W).
    Qed.

    (** The same without [Hnosp]: a spawn item the record keeps is kept by
        [f'] too ([Hacc]), so its child's [wf_parent] finds [f'] in the
        place of [f] ([Ext/Catch.v] catches in a fiber with children). *)
    Lemma sw_wf_any (Hpg : parent f' = None \/ parent f' = parent f) : WF γ -> WF γ'.
    Proof.
      intros W; split; cbn [set_fiber with_fibers Calculus.fibers Calculus.binds Calculus.next].
      - intros m fm; unfold fupd; destruct (Nat.eqb_spec m n) as [->|]; [intros _; exact (wf_names _ _ _ _ W n f Hn)|].
        apply (wf_names _ _ _ _ W).
      - apply (wf_pids _ _ _ _ W).
      - intros m fm x; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-] Hin; rewrite Hacc in Hin; exact (wf_spawn_lt _ _ _ _ W n f x Hn Hin).
        + apply (wf_spawn_lt _ _ _ _ W).
      - intros m fm q; unfold fupd; destruct (Nat.eqb_spec m n) as [->|Hmn].
        + intros [= <-] Hq; destruct Hpg as [Hp|Hp]; rewrite Hp in Hq; [discriminate|].
          destruct (wf_parent _ _ _ _ W n f q Hn Hq) as (fq & Hfq & Hi & Hin).
          destruct (Nat.eqb_spec q n) as [->|].
          * rewrite Hn in Hfq; injection Hfq as <-.
            exists f'; split; [reflexivity | split; [rewrite Hinst; exact Hi | rewrite Hacc; exact Hin]].
          * exists fq; auto.
        + intros Hm Hq; destruct (wf_parent _ _ _ _ W m fm q Hm Hq) as (fq & Hfq & Hi & Hin).
          destruct (Nat.eqb_spec q n) as [->|].
          * rewrite Hn in Hfq; injection Hfq as <-.
            exists f'; split; [reflexivity | split; [rewrite Hinst; exact Hi | rewrite Hacc; exact Hin]].
          * exists fq; auto.
      - intros m1 m2 f1 f2 Hne; unfold fupd.
        destruct (Nat.eqb_spec m1 n) as [->|], (Nat.eqb_spec m2 n) as [->|]; try contradiction.
        + intros [= <-] H2; unfold fprovs; rewrite Hpv; exact (wf_disjoint _ _ _ _ W n m2 f f2 Hne Hn H2).
        + intros H1 [= <-]; unfold fprovs; rewrite Hpv; exact (wf_disjoint _ _ _ _ W m1 n f1 f Hne H1 Hn).
        + apply (wf_disjoint _ _ _ _ W m1 m2 f1 f2 Hne).
      - intros m fm k p; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; apply Hview.
        + apply (wf_view _ _ _ _ W).
      - intros m fm; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; exact Hkeys.
        + apply (wf_view_keys _ _ _ _ W).
      - intros k b Hb; destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & Hi & Hk & Hin).
        unfold fupd; destruct (Nat.eqb_spec (owner b) n) as [E|].
        + rewrite E in Hfo; rewrite Hn in Hfo; injection Hfo as <-.
          exists f'; repeat split; [rewrite Hinst; exact Hi | unfold fprovs in *; rewrite Hpv; exact Hk
                                   | rewrite Hacc; exact Hin].
        + exists fo; auto.
      - intros m fm k p; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-] Hin; rewrite Hacc in Hin; exact (wf_uprov _ _ _ _ W n f k p Hn Hin).
        + apply (wf_uprov _ _ _ _ W).
      - intros m fm; unfold fupd; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; rewrite Hacc; exact (wf_uprov_unique _ _ _ _ W n f Hn).
        + apply (wf_uprov_unique _ _ _ _ W).
    Qed.

    Lemma sw_wf : WF γ -> WF γ'.
    Proof. exact (sw_wf_par (or_introl Hpar')). Qed.

    Lemma sw_acc m fm : fibers γ' m = Some fm ->
      exists fm0, fibers γ m = Some fm0 /\ acc_of (life fm) = acc_of (life fm0) /\
        (m = n \/ fm = fm0).
    Proof.
      rewrite sw_fib; destruct (Nat.eqb_spec m n) as [->|].
      - intros [= <-]; exists f; auto.
      - intros H; exists fm; auto.
    Qed.

    Lemma sw_acc_back m fm0 : fibers γ m = Some fm0 ->
      exists fm, fibers γ' m = Some fm /\ acc_of (life fm) = acc_of (life fm0).
    Proof.
      rewrite sw_fib; destruct (Nat.eqb_spec m n) as [->|].
      - rewrite Hn; intros [= <-]; exists f'; auto.
      - intros H; exists fm0; auto.
    Qed.

    (** Nobody holds a spawn item for [n]: it is a root. *)
    Lemma sw_nochild : SpawnOwn Σ γ -> forall x fx, fibers γ x = Some fx -> ~ In (USpawn Σ n) (acc_of (life fx)).
    Proof. intros SO x fx Hx Hin; pose proof (SO x fx n f Hx Hin Hn) as E; rewrite Hpar in E; discriminate. Qed.

    Lemma sw_tinvw : TInvW K_eq_dec Σ prog γ ->
      (forall P acc w, life f' = Loading Σ P acc w -> Sub Σ P (cbody (fcomp f'))) ->
      TInvW K_eq_dec Σ prog γ'.
    Proof.
      intros [W Pv J2 SO] Hsub; split.
      - exact (sw_wf W).
      - split.
        + intros m fm; rewrite sw_fib; destruct (Nat.eqb_spec m n) as [->|].
          * intros [= <-]; split; [exact Hsub|].
            intros k p t g Hin; rewrite Hacc in Hin.
            destruct (proj2 (pv_fib Σ prog γ Pv n f Hn) k p t g Hin) as (Hp & Ht & a & s0 & s' & o & Ha & Hr).
            repeat split; auto; exists a, s0, s', o; rewrite Hbd; auto.
          * apply (pv_fib Σ prog γ Pv).
        + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
          destruct (sw_acc m1 f1 H1) as (f10 & H10 & E1 & _); destruct (sw_acc m2 f2 H2) as (f20 & H20 & E2 & _).
          rewrite E1 in I1; rewrite E2 in I2.
          exact (pv_tok Σ prog γ Pv m1 m2 f10 f20 k1 p1 g1 k2 p2 g2 t Hne H10 H20 I1 I2).
      - split.
        + exact (i2_pid Σ prog γ J2).
        + intros x fx m fm Hx Hin Hm.
          destruct (sw_acc x fx Hx) as (fx0 & Hx0 & Ex & [->|<-]); try rewrite Ex in Hin.
          { rewrite Hn in Hx0; injection Hx0 as <-; exfalso; exact (Hnosp m Hin). }
          rewrite sw_fib in Hm; destruct (Nat.eqb_spec m n) as [->|].
          { exfalso; exact (sw_nochild SO x fx Hx0 Hin). }
          exact (i2_spawn Σ prog γ J2 x fx m fm Hx0 Hin Hm).
      - intros x fx m fm Hx Hin Hm.
        destruct (sw_acc x fx Hx) as (fx0 & Hx0 & Ex & [->|<-]); try rewrite Ex in Hin.
        { rewrite Hn in Hx0; injection Hx0 as <-; exfalso; exact (Hnosp m Hin). }
        rewrite sw_fib in Hm; destruct (Nat.eqb_spec m n) as [->|].
        { exfalso; exact (sw_nochild SO x fx Hx0 Hin). }
        exact (SO x fx m fm Hx0 Hin Hm).
    Qed.

    Lemma sw_lb : LoadBound Σ Kb γ ->
      (forall P acc w, life f' = Loading Σ P acc w -> length acc <= Kb /\ Bounded Σ (Kb - length acc) P) ->
      LoadBound Σ Kb γ'.
    Proof.
      intros LB Hlb m fm P acc w; rewrite sw_fib; destruct (Nat.eqb_spec m n) as [->|].
      + intros [= <-]; apply Hlb.
      + apply LB.
    Qed.

    Lemma sw_ns : NoSpawnInv Σ γ -> NoSpawnInv Σ γ'.
    Proof.
      intros NS m fm x Hm; destruct (sw_acc m fm Hm) as (fm0 & H0 & E & _); rewrite E; exact (NS m fm0 x H0).
    Qed.

    Lemma sw_pi : ProvideInv Σ prog γ -> PIF Σ prog f' -> ProvideInv Σ prog γ'.
    Proof.
      intros PI Hp m fm; rewrite sw_fib; destruct (Nat.eqb_spec m n) as [->|]; [intros [= <-]; exact Hp | apply PI].
    Qed.

    Lemma sw_item k p t : Item Σ γ' k p t <-> Item Σ γ k p t.
    Proof.
      unfold Item, uacc; split; intros (m & fm & g & Hm & I).
      - destruct (sw_acc m fm Hm) as (fm0 & H0 & E & _); rewrite E in I; exists m, fm0, g; auto.
      - destruct (sw_acc_back m fm Hm) as (fm1 & H1 & E); rewrite <- E in I; exists m, fm1, g; auto.
    Qed.

    Lemma sw_sinv : SInv K_eq_dec Σ prog γ ->
      (forall P acc w, life f' = Loading Σ P acc w -> Sub Σ P (cbody (fcomp f'))) ->
      PIF Σ prog f' -> SInv K_eq_dec Σ prog γ'.
    Proof.
      intros [[T PI] G I] Hsub Hp.
      split; [split| |].
      - exact (sw_tinvw T Hsub).
      - exact (sw_pi PI Hp).
      - intros m fm; rewrite sw_fib; destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; pose proof (G n f Hn) as Gf; unfold GF, uacc in *; rewrite Hacc, Hbd; exact Gf.
        + intros Hm; exact (G m fm Hm).
      - intros k b Hb; destruct (I k b Hb) as (s0 & L & s1 & Hi & [HS HL] & Rp & Es).
        exists s0, L, s1; split; [exact Hi|]; split; [split; [exact HS|]|split; assumption].
        intros a t; split.
        + intros HIn; apply HL in HIn as [Hi1 Ho]; split; [apply sw_item; exact Hi1 | exact Ho].
        + intros [Hi1 Ho]; apply HL; split; [apply sw_item; exact Hi1 | exact Ho].
    Qed.

    Lemma sw_pinv : PInv K_eq_dec Σ prog γ ->
      (forall P acc w, life f' = Loading Σ P acc w -> Sub Σ P (cbody (fcomp f'))) ->
      PIF Σ prog f' -> epl γ (fcomp f') (life f') ->
      PInv K_eq_dec Σ prog γ'.
    Proof.
      intros [SI E] Hsub Hp He.
      pose proof (tw_so _ _ _ _ (c0_t _ _ _ _ (s_c _ _ _ _ SI))) as SO.
      split; [exact (sw_sinv SI Hsub Hp)|].
      intros m fm; rewrite sw_fib; destruct (Nat.eqb_spec m n) as [->|Hmn].
        + intros [= <-]; apply (epl_frame γ); auto.
          intros x Hx; rewrite Hacc in Hx; exfalso; exact (Hnosp x Hx).
        + intros Hm; apply (epl_frame γ); auto; [|exact (E m fm Hm)].
          intros x Hx; rewrite sw_fib; destruct (Nat.eqb_spec x n) as [->|]; [|reflexivity].
          exfalso; exact (sw_nochild SO m fm Hm Hx).
    Qed.
    Lemma sw_main : TInvW K_eq_dec Σ prog γ ->
      (forall P acc w, life f' = Loading Σ P acc w -> Sub Σ P (cbody (fcomp f'))) ->
      PIF Σ prog f' -> (PInv K_eq_dec Σ prog γ -> epl γ (fcomp f') (life f')) ->
      TInvW K_eq_dec Σ prog γ' /\ (ProvideInv Σ prog γ -> ProvideInv Σ prog γ') /\
      (NoSpawnInv Σ γ -> NoSpawnInv Σ γ') /\ (PInv K_eq_dec Σ prog γ -> PInv K_eq_dec Σ prog γ') /\
      (SInv K_eq_dec Σ prog γ -> SInv K_eq_dec Σ prog γ').
    Proof.
      intros T Hsub Hp He; split; [exact (sw_tinvw T Hsub)|]; split; [|split; [|split]].
      - intros PI; exact (sw_pi PI Hp).
      - exact sw_ns.
      - intros PV; exact (sw_pinv PV Hsub Hp (He PV)).
      - intros SI; exact (sw_sinv SI Hsub Hp).
    Qed.
  End Swap.
  (** ** Dropping keys from a view, and traces under fewer dependencies *)
  Lemma kmem_iff k l : kmem k l = true <-> In k l.
  Proof.
    unfold Calculus.kmem; rewrite existsb_exists; split.
    - intros (k' & Hin & E); unfold keqb in E; destruct (K_eq_dec k k') as [->|]; [exact Hin | discriminate].
    - intros Hin; exists k; split; [exact Hin|]; unfold keqb; destruct (K_eq_dec k k); [reflexivity | contradiction].
  Qed.

  Lemma map_fst_wdrop ks w : map fst (wdrop ks w) = kdrop ks (map fst w).
  Proof.
    induction w as [|[k p] w IH]; [reflexivity|]; cbn.
    destruct (negb (kmem k ks)); cbn; [f_equal|]; exact IH.
  Qed.

  Lemma in_wdrop ks w k p : In (k, p) (wdrop ks w) <-> In (k, p) w /\ kmem k ks = false.
  Proof.
    unfold wdrop; rewrite filter_In; cbn; split; intros [H E]; split; auto;
      destruct (kmem k ks); auto; discriminate.
  Qed.

  Lemma in_kdrop ks l k : In k (kdrop ks l) <-> In k l /\ kmem k ks = false.
  Proof.
    unfold kdrop; rewrite filter_In; split; intros [H E]; split; auto;
      destruct (kmem k ks); auto; discriminate.
  Qed.

  Lemma lookup_wdrop ks w k : kmem k ks = false ->
    lookup_view K_eq_dec k (wdrop ks w) = lookup_view K_eq_dec k w.
  Proof.
    intros Hk; induction w as [|[k' p] w IH]; [reflexivity|]; cbn.
    destruct (kmem k' ks) eqn:E; cbn.
    - unfold keqb; destruct (K_eq_dec k k') as [->|]; [congruence | exact IH].
    - unfold keqb; destruct (K_eq_dec k k'); [reflexivity | exact IH].
  Qed.

  Lemma corr_len γ c w acc evs : Corr γ c w acc evs -> length acc = length evs.
  Proof. intros H; induction H; cbn; congruence. Qed.

  Local Ltac fin :=
    match goal with
    | E : Datatypes.S ?j = Kb - length ?e |- _ =>
        cbn [length]; split; [lia|]; replace (Kb - Datatypes.S (length e)) with j by lia; auto
    | E : Kb - length ?e = Datatypes.S ?j |- _ =>
        cbn [length]; split; [lia|]; replace (Kb - Datatypes.S (length e)) with j by lia; auto
    end.

  Lemma tr_bounded c ρ evs P : Bounded Σ Kb (cbody c) -> Tr c ρ evs P ->
    length evs <= Kb /\ Bounded Σ (Kb - length evs) P.
  Proof.
    intros HB H; induction H as [|evs k a κ s0 s1 s' g o T IH R Rp X|evs k s0 P T IH|evs c' P T IH].
    - cbn; rewrite Nat.sub_0_r; split; [lia | exact HB].
    - destruct IH as [L B]; inversion B; subst; fin.
    - destruct IH as [L B]; inversion B; subst; fin.
    - destruct IH as [L B]; inversion B; subst; fin.
  Qed.

  (** A trace of [drop c ks] that touches only kept keys is a trace of [c]
      under any view agreeing on them. *)
  Lemma tr_widen γ c ks t P acc evs :
    Tr (drop c ks) (rho γ (wdrop ks t)) evs P ->
    Corr γ (drop c ks) (wdrop ks t) acc evs ->
    (forall k p, ~ In (UProv Σ k p) acc) -> (forall m, ~ In (USpawn Σ m) acc) ->
    Tr c (rho γ t) evs P /\ Corr γ c t acc evs.
  Proof.
    intros H; revert acc; induction H as [|evs k a κ s0 s1 s' g o T IH R Rp X|evs k s0 P T IH|evs c' P T IH];
      intros acc Co NP NS.
    - inversion Co; subst; rewrite Hbody; split; constructor.
    - inversion Co as [|k' p t' g' a' acc' evs' Co' Ho Hk| |]; subst.
      assert (NP' : forall k p, ~ In (UProv Σ k p) acc') by (intros k1 p1 Hin; exact (NP k1 p1 (or_intror Hin))).
      assert (NS' : forall m, ~ In (USpawn Σ m) acc') by (intros m Hin; exact (NS m (or_intror Hin))).
      destruct (IH acc' Co' NP' NS') as [T' C'].
      destruct (kmem k (cdeps (drop c ks))) eqn:Ek; [|exfalso; exact (NP' k p Hk)].
      rewrite Hdeps in Ek; apply kmem_iff, in_kdrop in Ek as [Hk1 Hk2].
      assert (Ec : kmem k (cdeps c) = true) by (apply kmem_iff; exact Hk1).
      split.
      + eapply tr_op; [exact T' | | exact Rp | exact X].
        unfold resolveI in *; rewrite Ec; rewrite Hdeps in R.
        assert (Ed : kmem k (kdrop ks (cdeps c)) = true) by (apply kmem_iff, in_kdrop; auto).
        rewrite Ed in R; unfold Episode.rho in *; rewrite lookup_wdrop in R by exact Hk2; exact R.
      + apply co_op; [exact C' | exact Ho|]; rewrite Ec; rewrite lookup_wdrop in Hk by exact Hk2; exact Hk.
    - inversion Co; subst; exfalso; eapply NP; left; reflexivity.
    - inversion Co; subst; exfalso; eapply NS; left; reflexivity.
  Qed.

  (** ** Phases and steps *)
  Inductive Phase : Type :=
  | PRun
  | PRew (ks : list K)
  | PWait (c : C) (ks : list K)
  | PGive (c : C).

  Definition Ph : Type := nat -> Phase.
  Definition phset (ph : Ph) (n : nat) (x : Phase) : Ph := fun m => if Nat.eqb m n then x else ph m.

  Definition NoSp (acc : list Undo) : Prop := forall m, ~ In (USpawn Σ m) acc.

  (** The items a rewind keeps: operations on keys outside [ks]. *)
  Definition Kept (ks : list K) (acc : list Undo) : Prop :=
    forall u, In u acc -> exists k p t g, u = UOp Σ k p t g /\ kmem k ks = false.

  (** No provide item: a rewind keeps none ([Kept]), so a waiting or
      giving-up fiber holds no binding ([noup_owner]) and its undos are
      never [held]. *)
  Definition NoUP (acc : list Undo) : Prop := forall k p, ~ In (UProv Σ k p) acc.

  (** The program of [c] provides each key of [c] on every path to [Done]
      (the core's [Total], for one component). [es_rewind] asks it of the
      rewinding fiber: a fiber that provides nothing has it trivially. *)
  Definition TotF (c : C) : Prop := forall k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).

  (** What a waiting fiber knows of its provisions: none is held, and the
      program it resumes still provides each key on every path. *)
  Definition PvW (c : C) (P : Prog) (acc : list Undo) : Prop :=
    TotF c /\ NoUP acc /\ (forall k, In k (cprovs c) -> AllDoneProv Σ k P).
  Definition PvG (c : C) (acc : list Undo) : Prop := TotF c /\ NoUP acc.

  Lemma kept_noup ks acc : Kept ks acc -> NoUP acc.
  Proof. intros H k p Hin; destruct (H _ Hin) as (k' & p' & t & g & E & _); discriminate. Qed.

  Lemma kept_nosp ks acc : Kept ks acc -> NoSp acc.
  Proof. intros H m Hin; destruct (H _ Hin) as (k' & p' & t & g & E & _); discriminate. Qed.

  (** Along a trace that matches the items, every path from where it ends
      still provides a key the body provides on every path, unless the
      trace passed that provide, whose item is then kept. *)
  Lemma tr_pif γ c ρ w evs P acc k : Tr c ρ evs P -> Corr γ c w acc evs ->
    AllDoneProv Σ k (cbody c) -> (exists p, In (UProv Σ k p) acc) \/ AllDoneProv Σ k P.
  Proof.
    intros T; revert acc; induction T as [|evs k' a κ s0 s1 s' g o T IH R Rp X|evs k' s P T IH|evs c' P T IH];
      intros acc Co A; [right; exact A| | |].
    - inversion Co as [|k1 p1 t1 g1 a1 acc0 evs0 Co0 Ho Hk| |]; subst.
      destruct (IH acc0 Co0 A) as [[p Hp]|A']; [left; exists p; right; exact Hp|].
      right; inversion A'; subst; auto.
    - inversion Co as [| |k1 p1 s1 acc0 evs0 Co0 Hi|]; subst.
      destruct (IH acc0 Co0 A) as [[p Hp]|A']; [left; exists p; right; exact Hp|].
      inversion A'; subst; [left; exists p1; left; reflexivity | right; assumption].
    - inversion Co as [| | |m1 c1 acc0 evs0 Co0 Hf]; subst.
      destruct (IH acc0 Co0 A) as [[p Hp]|A']; [left; exists p; right; exact Hp|].
      right; inversion A'; subst; assumption.
  Qed.

  (** The program a rewind resumes still provides each key on every path. *)
  Lemma kept_adp γ c c0 ρ w ks acc evs P : cbody c = cbody c0 -> TotF c0 -> Kept ks acc ->
    Tr c ρ evs P -> Corr γ c w acc evs -> forall k, In k (cprovs c0) -> AllDoneProv Σ k P.
  Proof.
    intros Eb Tc HKp T Co k Hk.
    destruct (tr_pif γ c ρ w evs P acc k T Co) as [[p Hp]|A]; [rewrite Eb; exact (Tc k Hk)| |exact A].
    exfalso; exact (kept_noup ks acc HKp k p Hp).
  Qed.

  (** A fiber with no provide item owns no binding. *)
  Lemma noup_owner γ n f k b : WF γ -> fibers γ n = Some f -> NoUP (acc_of (life f)) ->
    binds γ k = Some b -> owner b <> n.
  Proof.
    intros W Hn NU Hb Ho.
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & _ & Hu).
    rewrite Ho, Hn in Hfo; injection Hfo as <-; exact (NU k (pid b) Hu).
  Qed.

  Lemma totf_drop c ks : TotF c -> TotF (drop c ks).
  Proof. intros H k Hk; rewrite Hbody; rewrite Hprovs in Hk; exact (H k Hk). Qed.

  Definition orch_ok (ph : Ph) (ℓ : @Label C) : Prop :=
    match ℓ with
    | OInsert _ | ODispose _ => True
    | OReset n | OReact n _ | ORestart n => ph n = PRun
    | _ => False
    end.

  (** [EStep true]: lifecycle steps, orchestration and rewinds; [EStep false]:
      the same without orchestration, the counterpart of [Confluence.LRun]. *)
  Inductive EStep (orch : bool) : State -> Ph -> State -> Ph -> Prop :=
  | es_run γ ph n ℓ γ' :
      ph n = PRun -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> EStep orch γ ph γ' ph
  | es_orch γ ph ℓ γ' :
      orch = true -> orch_ok ph ℓ -> step γ ℓ = Some γ' -> EStep orch γ ph γ' ph
  | es_rewind γ ph n f ks γ' :
      fibers γ n = Some f -> ph n = PRun -> parent f = None -> TotF (fcomp f) ->
      (step γ (LDivert n) = Some γ' \/ step γ (LLeave n) = Some γ') ->
      EStep orch γ ph γ' (phset ph n (PRew ks))
  | es_undo γ ph n γ' :
      ((exists ks, ph n = PRew ks) \/ (exists c, ph n = PGive c)) ->
      step γ (LUndo n) = Some γ' -> EStep orch γ ph γ' ph
  | es_rew_unloaded γ ph n ks γ' :
      ph n = PRew ks -> step γ (LUnloaded n) = Some γ' -> EStep orch γ ph γ' (phset ph n PRun)
  | es_done γ ph n f ks acc w P :
      fibers γ n = Some f -> ph n = PRew ks -> life f = Unloading Σ acc w None -> Kept ks acc ->
      (exists evs, Tr (drop (fcomp f) ks) (rho γ (wdrop ks w)) evs P /\
                   Corr γ (drop (fcomp f) ks) (wdrop ks w) acc evs) ->
      EStep orch γ ph
        (set_fiber Σ γ n (mkFiber Σ (drop (fcomp f) ks) (parent f) (disposed f) (Loading Σ P acc (wdrop ks w))))
        (phset ph n (PWait (fcomp f) ks))
  | es_resume γ ph n f c ks P acc w t :
      fibers γ n = Some f -> ph n = PWait c ks -> life f = Loading Σ P acc w -> disposed f = false ->
      resolve Σ γ (cdeps c) = Some t -> wdrop ks t = w ->
      EStep orch γ ph (set_fiber Σ γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))) (phset ph n PRun)
  | es_give γ ph n c ks γ' :
      ph n = PWait c ks -> (step γ (ORestart n) = Some γ' \/ step γ (LDivert n) = Some γ') ->
      EStep orch γ ph γ' (phset ph n (PGive c))
  | es_deeper γ ph n f c ks ks' acc w P :
      fibers γ n = Some f -> ph n = PGive c -> fcomp f = drop c ks ->
      life f = Unloading Σ acc w None -> Kept ks' acc ->
      ks' <> [] -> (forall k, In k ks' -> In k (cdeps c) /\ kmem k ks = false) ->
      (exists evs, Tr (drop c (ks ++ ks')) (rho γ (wdrop ks' w)) evs P /\
                   Corr γ (drop c (ks ++ ks')) (wdrop ks' w) acc evs) ->
      EStep orch γ ph
        (set_fiber Σ γ n (mkFiber Σ (drop c (ks ++ ks')) (parent f) (disposed f) (Loading Σ P acc (wdrop ks' w))))
        (phset ph n (PWait c (ks ++ ks')))
  | es_unloaded γ ph n c γ1 f1 :
      ph n = PGive c -> step γ (LUnloaded n) = Some γ1 -> fibers γ1 n = Some f1 ->
      EStep orch γ ph (set_fiber Σ γ1 n (mkFiber Σ c (parent f1) (disposed f1) (life f1))) (phset ph n PRun)
  | es_retire γ ph n ks γ' :
      ph n = PRew ks -> step γ (LRetireChild n) = Some γ' -> EStep orch γ ph γ' ph.

  Inductive ERun (orch : bool) : State -> Ph -> State -> Ph -> Prop :=
  | er_nil γ ph : ERun orch γ ph γ ph
  | er_cons γ ph γ1 ph1 γ2 ph2 : EStep orch γ ph γ1 ph1 -> ERun orch γ1 ph1 γ2 ph2 -> ERun orch γ ph γ2 ph2.

  Definition AllRun (ph : Ph) : Prop := forall m, ph m = PRun.

  (** ** Shapes of the core steps a rewinding fiber takes *)
  Lemma divert_shape γ γ' n f : step γ (LDivert n) = Some γ' -> fibers γ n = Some f ->
    exists P acc w, life f = Loading Σ P acc w /\ γ' = set_life Σ γ n f (Unloading Σ acc w None).
  Proof.
    cbn [Calculus.step]; intros H Hn; rewrite Hn in H.
    destruct (life f) as [z|P acc w|acc w|acc w z]; try discriminate.
    destruct (target_is _ _ _ _ _); [discriminate|]; injection H as <-; eauto.
  Qed.

  Lemma leave_shape γ γ' n f : step γ (LLeave n) = Some γ' -> fibers γ n = Some f ->
    exists acc w, life f = Active Σ acc w /\ γ' = set_life Σ γ n f (Unloading Σ acc w None).
  Proof.
    cbn [Calculus.step]; intros H Hn; rewrite Hn in H.
    destruct (life f) as [z|P acc w|acc w|acc w z]; try discriminate.
    destruct (target_is _ _ _ _ _); [discriminate|]; injection H as <-; eauto.
  Qed.

  Lemma unloaded_shape γ γ' n f : step γ (LUnloaded n) = Some γ' -> fibers γ n = Some f ->
    exists w z, life f = Unloading Σ [] w z /\ γ' = set_life Σ γ n f (Inactive Σ z).
  Proof.
    cbn [Calculus.step]; intros H Hn; rewrite Hn in H.
    destruct (life f) as [z|P acc w|acc w|acc w z]; try discriminate.
    destruct acc; [|discriminate]; injection H as <-; eauto.
  Qed.

  Lemma undo_shape γ γ' n f : step γ (LUndo n) = Some γ' -> fibers γ n = Some f ->
    exists u acc w z, life f = Unloading Σ (u :: acc) w z /\
      fibers γ' n = Some (mkFiber Σ (fcomp f) (parent f) (disposed f) (Unloading Σ acc w z)) /\
      (forall m, m <> n -> fibers γ' m = fibers γ m).
  Proof.
    cbn [Calculus.step]; intros H Hn; rewrite Hn in H.
    destruct (life f) as [z|P acc w|acc w|acc w z]; try discriminate.
    destruct acc as [|u acc]; [discriminate|].
    destruct (held _ _ _ _); [discriminate|].
    exists u, acc, w, z; split; [reflexivity|].
    assert (G : forall γ1, fibers γ1 = fibers γ -> Some (set_life Σ γ1 n f (Unloading Σ acc w z)) = Some γ' ->
      fibers γ' n = Some (mkFiber Σ (fcomp f) (parent f) (disposed f) (Unloading Σ acc w z)) /\
      (forall m, m <> n -> fibers γ' m = fibers γ m)).
    { intros γ1 E [= <-]; split; [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|].
      intros m Hm; rewrite fibers_set_life; apply Nat.eqb_neq in Hm; rewrite Hm, E; reflexivity. }
    unfold undo_step in H; destruct u as [k p t g|k p|m].
    - destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; (eapply G; [|exact H]; reflexivity).
    - destruct (relied _ _ _ _); [discriminate|].
      destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; (eapply G; [|exact H]; reflexivity).
    - destruct (fibers γ m); [discriminate | eapply G; [|exact H]; reflexivity].
  Qed.
  (** ** The phase invariant *)
  Definition PhF (x : Phase) (fo : option Fiber) : Prop :=
    match x with
    | PRun => True
    | PRew ks => exists f acc w, fo = Some f /\ parent f = None /\ TotF (fcomp f) /\
                   life f = Unloading Σ acc w None
    | PWait c ks => exists f P acc w, fo = Some f /\ parent f = None /\ PvW c P acc /\
                   fcomp f = drop c ks /\ life f = Loading Σ P acc w /\ NoSp acc
    | PGive c => exists f ks acc w z, fo = Some f /\ parent f = None /\ fcomp f = drop c ks /\
                   life f = Unloading Σ acc w z /\ NoSp acc /\ PvG c acc
    end.

  Record PhI (γ : State) (ph : Ph) : Prop := {
    ph_none : forall m, fibers γ m = None -> ph m = PRun;
    ph_f : forall m, PhF (ph m) (fibers γ m)
  }.

  Lemma phi_init (γ : State) : PhI γ (fun _ => PRun).
  Proof. split; intros; cbn; auto. Qed.

  Lemma phf_disp x f d : PhF x (Some f) -> PhF x (Some (mkFiber Σ (fcomp f) (parent f) d (life f))).
  Proof.
    destruct x as [|ks|c ks|c]; cbn; auto.
    - intros (f' & acc & w & [= <-] & H); exists (mkFiber Σ (fcomp f) (parent f) d (life f)), acc, w; cbn; auto.
    - intros (f' & P & acc & w & [= <-] & H); exists (mkFiber Σ (fcomp f) (parent f) d (life f)), P, acc, w; cbn; auto.
    - intros (f' & ks & acc & w & z & [= <-] & H); exists (mkFiber Σ (fcomp f) (parent f) d (life f)), ks, acc, w, z; cbn; auto.
  Qed.

  Definition Frame (γ γ' : State) (n : nat) : Prop :=
    forall m, m <> n -> fibers γ' m = fibers γ m \/
      (exists fm d, fibers γ m = Some fm /\ fibers γ' m = Some (mkFiber Σ (fcomp fm) (parent fm) d (life fm))) \/
      fibers γ m = None.

  Lemma phi_frame γ γ' ph ph' n :
    PhI γ ph -> Frame γ γ' n -> (forall m, m <> n -> ph' m = ph m) ->
    (fibers γ' n = None -> ph' n = PRun) -> PhF (ph' n) (fibers γ' n) -> PhI γ' ph'.
  Proof.
    intros [N F] Fr E Hn Hf; split.
    - intros m Hm; destruct (Nat.eq_dec m n) as [->|Hne]; [exact (Hn Hm)|].
      rewrite (E m Hne); destruct (Fr m Hne) as [E'|[(fm & d & H1 & H2)|E']].
      + rewrite E' in Hm; exact (N m Hm).
      + congruence.
      + exact (N m E').
    - intros m; destruct (Nat.eq_dec m n) as [->|Hne]; [exact Hf|].
      rewrite (E m Hne); destruct (Fr m Hne) as [E'|[(fm & d & H1 & H2)|E']].
      + rewrite E'; apply F.
      + rewrite H2; apply phf_disp; rewrite <- H1; apply F.
      + rewrite (N m E'); exact I.
  Qed.

  Lemma frame_set_fiber γ n f : Frame γ (set_fiber Σ γ n f) n.
  Proof. intros m Hm; left; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity. Qed.

  Lemma frame_set_life γ n f l : Frame γ (set_life Σ γ n f l) n.
  Proof. apply frame_set_fiber. Qed.

  Local Ltac other :=
    let m := fresh "m" in let Hm := fresh "Hm" in
    solve [intros m Hm; left; cbn;
           repeat (unfold fupd; cbn);
           apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity].

  (** A lifecycle step of [n] leaves the other fibers alone, except that a
      retired child gets its disposed flag set. Only [WF] is needed (no
      rank): [Frame] says nothing about [n] itself. *)
  Lemma frame_lc γ γ' n (ℓ : @Label C) : WF γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> Frame γ γ' n.
  Proof.
    intros W Hin H.
    cbn in Hin; repeat (destruct Hin as [<-|Hin]); [| | | | | | | | destruct Hin];
      cbn [Calculus.step] in H; destruct (fibers γ n) as [fn|] eqn:Hn; try discriminate.
    - (* LBegin *)
      destruct (life fn) as [[z|]| | |]; try discriminate; destruct (target γ n); try discriminate.
      injection H as <-; other.
    - (* LStep *)
      destruct (life fn) as [|P acc w| |]; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n P w); [|discriminate]; injection H as <-.
      unfold load_step; destruct P;
        repeat match goal with
               | |- context [if ?b then _ else _] => destruct b
               | |- context [match ?x with _ => _ end] => destruct x
               end; try other.
      (* the spawn branch: a new fiber at [next γ], which was free *)
      intros m1 Hm1; cbn; unfold fupd; apply Nat.eqb_neq in Hm1 as Hm'; rewrite Hm'.
      destruct (Nat.eqb_spec m1 (next γ)) as [->|]; [right; right|left; reflexivity].
      destruct (fibers γ (next γ)) as [fx|] eqn:E; [|reflexivity].
      pose proof (wf_names _ _ _ _ W _ _ E); lia.
    - (* LDivert *)
      destruct (life fn); try discriminate; destruct (target_is _ _ _ _ _); try discriminate; injection H as <-; other.
    - (* LLeave *)
      destruct (life fn); try discriminate; destruct (target_is _ _ _ _ _); try discriminate; injection H as <-; other.
    - (* LUndo *)
      destruct (life fn) as [| | |[|u acc] w z]; try discriminate.
      destruct (held _ _ _ _); [discriminate|].
      unfold undo_step in H; destruct u as [k p t g|k p|m0].
      + destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; injection H as <-; other.
      + destruct (relied _ _ _ _); [discriminate|].
        destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; injection H as <-; other.
      + destruct (fibers γ m0); [discriminate|]; injection H as <-; other.
    - (* LRetireChild: the child only changes its disposed flag *)
      destruct (life fn) as [| | |[|[k p t g|k p|mm] acc] w z]; try discriminate.
      destruct (fibers γ mm) as [g|] eqn:Hg; [|discriminate].
      destruct (_ || _); [discriminate|]; injection H as <-.
      intros m Hm; cbn; unfold fupd; destruct (Nat.eqb_spec m mm) as [->|].
      + right; left; exists g, true; split; [exact Hg | reflexivity].
      + left; reflexivity.
    - (* LUnloaded *)
      destruct (life fn) as [| | |[|u acc] w z]; try discriminate; injection H as <-; other.
    - (* LRemove *)
      destruct (life fn); try discriminate; destruct (_ && _); [|discriminate]; injection H as <-; other.
  Qed.

  Lemma phi_step b γ ph γ' ph' :
    WF γ -> PhI γ ph -> EStep b γ ph γ' ph' -> PhI γ' ph'.
  Proof.
    intros W PI H.
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv H
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HK Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp H|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H].
    - apply (phi_frame γ γ' ph ph n PI (frame_lc γ γ' n ℓ W Hin H)); auto.
      rewrite Hp; cbn; auto.
    - destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [orch_ok] in Ho; try contradiction.
      + cbn [Calculus.step] in H; destruct (conflict _ _ _ _ _); [discriminate|]; injection H as <-.
        assert (Ef : ph (next γ) = PRun).
        { apply (ph_none _ _ PI); destruct (fibers γ (next γ)) as [fx|] eqn:E; [|reflexivity].
          pose proof (wf_names _ _ _ _ W _ _ E); lia. }
        apply (phi_frame γ _ ph ph (next γ) PI).
        * intros m Hm; left; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
        * reflexivity.
        * intros _; exact Ef.
        * rewrite Ef; exact I.
      + cbn [Calculus.step] in H; destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate]; injection H as <-.
        apply (phi_frame γ _ ph ph x PI (frame_set_fiber _ _ _)); auto.
        * cbn; unfold fupd; rewrite Nat.eqb_refl; discriminate.
        * cbn; unfold fupd; rewrite Nat.eqb_refl; apply phf_disp; rewrite <- Hx; apply (ph_f _ _ PI).
      + cbn [Calculus.step] in H; destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
        destruct (life fx) as [[z|]| | |]; try discriminate; injection H as <-.
        apply (phi_frame γ _ ph ph x PI (frame_set_life _ _ _ _)); auto; rewrite Ho; cbn; auto.
      + cbn [Calculus.step] in H; destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
        destruct (life fx) as [| |acc w|]; try discriminate.
        destruct (nth_error _ _) as [c|]; [|discriminate].
        destruct (disposed fx || conflict _ _ _ _ c); [discriminate|]; injection H as <-.
        apply (phi_frame γ _ ph ph x PI); auto; [|rewrite Ho; cbn; auto].
        intros m Hm; rewrite fibers_set_life; apply Nat.eqb_neq in Hm as Hm'; rewrite Hm'; cbn; unfold fupd.
        destruct (Nat.eqb_spec m (next γ)) as [->|]; [right; right|left; reflexivity].
        destruct (fibers γ (next γ)) as [fy|] eqn:E; [|reflexivity].
        pose proof (wf_names _ _ _ _ W _ _ E); lia.
      + destruct (restart_shape _ _ _ γ γ' x H) as (fx & acc & w & Hx & _ & _ & ->).
        apply (phi_frame γ _ ph ph x PI (frame_set_life _ _ _ _)); auto; rewrite Ho; cbn; auto.
    - assert (Hγ : γ' = set_life Σ γ n f (Unloading Σ (acc_of (life f)) (view_of (life f)) None)).
      { destruct H as [H|H]; [destruct (divert_shape γ γ' n f H Hn) as (P & acc & w & Hl & ->)
                             | destruct (leave_shape γ γ' n f H Hn) as (acc & w & Hl & ->)]; rewrite Hl; reflexivity. }
      subst γ'; apply (phi_frame γ _ ph _ n PI (frame_set_life _ _ _ _)).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + rewrite fibers_set_life, Nat.eqb_refl; discriminate.
      + unfold phset; rewrite Nat.eqb_refl, fibers_set_life, Nat.eqb_refl; cbn.
        eexists _, _, _; split; [reflexivity|]; cbn; auto.
    - destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      destruct (undo_shape γ γ' n f H Hn) as (u & acc & w & z & Hl & Hn' & Ho).
      apply (phi_frame γ γ' ph ph n PI); auto.
      + intros m Hm; left; exact (Ho m Hm).
      + congruence.
      + rewrite Hn'; pose proof (ph_f _ _ PI n) as F; rewrite Hn in F.
        destruct Hp as [[ks Hp]|[c Hp]]; rewrite Hp in F |- *; cbn in F |- *.
        * destruct F as (f' & acc' & w' & [= <-] & Hpar & Hpv & Hl').
          rewrite Hl in Hl'; injection Hl' as <- <- ->.
          eexists _, acc, w; split; [reflexivity|]; cbn; repeat split; auto.
        * destruct F as (f' & ks & acc' & w' & z' & [= <-] & Hpar & Hc & Hl' & Hns & Hpc).
          rewrite Hl in Hl'; injection Hl' as <- <- ->.
          destruct Hpc as [Tc Nc].
          eexists _, ks, acc, w, _; split; [reflexivity|]; cbn; split; [exact Hpar|]; split; [exact Hc|].
          split; [reflexivity|]; split; [intros m Hm; exact (Hns m (or_intror Hm))|].
          split; [exact Tc | intros k p Hin; exact (Nc k p (or_intror Hin))].
    - destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      destruct (unloaded_shape γ γ' n f H Hn) as (w & z & Hl & ->).
      apply (phi_frame γ _ ph _ n PI (frame_set_life _ _ _ _)).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + unfold phset; rewrite Nat.eqb_refl; auto.
      + unfold phset; rewrite Nat.eqb_refl; cbn; auto.
    - apply (phi_frame γ _ ph _ n PI (frame_set_fiber _ _ _)).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + cbn; unfold fupd; rewrite Nat.eqb_refl; discriminate.
      + unfold phset; rewrite Nat.eqb_refl; cbn; unfold fupd; rewrite Nat.eqb_refl.
        pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
        destruct F as (f' & acc' & w' & [= <-] & Hpar & Hpv & Hl').
        rewrite Hl in Hl'; injection Hl' as <- <-.
        destruct Htr as (evs & Htr & Hco).
        eexists _, P, acc, (wdrop ks w); split; [reflexivity|]; cbn; split; [exact Hpar|]; split.
        { split; [exact Hpv|]; split; [exact (kept_noup ks acc HK)|].
          exact (kept_adp γ _ (fcomp f) _ _ ks acc evs P (Hbody _ _) Hpv HK Htr Hco). }
        repeat split; auto; exact (kept_nosp ks acc HK).
    - apply (phi_frame γ _ ph _ n PI (frame_set_fiber _ _ _)).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + unfold phset; rewrite Nat.eqb_refl; auto.
      + unfold phset; rewrite Nat.eqb_refl; cbn; auto.
    - pose proof (ph_f _ _ PI n) as F; rewrite Hp in F; cbn in F.
      destruct F as (f & P & acc & w & Hn & Hpar & Hpv & Hc & Hl & Hns).
      assert (Hγ : γ' = set_life Σ γ n f (Unloading Σ acc w None)).
      { destruct H as [H|H].
        - destruct (restart_shape _ _ _ γ γ' n H) as (f' & acc' & w' & Hn' & _ & [P' [Hl'|Hl']] & ->);
            rewrite Hn in Hn'; injection Hn' as <-; rewrite Hl in Hl'; [injection Hl' as _ <- <-; reflexivity | discriminate].
        - destruct (divert_shape γ γ' n f H Hn) as (P' & acc' & w' & Hl' & ->).
          rewrite Hl in Hl'; injection Hl' as _ <- <-; reflexivity. }
      destruct Hpv as (Tc & Nc & _).
      subst γ'; apply (phi_frame γ _ ph _ n PI (frame_set_life _ _ _ _)).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + rewrite fibers_set_life, Nat.eqb_refl; discriminate.
      + unfold phset; rewrite Nat.eqb_refl, fibers_set_life, Nat.eqb_refl; cbn.
        eexists _, ks, acc, w, None; split; [reflexivity|]; cbn; repeat split; auto.
    - apply (phi_frame γ _ ph _ n PI (frame_set_fiber _ _ _)).
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + cbn; unfold fupd; rewrite Nat.eqb_refl; discriminate.
      + unfold phset; rewrite Nat.eqb_refl; cbn; unfold fupd; rewrite Nat.eqb_refl.
        pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
        destruct F as (f' & ks0 & acc' & w' & z' & [= <-] & Hpar & Hc0 & Hl' & Hns & Hpc).
        rewrite Hl in Hl'; injection Hl' as <- <- <-.
        destruct Hpc as [Tc Nc]; destruct Htr as (evs & Htr & Hco).
        eexists _, P, acc, (wdrop ks' w); split; [reflexivity|]; cbn; split; [exact Hpar|]; split.
        { split; [exact Tc|]; split; [exact Nc|].
          exact (kept_adp γ _ c _ _ ks' acc evs P (Hbody _ _) Tc HKp Htr Hco). }
        repeat split; auto.
    - destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      destruct (unloaded_shape γ γ1 n f H Hn) as (w & z & Hl & ->).
      apply (phi_frame γ _ ph _ n PI).
      + intros m Hm; left; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + intros m Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
      + unfold phset; rewrite Nat.eqb_refl; auto.
      + unfold phset; rewrite Nat.eqb_refl; cbn; auto.
    - (* es_retire: the parent's record stays, the child is disposed *)
      pose proof (frame_lc γ γ' n (LRetireChild n) W ltac:(cbn; tauto) H) as Fr.
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      cbn [Calculus.step] in H; rewrite Hn in H.
      destruct (life f) as [| | |[|[| |m] acc] w z]; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      destruct (_ || _); [discriminate|]; injection H as <-.
      apply (phi_frame γ _ ph ph n PI Fr); auto.
      + cbn; unfold fupd; destruct (Nat.eqb n m); [|rewrite Hn]; intros E; discriminate E.
      + cbn; unfold fupd; destruct (Nat.eqb_spec n m) as [<-|].
        * rewrite Hg in Hn; injection Hn as <-; apply phf_disp; rewrite <- Hg; apply (ph_f _ _ PI).
        * apply (ph_f _ _ PI).
  Qed.
  (** ** The three new transitions keep the invariants *)
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).

  Definition Post (γ γ' : State) : Prop :=
    TInv K_eq_dec Σ prog Kb γ' /\ (ProvideInv Σ prog γ -> ProvideInv Σ prog γ') /\
    (NoSpawnInv Σ γ -> NoSpawnInv Σ γ') /\ (PInv K_eq_dec Σ prog γ -> PInv K_eq_dec Σ prog γ') /\
    (SInv K_eq_dec Σ prog γ -> SInv K_eq_dec Σ prog γ').

  (** The same without the load bound: no [HK] needed to keep it. *)
  Definition PostW (γ γ' : State) : Prop :=
    TInvW K_eq_dec Σ prog γ' /\ (ProvideInv Σ prog γ -> ProvideInv Σ prog γ') /\
    (NoSpawnInv Σ γ -> NoSpawnInv Σ γ') /\ (PInv K_eq_dec Σ prog γ -> PInv K_eq_dec Σ prog γ') /\
    (SInv K_eq_dec Σ prog γ -> SInv K_eq_dec Σ prog γ').

  Lemma post_of_w γ γ' : PostW γ γ' -> LoadBound Σ Kb γ' -> Post γ γ'.
  Proof. intros (T & E) LB; split; [exact (tinvw_tinv _ _ _ _ _ T LB) | exact E]. Qed.

  (** [Confluence.CInv] with the load bound. Termination no longer needs
      the bound ([RewindTerm.rcinv_tw]). *)
  Record RCInv (γ : State) : Prop := {
    rc_t : TInv K_eq_dec Σ prog Kb γ;
    rc_pi : ProvideInv Σ prog γ;
    rc_ns : NoSpawnInv Σ γ
  }.

  Lemma rc_cinv γ : RCInv γ -> Confluence.CInv K_eq_dec Σ prog γ.
  Proof. intros [T PI NS]; exact (Build_CInv K_eq_dec Σ prog γ (tinv_w _ _ _ _ _ T) PI NS). Qed.

  (** A fiber that provides nothing has no provide item. *)
  Lemma noprov_acc γ n f k p : WF γ -> fibers γ n = Some f -> cprovs (fcomp f) = [] ->
    ~ In (UProv Σ k p) (acc_of (life f)).
  Proof.
    intros W Hn Hpv Hin.
    destruct (wf_uprov _ _ _ _ W n f k p Hn Hin) as (b & Hb & _ & Ho).
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hk & _).
    rewrite Ho, Hn in Hfo; injection Hfo as <-; unfold fprovs in Hk; rewrite Hpv in Hk; discriminate.
  Qed.

  Lemma noprov_owner γ n f k b : WF γ -> fibers γ n = Some f -> cprovs (fcomp f) = [] ->
    binds γ k = Some b -> owner b <> n.
  Proof.
    intros W Hn Hpv Hb Ho.
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hk & _).
    rewrite Ho, Hn in Hfo; injection Hfo as <-; unfold fprovs in Hk; rewrite Hpv in Hk; discriminate.
  Qed.

  Lemma done_post_w γ ph n f ks acc w P :
    TInvW K_eq_dec Σ prog γ -> PhI γ ph -> fibers γ n = Some f -> ph n = PRew ks ->
    life f = Unloading Σ acc w None -> Kept ks acc ->
    (exists evs, Tr (drop (fcomp f) ks) (rho γ (wdrop ks w)) evs P /\
                 Corr γ (drop (fcomp f) ks) (wdrop ks w) acc evs) ->
    PostW γ (set_fiber Σ γ n (mkFiber Σ (drop (fcomp f) ks) (parent f) (disposed f) (Loading Σ P acc (wdrop ks w)))).
  Proof.
    intros T PI Hn Hp Hl HKp (evs & Htr & Hco).
    pose proof (tw_wf _ _ _ _ T) as W.
    pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
    destruct F as (f0 & acc0 & w0 & [= <-] & Hpar & Hpv & Hl0).
    rewrite Hl in Hl0; injection Hl0 as <- <-.
    refine (sw_main γ n f _ Hn Hpar _ _ _ _ _ _ _ _ T _ _ _); cbn [Calculus.parent Calculus.comp Calculus.life].
    - exact Hpar.
    - rewrite Hl; reflexivity.
    - rewrite Hl; reflexivity.
    - apply Hprovs.
    - apply Hbody.
    - rewrite Hl; exact (kept_nosp ks acc HKp).
    - intros k p Hin; cbn in Hin; apply in_wdrop in Hin as [Hin _].
      apply (wf_view _ _ _ _ W n f k p Hn); rewrite Hl; exact Hin.
    - intros _; cbn; rewrite map_fst_wdrop, Hdeps.
      pose proof (wf_view_keys _ _ _ _ W n f Hn) as E; rewrite Hl in E; unfold fdeps in E; cbn in E; rewrite (E eq_refl); reflexivity.
    - intros P' acc' w' [= <- <- <-]; exact (tr_sub _ _ _ _ _ _ _ Htr).
    - unfold PIF; cbn; intros k Hk; rewrite Hprovs in Hk.
      apply (tr_pif γ _ _ _ evs P acc k Htr Hco); rewrite Hbody; exact (Hpv k Hk).
    - intros _; cbn; exists evs; split; assumption.
  Qed.

  Lemma kmem_app k l1 l2 : kmem k (l1 ++ l2) = kmem k l1 || kmem k l2.
  Proof. unfold Calculus.kmem; apply existsb_app. Qed.

  Lemma kdrop_app ks ks' l : kdrop ks' (kdrop ks l) = kdrop (ks ++ ks') l.
  Proof.
    induction l as [|k l IH]; [reflexivity|]; unfold kdrop in *; cbn [filter]; rewrite kmem_app.
    destruct (kmem k ks) eqn:E1, (kmem k ks') eqn:E2; cbn [negb orb filter]; rewrite ?E2; cbn [negb];
      first [exact IH | rewrite IH; reflexivity].
  Qed.

  Lemma deeper_post_w γ ph n f c ks ks' acc w P :
    TInvW K_eq_dec Σ prog γ -> PhI γ ph -> fibers γ n = Some f -> ph n = PGive c -> fcomp f = drop c ks ->
    life f = Unloading Σ acc w None ->
    (exists evs, Tr (drop c (ks ++ ks')) (rho γ (wdrop ks' w)) evs P /\
                 Corr γ (drop c (ks ++ ks')) (wdrop ks' w) acc evs) ->
    PostW γ (set_fiber Σ γ n (mkFiber Σ (drop c (ks ++ ks')) (parent f) (disposed f) (Loading Σ P acc (wdrop ks' w)))).
  Proof.
    intros T PI Hn Hp Hc Hl (evs & Htr & Hco).
    pose proof (tw_wf _ _ _ _ T) as W.
    pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
    destruct F as (f0 & ks0 & acc0 & w0 & z0 & [= <-] & Hpar & Hc0 & Hl0 & Hns & Hpc).
    rewrite Hl in Hl0; injection Hl0 as <- <- <-.
    refine (sw_main γ n f _ Hn Hpar _ _ _ _ _ _ _ _ T _ _ _); cbn [Calculus.parent Calculus.comp Calculus.life].
    - exact Hpar.
    - rewrite Hl; reflexivity.
    - rewrite Hl; reflexivity.
    - rewrite Hc, !Hprovs; reflexivity.
    - rewrite Hc, !Hbody; reflexivity.
    - rewrite Hl; exact Hns.
    - intros k p Hin; cbn in Hin; apply in_wdrop in Hin as [Hin _].
      apply (wf_view _ _ _ _ W n f k p Hn); rewrite Hl; exact Hin.
    - intros _; cbn; rewrite map_fst_wdrop, Hdeps.
      pose proof (wf_view_keys _ _ _ _ W n f Hn) as E; rewrite Hl in E; unfold fdeps in E; cbn in E.
      rewrite (E eq_refl), Hc, Hdeps; apply kdrop_app.
    - intros P' acc' w' [= <- <- <-]; exact (tr_sub _ _ _ _ _ _ _ Htr).
    - unfold PIF; cbn; intros k Hk; rewrite Hprovs in Hk.
      apply (tr_pif γ _ _ _ evs P acc k Htr Hco); rewrite Hbody; exact (proj1 Hpc k Hk).
    - intros _; cbn; exists evs; split; assumption.
  Qed.

  Lemma resume_post_w γ ph n f c ks P acc w t :
    TInvW K_eq_dec Σ prog γ -> PhI γ ph -> fibers γ n = Some f -> ph n = PWait c ks ->
    life f = Loading Σ P acc w -> resolve Σ γ (cdeps c) = Some t -> wdrop ks t = w ->
    PostW γ (set_fiber Σ γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))).
  Proof.
    intros T PI Hn Hp Hl Hr Hw.
    pose proof (tw_wf _ _ _ _ T) as W.
    pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
    destruct F as (f0 & P0 & acc0 & w0 & [= <-] & Hpar & Hpvc & Hc & Hl0 & Hns).
    rewrite Hl in Hl0; injection Hl0 as <- <- <-.
    destruct Hpvc as (Tc & Nc & Ac).
    assert (NU : NoUP (acc_of (life f))) by (rewrite Hl; exact Nc).
    destruct (resolve_spec Σ γ _ t Hr) as [Hkeys Hvis].
    refine (sw_main γ n f _ Hn Hpar _ _ _ _ _ _ _ _ T _ _ _); cbn [Calculus.parent Calculus.comp Calculus.life].
    - exact Hpar.
    - rewrite Hl; reflexivity.
    - rewrite Hl; reflexivity.
    - rewrite Hc, Hprovs; reflexivity.
    - rewrite Hc, Hbody; reflexivity.
    - rewrite Hl; exact Hns.
    - intros k p Hin; cbn in Hin; destruct (visible_spec Σ γ k p (Hvis k p Hin)) as (b & fo & Hb & Hpid & _).
      exists b; repeat split; auto; exact (noup_owner γ n f k b W Hn NU Hb).
    - intros _; exact Hkeys.
    - intros P' acc' w' [= <- <- <-].
      pose proof (proj1 (pv_fib Σ prog γ (tw_prov _ _ _ _ T) n f Hn) P acc w Hl) as Hs.
      rewrite Hc, Hbody in Hs; exact Hs.
    - unfold PIF; cbn; intros k Hk; right; exact (Ac k Hk).
    - intros PV; pose proof (p_e _ _ _ _ PV n f Hn) as E; rewrite Hl, Hc in E; cbn in E |- *.
      destruct E as (evs & Htr & Hco); subst w.
      destruct (tr_widen γ c ks t P acc evs Htr Hco) as [T' C'].
      + exact Nc.
      + exact Hns.
      + exists evs; split; assumption.
  Qed.

  Lemma unloaded_post_w γ ph n c γ1 f1 :
    TInvW K_eq_dec Σ prog γ1 -> PhI γ ph -> ph n = PGive c -> step γ (LUnloaded n) = Some γ1 ->
    fibers γ1 n = Some f1 ->
    PostW γ1 (set_fiber Σ γ1 n (mkFiber Σ c (parent f1) (disposed f1) (life f1))).
  Proof.
    intros T1 PI Hp H H1.
    pose proof (ph_f _ _ PI n) as F; rewrite Hp in F; cbn in F.
    destruct F as (f & ks & acc & w & z & Hn & Hpar & Hc & Hl).
    destruct (unloaded_shape γ γ1 n f H Hn) as (w' & z' & Hl' & ->).
    rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-; cbn [Calculus.parent Calculus.comp Calculus.life Calculus.disposed].
    refine (sw_main _ n (mkFiber Σ (fcomp f) (parent f) (disposed f) (Inactive Σ z')) _ _ Hpar _ _ _ _ _ _ _ _ T1 _ _ _);
      cbn [Calculus.parent Calculus.comp Calculus.life].
    - rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
    - exact Hpar.
    - reflexivity.
    - reflexivity.
    - rewrite Hc, Hprovs; reflexivity.
    - rewrite Hc, Hbody; reflexivity.
    - intros m [].
    - intros k p [].
    - discriminate.
    - discriminate.
    - exact I.
    - intros _; exact I.
  Qed.

  (** With the load bound, for termination: the reloaded body is bounded
      ([HK]), and the other changes keep the record's load. *)
  Lemma done_post γ ph n f ks acc w P :
    TInv K_eq_dec Σ prog Kb γ -> PhI γ ph -> fibers γ n = Some f -> ph n = PRew ks ->
    life f = Unloading Σ acc w None -> Kept ks acc ->
    (exists evs, Tr (drop (fcomp f) ks) (rho γ (wdrop ks w)) evs P /\
                 Corr γ (drop (fcomp f) ks) (wdrop ks w) acc evs) ->
    Post γ (set_fiber Σ γ n (mkFiber Σ (drop (fcomp f) ks) (parent f) (disposed f) (Loading Σ P acc (wdrop ks w)))).
  Proof.
    intros T PI Hn Hp Hl HKp Htr; apply post_of_w; [exact (done_post_w γ ph n f ks acc w P (tinv_w _ _ _ _ _ T) PI Hn Hp Hl HKp Htr)|].
    apply (sw_lb γ n _ (t_lb _ _ _ _ _ T)); cbn [Calculus.life].
    destruct Htr as (evs & Htr & Hco).
    intros P' acc' w' [= <- <- <-]; rewrite (corr_len _ _ _ _ _ Hco); exact (tr_bounded _ _ _ _ (HK _) Htr).
  Qed.

  Lemma deeper_post γ ph n f c ks ks' acc w P :
    TInv K_eq_dec Σ prog Kb γ -> PhI γ ph -> fibers γ n = Some f -> ph n = PGive c -> fcomp f = drop c ks ->
    life f = Unloading Σ acc w None ->
    (exists evs, Tr (drop c (ks ++ ks')) (rho γ (wdrop ks' w)) evs P /\
                 Corr γ (drop c (ks ++ ks')) (wdrop ks' w) acc evs) ->
    Post γ (set_fiber Σ γ n (mkFiber Σ (drop c (ks ++ ks')) (parent f) (disposed f) (Loading Σ P acc (wdrop ks' w)))).
  Proof.
    intros T PI Hn Hp Hc Hl Htr; apply post_of_w; [exact (deeper_post_w γ ph n f c ks ks' acc w P (tinv_w _ _ _ _ _ T) PI Hn Hp Hc Hl Htr)|].
    apply (sw_lb γ n _ (t_lb _ _ _ _ _ T)); cbn [Calculus.life].
    destruct Htr as (evs & Htr & Hco).
    intros P' acc' w' [= <- <- <-]; rewrite (corr_len _ _ _ _ _ Hco); exact (tr_bounded _ _ _ _ (HK _) Htr).
  Qed.

  Lemma resume_post γ ph n f c ks P acc w t :
    TInv K_eq_dec Σ prog Kb γ -> PhI γ ph -> fibers γ n = Some f -> ph n = PWait c ks ->
    life f = Loading Σ P acc w -> resolve Σ γ (cdeps c) = Some t -> wdrop ks t = w ->
    Post γ (set_fiber Σ γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))).
  Proof.
    intros T PI Hn Hp Hl Hr Hw; apply post_of_w; [exact (resume_post_w γ ph n f c ks P acc w t (tinv_w _ _ _ _ _ T) PI Hn Hp Hl Hr Hw)|].
    apply (sw_lb γ n _ (t_lb _ _ _ _ _ T)); cbn [Calculus.life].
    intros P' acc' w' [= <- <- <-]; exact (t_lb _ _ _ _ _ T n f P acc w Hn Hl).
  Qed.

  Lemma unloaded_post γ ph n c γ1 f1 :
    TInv K_eq_dec Σ prog Kb γ1 -> PhI γ ph -> ph n = PGive c -> step γ (LUnloaded n) = Some γ1 ->
    fibers γ1 n = Some f1 ->
    Post γ1 (set_fiber Σ γ1 n (mkFiber Σ c (parent f1) (disposed f1) (life f1))).
  Proof.
    intros T1 PI Hp H H1; apply post_of_w; [exact (unloaded_post_w γ ph n c γ1 f1 (tinv_w _ _ _ _ _ T1) PI Hp H H1)|].
    apply (sw_lb γ1 n _ (t_lb _ _ _ _ _ T1)); cbn [Calculus.life].
    intros P' acc' w' Hl'; exact (t_lb _ _ _ _ _ T1 n f1 P' acc' w' H1 Hl').
  Qed.
  (** ** Well-formedness alone: [WF] and [PhI] are kept by every extended
      step, with no rank and no bound on the bodies (as for the core
      [Preservation.preservation]). *)
  Lemma ext_wf_step b γ ph γ' ph' : WF γ -> PhI γ ph -> EStep b γ ph γ' ph' -> WF γ' /\ PhI γ' ph'.
  Proof.
    intros W PI H; split; [|exact (phi_step b γ ph γ' ph' W PI H)].
    pose (pr := preservation K_eq_dec Σ prog).
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv [H|H]
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp [H|H]|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H];
      try exact (pr _ _ _ W H).
    - (* es_done *)
      pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
      destruct F as (f0 & acc0 & w0 & [= <-] & Hpar & Hpv & Hl0).
      rewrite Hl in Hl0; injection Hl0 as <- <-.
      refine (sw_wf γ n f _ Hn _ _ _ _ _ _ _ W); cbn [Calculus.parent Calculus.comp Calculus.life].
      + exact Hpar.
      + rewrite Hl; reflexivity.
      + rewrite Hl; reflexivity.
      + apply Hprovs.
      + rewrite Hl; exact (kept_nosp ks acc HKp).
      + intros k p Hin; cbn in Hin; apply in_wdrop in Hin as [Hin _].
        apply (wf_view _ _ _ _ W n f k p Hn); rewrite Hl; exact Hin.
      + intros _; cbn; rewrite map_fst_wdrop, Hdeps.
        pose proof (wf_view_keys _ _ _ _ W n f Hn) as E; rewrite Hl in E; unfold fdeps in E; cbn in E; rewrite (E eq_refl); reflexivity.
    - (* es_resume *)
      pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
      destruct F as (f0 & P0 & acc0 & w0 & [= <-] & Hpar & Hpvc & Hc & Hl0 & Hns).
      rewrite Hl in Hl0; injection Hl0 as <- <- <-.
      assert (NU : NoUP (acc_of (life f))) by (rewrite Hl; exact (proj1 (proj2 Hpvc))).
      destruct (resolve_spec Σ γ _ t Hr) as [Hkeys Hvis].
      refine (sw_wf γ n f _ Hn _ _ _ _ _ _ _ W); cbn [Calculus.parent Calculus.comp Calculus.life].
      + exact Hpar.
      + rewrite Hl; reflexivity.
      + rewrite Hl; reflexivity.
      + rewrite Hc, Hprovs; reflexivity.
      + rewrite Hl; exact Hns.
      + intros k p Hin; cbn in Hin; destruct (visible_spec Σ γ k p (Hvis k p Hin)) as (bk & fo & Hb & Hpid & _).
        exists bk; repeat split; auto; exact (noup_owner γ n f k bk W Hn NU Hb).
      + intros _; exact Hkeys.
    - (* es_deeper *)
      pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
      destruct F as (f0 & ks0 & acc0 & w0 & z0 & [= <-] & Hpar & Hc0 & Hl0 & Hns & Hpc).
      rewrite Hl in Hl0; injection Hl0 as <- <- <-.
      refine (sw_wf γ n f _ Hn _ _ _ _ _ _ _ W); cbn [Calculus.parent Calculus.comp Calculus.life].
      + exact Hpar.
      + rewrite Hl; reflexivity.
      + rewrite Hl; reflexivity.
      + rewrite Hc, !Hprovs; reflexivity.
      + rewrite Hl; exact Hns.
      + intros k p Hin; cbn in Hin; apply in_wdrop in Hin as [Hin _].
        apply (wf_view _ _ _ _ W n f k p Hn); rewrite Hl; exact Hin.
      + intros _; cbn; rewrite map_fst_wdrop, Hdeps.
        pose proof (wf_view_keys _ _ _ _ W n f Hn) as E; rewrite Hl in E; unfold fdeps in E; cbn in E.
        rewrite (E eq_refl), Hc, Hdeps; apply kdrop_app.
    - (* es_unloaded *)
      pose proof (ph_f _ _ PI n) as F; rewrite Hp in F; cbn in F.
      destruct F as (f & ks & acc & w & z & Hn & Hpar & Hc & Hl).
      destruct (unloaded_shape γ γ1 n f H Hn) as (w' & z' & Hl' & ->).
      rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-; cbn [Calculus.parent Calculus.comp Calculus.life Calculus.disposed].
      refine (sw_wf _ n (mkFiber Σ (fcomp f) (parent f) (disposed f) (Inactive Σ z')) _ _ _ _ _ _ _ _ _ (pr _ _ _ W H));
        cbn [Calculus.parent Calculus.comp Calculus.life].
      + rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
      + exact Hpar.
      + reflexivity.
      + reflexivity.
      + rewrite Hc, Hprovs; reflexivity.
      + intros m [].
      + intros k p [].
      + discriminate.
  Qed.

  (** ** Safety: every extended step keeps [TInv] (so [WF]) and the phases *)
  Theorem ext_tinv b γ ph γ' ph' :
    TInv K_eq_dec Σ prog Kb γ -> PhI γ ph -> EStep b γ ph γ' ph' ->
    TInv K_eq_dec Σ prog Kb γ' /\ PhI γ' ph'.
  Proof.
    intros T PI H; split; [|exact (phi_step b γ ph γ' ph' (t_wf _ _ _ _ _ T) PI H)].
    pose (ts := tinv_step K_eq_dec Σ prog Kb HK).
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv [H|H]
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp [H|H]|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H];
      try exact (ts _ _ _ T H).
    - exact (proj1 (done_post γ ph n f ks acc w P T PI Hn Hp Hl ltac:(eassumption) Htr)).
    - exact (proj1 (resume_post γ ph n f c ks P acc w t T PI Hn Hp Hl Hr Hw)).
    - exact (proj1 (deeper_post γ ph n f c ks ks' acc w P T PI Hn Hp Hc Hl Htr)).
    - exact (proj1 (unloaded_post γ ph n c γ1 f1 (ts _ _ _ T H) PI Hp H H1)).
  Qed.

  Theorem ext_tinv_run b γ ph γ' ph' :
    TInv K_eq_dec Σ prog Kb γ -> PhI γ ph -> ERun b γ ph γ' ph' ->
    TInv K_eq_dec Σ prog Kb γ' /\ PhI γ' ph'.
  Proof.
    intros T PI R; induction R as [|γ ph γ1 ph1 γ2 ph2 S R IH]; [auto|].
    destruct (ext_tinv b γ ph γ1 ph1 T PI S); auto.
  Qed.

  (** Without the load bound: [TInvW] and the phases are kept by every
      extended step with no bound on the bodies (no [HK]). *)
  Theorem ext_tinvw b γ ph γ' ph' :
    TInvW K_eq_dec Σ prog γ -> PhI γ ph -> EStep b γ ph γ' ph' ->
    TInvW K_eq_dec Σ prog γ' /\ PhI γ' ph'.
  Proof.
    intros T PI H; split; [|exact (phi_step b γ ph γ' ph' (tw_wf _ _ _ _ T) PI H)].
    pose (ts := tinvw_step K_eq_dec Σ prog).
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv [H|H]
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp [H|H]|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H];
      try exact (ts _ _ _ T H).
    - exact (proj1 (done_post_w γ ph n f ks acc w P T PI Hn Hp Hl ltac:(eassumption) Htr)).
    - exact (proj1 (resume_post_w γ ph n f c ks P acc w t T PI Hn Hp Hl Hr Hw)).
    - exact (proj1 (deeper_post_w γ ph n f c ks ks' acc w P T PI Hn Hp Hc Hl Htr)).
    - exact (proj1 (unloaded_post_w γ ph n c γ1 f1 (ts _ _ _ T H) PI Hp H H1)).
  Qed.

  Theorem ext_tinvw_run b γ ph γ' ph' :
    TInvW K_eq_dec Σ prog γ -> PhI γ ph -> ERun b γ ph γ' ph' ->
    TInvW K_eq_dec Σ prog γ' /\ PhI γ' ph'.
  Proof.
    intros T PI R; induction R as [|γ ph γ1 ph1 γ2 ph2 S R IH]; [auto|].
    destruct (ext_tinvw b γ ph γ1 ph1 T PI S); auto.
  Qed.

  (** Every state reachable from the empty one with rewinds and
      orchestration is well formed. *)
  Corollary ext_wf γ ph : ERun true (@init K Σ C) (fun _ => PRun) γ ph -> WF γ.
  Proof.
    intros R.
    assert (G : forall γa pha γb phb, ERun true γa pha γb phb -> WF γa -> PhI γa pha -> WF γb).
    { intros γa pha γb phb Rab; induction Rab as [|γa pha γ1 ph1 γ2 ph2 S Rab IH]; [auto|].
      intros Wa PIa; destruct (ext_wf_step true γa pha γ1 ph1 Wa PIa S); auto. }
    exact (G _ _ _ _ R (wf_init K_eq_dec Σ prog) (phi_init _)).
  Qed.

  (** ** Conservativity: without rewinds an extended run is a core run, and back *)
  Lemma lrun_erun γ γ' : LRun K_eq_dec Σ prog γ γ' -> ERun false γ (fun _ => PRun) γ' (fun _ => PRun).
  Proof.
    intros R; induction R as [γ|γ ℓ γ1 γ2 (n & Hin) Hs R IH]; [constructor|].
    eapply er_cons; [eapply (es_run false γ _ n ℓ γ1); eauto | exact IH].
  Qed.

  (** ** Static presence, read through the phases *)
  Definition cls (x : Phase) : option C :=
    match x with PWait c _ | PGive c => Some c | _ => None end.
  Definition orig (ph : Ph) (m : nat) (f : Fiber) : C :=
    match cls (ph m) with Some c => c | None => fcomp f end.

  Definition EStatic (γ0 γ : State) (ph : Ph) : Prop :=
    (forall m fm, fibers γ m = Some fm ->
       exists f0, fibers γ0 m = Some f0 /\ orig ph m fm = fcomp f0 /\ disposed fm = disposed f0) /\
    (forall m f0, fibers γ0 m = Some f0 -> disposed f0 = false -> exists fm, fibers γ m = Some fm).

  Definition StepSt (γ : State) (ph : Ph) (γ' : State) (ph' : Ph) : Prop :=
    (forall m fm', fibers γ' m = Some fm' ->
       exists fm, fibers γ m = Some fm /\ orig ph' m fm' = orig ph m fm /\ disposed fm' = disposed fm) /\
    (forall m fm, fibers γ m = Some fm -> disposed fm = false -> exists fm', fibers γ' m = Some fm').

  Lemma estatic_step γ0 γ ph γ' ph' : EStatic γ0 γ ph -> StepSt γ ph γ' ph' -> EStatic γ0 γ' ph'.
  Proof.
    intros [A B] [A' B']; split.
    - intros m fm' H; destruct (A' m fm' H) as (fm & Hm & E1 & E2).
      destruct (A m fm Hm) as (f0 & H0 & E3 & E4); exists f0; split; [exact H0 | split; congruence].
    - intros m f0 H0 Hd; destruct (B m f0 H0 Hd) as [fm Hm].
      destruct (A m fm Hm) as (f0' & H0' & _ & E); rewrite H0 in H0'; injection H0' as <-.
      apply (B' m fm Hm); congruence.
  Qed.

  Lemma stepst_trans γ ph γ1 ph1 γ2 ph2 : StepSt γ ph γ1 ph1 -> StepSt γ1 ph1 γ2 ph2 -> StepSt γ ph γ2 ph2.
  Proof.
    intros [A B] [A' B']; split.
    - intros m f2 H; destruct (A' m f2 H) as (f1 & H1 & E1 & E2); destruct (A m f1 H1) as (f & Hf & E3 & E4).
      exists f; split; [exact Hf | split; congruence].
    - intros m f Hf Hd; destruct (B m f Hf Hd) as [f1 H1].
      destruct (A m f1 H1) as (f' & Hf' & _ & E); rewrite Hf in Hf'; injection Hf' as <-.
      apply (B' m f1 H1); congruence.
  Qed.

  Lemma stepst_static γ ph γ' ph' : Static Σ γ γ' -> (forall m, cls (ph' m) = cls (ph m)) -> StepSt γ ph γ' ph'.
  Proof.
    intros [A B] Ec; split; [|exact B].
    intros m fm' H; destruct (A m fm' H) as (fm & Hm & E1 & E2); exists fm; split; [exact Hm|split; [|exact E2]].
    unfold orig; rewrite Ec; destruct (cls (ph m)); congruence.
  Qed.

  Lemma static_set_life γ n f (l : Life) : fibers γ n = Some f -> Static Σ γ (set_life Σ γ n f l).
  Proof.
    intros Hn; split.
    - intros m fm; rewrite fibers_set_life; destruct (Nat.eqb_spec m n) as [->|].
      + intros [= <-]; exists f; auto.
      + intros H; exists fm; auto.
    - intros m f0 H _; rewrite fibers_set_life; destruct (Nat.eqb m n); eauto.
  Qed.

  Lemma stepst_set_fiber γ ph n (f f' : Fiber) x :
    fibers γ n = Some f -> disposed f' = disposed f ->
    orig (phset ph n x) n f' = orig ph n f ->
    StepSt γ ph (set_fiber Σ γ n f') (phset ph n x).
  Proof.
    intros Hn Hd Ho; split.
    - intros m fm'; cbn; unfold fupd; destruct (Nat.eqb_spec m n) as [->|Hmn].
      + intros [= <-]; exists f; auto.
      + intros H; exists fm'; split; [exact H|]; split; [|reflexivity].
        unfold orig, phset; apply Nat.eqb_neq in Hmn; rewrite Hmn; reflexivity.
    - intros m fm Hm _; cbn; unfold fupd; destruct (Nat.eqb m n); eauto.
  Qed.

  Lemma cls_phset ph n x : cls x = cls (ph n) -> forall m, cls (phset ph n x m) = cls (ph m).
  Proof. intros E m; unfold phset; destruct (Nat.eqb_spec m n) as [->|]; auto. Qed.

  (** ** Confluence: a rewinding run ends where a run of full reloads ends *)
  Section Conf.
    Variable rank : C -> nat.
    Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
    Hypothesis NoSpawn : forall c c', ~ SpawnIn Σ c' (cbody c).
    Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
    Local Notation OpUsed := (Recovery.OpUsed Σ prog).
    Local Notation CoPair := (Recovery.CoPair Σ prog).
    Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
    Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
      OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
    Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
      OpUsed a ->
      match run a t s, run a t' s with
      | None, None => True
      | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
      | _, _ => False
      end.
    Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair k a b -> ta <> tb ->
      yields (Σ := Σ) a ta g ->
      forall x, After (CoPair k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
    Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair k a b -> ta <> tb ->
      Commute (Σ := Σ) a ta b tb.

    Local Notation CInv := (CInv K_eq_dec Σ prog).
    Local Notation PInv := (PInv K_eq_dec Σ prog).

    Lemma core_cp γ γ' ℓ : (forall n i, ℓ <> OReact n i) -> CInv γ -> PInv γ -> step γ ℓ = Some γ' ->
      CInv γ' /\ PInv γ'.
    Proof.
      intros Hr C0 P0 H; split.
      - exact (cinv_step K_eq_dec Σ prog NoSpawn Total γ γ' ℓ Hr C0 H).
      - exact (pinv_step K_eq_dec Σ prog rank Hrank Total Hwb HUI HTI HRI HCom γ γ' ℓ Hr P0 H).
    Qed.

    Lemma post_cp γ γ' : CInv γ -> PInv γ -> PostW γ γ' -> CInv γ' /\ PInv γ'.
    Proof.
      intros [T PI NS] P0 (T' & E1 & E2 & E3 & _); split; [split|]; auto.
    Qed.

    Lemma lc_static γ γ' n (ℓ : @Label C) : CInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> Static Σ γ γ'.
    Proof. intros C0 Hin Hs; exact (lstep_static K_eq_dec Σ prog rank Hrank NoSpawn γ γ' ℓ C0 (ex_intro _ n Hin) Hs). Qed.

    Lemma lc_not_react n (ℓ : @Label C) : In ℓ (lifecycle_labels n) -> forall m i, ℓ <> OReact m i.
    Proof. intros Hin m i ->; cbn in Hin; intuition discriminate. Qed.

    Local Ltac f3 := split; [assumption|split; [assumption|split; [assumption|]]].

    Theorem ext_cp γ ph γ' ph' :
      CInv γ -> PInv γ -> PhI γ ph -> EStep false γ ph γ' ph' ->
      CInv γ' /\ PInv γ' /\ PhI γ' ph' /\ StepSt γ ph γ' ph'.
    Proof.
      intros C0 P0 PI H.
      pose proof (c_t _ _ _ _ C0) as T.
      assert (Hph : PhI γ' ph') by exact (phi_step false γ ph γ' ph' (tw_wf _ _ _ _ T) PI H).
      destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv H
                    |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                    |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp H|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H].
      - destruct (core_cp γ γ' ℓ (lc_not_react n ℓ Hin) C0 P0 H) as [C1 P1].
        f3; apply stepst_static; [exact (lc_static γ γ' n ℓ C0 Hin H) | auto].
      - discriminate.
      - assert (Hc : CInv γ' /\ PInv γ' /\ Static Σ γ γ').
        { destruct H as [H|H];
            [ destruct (core_cp γ γ' (LDivert n) ltac:(discriminate) C0 P0 H); split; [assumption|split; [assumption|]];
              exact (lc_static γ γ' n (LDivert n) C0 ltac:(cbn; tauto) H)
            | destruct (core_cp γ γ' (LLeave n) ltac:(discriminate) C0 P0 H); split; [assumption|split; [assumption|]];
              exact (lc_static γ γ' n (LLeave n) C0 ltac:(cbn; tauto) H)]. }
        destruct Hc as (C1 & P1 & St); f3.
        apply stepst_static; [exact St|]; apply cls_phset; rewrite Hp; reflexivity.
      - destruct (core_cp γ γ' (LUndo n) ltac:(discriminate) C0 P0 H) as [C1 P1].
        f3; apply stepst_static; [exact (lc_static γ γ' n (LUndo n) C0 ltac:(cbn; tauto) H) | auto].
      - destruct (core_cp γ γ' (LUnloaded n) ltac:(discriminate) C0 P0 H) as [C1 P1].
        f3; apply stepst_static; [exact (lc_static γ γ' n (LUnloaded n) C0 ltac:(cbn; tauto) H)|].
        apply cls_phset; rewrite Hp; reflexivity.
      - destruct (post_cp _ _ C0 P0 (done_post_w γ ph n f ks acc w P T PI Hn Hp Hl ltac:(eassumption) Htr)) as [C1 P1].
        f3; apply (stepst_set_fiber γ ph n f); auto.
        unfold orig, phset; rewrite Nat.eqb_refl, Hp; reflexivity.
      - destruct (post_cp _ _ C0 P0 (resume_post_w γ ph n f c ks P acc w t T PI Hn Hp Hl Hr Hw)) as [C1 P1].
        f3; apply (stepst_set_fiber γ ph n f); auto.
        unfold orig, phset; rewrite Nat.eqb_refl, Hp; reflexivity.
      - assert (Hc : CInv γ' /\ PInv γ' /\ Static Σ γ γ').
        { destruct H as [H|H].
          - destruct (core_cp γ γ' (ORestart n) ltac:(discriminate) C0 P0 H); split; [assumption|split; [assumption|]].
            destruct (restart_shape _ _ _ γ γ' n H) as (f & acc & w & Hn & _ & _ & ->); exact (static_set_life γ n f _ Hn).
          - destruct (core_cp γ γ' (LDivert n) ltac:(discriminate) C0 P0 H); split; [assumption|split; [assumption|]].
            exact (lc_static γ γ' n (LDivert n) C0 ltac:(cbn; tauto) H). }
        destruct Hc as (C1 & P1 & St); f3.
        apply stepst_static; [exact St|]; apply cls_phset; rewrite Hp; reflexivity.
      - destruct (post_cp _ _ C0 P0 (deeper_post_w γ ph n f c ks ks' acc w P T PI Hn Hp Hc Hl Htr)) as [C1 P1].
        f3; apply (stepst_set_fiber γ ph n f); auto.
        unfold orig, phset; rewrite Nat.eqb_refl, Hp; reflexivity.
      - destruct (core_cp γ γ1 (LUnloaded n) ltac:(discriminate) C0 P0 H) as [C1 P1].
        destruct (post_cp _ _ C1 P1 (unloaded_post_w γ ph n c γ1 f1 (c_t _ _ _ _ C1) PI Hp H H1)) as [C2 P2].
        f3.
        apply (stepst_trans γ ph γ1 ph).
        + apply stepst_static; [|auto].
          exact (lc_static γ γ1 n (LUnloaded n) C0 ltac:(cbn; tauto) H).
        + apply (stepst_set_fiber γ1 ph n f1); auto.
          unfold orig, phset; rewrite Nat.eqb_refl, Hp; reflexivity.
      - destruct (core_cp γ γ' (LRetireChild n) ltac:(discriminate) C0 P0 H) as [C1 P1].
        f3; apply stepst_static; [exact (lc_static γ γ' n (LRetireChild n) C0 ltac:(cbn; tauto) H) | auto].
    Qed.

    Theorem ext_run γ0 γ ph :
      CInv γ0 -> PInv γ0 -> ERun false γ0 (fun _ => PRun) γ ph ->
      CInv γ /\ PInv γ /\ PhI γ ph /\ EStatic γ0 γ ph.
    Proof.
      intros C0 P0 R.
      assert (G : forall γa pha γb phb, ERun false γa pha γb phb -> CInv γa -> PInv γa -> PhI γa pha ->
                EStatic γ0 γa pha -> CInv γb /\ PInv γb /\ PhI γb phb /\ EStatic γ0 γb phb).
      { intros γa pha γb phb Rab; induction Rab as [|γa pha γ1 ph1 γ2 ph2 S Rab IH]; [auto|].
        intros Ca Pa PIa Ea; destruct (ext_cp γa pha γ1 ph1 Ca Pa PIa S) as (C1 & P1 & PI1 & St).
        exact (IH C1 P1 PI1 (estatic_step _ _ _ _ _ Ea St)). }
      apply (G _ _ _ _ R C0 P0 (phi_init γ0)).
      split.
      - intros m fm H; exists fm; auto.
      - intros m f0 H _; eauto.
    Qed.

    (** The main theorem. From a common start, a run that may rewind and
        ends quiet with every fiber back in [PRun] and none failed, and a
        core run (full reloads only) that ends quiet with none failed, have
        the same control state and related service states. *)
    Theorem rewind_confluence (γ0 γ1 γ2 : State) ph1 :
      PInv γ0 -> NoSpawnInv Σ γ0 ->
      ERun false γ0 (fun _ => PRun) γ1 ph1 -> AllRun ph1 -> LRun K_eq_dec Σ prog γ0 γ2 ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 ->
      NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) /\
      (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
         fcomp f1 = fcomp f2 /\ is_active Σ (life f1) = is_active Σ (life f2)) /\
      (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) /\
      (forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst Σ b1 ≃ bst Σ b2).
    Proof.
      intros P0 NS0 R1 AR R2 Q1 Q2 NF1 NF2.
      assert (C0 : CInv γ0) by exact (Build_CInv K_eq_dec Σ prog γ0 (c0_t _ _ _ _ (s_c _ _ _ _ (p_s _ _ _ _ P0)))
                                         (c0_pi _ _ _ _ (s_c _ _ _ _ (p_s _ _ _ _ P0))) NS0).
      destruct (ext_run γ0 γ1 ph1 C0 P0 R1) as (C1 & P1 & _ & [E1 E2]).
      assert (St1 : Static Σ γ0 γ1).
      { split; [|exact E2].
        intros m fm H; destruct (E1 m fm H) as (f0 & H0 & Eo & Ed); exists f0; split; [exact H0|split; [|exact Ed]].
        unfold orig in Eo; rewrite (AR m) in Eo; exact Eo. }
      destruct (lrun_static K_eq_dec Σ prog rank Hrank NoSpawn Total γ0 γ2 C0 R2) as [C2 St2].
      pose proof (lrun_pinv K_eq_dec Σ prog rank Hrank Total Hwb HUI HTI HRI HCom γ0 γ2 P0 R2) as P2.
      destruct (control_confluence_st K_eq_dec Σ prog rank Hrank γ0 γ1 γ2 (cinv_0 _ _ _ _ C1) St1 (cinv_0 _ _ _ _ C2) St2 Q1 Q2 NF1 NF2)
        as (Hex & Hcomp & Hown).
      split; [exact Hex|]; split; [exact Hcomp|]; split; [exact Hown|].
      exact (state_confluence_st K_eq_dec Σ prog rank Hrank Hwb HTI HCom γ1 γ2 P1 P2 Hex Hcomp Hown Q1 Q2).
    Qed.
    (** Recovery: along a rewinding run, every binding's state is, up to ≃,
        its initial state followed by exactly the operations still held in
        some accumulator ([StateInv.INV]). The items a rewind undid are held
        nowhere, so they leave no trace. Only [SInv] at the start is needed
        (not the episode part of [PInv], not [NoSpawnInv]), and the run may
        orchestrate, reactions included: [StateInv.sinv_step] covers every
        core label. *)
    Lemma ext_sinv b γ ph γ' ph' :
      SInv K_eq_dec Σ prog γ -> PhI γ ph -> EStep b γ ph γ' ph' ->
      SInv K_eq_dec Σ prog γ' /\ PhI γ' ph'.
    Proof.
      intros S0 PI H.
      pose proof (c0_t _ _ _ _ (s_c _ _ _ _ S0)) as T.
      split; [|exact (phi_step b γ ph γ' ph' (tw_wf _ _ _ _ T) PI H)].
      pose (ss := sinv_step K_eq_dec Σ prog Total Hwb HUI HRI).
      destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv [H|H]
                    |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                    |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp [H|H]|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H];
        try exact (ss _ _ _ S0 H).
      - exact (proj2 (proj2 (proj2 (proj2 (done_post_w γ ph n f ks acc w P T PI Hn Hp Hl ltac:(eassumption) Htr)))) S0).
      - exact (proj2 (proj2 (proj2 (proj2 (resume_post_w γ ph n f c ks P acc w t T PI Hn Hp Hl Hr Hw)))) S0).
      - exact (proj2 (proj2 (proj2 (proj2 (deeper_post_w γ ph n f c ks ks' acc w P T PI Hn Hp Hc Hl Htr)))) S0).
      - pose proof (ss _ _ _ S0 H) as S1.
        exact (proj2 (proj2 (proj2 (proj2 (unloaded_post_w γ ph n c γ1 f1 (c0_t _ _ _ _ (s_c _ _ _ _ S1)) PI Hp H H1)))) S1).
    Qed.

    Corollary rewind_no_trace b γ0 γ ph :
      SInv K_eq_dec Σ prog γ0 -> ERun b γ0 (fun _ => PRun) γ ph -> INV Σ γ.
    Proof.
      intros S0 R.
      assert (G : forall γa pha γb phb, ERun b γa pha γb phb -> SInv K_eq_dec Σ prog γa -> PhI γa pha ->
                SInv K_eq_dec Σ prog γb).
      { intros γa pha γb phb Rab; induction Rab as [|γa pha γ1 ph1 γ2 ph2 S Rab IH]; [auto|].
        intros Sa PIa; destruct (ext_sinv b γa pha γ1 ph1 Sa PIa S); auto. }
      exact (s_inv _ _ _ _ (G _ _ _ _ R S0 (phi_init _))).
    Qed.
  End Conf.

  (** The same theorem, with the service hypotheses taken from one bundle
      ([Compose.ConfHyps]) and a relation [G] covering every pair of
      operations two fibers may perform at one key. *)
  Section Bundle.
    Context (G : Op Σ -> Op Σ -> Prop) (HG0 : ConfHyps Σ G).
    Variable rank : C -> nat.
    Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
    Hypothesis NoSpawn : forall c c', ~ SpawnIn Σ c' (cbody c).
    Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
    Hypothesis HG : forall k a b, Recovery.CoPair Σ prog k a b -> G a b.

    Theorem rewind_confluence_hyps (γ0 γ1 γ2 : State) ph1 :
      PInv K_eq_dec Σ prog γ0 -> NoSpawnInv Σ γ0 ->
      ERun false γ0 (fun _ => PRun) γ1 ph1 -> AllRun ph1 -> LRun K_eq_dec Σ prog γ0 γ2 ->
      quiet K_eq_dec Σ prog γ1 -> quiet K_eq_dec Σ prog γ2 ->
      NoFailed Σ γ1 -> NoFailed Σ γ2 ->
      (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) /\
      (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
         fcomp f1 = fcomp f2 /\ is_active Σ (life f1) = is_active Σ (life f2)) /\
      (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) /\
      (forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst Σ b1 ≃ bst Σ b2).
    Proof.
      exact (rewind_confluence rank Hrank NoSpawn Total
               (wb_all _ (ch_wb _ _ HG0)) (ui_all _ (ch_ui _ _ HG0)) (ti_all _ (ch_ti _ _ HG0))
               (fun k a b ta tb g Cab Ht Hy x Hx =>
                  ch_ri _ _ HG0 a b ta tb g (HG k a b Cab) Ht Hy x
                    (ServiceSeq.after_mono _ _ (fun b' => HG k a b') a ta x Hx))
               (fun k a b ta tb Cab Ht => ch_com _ _ HG0 a b ta tb (HG k a b Cab) Ht)
               γ0 γ1 γ2 ph1).
    Qed.
  End Bundle.
  (** ** Existence liveness: every rewind can be wound up and the run settled

      From any state with [CInv] and the phase invariant there is an
      extended run, without orchestration, that brings every fiber back to
      [PRun] and ends quiet (the Rocq counterpart of TLA [RQuietSettled],
      in existential form). Each fiber not in [PRun] gives up: a waiting
      one by [es_give] ([ORestart] when not disposed, else [LDivert]: a
      disposed fiber has no target), then it undoes its items (all are
      operations, so [held] never blocks) and unloads completely
      ([es_rew_unloaded] / [es_unloaded]). With every phase [PRun] the core
      termination ([Confluence.exists_quiet]) gives a quiet state. *)
  Lemma erun_app b γ ph γ1 ph1 γ2 ph2 : ERun b γ ph γ1 ph1 -> ERun b γ1 ph1 γ2 ph2 -> ERun b γ ph γ2 ph2.
  Proof. intros R1 R2; induction R1; [exact R2|]; eapply er_cons; eauto. Qed.

  Lemma lrun_erun_ph γ γ' ph : AllRun ph -> LRun K_eq_dec Σ prog γ γ' -> ERun false γ ph γ' ph.
  Proof.
    intros A R; induction R as [γ|γ ℓ γ1 γ2 (n & Hin) Hs R IH]; [constructor|].
    eapply er_cons; [eapply (es_run false γ _ n ℓ γ1); eauto | exact IH].
  Qed.

  Lemma ext_wf_run b γ ph γ' ph' : WF γ -> PhI γ ph -> ERun b γ ph γ' ph' -> WF γ' /\ PhI γ' ph'.
  Proof.
    intros W PI R; induction R as [|γ ph γ1 ph1 γ2 ph2 S R IH]; [auto|].
    destruct (ext_wf_step b γ ph γ1 ph1 W PI S); auto.
  Qed.

  Lemma held_noprov (γ : State) n (acc : list Undo) : (forall k p, ~ In (UProv Σ k p) acc) -> held Σ γ n acc = false.
  Proof.
    unfold Calculus.held; induction acc as [|u acc IH]; intros NP; [reflexivity|]; cbn [existsb].
    destruct u as [k p t g|k p|m]; cbn [orb].
    - apply IH; intros k' p' Hin; exact (NP k' p' (or_intror Hin)).
    - exfalso; exact (NP k p (or_introl eq_refl)).
    - apply IH; intros k' p' Hin; exact (NP k' p' (or_intror Hin)).
  Qed.

  (** A rewinding or giving-up fiber with no provide item can undo all its
      items: [held] never blocks. *)
  Lemma undo_all γ ph n f acc w z :
    WF γ -> PhI γ ph -> ((exists ks, ph n = PRew ks) \/ (exists c, ph n = PGive c)) ->
    fibers γ n = Some f -> life f = Unloading Σ acc w z -> NoSp acc -> NoUP acc ->
    exists γ' f', ERun false γ ph γ' ph /\ fibers γ' n = Some f' /\ life f' = Unloading Σ [] w z.
  Proof.
    revert γ f; induction acc as [|u acc IH]; intros γ f W PI Hp Hn Hl Hns NP.
    - exists γ, f; repeat split; auto; constructor.
    - assert (Hs : exists γ1, step γ (LUndo n) = Some γ1).
      { cbn [Calculus.step]; rewrite Hn, Hl, (held_noprov γ n (u :: acc) NP).
        destruct u as [k p t g|k p|m].
        - unfold undo_step; destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; eauto.
        - exfalso; exact (NP k p (or_introl eq_refl)).
        - exfalso; exact (Hns m (or_introl eq_refl)). }
      destruct Hs as [γ1 Hs].
      destruct (undo_shape γ γ1 n f Hs Hn) as (u' & acc' & w' & z' & Hl' & Hn1 & _).
      rewrite Hl in Hl'; injection Hl' as <- <- <- <-.
      assert (S1 : EStep false γ ph γ1 ph) by (apply (es_undo false γ ph n γ1); assumption).
      destruct (ext_wf_step false γ ph γ1 ph W PI S1) as [W1 PI1].
      destruct (IH γ1 _ W1 PI1 Hp Hn1 eq_refl (fun m Hm => Hns m (or_intror Hm))
                  (fun k p Hm => NP k p (or_intror Hm))) as (γ' & f' & R & Hn' & Hl'').
      exists γ', f'; repeat split; auto; eapply er_cons; eassumption.
  Qed.

  Lemma phset_eq ph n x : phset ph n x n = x.
  Proof. unfold phset; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma phset_ne ph n x m : m <> n -> phset ph n x m = ph m.
  Proof. intros Hm; unfold phset; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity. Qed.

  (** Waiting or giving up. *)
  Definition WG (x : Phase) : Prop := match x with PWait _ _ | PGive _ => True | _ => False end.

  (** One waiting or giving-up fiber gives up, undoes its items (none is a
      provide item) and unloads, back in [PRun]; the other phases do not
      change. A rewinding fiber is left as it is. *)
  Lemma settle_one γ ph n :
    WF γ -> PhI γ ph ->
    exists γ' ph', ERun false γ ph γ' ph' /\ ~ WG (ph' n) /\ (forall m, m <> n -> ph' m = ph m).
  Proof.
    intros W PI.
    assert (Fin : forall γ1 ph1 c, WF γ1 -> PhI γ1 ph1 -> ph1 n = PGive c ->
              (forall m, m <> n -> ph1 m = ph m) ->
              exists γ' ph', ERun false γ1 ph1 γ' ph' /\ ~ WG (ph' n) /\ (forall m, m <> n -> ph' m = ph m)).
    { intros γ1 ph1 c W1 PI1 Hp E.
      pose proof (ph_f _ _ PI1 n) as F; rewrite Hp in F; cbn in F.
      destruct F as (f & ks & acc & w & z & Hn & _ & Hc & Hl & Hns & _ & NU).
      destruct (undo_all γ1 ph1 n f acc w z W1 PI1 (or_intror (ex_intro _ c Hp)) Hn Hl Hns NU)
        as (γ2 & f2 & R & Hn2 & Hl2).
      assert (Hs : step γ2 (LUnloaded n) = Some (set_life Σ γ2 n f2 (Inactive Σ z))).
      { cbn [Calculus.step]; rewrite Hn2, Hl2; reflexivity. }
      eexists _, (phset ph1 n PRun); split; [|split; [rewrite phset_eq; cbn; tauto|]].
      + eapply erun_app; [exact R|]; eapply er_cons; [|apply er_nil].
        eapply es_unloaded; [exact Hp | exact Hs | rewrite fibers_set_life, Nat.eqb_refl; reflexivity].
      + intros m Hm; rewrite phset_ne by exact Hm; exact (E m Hm). }
    destruct (ph n) as [|ks|c ks|c] eqn:Hp.
    - exists γ, ph; split; [constructor|]; split; [rewrite Hp; cbn; tauto | auto].
    - exists γ, ph; split; [constructor|]; split; [rewrite Hp; cbn; tauto | auto].
    - pose proof (ph_f _ _ PI n) as F; rewrite Hp in F; cbn in F.
      destruct F as (f & P & acc & w & Hn & _ & _ & _ & Hl & _).
      assert (Hs : step γ (ORestart n) = Some (set_life Σ γ n f (Unloading Σ acc w None)) \/
                   step γ (LDivert n) = Some (set_life Σ γ n f (Unloading Σ acc w None))).
      { destruct (disposed f) eqn:Hd; [right|left]; cbn [Calculus.step]; rewrite Hn; [|rewrite Hd]; rewrite Hl;
          [|reflexivity].
        unfold Calculus.target_is, Calculus.target; rewrite Hn, Hd; reflexivity. }
      pose proof (es_give false γ ph n c ks _ Hp Hs) as S1.
      destruct (ext_wf_step false _ _ _ _ W PI S1) as [W1 PI1].
      destruct (Fin _ _ c W1 PI1 (phset_eq ph n (PGive c))
                  (fun m Hm => phset_ne ph n (PGive c) m Hm)) as (γ' & ph' & R & E1 & E2).
      exists γ', ph'; split; [eapply er_cons; eassumption | auto].
    - exact (Fin γ ph c W PI Hp (fun m _ => eq_refl)).
  Qed.

  Lemma settle_list L : forall γ ph, WF γ -> PhI γ ph -> (forall m, WG (ph m) -> In m L) ->
    exists γ' ph', ERun false γ ph γ' ph' /\ (forall m, ~ WG (ph' m)).
  Proof.
    induction L as [|a L IH]; intros γ ph W PI HL.
    - exists γ, ph; split; [constructor|]; intros m Hm; exact (HL m Hm).
    - destruct (settle_one γ ph a W PI) as (γ1 & ph1 & R1 & Ha & E).
      destruct (ext_wf_run false γ ph γ1 ph1 W PI R1) as [W1 PI1].
      destruct (IH γ1 ph1 W1 PI1) as (γ' & ph' & R2 & A).
      + intros m Hm; destruct (Nat.eq_dec m a) as [->|Hne]; [contradiction|].
        rewrite (E m Hne) in Hm; destruct (HL m Hm) as [->|H]; [contradiction | exact H].
      + exists γ', ph'; split; [eapply erun_app; eassumption | exact A].
  Qed.

  (** Every waiting or giving-up fiber is brought back to [PRun]. *)
  Lemma settle_all γ ph : WF γ -> PhI γ ph -> exists γ' ph', ERun false γ ph γ' ph' /\ (forall m, ~ WG (ph' m)).
  Proof.
    intros W PI; apply (settle_list (seq 0 (next γ)) γ ph W PI).
    intros m Hm; apply in_seq; split; [lia|]; cbn.
    destruct (fibers γ m) as [f|] eqn:Hf; [exact (wf_names _ _ _ _ W m f Hf)|].
    rewrite (ph_none _ _ PI m Hf) in Hm; destruct Hm.
  Qed.

  (** A core lifecycle step from a state where every fiber runs or rewinds
      is an extended step: a rewinding fiber is [Unloading], so its only
      core steps are [LUndo] ([es_undo]), [LRetireChild] ([es_retire]) and
      [LUnloaded] ([es_rew_unloaded], back to [PRun]). *)
  Lemma lift_step γ ph ℓ γ1 : PhI γ ph -> (forall m, ~ WG (ph m)) ->
    (exists n, In ℓ (lifecycle_labels n)) -> step γ ℓ = Some γ1 ->
    exists ph1, EStep false γ ph γ1 ph1 /\ (forall m, ~ WG (ph1 m)).
  Proof.
    intros PI N (n & Hin) H.
    destruct (ph n) as [|ks|c ks|c] eqn:Hp.
    - exists ph; split; [exact (es_run false γ ph n ℓ γ1 Hp Hin H) | exact N].
    - pose proof (ph_f _ _ PI n) as F; rewrite Hp in F; cbn in F.
      destruct F as (f & acc & w & Hn & _ & _ & Hl).
      cbn in Hin; repeat (destruct Hin as [<-|Hin]); [| | | | | | | | destruct Hin];
        try (cbn [Calculus.step] in H; rewrite Hn, Hl in H; discriminate).
      + exists ph; split; [apply (es_undo false γ ph n γ1); [left; exists ks; exact Hp | exact H] | exact N].
      + exists ph; split; [exact (es_retire false γ ph n ks γ1 Hp H) | exact N].
      + exists (phset ph n PRun); split; [exact (es_rew_unloaded false γ ph n ks γ1 Hp H)|].
        intros m; destruct (Nat.eq_dec m n) as [->|Hm]; [rewrite phset_eq; cbn; tauto|].
        rewrite phset_ne by exact Hm; exact (N m).
    - exfalso; apply (N n); rewrite Hp; exact I.
    - exfalso; apply (N n); rewrite Hp; exact I.
  Qed.

  Lemma lift_lrun γ γ' ph : WF γ -> PhI γ ph -> (forall m, ~ WG (ph m)) -> LRun K_eq_dec Σ prog γ γ' ->
    exists ph', ERun false γ ph γ' ph' /\ (forall m, ~ WG (ph' m)).
  Proof.
    intros W PI N R; revert ph W PI N; induction R as [γ|γ ℓ γ1 γ2 Hlc Hs R IH]; intros ph W PI N.
    - exists ph; split; [constructor | exact N].
    - destruct (lift_step γ ph ℓ γ1 PI N Hlc Hs) as (ph1 & S1 & N1).
      destruct (ext_wf_step false γ ph γ1 ph1 W PI S1) as [W1 PI1].
      destruct (IH ph1 W1 PI1 N1) as (ph' & R' & N').
      exists ph'; split; [eapply er_cons; eassumption | exact N'].
  Qed.

  Section Live.
    Variable rank : C -> nat.
    Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
    Variable Rb : nat.
    Hypothesis Hbnd : forall c, rank c <= Rb.
    Hypothesis NoSpawn : forall c c', ~ SpawnIn Σ c' (cbody c).
    Hypothesis Total : forall c k, In k (cprovs c) -> AllDoneProv Σ k (cbody c).
    Local Notation CInv := RCInv.

    Lemma rcinv_step γ γ' ℓ : (forall n i, ℓ <> OReact n i) -> CInv γ -> step γ ℓ = Some γ' -> CInv γ'.
    Proof.
      intros Hr C0 H; destruct (cinv_step K_eq_dec Σ prog NoSpawn Total γ γ' ℓ Hr (rc_cinv γ C0) H) as [_ PI NS].
      split; [exact (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ (rc_t _ C0) H) | exact PI | exact NS].
    Qed.

    (** The existence liveness theorem. Only [TInvW] (no load bound, no
        [ProvideInv], no [NoSpawnInv]), so neither [HK], [NoSpawn] nor
        [Total] is used. Waiting and giving-up fibers are settled first
        ([settle_all]); a rewinding fiber may provide keys, so its undos
        may be [held] by its dependents, and it is left to the core: a
        core run to a quiet state ([Confluence.exists_quiet]) is an
        extended run ([lift_lrun]), and a quiet state has no [Unloading]
        fiber ([Progress.quiet_settled_r]), so no fiber is still
        rewinding. *)
    Theorem rewind_settles γ ph :
      TInvW K_eq_dec Σ prog γ -> PhI γ ph ->
      exists γ' ph', ERun false γ ph γ' ph' /\ AllRun ph' /\ quiet K_eq_dec Σ prog γ'.
    Proof.
      intros T PI.
      destruct (settle_all γ ph (tw_wf _ _ _ _ T) PI) as (γ1 & ph1 & R1 & N1).
      destruct (ext_tinvw_run false γ ph γ1 ph1 T PI R1) as [T1 PI1].
      destruct (exists_quiet K_eq_dec Σ prog rank Rb Hrank Hbnd γ1 T1) as (γ' & R2 & Q).
      destruct (lift_lrun γ1 γ' ph1 (tw_wf _ _ _ _ T1) PI1 N1 R2) as (ph' & R3 & N').
      destruct (ext_tinvw_run false γ1 ph1 γ' ph' T1 PI1 R3) as [T' PI'].
      pose proof (quiet_settled_r K_eq_dec Σ prog rank γ' Hrank (tw_wf _ _ _ _ T') (tw_inv2 _ _ _ _ T') Q) as St.
      exists γ', ph'; split; [eapply erun_app; eassumption|]; split; [|exact Q].
      intros m; destruct (ph' m) as [|ks|c ks|c] eqn:E.
      - reflexivity.
      - pose proof (ph_f _ _ PI' m) as F; rewrite E in F; cbn in F.
        destruct F as (f & acc & w & Hm & _ & _ & Hl).
        pose proof (St m f Hm) as S; unfold settled_fiber in S; rewrite Hl in S; contradiction.
      - exfalso; apply (N' m); rewrite E; exact I.
      - exfalso; apply (N' m); rewrite E; exact I.
    Qed.

    (** In particular from every state an extended run reaches from a
        [TInvW] start with every fiber in [PRun], with or without
        orchestration (reactions included). *)
    Corollary rewind_settles_run b γ0 γ ph :
      TInvW K_eq_dec Σ prog γ0 -> ERun b γ0 (fun _ => PRun) γ ph ->
      exists γ' ph', ERun false γ ph γ' ph' /\ AllRun ph' /\ quiet K_eq_dec Σ prog γ'.
    Proof.
      intros T0 R; destruct (ext_tinvw_run b γ0 _ γ ph T0 (phi_init γ0) R) as [Tg PI].
      exact (rewind_settles γ ph Tg PI).
    Qed.

    (** From every state an extended run from [init] reaches, any
        orchestration and reactions included. *)
    Corollary rewind_settles_orch γ ph :
      ERun true (@init K Σ C) (fun _ => PRun) γ ph ->
      exists γ' ph', ERun false γ ph γ' ph' /\ AllRun ph' /\ quiet K_eq_dec Σ prog γ'.
    Proof. exact (rewind_settles_run true _ γ ph (tinvw_init K_eq_dec Σ prog)). Qed.
  End Live.
  (** ** A rewind goes deeper at most [|cdeps c|] times

      [es_deeper] must drop at least one key that is still a dependency of
      the fiber's component ([deeper_progress]). Along a stretch of an
      extended run during which fiber [n] never is in [PRun] (one rewind,
      from [es_rewind] to the next [es_resume] / [es_rew_unloaded] /
      [es_unloaded]), the number of declared keys of [n]'s component never
      grows and drops at each [es_deeper] ([deeper_bound]); so the rewind
      goes deeper at most as many times as the component it started from
      ([es_rewind] keeps the component) has declared keys. *)
  Lemma kdrop_length ks l : length (kdrop ks l) <= length l.
  Proof.
    induction l as [|k l IH]; [reflexivity|]; unfold kdrop in *; cbn [filter length].
    destruct (negb (kmem k ks)); cbn [length]; lia.
  Qed.

  Lemma kdrop_length_lt ks l k : In k l -> kmem k ks = true -> length (kdrop ks l) < length l.
  Proof.
    intros Hin Hk; induction l as [|k' l IH]; [destruct Hin|]; unfold kdrop in *; cbn [filter length].
    destruct Hin as [->|Hin].
    - rewrite Hk; cbn [negb]; pose proof (kdrop_length ks l); unfold kdrop in *; lia.
    - specialize (IH Hin); destruct (negb (kmem k' ks)); cbn [length]; lia.
  Qed.

  Lemma deeper_progress c ks ks' : ks' <> [] -> (forall k, In k ks' -> In k (cdeps c) /\ kmem k ks = false) ->
    length (cdeps (drop c (ks ++ ks'))) < length (cdeps (drop c ks)) /\
    (forall k, In k (cdeps (drop c (ks ++ ks'))) -> In k (cdeps (drop c ks))) /\
    length (cdeps (drop c ks)) <= length (cdeps c).
  Proof.
    intros Hne Hnew; rewrite !Hdeps, <- kdrop_app; split; [|split; [|apply kdrop_length]].
    - destruct ks' as [|k ks'']; [contradiction|].
      destruct (Hnew k (or_introl eq_refl)) as [Hk1 Hk2].
      apply (kdrop_length_lt _ _ k); [apply in_kdrop; auto | apply kmem_iff; left; reflexivity].
    - intros k Hk; apply in_kdrop in Hk as [Hk _]; exact Hk.
  Qed.

  Definition dstep (x y : Phase) : nat := match x, y with PGive _, PWait _ _ => 1 | _, _ => 0 end.

  (** A stretch of an extended run during which [n] is never in [PRun];
      [d] counts its [es_deeper] steps at [n] (the only steps from [PGive]
      to [PWait]). *)
  Inductive DRun (b : bool) (n : nat) : nat -> State -> Ph -> State -> Ph -> Prop :=
  | dr_nil γ ph : DRun b n 0 γ ph γ ph
  | dr_cons γ ph γ1 ph1 γ2 ph2 d :
      ph n <> PRun -> ph1 n <> PRun -> EStep b γ ph γ1 ph1 -> DRun b n d γ1 ph1 γ2 ph2 ->
      DRun b n (dstep (ph n) (ph1 n) + d) γ ph γ2 ph2.

  Definition mu (γ : State) (n : nat) : nat :=
    match fibers γ n with Some f => length (cdeps (fcomp f)) | None => 0 end.

  Lemma mu_same γ γ' n f : fibers γ n = Some f ->
    (exists f', fibers γ' n = Some f' /\ fcomp f' = fcomp f) -> mu γ' n = mu γ n.
  Proof. intros Hn (f' & Hn' & E); unfold mu; rewrite Hn, Hn', E; reflexivity. Qed.

  Lemma frame_comp γ γ' m n f : Frame γ γ' m -> m <> n -> fibers γ n = Some f ->
    exists f', fibers γ' n = Some f' /\ fcomp f' = fcomp f.
  Proof.
    intros Fr Hm Hn; destruct (Fr n (not_eq_sym Hm)) as [E|[(fm & d & H1 & H2)|E]]; [| |congruence].
    - exists f; split; [congruence | reflexivity].
    - rewrite Hn in H1; injection H1 as <-; eexists; split; [exact H2 | reflexivity].
  Qed.

  Lemma setlife_comp γ m g (l : Life) n f : fibers γ m = Some g -> fibers γ n = Some f ->
    exists f', fibers (set_life Σ γ m g l) n = Some f' /\ fcomp f' = fcomp f.
  Proof.
    intros Hm Hn; rewrite fibers_set_life; destruct (Nat.eqb_spec n m) as [->|].
    - rewrite Hm in Hn; injection Hn as <-; eexists; split; [reflexivity | reflexivity].
    - exists f; auto.
  Qed.

  Lemma mu_setfiber γ m g n : m <> n -> mu (set_fiber Σ γ m g) n = mu γ n.
  Proof. intros Hm; unfold mu; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Nat.eqb_sym, Hm; reflexivity. Qed.

  (** Orchestration never changes the component of a present fiber. *)
  Lemma orch_comp γ γ' ph (ℓ : @Label C) n f : WF γ -> orch_ok ph ℓ -> step γ ℓ = Some γ' -> fibers γ n = Some f ->
    exists f', fibers γ' n = Some f' /\ fcomp f' = fcomp f.
  Proof.
    intros W Ho H Hn.
    pose proof (wf_names _ _ _ _ W n f Hn) as Hlt.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [orch_ok] in Ho; try contradiction.
    - cbn [Calculus.step] in H; destruct (conflict _ _ _ _ _); [discriminate|]; injection H as <-.
      exists f; split; [|reflexivity]; cbn; unfold fupd.
      destruct (Nat.eqb_spec n (next γ)); [lia | exact Hn].
    - cbn [Calculus.step] in H; destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate]; injection H as <-.
      cbn; unfold fupd; destruct (Nat.eqb_spec n x) as [->|]; [rewrite Hx in Hn; injection Hn as <-|];
        eexists; split; try reflexivity; exact Hn.
    - cbn [Calculus.step] in H; destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (life fx) as [[z|]| | |]; try discriminate; injection H as <-; exact (setlife_comp γ x fx _ n f Hx Hn).
    - cbn [Calculus.step] in H; destruct (fibers γ x) as [fx|] eqn:Hx; [|discriminate].
      destruct (life fx) as [| |acc w|]; try discriminate.
      destruct (nth_error _ _) as [c|]; [|discriminate].
      destruct (disposed fx || conflict _ _ _ _ c); [discriminate|]; injection H as <-.
      rewrite fibers_set_life; destruct (Nat.eqb_spec n x) as [->|].
      + rewrite Hx in Hn; injection Hn as <-; eexists; split; reflexivity.
      + exists f; split; [|reflexivity]; cbn; unfold fupd.
        destruct (Nat.eqb_spec n (next γ)); [lia | exact Hn].
    - destruct (restart_shape _ _ _ γ γ' x H) as (fx & acc & w & Hx & _ & _ & ->); exact (setlife_comp γ x fx _ n f Hx Hn).
  Qed.

  Lemma dstep_same x : dstep x x = 0.
  Proof. destruct x; reflexivity. Qed.

  Lemma step_mu b γ ph γ' ph' n : WF γ -> PhI γ ph -> EStep b γ ph γ' ph' -> ph n <> PRun -> ph' n <> PRun ->
    dstep (ph n) (ph' n) + mu γ' n <= mu γ n.
  Proof.
    intros W PI H Hr Hr'.
    destruct (fibers γ n) as [f|] eqn:Hn; [|exfalso; exact (Hr (ph_none _ _ PI n Hn))].
    assert (Same : forall m, m <> n -> forall ℓ, In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' ->
              mu γ' n = mu γ n).
    { intros m Hm ℓ Hin Hs; apply (mu_same γ γ' n f Hn); exact (frame_comp γ γ' m n f (frame_lc γ γ' m ℓ W Hin Hs) Hm Hn). }
    destruct H as [γ ph m ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph m g ks γ' Hm Hp Hpar Hpv H
                  |γ ph m γ' Hp H|γ ph m ks γ' Hp H|γ ph m g ks acc w P Hm Hp Hl HKp Htr
                  |γ ph m g c ks P acc w t Hm Hp Hl Hd Hr0 Hw|γ ph m c ks γ' Hp H|γ ph m g c ks ks' acc w P Hm Hp Hc Hl HKp Hne Hnew Htr|γ ph m c γ1 f1 Hp H H1|γ ph m ks γ' Hp H].
    - rewrite dstep_same; destruct (Nat.eq_dec m n) as [->|Hmn]; [contradiction|].
      rewrite (Same m Hmn ℓ Hin H); lia.
    - rewrite dstep_same; rewrite (mu_same γ γ' n f Hn (orch_comp γ γ' ph ℓ n f W Ho H Hn)); lia.
    - destruct (Nat.eq_dec m n) as [->|Hmn]; [contradiction|]; rewrite phset_ne, dstep_same by auto.
      destruct H as [H|H]; [rewrite (Same m Hmn (LDivert m) ltac:(cbn; tauto) H) | rewrite (Same m Hmn (LLeave m) ltac:(cbn; tauto) H)]; lia.
    - rewrite dstep_same; destruct (Nat.eq_dec m n) as [->|Hmn].
      + destruct (undo_shape γ γ' n f H Hn) as (u & acc & w & z & _ & Hn' & _).
        rewrite (mu_same γ γ' n f Hn (ex_intro _ _ (conj Hn' eq_refl))); lia.
      + rewrite (Same m Hmn (LUndo m) ltac:(cbn; tauto) H); lia.
    - destruct (Nat.eq_dec m n) as [->|Hmn]; [rewrite phset_eq in Hr'; contradiction|].
      rewrite phset_ne, dstep_same by auto; rewrite (Same m Hmn (LUnloaded m) ltac:(cbn; tauto) H); lia.
    - destruct (Nat.eq_dec m n) as [->|Hmn].
      + rewrite Hp; cbn [dstep]; unfold mu; cbn; unfold fupd; rewrite Nat.eqb_refl, Hn; cbn [Calculus.comp].
        rewrite Hm in Hn; injection Hn as <-; rewrite Hdeps; pose proof (kdrop_length ks (cdeps (fcomp g))); lia.
      + rewrite phset_ne, dstep_same, mu_setfiber by auto; lia.
    - destruct (Nat.eq_dec m n) as [->|Hmn]; [rewrite phset_eq in Hr'; contradiction|].
      rewrite phset_ne, dstep_same, mu_setfiber by auto; lia.
    - assert (E : mu γ' n = mu γ n).
      { apply (mu_same γ γ' n f Hn).
        destruct (fibers γ m) as [g|] eqn:Hg.
        2: { destruct H as [H|H]; cbn [Calculus.step] in H; rewrite Hg in H; discriminate. }
        destruct H as [H|H].
        - destruct (restart_shape _ _ _ γ γ' m H) as (g' & acc & w & Hg' & _ & _ & ->); exact (setlife_comp γ m g' _ n f Hg' Hn).
        - destruct (divert_shape γ γ' m g H Hg) as (P & acc & w & _ & ->); exact (setlife_comp γ m g _ n f Hg Hn). }
      rewrite E; destruct (Nat.eq_dec m n) as [->|Hmn]; [rewrite phset_eq, Hp; cbn; lia|].
      rewrite phset_ne, dstep_same by auto; lia.
    - destruct (Nat.eq_dec m n) as [->|Hmn].
      + rewrite phset_eq, Hp; cbn [dstep]; unfold mu; cbn; unfold fupd; rewrite Nat.eqb_refl, Hn; cbn [Calculus.comp].
        rewrite Hm in Hn; injection Hn as <-; rewrite Hc.
        destruct (deeper_progress c ks ks' Hne Hnew) as [Hlt _]; lia.
      + rewrite phset_ne, dstep_same, mu_setfiber by auto; lia.
    - destruct (Nat.eq_dec m n) as [->|Hmn]; [rewrite phset_eq in Hr'; contradiction|].
      rewrite phset_ne, dstep_same by auto.
      rewrite mu_setfiber by exact Hmn.
      rewrite (mu_same γ γ1 n f Hn (frame_comp γ γ1 m n f (frame_lc γ γ1 m (LUnloaded m) W ltac:(cbn; tauto) H) Hmn Hn)); lia.
    - rewrite dstep_same; destruct (Nat.eq_dec m n) as [->|Hmn].
      + assert (E : mu γ' n = mu γ n).
        { apply (mu_same γ γ' n f Hn).
          cbn [Calculus.step] in H; rewrite Hn in H.
          destruct (life f) as [| | |[|[| |x] acc] w z]; try discriminate.
          destruct (fibers γ x) as [gx|] eqn:Hx; [|discriminate].
          destruct (_ || _); [discriminate|]; injection H as <-.
          cbn; unfold fupd; destruct (Nat.eqb_spec n x) as [<-|].
          - rewrite Hx in Hn; injection Hn as <-; eexists; split; reflexivity.
          - exists f; split; [exact Hn | reflexivity]. }
        rewrite E; lia.
      + rewrite (Same m Hmn (LRetireChild m) ltac:(cbn; tauto) H); lia.
  Qed.
  Theorem deeper_bound b n d γ ph γ' ph' : WF γ -> PhI γ ph -> DRun b n d γ ph γ' ph' -> d + mu γ' n <= mu γ n.
  Proof.
    intros W PI R; revert W PI; induction R as [γ ph|γ ph γ1 ph1 γ2 ph2 d Hr Hr1 S R IH]; intros W PI; [lia|].
    destruct (ext_wf_step b γ ph γ1 ph1 W PI S) as [W1 PI1].
    pose proof (step_mu b γ ph γ1 ph1 n W PI S Hr Hr1); specialize (IH W1 PI1); lia.
  Qed.

  (** At most as many steps [es_deeper] as the fiber's component at the
      start has declared keys. Started in [PRew] (just after [es_rewind]),
      that component is the one the rewind started from; started in
      [PWait c ks] or [PGive c], the bound is [length (cdeps c)]. *)
  Corollary deeper_bound_from b n d γ ph γ' ph' f : WF γ -> PhI γ ph -> fibers γ n = Some f ->
    DRun b n d γ ph γ' ph' -> d <= length (cdeps (fcomp f)).
  Proof.
    intros W PI Hn R; pose proof (deeper_bound b n d γ ph γ' ph' W PI R) as B; unfold mu in B at 2; rewrite Hn in B; lia.
  Qed.

  Corollary deeper_bound_wait b n d γ ph γ' ph' c : WF γ -> PhI γ ph -> ((exists ks, ph n = PWait c ks) \/ ph n = PGive c) ->
    DRun b n d γ ph γ' ph' -> d <= length (cdeps c).
  Proof.
    intros W PI Hp R; pose proof (deeper_bound b n d γ ph γ' ph' W PI R) as B.
    assert (F : exists f ks, fibers γ n = Some f /\ fcomp f = drop c ks).
    { pose proof (ph_f _ _ PI n) as F; destruct Hp as [[ks Hp]|Hp]; rewrite Hp in F; cbn in F.
      - destruct F as (f & P & acc & w & Hn & _ & _ & Hc & _); eauto.
      - destruct F as (f & ks & acc & w & z & Hn & _ & Hc & _); eauto. }
    destruct F as (f & ks & Hn & Hc); unfold mu in B at 2; rewrite Hn, Hc, Hdeps in B.
    pose proof (kdrop_length ks (cdeps c)); lia.
  Qed.
  (** ** Async safety, on the program side

      vHarness (IPADS, arXiv 2612.20556, 2026) names three conditions an
      agent harness must keep under cancellation, steering, hot reload and
      crashes, and checks them in a verified kernel kept beside the
      unchanged plugin runtime. Here they are stated for the calculus with
      rewinds, where a body reaches the world only through requests: each
      operation the runtime performs is recorded as an item [UOp k p t g]
      under a fresh token [t], and undoing the item cancels the request.

      1. [async_once] (every call paired with its result): every recorded
         request was issued ([t < next]) and is recorded once, by one fiber
         and at one place in its accumulator. With [rewind_no_trace]
         (undone items leave no trace in the bindings), each request is at
         every point either held exactly once or cancelled.
      2. [async_no_revival], [async_stale] (a stale approval never runs):
         every record of an old request (token below the counter at an
         earlier state) was held by the same fiber then. A rewind, or any
         undo, cannot bring a cancelled request back or move it to another
         fiber; whatever runs after the rewind is a new request under a
         new token.
      3. [async_withdraw] (hot reload does not break a live dependency):
         when [L-Undo] withdraws a provision [UProv k p], no other fiber
         resolves [p], no fiber holds a request on [(k, p)], the binding
         is gone, and no fiber's view still names [k].

      Hypotheses: only the table ones ([Hdeps], [Hprovs], [Hbody]). Runs may
      orchestrate (reactions included) and rewind; 1 and 3 hold on every
      state reached from [init], 2 along every run from a [WF] state with
      [PhI]. The invariant carried is [AInv]: [TInvW], the token order of
      each accumulator ([TokOrd]) and [NoMigration.OpSrc].

      Unlike vHarness, nothing here can bypass the runtime: a body is a
      [Prog], and [Prog] has no other way to act. *)
  Section Async.
    Local Notation OpSrc := (NoMigration.OpSrc K_eq_dec Σ prog).
    Local Notation OpOK := (NoMigration.OpOK K_eq_dec Σ prog).

    Fixpoint toks (l : list Undo) : list nat :=
      match l with
      | [] => []
      | UOp _ _ _ t _ :: l' => t :: toks l'
      | _ :: l' => toks l'
      end.

    Lemma in_toks t l : In t (toks l) <-> exists k p g, In (UOp Σ k p t g) l.
    Proof.
      induction l as [|u l IH]; cbn; [split; [intros []|intros (? & ? & ? & [])]|].
      destruct u as [k p t' g|k p|m]; cbn; rewrite IH; split.
      - intros [<-|(k' & p' & g' & H)]; [exists k, p, g; left; reflexivity | exists k', p', g'; right; exact H].
      - intros (k' & p' & g' & [E|H]); [injection E as -> -> -> ->; left; reflexivity | right; exists k', p', g'; exact H].
      - intros (k' & p' & g' & H); exists k', p', g'; right; exact H.
      - intros (k' & p' & g' & [E|H]); [discriminate | exists k', p', g'; exact H].
      - intros (k' & p' & g' & H); exists k', p', g'; right; exact H.
      - intros (k' & p' & g' & [E|H]); [discriminate | exists k', p', g'; exact H].
    Qed.

    Lemma ss_gt_nodup (l : list nat) : StronglySorted gt l -> NoDup l.
    Proof.
      induction 1 as [|x l S IH F]; constructor; auto.
      intros Hx; rewrite Forall_forall in F; specialize (F x Hx); lia.
    Qed.

    (** Tokens in each accumulator are strictly decreasing, newest first. *)
    Definition TokOrd (γ : State) : Prop :=
      forall m f, fibers γ m = Some f -> StronglySorted gt (toks (acc_of (life f))).

    Record AInv (γ : State) : Prop := {
      ai_t : TInvW K_eq_dec Σ prog γ;
      ai_ord : TokOrd γ;
      ai_src : OpSrc γ
    }.

    Lemma ainv_init : AInv (@init K Σ C).
    Proof.
      split; [exact (tinv_w _ _ _ _ _ (tinv_init K_eq_dec Σ prog 0)) | intros m f H; discriminate |].
      exact (NoMigration.opsrc_init K_eq_dec Σ prog).
    Qed.

    (** How one accumulator changes in a step: unchanged, one item popped,
        or one item pushed, an operation item then under the token [next γ]. *)
    Definition AccMove (γ : State) (a a' : list Undo) : Prop :=
      a' = a \/ (exists u, a = u :: a') \/
      (exists u, a' = u :: a /\ forall k p t g, u = UOp Σ k p t g -> t = next γ).

    Lemma core_acc (γ γ' : State) ℓ m (fm' : Fiber) : WF γ -> step γ ℓ = Some γ' -> fibers γ' m = Some fm' ->
      acc_of (life fm') <> [] -> exists fm, fibers γ m = Some fm /\ AccMove γ (acc_of (life fm)) (acc_of (life fm')).
    Proof.
      intros W H Hm Hne.
      destruct (NoMigration.acc_step K_eq_dec Σ prog γ γ' ℓ m fm' W H Hm Hne)
        as (fm & Hfm & _ & _ & _ & [E|[E|(u & E & _ & Pu)]]); exists fm; split; auto; unfold AccMove.
      - left; exact E.
      - right; left; exact E.
      - right; right; exists u; split; [exact E|]; intros k p t g Eu; exact (proj1 (Pu k p t g Eu)).
    Qed.

    Lemma swap_acc (γ : State) n (f f' : Fiber) m (fm' : Fiber) :
      fibers (set_fiber Σ γ n f') m = Some fm' -> fibers γ n = Some f -> acc_of (life f') = acc_of (life f) ->
      exists fm, fibers γ m = Some fm /\ acc_of (life fm') = acc_of (life fm).
    Proof. intros H Hn Ha; apply fibers_set_fiber_inv in H as [[-> ->]|[_ H]]; eauto. Qed.

    Lemma estep_acc b γ ph γ' ph' m fm' : WF γ -> EStep b γ ph γ' ph' ->
      fibers γ' m = Some fm' -> acc_of (life fm') <> [] ->
      exists fm, fibers γ m = Some fm /\ AccMove γ (acc_of (life fm)) (acc_of (life fm')).
    Proof.
      intros W H Hm Hne.
      destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv [H|H]
                    |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                    |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp [H|H]|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne' Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H];
        try exact (core_acc _ _ _ m fm' W H Hm Hne).
      - destruct (swap_acc γ n f _ m fm' Hm Hn ltac:(cbn; rewrite Hl; reflexivity)) as (fm & H1 & E).
        exists fm; split; [exact H1 | left; exact E].
      - destruct (swap_acc γ n f _ m fm' Hm Hn ltac:(cbn; rewrite Hl; reflexivity)) as (fm & H1 & E).
        exists fm; split; [exact H1 | left; exact E].
      - destruct (swap_acc γ n f _ m fm' Hm Hn ltac:(cbn; rewrite Hl; reflexivity)) as (fm & H1' & E).
        exists fm; split; [exact H1' | left; exact E].
      - destruct (swap_acc γ1 n f1 _ m fm' Hm H1 eq_refl) as (fm1 & Hm1 & E1).
        rewrite E1 in Hne |- *; exact (core_acc _ _ _ m fm1 W H Hm1 Hne).
    Qed.

    Lemma step_next_r (γ γ' : State) ℓ : step γ ℓ = Some γ' -> next γ <= next γ'.
    Proof.
      intros H; destruct ℓ; cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
        repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
        try discriminate; injection H as <-; cbn; lia.
    Qed.

    Lemma estep_next b γ ph γ' ph' : EStep b γ ph γ' ph' -> next γ <= next γ'.
    Proof.
      intros H.
      destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv [H|H]
                    |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                    |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp [H|H]|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne' Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H];
        try exact (step_next_r _ _ _ H); cbn; lia.
    Qed.

    Lemma ext_tokord b γ ph γ' ph' : TInvW K_eq_dec Σ prog γ -> TokOrd γ -> EStep b γ ph γ' ph' -> TokOrd γ'.
    Proof.
      intros T O H m fm' Hm.
      assert (D : acc_of (life fm') = [] \/ acc_of (life fm') <> [])
        by (destruct (acc_of (life fm')); [left|right]; congruence).
      destruct D as [E|Hne]; [rewrite E; constructor|].
      destruct (estep_acc b γ ph γ' ph' m fm' (tw_wf _ _ _ _ T) H Hm Hne) as (fm & Hfm & [E|[(u & E)|(u & E & Hu)]]);
        pose proof (O m fm Hfm) as S.
      - rewrite E; exact S.
      - rewrite E in S; destruct u as [k p t g|k p|m0]; cbn in S; [exact (proj1 (StronglySorted_inv S)) | exact S | exact S].
      - rewrite E; destruct u as [k p t g|k p|m0]; cbn; [|exact S|exact S].
        constructor; [exact S|]; rewrite (Hu k p t g eq_refl); apply Forall_forall; intros x Hx.
        apply in_toks in Hx as (k' & p' & g' & Hx).
        destruct (proj2 (pv_fib Σ prog γ (tw_prov _ _ _ _ T) m fm Hfm) k' p' x g' Hx) as (_ & Hlt & _); lia.
    Qed.

    Lemma opsrc_swap (γ : State) n (f' : Fiber) : OpSrc γ ->
      (forall l1 k p t g l2, acc_of (life f') = l1 ++ UOp Σ k p t g :: l2 -> OpOK f' k p l2) ->
      OpSrc (set_fiber Σ γ n f').
    Proof.
      intros OS Hf m fm l1 k p t g l2 Hm Ha.
      apply fibers_set_fiber_inv in Hm as [[-> ->]|[_ Hm]]; [exact (Hf _ _ _ _ _ _ Ha) | exact (OS m fm l1 k p t g l2 Hm Ha)].
    Qed.

    (** An item of a fiber with no provide item names its view. *)
    Lemma opok_noup (γ : State) n (f : Fiber) l1 k p t g l2 : OpSrc γ -> fibers γ n = Some f ->
      NoUP (acc_of (life f)) -> acc_of (life f) = l1 ++ UOp Σ k p t g :: l2 ->
      kmem k (cdeps (fcomp f)) = true /\ In (k, p) (view_of (life f)).
    Proof.
      intros OS Hn NU Ha; pose proof (OS n f l1 k p t g l2 Hn Ha) as Ok; unfold NoMigration.OpOK in Ok.
      destruct (kmem k (cdeps (fcomp f))) eqn:E; [split; [reflexivity | exact Ok]|].
      exfalso; apply (NU k p); rewrite Ha; apply in_or_app; right; right; exact Ok.
    Qed.

    Lemma opok_of (f' : Fiber) k p l2 : kmem k (cdeps (fcomp f')) = true -> In (k, p) (view_of (life f')) ->
      OpOK f' k p l2.
    Proof. intros E V; unfold NoMigration.OpOK; rewrite E; exact V. Qed.

    Lemma kept_key ks (acc : list Undo) l1 k p t g l2 : Kept ks acc -> acc = l1 ++ UOp Σ k p t g :: l2 -> kmem k ks = false.
    Proof.
      intros Hkp Ha; destruct (Hkp (UOp Σ k p t g) ltac:(rewrite Ha; apply in_or_app; right; left; reflexivity))
        as (k0 & p0 & t0 & g0 & E & Hk); injection E as -> _ _ _; exact Hk.
    Qed.

    Lemma kmem_kdrop k ks (l : list K) : kmem k l = true -> kmem k ks = false -> kmem k (kdrop ks l) = true.
    Proof. intros E1 E2; apply kmem_iff, in_kdrop; split; [apply kmem_iff; exact E1 | exact E2]. Qed.

    Lemma ext_opsrc b γ ph γ' ph' : WF γ -> PhI γ ph -> OpSrc γ -> EStep b γ ph γ' ph' -> OpSrc γ'.
    Proof.
      intros W PI OS H.
      destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' _ Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv [H|H]
                    |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                    |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp [H|H]|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne' Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H];
        try exact (NoMigration.opsrc_step K_eq_dec Σ prog _ _ _ W OS H).
      - (* es_done *)
        pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
        apply opsrc_swap; [exact OS|]; cbn; intros l1 k p t g l2 Ha.
        assert (NU : NoUP (acc_of (life f))) by (rewrite Hl; exact (kept_noup ks acc HKp)).
        destruct (opok_noup γ n f l1 k p t g l2 OS Hn NU ltac:(rewrite Hl; exact Ha)) as [Ek Vk].
        rewrite Hl in Vk; cbn in Vk; pose proof (kept_key ks acc l1 k p t g l2 HKp Ha) as Hk.
        apply opok_of; cbn; [rewrite Hdeps; exact (kmem_kdrop k ks _ Ek Hk) | apply in_wdrop; split; assumption].
      - (* es_resume *)
        pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
        destruct F as (f0 & P0 & acc0 & w0 & [= <-] & _ & Hpvc & Hc & Hl0 & _).
        assert (NU : NoUP (acc_of (life f))) by (rewrite Hl0; exact (proj1 (proj2 Hpvc))).
        apply opsrc_swap; [exact OS|]; cbn; intros l1 k p t' g l2 Ha.
        destruct (opok_noup γ n f l1 k p t' g l2 OS Hn NU ltac:(rewrite Hl; exact Ha)) as [Ek Vk].
        rewrite Hl in Vk; cbn in Vk; rewrite Hc, Hdeps in Ek; rewrite <- Hw in Vk.
        apply kmem_iff, in_kdrop in Ek as [Ek _]; apply in_wdrop in Vk as [Vk _].
        apply opok_of; cbn; [apply kmem_iff; exact Ek | exact Vk].
      - (* es_deeper *)
        pose proof (ph_f _ _ PI n) as F; rewrite Hp, Hn in F; cbn in F.
        destruct F as (f0 & ks0 & acc0 & w0 & z0 & [= <-] & _ & _ & Hl0 & _ & Hpc).
        assert (NU : NoUP (acc_of (life f))) by (rewrite Hl0; exact (proj2 Hpc)).
        apply opsrc_swap; [exact OS|]; cbn; intros l1 k p t g l2 Ha.
        destruct (opok_noup γ n f l1 k p t g l2 OS Hn NU ltac:(rewrite Hl; exact Ha)) as [Ek Vk].
        rewrite Hl in Vk; cbn in Vk; pose proof (kept_key ks' acc l1 k p t g l2 HKp Ha) as Hk.
        apply opok_of; cbn.
        + rewrite Hdeps, <- kdrop_app, <- Hdeps, <- Hc; exact (kmem_kdrop k ks' _ Ek Hk).
        + apply in_wdrop; split; assumption.
      - (* es_unloaded *)
        pose proof (ph_f _ _ PI n) as F; rewrite Hp in F; cbn in F.
        destruct F as (f & ks & acc & w & z & Hn & _).
        destruct (unloaded_shape γ γ1 n f H Hn) as (w' & z' & _ & ->).
        rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-.
        apply opsrc_swap; [exact (NoMigration.opsrc_step K_eq_dec Σ prog _ _ _ W OS H)|].
        cbn; intros l1 k p t g l2 Ha; destruct l1; discriminate.
    Qed.

    Lemma ainv_step b γ ph γ' ph' : AInv γ -> PhI γ ph -> EStep b γ ph γ' ph' -> AInv γ' /\ PhI γ' ph'.
    Proof.
      intros [T O S] PI H.
      destruct (ext_tinvw b γ ph γ' ph' T PI H) as [T' PI'].
      split; [split|exact PI'].
      - exact T'.
      - exact (ext_tokord b γ ph γ' ph' T O H).
      - exact (ext_opsrc b γ ph γ' ph' (tw_wf _ _ _ _ T) PI S H).
    Qed.

    Lemma ainv_run b γ ph γ' ph' : AInv γ -> PhI γ ph -> ERun b γ ph γ' ph' -> AInv γ' /\ PhI γ' ph'.
    Proof.
      intros A PI R; induction R as [|γ ph γ1 ph1 γ2 ph2 S R IH]; [auto|].
      destruct (ainv_step b γ ph γ1 ph1 A PI S); auto.
    Qed.

    Lemma ainv_reach b γ ph : ERun b (@init K Σ C) (fun _ => PRun) γ ph -> AInv γ.
    Proof. intros R; exact (proj1 (ainv_run b _ _ γ ph ainv_init (phi_init _) R)). Qed.

    (** 1. Every recorded request was issued and is recorded once. *)
    Theorem async_once b γ ph : ERun b (@init K Σ C) (fun _ => PRun) γ ph ->
      (forall m f k p t g, fibers γ m = Some f -> In (UOp Σ k p t g) (acc_of (life f)) -> t < next γ) /\
      (forall m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t, fibers γ m1 = Some f1 -> fibers γ m2 = Some f2 ->
         In (UOp Σ k1 p1 t g1) (acc_of (life f1)) -> In (UOp Σ k2 p2 t g2) (acc_of (life f2)) -> m1 = m2) /\
      (forall m f, fibers γ m = Some f -> NoDup (toks (acc_of (life f)))).
    Proof.
      intros R; destruct (ainv_reach b γ ph R) as [T O _].
      pose proof (tw_prov _ _ _ _ T) as Pv; split; [|split].
      - intros m f k p t g Hm Hin; exact (proj1 (proj2 (proj2 (pv_fib Σ prog γ Pv m f Hm) k p t g Hin))).
      - intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t H1 H2 I1 I2.
        destruct (Nat.eq_dec m1 m2) as [E|Hne]; [exact E|].
        exfalso; exact (pv_tok Σ prog γ Pv m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2).
      - intros m f Hm; exact (ss_gt_nodup _ (O m f Hm)).
    Qed.

    (** 2. A record of an old request was held by the same fiber before. *)
    Theorem async_no_revival b γ ph γ' ph' m f' k p t g :
      WF γ -> PhI γ ph -> ERun b γ ph γ' ph' ->
      fibers γ' m = Some f' -> In (UOp Σ k p t g) (acc_of (life f')) -> t < next γ ->
      exists f, fibers γ m = Some f /\ In (UOp Σ k p t g) (acc_of (life f)).
    Proof.
      intros W PI R; revert W PI f'.
      induction R as [γ ph|γ ph γ1 ph1 γ2 ph2 S R IH]; intros W PI f' Hm Hin Ht; [eauto|].
      destruct (ext_wf_step b γ ph γ1 ph1 W PI S) as [W1 PI1].
      pose proof (estep_next b γ ph γ1 ph1 S) as Hnx.
      destruct (IH W1 PI1 f' Hm Hin ltac:(lia)) as (f1 & H1 & I1).
      assert (Hne : acc_of (life f1) <> []) by (intros E; rewrite E in I1; destruct I1).
      destruct (estep_acc b γ ph γ1 ph1 m f1 W S H1 Hne) as (f0 & H0 & [E|[(u & E)|(u & E & Hu)]]);
        exists f0; split; auto.
      - rewrite <- E; exact I1.
      - rewrite E; right; exact I1.
      - rewrite E in I1; destruct I1 as [Eu|I1]; [|exact I1].
        exfalso; rewrite (Hu k p t g Eu) in Ht; lia.
    Qed.

    (** A request cancelled (held nowhere) stays cancelled. *)
    Corollary async_stale b γ ph γ' ph' t : WF γ -> PhI γ ph -> ERun b γ ph γ' ph' -> t < next γ ->
      (forall m f k p g, fibers γ m = Some f -> ~ In (UOp Σ k p t g) (acc_of (life f))) ->
      forall m f k p g, fibers γ' m = Some f -> ~ In (UOp Σ k p t g) (acc_of (life f)).
    Proof.
      intros W PI R Ht N m f k p g Hm Hin.
      destruct (async_no_revival b γ ph γ' ph' m f k p t g W PI R Hm Hin Ht) as (f0 & H0 & I0).
      exact (N m f0 k p g H0 I0).
    Qed.

    (** 3. A provision is withdrawn only once nothing uses it. *)
    Theorem async_withdraw b γ ph γ' n f k p acc w z :
      ERun b (@init K Σ C) (fun _ => PRun) γ ph ->
      fibers γ n = Some f -> life f = Unloading Σ (UProv Σ k p :: acc) w z ->
      step γ (LUndo n) = Some γ' ->
      (forall m, m <> n -> resolves Σ γ m p = false) /\
      (forall m fm t g, fibers γ m = Some fm -> ~ In (UOp Σ k p t g) (acc_of (life fm))) /\
      binds γ' k = None /\
      (forall m fm q, fibers γ' m = Some fm -> ~ In (k, q) (view_of (life fm))).
    Proof.
      intros R Hn Hl H.
      destruct (ainv_reach b γ ph R) as [T _ OS]; pose proof (tw_wf _ _ _ _ T) as W.
      pose proof (preservation K_eq_dec Σ prog γ γ' _ W H) as W'.
      cbn [Calculus.step] in H; rewrite Hn, Hl in H.
      destruct (held Σ γ n (UProv Σ k p :: acc)) eqn:Hh; [discriminate|].
      assert (Hr : relied Σ γ n p = false) by (unfold held in Hh; cbn in Hh; apply orb_false_iff in Hh; exact (proj1 Hh)).
      destruct (wf_uprov _ _ _ _ W n f k p Hn ltac:(rewrite Hl; left; reflexivity)) as (b0 & Hb & Hp & _).
      assert (Hb' : binds γ' k = None).
      { cbn [undo_step] in H; rewrite Hr, Hb, Hp, Nat.eqb_refl in H; injection H as <-.
        cbn; unfold bupd, keqb; destruct (K_eq_dec k k) as [_|E]; [reflexivity | contradiction]. }
      split; [|split; [|split]].
      - intros m Hmn; destruct (resolves Σ γ m p) eqn:Er; [|reflexivity].
        assert (Hm : exists fm, fibers γ m = Some fm)
          by (unfold resolves in Er; destruct (fibers γ m) as [fm|]; [exists fm; reflexivity | discriminate]).
        destruct Hm as (fm & Hm).
        assert (Hr' : relied Σ γ n p = true).
        { unfold relied; apply existsb_exists; exists m; split; [exact (in_names K_eq_dec Σ prog γ m fm W Hm)|].
          rewrite Er, andb_true_r; apply negb_true_iff, Nat.eqb_neq; exact Hmn. }
        congruence.
      - exact (NoMigration.withdraw_no_items K_eq_dec Σ prog γ n f k p acc w z W OS Hn Hl Hh).
      - exact Hb'.
      - intros m fm q Hm Hin; destruct (wf_view _ _ _ _ W' m fm k q Hm Hin) as (b1 & E & _); congruence.
    Qed.
  End Async.

End Rewind.
