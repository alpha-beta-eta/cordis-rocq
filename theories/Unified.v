(** * One statement for the properties (docs/LEDGER.md, section 7)

    [Summary.v] bundles the four original properties. The properties
    proved since (reach, fault isolation, P1 to P4) each came with their
    own hypotheses; [docs/LEDGER.md] lists them side by side. Here they
    are put in one statement.

    The shape: one theorem, [unified_clauses], whose conclusion is a
    list of clauses, each under the premise its proof uses and no more.
    What differs between the properties in execution (one input at a
    settled state, a safe run) is not a premise of the theorem but part
    of the clause it concludes (LEDGER.md section 4).

    The premises:
    - none: [Safety], [GlitchP] (P2c, P2-tvc, P2s at transaction grain),
      [SubstP] (P1, P4 migration), [IsolationP] (C-loc, whose premises,
      rank and complete provision on the set only, are inside the clause);
    - [Ranked rank], a rank (no bound on it, no bound on the bodies):
      [ReachP] (L1), [OnceP] (L4), [FreshP] (Fresh);
    - [Obligations rank Rb], a rank with a bound (no bound on the
      bodies, TermWF.v): [Terminates];
    - [Acyclic Σ prog], [Above] has no cycle (a well-founded [Above],
      [WfAbove], and any rank give it; a rank with a bound gives
      [WfAbove], [rankb_wf]): [SettledP], [CleanP];
    - [RecTier G], the recovery tier [RevertibleU Σ prog G] and
      [Covers G]: [RecoveryP];
    - [ConfTier G rank], the confluence tier [ConfHypsU Σ prog G],
      [Covers G] and a rank ([RankInc]): [ConfluenceP]. No [TotalProv]:
      confluence under the service tier does not need it (StateConf.v,
      SpawnConf.v).
      Neither bounded bodies nor a bound on the rank. Both tiers ask
      well-behavedness (and, for confluence, uniform inverses and token
      irrelevance) only of operations some component body performs.
    The two tiers do not imply each other ([Services/Tiers.v]), and the
    relations of [RecTier] and [ConfTier] are chosen apart: a service
    that meets one tier only (a variable store meets recovery) still gets
    every clause but the other tier's.

    The clauses:
    1. [Safety]: reachable states are well formed;
    2. [Terminates]: lifecycle steps from a reachable state terminate;
       [SettledP]: a quiet reachable state is settled ([Liveness] is the
       two together);
    3. [RecoveryP]: an uninstalled fiber leaves the store as if its
       operations had never run;
    4. [ConfluenceP]: quiet, unfailed ends of runs with the same inputs
       agree up to renaming and agree with static assembly;
    4'. [CleanP]: when every insertion was disposed, a quiet end holds no
       fiber and no binding, failures allowed ([Summary.summary_clean0]);
    5. [ReachP]: after one input at a reachable settled state, a fiber
       outside the reach is untouched (L1);
    6. [OnceP]: there each fiber begins at most once, if no component
       spawns, or if the run is safe (L4);
    7. [IsolationP]: for a set of components closed under providers, the
       activity of its fibers at a reachable state where it is at rest
       does not depend on what happened outside (C-loc);
    8. [GlitchP]: every upstream holds one version per key (P2c), every
       life reads one version (P2-tvc), a life begins against a committed
       snapshot of versions (P2s);
    9. [FreshP]: after one input at a settled state a fiber begins and
       activates against a current upstream if no component spawns or the
       run is safe (Fresh);
    10. [SubstP]: a table related row by row to the running one can take
       over mid-run, and so can one related through a migration with a
       left inverse (P1, P4 migration).

    [Contract], the earlier single premise, asks both tiers under one
    relation; [unified] derives every clause from it, with isolation in
    its global form ([IsolationG]).

    P3 and P4's reload fix the service or the shape of the component
    names, so they are instances, stated after the section:
    [unified_events] for the event bus, [unified_reload] for components
    paired with their data (the confluence tier [ConfTier] of that
    table).

    The patient versions of L4 and Fresh, and the local forms of
    recovery and liveness ([RecoveryLoc.v], [LiveLoc.v]), have premises
    of their own that a global contract does not give (a schedule, a
    fairness condition, an invariant on a set); they stay in their
    files. *)

From Stdlib Require Import List PeanoNat Lia Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence SpawnConf Dynamic Compose Summary.
From Cordis Require Reach ReachOnce ReachSafe ClosureLoc Glitch GlitchTVC GlitchSerial
  GlitchFresh GlitchSafe Subst Migrate EventBus Events Ext.Reload.
Import ListNotations.

Section Unified.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation Reachable := (Reachable K_eq_dec Σ prog).
  Local Notation quiet := (quiet K_eq_dec Σ prog).
  Local Notation init := (@init K Σ C).

  (** ** The premises

      Each clause asks only what its proof uses. [Ranked]: providers rank
      below their dependents (the first part of [Obligations]); bodies
      need not be bounded. [RecTier G]: the recovery tier of the
      service and the table's [Covers G]. [ConfTier G]: the confluence
      tier of the service, [Covers G] and a rank ([RankInc], the first part
      of [Obligations]). The two tiers may use different
      relations: they do not imply each other ([Services/Tiers.v]). *)
  Definition Ranked (rank : C -> nat) : Prop :=
    forall c c', Above Σ prog c c' -> rank c < rank c'.

  Record RecTier (G : Op Σ -> Op Σ -> Prop) : Prop := {
    rt_rev : RevertibleU Σ prog G;
    rt_covers : Covers Σ prog G }.

  Record ConfTier (G : Op Σ -> Op Σ -> Prop) (rank : C -> nat) : Prop := {
    cf_conf : ConfHypsU Σ prog G;
    cf_covers : Covers Σ prog G;
    cf_rank : RankInc Σ prog rank }.

  Lemma obligations_ranked rank Rb : Obligations Σ prog rank Rb -> Ranked rank.
  Proof. intros (Hr & _); exact Hr. Qed.

  (** The earlier single premise: both tiers under one relation. It is
      the conjunction of [RecTier G] and [ConfTier G] for the same [G],
      so it holds for no table over a service that meets one tier only. *)
  Record Contract (G : Op Σ -> Op Σ -> Prop) (rank : C -> nat) (Rb : nat) : Prop := {
    ct_rev : Revertible Σ G;
    ct_conf : ConfHyps Σ G;
    ct_covers : Covers Σ prog G;
    ct_obl : Obligations Σ prog rank Rb;
    ct_total : TotalProv Σ prog }.

  Lemma contract_rec G rank Rb : Contract G rank Rb -> RecTier G.
  Proof. intros [Hr _ Hg _ _]; split; [exact (revertible_u Σ prog G Hr) | exact Hg]. Qed.

  Lemma contract_conf G rank Rb : Contract G rank Rb -> ConfTier G rank.
  Proof. intros [_ Hc Hg Ho _]; split; [exact (confhyps_u Σ prog G Hc) | exact Hg | exact (obligations_rank Σ prog _ _ Ho)]. Qed.

  (** ** The clauses *)
  Definition Safety : Prop :=
    forall γ : State, Reachable γ -> WF K_eq_dec Σ prog γ.

  Definition Terminates : Prop :=
    forall γ : State, Reachable γ -> NoInfiniteRun K_eq_dec Σ prog γ.

  Definition SettledP : Prop :=
    forall γ : State, Reachable γ -> quiet γ -> settled Σ prog γ.

  Definition Liveness : Prop :=
    forall γ : State, Reachable γ ->
      NoInfiniteRun K_eq_dec Σ prog γ /\ (quiet γ -> settled Σ prog γ).

  Definition RecoveryP : Prop :=
    forall n ls (γ : State) σ,
      shadow_run K_eq_dec Σ prog n init ls (fun _ => None) = Some (γ, σ) ->
      match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
      forall k, match binds Σ γ k, σ k with
                | Some b, Some s => bst Σ b ≃ s
                | None, None => True
                | _, _ => False
                end.

  Definition ConfluenceP : Prop :=
    (forall ins (γ1 γ2 : State) rs1 rs2,
       DRun K_eq_dec Σ prog init [] ins γ1 rs1 ->
       DRun K_eq_dec Σ prog init [] ins γ2 rs2 ->
       quiet γ1 -> quiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
       AgreeL Σ (slab rs1 ins) (slab rs2 ins) γ1 γ2) /\
    (forall ins (γ γs : State) rs rss,
       DRun K_eq_dec Σ prog init [] ins γ rs ->
       DRun K_eq_dec Σ prog init [] (map IIns (scomps ins)) γs rss ->
       quiet γ -> quiet γs -> NoFailed Σ γ -> NoFailed Σ γs ->
       AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs).

  (** When every component inserted was disposed again, a quiet end holds
      no fiber and no binding. Failures allowed. *)
  Definition CleanP : Prop :=
    forall ins (γ : State) rs,
      DRun K_eq_dec Σ prog init [] ins γ rs -> scomps ins = [] -> quiet γ ->
      (forall n, fibers Σ γ n = None) /\ (forall k, binds Σ γ k = None).

  (** A rank with a bound, the last two parts of [Obligations]. *)
  Definition RankB (rank : C -> nat) (Rb : nat) : Prop :=
    (forall c c', Above Σ prog c c' -> rank c < rank c') /\ (forall c, rank c <= Rb).

  (** [Above] well-founded. It implies [Acyclic Σ prog] ([acyclic_wf]),
      which is all that quiet-is-settled and [CleanP] use. *)
  Definition WfAbove : Prop := well_founded (fun c' c => Above Σ prog c c').

  Lemma rankb_wf rank Rb : RankB rank Rb -> WfAbove.
  Proof.
    intros [Hr Hb]; apply (well_founded_lt_compat C (fun c => Rb - rank c)).
    intros c' c HA; pose proof (Hr c c' HA); pose proof (Hb c'); lia.
  Qed.

  (** One input at a reachable settled state ([γ0], label [ℓ0] acting on
      fiber [n0]), the state [γ1] right after it. *)
  Definition OneInput (γ0 : State) ℓ0 n0 (γ1 : State) : Prop :=
    Reachable γ0 /\ settled Σ prog γ0 /\ Reach.InputAt Σ γ0 ℓ0 n0 /\ step γ0 ℓ0 = Some γ1.

  (** The two execution conditions under which L4 and Fresh hold with one
      input: no component spawns, or the run is safe. *)
  Definition NoSpawn : Prop := forall c c', ~ SpawnIn Σ c' (body Σ (prog c)).
  Definition Once (γ1 : State) ls : Prop := NoSpawn \/ ReachSafe.SafeRun K_eq_dec Σ prog γ1 ls.

  Definition ReachP : Prop :=
    forall γ0 ℓ0 n0 γ1 (γ : State) n,
      OneInput γ0 ℓ0 n0 γ1 -> LRun K_eq_dec Σ prog γ1 γ -> ~ Reach.InZ Σ prog γ1 (eq n0) n ->
      fibers Σ γ n = fibers Σ γ0 n /\ target Σ prog γ n = target Σ prog γ0 n /\
      (forall ℓ, In ℓ (lifecycle_labels n) -> step γ ℓ = None).

  Definition OnceP : Prop :=
    forall γ0 ℓ0 n0 γ1 ls (γ : State) n,
      OneInput γ0 ℓ0 n0 γ1 -> ReachOnce.Lifecycle ls -> Once γ1 ls ->
      run_labels γ1 ls = Some γ -> ReachOnce.begins n ls <= 1.

  Definition GlitchP : Prop :=
    (* P2c *)
    (forall ls (γ : State) n m k p p',
       run_labels init ls = Some γ -> Glitch.Up Σ γ n k p -> Glitch.Up Σ γ m k p' ->
       p = p' /\ exists b, binds Σ γ k = Some b /\ pid Σ b = p) /\
    (* P2-tvc *)
    (forall (γ : State) ls n f k p t g,
       run_labels init ls = Some γ -> fibers Σ γ n = Some f ->
       In (UOp Σ k p t g) (acc_of Σ (life Σ f)) -> In k (deps Σ (prog (comp Σ f))) ->
       lookup_view K_eq_dec k (view_of Σ (life Σ f)) = Some p) /\
    (* P2s, transaction grain *)
    (forall ls (γ γ1 : State) n,
       run_labels init ls = Some γ -> step γ (LBegin n) = Some γ1 ->
       exists w, target Σ prog γ n = Some w /\
         (forall k p, In (k, p) w -> visible Σ γ k = Some p) /\
         (forall γ', GlitchSerial.Live K_eq_dec Σ prog n γ1 γ' ->
            exists f', fibers Σ γ' n = Some f' /\ view_of Σ (life Σ f') = w /\
              (forall k p, In (k, p) w -> exists b, binds Σ γ' k = Some b /\ pid Σ b = p /\ owner Σ b <> n) /\
              (forall k p t g, In (UOp Σ k p t g) (acc_of Σ (life Σ f')) ->
                 In k (deps Σ (prog (comp Σ f'))) -> lookup_view K_eq_dec k w = Some p))).

  (** Fresh, at a begin and at an activation, after one input. *)
  Definition FreshP : Prop :=
    (forall γ0 ℓ0 n0 γ1 ls (γ γ' : State) x,
       OneInput γ0 ℓ0 n0 γ1 -> ReachOnce.Lifecycle ls -> Once γ1 ls ->
       run_labels γ1 ls = Some γ -> step γ (LBegin x) = Some γ' ->
       exists w, target Σ prog γ x = Some w /\ GlitchFresh.Fresh Σ prog γ w) /\
    (forall γ0 ℓ0 n0 γ1 ls (γ γ' : State) x f acc w,
       OneInput γ0 ℓ0 n0 γ1 -> ReachOnce.Lifecycle ls -> Once γ1 ls ->
       run_labels γ1 ls = Some γ -> fibers Σ γ x = Some f -> life Σ f = Loading Σ PDone acc w ->
       step γ (LStep x) = Some γ' ->
       target Σ prog γ x = Some w /\ GlitchFresh.Fresh Σ prog γ w).

  (** A set of components closed under providers, at rest at a reachable
      state; the activity of its fibers depends only on which of its
      components are present. The premises are those of [ClosureLoc.v],
      on the set only: providers rank below their dependents inside it,
      and its components provide completely. [IsolationG] is the form
      with those premises read off the whole table. *)
  Definition IsoConcl (ub : C -> Prop) : Prop :=
      forall ls ls' (γ γ' : State) n f n' f',
        run_labels init ls = Some γ -> run_labels init ls' = Some γ' ->
        ClosureLoc.URest Σ prog ub γ -> ClosureLoc.URest Σ prog ub γ' ->
        (forall c, ub c ->
           (exists m fm, fibers Σ γ m = Some fm /\ comp Σ fm = c) <->
           (exists m fm, fibers Σ γ' m = Some fm /\ comp Σ fm = c)) ->
        fibers Σ γ n = Some f -> fibers Σ γ' n' = Some f' ->
        comp Σ f = comp Σ f' -> ub (comp Σ f) ->
        is_active Σ (life Σ f) = is_active Σ (life Σ f').

  Definition Closed (ub : C -> Prop) : Prop :=
    forall c c' k, ub c -> In k (deps Σ (prog c)) -> In k (provs Σ (prog c')) -> ub c'.

  Definition IsolationP : Prop :=
    forall (ub : C -> Prop) (rank : C -> nat), Closed ub ->
      (forall c c' k, ub c -> In k (deps Σ (prog c)) -> In k (provs Σ (prog c')) -> rank c' < rank c) ->
      (forall c k, ub c -> In k (provs Σ (prog c)) -> AllDoneProv Σ k (body Σ (prog c))) ->
      IsoConcl ub.

  Definition IsolationG : Prop := forall ub : C -> Prop, Closed ub -> IsoConcl ub.

  (** Taking over mid-run: a table related row by row to [prog] (P1), and
      one related to it through a migration of representation with a left
      inverse (P4). These ask nothing of [prog] beyond the relation. *)
  Definition SubstP : Prop :=
    (forall (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) prog',
       (forall c, Subst.CompR Σ R O (prog c) (prog c)) ->
       (forall c, Subst.CompR Σ R O (prog c) (prog' c)) ->
       forall ls1 ls2 (γ : State), run_labels init ls1 = Some γ ->
         Subst.optR (Subst.Rel Σ R O) (run_labels init (ls1 ++ ls2))
           (Calculus.run_labels K_eq_dec Σ prog' γ ls2)) /\
    (forall (μ ν : K -> St Σ -> St Σ) (μo νo : K -> Out Σ -> Out Σ) (μa : K -> Op Σ -> Op Σ),
       (forall k s, ν k (μ k s) = s) -> (forall k o, νo k (μo k o) = o) ->
       (forall k a, Subst.OpR Σ (Migrate.RM Σ μ) (Migrate.OM Σ μo) k a (μa k a)) ->
       forall (ik : nat -> K) prog',
       (forall c, Subst.CompR Σ (Migrate.RM Σ μ) (Migrate.OM Σ μo) (prog c) (prog' c)) ->
       forall ls1 ls2 (γ : State), run_labels init ls1 = Some γ ->
         Subst.optR (Subst.Rel Σ (Migrate.RM Σ μ) (Migrate.OM Σ μo)) (run_labels init (ls1 ++ ls2))
           (Calculus.run_labels K_eq_dec Σ prog' (Migrate.migrate Σ μ ν νo μa ik γ) ls2)).

  (** ** The proofs, each clause under its own premise *)
  Lemma unified_safety : Safety.
  Proof. intros γ R; exact (summary_wf K_eq_dec Σ prog γ R). Qed.

  Lemma unified_glitch : GlitchP.
  Proof.
    split; [|split].
    - intros ls γ n m k p p'; exact (Glitch.glitch_free K_eq_dec Σ prog ls γ n m k p p').
    - intros γ ls n f k p t g; exact (GlitchTVC.tvc_reachable K_eq_dec Σ prog γ ls n f k p t g).
    - intros ls γ γ1 n; exact (GlitchSerial.episode_serial K_eq_dec Σ prog ls γ γ1 n).
  Qed.

  Lemma unified_isolation : IsolationP.
  Proof.
    intros ub rank Hcl HrU HtU.
    exact (ClosureLoc.closure_agree_run K_eq_dec Σ prog ub Hcl rank HrU HtU).
  Qed.

  Lemma unified_subst : SubstP.
  Proof.
    split.
    - intros R O prog'; exact (Subst.subst_midrun K_eq_dec Σ R O prog prog').
    - intros μ ν μo νo μa Hν Hνo HμA ik prog';
        exact (Migrate.migrate_midrun K_eq_dec Σ μ ν μo νo μa Hν Hνo HμA ik prog prog').
  Qed.

  Lemma unified_terminates rank Rb : Obligations Σ prog rank Rb -> Terminates.
  Proof. intros Ho γ R; exact (proj1 (summary_live K_eq_dec Σ prog rank Rb γ Ho R)). Qed.

  Lemma unified_settled : Acyclic Σ prog -> SettledP.
  Proof. intros Hac γ R Q; exact (summary_settled_a K_eq_dec Σ prog γ Hac R Q). Qed.

  Lemma unified_liveness rank Rb : Obligations Σ prog rank Rb -> Liveness.
  Proof.
    intros Ho γ R; split; [exact (unified_terminates rank Rb Ho γ R)|].
    exact (unified_settled (acyclic_wf Σ prog (obligations_wf Σ prog rank Rb Ho)) γ R).
  Qed.

  Lemma unified_recovery G : RecTier G -> RecoveryP.
  Proof.
    intros [Hr Hg] n ls γ σ.
    exact (summary_recovery K_eq_dec Σ prog G n ls γ σ Hr Hg).
  Qed.

  Lemma unified_confluence G rank : ConfTier G rank -> ConfluenceP.
  Proof.
    intros [Hc Hg Hr]; split.
    - intros ins γ1 γ2 rs1 rs2; exact (summary_confluence K_eq_dec Σ prog G rank ins γ1 γ2 rs1 rs2 Hc Hg Hr).
    - intros ins γ γs rs rss; exact (summary_static K_eq_dec Σ prog G rank ins γ γs rs rss Hc Hg Hr).
  Qed.

  Lemma unified_clean : Acyclic Σ prog -> CleanP.
  Proof. intros Hac ins γ rs; exact (summary_clean0_a K_eq_dec Σ prog ins γ rs Hac). Qed.

  Lemma isolation_global rank :
    (forall c c', Above Σ prog c c' -> rank c < rank c') -> TotalProv Σ prog -> IsolationG.
  Proof.
    intros Hrank Ht ub Hcl.
    exact (unified_isolation ub rank Hcl
             (fun c c' k _ Hd Hp => Hrank c' c (or_introl (ex_intro _ k (conj Hp Hd))))
             (fun c k _ Hp => Ht c k Hp)).
  Qed.

  Section RankedProofs.
    Variable rank : C -> nat.
    Hypothesis HR : Ranked rank.
    Let Hrank : forall c c', Above Σ prog c c' -> rank c < rank c' := HR.

    Lemma one_tinv γ0 ℓ0 n0 γ1 : OneInput γ0 ℓ0 n0 γ1 -> TInvW K_eq_dec Σ prog γ0.
    Proof. intros ([ls R] & _); exact (tinvw_reachable K_eq_dec Σ prog ls γ0 R). Qed.

    Lemma unified_reach : ReachP.
    Proof.
      intros γ0 ℓ0 n0 γ1 γ n I L Z; pose proof (one_tinv _ _ _ _ I) as T.
      destruct I as (_ & S & In0 & Hs).
      exact (Reach.reach_L1 K_eq_dec Σ prog γ0 ℓ0 n0 γ1 γ n T (or_introl (Reach.irr_of_rank Σ prog rank Hrank)) S In0 Hs L Z).
    Qed.

    Lemma unified_once : OnceP.
    Proof.
      intros γ0 ℓ0 n0 γ1 ls γ n I Lc O Hr; pose proof (one_tinv _ _ _ _ I) as T.
      destruct I as (_ & S & In0 & Hs); destruct O as [NS|Sf].
      - exact (ReachOnce.reach_L4 K_eq_dec Σ prog rank Hrank NS γ0 ℓ0 n0 γ1 ls γ n T S In0 Hs Lc Hr).
      - exact (ReachSafe.reach_L4_safe K_eq_dec Σ prog rank Hrank γ0 ℓ0 n0 γ1 ls γ n T S In0 Hs Lc Sf Hr).
    Qed.

    Lemma unified_fresh : FreshP.
    Proof.
      split.
      - intros γ0 ℓ0 n0 γ1 ls γ γ' x I Lc O Hr Hb; pose proof (one_tinv _ _ _ _ I) as T.
        destruct I as (_ & S & In0 & Hs); destruct O as [NS|Sf].
        + exact (GlitchSafe.fresh_begin K_eq_dec Σ prog rank Hrank NS γ0 ℓ0 n0 γ1 ls γ γ' x T S In0 Hs Lc Hr Hb).
        + exact (GlitchSafe.fresh_begin_safe K_eq_dec Σ prog rank Hrank γ0 ℓ0 n0 γ1 ls γ γ' x T S In0 Hs Lc Sf Hr Hb).
      - intros γ0 ℓ0 n0 γ1 ls γ γ' x f acc w I Lc O Hr Hf Hl Hst; pose proof (one_tinv _ _ _ _ I) as T.
        destruct I as (_ & S & In0 & Hs); destruct O as [NS|Sf].
        + exact (GlitchSafe.fresh_done K_eq_dec Σ prog rank Hrank NS γ0 ℓ0 n0 γ1 ls γ γ' x f acc w T S In0 Hs Lc Hr Hf Hl Hst).
        + exact (GlitchSafe.fresh_done_safe K_eq_dec Σ prog rank Hrank γ0 ℓ0 n0 γ1 ls γ γ' x f acc w T S In0 Hs Lc Sf Hr Hf Hl Hst).
    Qed.
  End RankedProofs.

  (** ** The statement: every clause with the premise it needs *)
  Theorem unified_clauses :
    (* no premise *)
    Safety /\ GlitchP /\ SubstP /\ IsolationP /\
    (* a rank *)
    (forall rank, Ranked rank -> ReachP /\ OnceP /\ FreshP) /\
    (* a rank with a bound *)
    (forall rank Rb, Obligations Σ prog rank Rb -> Terminates) /\
    (* [Above] acyclic *)
    (Acyclic Σ prog -> SettledP /\ CleanP) /\
    (* the recovery tier *)
    (forall G, RecTier G -> RecoveryP) /\
    (* the confluence tier *)
    (forall G rank, ConfTier G rank -> ConfluenceP).
  Proof.
    refine (conj unified_safety (conj unified_glitch (conj unified_subst (conj unified_isolation
              (conj _ (conj unified_terminates (conj (fun H => conj (unified_settled H) (unified_clean H))
              (conj unified_recovery unified_confluence)))))))).
    intros rank HR; exact (conj (unified_reach rank HR) (conj (unified_once rank HR) (unified_fresh rank HR))).
  Qed.

  (** With both tiers under one relation, as before. *)
  Corollary unified G rank Rb :
    Contract G rank Rb ->
    Safety /\ Liveness /\ RecoveryP /\ ConfluenceP /\ CleanP /\
    ReachP /\ OnceP /\ IsolationG /\ GlitchP /\ FreshP /\ SubstP.
  Proof.
    intros H.
    pose proof (contract_conf _ _ _ H) as Hc.
    pose proof (obligations_ranked _ _ (ct_obl _ _ _ H)) as HR.
    pose proof (ct_obl _ _ _ H) as Ho.
    refine (conj unified_safety (conj (unified_liveness _ _ Ho)
              (conj (unified_recovery _ (contract_rec _ _ _ H)) (conj (unified_confluence _ _ Hc)
              (conj (unified_clean (acyclic_wf Σ prog (obligations_wf Σ prog _ _ Ho)))
              (conj (unified_reach _ HR) (conj (unified_once _ HR)
              (conj (isolation_global rank HR (ct_total _ _ _ H))
              (conj unified_glitch (conj (unified_fresh _ HR) unified_subst)))))))))).
  Qed.
End Unified.

(** ** P3, for the event bus

    [Events.v] fixes the service to the registration bus. Its one premise
    is that components provide keys with an empty registry; it asks
    nothing of the contract. At every reachable state the registrations
    are exact, an emit delivers once to every Active registrant not
    being disposed and to nothing else. *)
Section UnifiedEvents.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Local Notation Bus := (EventBus.RegBus nat Nat.eq_dec).
  Context {C : Type} (prog : C -> @Component K Bus C).
  Local Notation State := (@State K Bus C).

  Definition EventsP : Prop :=
    forall γ : State, Reachable K_eq_dec Bus prog γ ->
      Events.HookExact (K := K) (C := C) γ /\
      (forall k b, binds Bus γ k = Some b ->
         exists L : list (nat * nat * nat),
           Events.emit_labels K_eq_dec γ k = map (fun e => OReact (snd (fst e)) (snd e)) L /\
           NoDup (map (fun e => fst (fst e)) L) /\
           (forall t n i, In (t, n, i) L <-> Events.RegBy γ k (pid Bus b) t i n /\ Events.Active γ n)) /\
      (forall k n i, In (OReact n i) (Events.emit_labels K_eq_dec γ k) -> Events.Active (K := K) γ n).

  Theorem unified_events :
    (forall c k s P, Sub Bus (@PProvide K Bus C k s P) (body Bus (prog c)) -> s = []) -> EventsP.
  Proof.
    intros HE γ [ls R].
    assert (I : Events.EInv K_eq_dec prog γ)
      by exact (Events.einv_run K_eq_dec prog HE _ γ ls (Events.einv_init K_eq_dec prog) R).
    split; [|split].
    - exact (Events.hook_exact K_eq_dec prog HE ls γ R).
    - intros k b Hb; exact (Events.emit_exact K_eq_dec prog γ k b I Hb).
    - intros k n i Hi; exact (Events.emit_only_active K_eq_dec prog γ k n i I Hi).
  Qed.
End UnifiedEvents.

(** ** P4, reload with data

    [Ext/Reload.v] names a component by its code and its data. Under the
    confluence tier for that table, any interleaving of updates and upgrades
    ends, quiet and unfailed, where installing the survivors directly
    does; every survivor's data passes its version's check. The
    condition of LEDGER.md section 4, that data is written only by
    updates, is the encoding itself: data lives in the component name. *)
Section UnifiedReload.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C0 D : Type} (prog : C0 * D -> @Component K Σ (C0 * D)).
  Variable ok : C0 -> D -> bool.
  Local Notation State := (@State K Σ (C0 * D)).
  Local Notation init := (@init K Σ (C0 * D)).

  Definition ReloadP : Prop :=
    forall ins (γ γs : State) rs rss,
      DRun K_eq_dec Σ prog init [] (Reload.compile ok ins) γ rs ->
      DRun K_eq_dec Σ prog init [] (map IIns (Reload.survivors ok ins)) γs rss ->
      quiet K_eq_dec Σ prog γ -> quiet K_eq_dec Σ prog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
      Forall (fun x => ok (fst x) (snd x) = true) (Reload.survivors ok ins) /\
      exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
        AgreeL Σ (slab rs (Reload.compile ok ins))
          (fun n => π (slab rss (map IIns (Reload.survivors ok ins)) n)) γ γs.

  Theorem unified_reload G rank :
    ConfTier Σ prog G rank -> ReloadP.
  Proof.
    intros [Hc HG Hrank].
    exact (Reload.upgrade_static K_eq_dec Σ prog ok rank Hrank
             (cu_wb Hc) (cu_ui Hc) (cu_ti Hc)
             (fun k a b ta tb g Cab Hne Hy x Hx =>
                cu_ri Hc a b ta tb g (HG k a b Cab) Hne Hy x
                  (after_mono _ _ (fun b' => HG k a b') a ta x Hx))
             (fun k a b ta tb Cab Hne => cu_com Hc a b ta tb (HG k a b Cab) Hne)).
  Qed.
End UnifiedReload.
