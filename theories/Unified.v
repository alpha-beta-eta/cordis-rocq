(** * One statement for the properties (docs/LEDGER.md, section 7)

    [Summary.v] bundles the four original properties. The properties
    proved since (reach, fault isolation, P1 to P4) each came with their
    own hypotheses; [docs/LEDGER.md] lists them side by side. Here they
    are put under one premise.

    The shape: one bundle of obligations, [Contract], asked once; every
    conclusion holds under it. What differs between the properties is no
    longer a premise of the theorem but part of the clause it concludes:
    a clause about runs after one input at a settled state says so, a
    clause about safe runs says so. So the premise is the same for all,
    and the execution conditions are read off the clause they belong to
    (LEDGER.md section 4).

    [Contract G Kb rank Rb]:
    - the service: both tiers, [Revertible G] and [ConfHyps Σ G];
    - the table: [Covers G], [Obligations Kb rank Rb], [TotalProv].

    [unified]: under [Contract],
    1. [Safety]: reachable states are well formed;
    2. [Liveness]: lifecycle steps from a reachable state terminate, and
       a quiet one is settled;
    3. [RecoveryP]: an uninstalled fiber leaves the store as if its
       operations had never run;
    4. [ConfluenceP]: quiet, unfailed ends of runs with the same inputs
       agree up to renaming and agree with static assembly; with no
       survivors the end is empty;
    5. [ReachP]: after one input at a reachable settled state, a fiber
       outside the reach is untouched (L1);
    6. [OnceP]: there each fiber begins at most once, if no component
       spawns, or if the run is safe (L4);
    7. [IsolationP]: for a set of components closed under providers, the
       activity of its fibers at a reachable state where it is at rest
       does not depend on what happened outside (C-loc);
    8. [GlitchP]: every upstream holds one version per key (P2c), every
       life reads one version (P2-tvc), a life begins against a committed
       snapshot (P2s), and after one input at a settled state a fiber
       begins and activates against a current upstream if no component
       spawns or the run is safe (Fresh);
    9. [SubstP]: a table related row by row to the running one can take
       over mid-run, and so can one related through a migration with a
       left inverse (P1, P4 migration).

    P3 and P4's reload fix the service or the shape of the component
    names, so they are instances, stated after the section:
    [unified_events] for the event bus, [unified_reload] for components
    paired with their data.

    The patient versions of L4 and Fresh, and the local forms of
    recovery and liveness ([RecoveryLoc.v], [LiveLoc.v]), have premises
    of their own that a global contract does not give (a schedule, a
    fairness condition, an invariant on a set); they stay in their
    files. *)

From Stdlib Require Import List PeanoNat Lia.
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

  (** ** The premise *)
  Record Contract (G : Op Σ -> Op Σ -> Prop) (Kb : nat) (rank : C -> nat) (Rb : nat) : Prop := {
    ct_rev : Revertible Σ G;
    ct_conf : ConfHyps Σ G;
    ct_covers : Covers Σ prog G;
    ct_obl : Obligations Σ prog Kb rank Rb;
    ct_total : TotalProv Σ prog }.

  (** ** The clauses *)
  Definition Safety : Prop :=
    forall γ : State, Reachable γ -> WF K_eq_dec Σ prog γ.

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
       AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) γ γs) /\
    (forall ins (γ : State) rs,
       DRun K_eq_dec Σ prog init [] ins γ rs -> scomps ins = [] ->
       quiet γ -> NoFailed Σ γ ->
       (forall n, fibers Σ γ n = None) /\ (forall k, binds Σ γ k = None)).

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
                 In k (deps Σ (prog (comp Σ f'))) -> lookup_view K_eq_dec k w = Some p))) /\
    (* Fresh, at a begin and at an activation *)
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
      components are present. Under the contract the local premises of
      [ClosureLoc.v] (rank and [TotalProv] on the set) hold. *)
  Definition IsolationP : Prop :=
    forall ub : C -> Prop,
      (forall c c' k, ub c -> In k (deps Σ (prog c)) -> In k (provs Σ (prog c')) -> ub c') ->
      forall ls ls' (γ γ' : State) n f n' f',
        run_labels init ls = Some γ -> run_labels init ls' = Some γ' ->
        ClosureLoc.URest Σ prog ub γ -> ClosureLoc.URest Σ prog ub γ' ->
        (forall c, ub c ->
           (exists m fm, fibers Σ γ m = Some fm /\ comp Σ fm = c) <->
           (exists m fm, fibers Σ γ' m = Some fm /\ comp Σ fm = c)) ->
        fibers Σ γ n = Some f -> fibers Σ γ' n' = Some f' ->
        comp Σ f = comp Σ f' -> ub (comp Σ f) ->
        is_active Σ (life Σ f) = is_active Σ (life Σ f').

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

  Section Proofs.
    Variables (G : Op Σ -> Op Σ -> Prop) (Kb : nat) (rank : C -> nat) (Rb : nat).
    Hypothesis H : Contract G Kb rank Rb.

    Lemma unified_safety : Safety.
    Proof. intros γ R; exact (summary_wf K_eq_dec Σ prog γ R). Qed.

    Lemma unified_liveness : Liveness.
    Proof. intros γ R; exact (summary_live K_eq_dec Σ prog Kb rank Rb γ (ct_obl _ _ _ _ H) R). Qed.

    Lemma unified_recovery : RecoveryP.
    Proof.
      intros n ls γ σ.
      exact (summary_recovery K_eq_dec Σ prog G n ls γ σ (ct_rev _ _ _ _ H) (ct_covers _ _ _ _ H)).
    Qed.

    Lemma unified_confluence : ConfluenceP.
    Proof.
      destruct H as [_ Hc Hg Ho Ht]; split; [|split].
      - intros ins γ1 γ2 rs1 rs2; exact (summary_confluence K_eq_dec Σ prog G Kb rank Rb ins γ1 γ2 rs1 rs2 Hc Hg Ho Ht).
      - intros ins γ γs rs rss; exact (summary_static K_eq_dec Σ prog G Kb rank Rb ins γ γs rs rss Hc Hg Ho Ht).
      - intros ins γ rs; exact (summary_clean K_eq_dec Σ prog G Kb rank Rb ins γ rs Hc Hg Ho Ht).
    Qed.
    Let HK : forall c, Bounded Σ Kb (body Σ (prog c)) := proj1 (ct_obl _ _ _ _ H).
    Let Hrank : forall c c', Above Σ prog c c' -> rank c < rank c' := proj1 (proj2 (ct_obl _ _ _ _ H)).

    Lemma one_tinv γ0 ℓ0 n0 γ1 : OneInput γ0 ℓ0 n0 γ1 -> TInv K_eq_dec Σ prog Kb γ0.
    Proof. intros ([ls R] & _); exact (tinv_reachable K_eq_dec Σ prog Kb HK ls γ0 R). Qed.

    Lemma unified_reach : ReachP.
    Proof.
      intros γ0 ℓ0 n0 γ1 γ n I L Z; pose proof (one_tinv _ _ _ _ I) as T.
      destruct I as (_ & S & In0 & Hs).
      exact (Reach.reach_L1 K_eq_dec Σ prog Kb HK rank Hrank γ0 ℓ0 n0 γ1 γ n T S In0 Hs L Z).
    Qed.

    Lemma unified_once : OnceP.
    Proof.
      intros γ0 ℓ0 n0 γ1 ls γ n I Lc O Hr; pose proof (one_tinv _ _ _ _ I) as T.
      destruct I as (_ & S & In0 & Hs); destruct O as [NS|Sf].
      - exact (ReachOnce.reach_L4 K_eq_dec Σ prog Kb HK rank Hrank NS γ0 ℓ0 n0 γ1 ls γ n T S In0 Hs Lc Hr).
      - exact (ReachSafe.reach_L4_safe K_eq_dec Σ prog Kb HK rank Hrank γ0 ℓ0 n0 γ1 ls γ n T S In0 Hs Lc Sf Hr).
    Qed.

    Lemma unified_glitch : GlitchP.
    Proof.
      split; [|split; [|split; [|split]]].
      - intros ls γ n m k p p'; exact (Glitch.glitch_free K_eq_dec Σ prog ls γ n m k p p').
      - intros γ ls n f k p t g; exact (GlitchTVC.tvc_reachable K_eq_dec Σ prog γ ls n f k p t g).
      - intros ls γ γ1 n; exact (GlitchSerial.episode_serial K_eq_dec Σ prog ls γ γ1 n).
      - intros γ0 ℓ0 n0 γ1 ls γ γ' x I Lc O Hr Hb; pose proof (one_tinv _ _ _ _ I) as T.
        destruct I as (_ & S & In0 & Hs); destruct O as [NS|Sf].
        + exact (GlitchFresh.fresh_begin K_eq_dec Σ prog Kb HK rank Hrank NS γ0 ℓ0 n0 γ1 ls γ γ' x T S In0 Hs Lc Hr Hb).
        + exact (GlitchSafe.fresh_begin_safe K_eq_dec Σ prog Kb HK rank Hrank γ0 ℓ0 n0 γ1 ls γ γ' x T S In0 Hs Lc Sf Hr Hb).
      - intros γ0 ℓ0 n0 γ1 ls γ γ' x f acc w I Lc O Hr Hf Hl Hst; pose proof (one_tinv _ _ _ _ I) as T.
        destruct I as (_ & S & In0 & Hs); destruct O as [NS|Sf].
        + exact (GlitchFresh.fresh_done K_eq_dec Σ prog Kb HK rank Hrank NS γ0 ℓ0 n0 γ1 ls γ γ' x f acc w T S In0 Hs Lc Hr Hf Hl Hst).
        + exact (GlitchSafe.fresh_done_safe K_eq_dec Σ prog Kb HK rank Hrank γ0 ℓ0 n0 γ1 ls γ γ' x f acc w T S In0 Hs Lc Sf Hr Hf Hl Hst).
    Qed.
    Lemma unified_isolation : IsolationP.
    Proof.
      intros ub Hcl.
      exact (ClosureLoc.closure_agree_run K_eq_dec Σ prog ub Hcl rank
               (fun c c' k _ Hd Hp => Hrank c' c (or_introl (ex_intro _ k (conj Hp Hd))))
               (fun c k _ Hp => ct_total _ _ _ _ H c k Hp)).
    Qed.
  End Proofs.

  Lemma unified_subst : SubstP.
  Proof.
    split.
    - intros R O prog'; exact (Subst.subst_midrun K_eq_dec Σ R O prog prog').
    - intros μ ν μo νo μa Hν Hνo HμA ik prog';
        exact (Migrate.migrate_midrun K_eq_dec Σ μ ν μo νo μa Hν Hνo HμA ik prog prog').
  Qed.

  (** ** The statement *)
  Theorem unified G Kb rank Rb :
    Contract G Kb rank Rb ->
    Safety /\ Liveness /\ RecoveryP /\ ConfluenceP /\
    ReachP /\ OnceP /\ IsolationP /\ GlitchP /\ SubstP.
  Proof.
    intros H.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    - exact unified_safety.
    - eapply unified_liveness; exact H.
    - eapply unified_recovery; exact H.
    - eapply unified_confluence; exact H.
    - eapply unified_reach; exact H.
    - eapply unified_once; exact H.
    - eapply unified_isolation; exact H.
    - eapply unified_glitch; exact H.
    - exact unified_subst.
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
    contract for that table, any interleaving of updates and upgrades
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

  Theorem unified_reload G Kb rank Rb :
    Contract Σ prog G Kb rank Rb -> ReloadP.
  Proof.
    intros [_ Hc HG (HK & Hrank & Hbnd) Ht].
    exact (Reload.upgrade_static K_eq_dec Σ prog ok Kb HK rank Rb Hrank Hbnd Ht
             (ch_wb _ _ Hc) (ch_ui _ _ Hc) (ch_ti _ _ Hc)
             (fun k a b ta tb g Cab Hne Hy x Hx =>
                ch_ri _ _ Hc a b ta tb g (HG k a b Cab) Hne Hy x
                  (after_mono _ _ (fun b' => HG k a b') a ta x Hx))
             (fun k a b ta tb Cab Hne => ch_com _ _ Hc a b ta tb (HG k a b Cab) Hne)).
  Qed.
End UnifiedReload.
