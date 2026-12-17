(** * Optional dependencies with deterministic external reads (docs/EDSL.md, section 15)

    Both extensions reduce to the core by building a core table, so they
    compose by composing the constructions, as keys and external reads do
    ([keys/theories/KeysAsync.v]). A component here has, for every
    presence test of its optional keys, an extended program ([obody T],
    an [Async.EProg]): it may ask the world before it operates, provides or
    spawns. Two orders give a core table:

    - unfold first: unfold every variant against the world of its
      component ([Async.unfold]), which gives an ordinary component with
      optional dependencies ([table_u]); then the optional construction
      ([Optional.prog']);
    - lift first: lift the chosen variant to pairs [(c, S)] ([elift], the
      renaming of [Optional.lift] that leaves reads alone), which gives an
      ordinary external-read component over pairs ([atable]); then the
      external-read construction ([Async.prog']), against the world of the
      base component.

    [oa_tables]: the two are the same table. So every theorem of the
    optional extension (stated for [Optional.prog'] of any table, including
    the extended summary [Ext/ExtSummary.v]) holds for the composition read
    one way, and every theorem of the external-read extension (stated for
    any table) holds for it read the other way.

    The obligations of the extended summary are stated on extended
    programs, so that they hold for every world: [oa_obligations] gives
    [XObligations] from bounded variants, counting a read as free, and a
    rank read off the extended programs ([OAAbove]); [oa_total] gives
    [XTotal]. [oa_wf], [oa_live], [oa_recovery] and [oa_confluence] are the
    four tiers of [ExtSummary] for the composition. As in [Async.v], the
    service hypotheses ([Covers]) stay on the unfolded table: they read the
    operations of the unfolded programs, which depend on the world.

    [oa_stable]: a table without reads ([embed]) unfolds to itself under
    every world, so a component with optional dependencies is a component
    of the composition with the same table.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Termination Confluence Compose Summary.
From Cordis Require Preservation Progress Dynamic SpawnConf.
From Cordis Require Ext.Optional Ext.OptProgress Ext.OptTermination Ext.OptRecovery Ext.OptState Ext.OptDynamic Ext.ExtSummary.
From CordisErr Require Async.
Import ListNotations.

Arguments Async.EDone {K Σ C E R}.
Arguments Async.EFail {K Σ C E R}.
Arguments Async.EOp {K Σ C E R} k a κ.
Arguments Async.EProvide {K Σ C E R} k s P.
Arguments Async.ESpawn {K Σ C E R} c P.
Arguments Async.EExt {K Σ C E R} e κ.

Section OptionalAsync.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (E R : Type).

  Local Notation EProg := (@Async.EProg K Σ C E R).
  Local Notation CC := (@Optional.C' K C).
  Local Notation EProgC := (@Async.EProg K Σ CC E R).

  (** ** Components of the composition *)
  Record OAComponent : Type := mkOA {
    odeps : list K;
    oopt : list K;
    oprovs : list K;
    obody : (K -> bool) -> EProg;
    oreacts : list C
  }.

  Context (oprog : C -> OAComponent).
  Context (world : C -> E -> option R).

  (** ** Unfold first: a table with optional dependencies *)
  Definition table_u (c : C) : @Optional.XComponent K Σ C :=
    let o := oprog c in
    Optional.mkX Σ (odeps o) (oopt o) (oprovs o)
                 (fun T => Async.unfold Σ E R (world c) (obody o T)) (oreacts o).

  (** ** Lift first: an external-read table over pairs *)

  (** [Optional.lift] on extended programs: a spawned component starts
      with no optional key chosen, a read is kept and its continuations
      are lifted. *)
  Fixpoint elift (P : EProg) : EProgC :=
    match P with
    | Async.EDone => Async.EDone
    | Async.EFail => Async.EFail
    | Async.EOp k a κ => Async.EOp k a (fun o => elift (κ o))
    | Async.EProvide k s Q => Async.EProvide k s (elift Q)
    | Async.ESpawn c Q => Async.ESpawn (c, []) (elift Q)
    | Async.EExt e κ => Async.EExt e (fun r => elift (κ r))
    end.

  Definition atable (x : CC) : @Async.XComponent K Σ CC E R :=
    let o := oprog (fst x) in
    Async.mkX Σ E R (odeps o ++ filter (fun k => kmem K_eq_dec k (oopt o)) (snd x)) (oprovs o)
              (elift (obody o (fun k => kmem K_eq_dec k (snd x))))
              (map (fun c => (c, [])) (oreacts o)).

  Definition world' (x : CC) : E -> option R := world (fst x).

  (** ** The two orders agree *)
  Lemma unfold_elift ρ P :
    Async.unfold Σ E R ρ (elift P) = Optional.lift Σ (Async.unfold Σ E R ρ P).
  Proof.
    induction P as [| |k a κ IH|k s Q IH|c Q IH|e κ IH]; cbn.
    - reflexivity.
    - reflexivity.
    - f_equal; apply functional_extensionality; intros o; apply IH.
    - f_equal; apply IH.
    - f_equal; apply IH.
    - destruct (ρ e) as [r|]; [apply IH | reflexivity].
  Qed.

  Theorem oa_component x :
    Async.prog' Σ E R atable world' x = Optional.prog' K_eq_dec Σ table_u x.
  Proof.
    unfold Async.prog', Optional.prog', atable, world', table_u; cbn.
    f_equal; apply unfold_elift.
  Qed.

  Theorem oa_tables : Async.prog' Σ E R atable world' = Optional.prog' K_eq_dec Σ table_u.
  Proof. apply functional_extensionality; exact oa_component. Qed.

  (** So a core step of one table is a core step of the other. *)
  Corollary oa_step γ ℓ :
    step K_eq_dec Σ (Async.prog' Σ E R atable world') γ ℓ =
    step K_eq_dec Σ (Optional.prog' K_eq_dec Σ table_u) γ ℓ.
  Proof. rewrite oa_tables; reflexivity. Qed.
  (** ** Obligations, for every world *)

  (** The dependency order read off the extended programs: provision to a
      required or optional dependency, a spawn in some variant, a handler. *)
  Definition OAAbove (c c' : C) : Prop :=
    (exists k, In k (oprovs (oprog c)) /\ (In k (odeps (oprog c')) \/ In k (oopt (oprog c')))) \/
    (exists T, Async.ESpawnIn Σ E R c' (obody (oprog c) T)) \/ In c' (oreacts (oprog c)).

  Lemma oa_above c c' : OptProgress.XAbove Σ table_u c c' -> OAAbove c c'.
  Proof.
    intros [HP|[[T HS]|HR]]; [left; exact HP| |right; right; exact HR].
    right; left; exists T; exact (Async.spawn_unfold Σ E R _ c' _ HS).
  Qed.

  Theorem oa_obligations Kb rank Rb :
    (forall c T, Async.EBounded Σ E R Kb (obody (oprog c) T)) ->
    (forall c c', OAAbove c c' -> rank c < rank c') ->
    (forall c, rank c <= Rb) ->
    ExtSummary.XObligations Σ table_u Kb rank Rb.
  Proof.
    intros HK Hrank Hbnd; split; [|split].
    - intros c T; exact (Async.ebounded_unfold Σ E R _ _ _ (HK c T)).
    - intros c c' H; exact (Hrank c c' (oa_above c c' H)).
    - exact Hbnd.
  Qed.

  Theorem oa_total :
    (forall c T k, In k (oprovs (oprog c)) -> Async.EAllDoneProv Σ E R k (obody (oprog c) T)) ->
    ExtSummary.XTotal Σ table_u.
  Proof. intros HT c T k Hk; exact (Async.eadp_unfold Σ E R _ _ _ (HT c T k Hk)). Qed.

  (** ** The four tiers of the extended summary, for the composition *)
  Local Notation prog' := (Optional.prog' K_eq_dec Σ table_u).

  Theorem oa_wf (γ : @State K Σ CC) :
    Optional.XReachable K_eq_dec Σ table_u γ -> Preservation.WF K_eq_dec Σ prog' γ.
  Proof. exact (ExtSummary.xsum_wf K_eq_dec Σ table_u γ). Qed.

  Theorem oa_live Kb rank Rb (γ : @State K Σ CC) :
    (forall c T, Async.EBounded Σ E R Kb (obody (oprog c) T)) ->
    (forall c c', OAAbove c c' -> rank c < rank c') ->
    (forall c, rank c <= Rb) ->
    Optional.XReachable K_eq_dec Σ table_u γ ->
    OptTermination.XNoInfiniteRun K_eq_dec Σ table_u γ /\
    (OptProgress.xquiet K_eq_dec Σ table_u γ ->
     Progress.settled Σ prog' γ /\
     forall n f acc w, fibers Σ γ n = Some f -> life Σ f = Active Σ acc w ->
                       Optional.fresh K_eq_dec Σ table_u γ f = true).
  Proof.
    intros HK Hrank Hbnd.
    exact (ExtSummary.xsum_live K_eq_dec Σ C_eq_dec table_u Kb rank Rb γ (oa_obligations Kb rank Rb HK Hrank Hbnd)).
  Qed.

  Theorem oa_recovery G n ls (γ : @State K Σ CC) σ :
    Revertible Σ G -> Covers Σ prog' G ->
    OptRecovery.xshadow_run K_eq_dec Σ table_u n (@init K Σ CC) ls (fun _ => None) = Some (γ, σ) ->
    match fibers Σ γ n with Some f => is_installed Σ (life Σ f) = false | None => True end ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof. exact (ExtSummary.xsum_recovery K_eq_dec Σ table_u G n ls γ σ). Qed.

  Theorem oa_confluence G Kb rank Rb ins1 ins2 (γ1 γ2 : @State K Σ CC) rs1 rs2 :
    ConfHyps Σ G -> Covers Σ prog' G ->
    (forall c T, Async.EBounded Σ E R Kb (obody (oprog c) T)) ->
    (forall c c', OAAbove c c' -> rank c < rank c') ->
    (forall c, rank c <= Rb) ->
    (forall c T k, In k (oprovs (oprog c)) -> Async.EAllDoneProv Σ E R k (obody (oprog c) T)) ->
    OptDynamic.XDRun K_eq_dec Σ table_u (@init K Σ CC) [] ins1 γ1 rs1 ->
    OptDynamic.XDRun K_eq_dec Σ table_u (@init K Σ CC) [] ins2 γ2 rs2 ->
    OptDynamic.xscomps ins1 = OptDynamic.xscomps ins2 ->
    OptProgress.xquiet K_eq_dec Σ table_u γ1 -> OptProgress.xquiet K_eq_dec Σ table_u γ2 ->
    NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    SpawnConf.AgreeL Σ (Dynamic.slab rs1 ins1) (Dynamic.slab rs2 ins2)
      (OptState.norm Σ table_u γ1) (OptState.norm Σ table_u γ2).
  Proof.
    intros H HG HK Hrank Hbnd HT.
    exact (ExtSummary.xsum_confluence K_eq_dec Σ C_eq_dec table_u G Kb rank Rb ins1 ins2 γ1 γ2 rs1 rs2
             H HG (oa_obligations Kb rank Rb HK Hrank Hbnd) (oa_total HT)).
  Qed.
End OptionalAsync.

(** ** Stable meaning: a component with optional dependencies is a component of the composition *)
Section Stable.
  Context {K : Type} (Σ : Service) {C : Type}.
  Context (E R : Type).

  Fixpoint embed (P : @Prog K Σ C) : @Async.EProg K Σ C E R :=
    match P with
    | PDone => Async.EDone
    | PFail => Async.EFail
    | POp k a κ => Async.EOp k a (fun o => embed (κ o))
    | PProvide k s Q => Async.EProvide k s (embed Q)
    | PSpawn c Q => Async.ESpawn c (embed Q)
    end.

  Lemma unfold_embed ρ P : Async.unfold Σ E R ρ (embed P) = P.
  Proof.
    induction P as [| |k a κ IH|k s Q IH|c Q IH]; cbn; try reflexivity.
    - f_equal; apply functional_extensionality; intros o; apply IH.
    - f_equal; apply IH.
    - f_equal; apply IH.
  Qed.

  Definition of_optional (xprog : C -> @Optional.XComponent K Σ C) (c : C) : OAComponent Σ E R :=
    let x := xprog c in
    mkOA Σ E R (Optional.xdeps Σ x) (Optional.xopt Σ x) (Optional.xprovs Σ x)
         (fun T => embed (Optional.xbody Σ x T)) (Optional.xreacts Σ x).

  (** Under every world, the composition of a table without reads is that
      table, so its executions are those of the optional extension. *)
  Theorem oa_stable (xprog : C -> @Optional.XComponent K Σ C) world :
    table_u Σ E R (of_optional xprog) world = xprog.
  Proof.
    apply functional_extensionality; intros c.
    unfold table_u, of_optional; cbn.
    replace (fun T => Async.unfold Σ E R (world c) (embed (Optional.xbody Σ (xprog c) T)))
      with (Optional.xbody Σ (xprog c))
      by (apply functional_extensionality; intros T; symmetry; apply unfold_embed).
    destruct (xprog c); reflexivity.
  Qed.
End Stable.

Print Assumptions oa_tables.
Print Assumptions oa_confluence.
Print Assumptions oa_live.
Print Assumptions oa_stable.
