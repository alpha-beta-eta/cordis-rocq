(** * Switching representation in mid-run: data migration (docs/properties/PROPERTIES.md, R6)

    [Subst.subst_midrun] swaps a catalog row in the middle of a run, but
    only when the old catalog is related to itself: a key whose
    representation changes cannot be switched with state already on it.
    Here the state is migrated at the switch.

    A migration is given key by key: [μ k] maps a service state of the
    old representation to the new one, [μo k] an output, and [μa k] an
    operation of the old code to one that does the same on the new
    representation. [ν k] and [νo k] undo [μ k] and [μo k]. The relations
    are their graphs: [RM k s1 s2] is [s2 = μ k s1], [OM k o1 o2] is
    [o2 = μo k o1]. The obligation on the service ([HμA]) is that [μa k a]
    is related to [a] in these relations ([Subst.OpR]).

    [migrate γ] rewrites everything the state holds in the old
    representation: the service state of every binding, the continuation
    of every segment in flight (its operations through [μa], its outputs
    back through [νo], its provided initial states through [μ]), and the
    inverse of every operation in an accumulator (conjugated: [μ ∘ g ∘ ν]).
    The ghost record [inilog] is rewritten with the key [ik p] the caller
    names for pid [p]; no rule reads it.

    - [rel_migrate]: every state is related to its migration
      ([Subst.Rel] under [RM], [OM]). No reachability, and no
      self-relation of the old catalog.
    - [migrate_midrun]: after any history under [prog], migrating and
      continuing under a catalog [prog'] related row by row to [prog]
      gives states related, label for label, to continuing under [prog]
      without a switch. Episodes in flight finish their old continuation,
      migrated; new episodes start the new body.
    - [migrate_one]: the usual case, one row replaced and the other rows
      on keys the migration leaves alone.
    - [migrate_observe]: the two runs accept the same labels, become
      quiet, settle and fail together; on a key left alone the states are
      equal, on a migrated key the new run holds [μ k] of the old one.

    Examples/SubstHandle.v's handle plugin is the instance
    (Examples/MigrateHandle.v): the store of handles is shifted by [d] at
    the switch, and the new version allocates from offset [d]. *)

From Stdlib Require Import List PeanoNat Bool RelationClasses.
From Cordis Require Import Prelude Service Calculus Subst.
From Cordis Require Progress Confluence.
Import ListNotations.

Section Migrate.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.

  Local Notation S := (St Σ).
  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Binding := (@Binding Σ).
  Local Notation Component := (@Component K Σ C).

  Context (μ ν : K -> S -> S) (μo νo : K -> Out Σ -> Out Σ) (μa : K -> Op Σ -> Op Σ).
  Context (Hνμ : forall k s, ν k (μ k s) = s) (Hνμo : forall k o, νo k (μo k o) = o).

  Definition RM (k : K) (s1 s2 : S) : Prop := s2 = μ k s1.
  Definition OM (k : K) (o1 o2 : Out Σ) : Prop := o2 = μo k o1.

  Context (HμA : forall k a, OpR Σ RM OM k a (μa k a)).

  (** ** The migration *)
  Fixpoint mprog (P : Prog) : Prog :=
    match P with
    | PDone => PDone
    | PFail => PFail
    | POp k a κ => POp k (μa k a) (fun o => mprog (κ (νo k o)))
    | PProvide k s P => PProvide k (μ k s) (mprog P)
    | PSpawn c P => PSpawn c (mprog P)
    end.

  Definition mundo (u : Undo) : Undo :=
    match u with
    | UOp _ k p t g => UOp Σ k p t (fun s => μ k (g (ν k s)))
    | u => u
    end.

  Definition mlife (l : Life) : Life :=
    match l with
    | Inactive _ z => Inactive Σ z
    | Loading _ P a w => Loading Σ (mprog P) (map mundo a) w
    | Active _ a w => Active Σ (map mundo a) w
    | Unloading _ a w z => Unloading Σ (map mundo a) w z
    end.

  Definition mfiber (f : Fiber) : Fiber :=
    mkFiber Σ (comp Σ f) (parent Σ f) (disposed Σ f) (mlife (life Σ f)).

  Definition mbind (k : K) (b : Binding) : Binding :=
    mkBinding Σ (pid Σ b) (owner Σ b) (μ k (bst Σ b)).

  Context (ik : nat -> K).

  Definition migrate (γ : State) : State :=
    mkState Σ (next Σ γ)
      (fun n => option_map mfiber (fibers Σ γ n))
      (fun k => option_map (mbind k) (binds Σ γ k))
      (oplog Σ γ)
      (fun p => option_map (μ (ik p)) (inilog Σ γ p)).

  (** ** Every state is related to its migration *)
  Lemma progr_mprog P : ProgR Σ RM OM P (mprog P).
  Proof.
    induction P as [| |k a κ IH|k s P IH|c P IH]; cbn [mprog]; constructor; auto.
    - intros o1 o2 Ho; unfold OM in Ho; subst o2; rewrite Hνμo; apply IH.
    - reflexivity.
  Qed.

  Lemma undor_mundo u : UndoR Σ RM u (mundo u).
  Proof.
    destruct u as [k p t g|k p|m]; cbn; auto.
    repeat split; intros s1 s2 Hs; unfold RM in *; subst s2; rewrite Hνμ; reflexivity.
  Qed.

  Lemma forall2_mundo a : Forall2 (UndoR Σ RM) a (map mundo a).
  Proof. induction a; constructor; auto using undor_mundo. Qed.

  Lemma lifer_mlife l : LifeR Σ RM OM l (mlife l).
  Proof.
    destruct l; cbn; repeat split; auto using progr_mprog, forall2_mundo.
  Qed.

  Theorem rel_migrate γ : Rel Σ RM OM γ (migrate γ).
  Proof.
    split; cbn; [reflexivity| | |].
    - intros n; destruct (fibers Σ γ n) as [f|]; cbn; [|exact I].
      repeat split; apply lifer_mlife.
    - intros k; destruct (binds Σ γ k) as [b|]; cbn; [|exact I].
      repeat split.
    - intros p; destruct (inilog Σ γ p) as [s|]; cbn; [|exact I].
      exists (ik p); reflexivity.
  Qed.

  (** ** Switching with a migration *)
  Theorem migrate_midrun (prog prog' : C -> Component)
      (Hc : forall c, CompR Σ RM OM (prog c) (prog' c)) ls1 ls2 γ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls1 = Some γ ->
    optR (Rel Σ RM OM) (run_labels K_eq_dec Σ prog (@init K Σ C) (ls1 ++ ls2))
                       (run_labels K_eq_dec Σ prog' (migrate γ) ls2).
  Proof.
    intros H; rewrite run_labels_app, H.
    exact (run_rel K_eq_dec Σ RM OM prog prog' Hc γ (migrate γ) ls2 (rel_migrate γ)).
  Qed.

  (** A key the migration leaves alone is public for [RM], [OM]. *)
  Definition Kept (k : K) : Prop := (forall s, μ k s = s) /\ (forall o, μo k o = o).

  Lemma kept_pub k : Kept k -> Pub Σ RM OM k.
  Proof.
    intros (Hs & Ho); split; [|split].
    - intros s; unfold RM; rewrite Hs; reflexivity.
    - intros o1 o2 E; unfold OM in E; rewrite Ho in E; congruence.
    - intros a t s1 s2 E; unfold RM in E; rewrite Hs in E; subst s2.
      destruct (run a t s1) as [[[x g] o]|]; [|exact I].
      split; [unfold RM; rewrite Hs; reflexivity|split].
      + intros u1 u2 E; unfold RM in *; rewrite Hs in *; congruence.
      + unfold OM; rewrite Ho; reflexivity.
  Qed.

  Corollary migrate_one (C_eq_dec : forall x y : C, {x = y} + {x <> y})
      (prog : C -> Component) c0 c' :
    (forall c, c <> c0 -> OnKeys Σ Kept (body Σ (prog c))) ->
    CompR Σ RM OM (prog c0) c' ->
    let prog' := fun c => if C_eq_dec c c0 then c' else prog c in
    forall ls1 ls2 γ,
      run_labels K_eq_dec Σ prog (@init K Σ C) ls1 = Some γ ->
      optR (Rel Σ RM OM) (run_labels K_eq_dec Σ prog (@init K Σ C) (ls1 ++ ls2))
                         (run_labels K_eq_dec Σ prog' (migrate γ) ls2).
  Proof.
    intros Ho Hc0 prog'; apply migrate_midrun.
    intros c; unfold prog'; destruct (C_eq_dec c c0) as [->|Hne]; [exact Hc0|].
    apply compr_refl; apply (onkeys_mono Σ Kept); [exact kept_pub | exact (Ho c Hne)].
  Qed.

  (** ** What an observer sees *)
  Corollary migrate_observe (prog prog' : C -> Component)
      (Hc : forall c, CompR Σ RM OM (prog c) (prog' c)) γ1 γ2 :
    Rel Σ RM OM γ1 γ2 ->
    (quiet K_eq_dec Σ prog γ1 <-> quiet K_eq_dec Σ prog' γ2) /\
    (Progress.settled Σ prog γ1 <-> Progress.settled Σ prog' γ2) /\
    (Confluence.NoFailed Σ γ1 <-> Confluence.NoFailed Σ γ2) /\
    (forall k, optR (fun b1 b2 => bst Σ b2 = μ k (bst Σ b1)) (binds Σ γ1 k) (binds Σ γ2 k)).
  Proof.
    intros H; split; [|split; [|split]].
    - exact (rel_quiet K_eq_dec Σ RM OM prog prog' Hc γ1 γ2 H).
    - exact (rel_settled Σ RM OM prog prog' Hc γ1 γ2 H).
    - exact (rel_nofailed Σ RM OM γ1 γ2 H).
    - intros k; pose proof (r_bind _ _ _ _ _ H k) as Hb.
      destruct (binds Σ γ1 k), (binds Σ γ2 k); cbn in Hb |- *; try tauto.
      destruct Hb as (_ & _ & Hs); exact Hs.
  Qed.

  (** On a kept key an observer cannot tell the two runs apart. *)
  Corollary migrate_indist (γ1 γ2 : State) k b1 b2 : Kept k -> Rel Σ RM OM γ1 γ2 ->
    binds Σ γ1 k = Some b1 -> binds Σ γ2 k = Some b2 -> Observe.Indist (bst Σ b1) (bst Σ b2).
  Proof. intros Hk; apply rel_indist, kept_pub, Hk. Qed.
End Migrate.
