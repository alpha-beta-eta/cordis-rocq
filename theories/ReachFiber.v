(** * A per-fiber bound on the steps of a run (docs/LOCALITY.md, L3)

    Counterpart of the paper's Theorem 73, S(n) <= (K+3)(V(n)+1): the
    steps a fiber takes are bounded by the number of times its target
    turns, fiber by fiber. [ReachCost] bounds the length of a whole run
    rank by rank; here the bound is per fiber.

    Fix a fiber name [n] and a run of lifecycle steps from a state whose
    undo list at [n] has length at most [A] (with [Kb <= A]). Let
    [steps_of n ls] be the steps the run takes at [n], and [turns n γ ls]
    the steps after which the target of [n] differs from before. Then
    ([fiber_bound])

      steps_of n ls <= Mf * (turns n γ ls + 1),   Mf = 2A + 6Kb + 25.

    The argument is a potential, [psi]: the termination measure
    [Termination.mu] of [n], plus one while [n] is not disposed (plus
    [Mf] while the name is not yet allocated).
    - a step of [n] lowers it by at least one ([psi_own], from
      [Termination.mu_drop]);
    - a step of another fiber that leaves the target of [n] alone does
      not raise it ([psi_other]): the life of [n] is untouched, the only
      change is that its parent may dispose it, which the "plus one"
      pays for, and the flags of its children only fall;
    - it is never above [Mf] ([psi_le], from [ReachCost.mu_le]).

    The second half of Theorem 73 bounds V(n) by the steps of the
    fibers [n] depends on. Here ([turns_lower]): for a fiber allocated
    at the start, every turn of its target happens at a step of a fiber
    of strictly lower rank, so

      steps_of n ls <= Mf * (lower r γ ls + 1)       ([fiber_lower])

    with [r] the rank of [n] and [lower r γ ls] the steps of the run
    taken at rank below [r]. The constant is coarser than the paper's
    K+3: an unload here takes a step per undo item (and two for a
    child), and [Mf] also covers an undo list grown by reactions before
    the run. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Locality Reach.
From Cordis Require ReachOnce ReachCost.
Import ListNotations.

Section Fiber.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation target := (Calculus.target Σ prog).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation Lifecycle := (@ReachOnce.Lifecycle C).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).
  Local Notation mu := (mu K_eq_dec Σ prog Kb).
  Local Notation childflag := (Termination.childflag Σ).
  Local Notation frank f := (rank (fcomp f)).

  Variable A : nat.
  Hypothesis HA : Kb <= A.

  Definition Mf : nat := 2 * A + 6 * Kb + 25.

  (** ** Counting *)
  Definition label_is (n : nat) (ℓ : @Label C) : bool :=
    match ℓ with
    | LBegin x | LStep x | LDivert x | LLeave x | LUndo x | LRetireChild x | LUnloaded x
    | LRemove x => Nat.eqb x n
    | _ => false
    end.

  Lemma label_is_of n ℓ x : In ℓ (lifecycle_labels x) -> label_is n ℓ = Nat.eqb x n.
  Proof. intros H; cbn in H; repeat destruct H as [<-|H]; try reflexivity; contradiction. Qed.

  (** The steps taken at [n]. *)
  Fixpoint steps_of (n : nat) (ls : list (@Label C)) : nat :=
    match ls with
    | [] => 0
    | ℓ :: ls' => (if label_is n ℓ then 1 else 0) + steps_of n ls'
    end.

  (** Did the target of [n] stay put? *)
  Definition tgt_same (γ γ' : State) (n : nat) : bool :=
    match target γ n, target γ' n with
    | Some w, Some w' => if view_eq_dec K_eq_dec w w' then true else false
    | None, None => true
    | _, _ => false
    end.

  Lemma tgt_same_spec γ γ' n : tgt_same γ γ' n = true <-> target γ' n = target γ n.
  Proof.
    unfold tgt_same; destruct (target γ n) as [w|], (target γ' n) as [w'|]; split; try discriminate;
      try reflexivity; try congruence.
    - destruct (view_eq_dec K_eq_dec w w'); [intros _; congruence | discriminate].
    - intros [= ->]; destruct (view_eq_dec K_eq_dec w w); [reflexivity | contradiction].
  Qed.

  (** The steps after which the target of [n] has turned: V(n). *)
  Fixpoint turns (n : nat) (γ : State) (ls : list (@Label C)) : nat :=
    match ls with
    | [] => 0
    | ℓ :: ls' => match step γ ℓ with
                  | Some γ' => (if tgt_same γ γ' n then 0 else 1) + turns n γ' ls'
                  | None => 0
                  end
    end.

  (** ** The potential *)
  Definition psi (γ : State) (n : nat) : nat :=
    match fibers γ n with
    | Some f => mu γ n f + (if disposed f then 0 else 1)
    | None => if n <? next γ then 0 else Mf
    end.

  Record FInv (n : nat) (γ : State) : Prop := {
    f_t : TInv γ;
    f_acc : forall f, fibers γ n = Some f -> length (acc_of (life f)) <= A }.

  Lemma finv_step n γ γ' x ℓ :
    FInv n γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> FInv n γ'.
  Proof.
    intros F Hin Hs; constructor.
    - exact (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ (f_t _ _ F) Hs).
    - intros f' Hn'.
      destruct (ReachCost.acc_step K_eq_dec Σ prog Kb HK rank Hrank γ γ' x ℓ n f'
                  (f_t _ _ F) Hin Hs Hn') as [H|(f & Hn & H)]; [lia|].
      pose proof (f_acc _ _ F f Hn); lia.
  Qed.

  Lemma psi_le n γ : FInv n γ -> psi γ n <= Mf.
  Proof.
    intros F; unfold psi, Mf.
    destruct (fibers γ n) as [f|] eqn:Hn.
    - pose proof (ReachCost.mu_le K_eq_dec Σ prog Kb γ n f).
      pose proof (f_acc _ _ F f Hn); destruct (disposed f); lia.
    - destruct (n <? next γ); lia.
  Qed.

  (** ** A step of [n] lowers the potential *)
  Lemma psi_own n γ γ' ℓ :
    TInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> S (psi γ' n) <= psi γ n.
  Proof.
    intros I Hin H.
    destruct (lstep_present K_eq_dec Σ prog γ γ' n ℓ Hin H) as [fn Hn].
    pose proof (mu_drop K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn I Hin H Hn) as Hd.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn I Hin H Hn)
      as (_ & _ & E3 & _ & _).
    unfold psi; rewrite Hn.
    destruct (fibers γ' n) as [fn'|] eqn:Hn'.
    - destruct (E3 fn' eq_refl) as [_ ->]; destruct (disposed fn); lia.
    - pose proof (wf_names _ _ _ _ (t_wf _ _ _ _ _ I) n fn Hn).
      pose proof (step_next K_eq_dec Σ prog γ γ' ℓ H).
      destruct (Nat.ltb_spec n (next γ')); [destruct (disposed fn); lia | lia].
  Qed.

  (** ** A step of another fiber *)

  (** The children of [n] are disposed or removed only by steps of [n]
      or of themselves; neither raises their flag. *)
  Lemma childflag_other n fn γ γ' x ℓ y :
    TInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> x <> n ->
    fibers γ n = Some fn -> In (USpawn Σ y) (acc_of (life fn)) ->
    childflag γ' y <= childflag γ y.
  Proof.
    intros I Hin H Hxn Hn Hy.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin H) as [fx Hx].
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx I Hin H Hx)
      as (E1 & E2 & E3 & _ & _).
    unfold Termination.childflag.
    destruct (fibers γ y) as [fy|] eqn:Hfy.
    - destruct (Nat.eq_dec y x) as [->|Hyx].
      + rewrite Hx in Hfy; injection Hfy as <-.
        destruct (fibers γ' x) as [fx'|] eqn:Hx'; [|lia].
        destruct (E3 fx' eq_refl) as [_ ->]; destruct (disposed fx); lia.
      + destruct (E1 y fy Hyx Hfy) as [->|[_ Hinn]]; [destruct (disposed fy); lia|].
        exfalso.
        pose proof (t_so _ _ _ _ _ I n fn y fy Hn Hy Hfy) as P1.
        pose proof (t_so _ _ _ _ _ I x fx y fy Hx Hinn Hfy) as P2.
        congruence.
    - destruct (fibers γ' y) as [fy'|] eqn:Hfy'; [|lia].
      destruct (E2 y fy' Hfy Hfy') as [Hye _].
      pose proof (wf_spawn_lt _ _ _ _ (t_wf _ _ _ _ _ I) n fn y Hn Hy); lia.
  Qed.

  Lemma mu_same γ γ' n f f' :
    life f' = life f -> target γ' n = target γ n ->
    (disposed f = true -> disposed f' = true) ->
    (forall y, In (USpawn Σ y) (acc_of (life f)) -> childflag γ' y <= childflag γ y) ->
    mu γ' n f' + (if disposed f' then 0 else 1) <= mu γ n f + (if disposed f then 0 else 1).
  Proof.
    intros El Et Hd Hc.
    assert (Ht : forall w, target_is K_eq_dec Σ prog γ' n w = target_is K_eq_dec Σ prog γ n w)
      by (intros w; apply target_is_stable; exact Et).
    unfold Termination.mu, Termination.muU, Termination.dflag; rewrite El, Et.
    revert Hc; destruct (life f) as [[e|]|P acc w|acc w|acc w z]; cbn [Calculus.acc_of]; intros Hc.
    - destruct (disposed f), (disposed f'); try lia; discriminate (Hd eq_refl).
    - destruct (target γ n); destruct (disposed f), (disposed f'); try lia; discriminate (Hd eq_refl).
    - rewrite Ht; cbn [Termination.Wt].
      destruct (target_is K_eq_dec Σ prog γ n w), (target γ n);
        destruct (disposed f), (disposed f'); try lia; discriminate (Hd eq_refl).
    - rewrite Ht; pose proof (Wt_mono Σ γ γ' acc Hc).
      destruct (target_is K_eq_dec Σ prog γ n w), (target γ n);
        destruct (disposed f), (disposed f'); try lia; discriminate (Hd eq_refl).
    - pose proof (Wt_mono Σ γ γ' acc Hc).
      destruct z, (target γ n); destruct (disposed f), (disposed f'); try lia; discriminate (Hd eq_refl).
  Qed.

  Lemma psi_other n γ γ' x ℓ :
    FInv n γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> x <> n ->
    tgt_same γ γ' n = true -> psi γ' n <= psi γ n.
  Proof.
    intros F Hin H Hxn Hs; apply tgt_same_spec in Hs.
    pose proof (f_t _ _ F) as I.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin H) as [fx Hx].
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx I Hin H Hx)
      as (E1 & E2 & _ & _ & _).
    unfold psi.
    destruct (fibers γ n) as [fn|] eqn:Hn.
    - pose proof (fun y Hy => childflag_other n fn γ γ' x ℓ y I Hin H Hxn Hn Hy) as Hc.
      destruct (E1 n fn (not_eq_sym Hxn) Hn) as [Hn'|[Hn' _]]; rewrite Hn'.
      + exact (mu_same γ γ' n fn fn eq_refl Hs (fun e => e) Hc).
      + apply mu_same; [reflexivity | exact Hs | intros _; reflexivity | exact Hc].
    - destruct (Nat.ltb_spec n (next γ)) as [Hlt|Hge].
      + destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        * destruct (E2 n fn' Hn Hn') as [He _]; lia.
        * pose proof (step_next K_eq_dec Σ prog γ γ' ℓ H).
          destruct (Nat.ltb_spec n (next γ')); lia.
      + exact (psi_le n γ' (finv_step n γ γ' x ℓ F Hin H)).
  Qed.

  (** ** The bound *)
  Theorem fiber_cost n : forall ls γ γe,
    FInv n γ -> Lifecycle ls -> run_labels γ ls = Some γe ->
    steps_of n ls + psi γe n <= psi γ n + Mf * turns n γ ls.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ γe F Hl Hr; cbn [Calculus.run_labels] in Hr.
    - injection Hr as <-; cbn; lia.
    - destruct (step γ ℓ) as [γ'|] eqn:Hs; [|discriminate].
      destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
      pose proof (finv_step n γ γ' x ℓ F Hin Hs) as F'.
      specialize (IH γ' γe F' (fun ℓ' H => Hl ℓ' (or_intror H)) Hr).
      cbn [turns steps_of]; rewrite Hs, (label_is_of n ℓ x Hin).
      destruct (Nat.eqb_spec x n) as [->|Hxn].
      + pose proof (psi_own n γ γ' ℓ (f_t _ _ F) Hin Hs).
        destruct (tgt_same γ γ' n); nia.
      + destruct (tgt_same γ γ' n) eqn:Ets.
        * pose proof (psi_other n γ γ' x ℓ F Hin Hs Hxn Ets); nia.
        * pose proof (psi_le n γ' F'); nia.
  Qed.

  (** S(n) <= Mf (V(n) + 1). *)
  Theorem fiber_bound n ls γ γe :
    FInv n γ -> Lifecycle ls -> run_labels γ ls = Some γe ->
    steps_of n ls <= Mf * (turns n γ ls + 1).
  Proof.
    intros F Hl Hr.
    pose proof (fiber_cost n ls γ γe F Hl Hr); pose proof (psi_le n γ F); nia.
  Qed.

  (** ** Turns come from lower ranks *)
  Definition lrank (γ : State) (ℓ : @Label C) : nat :=
    match ℓ with
    | LBegin x | LStep x | LDivert x | LLeave x | LUndo x | LRetireChild x | LUnloaded x
    | LRemove x => match fibers γ x with Some f => frank f | None => 0 end
    | _ => 0
    end.

  (** The steps of the run taken at rank below [r]. *)
  Fixpoint lower (r : nat) (γ : State) (ls : list (@Label C)) : nat :=
    match ls with
    | [] => 0
    | ℓ :: ls' => match step γ ℓ with
                  | Some γ' => (if lrank γ ℓ <? r then 1 else 0) + lower r γ' ls'
                  | None => 0
                  end
    end.

  (** [n] is allocated and, while present, of rank [r]. *)
  Definition RInv (n r : nat) (γ : State) : Prop :=
    TInv γ /\ n < next γ /\ forall f, fibers γ n = Some f -> frank f = r.

  Lemma turn_lower n r γ γ' x ℓ :
    RInv n r γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    RInv n r γ' /\ (tgt_same γ γ' n = false -> lrank γ ℓ < r).
  Proof.
    intros (I & Hlt & Hr) Hin H.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin H) as [fx Hx].
    pose proof (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx I Hin H Hx) as EF.
    pose proof EF as (E1 & E2 & E3 & E5 & _).
    assert (Hlr : lrank γ ℓ = frank fx)
      by (cbn in Hin; repeat destruct Hin as [<-|Hin]; try contradiction; cbn; rewrite Hx; reflexivity).
    pose proof (step_next K_eq_dec Σ prog γ γ' ℓ H).
    split.
    - split; [exact (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ I H)|split; [lia|]].
      intros f' Hn'.
      destruct (fibers γ n) as [fn|] eqn:Hn.
      + destruct (Nat.eq_dec x n) as [->|Hxn].
        * rewrite Hx in Hn; injection Hn as <-.
          destruct (E3 f' Hn') as [-> _]; apply Hr; congruence.
        * destruct (E1 n fn (not_eq_sym Hxn) Hn) as [E|[E _]]; rewrite Hn' in E; injection E as E; subst f';
            [apply Hr; congruence|cbn [Calculus.comp]; apply Hr; congruence].
      + destruct (E2 n f' Hn Hn') as [He _]; lia.
    - intros Ht; rewrite Hlr.
      destruct (Nat.eq_dec x n) as [->|Hxn].
      + exfalso.
        assert (E : target γ' n = target γ n).
        { destruct (fibers γ' n) as [fx'|] eqn:Hx'.
          - destruct (E3 fx' eq_refl) as [Hc Hd].
            exact (target_stable K_eq_dec Σ prog Kb rank Hrank γ γ' n fx n fx fx'
                     I EF Hx Hx Hx' Hc Hd (le_n _)).
          - unfold Calculus.target; rewrite Hx, Hx', (E5 eq_refl); reflexivity. }
        apply tgt_same_spec in E; congruence.
      + destruct (fibers γ n) as [fn|] eqn:Hn.
        * rewrite <- (Hr fn ltac:(congruence)).
          destruct (E1 n fn (not_eq_sym Hxn) Hn) as [Hn'|[Hn' Hin']].
          -- destruct (Compare_dec.le_lt_dec (frank fn) (frank fx)) as [Hle|Hgt]; [exfalso|exact Hgt].
             pose proof (target_stable K_eq_dec Σ prog Kb rank Hrank γ γ' x fx n fn fn
                           I EF Hx Hn Hn' eq_refl eq_refl Hle) as E.
             apply tgt_same_spec in E; congruence.
          -- exact (child_rank K_eq_dec Σ prog Kb rank Hrank γ x fx n fn I Hx Hin' Hn).
        * exfalso.
          destruct (fibers γ' n) as [fn'|] eqn:Hn'; [destruct (E2 n fn' Hn Hn'); lia|].
          assert (E : target γ' n = target γ n) by (unfold Calculus.target; rewrite Hn, Hn'; reflexivity).
          apply tgt_same_spec in E; congruence.
  Qed.

  Theorem turns_lower n r : forall ls γ γe,
    RInv n r γ -> Lifecycle ls -> run_labels γ ls = Some γe -> turns n γ ls <= lower r γ ls.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ γe R Hl Hr; cbn [Calculus.run_labels] in Hr; cbn [turns lower];
      [lia|].
    destruct (step γ ℓ) as [γ'|] eqn:Hs; [|discriminate].
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    destruct (turn_lower n r γ γ' x ℓ R Hin Hs) as [R' Ht].
    specialize (IH γ' γe R' (fun ℓ' H => Hl ℓ' (or_intror H)) Hr).
    destruct (tgt_same γ γ' n); [|specialize (Ht eq_refl)];
      destruct (Nat.ltb_spec (lrank γ ℓ) r); lia.
  Qed.

  (** S(n) <= Mf (L + 1), with [L] the steps taken at lower rank. *)
  Theorem fiber_lower n r ls γ γe :
    FInv n γ -> n < next γ -> (forall f, fibers γ n = Some f -> frank f = r) ->
    Lifecycle ls -> run_labels γ ls = Some γe ->
    steps_of n ls <= Mf * (lower r γ ls + 1).
  Proof.
    intros F Hlt Hr Hl Hrun.
    pose proof (fiber_bound n ls γ γe F Hl Hrun).
    pose proof (turns_lower n r ls γ γe (conj (f_t _ _ F) (conj Hlt Hr)) Hl Hrun); nia.
  Qed.
End Fiber.

Print Assumptions fiber_bound.
Print Assumptions fiber_lower.
