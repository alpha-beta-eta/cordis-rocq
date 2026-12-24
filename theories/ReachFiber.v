(** * A per-fiber bound on the steps of a run (docs/properties/LOCALITY.md, L3)

    Counterpart of the paper's Theorem 73, S(n) <= (K+3)(V(n)+1): the
    steps a fiber takes are bounded by the number of times its target
    turns, fiber by fiber. [ReachCost] bounds the length of a whole run
    rank by rank; here the bound is per fiber.

    Fix a fiber name [n] and a run of lifecycle steps from a state whose
    undo list at [n] has length at most [A] (with [Kb <= A]). Let
    [steps_of n ls] be the steps the run takes at [n], and [turns n γ ls]
    the steps after which the target of [n] differs from before. Then
    ([fiber_bound])

      steps_of n ls <= Cy * (turns n γ ls + 2) + 2 (A - Kb),   Cy = 3Kb + 4.

    [Cy] is one load cycle: [L-Begin], at most [Kb] effect steps and the
    step that ends the load, the divert or leave, at most [2Kb] undo
    steps (an item takes one, a child two: [L-RetireChild], then
    [L-Undo]), and [L-Unloaded]. Each turn of the target pays for at
    most one cycle. The paper's K+3 counts an unload as one step; here
    it takes a step per undo item. The extra [+2] and [2 (A - Kb)] pay
    for the start: [n] may be in the middle of a cycle, with up to [A]
    items (reactions push spawn items on an Active fiber), which it
    unloads before loading again. [Cy * (turns + 1)] alone is not
    enough: a fiber that has loaded [Kb] spawns against a turned
    target may, with no further turn, divert, unload, begin again, load
    [Kb] spawns, fail and unload again: [5Kb + 5] steps (not proved
    here).

    The argument is a potential, [psi] ([psiL] per life): the steps [n]
    may still take before its target turns, plus one for [L-Remove]. A
    cycle is charged in full at [L-Begin], including the undo of the
    items it will push, and a fiber that will have to load again after
    its unload carries one more [Cy].
    - a step of [n] lowers it by at least one ([psi_own]);
    - a step of another fiber raises it by at most [Cy], and only if
      the target of [n] turns ([psi_other], [psiL_cmp]): the life of
      [n] is untouched and the flags of its children only fall;
    - it is never above [2 Cy + 2 (A - Kb)] ([psi_le]).

    The second half of Theorem 73 bounds V(n) by the steps of the
    fibers [n] depends on. For a fiber allocated at the start, every
    turn of its target happens at a step of a fiber of strictly lower
    rank ([turns_lower], [fiber_lower]). Closer to the paper
    ([turns_pre_le]): a turn happens at a step of a fiber whose
    component may provide a key [n] depends on (m ≺ n), or at the step
    that disposes [n], at most once, so V(n) <= 1 + Σ_{m ≺ n} S(m) and

      steps_of n ls <= Cy * (pre_steps c γ ls + 3) + 2 (A - Kb)   ([fiber_pre])

    with [c] the component of [n]: the recursion B(n) = (K+3)(2 +
    Σ_{m ≺ n} B(m)) of the paper. The proof reads off [visible] that a
    key's visibility moves only with its binding and its owner's life,
    both changed only by fibers that provide the key ([visible_nofeed]).

    Of the ranks, the per-fiber bounds ([fiber_cost], [fiber_bound],
    [turns_pre], [turns_pre_le], [fiber_pre]) need only that no component
    is above itself ([Hab]: it neither spawns itself nor provides a key
    it depends on), for a fiber's own step to leave its own target alone
    ([target_self]) and its children apart from itself. A rank gives
    [Hab] ([ab_of_rank]). Only [turns_lower] and [fiber_lower], whose
    statements count steps by rank, take the global [Hrank]. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Locality Reach.
From Cordis Require ReachOnce ReachTight ReachSafe ReachCost.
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
  (** No component is above itself: it neither provides a key it
      depends on nor spawns itself. Implied by a rank ([ab_of_rank]). *)
  Hypothesis Hab : forall c, ~ Above Σ prog c c.
  Let Hirr : forall c, ~ Spawns Σ prog c c := fun c H => Hab c (or_intror H).

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).
  Local Notation childflag := (Termination.childflag Σ).

  Variable A : nat.
  Hypothesis HA : Kb <= A.

  Definition Cy : nat := 3 * Kb + 4.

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

  (** ** The potential

      [psiL γ n l] bounds the steps [n] may still take from life [l] before
      its target turns, plus one for a final [L-Remove]. A load cycle
      from [L-Begin] costs at most [Cy = 3Kb + 4]: the begin, at most [Kb]
      effect steps each followed later by its undo (two steps for a
      child: [L-RetireChild], then [L-Undo]), the step that ends the
      load, the divert or leave, and [L-Unloaded]. That cycle is charged
      in full at [L-Begin]; a fiber that will have to load again once
      its unload is done carries one more [Cy] ([nx], [al]). *)
  Local Notation Wt := (Termination.Wt Σ).
  Local Notation target_is := (target_is K_eq_dec Σ prog).

  Definition nx (γ : State) (n : nat) : nat :=
    match target γ n with Some _ => Cy | None => 0 end.

  Definition al (γ : State) (n : nat) (w : @View K) : nat :=
    if target_is γ n w then 0 else nx γ n.

  Definition psiL (γ : State) (n : nat) (l : @Life K Σ C) : nat :=
    1 + match l with
        | Inactive _ (Some _) => 0
        | Inactive _ None => nx γ n
        | Loading _ _ acc w => Wt γ acc + 3 * (Kb - length acc) + 3 + al γ n w
        | Active _ acc w => Wt γ acc + 2 + al γ n w
        | Unloading _ acc _ z => Wt γ acc + 1 + match z with None => nx γ n | Some _ => 0 end
        end.

  Definition psi (γ : State) (n : nat) : nat :=
    match fibers γ n with
    | Some f => psiL γ n (life f)
    | None => if n <? next γ then 0 else 1 + Cy
    end.

  Lemma psi_some γ n f : fibers γ n = Some f -> psi γ n = psiL γ n (life f).
  Proof. intros H; unfold psi; rewrite H; reflexivity. Qed.

  Lemma psi_none γ n : fibers γ n = None -> psi γ n = if n <? next γ then 0 else 1 + Cy.
  Proof. intros H; unfold psi; rewrite H; reflexivity. Qed.

  Lemma nx_le γ n : nx γ n <= Cy.
  Proof. unfold nx; destruct (target γ n); lia. Qed.

  Lemma al_le γ n w : al γ n w <= Cy.
  Proof. unfold al; destruct (target_is γ n w); [lia|apply nx_le]. Qed.

  Lemma nx_on γ n w : target γ n = Some w -> nx γ n = Cy.
  Proof. intros H; unfold nx; rewrite H; reflexivity. Qed.

  Lemma al_on γ n w : target_is γ n w = true -> al γ n w = 0.
  Proof. intros H; unfold al; rewrite H; reflexivity. Qed.

  Lemma al_off γ n w : target_is γ n w = false -> al γ n w = nx γ n.
  Proof. intros H; unfold al; rewrite H; reflexivity. Qed.

  Lemma wt_pos (γ : State) (u : @Undo K Σ) : 1 <= Termination.wt Σ γ u <= 2.
  Proof.
    destruct u; cbn [Termination.wt]; [lia|lia|].
    unfold Termination.childflag; destruct (fibers γ _) as [g|]; [destruct (disposed g)|]; lia.
  Qed.

  (** ** A fiber's own step leaves its target alone

      [Termination.target_stable] with [m = n], from [Hab] alone: the
      stepper provides no key it depends on, and the other fibers it
      touches (its children, flagged disposed) keep their lives. *)
  Lemma visible_self γ γ' n fn k :
    TInv γ -> Termination.Effects K_eq_dec Σ prog γ γ' n fn -> fibers γ n = Some fn ->
    In k (deps Σ (prog (fcomp fn))) -> Calculus.visible Σ γ' k = Calculus.visible Σ γ k.
  Proof.
    intros I EF Hn Hk.
    pose proof EF as (E1 & _ & _ & _ & EB).
    assert (Hnp : kmem K_eq_dec k (provs Σ (prog (fcomp fn))) = true -> False).
    { intros Hp; apply (Hab (fcomp fn)); left; exists k; split; [exact (kmem_In K_eq_dec k _ Hp) | exact Hk]. }
    assert (Owner : forall b, Calculus.binds Σ γ k = Some b ->
              exists fo fo', fibers γ (owner Σ b) = Some fo /\
                fibers γ' (owner Σ b) = Some fo' /\ life fo' = life fo).
    { intros b Hb.
      destruct (wf_bind K_eq_dec Σ prog γ (t_wf _ _ _ _ _ I) k b Hb) as (fo & Ho & _ & Hko & _).
      assert (Hne : owner Σ b <> n).
      { intros E; rewrite E, Hn in Ho; injection Ho as <-; exact (Hnp Hko). }
      destruct (E1 _ fo Hne Ho) as [Ho'|[Ho' _]]; exists fo; eexists; split; [exact Ho| |exact Ho|];
        split; [exact Ho'|reflexivity|exact Ho'|reflexivity]. }
    destruct (EB k) as [Eq|[(b & b' & Hb & Hb' & Hp & Ho)|Hkm]].
    - unfold Calculus.visible; rewrite Eq.
      destruct (Calculus.binds Σ γ k) as [b|] eqn:Hb; [|reflexivity].
      destruct (Owner b eq_refl) as (fo & fo' & Ho & Ho' & Hl); rewrite Ho, Ho', Hl; reflexivity.
    - unfold Calculus.visible; rewrite Hb, Hb', Ho, Hp.
      destruct (Owner b Hb) as (fo & fo' & Hfo & Hfo' & Hl); rewrite Hfo, Hfo', Hl; reflexivity.
    - exfalso; exact (Hnp Hkm).
  Qed.

  Lemma target_self γ γ' n fn fn' :
    TInv γ -> Termination.Effects K_eq_dec Σ prog γ γ' n fn -> fibers γ n = Some fn ->
    fibers γ' n = Some fn' -> fcomp fn' = fcomp fn -> disposed fn' = disposed fn ->
    target γ' n = target γ n.
  Proof.
    intros I EF Hn Hn' Hc Hd; unfold Calculus.target; rewrite Hn, Hn', Hd, Hc.
    destruct (disposed fn); [reflexivity|].
    apply resolve_stable; intros k Hk; exact (visible_self γ γ' n fn k I EF Hn Hk).
  Qed.

  Record FInv (n : nat) (γ : State) : Prop := {
    f_t : TInv γ;
    f_acc : forall f, fibers γ n = Some f -> length (acc_of (life f)) <= A }.

  Lemma finv_step n γ γ' x ℓ :
    FInv n γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> FInv n γ'.
  Proof.
    intros F Hin Hs; constructor.
    - exact (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ (f_t _ _ F) Hs).
    - intros f' Hn'.
      destruct (ReachCost.acc_step_irr K_eq_dec Σ prog Kb HK Hirr γ γ' x ℓ n f'
                  (f_t _ _ F) Hin Hs Hn') as [H|(f & Hn & H)]; [lia|].
      pose proof (f_acc _ _ F f Hn); lia.
  Qed.

  Lemma psi_le n γ : FInv n γ -> psi γ n <= 2 * Cy + 2 * (A - Kb).
  Proof.
    intros F.
    destruct (fibers γ n) as [f|] eqn:Hn; [|rewrite (psi_none γ n Hn); destruct (n <? next γ); unfold Cy; lia].
    rewrite (psi_some γ n f Hn).
    pose proof (f_acc _ _ F f Hn) as Ha.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; unfold psiL; cbv beta iota;
      cbn [Calculus.acc_of length] in Ha.
    - pose proof (nx_le γ n); unfold Cy in *; lia.
    - pose proof (nx_le γ n); unfold Cy in *; lia.
    - destruct (t_lb _ _ _ _ _ (f_t _ _ F) n f P acc w Hn Hl) as [Hb _].
      pose proof (Wt_le Σ γ acc); pose proof (al_le γ n w); unfold Cy in *; lia.
    - pose proof (Wt_le Σ γ acc); pose proof (al_le γ n w); unfold Cy in *; lia.
    - pose proof (Wt_le Σ γ acc); pose proof (nx_le γ n); destruct z; unfold Cy in *; lia.
  Qed.

  (** The potential of a life moves only with the target, by at most [Cy]. *)
  Lemma psiL_cmp γ γ' n l :
    Wt γ' (acc_of l) <= Wt γ (acc_of l) ->
    psiL γ' n l <= psiL γ n l + (if tgt_same γ γ' n then 0 else Cy).
  Proof.
    intros HW.
    pose proof (nx_le γ' n) as Hnx.
    destruct (tgt_same γ γ' n) eqn:E.
    - apply tgt_same_spec in E.
      assert (Enx : nx γ' n = nx γ n) by (unfold nx; rewrite E; reflexivity).
      assert (Eal : forall w, al γ' n w = al γ n w)
        by (intros w; unfold al; rewrite (target_is_stable K_eq_dec Σ prog γ γ' n w E), Enx; reflexivity).
      destruct l as [[e|]|P acc w|acc w|acc w z]; unfold psiL; cbv beta iota; cbn [Calculus.acc_of] in HW;
        rewrite ?Enx, ?Eal; [lia|lia|lia|lia|destruct z; lia].
    - destruct l as [[e|]|P acc w|acc w|acc w z]; unfold psiL; cbv beta iota; cbn [Calculus.acc_of] in HW;
        [lia|lia|pose proof (al_le γ' n w); lia|pose proof (al_le γ' n w); lia|destruct z; lia].
  Qed.

  (** ** A step of [n] lowers the potential *)

  (** The flags of [n]'s children only fall at a step of [n]. *)
  Lemma childflag_own n fn γ γ' ℓ y :
    TInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' ->
    fibers γ n = Some fn -> In (USpawn Σ y) (acc_of (life fn)) ->
    childflag γ' y <= childflag γ y.
  Proof.
    intros I Hin H Hn Hy.
    destruct (Reach.lstep_effects_irr K_eq_dec Σ prog Hirr γ γ' n ℓ fn (tinv_w K_eq_dec Σ prog Kb γ I) Hin H Hn)
      as (E1 & E2 & _ & _ & _).
    pose proof (ReachCost.own_item_ne_irr K_eq_dec Σ prog Kb Hirr γ n fn y I Hn Hy) as Hyn.
    unfold Termination.childflag.
    destruct (fibers γ y) as [fy|] eqn:Hfy.
    - destruct (E1 y fy Hyn Hfy) as [->|[-> _]]; cbn [Calculus.disposed]; destruct (disposed fy); lia.
    - destruct (fibers γ' y) as [fy'|] eqn:Hfy'; [|lia].
      destruct (E2 y fy' Hfy Hfy') as [Hye _].
      pose proof (wf_spawn_lt _ _ _ _ (t_wf _ _ _ _ _ I) n fn y Hn Hy); lia.
  Qed.

  (** [ReachOnce.unloading_step2], knowing that a retired child was live. *)
  Lemma unloading_cases γ γ' x fx acc w z ℓ :
    fibers γ x = Some fx -> life fx = Unloading Σ acc w z -> In ℓ (lifecycle_labels x) ->
    step γ ℓ = Some γ' ->
    (exists u acc', acc = u :: acc' /\ Calculus.undo_step K_eq_dec Σ γ x fx u acc' w z = Some γ') \/
    (exists m acc' g, acc = USpawn Σ m :: acc' /\ fibers γ m = Some g /\ disposed g = false /\
       γ' = Calculus.set_fiber Σ γ m (mkFiber Σ (fcomp g) (Calculus.parent Σ g) true (life g))) \/
    (acc = [] /\ γ' = set_life Σ γ x fx (Inactive Σ z)).
  Proof.
    intros Hm Hl Hin Hs; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
      [cbn [Calculus.step] in Hs; rewrite Hm, Hl in Hs; cbv beta iota in Hs; try discriminate|]);
      try contradiction.
    - destruct acc as [|u acc']; [discriminate|].
      destruct (Calculus.held Σ γ x (u :: acc')); [discriminate|].
      left; exists u, acc'; auto.
    - destruct acc as [|u acc']; [discriminate|].
      destruct u as [k p t g|k p|m]; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      destruct (Calculus.held Σ γ x (USpawn Σ m :: acc') || disposed g) eqn:Hor; [discriminate|].
      apply orb_false_iff in Hor as [_ Hdg].
      injection Hs as <-; right; left; exists m, acc', g; auto.
    - destruct acc; [injection Hs as <-; right; right; auto|discriminate].
  Qed.

  Lemma psi_own n γ γ' ℓ :
    TInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> S (psi γ' n) <= psi γ n.
  Proof.
    intros I Hin H.
    destruct (lstep_present K_eq_dec Σ prog γ γ' n ℓ Hin H) as [fn Hn].
    pose proof (Reach.lstep_effects_irr K_eq_dec Σ prog Hirr γ γ' n ℓ fn (tinv_w K_eq_dec Σ prog Kb γ I) Hin H Hn) as EF.
    pose proof EF as (_ & _ & E3 & _ & _).
    assert (Ht : forall fn', fibers γ' n = Some fn' -> target γ' n = target γ n).
    { intros fn' Hn'; destruct (E3 fn' Hn') as [Hc Hd].
      exact (target_self γ γ' n fn fn' I EF Hn Hn' Hc Hd). }
    assert (Hnx : forall fn', fibers γ' n = Some fn' -> nx γ' n = nx γ n)
      by (intros fn' Hn'; unfold nx; rewrite (Ht fn' Hn'); reflexivity).
    assert (Hal : forall fn' w, fibers γ' n = Some fn' -> al γ' n w = al γ n w)
      by (intros fn' w Hn'; unfold al;
          rewrite (target_is_stable K_eq_dec Σ prog γ γ' n w (Ht fn' Hn')), (Hnx fn' Hn'); reflexivity).
    assert (HW : forall l, (forall y, In (USpawn Σ y) l -> In (USpawn Σ y) (acc_of (life fn))) ->
                   Wt γ' l <= Wt γ l)
      by (intros l Hl; apply Wt_mono; intros y Hy;
          exact (childflag_own n fn γ γ' ℓ y I Hin H Hn (Hl y Hy))).
    assert (SL : forall γ1 L, fibers (set_life Σ γ1 n fn L) n = Some (ReachOnce.mkF Σ fn L))
      by (intros; rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    pose proof (t_lb _ _ _ _ _ (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ I H)) as LB'.
    rewrite (psi_some γ n fn Hn).
    destruct (life fn) as [z|P acc w|acc w|acc w z] eqn:Hl.
    - destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γ' n fn z ℓ Hn Hl Hin H)
        as [(_ & w & -> & Htw & ->)|(_ & _ & Hn')].
      + rewrite (psi_some _ n _ (SL _ _)); cbn [ReachOnce.mkF Calculus.life]; unfold psiL; cbv beta iota; cbn [Termination.Wt length].
        rewrite (Hal _ w (SL _ _)), (al_on γ n w (proj2 (target_is_spec K_eq_dec Σ prog γ n w) Htw)),
          (nx_on γ n w Htw); unfold Cy; lia.
      + rewrite (psi_none γ' n Hn').
        pose proof (wf_names _ _ _ _ (t_wf _ _ _ _ _ I) n fn Hn).
        pose proof (step_next K_eq_dec Σ prog γ γ' ℓ H).
        destruct (Nat.ltb_spec n (next γ')); [|lia]; destruct z; unfold psiL; cbv beta iota; lia.
    - assert (HWa : Wt γ' acc <= Wt γ acc) by (apply HW; cbn [Calculus.acc_of]; auto).
      destruct (ReachOnce.loading_step K_eq_dec Σ prog γ γ' n fn P acc w ℓ Hn Hl Hin H)
        as [(Hms & ->)|(Hti & ->)].
      + destruct (ReachOnce.load_life K_eq_dec Σ prog γ n fn P acc w) as (L & Hx' & HLc).
        rewrite (psi_some _ n _ Hx'); cbn [ReachOnce.mkF Calculus.life].
        destruct HLc as [(-> & ->)|[(e & ->)|(P' & u & -> & _)]]; unfold psiL; cbv beta iota;
          cbn [Termination.Wt length]; rewrite ?(Hal _ w Hx').
        * cbn [Calculus.may_step] in Hms; rewrite (al_on γ n w Hms); lia.
        * lia.
        * pose proof (proj1 (LB' n _ P' (u :: acc) w Hx' eq_refl)) as Hb; cbn [length] in Hb.
          match goal with |- context [Termination.wt Σ ?g u] => pose proof (wt_pos g u) end; lia.
      + rewrite (psi_some _ n _ (SL _ _)); cbn [ReachOnce.mkF Calculus.life]; unfold psiL; cbv beta iota.
        rewrite (Hnx _ (SL _ _)), (al_off γ n w Hti); lia.
    - assert (HWa : Wt γ' acc <= Wt γ acc) by (apply HW; cbn [Calculus.acc_of]; auto).
      destruct (ReachOnce.active_leave K_eq_dec Σ prog γ γ' n fn acc w ℓ Hn Hl Hin H) as (Hti & ->).
      rewrite (psi_some _ n _ (SL _ _)); cbn [ReachOnce.mkF Calculus.life]; unfold psiL; cbv beta iota.
      rewrite (Hnx _ (SL _ _)), (al_off γ n w Hti); lia.
    - destruct (unloading_cases γ γ' n fn acc w z ℓ Hn Hl Hin H)
        as [(u & acc' & -> & Hu)|[(m & acc' & g & -> & Hg & Hdg & ->)|(-> & ->)]].
      + destruct (ReachTight.undo_step_shape K_eq_dec Σ γ γ' n fn u acc' w z Hu) as (Hf & _ & _).
        assert (Hx' : fibers γ' n = Some (ReachOnce.mkF Σ fn (Unloading Σ acc' w z)))
          by (rewrite Hf; apply SL).
        assert (HWa : Wt γ' acc' <= Wt γ acc')
          by (apply HW; cbn [Calculus.acc_of]; intros y Hy; right; exact Hy).
        pose proof (wt_pos γ u).
        rewrite (psi_some _ n _ Hx'); cbn [ReachOnce.mkF Calculus.life]; unfold psiL; cbv beta iota; cbn [Termination.Wt].
        rewrite (Hnx _ Hx'); destruct z; lia.
      + assert (Hmn : m <> n).
        { apply (ReachCost.own_item_ne_irr K_eq_dec Σ prog Kb Hirr γ n fn m I Hn); rewrite Hl; left; reflexivity. }
        assert (Fs : forall y, fibers (Calculus.set_fiber Σ γ m
                       (mkFiber Σ (fcomp g) (Calculus.parent Σ g) true (life g))) y =
                       if Nat.eqb y m then Some (mkFiber Σ (fcomp g) (Calculus.parent Σ g) true (life g))
                       else fibers γ y)
          by (intros y; unfold Calculus.set_fiber, with_fibers, fupd; cbn [Calculus.fibers];
              destruct (Nat.eqb_spec y m), (Nat.eqb_spec m y); congruence).
        assert (Hx' : fibers (Calculus.set_fiber Σ γ m
                  (mkFiber Σ (fcomp g) (Calculus.parent Σ g) true (life g))) n = Some fn)
          by (rewrite Fs; apply Nat.eqb_neq in Hmn; rewrite (Nat.eqb_sym n m), Hmn; exact Hn).
        assert (HWa : Wt (Calculus.set_fiber Σ γ m
                  (mkFiber Σ (fcomp g) (Calculus.parent Σ g) true (life g))) acc' <= Wt γ acc')
          by (apply HW; cbn [Calculus.acc_of]; intros y Hy; right; exact Hy).
        rewrite (psi_some _ n _ Hx'), Hl; unfold psiL; cbv beta iota; cbn [Termination.Wt Termination.wt].
        rewrite (Hnx _ Hx').
        unfold Termination.childflag at 1 2; rewrite Fs, Nat.eqb_refl, Hg, Hdg; cbn [Calculus.disposed].
        destruct z; lia.
      + rewrite (psi_some _ n _ (SL _ _)); cbn [ReachOnce.mkF Calculus.life].
        destruct z; unfold psiL; cbv beta iota; cbn [Termination.Wt]; [lia|rewrite (Hnx _ (SL _ _)); lia].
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
    destruct (Reach.lstep_effects_irr K_eq_dec Σ prog Hirr γ γ' x ℓ fx (tinv_w K_eq_dec Σ prog Kb γ I) Hin H Hx)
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

  (** A fiber created by a step starts idle. *)
  Lemma new_idle γ γ' x ℓ y f' :
    TInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    fibers γ y = None -> fibers γ' y = Some f' -> life f' = Inactive Σ None.
  Proof.
    intros I Hin Hs Hy Hy'.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hx].
    assert (Hyx : y <> x) by (intros ->; congruence).
    destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl;
      try (rewrite (ReachOnce.no_new K_eq_dec Σ prog γ γ' x ℓ fx y Hin Hs Hx
                     ltac:(intros ? ? ? E; rewrite Hl in E; discriminate) Hy) in Hy'; discriminate).
    destruct (ReachOnce.loading_step K_eq_dec Σ prog γ γ' x fx P acc w ℓ Hx Hl Hin Hs) as [(_ & ->)|(_ & ->)].
    - destruct (ReachSafe.load_fibers K_eq_dec Σ prog γ x fx P acc w y (t_wf _ _ _ _ _ I) Hyx) as [E|(_ & c & E)];
        rewrite E in Hy'; [congruence|injection Hy' as <-; reflexivity].
    - rewrite fibers_set_life in Hy'; apply Nat.eqb_neq in Hyx; rewrite Hyx in Hy'; congruence.
  Qed.

  Lemma psi_other n γ γ' x ℓ :
    FInv n γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> x <> n ->
    psi γ' n <= psi γ n + (if tgt_same γ γ' n then 0 else Cy).
  Proof.
    intros F Hin H Hxn.
    pose proof (f_t _ _ F) as I.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin H) as [fx Hx].
    destruct (Reach.lstep_effects_irr K_eq_dec Σ prog Hirr γ γ' x ℓ fx (tinv_w K_eq_dec Σ prog Kb γ I) Hin H Hx)
      as (E1 & E2 & _ & _ & _).
    destruct (fibers γ n) as [fn|] eqn:Hn.
    - pose proof (fun y Hy => childflag_other n fn γ γ' x ℓ y I Hin H Hxn Hn Hy) as Hc.
      rewrite (psi_some γ n fn Hn).
      destruct (E1 n fn (not_eq_sym Hxn) Hn) as [Hn'|[Hn' _]]; rewrite (psi_some γ' n _ Hn');
        cbn [Calculus.life]; apply psiL_cmp, Wt_mono; exact Hc.
    - rewrite (psi_none γ n Hn).
      destruct (fibers γ' n) as [fn'|] eqn:Hn'.
      + destruct (E2 n fn' Hn Hn') as [He _].
        assert (Hb : (n <? next γ) = false) by (apply Nat.ltb_ge; lia).
        rewrite Hb, (psi_some γ' n fn' Hn'), (new_idle γ γ' x ℓ n fn' I Hin H Hn Hn');
          unfold psiL; cbv beta iota.
        pose proof (nx_le γ' n); lia.
      + rewrite (psi_none γ' n Hn').
        pose proof (step_next K_eq_dec Σ prog γ γ' ℓ H).
        destruct (Nat.ltb_spec n (next γ)), (Nat.ltb_spec n (next γ')); lia.
  Qed.

  (** ** The bound *)
  Theorem fiber_cost n : forall ls γ γe,
    FInv n γ -> Lifecycle ls -> run_labels γ ls = Some γe ->
    steps_of n ls + psi γe n <= psi γ n + Cy * turns n γ ls.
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
      + pose proof (psi_other n γ γ' x ℓ F Hin Hs Hxn).
        destruct (tgt_same γ γ' n); nia.
  Qed.

  (** S(n) <= Cy (V(n) + 2) + 2 (A - Kb). *)
  Theorem fiber_bound n ls γ γe :
    FInv n γ -> Lifecycle ls -> run_labels γ ls = Some γe ->
    steps_of n ls <= Cy * (turns n γ ls + 2) + 2 * (A - Kb).
  Proof.
    intros F Hl Hr.
    pose proof (fiber_cost n ls γ γe F Hl Hr); pose proof (psi_le n γ F); nia.
  Qed.

  (** ** Turns come from predecessors: the second half of Theorem 73 *)

  (** [c'] may provide a key [c] depends on: [c' ≺ c] in the paper. *)
  Definition feeds_b (c' c : C) : bool :=
    existsb (fun k => kmem K_eq_dec k (deps Σ (prog c))) (provs Σ (prog c')).

  Lemma feeds_b_intro c' c k :
    kmem K_eq_dec k (provs Σ (prog c')) = true -> In k (deps Σ (prog c)) -> feeds_b c' c = true.
  Proof.
    intros Hp Hd; unfold feeds_b; apply existsb_exists; exists k; split.
    - exact (kmem_In K_eq_dec k _ Hp).
    - exact (In_kmem K_eq_dec k _ Hd).
  Qed.

  (** Is [ℓ] a step of a fiber whose component feeds [c]? *)
  Definition pre (c : C) (γ : State) (ℓ : @Label C) : bool :=
    match ℓ with
    | LBegin x | LStep x | LDivert x | LLeave x | LUndo x | LRetireChild x | LUnloaded x
    | LRemove x => match fibers γ x with Some f => feeds_b (fcomp f) c | None => false end
    | _ => false
    end.

  (** The steps of the run taken by predecessors of [c]: Σ_{m ≺ n} S(m). *)
  Fixpoint pre_steps (c : C) (γ : State) (ls : list (@Label C)) : nat :=
    match ls with
    | [] => 0
    | ℓ :: ls' => match step γ ℓ with
                  | Some γ' => (if pre c γ ℓ then 1 else 0) + pre_steps c γ' ls'
                  | None => 0
                  end
    end.

  (** One while [n] is present and not disposed. *)
  Definition undisp (γ : State) (n : nat) : nat :=
    match fibers γ n with Some f => if disposed f then 0 else 1 | None => 0 end.

  (** [n] is allocated and, while present, of component [c]. *)
  Definition CInv (n : nat) (c : C) (γ : State) : Prop :=
    TInv γ /\ n < next γ /\ forall f, fibers γ n = Some f -> fcomp f = c.

  (** A step of a fiber that feeds no key of [c] leaves visible the keys
      [c] depends on. *)
  Lemma visible_nofeed γ γ' x ℓ fx c k :
    TInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ x = Some fx ->
    feeds_b (fcomp fx) c = false -> In k (deps Σ (prog c)) ->
    Calculus.visible Σ γ' k = Calculus.visible Σ γ k.
  Proof.
    intros I Hin H Hx Hf Hk.
    destruct (Reach.lstep_effects_irr K_eq_dec Σ prog Hirr γ γ' x ℓ fx (tinv_w K_eq_dec Σ prog Kb γ I) Hin H Hx)
      as (E1 & _ & _ & _ & EB).
    assert (Owner : forall b, Calculus.binds Σ γ k = Some b ->
              exists fo fo', fibers γ (owner Σ b) = Some fo /\
                fibers γ' (owner Σ b) = Some fo' /\ life fo' = life fo).
    { intros b Hb.
      destruct (wf_bind K_eq_dec Σ prog γ (t_wf _ _ _ _ _ I) k b Hb) as (fo & Ho & _ & Hko & _).
      assert (Hne : owner Σ b <> x).
      { intros E; rewrite E, Hx in Ho; injection Ho as <-.
        rewrite (feeds_b_intro _ _ k Hko Hk) in Hf; discriminate. }
      destruct (E1 _ fo Hne Ho) as [Ho'|[Ho' _]]; exists fo; eexists; split; [exact Ho| |exact Ho|];
        split; [exact Ho'|reflexivity|exact Ho'|reflexivity]. }
    destruct (EB k) as [Eq|[(b & b' & Hb & Hb' & Hp & Ho)|Hkm]].
    - unfold Calculus.visible; rewrite Eq.
      destruct (Calculus.binds Σ γ k) as [b|] eqn:Hb; [|reflexivity].
      destruct (Owner b eq_refl) as (fo & fo' & Ho & Ho' & Hl); rewrite Ho, Ho', Hl; reflexivity.
    - unfold Calculus.visible; rewrite Hb, Hb', Ho, Hp.
      destruct (Owner b Hb) as (fo & fo' & Hfo & Hfo' & Hl); rewrite Hfo, Hfo', Hl; reflexivity.
    - rewrite (feeds_b_intro _ _ k Hkm Hk) in Hf; discriminate.
  Qed.

  Lemma turn_pre n c γ γ' x ℓ :
    CInv n c γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    CInv n c γ' /\ undisp γ' n <= undisp γ n /\
    (tgt_same γ γ' n = false -> pre c γ ℓ = true \/ undisp γ' n < undisp γ n).
  Proof.
    intros (I & Hlt & Hc) Hin H.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin H) as [fx Hx].
    pose proof (Reach.lstep_effects_irr K_eq_dec Σ prog Hirr γ γ' x ℓ fx (tinv_w K_eq_dec Σ prog Kb γ I) Hin H Hx) as EF.
    pose proof EF as (E1 & E2 & E3 & E5 & _).
    assert (Hpre : pre c γ ℓ = feeds_b (fcomp fx) c)
      by (cbn in Hin; repeat destruct Hin as [<-|Hin]; try contradiction; cbn; rewrite Hx; reflexivity).
    pose proof (step_next K_eq_dec Σ prog γ γ' ℓ H).
    split; [|split].
    - split; [exact (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ I H)|split; [lia|]].
      intros f' Hn'.
      destruct (fibers γ n) as [fn|] eqn:Hn.
      + destruct (Nat.eq_dec x n) as [->|Hxn].
        * destruct (E3 f' Hn') as [-> _]; apply Hc; congruence.
        * destruct (E1 n fn (not_eq_sym Hxn) Hn) as [E|[E _]]; rewrite Hn' in E; injection E as E; subst f';
            [apply Hc; congruence|cbn [Calculus.comp]; apply Hc; congruence].
      + destruct (E2 n f' Hn Hn') as [He _]; lia.
    - unfold undisp.
      destruct (fibers γ n) as [fn|] eqn:Hn.
      + destruct (Nat.eq_dec x n) as [->|Hxn].
        * destruct (fibers γ' n) as [fn'|] eqn:Hn'; [|lia].
          destruct (E3 fn' eq_refl) as [_ ->]; rewrite Hx in Hn; injection Hn as <-; lia.
        * destruct (E1 n fn (not_eq_sym Hxn) Hn) as [E|[E _]]; rewrite E; cbn [Calculus.disposed];
            [lia|destruct (disposed fn); lia].
      + destruct (fibers γ' n) as [fn'|] eqn:Hn'; [destruct (E2 n fn' Hn Hn'); lia|lia].
    - intros Ht; rewrite Hpre.
      destruct (Nat.eq_dec x n) as [->|Hxn].
      + exfalso.
        assert (E : target γ' n = target γ n).
        { destruct (fibers γ' n) as [fx'|] eqn:Hx'.
          - destruct (E3 fx' eq_refl) as [Hcx Hd].
            exact (target_self γ γ' n fx fx' I EF Hx Hx' Hcx Hd).
          - unfold Calculus.target; rewrite Hx, Hx', (E5 eq_refl); reflexivity. }
        apply tgt_same_spec in E; congruence.
      + destruct (fibers γ n) as [fn|] eqn:Hn.
        * destruct (feeds_b (fcomp fx) c) eqn:Hf; [left; reflexivity|right].
          assert (Hfc : fcomp fn = c) by (apply Hc; congruence).
          destruct (E1 n fn (not_eq_sym Hxn) Hn) as [Hn'|[Hn' _]].
          -- exfalso.
             assert (E : target γ' n = target γ n).
             { unfold Calculus.target; rewrite Hn, Hn'.
               destruct (disposed fn); [reflexivity|].
               apply resolve_stable; intros k Hk.
               rewrite Hfc in Hk; exact (visible_nofeed γ γ' x ℓ fx c k I Hin H Hx Hf Hk). }
             apply tgt_same_spec in E; congruence.
          -- (* disposed by its parent: a fall of [undisp], or no turn *)
             unfold undisp; rewrite Hn, Hn'; cbn [Calculus.disposed].
             destruct (disposed fn) eqn:Hd; [exfalso|lia].
             assert (E : target γ' n = target γ n)
               by (unfold Calculus.target; rewrite Hn, Hn'; cbn [Calculus.disposed]; rewrite Hd; reflexivity).
             apply tgt_same_spec in E; congruence.
        * exfalso.
          destruct (fibers γ' n) as [fn'|] eqn:Hn'; [destruct (E2 n fn' Hn Hn'); lia|].
          assert (E : target γ' n = target γ n) by (unfold Calculus.target; rewrite Hn, Hn'; reflexivity).
          apply tgt_same_spec in E; congruence.
  Qed.

  Theorem turns_pre n c : forall ls γ γe,
    CInv n c γ -> Lifecycle ls -> run_labels γ ls = Some γe ->
    turns n γ ls + undisp γe n <= pre_steps c γ ls + undisp γ n.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ γe R Hl Hr; cbn [Calculus.run_labels] in Hr;
      cbn [turns pre_steps]; [injection Hr as <-; lia|].
    destruct (step γ ℓ) as [γ'|] eqn:Hs; [|discriminate].
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    destruct (turn_pre n c γ γ' x ℓ R Hin Hs) as (R' & Hu & Ht).
    specialize (IH γ' γe R' (fun ℓ' H => Hl ℓ' (or_intror H)) Hr).
    destruct (tgt_same γ γ' n); [|destruct (Ht eq_refl) as [Hp|Hd]; [rewrite Hp|]];
      destruct (pre c γ ℓ); lia.
  Qed.

  (** V(n) <= 1 + Σ_{m ≺ n} S(m): the one is the disposal of [n]. *)
  Corollary turns_pre_le n c ls γ γe :
    CInv n c γ -> Lifecycle ls -> run_labels γ ls = Some γe ->
    turns n γ ls <= pre_steps c γ ls + 1.
  Proof.
    intros R Hl Hr; pose proof (turns_pre n c ls γ γe R Hl Hr).
    assert (undisp γ n <= 1) by (unfold undisp; destruct (fibers γ n) as [f|]; [destruct (disposed f)|]; lia).
    lia.
  Qed.

  (** S(n) <= Cy (Σ_{m ≺ n} S(m) + 3) + 2 (A - Kb), the recursion of Theorem 73. *)
  Theorem fiber_pre n c ls γ γe :
    FInv n γ -> n < next γ -> (forall f, fibers γ n = Some f -> fcomp f = c) ->
    Lifecycle ls -> run_labels γ ls = Some γe ->
    steps_of n ls <= Cy * (pre_steps c γ ls + 3) + 2 * (A - Kb).
  Proof.
    intros F Hlt Hc Hl Hr.
    pose proof (fiber_bound n ls γ γe F Hl Hr).
    pose proof (turns_pre_le n c ls γ γe (conj (f_t _ _ F) (conj Hlt Hc)) Hl Hr); nia.
  Qed.
End Fiber.

(** ** Turns come from lower ranks

    The one part that needs the ranks themselves: a turn of [n]'s target
    is caused by a step at lower rank. *)
Lemma ab_of_rank {K} (Σ : Service) {C} (prog : C -> @Component K Σ C) (rank : C -> nat) :
  (forall c c', Above Σ prog c c' -> rank c < rank c') -> forall c, ~ Above Σ prog c c.
Proof. intros H c Ha; pose proof (H c c Ha); lia. Qed.

Section Lower.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation next := (next Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation target := (Calculus.target Σ prog).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation Lifecycle := (@ReachOnce.Lifecycle C).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Let Hab := ab_of_rank Σ prog rank Hrank.

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).
  Local Notation frank f := (rank (fcomp f)).

  Variable A : nat.
  Hypothesis HA : Kb <= A.

  Local Notation Cy := (Cy Kb).
  Local Notation FInv := (FInv K_eq_dec Σ prog Kb A).
  Local Notation f_t := (f_t K_eq_dec Σ prog Kb A).
  Local Notation tgt_same := (tgt_same K_eq_dec Σ prog).
  Local Notation tgt_same_spec := (tgt_same_spec K_eq_dec Σ prog).
  Local Notation turns := (turns K_eq_dec Σ prog).
  Local Notation steps_of := (@steps_of C).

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

  (** S(n) <= Cy (L + 2) + 2 (A - Kb), with [L] the steps taken at lower rank. *)
  Theorem fiber_lower n r ls γ γe :
    FInv n γ -> n < next γ -> (forall f, fibers γ n = Some f -> frank f = r) ->
    Lifecycle ls -> run_labels γ ls = Some γe ->
    steps_of n ls <= Cy * (lower r γ ls + 2) + 2 * (A - Kb).
  Proof.
    intros F Hlt Hr Hl Hrun.
    pose proof (fiber_bound K_eq_dec Σ prog Kb HK Hab A HA n ls γ γe F Hl Hrun).
    pose proof (turns_lower n r ls γ γe (conj (f_t _ _ F) (conj Hlt Hr)) Hl Hrun); nia.
  Qed.

End Lower.


Print Assumptions fiber_bound.
Print Assumptions fiber_lower.
Print Assumptions turns_pre_le.
Print Assumptions fiber_pre.
