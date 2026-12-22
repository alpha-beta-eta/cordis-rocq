(** * A numeric bound on the length of a run, paid by the reach (docs/properties/LOCALITY.md, L3)

    [ReachState.measure_frame] gives L3 in measure form: outside the
    reach the termination measure [Termination.Phi] is frozen, and every
    step lowers it at the rank of the stepping fiber, which is inside.
    [Phi] is lexicographic over ranks, so that is not a number of steps.
    Here it becomes one.

    Fix a list [Z] of names and a start [γb]. Call a name inside when it
    is in [Z] or not yet allocated at [γb] ([inb]). Consider a run of
    lifecycle steps whose every step is taken by an inside fiber
    ([InRun]). Let [c r] be the number of fibers of [Z] at [γb] of rank
    [r], [A] a bound, at least [Kb], on the lengths of their undo
    lists, and [Rb] a bound on the ranks of the components the fibers of
    [Z] may come to spawn ([SpawnStar], their own included; [HbZ]): no
    rank elsewhere in the table is bounded. Then the run has at most
    [Lb c (S Rb)] steps
    ([cost_bound]), where with [M = 2A + 6Kb + 24]

      Lb c 0 = 0,
      Lb c (r+1) = Lb c r + M c(r) + Lb c r * M * (c(r) + Lb c r).

    The bound depends only on [Kb], [Rb], [A] and the counts [c]: not on
    any fiber outside [Z], nor on the rank of any component they cannot
    spawn.

    The argument, rank by rank ([at_rank]):
    - each inside fiber contributes at most [M] to the measure of its
      rank ([mu_le], [AccInv]: an undo list only grows while loading,
      where it stays within [Kb]);
    - a step of rank [r] lowers the inside measure at [r]; a step of
      higher rank leaves it alone; a step of lower rank may raise it,
      but never above [M] times the number of inside fibers of rank [r]
      ([phi_le]);
    - inside fibers of rank [r] are created only by spawns, that is by
      steps of lower rank, one at a time ([cnt_step]).
    So the steps of rank [r] are at most [M c(r) + L M (c(r) + L)], with
    [L] the steps of lower rank.

    After one input at a settled state, take for [Z] any list that
    covers the fibers of the reach at [γ1] ([reach_L3_bound]): every
    step is inside, by [Reach.reach_run] and [Reach.outside_stuck]
    (no [Decl] needed), so the length of
    any lifecycle run from [γ1] is bounded by the reach alone. The bound
    is coarse (iterated quadratic in the rank); the per-fiber bound in
    the form of the paper's Theorem 73 is [ReachFiber.fiber_bound]. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Locality Reach.
From Cordis Require ReachState ReachOnce ReachSafe.
Import ListNotations.

(** [acc_step] needs of the ranks only that no component spawns itself
    ([Hirr]); [ReachFiber] uses this form. *)
Section AccIrr.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (body Σ (prog c)).
  Hypothesis Hirr : forall c, ~ Spawns Σ prog c c.

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).

  (** A fiber is not its own child ([Termination.own_item_ne]). *)
  Lemma own_item_ne_irr (γ : State) (n : nat) (fn : Fiber) (x : nat) :
    TInv γ -> fibers γ n = Some fn -> In (USpawn Σ x) (acc_of (life fn)) -> x <> n.
  Proof.
    intros I Hn Hin ->.
    exact (Hirr _ (i2_spawn Σ prog γ (t_inv2 _ _ _ _ _ I) n fn n fn Hn Hin Hn)).
  Qed.

  Lemma acc_step_irr γ γ' x ℓ m f' :
    TInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ' m = Some f' ->
    length (acc_of (life f')) <= Kb \/
    exists f, fibers γ m = Some f /\ length (acc_of (life f')) <= length (acc_of (life f)).
  Proof.
    intros T Hin Hs Hm'; pose proof (t_wf _ _ _ _ _ T) as W.
    pose proof (t_lb _ _ _ _ _ T) as LB.
    pose proof (t_lb _ _ _ _ _ (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ T Hs)) as LB'.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hx].
    destruct (Reach.lstep_effects_irr K_eq_dec Σ prog Hirr γ γ' x ℓ fx (tinv_w K_eq_dec Σ prog Kb γ T) Hin Hs Hx) as (E1 & _).
    assert (SL : forall L y, fibers (set_life Σ γ x fx L) y =
                   if Nat.eqb y x then Some (ReachOnce.mkF Σ fx L) else fibers γ y)
      by (intros; rewrite fibers_set_life; reflexivity).
    (* the stepper's new life, when it is [Loading]: bounded by [Kb] *)
    assert (Lo : forall P acc w, life f' = Loading Σ P acc w -> length (acc_of (life f')) <= Kb).
    { intros P acc w E; rewrite E; cbn; exact (proj1 (LB' m f' P acc w Hm' E)). }
    destruct (Nat.eq_dec m x) as [->|Hmx].
    - destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl.
      + destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γ' x fx z ℓ Hx Hl Hin Hs)
          as [(_ & w & _ & _ & ->)|(_ & _ & Hn)].
        * rewrite SL, Nat.eqb_refl in Hm'; injection Hm' as <-; cbn; left; lia.
        * congruence.
      + left; pose proof (proj1 (LB x fx P acc w Hx Hl)) as Hb.
        destruct (ReachOnce.loading_step K_eq_dec Σ prog γ γ' x fx P acc w ℓ Hx Hl Hin Hs)
          as [(_ & ->)|(_ & ->)].
        * destruct (ReachOnce.load_life K_eq_dec Σ prog γ x fx P acc w) as (L & Hx' & HLc).
          rewrite Hx' in Hm'; injection Hm' as <-; cbn [ReachOnce.mkF Calculus.life].
          destruct HLc as [(_ & ->)|[(e & ->)|(P' & u & -> & _)]]; cbn; [lia|lia|].
          exact (proj1 (LB' x _ P' (u :: acc) w Hx' eq_refl)).
        * rewrite SL, Nat.eqb_refl in Hm'; injection Hm' as <-; cbn; lia.
      + destruct (ReachOnce.active_leave K_eq_dec Σ prog γ γ' x fx acc w ℓ Hx Hl Hin Hs) as (_ & ->).
        rewrite SL, Nat.eqb_refl in Hm'; injection Hm' as <-; right; exists fx; split; [exact Hx|]; rewrite Hl; cbn; lia.
      + destruct (ReachOnce.unloading_step2 K_eq_dec Σ prog γ γ' x fx acc w z ℓ Hx Hl Hin Hs)
          as [(u & acc' & -> & _ & Hu)|[(mm & acc' & g & -> & Hg & ->)|(-> & ->)]].
        * destruct (ReachTight.undo_step_shape K_eq_dec Σ γ γ' x fx u acc' w z Hu) as (Hf & _).
          rewrite Hf, SL, Nat.eqb_refl in Hm'; injection Hm' as <-.
          right; exists fx; split; [exact Hx|]; rewrite Hl; cbn; lia.
        * assert (Hne : mm <> x).
          { apply (own_item_ne_irr γ x fx mm T Hx); rewrite Hl; left; reflexivity. }
          unfold Calculus.set_fiber, with_fibers, fupd in Hm'; cbn [Calculus.fibers] in Hm'.
          destruct (Nat.eqb_spec x mm); [congruence|].
          right; exists fx; split; [exact Hx|]; rewrite Hm' in Hx; injection Hx as ->; lia.
        * rewrite SL, Nat.eqb_refl in Hm'; injection Hm' as <-; cbn; left; lia.
    - destruct (fibers γ m) as [fm|] eqn:Hm.
      + right; exists fm; split; [reflexivity|].
        destruct (E1 m fm Hmx Hm) as [H|[H _]]; rewrite H in Hm'; injection Hm' as <-; cbn; lia.
      + left.
        destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl;
          [| |exfalso; rewrite (ReachOnce.no_new K_eq_dec Σ prog γ γ' x ℓ fx m Hin Hs Hx
                                 ltac:(intros ? ? ? E; rewrite Hl in E; discriminate) Hm) in Hm';
                       discriminate
             |exfalso; rewrite (ReachOnce.no_new K_eq_dec Σ prog γ γ' x ℓ fx m Hin Hs Hx
                                 ltac:(intros ? ? ? E; rewrite Hl in E; discriminate) Hm) in Hm';
                       discriminate].
        * exfalso; rewrite (ReachOnce.no_new K_eq_dec Σ prog γ γ' x ℓ fx m Hin Hs Hx
                             ltac:(intros ? ? ? E; rewrite Hl in E; discriminate) Hm) in Hm'; discriminate.
        * destruct (ReachOnce.loading_step K_eq_dec Σ prog γ γ' x fx P acc w ℓ Hx Hl Hin Hs)
            as [(_ & ->)|(_ & ->)].
          -- destruct (ReachSafe.load_fibers K_eq_dec Σ prog γ x fx P acc w m W Hmx) as [E|(_ & c & E)];
               rewrite E in Hm'; [congruence|injection Hm' as <-; cbn; lia].
          -- rewrite SL in Hm'; apply Nat.eqb_neq in Hmx; rewrite Hmx in Hm'; congruence.
  Qed.
End AccIrr.

Section Cost.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation Lifecycle := (@ReachOnce.Lifecycle C).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Variable Rb : nat.

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).
  Local Notation contrib := (contrib K_eq_dec Σ prog Kb rank).
  Local Notation mu := (mu K_eq_dec Σ prog Kb).
  Local Notation frank f := (rank (fcomp f)).

  (** ** Sums *)
  Fixpoint sm (g : nat -> nat) (l : list nat) : nat :=
    match l with [] => 0 | x :: l' => g x + sm g l' end.

  Lemma sm_le g g' l : (forall x, In x l -> g' x <= g x) -> sm g' l <= sm g l.
  Proof.
    induction l as [|x l IH]; intros H; cbn; [lia|].
    pose proof (H x (or_introl eq_refl)); pose proof (IH (fun y Hy => H y (or_intror Hy))); lia.
  Qed.

  Lemma sm_eq g g' l : (forall x, In x l -> g' x = g x) -> sm g' l = sm g l.
  Proof.
    induction l as [|x l IH]; intros H; cbn; [reflexivity|].
    rewrite (H x (or_introl eq_refl)), IH; [reflexivity|intros; apply H; right; auto].
  Qed.

  Lemma sm_lt g g' l x0 :
    (forall x, In x l -> g' x <= g x) -> In x0 l -> g' x0 < g x0 -> sm g' l < sm g l.
  Proof.
    induction l as [|x l IH]; intros H Hin Hlt; [destruct Hin|]; cbn.
    destruct Hin as [<-|Hin].
    - pose proof (sm_le g g' l (fun y Hy => H y (or_intror Hy))); lia.
    - pose proof (H x (or_introl eq_refl)); pose proof (IH (fun y Hy => H y (or_intror Hy)) Hin Hlt); lia.
  Qed.

  Lemma sm_plus g h l : sm (fun x => g x + h x) l = sm g l + sm h l.
  Proof. induction l as [|x l IH]; cbn; [reflexivity|]; rewrite IH; lia. Qed.

  Lemma sm_mul a g l : sm (fun x => a * g x) l = a * sm g l.
  Proof. induction l as [|x l IH]; cbn; [lia|]; rewrite IH; lia. Qed.

  Lemma sm_zero g l : (forall x, In x l -> g x = 0) -> sm g l = 0.
  Proof.
    induction l as [|x l IH]; intros H; cbn; [reflexivity|].
    rewrite (H x (or_introl eq_refl)), IH; [reflexivity|intros; apply H; right; auto].
  Qed.

  Lemma sm_app g l1 l2 : sm g (l1 ++ l2) = sm g l1 + sm g l2.
  Proof. induction l1 as [|x l1 IH]; cbn; lia. Qed.

  Lemma sm_single a s k : sm (fun m => if Nat.eqb m a then 1 else 0) (seq s k) <= 1.
  Proof.
    revert s; induction k as [|k IH]; intros s; cbn; [lia|].
    destruct (Nat.eqb_spec s a) as [->|Hne]; [|exact (IH (S s))].
    rewrite sm_zero; [lia|].
    intros m Hm; apply in_seq in Hm; destruct (Nat.eqb_spec m a); [lia|reflexivity].
  Qed.

  Lemma sm_ext g Y X : Y <= X -> (forall m, Y <= m -> g m = 0) -> sm g (seq 0 X) = sm g (seq 0 Y).
  Proof.
    intros HY Hg; replace X with (Y + (X - Y)) by lia.
    rewrite seq_app, sm_app, (sm_zero g (seq (0 + Y) _)); [lia|].
    intros m Hm; apply in_seq in Hm; apply Hg; lia.
  Qed.

  (** ** One fiber's measure is bounded by its undo list *)
  Lemma mu_le γ m f : mu γ m f <= 2 * length (acc_of (life f)) + 6 * Kb + 24.
  Proof.
    unfold Termination.mu, Termination.muU, Termination.dflag, Termination.Bm.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z]; cbn [Calculus.acc_of length Termination.Wt].
    - destruct (Calculus.disposed Σ f); lia.
    - destruct (Calculus.target Σ prog γ m); [lia|destruct (Calculus.disposed Σ f); lia].
    - destruct (target_is K_eq_dec Σ prog γ m w); [lia|].
      destruct (Calculus.target Σ prog γ m); [lia|destruct (Calculus.disposed Σ f); lia].
    - pose proof (Wt_le Σ γ acc).
      destruct (target_is K_eq_dec Σ prog γ m w); [lia|].
      destruct (Calculus.target Σ prog γ m); [lia|destruct (Calculus.disposed Σ f); lia].
    - pose proof (Wt_le Σ γ acc).
      destruct z, (Calculus.target Σ prog γ m); try destruct (Calculus.disposed Σ f); lia.
  Qed.

  (** ** Undo lists grow only while loading *)
  Lemma acc_step γ γ' x ℓ m f' :
    TInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ' m = Some f' ->
    length (acc_of (life f')) <= Kb \/
    exists f, fibers γ m = Some f /\ length (acc_of (life f')) <= length (acc_of (life f)).
  Proof. exact (acc_step_irr K_eq_dec Σ prog Kb HK (Reach.irr_of_rank Σ prog rank Hrank) γ γ' x ℓ m f'). Qed.

  (** ** Contributions at a step (from [Termination.phi_drop]) *)
  Lemma contrib_step γ γ' n ℓ fn :
    TInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
    (forall r m, r <= frank fn -> contrib γ' r m <= contrib γ r m /\
       (m <> n \/ r < frank fn -> contrib γ' r m = contrib γ r m)) /\
    contrib γ' (frank fn) n < contrib γ (frank fn) n.
  Proof.
    intros I Hin H Hn.
    pose proof (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof EF as (E1 & E2 & E3 & E5 & _).
    set (r0 := frank fn).
    split.
    - intros r m Hr; unfold Termination.contrib.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      + rewrite Hn.
        pose proof (mu_drop K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn I Hin H Hn) as Hd.
        destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        * destruct (E3 fn' eq_refl) as [Hc _]; rewrite Hc.
          destruct (Nat.eqb_spec (frank fn) r) as [Er|Er].
          -- split; [lia|]; intros [Cx|Cx]; [contradiction | subst r0; lia].
          -- split; [lia | intros; reflexivity].
        * destruct (Nat.eqb_spec (frank fn) r) as [Er|Er].
          -- split; [lia|]; intros [Cx|Cx]; [contradiction | subst r0; lia].
          -- split; [lia | intros; reflexivity].
      + destruct (fibers γ m) as [fm|] eqn:Hm.
        * destruct (Compare_dec.le_lt_dec (frank fm) r0) as [Hle|Hgt].
          -- destruct (mu_other K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn m fm I Hin H Hn Hmn Hm Hle) as [Hm' Hmu].
             rewrite Hm', Hmu; split; [lia | auto].
          -- destruct (E1 m fm Hmn Hm) as [Hm'|[Hm' _]]; rewrite Hm'; cbn [Calculus.comp];
               (destruct (Nat.eqb_spec (frank fm) r); [subst r0; lia | split; [lia | auto]]).
        * destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|split; [lia | auto]].
          destruct (E2 m fm' Hm Hm') as [_ HS].
          assert (frank fn < frank fm') by (apply Hrank; right; left; exact HS).
          destruct (Nat.eqb_spec (frank fm') r); [subst r0; lia | split; [lia | auto]].
    - unfold Termination.contrib; rewrite Hn; subst r0; rewrite Nat.eqb_refl.
      pose proof (mu_drop K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn I Hin H Hn) as Hd.
      destruct (fibers γ' n) as [fn'|] eqn:Hn'; [|exact Hd].
      destruct (E3 fn' eq_refl) as [Hc _]; rewrite Hc, Nat.eqb_refl; exact Hd.
  Qed.

  (** ** Inside fibers *)
  Variable γb : State.
  Variable Z : list nat.
  Variable A : nat.
  Hypothesis HA : Kb <= A.
  Hypothesis HZ : forall m f, In m Z -> fibers γb m = Some f -> length (acc_of (life f)) <= A.
  (** Only the components a fiber of [Z] may come to spawn ([SpawnStar])
      need rank at most [Rb]; nothing else in the table is bounded. *)
  Hypothesis HbZ : forall m f e, In m Z -> fibers γb m = Some f -> SpawnStar Σ prog (fcomp f) e -> rank e <= Rb.

  Definition inb (m : nat) : bool := existsb (Nat.eqb m) Z || Nat.leb (next γb) m.

  Lemma inb_spec m : inb m = true <-> In m Z \/ next γb <= m.
  Proof.
    unfold inb; rewrite orb_true_iff, existsb_exists, Nat.leb_le; split.
    - intros [(y & Hy & E)|H]; [left; apply Nat.eqb_eq in E; subst; exact Hy|right; exact H].
    - intros [H|H]; [left; exists m; rewrite Nat.eqb_refl; auto|right; exact H].
  Qed.

  Definition M : nat := 2 * A + 6 * Kb + 24.

  Definition ind (γ : State) (r m : nat) : nat :=
    if inb m then match fibers γ m with
                  | Some f => if Nat.eqb (frank f) r then 1 else 0
                  | None => 0 end
    else 0.

  Definition cnt (X : nat) (γ : State) (r : nat) : nat := sm (ind γ r) (seq 0 X).
  Definition PhiIn (X : nat) (γ : State) (r : nat) : nat :=
    sm (fun m => if inb m then contrib γ r m else 0) (seq 0 X).

  (** The invariant along the run: inside undo lists stay within [A]. *)
  Record Inv (γ : State) : Prop := {
    i_t : TInv γ;
    i_next : next γb <= next γ;
    i_acc : forall m f, fibers γ m = Some f -> inb m = true -> length (acc_of (life f)) <= A }.

  Lemma inv_init : TInv γb -> Inv γb.
  Proof.
    intros T; constructor; [exact T|lia|].
    intros m f Hm Hi; apply inb_spec in Hi as [Hz|Hn]; [exact (HZ m f Hz Hm)|].
    pose proof (wf_names _ _ _ _ (t_wf _ _ _ _ _ T) m f Hm); lia.
  Qed.

  Lemma inv_step γ γ' x ℓ : Inv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> Inv γ'.
  Proof.
    intros I Hin Hs; constructor.
    - exact (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ (i_t _ I) Hs).
    - pose proof (i_next _ I); pose proof (step_next K_eq_dec Σ prog γ γ' ℓ Hs); lia.
    - intros m f' Hm' Hi.
      destruct (acc_step γ γ' x ℓ m f' (i_t _ I) Hin Hs Hm') as [H|(f & Hm & H)]; [lia|].
      pose proof (i_acc _ I m f Hm Hi); lia.
  Qed.

  Lemma phi_le X γ r : Inv γ -> PhiIn X γ r <= M * cnt X γ r.
  Proof.
    intros I; unfold PhiIn, cnt; rewrite <- sm_mul; apply sm_le; intros m _.
    unfold ind, Termination.contrib; destruct (inb m) eqn:Hi; [|lia].
    destruct (fibers γ m) as [f|] eqn:Hm; [|lia].
    destruct (Nat.eqb (frank f) r); [|lia].
    pose proof (mu_le γ m f); pose proof (i_acc _ I m f Hm Hi); unfold M; lia.
  Qed.

  (** A step creates at most one fiber, of higher rank than the stepper. *)
  Lemma cnt_step X γ γ' x ℓ fx r :
    Inv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ x = Some fx ->
    cnt X γ' r <= cnt X γ r + (if frank fx <? r then 1 else 0).
  Proof.
    intros I Hin Hs Hx; pose proof (i_t _ I) as T.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hx) as (E1 & E2 & E3 & _).
    set (e := fun m => if Nat.eqb m (next γ) then (if frank fx <? r then 1 else 0) else 0).
    assert (Hm : forall m, ind γ' r m <= ind γ r m + e m).
    { intros m; unfold ind, e; destruct (inb m); [|lia].
      destruct (Nat.eq_dec m x) as [->|Hmx].
      - rewrite Hx; destruct (fibers γ' x) as [fx'|] eqn:Hx'; [|lia].
        destruct (E3 fx' eq_refl) as [Hc _]; rewrite Hc; lia.
      - destruct (fibers γ m) as [fm|] eqn:Hm.
        + destruct (E1 m fm Hmx Hm) as [H|[H _]]; rewrite H; cbn [Calculus.comp]; lia.
        + destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|lia].
          destruct (E2 m fm' Hm Hm') as [-> HS].
          assert (frank fx < frank fm') by (apply Hrank; right; left; exact HS).
          rewrite Nat.eqb_refl; destruct (Nat.eqb_spec (frank fm') r); [|lia].
          destruct (Nat.ltb_spec (frank fx) r); lia. }
    unfold cnt.
    assert (sm (ind γ' r) (seq 0 X) <= sm (fun m => ind γ r m + e m) (seq 0 X))
      by (apply sm_le; intros m _; apply Hm).
    rewrite sm_plus in H.
    assert (sm e (seq 0 X) <= if frank fx <? r then 1 else 0).
    { unfold e; destruct (frank fx <? r).
      - exact (sm_single (next γ) 0 X).
      - rewrite sm_zero; [lia|]; intros m _; destruct (Nat.eqb m (next γ)); reflexivity. }
    lia.
  Qed.

  Lemma phi_step X γ γ' x ℓ fx r :
    Inv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ x = Some fx ->
    inb x = true -> next γ' <= X ->
    (frank fx = r -> PhiIn X γ' r < PhiIn X γ r) /\
    (r < frank fx -> PhiIn X γ' r = PhiIn X γ r).
  Proof.
    intros I Hin Hs Hx Hix HX; pose proof (i_t _ I) as T.
    destruct (contrib_step γ γ' x ℓ fx T Hin Hs Hx) as [P1 P2].
    split.
    - intros <-; unfold PhiIn; apply (sm_lt _ _ _ x).
      + intros m _; destruct (inb m); [exact (proj1 (P1 _ m (le_n _)))|lia].
      + apply in_seq; pose proof (wf_names _ _ _ _ (t_wf _ _ _ _ _ T) x fx Hx).
        pose proof (step_next K_eq_dec Σ prog γ γ' ℓ Hs); lia.
      + rewrite Hix; exact P2.
    - intros Hr; unfold PhiIn; apply sm_eq; intros m _.
      destruct (inb m); [|reflexivity].
      exact (proj2 (P1 r m ltac:(lia)) (or_intror Hr)).
  Qed.

  (** ** Counting steps by rank *)
  Definition label_fiber (ℓ : @Label C) : option nat :=
    match ℓ with
    | LBegin n | LStep n | LDivert n | LLeave n | LUndo n | LRetireChild n | LUnloaded n | LRemove n => Some n
    | _ => None
    end.

  Lemma label_fiber_of ℓ x : In ℓ (lifecycle_labels x) -> label_fiber ℓ = Some x.
  Proof. intros H; cbn in H; repeat destruct H as [<-|H]; try reflexivity; contradiction. Qed.

  Definition lrank (γ : State) (ℓ : @Label C) : nat :=
    match label_fiber ℓ with
    | Some x => match fibers γ x with Some f => frank f | None => 0 end
    | None => 0
    end.

  (** Steps of rank [r], and of rank below [r]. *)
  Fixpoint at_r (γ : State) (r : nat) (ls : list (@Label C)) : nat :=
    match ls with
    | [] => 0
    | ℓ :: ls' => match step γ ℓ with
                  | Some γ' => (if Nat.eqb (lrank γ ℓ) r then 1 else 0) + at_r γ' r ls'
                  | None => 0 end
    end.

  Fixpoint below (γ : State) (r : nat) (ls : list (@Label C)) : nat :=
    match ls with
    | [] => 0
    | ℓ :: ls' => match step γ ℓ with
                  | Some γ' => (if lrank γ ℓ <? r then 1 else 0) + below γ' r ls'
                  | None => 0 end
    end.

  (** Every step of the run is taken by an inside fiber. *)
  Fixpoint InRun (γ : State) (ls : list (@Label C)) : Prop :=
    match ls with
    | [] => True
    | ℓ :: ls' => (forall x, In ℓ (lifecycle_labels x) -> inb x = true) /\
        match step γ ℓ with Some γ' => InRun γ' ls' | None => True end
    end.

  Lemma below_0 γ ls : below γ 0 ls = 0.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ; cbn; [reflexivity|].
    destruct (step γ ℓ); [rewrite IH; destruct (Nat.ltb_spec (lrank γ ℓ) 0); lia|reflexivity].
  Qed.

  Lemma below_S γ r ls : below γ (S r) ls = below γ r ls + at_r γ r ls.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ; cbn [below at_r]; [reflexivity|].
    destruct (step γ ℓ) as [γ'|]; [|reflexivity].
    rewrite IH; destruct (Nat.ltb_spec (lrank γ ℓ) (S r)), (Nat.ltb_spec (lrank γ ℓ) r),
      (Nat.eqb_spec (lrank γ ℓ) r); lia.
  Qed.

  (** A component is good when everything it may come to spawn has rank
      at most [Rb]; inside fibers stay good along the run ([rb_step]),
      so every step of the run has rank at most [Rb]. *)
  Definition Good (c : C) : Prop := forall e, SpawnStar Σ prog c e -> rank e <= Rb.

  Lemma ss_left c d e : SpawnIn Σ d (cbody c) -> SpawnStar Σ prog d e -> SpawnStar Σ prog c e.
  Proof.
    intros H1 H2; induction H2 as [d|d d' e' _ IH Hs].
    - exact (ss_step Σ prog c c d (ss_refl Σ prog c) H1).
    - exact (ss_step Σ prog c d' e' (IH H1) Hs).
  Qed.

  Definition RB (γ : State) : Prop := forall m f, inb m = true -> fibers γ m = Some f -> Good (fcomp f).

  Lemma rb_init : TInv γb -> RB γb.
  Proof.
    intros T m f Hi Hm e He; apply inb_spec in Hi as [Hz|Hn]; [exact (HbZ m f e Hz Hm He)|].
    pose proof (wf_names _ _ _ _ (t_wf _ _ _ _ _ T) m f Hm); lia.
  Qed.

  Lemma rb_step γ γ' x ℓ :
    Inv γ -> RB γ -> In ℓ (lifecycle_labels x) -> inb x = true -> step γ ℓ = Some γ' -> RB γ'.
  Proof.
    intros I R Hin Hx Hs.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hfx].
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx (i_t _ I) Hin Hs Hfx)
      as (E1 & E2 & E3 & _ & _).
    intros m f' Hm Hm'.
    destruct (Nat.eq_dec m x) as [->|Hmx].
    - destruct (E3 f' Hm') as [Hc _]; rewrite Hc; exact (R x fx Hx Hfx).
    - destruct (fibers γ m) as [fm|] eqn:Hfm.
      + destruct (E1 m fm Hmx Hfm) as [H|[H _]]; rewrite H in Hm'; injection Hm' as <-;
          exact (R m fm Hm Hfm).
      + destruct (E2 m f' Hfm Hm') as [_ Hsp].
        intros e He; apply (R x fx Hx Hfx); exact (ss_left _ _ _ Hsp He).
  Qed.

  Lemma length_below γ ls γ' :
    Inv γ -> RB γ -> Lifecycle ls -> InRun γ ls ->
    run_labels γ ls = Some γ' -> length ls = below γ (S Rb) ls.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ I R Hl Hir Hr;
      cbn [run_labels length below InRun] in Hr, Hir |- *; [reflexivity|].
    destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
    destruct Hir as [Hix Hir].
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    rewrite (IH γa (inv_step γ γa x ℓ I Hin Hs) (rb_step γ γa x ℓ I R Hin (Hix x Hin) Hs)
               (fun ℓ' H => Hl ℓ' (or_intror H)) Hir Hr).
    assert (lrank γ ℓ <= Rb).
    { unfold lrank; rewrite (label_fiber_of ℓ x Hin).
      destruct (fibers γ x) as [f|] eqn:Hf; [|lia].
      exact (R x f (Hix x Hin) Hf (fcomp f) (ss_refl Σ prog _)). }
    destruct (Nat.ltb_spec (lrank γ ℓ) (S Rb)); lia.
  Qed.

  Lemma run_next γ ls γ' : run_labels γ ls = Some γ' -> next γ <= next γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ Hr; cbn in Hr; [injection Hr as <-; lia|].
    destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
    pose proof (step_next K_eq_dec Σ prog γ γa ℓ Hs); pose proof (IH γa Hr); lia.
  Qed.

  (** The steps of rank [r], against the inside measure and count at [r]
      and the steps of lower rank. *)
  Lemma at_rank X r : forall ls γ γe,
    Inv γ -> Lifecycle ls -> InRun γ ls -> run_labels γ ls = Some γe -> next γe <= X ->
    at_r γ r ls <= PhiIn X γ r + below γ r ls * M * (cnt X γ r + below γ r ls).
  Proof.
    induction ls as [|ℓ ls IH]; intros γ γe I Hl Hir Hr HX; cbn [at_r below]; [lia|].
    cbn [run_labels] in Hr; destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
    cbn [InRun] in Hir; rewrite Hs in Hir; destruct Hir as [Hix Hir].
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    destruct (lstep_present K_eq_dec Σ prog γ γa x ℓ Hin Hs) as [fx Hx].
    assert (Hlr : lrank γ ℓ = frank fx) by (unfold lrank; rewrite (label_fiber_of ℓ x Hin), Hx; reflexivity).
    rewrite Hlr.
    pose proof (inv_step γ γa x ℓ I Hin Hs) as Ia.
    pose proof (run_next γa ls γe Hr) as Hna.
    pose proof (IH γa γe Ia (fun ℓ' H => Hl ℓ' (or_intror H)) Hir Hr HX) as IHa.
    pose proof (cnt_step X γ γa x ℓ fx r I Hin Hs Hx) as Hc.
    destruct (phi_step X γ γa x ℓ fx r I Hin Hs Hx (Hix x Hin) ltac:(lia)) as [Peq Pgt].
    pose proof (phi_le X γa r Ia) as Ple.
    set (S := at_r γa r ls) in *; set (L := below γa r ls) in *.
    set (P := PhiIn X γ r) in *; set (P' := PhiIn X γa r) in *.
    set (c := cnt X γ r) in *; set (c' := cnt X γa r) in *.
    revert Hc; destruct (Nat.eqb_spec (frank fx) r) as [Heq|Hne];
      destruct (Nat.ltb_spec (frank fx) r) as [Hlt|Hge]; intros Hc; try lia.
    - pose proof (Peq Heq).
      assert (L * M * (c' + L) <= L * M * (c + L)) by (apply Nat.mul_le_mono_l; lia).
      lia.
    - assert (c' <= c + 1) by lia.
      assert (E1 : L * M * (c' + L) <= L * M * (c + 1 + L)).
      { apply Nat.mul_le_mono_l; lia. }
      assert (E2 : M * c' <= M * (c + 1)) by (apply Nat.mul_le_mono_l; lia).
      assert (E3 : M * (c + 1) <= M * (c + (1 + L))) by (apply Nat.mul_le_mono_l; lia).
      replace ((1 + L) * M * (c + (1 + L))) with (M * (c + (1 + L)) + L * M * (c + 1 + L)) by nia.
      lia.
    - pose proof (Pgt ltac:(lia)).
      assert (L * M * (c' + L) <= L * M * (c + L)) by (apply Nat.mul_le_mono_l; lia).
      lia.
  Qed.

  (** ** The bound *)
  Fixpoint Lb (c : nat -> nat) (r : nat) : nat :=
    match r with
    | 0 => 0
    | S r' => Lb c r' + (M * c r' + Lb c r' * M * (c r' + Lb c r'))
    end.

  (** The inside fibers of rank [r] at the start. *)
  Definition c0 (r : nat) : nat := cnt (next γb) γb r.

  Theorem cost_bound ls γe :
    TInv γb -> Lifecycle ls -> InRun γb ls -> run_labels γb ls = Some γe -> length ls <= Lb c0 (S Rb).
  Proof.
    intros T Hl Hir Hr.
    pose proof (inv_init T) as I.
    set (X := next γe).
    assert (HX : next γb <= X) by exact (run_next γb ls γe Hr).
    assert (Hc : forall r, cnt X γb r = c0 r).
    { intros r; unfold c0, cnt; apply sm_ext; [exact HX|].
      intros m Hm; unfold ind; destruct (inb m); [|reflexivity].
      destruct (fibers γb m) as [f|] eqn:E; [|reflexivity].
      pose proof (wf_names _ _ _ _ (t_wf _ _ _ _ _ T) m f E); lia. }
    rewrite (length_below γb ls γe I (rb_init T) Hl Hir Hr).
    assert (G : forall r, below γb r ls <= Lb c0 r).
    { induction r as [|r IH]; cbn [Lb].
      - rewrite below_0; lia.
      - rewrite below_S.
        pose proof (at_rank X r ls γb γe I Hl Hir Hr (le_n _)) as Ha.
        pose proof (phi_le X γb r I) as Hp; rewrite Hc in Ha, Hp.
        set (L := below γb r ls) in *; set (B := Lb c0 r) in *.
        assert (L * M * (c0 r + L) <= B * M * (c0 r + B))
          by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_r; exact IH | lia]).
        lia. }
    exact (G (S Rb)).
  Qed.

  (** ** After one input: the reach pays *)

  Local Notation LRun := (LRun K_eq_dec Σ prog).

  Lemma lrun_snoc γ0 γ γ' ℓ : LRun γ0 γ -> is_lifecycle ℓ -> step γ ℓ = Some γ' -> LRun γ0 γ'.
  Proof.
    induction 1 as [γ|γ ℓ' γa γc Hl Hs' _ IH]; intros Hl' Hs.
    - exact (lr_cons K_eq_dec Σ prog γ ℓ γ' γ' Hl' Hs (lr_nil K_eq_dec Σ prog γ')).
    - exact (lr_cons K_eq_dec Σ prog γ ℓ' γa γ' Hl Hs' (IH Hl' Hs)).
  Qed.

  (** Names allocated during a run from [γb] are at least [next γb]. *)
  Lemma fresh_run γ γ' : LRun γ γ' -> TInv γ -> next γb <= next γ ->
    (forall m fm, fibers γ m = Some fm -> fibers γb m = None -> next γb <= m) ->
    forall m fm, fibers γ' m = Some fm -> fibers γb m = None -> next γb <= m.
  Proof.
    induction 1 as [γ|γ ℓ γa γc [n Hin] Hs _ IH]; intros T Hn F; [exact F|].
    apply IH.
    - exact (tinv_step K_eq_dec Σ prog Kb HK γ γa ℓ T Hs).
    - pose proof (step_next K_eq_dec Σ prog γ γa ℓ Hs); lia.
    - destruct (lstep_present K_eq_dec Σ prog γ γa n ℓ Hin Hs) as [fn Hfn].
      destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γa n ℓ fn T Hin Hs Hfn) as (_ & E2 & _).
      intros m fm Hm Hb.
      destruct (fibers γ m) as [fm0|] eqn:Hm0; [exact (F m fm0 Hm0 Hb)|].
      destruct (E2 m fm Hm0 Hm) as [-> _]; exact Hn.
  Qed.

  (** L3 with a number. One input at a settled state gives [γb]; let [Z]
      list (at least) the fibers of its reach at [γb], with undo lists
      within [A]. Every lifecycle run from [γb] has at most
      [Lb c0 (S Rb)] steps, where [c0 r] counts the fibers of [Z] of rank
      [r]: nothing outside the reach enters the bound. *)
  Theorem reach_L3_bound γ0 ℓ0 n0 ls γ :
    TInv γ0 -> settled Σ prog γ0 ->
    InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γb ->
    (forall m f, fibers γb m = Some f -> ConeN Σ prog γb (eq n0) m -> In m Z) ->
    Lifecycle ls -> run_labels γb ls = Some γ -> length ls <= Lb c0 (S Rb).
  Proof.
    intros T0 Hset Hi Hs Hcov Hl Hr.
    pose proof (tinv_step K_eq_dec Σ prog Kb HK γ0 γb ℓ0 T0 Hs) as T1.
    pose proof (input_out K_eq_dec Σ prog γ0 ℓ0 n0 γb (tinv_w K_eq_dec Σ prog Kb γ0 T0) Hset Hi Hs) as Hout.
    assert (G : forall l γa, LRun γb γa -> Lifecycle l -> run_labels γa l = Some γ -> InRun γa l).
    { induction l as [|ℓ ls' IH]; intros γa HL Hl' Hr'; cbn [InRun]; [exact I|].
      cbn [Calculus.run_labels] in Hr'; destruct (step γa ℓ) as [γc|] eqn:Hs'; [|discriminate].
      split.
      - intros x Hin.
        destruct (reach_run K_eq_dec Σ prog γb (eq n0) (tinv_w K_eq_dec Σ prog Kb γb T1) Hout γb γa HL
                    (rinv_init K_eq_dec Σ prog γb (eq n0) (tinv_w K_eq_dec Σ prog Kb γb T1))
                    (or_introl (irr_of_rank Σ prog rank Hrank))) as [R _].
        destruct (inb x) eqn:E; [reflexivity|exfalso].
        assert (Fresh : fibers γb x = None -> False).
        { intros Hn.
          destruct (lstep_present K_eq_dec Σ prog γa γc x ℓ Hin Hs') as [fx Hx].
          pose proof (fresh_run γb γa HL T1 (le_n _) (fun m fm H H' => ltac:(congruence)) x fx Hx Hn).
          assert (inb x = true) by (apply inb_spec; right; lia); congruence. }
        assert (NN : ~ ~ InZ Σ prog γb (eq n0) x).
        { intros Hz; rewrite (outside_stuck K_eq_dec Σ prog γb (eq n0) (tinv_w K_eq_dec Σ prog Kb γb T1) Hout γa x ℓ R Hz Hin) in Hs'.
          discriminate. }
        apply NN; intros [Hc|Hn]; [|exact (Fresh Hn)].
        destruct (fibers γb x) as [f|] eqn:Hf; [|exact (Fresh eq_refl)].
        assert (inb x = true) by (apply inb_spec; left; exact (Hcov x f Hf Hc)); congruence.
      - exact (IH γc (lrun_snoc γb γa γc ℓ HL (Hl' ℓ (or_introl eq_refl)) Hs')
                 (fun ℓ' H => Hl' ℓ' (or_intror H)) Hr'). }
    exact (cost_bound ls γ T1 Hl (G ls γb (lr_nil K_eq_dec Σ prog γb) Hl Hr) Hr).
  Qed.
End Cost.

