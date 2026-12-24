(** * Termination with failures scoped to their view (errors/DESIGN.md, section 1)

    [VClear] lets a failed fiber load again once its target has moved on,
    so the core measure, which counts a failed fiber as almost nothing, no
    longer decreases. The measure here is that of [TermWF.v] (a triple of
    level, program and count, ordered lexicographically, with programs
    ordered by the immediate subterm relation), changed in two places:

    - a failed Inactive fiber whose recorded view is no longer its target
      counts one more than an Inactive fiber with that target: the
      [VClear] step, then a load (level 2) or a removal (level 0);
    - an Unloading fiber with an error whose view is no longer its target
      counts its undo items, the final step, and the same.

    Everything else is [TermWF.muW], and its lemmas are reused as they are
    ([muW_drop], [muW_other]): a step of [n] lowers the measure at [n]
    ([vmuW_drop]), leaves fibers of rank at most that of [n] alone
    ([vmuW_other]), and so lowers the measure lexicographically by rank
    ([vphi_drop]); [VClear] lowers it at [n] and touches nothing else.

    Only the rank hypotheses are asked ([Hrank], [Hbnd]); component bodies
    need not be bounded. A load whose target turns is level 3 in
    [TermWF.muW], above anything a failed and stale fiber can count, so
    the extra step a turned load may take (ending failed and stale) is
    paid by the level, not by a bound on the program.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Progress Recovery Termination TermWF.
From CordisErr Require Import ViewFail.
Import ListNotations.

Section VTermination.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation View := (@View K).
  Local Notation M := (@M K Σ C).
  Local Notation ltM := (@ltM K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (Calculus.target Σ prog).
  Local Notation target_is := (target_is K_eq_dec Σ prog).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation frank f := (rank (fcomp f)).
  Local Notation TInvW := (TInvW K_eq_dec Σ prog).
  Local Notation muW := (muW K_eq_dec Σ prog).
  Local Notation Wt := (Wt Σ).
  Local Notation dflag := (dflag Σ).
  Local Notation VState := (@VState K Σ C).
  Local Notation vstep := (vstep K_eq_dec Σ prog).
  Local Notation vcore := (ViewFail.vcore Σ).
  Local Notation fview := (ViewFail.fview Σ).
  Local Notation lstep_effects_w := (lstep_effects_w K_eq_dec Σ prog rank Hrank).
  Local Notation target_stable := (target_stable_w K_eq_dec Σ prog rank Hrank).
  Local Notation own_item_ne := (own_item_ne_w K_eq_dec Σ prog rank Hrank).
  Local Notation target_is_stable := (target_is_stable K_eq_dec Σ prog).

  (** ** The measure *)

  (** A failed fiber whose view is no longer its target, with [c] still to
      do before it is an Inactive fiber with that target. *)
  Definition stale (γ : State) (n : nat) (f : Fiber) (c : nat) : M :=
    match target γ n with Some _ => (2, PDone, c) | None => (0, PDone, c + dflag f) end.

  Definition vmuW (γ : State) (F : nat -> option View) (n : nat) (f : Fiber) : M :=
    match life Σ f with
    | Inactive _ (Some _) =>
        match F n with
        | Some w => if target_is γ n w then (0, PDone, dflag f) else stale γ n f 1
        | None => (0, PDone, dflag f)
        end
    | Unloading _ acc w (Some _) =>
        if target_is γ n w then (0, PDone, Wt γ acc + 1 + dflag f) else stale γ n f (Wt γ acc + 2)
    | _ => muW γ n f
    end.

  Definition failedl (l : Life) : bool :=
    match l with Inactive _ (Some _) | Unloading _ _ _ (Some _) => true | _ => false end.

  Lemma vmuW_core (γ : State) F n f : failedl (life Σ f) = false -> vmuW γ F n f = muW γ n f.
  Proof. unfold vmuW; destruct (life Σ f) as [[e|]|P acc w|acc w|acc w [e|]]; cbn; congruence. Qed.

  (** The recorded views after a core step of [n]. *)
  Definition Fnext (ℓ : @Label C) (F : nat -> option View) (γ : State) : nat -> option View :=
    match ℓ with
    | LUnloaded n0 => vupd F n0 (unloading_view Σ γ n0)
    | _ => F
    end.

  Lemma Fnext_other ℓ F γ n m :
    In ℓ (lifecycle_labels n) -> m <> n -> Fnext ℓ F γ m = F m.
  Proof.
    intros Hin Hmn; cbn in Hin.
    repeat (destruct Hin as [<-|Hin]; [cbn; try reflexivity|]); [|destruct Hin].
    unfold vupd; destruct (Nat.eqb_spec m n); [contradiction | reflexivity].
  Qed.

  (** ** The measure of [n] drops at a lifecycle step of [n] *)
  Lemma vmuW_drop (γ γ' : State) (F : nat -> option View) (n : nat) ℓ (fn : Fiber) :
    TInvW γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers Σ γ n = Some fn ->
    forall fn', fibers Σ γ' n = Some fn' -> ltM (vmuW γ' (Fnext ℓ F γ) n fn') (vmuW γ F n fn).
  Proof.
    intros I Hin H Hn.
    pose proof (muW_drop K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn I Hin H Hn) as MD.
    pose proof (lstep_effects_w γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof EF as (_ & _ & E3 & _ & _).
    assert (Ht : forall fn', fibers Σ γ' n = Some fn' -> target γ' n = target γ n).
    { intros fn' Hn'; destruct (E3 fn' Hn') as [Hc Hd].
      exact (target_stable γ γ' n fn n fn fn' I EF Hn Hn Hn' Hc Hd (le_n _)). }
    assert (Hrl : forall γ1 (l : Life), fibers Σ (set_life Σ γ1 n fn l) n =
                    Some (mkFiber Σ (fcomp fn) (parent Σ fn) (disposed Σ fn) l))
      by (intros; rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    assert (Fin : forall γ1 (l : Life) fn',
              fibers Σ (set_life Σ γ1 n fn l) n = Some fn' ->
              fn' = mkFiber Σ (fcomp fn) (parent Σ fn) (disposed Σ fn) l)
      by (intros γ1 l fn' E; rewrite Hrl in E; injection E as <-; reflexivity).
    (* a step that neither starts nor ends failed: the core's measure *)
    Ltac core_fin fn Hl Fin MD :=
      let fn' := fresh "fn'" in let Hn' := fresh "Hn'" in
      intros fn' Hn';
      rewrite (vmuW_core _ _ _ fn) by (rewrite Hl; reflexivity);
      rewrite (vmuW_core _ _ _ fn') by (rewrite (Fin _ _ _ Hn'); reflexivity);
      exact (MD fn' Hn').
    assert (HdF : forall l : Life, dflag (mkFiber Σ (fcomp fn) (parent Σ fn) (disposed Σ fn) l) = dflag fn)
      by reflexivity.
    cbn in Hin.
    repeat (destruct Hin as [<-|Hin]; [cbn [step] in H; rewrite Hn in H|]);
      [| | | | | | | |destruct Hin]; cbn [Fnext].
    - (* LBegin *)
      destruct (life Σ fn) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target γ n) as [w|] eqn:Htg; [|discriminate]; injection H as <-.
      core_fin fn Hl Fin MD.
    - (* LStep *)
      destruct (life Σ fn) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n P w) eqn:Hms; [|discriminate]; injection H as <-.
      intros fn' Hn'; specialize (MD fn' Hn').
      (* what a step of the program leaves *)
      assert (Shape : forall γ1 (l : Life), set_life Σ γ1 n fn l = load_step K_eq_dec Σ prog γ n fn P acc w ->
                match l with
                | Active _ acc' w' => True
                | Unloading _ acc' w' (Some _) => w' = w
                | Loading _ P' acc' w' => True
                | _ => False
                end).
      { intros γ1 l E.
        assert (Hl1 : fibers Σ (load_step K_eq_dec Σ prog γ n fn P acc w) n =
                      Some (mkFiber Σ (fcomp fn) (parent Σ fn) (disposed Σ fn) l))
          by (rewrite <- E; apply Hrl).
        clear E.
        destruct P as [| |k a κ|k s P'|c P'].
        - cbn [load_step] in Hl1; rewrite Hrl in Hl1; injection Hl1 as <-; auto.
        - cbn [load_step] in Hl1; rewrite Hrl in Hl1; injection Hl1 as <-; auto.
        - rewrite (load_step_op K_eq_dec Σ prog γ n fn k a κ acc w) in Hl1.
          destruct (op_binding K_eq_dec Σ prog γ n fn k w) as [b|];
            [|rewrite Hrl in Hl1; injection Hl1 as <-; auto].
          destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|];
            rewrite Hrl in Hl1; injection Hl1 as <-; auto.
        - cbn [load_step] in Hl1.
          destruct (kmem K_eq_dec k (provs Σ (prog (fcomp fn))));
            [|rewrite Hrl in Hl1; injection Hl1 as <-; auto].
          destruct (binds Σ γ k); rewrite Hrl in Hl1; injection Hl1 as <-; auto.
        - cbn [load_step] in Hl1.
          destruct (conflict K_eq_dec Σ prog γ c); rewrite Hrl in Hl1; injection Hl1 as <-; auto. }
      assert (Ex : exists γ1 l, load_step K_eq_dec Σ prog γ n fn P acc w = set_life Σ γ1 n fn l).
      { destruct P as [| |k a κ|k s P'|c P'].
        - cbn [load_step]; do 2 eexists; reflexivity.
        - cbn [load_step]; do 2 eexists; reflexivity.
        - rewrite (load_step_op K_eq_dec Σ prog γ n fn k a κ acc w).
          destruct (op_binding K_eq_dec Σ prog γ n fn k w) as [b|]; [|do 2 eexists; reflexivity].
          destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|]; do 2 eexists; reflexivity.
        - cbn [load_step].
          destruct (kmem K_eq_dec k (provs Σ (prog (fcomp fn)))); [|do 2 eexists; reflexivity].
          destruct (binds Σ γ k); do 2 eexists; reflexivity.
        - cbn [load_step]; destruct (conflict K_eq_dec Σ prog γ c); do 2 eexists; reflexivity. }
      destruct Ex as (γ1 & l & El).
      pose proof (Shape γ1 l (eq_sym El)) as Sh.
      rewrite El in Hn', Ht, MD |- *.
      pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      rewrite (vmuW_core _ _ _ fn) by (rewrite Hl; reflexivity).
      destruct l as [z'|P' acc' w'|acc' w'|acc' w' [e|]]; try contradiction;
        try (rewrite vmuW_core by reflexivity; exact MD).
      (* failed *)
      subst w'; unfold vmuW, muW; cbn [life]; rewrite Hl.
      rewrite (target_is_stable γ _ n w Ht).
      destruct (target_is γ n w); [apply lt_lvl; lia|].
      unfold stale; rewrite Ht; destruct (target γ n); apply lt_lvl; lia.
    - (* LDivert *)
      destruct (life Σ fn) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is γ n w) eqn:Hti; [discriminate|]; injection H as <-.
      core_fin fn Hl Fin MD.
    - (* LLeave *)
      destruct (life Σ fn) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (target_is γ n w) eqn:Hti; [discriminate|]; injection H as <-.
      core_fin fn Hl Fin MD.
    - (* LUndo *)
      destruct (life Σ fn) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      destruct (undo_step_shape K_eq_dec Σ γ γ' n fn u acc w z H) as (γ1 & -> & E).
      destruct z as [e|]; [|core_fin fn Hl Fin MD].
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      assert (HW : Wt (set_life Σ γ1 n fn (Unloading Σ acc w (Some e))) acc = Wt γ acc).
      { apply Wt_ext; intros x Hx; apply childflag_relife; [exact E|].
        apply (own_item_ne γ n fn x I Hn); rewrite Hl; right; exact Hx. }
      assert (Hu : 1 <= wt Σ γ u) by (destruct u; cbn; lia).
      unfold vmuW; cbn [life]; rewrite Hl, HW, (target_is_stable γ _ n w Ht); cbn [Termination.Wt].
      unfold stale; rewrite Ht, ?HdF.
      destruct (target_is γ n w); [|destruct (target γ n)]; apply lt_cnt; lia.
    - (* LRetireChild *)
      destruct (life Σ fn) as [| | |[|[k p t g|k p|mm] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers Σ γ mm) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (disposed Σ g) eqn:Hdg; [discriminate|]; injection H as <-.
      assert (Hmn : mm <> n)
        by (apply (own_item_ne γ n fn mm I Hn); rewrite Hl; left; reflexivity).
      set (γ2 := set_fiber Σ γ mm (mkFiber Σ (fcomp g) (parent Σ g) true (life Σ g))) in *.
      assert (Hn0 : fibers Σ γ2 n = Some fn).
      { subst γ2; cbn; unfold fupd; destruct (Nat.eqb_spec n mm); [congruence | exact Hn]. }
      destruct z as [e|].
      2: { intros fn' Hn'; pose proof Hn' as Hn2; rewrite Hn0 in Hn2; injection Hn2 as <-.
           rewrite !(vmuW_core _ _ _ fn) by (rewrite Hl; reflexivity); exact (MD _ Hn'). }
      intros fn' Hn'; rewrite Hn0 in Hn'; injection Hn' as <-; specialize (Ht _ Hn0).
      assert (Hf : childflag Σ γ2 mm = 0)
        by (subst γ2; unfold childflag; cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity).
      assert (Hf0 : childflag Σ γ mm = 1) by (unfold childflag; rewrite Hg, Hdg; reflexivity).
      assert (Hm : Wt γ2 acc <= Wt γ acc).
      { apply Wt_mono; intros x _; subst γ2; unfold childflag; cbn; unfold fupd.
        destruct (Nat.eqb_spec x mm) as [->|_]; [rewrite Hg, Hdg; cbn; lia | apply Nat.le_refl]. }
      unfold vmuW; rewrite Hl, (target_is_stable γ γ2 n w Ht); cbn [Termination.Wt wt].
      fold γ2; rewrite Hf, Hf0; unfold stale; rewrite Ht.
      destruct (target_is γ n w); [|destruct (target γ n)]; apply lt_cnt; lia.
    - (* LUnloaded *)
      destruct (life Σ fn) as [| | |[|u acc] w z] eqn:Hl; try discriminate; injection H as <-.
      destruct z as [e|]; [|core_fin fn Hl Fin MD].
      intros fn' Hn'; pose proof (Fin _ _ _ Hn') as ->; specialize (Ht _ Hn').
      assert (HF : vupd F n (unloading_view Σ γ n) n = Some w)
        by (unfold vupd, unloading_view; rewrite Nat.eqb_refl, Hn, Hl; reflexivity).
      unfold vmuW; cbn [life]; rewrite Hl, HF, (target_is_stable γ _ n w Ht); cbn [Termination.Wt].
      unfold stale; rewrite Ht, ?HdF.
      destruct (target_is γ n w); [|destruct (target γ n)]; apply lt_cnt; lia.
    - (* LRemove *)
      destruct (life Σ fn) as [z| | |] eqn:Hl; try discriminate.
      destruct (disposed Σ fn) eqn:Hd; [|discriminate]; cbn in H.
      destruct (negb (has_child Σ γ n)); [|discriminate]; injection H as <-.
      intros fn'; cbn; unfold fupd; rewrite Nat.eqb_refl; discriminate.
  Qed.

  (** ** Fibers of rank at most that of [n], other than [n], keep their measure *)
  Lemma vmuW_other (γ γ' : State) F F' (n : nat) ℓ (fn : Fiber) (m : nat) (fm : Fiber) :
    TInvW γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers Σ γ n = Some fn ->
    m <> n -> fibers Σ γ m = Some fm -> frank fm <= frank fn -> F' m = F m ->
    fibers Σ γ' m = Some fm /\ vmuW γ' F' m fm = vmuW γ F m fm.
  Proof.
    intros I Hin H Hn Hmn Hm Hr HF.
    destruct (muW_other K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn m fm I Hin H Hn Hmn Hm Hr)
      as [Hm' Hmu].
    split; [exact Hm'|].
    pose proof (lstep_effects_w γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof (target_stable γ γ' n fn m fm fm I EF Hn Hm Hm' eq_refl eq_refl Hr) as Ht.
    unfold vmuW.
    destruct (life Σ fm) as [[e|]|P acc w|acc w|acc w [e|]] eqn:Hl; try exact Hmu.
    - rewrite HF; destruct (F m) as [w|]; [|reflexivity].
      rewrite (target_is_stable γ γ' m w Ht); unfold stale; rewrite Ht; reflexivity.
    - unfold muW in Hmu; rewrite Hl in Hmu; injection Hmu as HW.
      assert (HW' : Wt γ' acc = Wt γ acc) by lia.
      rewrite (target_is_stable γ γ' m w Ht), HW'; unfold stale; rewrite Ht; reflexivity.
  Qed.

  (** ** [VClear] *)
  Lemma vclear_shape (vs vs' : VState) n :
    vstep vs (VClear n) = Some vs' ->
    exists f e w, fibers Σ (vcore vs) n = Some f /\ life Σ f = Inactive Σ (Some e) /\
      fview vs n = Some w /\ target_is (vcore vs) n w = false /\
      vcore vs' = set_life Σ (vcore vs) n f (Inactive Σ None) /\ fview vs' = fview vs.
  Proof.
    cbn [ViewFail.vstep]; unfold clearable.
    destruct (fibers Σ (vcore vs) n) as [f|] eqn:Hn; [|discriminate].
    destruct (fview vs n) as [w|] eqn:Hw; [|discriminate].
    destruct (life Σ f) as [[e|]| | |] eqn:Hl; try discriminate.
    destruct (target_is (vcore vs) n w) eqn:Ht; [discriminate|]; cbn.
    rewrite Hn, Hl; intros [= <-]; exists f, e, w; cbn; auto 10.
  Qed.

  Lemma visible_relife (γ : State) n f (l : Life) k :
    fibers Σ γ n = Some f -> is_active Σ (life Σ f) = false -> is_active Σ l = false ->
    visible Σ (set_life Σ γ n f l) k = visible Σ γ k.
  Proof.
    intros Hn Ha Hl; unfold visible; cbn [set_life set_fiber with_fibers binds].
    destruct (binds Σ γ k) as [b|]; [|reflexivity].
    rewrite fibers_set_life; destruct (Nat.eqb_spec (owner Σ b) n) as [->|]; [|reflexivity].
    rewrite Hn; cbn; rewrite Hl, Ha; reflexivity.
  Qed.

  Lemma resolve_eq (γ γ' : State) ks :
    (forall k, visible Σ γ' k = visible Σ γ k) -> resolve Σ γ' ks = resolve Σ γ ks.
  Proof.
    intros H; induction ks as [|k ks IH]; cbn; [reflexivity|]; rewrite H, IH; reflexivity.
  Qed.

  Lemma target_relife (γ : State) n f (l : Life) m :
    fibers Σ γ n = Some f -> is_active Σ (life Σ f) = false -> is_active Σ l = false ->
    target (set_life Σ γ n f l) m = target γ m.
  Proof.
    intros Hn Ha Hl; unfold target; rewrite fibers_set_life.
    assert (R : forall ks, resolve Σ (set_life Σ γ n f l) ks = resolve Σ γ ks)
      by (intros ks; apply resolve_eq; intros k; apply visible_relife; auto).
    destruct (Nat.eqb_spec m n) as [->|]; [rewrite Hn; cbn [Calculus.comp disposed]|].
    - destruct (disposed Σ f); [reflexivity | apply R].
    - destruct (fibers Σ γ m) as [g|]; [destruct (disposed Σ g); [reflexivity | apply R] | reflexivity].
  Qed.

  Lemma vclear_other (vs vs' : VState) n m fm :
    vstep vs (VClear n) = Some vs' -> m <> n -> fibers Σ (vcore vs) m = Some fm ->
    fibers Σ (vcore vs') m = Some fm /\ vmuW (vcore vs') (fview vs') m fm = vmuW (vcore vs) (fview vs) m fm.
  Proof.
    intros H Hmn Hm.
    destruct (vclear_shape vs vs' n H) as (f & e & w & Hn & Hl & _ & _ & E & EF).
    rewrite E, EF.
    assert (Ha : is_active Σ (life Σ f) = false) by (rewrite Hl; reflexivity).
    assert (Ht : target (set_life Σ (vcore vs) n f (Inactive Σ None)) m = target (vcore vs) m)
      by exact (target_relife _ n f (Inactive Σ None) m Hn Ha eq_refl).
    assert (HW : forall acc, Wt (set_life Σ (vcore vs) n f (Inactive Σ None)) acc = Wt (vcore vs) acc).
    { intros acc; apply Wt_ext; intros x _; unfold childflag; rewrite fibers_set_life.
      destruct (Nat.eqb_spec x n) as [->|]; [rewrite Hn; reflexivity | reflexivity]. }
    split; [rewrite fibers_set_life; destruct (Nat.eqb_spec m n); [contradiction | exact Hm]|].
    unfold vmuW, muW, stale.
    destruct (life Σ fm) as [[e'|]|P acc w'|acc w'|acc w' [e'|]];
      try destruct (fview vs m) as [w0|];
      repeat rewrite (target_is_stable (vcore vs) _ m _ Ht);
      rewrite ?Ht, ?HW; reflexivity.
  Qed.

  Lemma vclear_drop (vs vs' : VState) n f :
    vstep vs (VClear n) = Some vs' -> fibers Σ (vcore vs) n = Some f ->
    exists f', fibers Σ (vcore vs') n = Some f' /\ fcomp f' = fcomp f /\
      ltM (vmuW (vcore vs') (fview vs') n f') (vmuW (vcore vs) (fview vs) n f).
  Proof.
    intros H Hn0.
    destruct (vclear_shape vs vs' n H) as (f1 & e & w & Hn & Hl & Hw & Hti & E & EF).
    rewrite Hn in Hn0; injection Hn0 as <-.
    rewrite E, EF; eexists; rewrite fibers_set_life, Nat.eqb_refl; split; [reflexivity|]; split;
      [reflexivity|].
    assert (Ha : is_active Σ (life Σ f1) = false) by (rewrite Hl; reflexivity).
    pose proof (target_relife _ n f1 (Inactive Σ None) n Hn Ha eq_refl) as Ht.
    unfold vmuW, muW, stale; cbn [life]; rewrite Hl, Hw, Hti, Ht.
    destruct (target (vcore vs) n); apply lt_cnt; unfold Termination.dflag; cbn [disposed]; lia.
  Qed.

  (** ** The measure of a state *)
  Definition vcontrib (vs : VState) (r m : nat) : list M :=
    match fibers Σ (vcore vs) m with
    | Some f => if Nat.eqb (frank f) r then [vmuW (vcore vs) (fview vs) m f] else []
    | None => []
    end.

  Definition vPhi (vs : VState) (r : nat) : list M := flat_map (vcontrib vs r) (names Σ (vcore vs)).

  Lemma vPhi_ext (vs : VState) r N :
    WF K_eq_dec Σ prog (vcore vs) -> next Σ (vcore vs) <= N ->
    vPhi vs r = flat_map (vcontrib vs r) (seq 0 N).
  Proof.
    intros W HN; unfold vPhi, names.
    replace N with (next Σ (vcore vs) + (N - next Σ (vcore vs))) by lia.
    rewrite seq_app, flat_map_app.
    rewrite (fm_nil (vcontrib vs r) (seq (0 + next Σ (vcore vs)) _)); [rewrite app_nil_r; reflexivity|].
    intros x Hx; apply in_seq in Hx; unfold vcontrib.
    destruct (fibers Σ (vcore vs) x) eqn:E; [|reflexivity].
    apply (wf_names K_eq_dec Σ prog _ W) in E; lia.
  Qed.

  Definition vlstep (vs' vs : VState) : Prop :=
    (exists n ℓ, In ℓ (lifecycle_labels n) /\ vstep vs (ViewFail.VCore ℓ) = Some vs') \/
    (exists n, vstep vs (VClear n) = Some vs').

  Lemma vstep_core_fview (vs vs' : VState) ℓ :
    vstep vs (ViewFail.VCore ℓ) = Some vs' ->
    step (vcore vs) ℓ = Some (vcore vs') /\ fview vs' = Fnext ℓ (fview vs) (vcore vs).
  Proof.
    intros H; split; [exact (vstep_core K_eq_dec Σ prog vs vs' _ H)|].
    rewrite (vstep_fview K_eq_dec Σ prog vs vs' _ H); destruct ℓ; reflexivity.
  Qed.

  Lemma vlstep_tinvw (vs vs' : VState) : TInvW (vcore vs) -> vlstep vs' vs -> TInvW (vcore vs').
  Proof.
    intros I [(n & ℓ & _ & Hv)|(n & Hv)];
      exact (tinvw_step K_eq_dec Σ prog _ _ _ I (vstep_core K_eq_dec Σ prog vs vs' _ Hv)).
  Qed.

  Local Notation ListDecM := (ListDec ltM).

  (** ** Every lifecycle step lowers the measure *)
  Theorem vphi_drop (vs vs' : VState) :
    TInvW (vcore vs) -> vlstep vs' vs -> lexG ListDecM Rb (vPhi vs') (vPhi vs).
  Proof.
    intros I Hs; pose proof (vlstep_tinvw vs vs' I Hs) as I'.
    pose proof (tw_wf _ _ _ _ I) as W; pose proof (tw_wf _ _ _ _ I') as W'.
    destruct Hs as [(n & ℓ & Hin & Hv)|(n & Hv)].
    - destruct (vstep_core_fview vs vs' ℓ Hv) as [H HF].
      set (γ := vcore vs) in *; set (γ' := vcore vs') in *; set (F := fview vs) in *.
      destruct (fibers Σ γ n) as [fn|] eqn:Hn.
      2: { rewrite (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin) in H; discriminate. }
      pose proof (lstep_effects_w γ γ' n ℓ fn I Hin H Hn) as EF.
      pose proof EF as (E1 & E2 & E3 & E5 & _).
      set (r0 := frank fn).
      assert (P1 : forall r, r <= r0 -> forall m, (m <> n \/ r < r0) -> vcontrib vs' r m = vcontrib vs r m).
      { intros r Hr m Hc; unfold vcontrib; fold γ γ' F.
        destruct (Nat.eq_dec m n) as [->|Hmn].
        - destruct Hc as [Hc|Hc]; [contradiction|].
          rewrite Hn.
          destruct (fibers Σ γ' n) as [fn'|] eqn:Hn'.
          + destruct (E3 fn' eq_refl) as [Hc' _]; rewrite Hc'.
            destruct (Nat.eqb_spec (frank fn) r); [subst r0; lia | reflexivity].
          + destruct (Nat.eqb_spec (frank fn) r); [subst r0; lia | reflexivity].
        - destruct (fibers Σ γ m) as [fm|] eqn:Hm.
          + destruct (Compare_dec.le_lt_dec (frank fm) r0) as [Hle|Hgt].
            * destruct (vmuW_other γ γ' F (fview vs') n ℓ fn m fm I Hin H Hn Hmn Hm Hle)
                as [Hm' Hmu]; [rewrite HF; exact (Fnext_other ℓ F γ n m Hin Hmn)|].
              rewrite Hm', Hmu; reflexivity.
            * destruct (E1 m fm Hmn Hm) as [Hm'|[Hm' _]]; rewrite Hm'; cbn [Calculus.comp];
                (destruct (Nat.eqb_spec (frank fm) r); [subst r0; lia | reflexivity]).
          + destruct (fibers Σ γ' m) as [fm'|] eqn:Hm'; [|reflexivity].
            destruct (E2 m fm' Hm Hm') as [_ HS].
            assert (frank fn < frank fm') by (apply Hrank; right; left; exact HS).
            destruct (Nat.eqb_spec (frank fm') r); [subst r0; lia | reflexivity]. }
      set (N := next Σ γ + next Σ γ').
      exists r0; split; [apply Hbnd|]; split.
      + intros i Hi.
        rewrite (vPhi_ext vs' i N W') by (subst N γ γ'; lia); rewrite (vPhi_ext vs i N W) by (subst N γ γ'; lia).
        apply fm_ext_in; intros m _; apply P1; [lia | right; exact Hi].
      + rewrite (vPhi_ext vs' r0 N W') by (subst N γ γ'; lia); rewrite (vPhi_ext vs r0 N W) by (subst N γ γ'; lia).
        apply (flat_map_ld _ _ _ _ n).
        * apply seq_NoDup.
        * apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ W n fn Hn); subst N γ'; lia.
        * intros m _ Hmn; apply P1; [lia | left; exact Hmn].
        * exists (vmuW γ F n fn); unfold vcontrib; fold γ γ' F; rewrite Hn; subst r0; rewrite Nat.eqb_refl.
          split; [reflexivity|].
          destruct (fibers Σ γ' n) as [fn'|] eqn:Hn'; [|left; reflexivity].
          right; exists (vmuW γ' (fview vs') n fn').
          destruct (E3 fn' eq_refl) as [Hc _]; rewrite Hc, Nat.eqb_refl.
          split; [rewrite HF; exact (vmuW_drop γ γ' F n ℓ fn I Hin H Hn fn' Hn') | reflexivity].
    - destruct (vclear_shape vs vs' n Hv) as (f & e & w & Hn & _ & _ & _ & E & _).
      destruct (vclear_drop vs vs' n f Hv Hn) as (f' & Hn' & Hc & Hd).
      set (r0 := frank f).
      assert (P1 : forall r m, (m <> n \/ r <> r0) -> vcontrib vs' r m = vcontrib vs r m).
      { intros r m Hx; unfold vcontrib.
        destruct (Nat.eq_dec m n) as [->|Hmn].
        - rewrite Hn, Hn', Hc.
          destruct (Nat.eqb_spec (frank f) r); [|reflexivity].
          destruct Hx as [Hx|Hx]; [congruence | subst r0; congruence].
        - destruct (fibers Σ (vcore vs) m) as [fm|] eqn:Hm.
          + destruct (vclear_other vs vs' n m fm Hv Hmn Hm) as [Hm' Hmu].
            rewrite Hm', Hmu; reflexivity.
          + rewrite E, fibers_set_life; destruct (Nat.eqb_spec m n); [contradiction|].
            rewrite Hm; reflexivity. }
      set (N := next Σ (vcore vs) + next Σ (vcore vs')).
      exists r0; split; [apply Hbnd|]; split.
      + intros i Hi.
        rewrite (vPhi_ext vs' i N W') by lia; rewrite (vPhi_ext vs i N W) by lia.
        apply fm_ext_in; intros m _; apply P1; right; lia.
      + rewrite (vPhi_ext vs' r0 N W') by lia; rewrite (vPhi_ext vs r0 N W) by lia.
        apply (flat_map_ld _ _ _ _ n).
        * apply seq_NoDup.
        * apply in_seq; pose proof (wf_names K_eq_dec Σ prog _ W n f Hn); lia.
        * intros m _ Hmn; apply P1; left; exact Hmn.
        * exists (vmuW (vcore vs) (fview vs) n f); unfold vcontrib; rewrite Hn; subst r0; rewrite Nat.eqb_refl.
          split; [reflexivity|]; right; exists (vmuW (vcore vs') (fview vs') n f').
          rewrite Hn', Hc, Nat.eqb_refl; split; [exact Hd | reflexivity].
  Qed.

  (** ** Termination *)
  Definition vLStepRel (vs' vs : VState) : Prop := TInvW (vcore vs) /\ vlstep vs' vs.

  Theorem vtermination (vs : VState) : TInvW (vcore vs) -> Acc vLStepRel vs.
  Proof.
    assert (G : forall v, Acc (lexG ListDecM Rb) v ->
                forall vs, TInvW (vcore vs) -> (forall r, vPhi vs r = v r) -> Acc vLStepRel vs).
    { intros v Hacc; induction Hacc as [v _ IH]; intros vs0 I E.
      constructor; intros vs1 [I0 Hs].
      pose proof (vphi_drop vs0 vs1 I0 Hs) as (r & Hr & Heq & Hlt).
      apply (IH (vPhi vs1)); [| exact (vlstep_tinvw vs0 vs1 I0 Hs) | intros; reflexivity].
      exists r; split; [exact Hr|]; split.
      - intros i Hi; rewrite <- E; apply Heq; exact Hi.
      - rewrite <- E; exact Hlt. }
    intros I; exact (G (vPhi vs) (lexG_wf _ (listdec_wf _ ltM_wf) Rb _) vs I (fun _ => eq_refl)).
  Qed.

  (** From the initial state, after any execution. *)
  Corollary vtermination_reachable (vs : VState) ls :
    vrun_labels K_eq_dec Σ prog (vinit Σ) ls = Some vs -> Acc vLStepRel vs.
  Proof.
    intros H; apply vtermination.
    exact (tinvw_reachable K_eq_dec Σ prog _ _ (vrun_core K_eq_dec Σ prog _ _ ls H)).
  Qed.
End VTermination.
