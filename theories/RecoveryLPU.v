(** * Recovery exactness through causal consistency (docs/research/reversibility.md topic 1, step 4)

    [Reversible.v] states causal consistency for a labelled transition
    system with independence ([rews_cofinal]) and instantiates it on one
    service store ([Stores]: a store, one undo stack per thread, forward
    steps [Fw] and backward steps [Bw]). This file projects the calculus
    onto that instance and proves recovery exactness in a second form, as
    causal consistency: the real state is ≃ the end of the trace with [n]'s
    steps erased. This is not a second proof of
    [Recovery.recovery_from_init], whose conclusion is about the shadow
    store; the link to that store, [shadows_agree], itself uses
    [Recovery.recovery_from_init].

    - Erasure ([erase_rews], [erase_cofinal]). In a run of the store LTS
      that starts and ends with thread [n]'s stack empty, every forward
      step of [n] is cancelled by a backward step of [n]; when every
      foreign step that meets a pending item of [n] is revert-independent
      of it ([condw]), the trace rewrites, by swaps and cancellations, to
      the trace with all of [n]'s steps removed ([erase]). The proof takes
      the first backward step of [n], its matching forward step (the last
      one before it), and bubbles the backward step left with
      [Reversible.bubble] ([omission_lpu]'s argument); the condition is
      stated on stacks of (operation, token) pairs, which depend on the
      labels alone ([sym]), so it carries over to the rewritten trace.
    - Projection ([Track], [Track_step]). Fix a key [k]. Along an execution
      of the calculus, the current binding at [k] gets a trace of the store
      LTS: it starts empty when the binding is created ([EvCreate]), gains
      [Fw m a t] when fiber [m] performs [a] on it under token [t] and the
      operation runs, and [Bw m] when [m] undoes an item on it ([EvInv]);
      nothing else touches it ([event] already sorts the steps). The
      invariant: the trace runs from the initial state of the provision
      and ends exactly at the binding's state, each thread's stack is,
      item by item, the operation items that fiber's accumulator holds on
      this binding (same token, same inverse), and the operation of each
      item is one the fiber's component may perform at [k]. The
      revert-independence the erasure needs is collected at the same time
      from [Hind]: a foreign step on the binding meets a pending item of
      [n] only while both fibers are present, so [CoPair] holds there
      ([copair_wf]), and tokens differ ([TokDistinct], or the fresh token
      of a new operation).
    - [recovery_lpu]. From the initial state, whenever [n] is not
      installed, every binding's state is ≃ the end of its trace with
      [n]'s steps erased: the causally equivalent trace in which [n] never
      ran. Hypotheses: those of [Recovery.recovery_from_init] ([Hwb],
      [Hind]), nothing more; in particular [Hwb] only for the operations
      some component body performs ([OpUsed]). The erasure of the store
      LTS asks every operation to be well behaved; every operation on a
      trace is one a body performs ([event_used], [trun_ok]), so the
      erasure is applied in the service restricted to those operations
      ([subΣ], [erase_cofinal_P]).
    - [shadows_agree]: the shadow store of [Recovery.v] and the erased
      trace agree up to ≃. Its proof calls [Recovery.recovery_from_init];
      no proof here reaches that theorem's conclusion without it.

    How it relates to [Recovery.R_step]. The invariant [R] of [Recovery.v]
    says that applying [n]'s pending inverses (last in, first out) to the
    real state gives the shadow state; [ShiftOK] and [CommOK] move a
    pending inverse past a foreign operation or a foreign undo. Here those
    two moves are the two cases of the Square Property ([store_square]:
    [sind] for a foreign [Fw], for a foreign [Bw]), and applying a pending
    inverse is a cancellation by the Loop Lemma ([store_loop]). The
    difference: [R] is maintained step by step, so the shadow of
    [Recovery.v] reuses the inverses the real run produced, while the
    erased trace recomputes them on its own states; the rewriting is done
    once, on the whole trace, and [R]'s "pending inverses applied" is the
    part of the trace not yet rewritten. The two shadows agree up to ≃
    ([shadows_agree]); [recovery_lpu] does not need that, but
    [shadows_agree] is proved from [Recovery.recovery_from_init], not
    independently of it. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Reversible Calculus Preservation Ordering Recovery.
Import ListNotations.

(** ** Erasure in the store LTS *)
Section Erase.
  Context {Σ : Service}.
  Local Notation S := (St Σ).
  Local Notation Lab := (@Lab Σ).
  Local Notation Item := (@Item Σ).
  Local Notation Cfg := (@Reversible.Cfg Σ).
  Local Notation str := (@str Σ).
  Local Notation sexec := (exec str).
  Local Notation Bw i := (@Bw Σ i).

  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.

  (** Stacks of (operation, token) pairs: what the labels alone determine. *)
  Definition OT : Type := (Op Σ * Tok)%type.

  Definition tupd (ss : nat -> list OT) (i : nat) (l : list OT) : nat -> list OT :=
    fun j => if Nat.eqb j i then l else ss j.

  Definition sstep (x : Lab) (ss : nat -> list OT) : nat -> list OT :=
    match x with
    | Fw i a t => tupd ss i ((a, t) :: ss i)
    | Reversible.Bw i => tupd ss i (tl (ss i))
    end.

  Fixpoint sym (ss : nat -> list OT) (τ : list Lab) : nat -> list OT :=
    match τ with [] => ss | x :: τ' => sym (sstep x ss) τ' end.

  Definition ot (it : Item) : OT := let '(a, t, _) := it in (a, t).
  Definition ots (c : Cfg) : nat -> list OT := fun j => map ot (snd c j).

  Definition Ext (ss ss' : nat -> list OT) : Prop := forall j, ss j = ss' j.

  Lemma sstep_ext x ss ss' : Ext ss ss' -> Ext (sstep x ss) (sstep x ss').
  Proof. intros E j; destruct x as [i a t|i]; cbn; unfold tupd; rewrite !E; reflexivity. Qed.

  Lemma sym_ext τ : forall ss ss', Ext ss ss' -> Ext (sym ss τ) (sym ss' τ).
  Proof. induction τ as [|x τ IH]; intros ss ss' E; cbn; [exact E | apply IH, sstep_ext, E]. Qed.

  Lemma sym_app ss p q : sym ss (p ++ q) = sym (sym ss p) q.
  Proof. revert ss; induction p as [|x p IH]; intros ss; cbn; [reflexivity | apply IH]. Qed.

  Lemma str_ots x c d : str x c = Some d -> Ext (ots d) (sstep x (ots c)).
  Proof.
    destruct c as [s st]; intros H j; destruct x as [i a t|i]; cbn in H.
    - destruct (run a t s) as [[[s' g] o]|]; [|discriminate]; injection H as <-.
      unfold ots; cbn; unfold tupd, Reversible.supd; destruct (Nat.eqb j i) eqn:E; [|reflexivity].
      apply Nat.eqb_eq in E; subst; reflexivity.
    - destruct (st i) as [|[[a0 t0] g0] r] eqn:Ei; [discriminate|]; injection H as <-.
      unfold ots; cbn; unfold tupd, Reversible.supd; destruct (Nat.eqb j i) eqn:E; [|reflexivity].
      apply Nat.eqb_eq in E; subst; rewrite Ei; reflexivity.
  Qed.

  Lemma sexec_ots τ : forall c d, sexec c τ = Some d -> Ext (ots d) (sym (ots c) τ).
  Proof.
    induction τ as [|x τ IH]; intros c d H; cbn in H |- *; [injection H as <-; intros j; reflexivity|].
    destruct (str x c) as [c1|] eqn:E; [|discriminate].
    intros j; rewrite (IH c1 d H j); apply sym_ext, str_ots, E.
  Qed.

  Lemma sexec_good c τ d : SGood c -> sexec c τ = Some d -> SGood d.
  Proof. exact (exec_good str SGood (sgood_tr Hwb) c τ d). Qed.

  Variable n : nat.

  (** A step of thread [n] is erased; a foreign step must not disturb any
      pending item of [n]. *)
  Definition isn (x : Lab) : bool := Nat.eqb (thread x) n.
  Definition NoN (σ : list Lab) : Prop := forall x, In x σ -> thread x <> n.
  Definition erase (τ : list Lab) : list Lab := filter (fun x => negb (isn x)) τ.

  Definition loc (ss : nat -> list OT) (x : Lab) : Prop :=
    thread x <> n ->
    forall a ta, In (a, ta) (ss n) ->
    match x with
    | Fw j b tb => RevertIndep (Σ := Σ) a ta b tb
    | Reversible.Bw j => forall b tb, hd_error (ss j) = Some (b, tb) -> RevertIndep (Σ := Σ) a ta b tb
    end.

  Fixpoint condw (ss : nat -> list OT) (τ : list Lab) : Prop :=
    match τ with [] => True | x :: τ' => loc ss x /\ condw (sstep x ss) τ' end.

  Lemma loc_ext ss ss' x : Ext ss ss' -> loc ss x -> loc ss' x.
  Proof.
    intros E H Hx a ta Hin; rewrite <- E in Hin; specialize (H Hx a ta Hin).
    destruct x as [j b tb|j]; [exact H|]; intros b tb Ht; apply H; rewrite E; exact Ht.
  Qed.

  Lemma condw_ext τ : forall ss ss', Ext ss ss' -> condw ss τ -> condw ss' τ.
  Proof.
    induction τ as [|x τ IH]; intros ss ss' E H; cbn in H |- *; [exact I|].
    destruct H as [H1 H2]; split; [exact (loc_ext ss ss' x E H1)|].
    exact (IH _ _ (sstep_ext x ss ss' E) H2).
  Qed.

  Lemma condw_app ss p q : condw ss (p ++ q) <-> condw ss p /\ condw (sym ss p) q.
  Proof.
    revert ss; induction p as [|x p IH]; intros ss; cbn; [tauto|].
    rewrite IH; tauto.
  Qed.

  (** Two stack families that agree off [n], with fewer items at [n]. *)
  Definition Below (ss' ss : nat -> list OT) : Prop :=
    (forall j, j <> n -> ss' j = ss j) /\ incl (ss' n) (ss n).

  Lemma sstep_below x ss' ss : thread x <> n -> Below ss' ss -> Below (sstep x ss') (sstep x ss).
  Proof.
    intros Hx [E I]; split.
    - intros j Hj; destruct x as [i a t|i]; cbn in Hx |- *; unfold tupd;
        destruct (Nat.eqb j i) eqn:Eji; try (apply E, Hj);
        apply Nat.eqb_eq in Eji; subst; rewrite (E i Hj); reflexivity.
    - destruct x as [i a t|i]; cbn in Hx |- *; unfold tupd;
        destruct (Nat.eqb_spec n i); [congruence | exact I | congruence | exact I].
  Qed.

  Lemma condw_below σ : NoN σ -> forall ss' ss, Below ss' ss -> condw ss σ -> condw ss' σ.
  Proof.
    induction σ as [|x σ IH]; intros Hσ ss' ss B H; cbn in H |- *; [exact I|].
    destruct H as [H1 H2]; pose proof (Hσ x (or_introl eq_refl)) as Hx.
    split.
    - intros _ a ta Hin; specialize (H1 Hx a ta (proj2 B _ Hin)).
      destruct x as [j b tb|j]; [exact H1|].
      intros b tb Ht; apply H1; cbn in Hx; rewrite <- (proj1 B j Hx); exact Ht.
    - apply (IH (fun y Hy => Hσ y (or_intror Hy)) _ (sstep x ss)); [|exact H2].
      exact (sstep_below x ss' ss Hx B).
  Qed.

  Lemma sym_below σ : NoN σ -> forall ss' ss, Below ss' ss -> Below (sym ss' σ) (sym ss σ).
  Proof.
    induction σ as [|x σ IH]; intros Hσ ss' ss B; cbn; [exact B|].
    apply (IH (fun y Hy => Hσ y (or_intror Hy))).
    exact (sstep_below x ss' ss (Hσ x (or_introl eq_refl)) B).
  Qed.

  Lemma sym_non_n σ : NoN σ -> forall ss, sym ss σ n = ss n.
  Proof.
    induction σ as [|x σ IH]; intros Hσ ss; cbn; [reflexivity|].
    rewrite (IH (fun y Hy => Hσ y (or_intror Hy))).
    pose proof (Hσ x (or_introl eq_refl)) as Hx.
    destruct x as [i a t|i]; cbn in Hx |- *; unfold tupd;
      destruct (Nat.eqb_spec n i); [congruence | reflexivity | congruence | reflexivity].
  Qed.

  (** ** Splitting a trace *)
  Definition isBwn (x : Lab) : bool :=
    match x with Reversible.Bw i => Nat.eqb i n | _ => false end.

  Lemma split_first_bw τ : existsb isBwn τ = true ->
    exists u q, τ = u ++ Bw n :: q /\ existsb isBwn u = false.
  Proof.
    induction τ as [|x τ IH]; cbn; [discriminate|].
    destruct (isBwn x) eqn:Ex; cbn.
    - intros _; exists [], τ; split; [|reflexivity].
      destruct x as [i a t|i]; cbn in Ex; [discriminate|].
      apply Nat.eqb_eq in Ex; subst; reflexivity.
    - intros H; destruct (IH H) as (u & q & -> & Hu).
      exists (x :: u), q; split; [reflexivity|]; cbn; rewrite Ex, Hu; reflexivity.
  Qed.

  Lemma noN_of τ : existsb isn τ = false -> NoN τ.
  Proof.
    intros H x Hin E; apply (proj2 (not_true_iff_false _) H), existsb_exists.
    exists x; split; [exact Hin|]; unfold isn; rewrite E; apply Nat.eqb_refl.
  Qed.

  Lemma split_last_n τ : existsb isn τ = true ->
    exists p y σ, τ = p ++ y :: σ /\ thread y = n /\ NoN σ.
  Proof.
    induction τ as [|x τ IH]; cbn; [discriminate|].
    destruct (existsb isn τ) eqn:Eτ.
    - intros _; destruct (IH eq_refl) as (p & y & σ & -> & Hy & Hσ).
      exists (x :: p), y, σ; split; [reflexivity|]; split; assumption.
    - rewrite orb_false_r; intros Hx; exists [], x, τ; split; [reflexivity|].
      split; [apply Nat.eqb_eq, Hx | exact (noN_of τ Eτ)].
  Qed.

  Lemma isBwn_false_in u y : existsb isBwn u = false -> In y u -> isBwn y = false.
  Proof.
    intros H Hin; destruct (isBwn y) eqn:E; [|reflexivity].
    exfalso; apply (proj2 (not_true_iff_false _) H), existsb_exists; eauto.
  Qed.

  Lemma erase_noN σ : NoN σ -> erase σ = σ.
  Proof.
    induction σ as [|x σ IH]; intros H; cbn; [reflexivity|].
    unfold isn; destruct (Nat.eqb_spec (thread x) n) as [E|_]; [exfalso; exact (H x (or_introl eq_refl) E)|].
    cbn; f_equal; apply IH; intros y Hy; apply H; right; exact Hy.
  Qed.

  Lemma erase_app p q : erase (p ++ q) = erase p ++ erase q.
  Proof. unfold erase; apply filter_app. Qed.

  Lemma erase_pair a ta σ : erase (Fw n a ta :: σ ++ [Bw n]) = erase σ.
  Proof.
    unfold erase; cbn [filter]; unfold isn at 1; cbn [thread]; rewrite Nat.eqb_refl; cbn [negb].
    rewrite filter_app; cbn [filter]; unfold isn at 2; cbn [thread]; rewrite Nat.eqb_refl; cbn [negb].
    apply app_nil_r.
  Qed.

  (** ** Rewrites under a prefix *)
  Lemma rews_app_l c p c0 τ1 τ2 : sexec c p = Some c0 ->
    Rews str sind sinv c0 τ1 τ2 -> Rews str sind sinv c (p ++ τ1) (p ++ τ2).
  Proof.
    intros Hp; induction 1 as [τ|τ1 τ2 τ3 R _ IH]; [constructor|].
    econstructor; [|exact IH].
    destruct R as [p0 q0 x y c1 Hp0 Hi|p0 q0 x y Hi]; rewrite !app_assoc.
    - apply (rew_swap str sind sinv c (p ++ p0) q0 x y c1); [|exact Hi].
      rewrite exec_app, Hp; exact Hp0.
    - exact (rew_cancel str sind sinv c (p ++ p0) q0 x y Hi).
  Qed.

  Lemma forall2_nil_l (l : list Item) : Forall2 ItemRel [] l -> l = [].
  Proof. intros H; inversion H; reflexivity. Qed.

  (** ** The erasure theorem *)
  Lemma erase_rews N : forall c τ d, length τ <= N -> SGood c -> snd c n = [] ->
    sexec c τ = Some d -> snd d n = [] -> condw (ots c) τ ->
    Rews str sind sinv c τ (erase τ).
  Proof.
    induction N as [|N IHN]; intros c τ d Hlen G Hc0 Hrun Hd0 Hcw.
    { destruct τ; [constructor | cbn in Hlen; lia]. }
    destruct (existsb isBwn τ) eqn:Eb.
    - destruct (split_first_bw τ Eb) as (u & q & -> & Hu).
      (* [u] holds a step of [n]: otherwise [n]'s stack is empty at [Bw n] *)
      destruct (existsb isn u) eqn:Eu.
      2: { exfalso; rewrite exec_app in Hrun.
           destruct (sexec c u) as [cu|] eqn:Ecu; [|discriminate].
           pose proof (sexec_stack_other c u cu n (noN_of u Eu) Ecu) as E.
           destruct cu as [s st]; cbn in E, Hrun; rewrite E, Hc0 in Hrun; discriminate. }
      destruct (split_last_n u Eu) as (p & y & σ & -> & Hy & Hσ).
      assert (Hyb : isBwn y = false) by (apply (isBwn_false_in _ y Hu), in_or_app; right; left; reflexivity).
      destruct y as [i a ta|i]; cbn in Hy, Hyb; [subst i | apply Nat.eqb_neq in Hyb; contradiction].
      (* τ = p ++ Fw n a ta :: σ ++ Bw n :: q *)
      assert (Eτ : (p ++ Fw n a ta :: σ) ++ Bw n :: q = p ++ (Fw n a ta :: σ ++ [Bw n]) ++ q)
        by (rewrite <- !app_assoc; cbn [app]; rewrite <- !app_assoc; reflexivity).
      rewrite Eτ in Hrun, Hcw |- *.
      rewrite exec_app in Hrun; destruct (sexec c p) as [c0|] eqn:Ec0; [|discriminate].
      destruct (exec_prefix _ _ _ _ Hrun) as (dm & Hdm).
      destruct c0 as [s st].
      assert (G0 : SGood (s, st)) by exact (sexec_good c p _ G Ec0).
      cbn [exec] in Hdm; unfold str at 1 in Hdm.
      destruct (run a ta s) as [[[s1 g] o]|] eqn:Ea; [|discriminate].
      set (c1 := (s1, Reversible.supd st n ((a, ta, g) :: st n))) in *.
      apply condw_app in Hcw as [Hcp Hcw].
      apply condw_app in Hcw as [Hcm Hcq].
      (* the foreign steps between [Fw n a ta] and [Bw n] meet [(a, ta)] independently *)
      assert (F : Foreign n a ta c1 σ).
      { intros p' x q' c0' Eσ Ep'.
        assert (Hxn : thread x <> n) by (apply Hσ; rewrite Eσ; apply in_or_app; right; left; reflexivity).
        split; [exact Hxn|].
        cbn [condw] in Hcm; destruct Hcm as [_ Hcm].
        rewrite Eσ, <- app_assoc in Hcm; apply condw_app in Hcm as [_ Hcm].
        cbn [condw app] in Hcm; destruct Hcm as [Hl _].
        assert (Eo : Ext (ots c0') (sym (sstep (Fw n a ta) (sym (ots c) p)) p')).
        { intros j; rewrite (sexec_ots p' c1 c0' Ep' j); apply sym_ext.
          intros j'; rewrite (str_ots (Fw n a ta) (s, st) c1 (ltac:(cbn; rewrite Ea; reflexivity)) j').
          apply sstep_ext; intros j''; exact (sexec_ots p c (s, st) Ec0 j''). }
        assert (Hin : In (a, ta) (ots c0' n)).
        { unfold ots; rewrite (sexec_stack_other c1 p' c0' n
                                 (fun z Hz => Hσ z (ltac:(rewrite Eσ; apply in_or_app; left; exact Hz))) Ep').
          cbn; rewrite supd_same; left; reflexivity. }
        rewrite Eo in Hin; specialize (Hl Hxn a ta Hin).
        destruct x as [j b tb|j]; [exact Hl|].
        intros b tb h Ht; apply Hl; rewrite <- Eo; unfold ots, top in *.
        destruct (snd c0' j) as [|it r]; cbn in Ht |- *; [discriminate|].
        injection Ht as ->; reflexivity. }
      assert (Bub : Rews str sind sinv (s, st) (Fw n a ta :: σ ++ [Bw n]) σ).
      { apply (bubble Hwb s st n a ta s1 g o G0 Ea σ F).
        exists dm; cbn [exec]; unfold str at 1; rewrite Ea; exact Hdm. }
      pose proof (rews_app_r c _ _ q (rews_app_l c p (s, st) _ _ Ec0 Bub)) as R1.
      rewrite <- !app_assoc in R1.
      assert (Hrun' : sexec c (p ++ (Fw n a ta :: σ ++ [Bw n]) ++ q) = Some d)
        by (rewrite exec_app, Ec0; exact Hrun).
      destruct (store_cofinal Hwb c _ _ d G R1 Hrun') as (d1 & Hd1 & Hdd1).
      assert (Hd10 : snd d1 n = []).
      { destruct Hdd1 as [_ Fd]; specialize (Fd n); rewrite Hd0 in Fd; exact (forall2_nil_l _ Fd). }
      assert (Hcw' : condw (ots c) (p ++ σ ++ q)).
      { apply condw_app; split; [exact Hcp|]; apply condw_app; split.
        - cbn [condw] in Hcm; destruct Hcm as [_ Hcm]; apply condw_app in Hcm as [Hcm _].
          apply (condw_below σ Hσ _ (sstep (Fw n a ta) (sym (ots c) p))); [|exact Hcm].
          split; [intros j Hj; cbn; unfold tupd; apply Nat.eqb_neq in Hj; rewrite Hj; reflexivity|].
          cbn; unfold tupd; rewrite Nat.eqb_refl; intros z Hz; right; exact Hz.
        - set (ss1 := sym (ots c) p) in *.
          assert (B : Below ss1 (sstep (Fw n a ta) ss1)).
          { split; [intros j Hj; cbn; unfold tupd; apply Nat.eqb_neq in Hj; rewrite Hj; reflexivity|].
            cbn; unfold tupd; rewrite Nat.eqb_refl; intros z Hz; right; exact Hz. }
          refine (condw_ext q _ _ _ Hcq).
          intros j; cbn [sym]; rewrite sym_app; cbn [sym sstep]; unfold tupd.
          destruct (Nat.eqb_spec j n) as [->|Hj].
          + rewrite (sym_non_n σ Hσ), (sym_non_n σ Hσ); cbn; unfold tupd; rewrite Nat.eqb_refl; reflexivity.
          + symmetry; exact (proj1 (sym_below σ Hσ ss1 (sstep (Fw n a ta) ss1) B) j Hj). }
      assert (Hlen' : length (p ++ σ ++ q) <= N).
      { rewrite !length_app in Hlen |- *; cbn [length] in Hlen; lia. }
      pose proof (IHN c _ d1 Hlen' G Hc0 Hd1 Hd10 Hcw') as R2.
      assert (Ee : erase (p ++ σ ++ q) = erase (p ++ (Fw n a ta :: σ ++ [Bw n]) ++ q))
        by (rewrite !erase_app, erase_pair; reflexivity).
      rewrite Ee in R2; exact (rews_trans c _ _ _ R1 R2).
    - destruct (existsb isn τ) eqn:En.
      2: { rewrite (erase_noN τ (noN_of τ En)); constructor. }
      exfalso; destruct (split_last_n τ En) as (p & y & σ & -> & Hy & Hσ).
      assert (Hyb : isBwn y = false)
        by (apply (isBwn_false_in (p ++ y :: σ) y Eb), in_or_app; right; left; reflexivity).
      destruct y as [i a ta|i]; cbn in Hy, Hyb; [subst i | apply Nat.eqb_neq in Hyb; contradiction].
      rewrite exec_app in Hrun; destruct (sexec c p) as [[s st]|]; [|discriminate].
      cbn [exec] in Hrun; unfold str at 1 in Hrun.
      destruct (run a ta s) as [[[s1 g] o]|]; [|discriminate].
      rewrite (sexec_stack_other _ σ d n Hσ Hrun) in Hd0; cbn in Hd0.
      rewrite supd_same in Hd0; discriminate.
  Qed.

  Theorem erase_cofinal c τ d : SGood c -> snd c n = [] ->
    sexec c τ = Some d -> snd d n = [] -> condw (ots c) τ ->
    exists d', sexec c (erase τ) = Some d' /\ seqc d d'.
  Proof.
    intros G H0 H H1 Hc.
    exact (store_cofinal Hwb c τ (erase τ) d G (erase_rews (length τ) c τ d (le_n _) G H0 H H1 Hc) H).
  Qed.
End Erase.

(** ** Restricting the operations

    The erasure above asks every operation of the service to be well
    behaved. A trace whose operations all satisfy [P] is a trace of the
    service [subΣ P] whose operations are those satisfying [P]; under
    well-behavedness for [P] alone, the erasure is applied there and the
    result read back. *)
Section Restrict.
  Context {Σ : Service} (P : Op Σ -> Prop).

  Definition subΣ : Service :=
    {| St := St Σ; st_eq := @st_eq Σ; st_eq_equiv := @st_eq_equiv Σ;
       Op := { a : Op Σ | P a }; Out := Out Σ;
       run := fun a t s => run (proj1_sig a) t s |}.

  Local Notation LabS := (@Reversible.Lab subΣ).
  Local Notation LabT := (@Reversible.Lab Σ).
  Local Notation CfgS := (@Reversible.Cfg subΣ).
  Local Notation CfgT := (@Reversible.Cfg Σ).

  Definition unlab (x : LabS) : LabT :=
    match x with Reversible.Fw i a t => Reversible.Fw i (proj1_sig a) t | Reversible.Bw i => Reversible.Bw i end.
  Definition unitem (it : @Reversible.Item subΣ) : @Reversible.Item Σ :=
    let '(a, t, g) := it in (proj1_sig a, t, g).
  Definition unot (x : @OT subΣ) : @OT Σ := let '(a, t) := x in (proj1_sig a, t).

  Definition OkLab (x : LabT) : Prop :=
    match x with Reversible.Fw _ a _ => P a | Reversible.Bw _ => True end.

  Definition RelC (c : CfgT) (c' : CfgS) : Prop :=
    fst c = fst c' /\ forall i, snd c i = map unitem (snd c' i).

  Lemma lift_labels τ : Forall OkLab τ -> exists τ', τ = map unlab τ'.
  Proof.
    induction 1 as [|x τ Hx _ [τ' E]]; [exists []; reflexivity|].
    destruct x as [i a t|i].
    - exists (@Reversible.Fw subΣ i (exist P a Hx) t :: τ'); cbn; rewrite E; reflexivity.
    - exists (Reversible.Bw i :: τ'); cbn; rewrite E; reflexivity.
  Qed.

  Lemma str_relC x c c' d : RelC c c' -> str (unlab x) c = Some d ->
    exists d', str x c' = Some d' /\ RelC d d'.
  Proof.
    destruct c as [s st], c' as [s' st']; intros [E1 E2] H; cbn in E1, E2; subst s'.
    destruct x as [i a t|i]; cbn in H |- *.
    - destruct (run (proj1_sig a) t s) as [[[s1 g] o]|]; [|discriminate]; injection H as <-.
      eexists; split; [reflexivity|]; split; [reflexivity|].
      intros j; cbn; unfold Reversible.supd; destruct (Nat.eqb j i); cbn; [rewrite E2; reflexivity | apply E2].
    - rewrite E2 in H; destruct (st' i) as [|[[a0 t0] g0] r]; cbn in H; [discriminate|].
      injection H as <-; eexists; split; [reflexivity|]; split; [reflexivity|].
      intros j; cbn; unfold Reversible.supd; destruct (Nat.eqb j i); [reflexivity | apply E2].
  Qed.

  Lemma str_relC' x c c' d' : RelC c c' -> str x c' = Some d' ->
    exists d, str (unlab x) c = Some d /\ RelC d d'.
  Proof.
    destruct c as [s st], c' as [s' st']; intros [E1 E2] H; cbn in E1, E2; subst s'.
    destruct x as [i a t|i]; cbn in H |- *.
    - destruct (run (proj1_sig a) t s) as [[[s1 g] o]|]; [|discriminate]; injection H as <-.
      eexists; split; [reflexivity|]; split; [reflexivity|].
      intros j; cbn; unfold Reversible.supd; destruct (Nat.eqb j i); cbn; [rewrite E2; reflexivity | apply E2].
    - rewrite E2; destruct (st' i) as [|[[a0 t0] g0] r]; cbn in H |- *; [discriminate|].
      injection H as <-; eexists; split; [reflexivity|]; split; [reflexivity|].
      intros j; cbn; unfold Reversible.supd; destruct (Nat.eqb j i); [reflexivity | apply E2].
  Qed.

  Lemma exec_relC τ' : forall c c' d, RelC c c' -> exec str c (map unlab τ') = Some d ->
    exists d', exec str c' τ' = Some d' /\ RelC d d'.
  Proof.
    induction τ' as [|x τ' IH]; intros c c' d R H; cbn in H |- *.
    - injection H as <-; eauto.
    - destruct (str (unlab x) c) as [c1|] eqn:E; [|discriminate].
      destruct (str_relC x c c' c1 R E) as (c1' & -> & R1).
      exact (IH c1 c1' d R1 H).
  Qed.

  Lemma exec_relC' τ' : forall c c' d', RelC c c' -> exec str c' τ' = Some d' ->
    exists d, exec str c (map unlab τ') = Some d /\ RelC d d'.
  Proof.
    induction τ' as [|x τ' IH]; intros c c' d' R H; cbn in H |- *.
    - injection H as <-; eauto.
    - destruct (str x c') as [c1'|] eqn:E; [|discriminate].
      destruct (str_relC' x c c' c1' R E) as (c1 & -> & R1).
      exact (IH c1 c1' d' R1 H).
  Qed.

  Lemma erase_unlab n τ' : erase n (map unlab τ') = map unlab (erase n τ').
  Proof.
    unfold erase; induction τ' as [|x τ' IH]; [reflexivity|].
    destruct x as [i a t|i]; cbn; destruct (Nat.eqb i n); cbn; rewrite IH; reflexivity.
  Qed.

  Lemma sstep_unlab x ss ss' : (forall j, ss j = map unot (ss' j)) ->
    forall j, sstep (unlab x) ss j = map unot (sstep x ss' j).
  Proof.
    intros E j; destruct x as [i a t|i]; cbn; unfold tupd; destruct (Nat.eqb j i); cbn; rewrite ?E; try reflexivity.
    destruct (ss' i) as [|y l]; reflexivity.
  Qed.

  Lemma condw_unlab n τ' : forall ss ss', (forall j, ss j = map unot (ss' j)) ->
    condw n ss (map unlab τ') -> condw n ss' τ'.
  Proof.
    induction τ' as [|x τ' IH]; intros ss ss' E H; cbn in H |- *; [exact I|].
    destruct H as [Hl Hc]; split.
    - intros Hx a ta Hin.
      assert (Hin' : In (proj1_sig a, ta) (ss n)) by (rewrite E; exact (in_map unot _ (a, ta) Hin)).
      assert (Hx' : thread (unlab x) <> n) by (destruct x; exact Hx).
      specialize (Hl Hx' _ _ Hin').
      destruct x as [j b tb|j]; [exact Hl|].
      intros b tb Hh; apply (Hl (proj1_sig b) tb).
      rewrite E; destruct (ss' j) as [|y l]; cbn in Hh |- *; [discriminate|].
      injection Hh as ->; reflexivity.
    - exact (IH _ _ (sstep_unlab x ss ss' E) Hc).
  Qed.

  Lemma ots_relC c c' : RelC c c' -> forall j, ots c j = map unot (ots c' j).
  Proof.
    intros [_ E] j; unfold ots; rewrite E, !map_map; apply map_ext.
    intros [[a t] g]; reflexivity.
  Qed.

  Lemma wb_sub (HwbP : forall a t, P a -> WellBehaved (Σ := Σ) a t) (a : Op subΣ) t :
    WellBehaved (Σ := subΣ) a t.
  Proof. destruct (HwbP (proj1_sig a) t (proj2_sig a)) as [W1 W2 W3]; constructor; assumption. Qed.

  (** [erase_cofinal] for a trace whose operations satisfy [P], with
      well-behavedness asked of those only. *)
  Theorem erase_cofinal_P (HwbP : forall a t, P a -> WellBehaved (Σ := Σ) a t) n s0 τ d :
    Forall OkLab τ ->
    exec str (s0, fun _ => []) τ = Some d -> snd d n = [] -> condw n (ots (s0, fun _ => [])) τ ->
    exists d', exec str (s0, fun _ => []) (erase n τ) = Some d' /\ fst d ≃ fst d'.
  Proof.
    intros Ok H H1 Hc.
    destruct (lift_labels τ Ok) as [τ' ->].
    assert (R0 : RelC (s0, fun _ => []) (s0, fun _ => [])) by (split; reflexivity).
    destruct (exec_relC τ' _ _ d R0 H) as (e & He & [Ee Re]).
    assert (He1 : snd e n = []) by (rewrite Re in H1; exact (map_eq_nil _ _ H1)).
    assert (Hc' : condw n (ots ((s0, fun _ => []) : CfgS)) τ')
      by exact (condw_unlab n τ' _ _ (ots_relC _ _ R0) Hc).
    destruct (erase_cofinal (Σ := subΣ) (wb_sub HwbP) n
                (s0, fun _ => []) τ' e (fun i => Forall_nil _) eq_refl He He1 Hc')
      as (e' & He' & [Es _]).
    destruct (exec_relC' (erase n τ') _ _ e' R0 He') as (d' & Hd' & [Ed _]).
    exists d'; split; [rewrite erase_unlab; exact Hd'|].
    rewrite Ee, Ed; exact Es.
  Qed.
End Restrict.

(** ** The calculus projected onto one binding *)
Section Project.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Prov := (Prov Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation OpAt := (OpAt Σ).
  Local Notation pacc := (pacc Σ).
  Local Notation event := (event K_eq_dec Σ prog).
  Local Notation Event := (@Event K Σ).
  Local Notation Lab := (@Lab Σ).
  Local Notation Item := (@Item Σ).
  Local Notation Stk := (@Stk Σ).
  Local Notation str := (@str Σ).
  Local Notation sexec := (exec str).

  (** Well behaved, asked only of operations some component body may
      perform (as in [Recovery.v]). *)
  Hypothesis Hwb : forall a t, OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t.
  Hypothesis Hind : forall k a b ta tb, CoPair Σ prog k a b -> ta <> tb ->
    RevertIndep (Σ := Σ) a ta b tb.

  Variable n : nat.
  Variable k : K.

  Lemma keqb_t : keqb K_eq_dec k k = true.
  Proof. unfold keqb; destruct (K_eq_dec k k); congruence. Qed.

  (** The operation items an accumulator holds on the binding [(k, p)],
      most recent first: token and inverse. *)
  Fixpoint uops (p : nat) (l : list Undo) : list (nat * (S -> S)) :=
    match l with
    | [] => []
    | UOp _ k' p' t g :: l' =>
        if keqb K_eq_dec k' k && Nat.eqb p' p then (t, g) :: uops p l' else uops p l'
    | _ :: l' => uops p l'
    end.

  Lemma uops_in p l t g : In (t, g) (uops p l) -> In (UOp Σ k p t g) l.
  Proof.
    induction l as [|u l IH]; cbn; [intros []|].
    destruct u as [k' p' t' g'|k' p'|m]; [|intros H; right; exact (IH H) ..].
    destruct (keqb K_eq_dec k' k && Nat.eqb p' p) eqn:E.
    - intros [E'|H]; [|right; exact (IH H)].
      injection E' as -> ->; apply andb_true_iff in E as [E1 E2].
      unfold keqb in E1; destruct (K_eq_dec k' k) as [->|]; [|discriminate].
      apply Nat.eqb_eq in E2; subst; left; reflexivity.
    - intros H; right; exact (IH H).
  Qed.

  Lemma uops_fresh N l : (forall k' p' t g, In (UOp Σ k' p' t g) l -> p' < N) -> uops N l = [].
  Proof.
    induction l as [|u l IH]; intros H; cbn; [reflexivity|].
    destruct u as [k' p' t g|k' p'|m]; [|apply IH; intros; eapply H; right; eauto ..].
    destruct (keqb K_eq_dec k' k && Nat.eqb p' N) eqn:E.
    - apply andb_true_iff in E as [_ E]; apply Nat.eqb_eq in E; subst.
      specialize (H k' N t g (or_introl eq_refl)); lia.
    - apply IH; intros; eapply H; right; eauto.
  Qed.

  Lemma pacc_fiber (γ : State) m : pacc γ m <> [] -> exists fm, fibers γ m = Some fm /\ pacc γ m = acc_of (life fm).
  Proof. unfold Recovery.pacc; destruct (fibers γ m) as [fm|]; [eauto | congruence]. Qed.

  Lemma pacc_same (γ γ1 : State) m : fibers γ1 = fibers γ -> pacc γ1 m = pacc γ m.
  Proof. intros E; unfold Recovery.pacc; rewrite E; reflexivity. Qed.

  (** ** Projection: the store-LTS label of a step on the binding [(k, p)] *)
  Definition proj_e (γ : State) (e : Event) (p : nat) : list Lab :=
    match e with
    | EvOp _ m k' a t =>
        if keqb K_eq_dec k' k then
          match binds γ k with
          | Some b => if Nat.eqb (pid b) p then
                        match run a t (bst b) with Some _ => [Fw m a t] | None => [] end
                      else []
          | None => []
          end
        else []
    | EvInv _ m k' _ =>
        if keqb K_eq_dec k' k then
          match binds γ k with
          | Some b => if Nat.eqb (pid b) p then [Reversible.Bw m] else []
          | None => []
          end
        else []
    | _ => []
    end.

  (** The trace of the current binding at [k]: its pid, the initial state of
      the provision, and the store-LTS labels since it was created. *)
  Definition TR : Type := option (nat * S * list Lab).

  Definition tstep_e (γ : State) (e : Event) (tr : TR) : TR :=
    match e with
    | EvNone _ => tr
    | EvCreate _ k' s => if keqb K_eq_dec k' k then Some (next γ, s, []) else tr
    | EvRemove _ k' => if keqb K_eq_dec k' k then None else tr
    | _ => match tr with
           | Some (p, s0, τ) => Some (p, s0, τ ++ proj_e γ e p)
           | None => None
           end
    end.

  Definition tstep (γ : State) (ℓ : @Label C) (tr : TR) : TR := tstep_e γ (event γ ℓ) tr.

  Fixpoint trun (γ : State) (ls : list (@Label C)) (tr : TR) : option (State * TR) :=
    match ls with
    | [] => Some (γ, tr)
    | ℓ :: ls' =>
        match step γ ℓ with
        | Some γ' => trun γ' ls' (tstep γ ℓ tr)
        | None => None
        end
    end.

  Lemma tstep_nil (γ : State) e tr :
    (forall p, proj_e γ e p = []) -> (forall k' s, e <> EvCreate Σ k' s) -> (forall k', e <> EvRemove Σ k') ->
    tstep_e γ e tr = tr.
  Proof.
    intros H1 H2 H3; destruct e as [|m k' a t|m k' g|k' s|k'];
      [reflexivity | | | exfalso; exact (H2 k' s eq_refl) | exfalso; exact (H3 k' eq_refl)];
      (destruct tr as [[[p s0] τ]|]; [|reflexivity]); cbn [tstep_e]; rewrite H1, app_nil_r; reflexivity.
  Qed.

  (** ** The invariant *)
  Definition empty_stk : Stk := fun _ => [].

  Definition tg (it : Item) : nat * (S -> S) := let '(_, t, g) := it in (t, g).

  (** The operation of an item is one the fiber's component may perform at [k]. *)
  Definition OkItem (γ : State) (m : nat) (it : Item) : Prop :=
    let '(a, _, _) := it in forall fm, fibers γ m = Some fm -> OpAt k a (cbody (fcomp fm)).

  Definition Track (γ : State) (tr : TR) : Prop :=
    match binds γ k, tr with
    | None, None => True
    | Some b, Some (p, s0, τ) =>
        pid b = p /\
        exists st, sexec (s0, empty_stk) τ = Some (bst b, st) /\
          (forall m, map tg (st m) = uops p (pacc γ m)) /\
          (forall m, Forall (OkItem γ m) (st m)) /\
          condw n (ots (s0, empty_stk)) τ
    | _, _ => False
    end.

  Lemma map_tg_nil (l : list Item) : map tg l = [] -> l = [].
  Proof. destruct l; [reflexivity | discriminate]. Qed.

  Lemma stack_item (γ : State) p (st : Stk) m it :
    map tg (st m) = uops p (pacc γ m) -> Forall (OkItem γ m) (st m) -> In it (st m) ->
    let '(a, t, g) := it in
    exists fm, fibers γ m = Some fm /\ In (UOp Σ k p t g) (acc_of (life fm)) /\ OpAt k a (cbody (fcomp fm)).
  Proof.
    intros Htg Hok Hin; destruct it as [[a t] g].
    assert (Hu : In (t, g) (uops p (pacc γ m)))
      by (rewrite <- Htg; apply (in_map tg) in Hin; exact Hin).
    apply uops_in in Hu.
    destruct (pacc_fiber γ m) as (fm & Hm & Hp); [intros E; rewrite E in Hu; destruct Hu|].
    exists fm; split; [exact Hm|]; split; [rewrite <- Hp; exact Hu|].
    exact (proj1 (Forall_forall _ _) Hok _ Hin fm Hm).
  Qed.

  Lemma comp_step (γ γ' : State) ℓ m fm fm' : WF γ -> step γ ℓ = Some γ' ->
    fibers γ m = Some fm -> fibers γ' m = Some fm' -> fcomp fm' = fcomp fm.
  Proof. intros W H Hm Hm'; exact (proj1 (fiber_step K_eq_dec Σ prog γ γ' ℓ m fm fm' W H Hm Hm')). Qed.

  Definition CompPres (γ γ' : State) : Prop :=
    forall m fm fm', fibers γ m = Some fm -> fibers γ' m = Some fm' -> fcomp fm' = fcomp fm.

  Lemma ok_keep (γ γ' : State) m p (l : list Item) : CompPres γ γ' ->
    map tg l = uops p (pacc γ m) -> Forall (OkItem γ m) l -> Forall (OkItem γ' m) l.
  Proof.
    intros CP Htg Hok.
    destruct (fibers γ m) as [fm|] eqn:Hm.
    - refine (Forall_impl _ _ Hok); intros [[a t] g] Hit; cbn in Hit |- *; intros fm' Hm'.
      rewrite (CP m fm fm' Hm Hm'); exact (Hit fm Hm).
    - assert (E : pacc γ m = []) by (unfold Recovery.pacc; rewrite Hm; reflexivity).
      rewrite E in Htg; cbn in Htg; rewrite (map_tg_nil l Htg); constructor.
  Qed.

  (** A step that leaves the binding and every accumulator's items on it alone. *)
  Lemma Track_quiet (γ γ' : State) tr : CompPres γ γ' ->
    binds γ' k = binds γ k ->
    (forall b m, binds γ k = Some b -> uops (pid b) (pacc γ' m) = uops (pid b) (pacc γ m)) ->
    Track γ tr -> Track γ' tr.
  Proof.
    intros CP Hb Hu; unfold Track; rewrite Hb.
    destruct (binds γ k) as [b|] eqn:Ebk, tr as [[[p s0] τ]|]; try tauto.
    intros (Hp & st & Hex & Htg & Hok & Hc); split; [exact Hp|].
    exists st; split; [exact Hex|]; split; [|split; [|exact Hc]]; intros m.
    - subst p; rewrite (Hu b m eq_refl); exact (Htg m).
    - exact (ok_keep γ γ' m p (st m) CP (Htg m) (Hok m)).
  Qed.

  Lemma Track_quiet' (γ γ' : State) tr : CompPres γ γ' ->
    binds γ' k = binds γ k -> (forall m, pacc γ' m = pacc γ m) ->
    Track γ tr -> Track γ' tr.
  Proof. intros CP Hb Hp; apply (Track_quiet γ γ' tr CP Hb); intros b m _; rewrite Hp; reflexivity. Qed.

  Lemma keqb_ne (x y : K) : x <> y -> keqb K_eq_dec x y = false.
  Proof. unfold keqb; destruct (K_eq_dec x y); congruence. Qed.

  Lemma uops_cons_other p k0 p0 t g l : (k0 <> k \/ p0 <> p) ->
    uops p (UOp Σ k0 p0 t g :: l) = uops p l.
  Proof.
    intros H; cbn; destruct (keqb K_eq_dec k0 k) eqn:E1, (Nat.eqb p0 p) eqn:E2; cbn; try reflexivity.
    exfalso; unfold keqb in E1; destruct (K_eq_dec k0 k); [|discriminate].
    apply Nat.eqb_eq in E2; destruct H; contradiction.
  Qed.

  Lemma pacc_sl (γ γ1 : State) x f (l : Life) m : fibers γ x = Some f -> fibers γ1 = fibers γ ->
    acc_of l = acc_of (life f) -> pacc (set_life Σ γ1 x f l) m = pacc γ m.
  Proof.
    intros Hx E El; rewrite (pacc_set_life Σ m).
    destruct (Nat.eqb_spec m x) as [->|_]; [unfold Recovery.pacc; rewrite Hx; exact El | apply pacc_same, E].
  Qed.

  Lemma pacc_sl_uops (γ γ1 : State) x f (l : Life) m p : fibers γ x = Some f -> fibers γ1 = fibers γ ->
    uops p (acc_of l) = uops p (acc_of (life f)) -> uops p (pacc (set_life Σ γ1 x f l) m) = uops p (pacc γ m).
  Proof.
    intros Hx E El; rewrite (pacc_set_life Σ m).
    destruct (Nat.eqb_spec m x) as [->|_]; [unfold Recovery.pacc; rewrite Hx; exact El | rewrite (pacc_same γ γ1 m E); reflexivity].
  Qed.

  Lemma comp_pres_step (γ γ' : State) ℓ : WF γ -> step γ ℓ = Some γ' -> CompPres γ γ'.
  Proof. intros W H m fm fm'; exact (comp_step γ γ' ℓ m fm fm' W H). Qed.

  Lemma ok_new (γ1 : State) x f (l : Life) a t g :
    OpAt k a (cbody (fcomp f)) -> OkItem (set_life Σ γ1 x f l) x (a, t, g).
  Proof.
    intros Ha fm Hm; rewrite fibers_set_life, Nat.eqb_refl in Hm; injection Hm as <-; exact Ha.
  Qed.

  Lemma ok_same_fiber (γ1 : State) x f (l : Life) (L : list Item) (γ : State) :
    fibers γ x = Some f -> Forall (OkItem γ x) L -> Forall (OkItem (set_life Σ γ1 x f l) x) L.
  Proof.
    intros Hx H; refine (Forall_impl _ _ H); intros [[a t] g] Hit fm Hm; cbn in Hit.
    rewrite fibers_set_life, Nat.eqb_refl in Hm; injection Hm as <-; exact (Hit f Hx).
  Qed.

  (** A pending item of [n] and a foreign operation or a foreign item on the
      binding are revert-independent. *)
  Lemma pend_indep (γ : State) x fx p (st : Stk) a' ta' g' b tb :
    WF γ -> Prov γ -> x <> n -> fibers γ x = Some fx ->
    (forall m, map tg (st m) = uops p (pacc γ m)) -> (forall m, Forall (OkItem γ m) (st m)) ->
    In (a', ta', g') (st n) -> OpAt k b (cbody (fcomp fx)) ->
    (forall fn, fibers γ n = Some fn -> In (UOp Σ k p ta' g') (acc_of (life fn)) -> ta' <> tb) ->
    RevertIndep (Σ := Σ) a' ta' b tb.
  Proof.
    intros W PV Hxn Hx Htg Hok Hin Hb Htok.
    destruct (stack_item γ p st n (a', ta', g') (Htg n) (Hok n) Hin) as (fn & Hn & Hui & Hai).
    apply (Hind k); [|exact (Htok fn Hn Hui)].
    exact (copair_wf K_eq_dec Σ prog γ n fn x fx k a' b W (fun E => Hxn (eq_sym E)) Hn Hx Hai Hb).
  Qed.

  Lemma in_ots (c : @Reversible.Cfg Σ) m a t : In (a, t) (ots c m) -> exists g, In (a, t, g) (snd c m).
  Proof.
    unfold ots; intros H; apply in_map_iff in H as ([[a0 t0] g] & E & Hin).
    cbn in E; injection E as -> ->; eauto.
  Qed.

  (** ** Every step preserves the invariant *)
  Theorem Track_step (γ γ' : State) ℓ tr :
    WF γ -> Prov γ -> step γ ℓ = Some γ' -> Track γ tr -> Track γ' (tstep γ ℓ tr).
  Proof.
    intros W PV H HT.
    pose proof (comp_pres_step γ γ' ℓ W H) as CP.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [step] in H.
    - (* OInsert *)
      destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
      intros m; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m (next γ)) as [->|_]; [rewrite (fresh_none K_eq_dec Σ prog γ W)|]; reflexivity.
    - (* ODispose *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
      intros m; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hx|]; reflexivity.
    - (* OReset *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate; injection H as <-.
      apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
      intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity].
    - (* LBegin *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-.
      apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
      intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity].
    - (* LStep *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w) eqn:Ht; [|discriminate].
      injection H as Hγ'.
      unfold tstep; rewrite (event_LStep K_eq_dec Σ prog γ x f P acc w Hx Hl Ht).
      assert (Hpx : pacc γ x = acc) by (unfold Recovery.pacc; rewrite Hx, Hl; reflexivity).
      destruct P as [| |k0 a κ|k0 s P'|c P'].
      + cbn [event_load tstep_e]; cbn [load_step] in Hγ'; subst γ'.
        apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
        intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity].
      + cbn [event_load tstep_e]; cbn [load_step] in Hγ'; subst γ'.
        apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
        intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity].
      + (* an operation *)
        rewrite load_step_op in Hγ'; cbn [event_load].
        destruct (op_binding K_eq_dec Σ prog γ x f k0 w) as [b0|] eqn:Hob.
        2: { cbn [tstep_e]; subst γ'.
             apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
             intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity]. }
        pose proof (op_binding_spec K_eq_dec Σ prog γ x f k0 w b0 Hob) as Hb0.
        pose proof (loading_op Σ prog γ x f k0 a κ acc w PV Hx Hl) as Ha.
        destruct (run a (next γ) (bst b0)) as [[[s' g] o]|] eqn:Hrun.
        2: { subst γ'; rewrite tstep_nil.
             - apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
               intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity].
             - intros p; cbn [proj_e].
               destruct (keqb K_eq_dec k0 k) eqn:E; [|reflexivity].
               unfold keqb in E; destruct (K_eq_dec k0 k) as [->|]; [|discriminate].
               rewrite Hb0; destruct (Nat.eqb (pid b0) p); [rewrite Hrun|]; reflexivity.
             - intros k' s0; discriminate.
             - intros k'; discriminate. }
        subst γ'.
        destruct (K_eq_dec k0 k) as [->|Hne].
        * (* on the tracked binding *)
          unfold Track in HT; rewrite Hb0 in HT.
          destruct tr as [[[p s0] τ]|]; [|contradiction].
          destruct HT as (Hp & st & Hex & Htg & Hok & Hc); subst p.
          cbn [tstep_e proj_e]; rewrite keqb_t, Hb0, Nat.eqb_refl, Hrun.
          unfold Track; cbn [Calculus.binds set_life set_fiber with_fibers bump log_op with_binds].
          unfold bupd; rewrite keqb_t.
          split; [reflexivity|].
          exists (Reversible.supd st x ((a, next γ, g) :: st x)).
          split; [rewrite exec_app, Hex; cbn [exec str]; rewrite Hrun; reflexivity|].
          split; [|split].
          -- intros m; rewrite (pacc_set_life Σ m); unfold Reversible.supd.
             destruct (Nat.eqb_spec m x) as [->|Hm].
             ++ cbn [acc_of map tg uops]; rewrite keqb_t, Nat.eqb_refl; cbn [andb].
                rewrite (Htg x), Hpx; reflexivity.
             ++ rewrite (Htg m); reflexivity.
          -- intros m; unfold Reversible.supd.
             destruct (Nat.eqb_spec m x) as [->|Hm].
             ++ constructor; [exact (ok_new _ x f _ a (next γ) g Ha)|].
                exact (ok_same_fiber _ x f _ (st x) γ Hx (Hok x)).
             ++ exact (ok_keep γ _ m (pid b0) (st m) CP (Htg m) (Hok m)).
          -- apply condw_app; split; [exact Hc|]; cbn [condw]; split; [|exact I].
             apply (loc_ext n (ots (bst b0, st))); [exact (sexec_ots τ _ _ Hex)|].
             intros Hxn a' ta' Hin; cbn [thread] in Hxn.
             destruct (in_ots (bst b0, st) n a' ta' Hin) as (g' & Hin').
             apply (pend_indep γ x f (pid b0) st a' ta' g' a (next γ) W PV Hxn Hx Htg Hok Hin' Ha).
             intros fn Hn Hui.
             pose proof (proj2 (pv_fib Σ prog γ PV n fn Hn) k (pid b0) ta' g' Hui) as (_ & Hta & _); lia.
        * (* another key *)
          rewrite tstep_nil.
          -- apply (Track_quiet γ _ tr CP); [| | exact HT].
             ++ cbn [Calculus.binds set_life set_fiber with_fibers bump log_op with_binds].
                unfold bupd; rewrite (keqb_ne k k0 (fun E => Hne (eq_sym E))); reflexivity.
             ++ intros b m _; apply pacc_sl_uops; [exact Hx | reflexivity|].
                cbn [acc_of]; rewrite Hl; cbn [acc_of]; apply uops_cons_other; left; exact Hne.
          -- intros p; cbn [proj_e]; rewrite (keqb_ne k0 k Hne); reflexivity.
          -- intros k' s0; discriminate.
          -- intros k'; discriminate.
      + (* a provision *)
        cbn [event_load]; cbn [load_step] in Hγ'.
        destruct (kmem K_eq_dec k0 (provs Σ (prog (fcomp f)))) eqn:Ek.
        2: { cbn [tstep_e]; subst γ'.
             apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
             intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity]. }
        destruct (binds γ k0) as [b0|] eqn:Hb0.
        { cbn [tstep_e]; subst γ'.
          apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
          intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity]. }
        subst γ'.
        destruct (K_eq_dec k0 k) as [->|Hne].
        * cbn [tstep_e]; rewrite keqb_t.
          unfold Track; cbn [Calculus.binds set_life set_fiber with_fibers bump log_ini with_binds].
          unfold bupd; rewrite keqb_t.
          split; [reflexivity|]; exists empty_stk.
          split; [reflexivity|]; split; [|split; [intros m; constructor | exact I]].
          intros m; symmetry; apply uops_fresh; intros k' p' t g Hin.
          rewrite (pacc_set_life Σ m) in Hin.
          destruct (Nat.eqb_spec m x) as [->|_].
          -- cbn [acc_of] in Hin; destruct Hin as [E|Hin]; [discriminate|].
             assert (Hin' : In (UOp Σ k' p' t g) (acc_of (life f))) by (rewrite Hl; exact Hin).
             exact (proj1 (proj2 (pv_fib Σ prog γ PV x f Hx) k' p' t g Hin')).
          -- unfold Recovery.pacc in Hin; cbn in Hin.
             destruct (fibers γ m) as [fm|] eqn:Hm; [|destruct Hin].
             exact (proj1 (proj2 (pv_fib Σ prog γ PV m fm Hm) k' p' t g Hin)).
        * cbn [tstep_e]; rewrite (keqb_ne k0 k Hne).
          apply (Track_quiet γ _ tr CP); [| | exact HT].
          -- cbn [Calculus.binds set_life set_fiber with_fibers bump log_ini with_binds].
             unfold bupd; rewrite (keqb_ne k k0 (fun E => Hne (eq_sym E))); reflexivity.
          -- intros b m _; apply pacc_sl_uops; [exact Hx | reflexivity|].
             rewrite Hl; reflexivity.
      + (* a spawn *)
        cbn [event_load tstep_e]; cbn [load_step] in Hγ'.
        destruct (conflict K_eq_dec Σ prog γ c) eqn:Ec; subst γ'.
        * apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
          intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity].
        * apply (Track_quiet γ _ tr CP); [reflexivity | | exact HT].
          intros b m _; rewrite (pacc_set_life Σ m).
          destruct (Nat.eqb_spec m x) as [->|Hm]; [rewrite Hpx; reflexivity|].
          unfold Recovery.pacc; cbn; unfold fupd.
          destruct (Nat.eqb_spec m (next γ)) as [->|_]; [rewrite (fresh_none K_eq_dec Σ prog γ W)|]; reflexivity.
    - (* LDivert *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
      intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity].
    - (* LLeave *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
      intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity].
    - (* LUndo *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      destruct (held Σ γ x (u :: acc)) eqn:Hh; [discriminate|].
      unfold tstep; rewrite (event_LUndo K_eq_dec Σ prog γ x f u acc w z Hx Hl).
      assert (Hpx : pacc γ x = u :: acc) by (unfold Recovery.pacc; rewrite Hx, Hl; reflexivity).
      destruct u as [k0 p0 t g|k0 p0|m0]; cbn [undo_step event_undo] in H |- *.
      + destruct (binds γ k0) as [b0|] eqn:Hb0.
        2: { injection H as <-; cbn [tstep_e].
             apply (Track_quiet γ _ tr CP); [reflexivity | | exact HT].
             intros b m Hb; apply pacc_sl_uops; [exact Hx | reflexivity|].
             rewrite Hl; cbn [acc_of]; symmetry; apply uops_cons_other; left.
             intros ->; congruence. }
        destruct (Nat.eqb_spec (pid b0) p0) as [Hp0|Hp0].
        2: { injection H as <-; cbn [tstep_e].
             apply (Track_quiet γ _ tr CP); [reflexivity | | exact HT].
             intros b m Hb; apply pacc_sl_uops; [exact Hx | reflexivity|].
             rewrite Hl; cbn [acc_of]; symmetry; apply uops_cons_other.
             destruct (K_eq_dec k0 k) as [->|Hne]; [right; congruence | left; exact Hne]. }
        subst p0; injection H as <-.
        destruct (K_eq_dec k0 k) as [->|Hne].
        * unfold Track in HT; rewrite Hb0 in HT.
          destruct tr as [[[p s0] τ]|]; [|contradiction].
          destruct HT as (Hp & st & Hex & Htg & Hok & Hc); subst p.
          cbn [tstep_e proj_e]; rewrite keqb_t, Hb0, Nat.eqb_refl.
          pose proof (Htg x) as Htgx; rewrite Hpx in Htgx; cbn [uops] in Htgx.
          rewrite keqb_t, Nat.eqb_refl in Htgx; cbn [andb] in Htgx.
          destruct (st x) as [|[[a0 t0] g0] r] eqn:Est; cbn in Htgx; [discriminate|].
          injection Htgx as -> -> Hr.
          pose proof (Hok x) as Hokx; rewrite Est in Hokx; inversion Hokx as [|? ? Hit Hokr]; subst.
          unfold Track; cbn [Calculus.binds set_life set_fiber with_fibers with_binds].
          unfold bupd; rewrite keqb_t.
          split; [reflexivity|].
          exists (Reversible.supd st x r).
          split; [rewrite exec_app, Hex; cbn [exec str]; rewrite Est; reflexivity|].
          split; [|split].
          -- intros m; rewrite (pacc_set_life Σ m); unfold Reversible.supd.
             destruct (Nat.eqb_spec m x) as [->|Hm]; [exact Hr|].
             rewrite (Htg m); reflexivity.
          -- intros m; unfold Reversible.supd.
             destruct (Nat.eqb_spec m x) as [->|Hm].
             ++ exact (ok_same_fiber _ x f _ r γ Hx Hokr).
             ++ exact (ok_keep γ _ m (pid b0) (st m) CP (Htg m) (Hok m)).
          -- apply condw_app; split; [exact Hc|]; cbn [condw]; split; [|exact I].
             apply (loc_ext n (ots (bst b0, st))); [exact (sexec_ots τ _ _ Hex)|].
             intros Hxn a' ta' Hin b' tb' Htop; cbn [thread] in Hxn.
             unfold ots in Htop; cbn [snd] in Htop; rewrite Est in Htop; cbn in Htop.
             injection Htop as <- <-.
             destruct (in_ots (bst b0, st) n a' ta' Hin) as (g' & Hin').
             apply (pend_indep γ x f (pid b0) st a' ta' g' a0 t W PV Hxn Hx Htg Hok Hin' (Hit f Hx)).
             intros fn Hn Hui ->.
             apply (pv_tok Σ prog γ PV n x fn f k (pid b0) g' k (pid b0) g t
                      (fun E => Hxn (eq_sym E)) Hn Hx Hui).
             rewrite Hl; left; reflexivity.
        * rewrite tstep_nil.
          -- apply (Track_quiet γ _ tr CP); [| | exact HT].
             ++ cbn [Calculus.binds set_life set_fiber with_fibers with_binds].
                unfold bupd; rewrite (keqb_ne k k0 (fun E => Hne (eq_sym E))); reflexivity.
             ++ intros b m _; apply pacc_sl_uops; [exact Hx | reflexivity|].
                rewrite Hl; cbn [acc_of]; symmetry; apply uops_cons_other; left; exact Hne.
          -- intros p; cbn [proj_e]; rewrite (keqb_ne k0 k Hne); reflexivity.
          -- intros k' s0; discriminate.
          -- intros k'; discriminate.
      + destruct (relied Σ γ x p0) eqn:Hr; [discriminate|].
        destruct (binds γ k0) as [b0|] eqn:Hb0.
        2: { injection H as <-; cbn [tstep_e].
             apply (Track_quiet γ _ tr CP); [reflexivity | | exact HT].
             intros b m _; apply pacc_sl_uops; [exact Hx | reflexivity | rewrite Hl; reflexivity]. }
        destruct (Nat.eqb_spec (pid b0) p0) as [Hp0|Hp0].
        2: { injection H as <-; cbn [tstep_e].
             apply (Track_quiet γ _ tr CP); [reflexivity | | exact HT].
             intros b m _; apply pacc_sl_uops; [exact Hx | reflexivity | rewrite Hl; reflexivity]. }
        injection H as <-.
        destruct (K_eq_dec k0 k) as [->|Hne].
        * cbn [tstep_e]; rewrite keqb_t.
          unfold Track; cbn [Calculus.binds set_life set_fiber with_fibers with_binds].
          unfold bupd; rewrite keqb_t; exact I.
        * cbn [tstep_e]; rewrite (keqb_ne k0 k Hne).
          apply (Track_quiet γ _ tr CP); [| | exact HT].
          -- cbn [Calculus.binds set_life set_fiber with_fibers with_binds].
             unfold bupd; rewrite (keqb_ne k k0 (fun E => Hne (eq_sym E))); reflexivity.
          -- intros b m _; apply pacc_sl_uops; [exact Hx | reflexivity | rewrite Hl; reflexivity].
      + destruct (fibers γ m0); [discriminate|].
        injection H as <-; cbn [tstep_e].
        apply (Track_quiet γ _ tr CP); [reflexivity | | exact HT].
        intros b m _; apply pacc_sl_uops; [exact Hx | reflexivity | rewrite Hl; reflexivity].
    - (* LRetireChild *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|[k0 p0 t g|k0 p0|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      destruct (held Σ γ x (USpawn Σ m0 :: acc) || Calculus.disposed Σ g); [discriminate|]; injection H as <-.
      apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
      intros m; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m m0) as [->|_]; [rewrite Hg|]; reflexivity.
    - (* LUnloaded *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      injection H as <-.
      apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
      intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity].
    - (* LRemove *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z| | |] eqn:Hl; try discriminate.
      destruct (Calculus.disposed Σ f && negb (has_child Σ γ x)); [|discriminate].
      injection H as <-.
      apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT].
      intros m; unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m x) as [->|_]; [rewrite Hx, Hl|]; reflexivity.
    - (* OReact *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|]; [|discriminate].
      destruct (Calculus.disposed Σ f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply (Track_quiet γ _ tr CP); [reflexivity | | exact HT].
      intros b m _; rewrite (pacc_set_life Σ m).
      destruct (Nat.eqb_spec m x) as [->|Hm]; [unfold Recovery.pacc; rewrite Hx, Hl; reflexivity|].
      unfold Recovery.pacc; cbn; unfold fupd.
      destruct (Nat.eqb_spec m (next γ)) as [->|_]; [rewrite (fresh_none K_eq_dec Σ prog γ W)|]; reflexivity.
    - (* ORestart *)
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (Calculus.disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|] eqn:Hl; try discriminate; injection H as <-;
        (apply (Track_quiet' γ _ tr CP); [reflexivity | | exact HT];
         intros m; apply pacc_sl; [exact Hx | reflexivity | rewrite Hl; reflexivity]).
  Qed.

  (** ** Executions *)
  Lemma trun_inv (γ : State) ls tr γ' tr' :
    WF γ -> Prov γ -> Track γ tr -> trun γ ls tr = Some (γ', tr') ->
    WF γ' /\ Prov γ' /\ Track γ' tr'.
  Proof.
    revert γ tr; induction ls as [|ℓ ls IH]; cbn; intros γ tr W PV HT H.
    - injection H as <- <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 _ (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs) (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV Hs)
                (Track_step γ γ1 ℓ tr W PV Hs HT) H).
  Qed.

  (** Every operation on a trace is one some component body performs. *)
  Lemma event_used (γ : State) ℓ m k' a t : Prov γ -> event γ ℓ = EvOp Σ m k' a t -> OpUsed Σ prog a.
  Proof.
    intros PV E.
    destruct ℓ; cbn [Recovery.event] in E; try discriminate;
      repeat (match type of E with context [match ?x with _ => _ end] =>
                let H := fresh "H" in destruct x eqn:H end); try discriminate.
    injection E as <- <- <- <-.
    eapply opat_used, loading_op; eassumption.
  Qed.

  Definition TrOk (tr : TR) : Prop :=
    match tr with Some (_, _, τ) => Forall (OkLab (OpUsed Σ prog)) τ | None => True end.

  Lemma trun_ok (γ : State) ls tr γ' tr' :
    WF γ -> Prov γ -> TrOk tr -> trun γ ls tr = Some (γ', tr') -> TrOk tr'.
  Proof.
    revert γ tr; induction ls as [|ℓ ls IH]; cbn; intros γ tr W PV HT H.
    - injection H as <- <-; exact HT.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      refine (IH γ1 _ (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs) (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV Hs) _ H).
      unfold tstep, tstep_e.
      destruct (event γ ℓ) as [|m k' a t|m k' g|k' s0|k'] eqn:Ee.
      + exact HT.
      + destruct tr as [[[p s0] τ]|]; [|exact I]; cbn in HT |- *.
        apply Forall_app; split; [exact HT|]; unfold proj_e.
        destruct (keqb K_eq_dec k' k); [|constructor].
        destruct (binds γ k) as [b|]; [|constructor].
        destruct (Nat.eqb (pid b) p); [|constructor].
        destruct (run a t (bst b)); constructor; [|constructor].
        exact (event_used γ ℓ m k' a t PV Ee).
      + destruct tr as [[[p s0] τ]|]; [|exact I]; cbn in HT |- *.
        apply Forall_app; split; [exact HT|]; unfold proj_e.
        destruct (keqb K_eq_dec k' k); [|constructor].
        destruct (binds γ k) as [b|]; [|constructor].
        destruct (Nat.eqb (pid b) p); repeat constructor.
      + destruct (keqb K_eq_dec k' k); [cbn; constructor | exact HT].
      + destruct (keqb K_eq_dec k' k); [exact I | exact HT].
  Qed.

  Lemma trun_total (γ : State) ls γ' tr :
    run_labels K_eq_dec Σ prog γ ls = Some γ' -> exists tr', trun γ ls tr = Some (γ', tr').
  Proof.
    revert γ tr; induction ls as [|ℓ ls IH]; cbn; intros γ tr H.
    - injection H as <-; eauto.
    - destruct (step γ ℓ); [apply IH; exact H | discriminate].
  Qed.

  Lemma pacc_not_installed (γ : State) :
    match fibers γ n with Some f => is_installed Σ (life f) = false | None => True end ->
    pacc γ n = [].
  Proof.
    intros H; unfold Recovery.pacc; destruct (fibers γ n) as [f|]; [|reflexivity].
    destruct (life f); cbn in H |- *; first [reflexivity | discriminate].
  Qed.

  (** ** Recovery exactness, in causal form

      From the initial state, whenever [n] is not installed, the state of
      every binding is, up to ≃, the end of its store-LTS trace with [n]'s
      steps erased: the causally equivalent run in which [n] never ran. *)
  Theorem recovery_lpu ls (γ : State) tr :
    trun (@init K Σ C) ls None = Some (γ, tr) ->
    match fibers γ n with Some f => is_installed Σ (life f) = false | None => True end ->
    match binds γ k, tr with
    | Some b, Some (p, s0, τ) =>
        pid b = p /\ exists d', sexec (s0, empty_stk) (erase n τ) = Some d' /\ bst b ≃ fst d'
    | None, None => True
    | _, _ => False
    end.
  Proof.
    intros Hrun Hn.
    assert (T0 : Track (@init K Σ C) None) by (unfold Track; cbn; exact I).
    destruct (trun_inv _ ls None γ tr (wf_init K_eq_dec Σ prog) (prov_init Σ prog) T0 Hrun) as (_ & _ & HT).
    pose proof (trun_ok _ ls None γ tr (wf_init K_eq_dec Σ prog) (prov_init Σ prog) I Hrun) as Ok.
    unfold Track in HT; destruct (binds γ k) as [b|], tr as [[[p s0] τ]|]; try exact HT.
    destruct HT as (Hp & st & Hex & Htg & _ & Hc); split; [exact Hp|].
    assert (Hst : st n = []).
    { pose proof (Htg n) as E; rewrite (pacc_not_installed γ Hn) in E; exact (map_tg_nil _ E). }
    destruct (erase_cofinal_P (OpUsed Σ prog) Hwb n s0 τ (bst b, st) Ok Hex Hst Hc) as (d' & Hd' & Es).
    exists d'; split; [exact Hd' | exact Es].
  Qed.

  (** The shadow store of [Recovery.v] and the erased trace agree. *)
  Corollary shadows_agree ls (γ : State) σ :
    shadow_run K_eq_dec Σ prog n (@init K Σ C) ls (fun _ => None) = Some (γ, σ) ->
    match fibers γ n with Some f => is_installed Σ (life f) = false | None => True end ->
    exists tr, trun (@init K Σ C) ls None = Some (γ, tr) /\
      forall b, binds γ k = Some b ->
        exists s0 τ d' s, tr = Some (pid b, s0, τ) /\ σ k = Some s /\
          sexec (s0, empty_stk) (erase n τ) = Some d' /\ s ≃ fst d'.
  Proof.
    intros Hsh Hn.
    destruct (trun_total _ ls γ None (shadow_run_sound K_eq_dec Σ prog n _ ls _ γ σ Hsh)) as (tr & Htr).
    exists tr; split; [exact Htr|]; intros b Hb.
    pose proof (recovery_lpu ls γ tr Htr Hn) as L; rewrite Hb in L.
    pose proof (recovery_from_init K_eq_dec Σ prog Hwb Hind n ls γ σ Hsh Hn k) as Rc; rewrite Hb in Rc.
    destruct tr as [[[p s0] τ]|]; [|contradiction].
    destruct L as (<- & d' & Hd' & E).
    destruct (σ k) as [s|]; [|contradiction].
    exists s0, τ, d', s; repeat split; try assumption.
    transitivity (bst b); [symmetry; exact Rc | exact E].
  Qed.
End Project.
