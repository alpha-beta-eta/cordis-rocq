(** * Waiting and rank: deadlock freedom as one lemma (docs/research/session-types.md, topic A)

    [Progress.quiet_settled] proves that a stuck state is settled, with an
    induction along [Above] buried inside it. This file takes that
    induction apart, so that "unloading never deadlocks" becomes an
    instance of a lemma that knows nothing of the rules:

    - [WaitsOn γ n m]: the Unloading fiber [n] waits on the installed
      fiber [m], because [m] resolves a provision whose [UProv] is still in
      [n]'s accumulator (a client reference, which the guard [held] waits
      on) or because [m] is a child whose [USpawn] is there;
    - [waits_above]: [m] sits above [n] along [Above], so waiting climbs a
      well-founded order. The client case is Principle 5 of Jacobs and Balzer's
      higher-order locks (POPL 2023) read
      as an invariant: the one owner reference of a binding is its
      [UProv], and every client reference comes from a fiber above it
      ([client_above]);
    - [blocked_waits]: in a quiet state, an Unloading fiber with something
      left to undo waits on some fiber whose target is gone;
    - [rank_progress]: if every element of a set waits on another element
      of it higher in a well-founded order, the set is empty. This is the
      argument of priority-based deadlock freedom (Kobayashi; Padovani),
      stated once;
    - [quiet_settled_by_waits]: [Progress.quiet_settled] again, from the
      three lemmas above. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Progress.
Import ListNotations.

(** ** The abstract lemma *)
Section Rank.
  Context {X C : Type} (Above : C -> C -> Prop) (comp : X -> C).
  Hypothesis Hwf : well_founded (fun c' c => Above c c').

  Theorem rank_progress (P : X -> Prop) :
    (forall x, P x -> exists y, P y /\ Above (comp x) (comp y)) ->
    forall x, ~ P x.
  Proof.
    intros Hstep.
    assert (H : forall c x, comp x = c -> ~ P x).
    { intros c; induction (Hwf c) as [c _ IH]; intros x Hc Px.
      destruct (Hstep x Px) as (y & Py & HA).
      rewrite Hc in HA; exact (IH (comp y) HA y eq_refl Py). }
    intros x; exact (H (comp x) x eq_refl).
  Qed.
End Rank.

Section Waits.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Inv2 := (Inv2 Σ prog).
  Local Notation Above := (Above Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation resolves := (resolves Σ).

  (** ** Who waits on whom *)
  Definition WaitsOn (γ : State) (n m : nat) : Prop :=
    exists f fm,
      fibers γ n = Some f /\ fibers γ m = Some fm /\ is_installed (life fm) = true /\
      ((m <> n /\ exists k p, In (UProv Σ k p) (acc_of (life f)) /\ resolves γ m p = true)
       \/ In (USpawn Σ m) (acc_of (life f))).

  (** Principle 5: a fiber resolving a provision still owned by [n] (its
      [UProv] is in [n]'s accumulator) sits above [n]. *)
  Theorem client_above (γ : State) n f m fm k p :
    WF γ -> Inv2 γ -> fibers γ n = Some f -> fibers γ m = Some fm ->
    In (UProv Σ k p) (acc_of (life f)) -> resolves γ m p = true ->
    Above (fcomp f) (fcomp fm).
  Proof.
    intros W [PU _] Hn Hfm Hu Hres.
    unfold resolves in Hres; rewrite Hfm in Hres.
    apply andb_true_iff in Hres as [Hinst Hex].
    apply existsb_exists in Hex as ([k' p'] & Hin' & Hp'); cbn in Hp'.
    apply Nat.eqb_eq in Hp'; subst p'.
    destruct (wf_uprov K_eq_dec Σ prog γ W n f k p Hn Hu) as (b0 & Hb0 & Hpb0 & Hob0).
    destruct (wf_view K_eq_dec Σ prog γ W m fm k' p Hfm Hin') as (b1 & Hb1 & Hpb1 & _).
    assert (Hkk : k' = k) by (apply (PU k' k b1 b0 Hb1 Hb0); congruence).
    subst k'.
    left; exists k; split.
    - destruct (wf_bind K_eq_dec Σ prog γ W k b0 Hb0) as (fo & Ho & _ & Hko & _).
      rewrite Hob0, Hn in Ho; injection Ho as <-.
      apply (kmem_In K_eq_dec); exact Hko.
    - pose proof (wf_view_keys K_eq_dec Σ prog γ W m fm Hfm Hinst) as Hk.
      unfold fdeps in Hk; rewrite <- Hk; apply in_map_iff; exists (k, p); auto.
  Qed.

  (** Waiting climbs [Above]. *)
  Theorem waits_above (γ : State) n m :
    WF γ -> Inv2 γ -> WaitsOn γ n m ->
    forall f fm, fibers γ n = Some f -> fibers γ m = Some fm -> Above (fcomp f) (fcomp fm).
  Proof.
    intros W I2 (f0 & fm0 & Hn0 & Hm0 & _ & Hw) f fm Hn Hm.
    rewrite Hn in Hn0; injection Hn0 as <-; rewrite Hm in Hm0; injection Hm0 as <-.
    destruct Hw as [(_ & k & p & Hu & Hres) | Hs].
    - exact (client_above γ n f m fm k p W I2 Hn Hm Hu Hres).
    - destruct I2 as [_ SP]; right; exact (SP n f m fm Hn Hs Hm).
  Qed.

  (** ** Stuck fibers *)
  Lemma stuck_installed (γ : State) m fm :
    quiet K_eq_dec Σ prog γ -> fibers γ m = Some fm -> is_installed (life fm) = true ->
    target γ m = None -> exists acc w z, life fm = Unloading Σ acc w z.
  Proof.
    intros Q Hm Hi Ht.
    destruct (life fm) as [z'|P acc w|acc w|acc w z] eqn:Hl; [discriminate| | |eauto].
    - pose proof (Q m (LStep m) ltac:(cbn; tauto)) as E1.
      pose proof (Q m (LDivert m) ltac:(cbn; tauto)) as E2.
      cbn [step] in E1, E2; rewrite Hm, Hl in E1, E2.
      destruct P; cbn [may_step] in E1; try discriminate;
        destruct (target_is K_eq_dec Σ prog γ m w); discriminate.
    - pose proof (Q m (LLeave m) ltac:(cbn; tauto)) as E.
      cbn [step] in E; rewrite Hm, Hl in E.
      destruct (target_is K_eq_dec Σ prog γ m w) eqn:Et; [|discriminate].
      apply (target_is_spec K_eq_dec Σ prog) in Et; rewrite Ht in Et; discriminate.
  Qed.

  (** In a quiet state, an Unloading fiber with something left to undo
      waits on a fiber whose target is gone. *)
  Theorem blocked_waits (γ : State) n f u acc w z :
    WF γ -> Inv2 γ -> quiet K_eq_dec Σ prog γ ->
    fibers γ n = Some f -> life f = Unloading Σ (u :: acc) w z ->
    exists m fm, fibers γ m = Some fm /\ WaitsOn γ n m /\ target γ m = None.
  Proof.
    intros W I2 Q Hn Hl.
    pose proof (Q n (LUndo n) ltac:(cbn; tauto)) as E.
    cbn [step] in E; rewrite Hn, Hl in E.
    (* A client of a provision still in the accumulator: it waits on [n]. *)
    assert (Client : forall k p, In (UProv Σ k p) (u :: acc) -> relied Σ γ n p = true ->
              exists m fm, fibers γ m = Some fm /\ WaitsOn γ n m /\ target γ m = None).
    { intros k p Hu0 Hr.
      unfold relied in Hr; apply existsb_exists in Hr as (m & _ & Hm).
      apply andb_true_iff in Hm as [Hmn Hres].
      apply negb_true_iff, Nat.eqb_neq in Hmn.
      pose proof Hres as Hres'.
      unfold resolves, Calculus.resolves in Hres'.
      destruct (fibers γ m) as [fm|] eqn:Hfm; [|discriminate].
      apply andb_true_iff in Hres' as [Hinst _].
      exists m, fm; split; [exact Hfm|]; split.
      - exists f, fm; split; [exact Hn|]; split; [exact Hfm|]; split; [exact Hinst|].
        left; split; [exact Hmn|]; exists k, p; split; [rewrite Hl; exact Hu0 | exact Hres].
      - (* [m] resolves [p] at a key [n] provides; [n] is Unloading, so that key is not visible *)
        unfold resolves, Calculus.resolves in Hres; rewrite Hfm in Hres.
        apply andb_true_iff in Hres as [_ Hex].
        apply existsb_exists in Hex as ([k' p'] & Hin' & Hp'); cbn in Hp'.
        apply Nat.eqb_eq in Hp'; subst p'.
        destruct (wf_uprov K_eq_dec Σ prog γ W n f k p Hn ltac:(rewrite Hl; exact Hu0)) as (b0 & Hb0 & Hpb0 & Hob0).
        destruct (wf_view K_eq_dec Σ prog γ W m fm k' p Hfm Hin') as (b1 & Hb1 & Hpb1 & _).
        destruct I2 as [PU _].
        assert (Hkk : k' = k) by (apply (PU k' k b1 b0 Hb1 Hb0); congruence); subst k'.
        assert (Hkd : In k (deps Σ (prog (fcomp fm)))).
        { pose proof (wf_view_keys K_eq_dec Σ prog γ W m fm Hfm Hinst) as Hk.
          unfold fdeps in Hk; rewrite <- Hk; apply in_map_iff; exists (k, p); auto. }
        apply (target_none Σ prog γ m fm k Hfm Hkd).
        unfold visible; rewrite Hb0, Hob0, Hn, Hl; reflexivity. }
    destruct (held Σ γ n (u :: acc)) eqn:Hh.
    - unfold held in Hh; apply existsb_exists in Hh as (u' & Hin & Hu').
      destruct u' as [k p t g|k p|m]; try discriminate.
      exact (Client k p Hin Hu').
    - destruct u as [k p t g|k p|m]; cbn [undo_step] in E.
      + destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; discriminate.
      + destruct (relied Σ γ n p) eqn:Hr.
        * exact (Client k p (or_introl eq_refl) Hr).
        * destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; discriminate.
      + destruct (fibers γ m) as [fm|] eqn:Hfm; [|discriminate].
        pose proof (Q n (LRetireChild n) ltac:(cbn; tauto)) as E4.
        cbn [step] in E4; rewrite Hn, Hl, Hfm, Hh in E4; cbn [orb] in E4.
        destruct (disposed fm) eqn:Hd; [|discriminate].
        destruct (is_installed (life fm)) eqn:Hi.
        * exists m, fm; split; [exact Hfm|]; split.
          -- exists f, fm; split; [exact Hn|]; split; [exact Hfm|]; split; [exact Hi|].
             right; rewrite Hl; left; reflexivity.
          -- unfold target; rewrite Hfm, Hd; reflexivity.
        * exfalso.
          destruct (life fm) as [z'| | |] eqn:Hlm; try discriminate.
          pose proof (Q m (LRemove m) ltac:(cbn; tauto)) as E5.
          cbn [step] in E5; rewrite Hfm, Hlm, Hd in E5.
          rewrite (has_child_inactive K_eq_dec Σ prog γ m fm W Hfm) in E5 by (rewrite Hlm; reflexivity).
          discriminate.
  Qed.

  (** ** No deadlock, from the three lemmas *)
  Section Instance.
    Hypothesis Hwf : well_founded (fun c' c => Above c c').

    Theorem no_stuck_unloading (γ : State) :
      WF γ -> Inv2 γ -> quiet K_eq_dec Σ prog γ ->
      forall n f acc w z, fibers γ n = Some f -> life f <> Unloading Σ acc w z.
    Proof.
      intros W I2 Q.
      set (Pn := fun n => exists f acc w z, fibers γ n = Some f /\ life f = Unloading Σ acc w z).
      set (cmp := fun n => match fibers γ n with Some f => Some (fcomp f) | None => None end).
      (* Lift [Above] to [option C] so that [comp] is total. *)
      set (AboveO := fun (a b : option C) =>
             match a, b with Some c, Some c' => Above c c' | _, _ => False end).
      assert (WfO : well_founded (fun b a => AboveO a b)).
      { intros [c|]; [|constructor; intros [y|] []].
        induction (Hwf c) as [c _ IH]; constructor; intros [c'|] HA; [|destruct HA].
        exact (IH c' HA). }
      assert (Hstep : forall n, Pn n -> exists m, Pn m /\ AboveO (cmp n) (cmp m)).
      { intros n (f & acc & w & z & Hn & Hl).
        destruct acc as [|u acc].
        { exfalso; pose proof (Q n (LUnloaded n) ltac:(cbn; tauto)) as E.
          cbn [step] in E; rewrite Hn, Hl in E; discriminate. }
        destruct (blocked_waits γ n f u acc w z W I2 Q Hn Hl) as (m & fm & Hfm & Hw & Ht).
        assert (Hi : is_installed (life fm) = true)
          by (destruct Hw as (f1 & fm1 & _ & Hm1 & Hi1 & _); rewrite Hfm in Hm1; injection Hm1 as <-; exact Hi1).
        destruct (stuck_installed γ m fm Q Hfm Hi Ht) as (acc' & w' & z' & Hlm).
        exists m; split; [exists fm, acc', w', z'; split; assumption|].
        unfold AboveO, cmp; rewrite Hn, Hfm.
        exact (waits_above γ n m W I2 Hw f fm Hn Hfm). }
      intros n f acc w z Hn Hl.
      exact (rank_progress AboveO cmp WfO Pn Hstep n (ex_intro _ f (ex_intro _ acc (ex_intro _ w (ex_intro _ z (conj Hn Hl)))))).
    Qed.

    (** [Progress.quiet_settled], derived from the waiting lemmas. *)
    Theorem quiet_settled_by_waits (γ : State) :
      WF γ -> Inv2 γ -> quiet K_eq_dec Σ prog γ -> settled Σ prog γ.
    Proof.
      intros W I2 Q n f Hn; unfold settled_fiber.
      destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl.
      - destruct (disposed f) eqn:Hd; [|reflexivity].
        pose proof (Q n (LRemove n) ltac:(cbn; tauto)) as E.
        cbn [step] in E; rewrite Hn, Hl, Hd in E.
        rewrite (has_child_inactive K_eq_dec Σ prog γ n f W Hn) in E by (rewrite Hl; reflexivity).
        discriminate.
      - assert (Hd : disposed f = false).
        { destruct (disposed f) eqn:Hd; [|reflexivity].
          pose proof (Q n (LRemove n) ltac:(cbn; tauto)) as E.
          cbn [step] in E; rewrite Hn, Hl, Hd in E.
          rewrite (has_child_inactive K_eq_dec Σ prog γ n f W Hn) in E by (rewrite Hl; reflexivity).
          discriminate. }
        split; [exact Hd|].
        destruct (target γ n) as [w|] eqn:Ht; [|reflexivity].
        pose proof (Q n (LBegin n) ltac:(cbn; tauto)) as E.
        cbn [step] in E; rewrite Hn, Hl, Ht in E; discriminate.
      - exfalso.
        pose proof (Q n (LStep n) ltac:(cbn; tauto)) as E1.
        pose proof (Q n (LDivert n) ltac:(cbn; tauto)) as E2.
        cbn [step] in E1, E2; rewrite Hn, Hl in E1, E2.
        destruct P; cbn [may_step] in E1; try discriminate;
          destruct (target_is K_eq_dec Σ prog γ n w); discriminate.
      - destruct (target γ n) as [w'|] eqn:Ht.
        + destruct (view_eq_dec K_eq_dec w w') as [->|Hne]; [reflexivity|].
          exfalso.
          pose proof (Q n (LLeave n) ltac:(cbn; tauto)) as E.
          cbn [step] in E; rewrite Hn, Hl in E.
          destruct (target_is K_eq_dec Σ prog γ n w) eqn:Et; [|discriminate].
          apply (target_is_spec K_eq_dec Σ prog) in Et; rewrite Ht in Et; congruence.
        + exfalso.
          pose proof (Q n (LLeave n) ltac:(cbn; tauto)) as E.
          cbn [step] in E; rewrite Hn, Hl in E.
          destruct (target_is K_eq_dec Σ prog γ n w) eqn:Et; [|discriminate].
          apply (target_is_spec K_eq_dec Σ prog) in Et; rewrite Ht in Et; discriminate.
      - exact (no_stuck_unloading γ W I2 Q n f acc w z Hn Hl).
    Qed.
  End Instance.
End Waits.
