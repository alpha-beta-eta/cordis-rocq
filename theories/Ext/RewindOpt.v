(** * Local rewind on optional dependencies (edsl/FREER.md 26)

    [Ext/Optional.v] reloads a fiber when the set of its present optional
    keys changes; [Ext/Rewind.v] lets a fiber whose dependency changed undo
    only back past the items that touch it and resume. This file puts the
    two together: when an optional key appears or goes away, a fiber may
    undo part of its items and resume as its component with the new
    presence. It is what rt.js does for [await k] on an optional key [k]
    (and, since 2026-12-24, for any change of an optional key of a
    rewinding fiber), and it proves that this keeps the invariants of
    safety and recovery.

    Model. The base calculus is that of [Ext/Optional.v]: components are
    pairs [(c, S)] of a base component and its present optional keys, read
    by [prog'] with [S] added to the dependencies and the body chosen by
    [S]. Extended steps are
    - [ro_x]: the extended steps of [Ext/Optional.v] ([xstep]): core steps
      of [prog'], [X-Begin] (re-choose the presence, then begin), and the
      move to Unloading when the presence changed;
    - [ro_grow]: a fiber that is unloading after such a move (or after a
      core divert), not failed, a root and not disposed, becomes
      [Loading P acc w'] as
      [(c, present γ c)]: its items are kept, its view is the one its new
      dependencies resolve to now ([resolve]), and the program it resumes
      is given by a premise, as in [Rewind.es_done] and [Catch.cs_catch]:
      a trace [Tr] of the new component reading the new view that produced
      the kept items ([Corr]).

    So [ro_grow] is [Rewind]'s [es_done] followed at once by [es_resume],
    with the component changing between the two as [Optional]'s [X-Begin]
    changes it; the dropped-key component of [Rewind] is not needed,
    because the new view is there when the fiber resumes. The rule does
    not say which items to undo: any stopping point for which the premise
    holds will do. rt.js stops at the first point where no remaining item
    names a changed key, and resumes from the node recorded with the top
    item; that this meets the premise is checked by edsl/test/await.js,
    not proved here. Unlike [Rewind]'s [es_done] ([Ext/RewindResume.v]),
    the premise does not hold of itself, since the body is chosen by the
    presence; [Ext/RewindOptResume.v] decides it by a computation over the
    state ([cresume], [premise_iff]) and gives a sufficient condition
    ([ro_grow_same_body]).

    Statements.
    - Safety. [ro_wf_step], [ro_wf_run]: every extended step keeps [WF];
      nothing is assumed.
    - Recovery. [ro_sinvw_step], [ro_no_trace]: along any extended run
      from an [SInvW] state, [INV] holds: the effect state of every
      binding is the replay of the operations still held. Assumes what
      [StateInv.sinvw_step] assumes, for [prog'].
    - Conservativity. [rorun_x]: every run of [Ext/Optional.v] is an
      extended run.
    - [ro_grow_fresh]: after [ro_grow] the fiber's presence is the
      current one, so [Optional]'s [fresh] holds for it.
    - [ro_grow_empty]: with nothing kept the premises always hold; the
      step is then [Optional]'s reload in one step.
    - [ro_kept_pid]: a kept operation on a key of the new component was
      done under the pid the new view gives it; so items on a key whose
      provider changed, or on an optional key that went away, are not
      kept.

    Until 2026-12-27 [ro_grow] also asked that the fiber provide nothing
    and hold no spawn item; the proof needed neither, as for
    [Catch.cs_catch]: what the new view resolves to is owned by an active
    fiber, and the rewinding one is unloading ([visible_spec]), and
    [Rewind.sw_wf_any] keeps [wf_parent] for kept spawn items. The kept
    provisions and spawn items stay where they are; [Corr] places them in
    the trace.

    Proof. [ro_grow] swaps one fiber's record and keeps its items: the
    swap lemmas of [Ext/Rewind.v] ([sw_wf_any], [sw_item], [sw_acc]) and the
    trace lemmas of [Ext/Catch.v] ([corr_logged], [tr_opat]) apply, the
    new view's obligations coming from [resolve_spec] and [visible_spec].
    The steps of [Ext/Optional.v] are core steps of [prog'], or a core
    [L-Begin] after re-choosing the presence of an inactive fiber, which
    holds nothing ([wf_recomp] for [WF]; [rc_sinvw] here for the rest).

    Not covered. Confluence, termination and liveness of the combination
    (they hold for each extension alone). External failures. A fiber that
    provides or has spawned still reloads completely. *)

From Stdlib Require Import List PeanoNat Bool Lia Sorting.Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  StateInv Episode.
From Cordis Require Ext.Rewind Ext.Catch.
From Cordis Require Import Ext.Optional.
Import ListNotations.

Section RewindOpt.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (xprog : C -> @XComponent K Σ C).

  Local Notation CC := (@Optional.C' K C).
  Local Notation State := (@State K Σ CC).
  Local Notation Fiber := (@Fiber K Σ CC).
  Local Notation Undo := (@Undo K Σ).
  Local Notation View := (@View K).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation prog' := (prog' K_eq_dec Σ xprog).
  Local Notation step := (step K_eq_dec Σ prog').
  Local Notation xstep := (xstep K_eq_dec Σ xprog).
  Local Notation present := (present Σ xprog).
  Local Notation recomp := (recomp Σ xprog).
  Local Notation WF := (WF K_eq_dec Σ prog').
  Local Notation cdeps c := (deps Σ (prog' c)).
  Local Notation cprovs c := (provs Σ (prog' c)).
  Local Notation cbody c := (body Σ (prog' c)).
  Local Notation Tr := (Episode.Tr K_eq_dec Σ prog').
  Local Notation Corr := (Episode.Corr K_eq_dec Σ prog').
  Local Notation rho := (Episode.rho K_eq_dec Σ).

  Definition NoSp (acc : list Undo) : Prop := forall m, ~ In (USpawn Σ m) acc.

  (** The component with the presence of now. *)
  Definition grown (γ : State) (f : Fiber) : CC := (fst (fcomp f), present γ (fst (fcomp f))).

  Inductive ROStep : State -> State -> Prop :=
  | ro_x γ ℓ γ' : xstep γ ℓ = Some γ' -> ROStep γ γ'
  | ro_grow γ n f acc w w' P evs :
      fibers γ n = Some f -> life f = Unloading Σ acc w None -> disposed f = false ->
      parent f = None ->
      resolve Σ γ (cdeps (grown γ f)) = Some w' ->
      Tr (grown γ f) (rho γ w') evs P -> Corr γ (grown γ f) w' acc evs ->
      ROStep γ (set_fiber Σ γ n (mkFiber Σ (grown γ f) None false (Loading Σ P acc w'))).

  Inductive RORun : State -> State -> Prop :=
  | ror_nil γ : RORun γ γ
  | ror_cons γ γ1 γ2 : ROStep γ γ1 -> RORun γ1 γ2 -> RORun γ γ2.

  (** ** Conservativity *)
  Lemma rorun_x γ γ' ls : xrun K_eq_dec Σ xprog γ ls = Some γ' -> RORun γ γ'.
  Proof.
    revert γ; induction ls as [|l ls IH]; cbn; intros γ H.
    - injection H as <-; constructor.
    - destruct (xstep γ l) as [γ1|] eqn:E; [|discriminate].
      exact (ror_cons γ γ1 γ' (ro_x γ l γ1 E) (IH γ1 H)).
  Qed.

  (** With nothing kept, [ro_grow] restarts the body of the new
      component on the new view: [Optional]'s reload ([LUnloaded], then
      [X-Begin]) in one step. So the premises can always be met by undoing
      everything; rt.js stops earlier when it can. *)
  Lemma ro_grow_empty γ n f w w' :
    fibers γ n = Some f -> life f = Unloading Σ [] w None -> disposed f = false ->
    parent f = None ->
    resolve Σ γ (cdeps (grown γ f)) = Some w' ->
    ROStep γ (set_fiber Σ γ n (mkFiber Σ (grown γ f) None false (Loading Σ (cbody (grown γ f)) [] w'))).
  Proof.
    intros Hn Hl Hd Hpar Hw.
    apply (ro_grow γ n f [] w w' _ []); auto.
    - constructor.
    - constructor.
  Qed.

  (** A kept operation on a key the new component depends on must have
      been done under the pid the new view resolves it to ([Corr]): items
      on a key whose provider changed, or on an optional key that went
      away, cannot be kept. *)
  Lemma ro_kept_pid γ c w' acc evs k p t g :
    Corr γ c w' acc evs -> In (UOp Σ k p t g) acc -> kmem K_eq_dec k (cdeps c) = true ->
    lookup_view K_eq_dec k w' = Some p.
  Proof.
    intros H; induction H as [|k' p' t' g' a acc evs H IH Ho Hk|k' p' s acc evs H IH Hi|m c' acc evs H IH Hf];
      intros Hin Hd.
    - destruct Hin.
    - destruct Hin as [E|Hin]; [injection E as -> -> -> ->; rewrite Hd in Hk; exact Hk | exact (IH Hin Hd)].
    - destruct Hin as [E|Hin]; [discriminate | exact (IH Hin Hd)].
    - destruct Hin as [E|Hin]; [discriminate | exact (IH Hin Hd)].
  Qed.

  (** The provided keys do not depend on the presence. *)
  Lemma provs_grown γ f : cprovs (grown γ f) = cprovs (fcomp f).
  Proof. reflexivity. Qed.

  (** ** The grown record *)
  Section Grow.
    Variables (γ : State) (n : nat) (f : Fiber) (acc : list Undo) (w w' : View) (P : @Prog K Σ CC).
    Hypothesis Hn : fibers γ n = Some f.
    Hypothesis Hl : life f = Unloading Σ acc w None.
    Hypothesis Hw : resolve Σ γ (cdeps (grown γ f)) = Some w'.
    Variable evs : list (@Ev K Σ CC).
    Hypothesis Htr : Tr (grown γ f) (rho γ w') evs P.
    Hypothesis Hco : Corr γ (grown γ f) w' acc evs.

    Let f' : Fiber := mkFiber Σ (grown γ f) None false (Loading Σ P acc w').
    Local Notation γ' := (set_fiber Σ γ n f').

    Lemma gr_acc : acc_of (life f') = acc_of (life f).
    Proof. cbn; rewrite Hl; reflexivity. Qed.

    Lemma gr_wf : WF γ -> WF γ'.
    Proof.
      intros W.
      destruct (resolve_spec Σ γ _ w' Hw) as [Hk Hv].
      refine (Rewind.sw_wf_any K_eq_dec Σ prog' γ n f f' Hn gr_acc _ _ _ _ (or_introl eq_refl) W);
        [cbn; rewrite Hl; reflexivity | reflexivity | |].
      - intros k p Hin; cbn in Hin.
        destruct (visible_spec Σ γ k p (Hv k p Hin)) as (b & fo & Hb & Hp & Ho & Ha).
        exists b; repeat split; [exact Hb | exact Hp |].
        (* what is visible is owned by an active fiber, and [f] is unloading *)
        intros E; rewrite E, Hn in Ho; injection Ho as <-; rewrite Hl in Ha; discriminate.
      - intros _; cbn; exact Hk.
    Qed.

    Lemma gr_item : (forall m fm, fibers γ m = Some fm -> GF Σ prog' γ fm) ->
      forall k p t g, In (UOp Σ k p t g) acc ->
      exists a, oplog Σ γ t = Some a /\ OpAt Σ k a (cbody (grown γ f)) /\
        exists s s' o, run a t s = Some (s', g, o).
    Proof.
      intros G k p t g Hin.
      destruct (G n f Hn) as [_ Gi].
      assert (Hu : In (k, p, t, g) (uacc Σ f)) by (unfold uacc; rewrite Hl; apply in_uops; exact Hin).
      destruct (Gi k p t g Hu) as (a & Ha & _ & Hr).
      destruct (Catch.corr_logged K_eq_dec Σ prog' γ _ w' acc evs k p t g Hco Hin) as (a' & Ha' & Hev).
      rewrite Ha in Ha'; injection Ha' as <-.
      exists a; split; [exact Ha|]; split; [exact (Catch.tr_opat K_eq_dec Σ prog' _ _ _ _ k a Htr Hev) | exact Hr].
    Qed.

    Lemma gr_sinvw : SInvW K_eq_dec Σ prog' γ -> SInvW K_eq_dec Σ prog' γ'.
    Proof.
      intros [[W PV] G I].
      assert (Hit := gr_item G).
      split; [split|  |].
      - exact (gr_wf W).
      - split.
        + intros m fm; cbn [set_fiber with_fibers Calculus.fibers Calculus.next]; unfold fupd.
          destruct (Nat.eqb_spec m n) as [->|].
          * intros [= <-]; split.
            -- intros P0 acc0 w0 E; cbn in E; injection E as <- <- <-.
               exact (tr_sub K_eq_dec Σ prog' _ _ _ _ Htr).
            -- intros k p t g Hin; cbn in Hin.
               destruct (proj2 (pv_fib Σ prog' γ PV n f Hn) k p t g) as (Hp & Ht & _); [rewrite Hl; exact Hin|].
               destruct (Hit k p t g Hin) as (a & _ & Hat & s & s' & o & Hr).
               repeat split; [exact Hp | exact Ht |]; exists a, s, s', o; split; [exact Hat | exact Hr].
          * apply (pv_fib Σ prog' γ PV).
        + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
          destruct (Rewind.sw_acc Σ γ n f f' Hn gr_acc m1 f1 H1) as (f10 & H10 & E1 & _).
          destruct (Rewind.sw_acc Σ γ n f f' Hn gr_acc m2 f2 H2) as (f20 & H20 & E2 & _).
          rewrite E1 in I1; rewrite E2 in I2.
          exact (pv_tok Σ prog' γ PV m1 m2 f10 f20 k1 p1 g1 k2 p2 g2 t Hne H10 H20 I1 I2).
      - intros m fm; cbn [set_fiber with_fibers Calculus.fibers]; unfold fupd.
        destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; destruct (G n f Hn) as [So _]; split.
          * unfold uacc in *; rewrite gr_acc; exact So.
          * intros k p t g Hin; unfold uacc in Hin; cbn in Hin; apply in_uops in Hin.
            exact (Hit k p t g Hin).
        + intros Hm; destruct (G m fm Hm) as [So Gi]; split; [exact So | exact Gi].
      - intros k b Hb; destruct (I k b Hb) as (s0 & L & s1 & Hi & [HS HL] & Rp & Es).
        exists s0, L, s1; split; [exact Hi|]; split; [split; [exact HS|]|split; assumption].
        intros a t; split.
        + intros HIn; apply HL in HIn as [Hi1 Ho]; split; [apply (Rewind.sw_item Σ γ n f f' Hn gr_acc); exact Hi1 | exact Ho].
        + intros [Hi1 Ho]; apply HL; split; [apply (Rewind.sw_item Σ γ n f f' Hn gr_acc); exact Hi1 | exact Ho].
    Qed.
  End Grow.

  (** After [ro_grow] the fiber's presence is the presence of now: the
      swap changes no binding and no other fiber, and the fiber is not
      active before (it is unloading) nor after (it is loading), so what
      is visible is unchanged: its own provisions are seen by no one. *)
  Lemma ro_grow_fresh γ n f P acc w' :
    fibers γ n = Some f -> is_active Σ (life f) = false ->
    present (set_fiber Σ γ n (mkFiber Σ (grown γ f) None false (Loading Σ P acc w'))) (fst (fcomp f))
    = present γ (fst (fcomp f)).
  Proof.
    intros Hn Ha; unfold Optional.present; apply filter_ext; intros k.
    unfold is_visible, visible; cbn [set_fiber with_fibers Calculus.fibers Calculus.binds].
    destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
    unfold fupd; destruct (Nat.eqb_spec (owner Σ b) n) as [E|]; [|reflexivity].
    rewrite E, Hn, Ha; reflexivity.
  Qed.

  (** ** Re-choosing the presence of an inactive fiber keeps [SInvW] *)
  Lemma rc_sinvw γ n f :
    fibers γ n = Some f -> is_installed Σ (life f) = false ->
    SInvW K_eq_dec Σ prog' γ -> SInvW K_eq_dec Σ prog' (recomp γ n f).
  Proof.
    intros Hn Hi [[W PV] G I].
    assert (Hacc : acc_of (life f) = []) by (destruct (life f); cbn in Hi; try discriminate; reflexivity).
    set (f' := mkFiber Σ (fst (fcomp f), present γ (fst (fcomp f))) (parent f) (disposed f) (life f)).
    assert (Ha' : acc_of (life f') = acc_of (life f)) by reflexivity.
    split; [split| |].
    - exact (wf_recomp K_eq_dec Σ xprog γ n f W Hn Hi).
    - split.
      + intros m fm; unfold recomp; cbn [set_fiber with_fibers Calculus.fibers Calculus.next]; unfold fupd.
        destruct (Nat.eqb_spec m n) as [->|].
        * intros [= <-]; split.
          -- intros P0 acc0 w0 E; cbn in E; destruct (life f); cbn in Hi; discriminate.
          -- intros k p t g Hin; cbn in Hin; rewrite Hacc in Hin; destruct Hin.
        * apply (pv_fib Σ prog' γ PV).
      + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
        destruct (Rewind.sw_acc Σ γ n f f' Hn Ha' m1 f1 H1) as (f10 & H10 & E1 & _).
        destruct (Rewind.sw_acc Σ γ n f f' Hn Ha' m2 f2 H2) as (f20 & H20 & E2 & _).
        rewrite E1 in I1; rewrite E2 in I2.
        exact (pv_tok Σ prog' γ PV m1 m2 f10 f20 k1 p1 g1 k2 p2 g2 t Hne H10 H20 I1 I2).
    - intros m fm; unfold recomp; cbn [set_fiber with_fibers Calculus.fibers]; unfold fupd.
      destruct (Nat.eqb_spec m n) as [->|].
      + intros [= <-]; split.
        * unfold uacc; cbn; rewrite Hacc; constructor.
        * intros k p t g Hin; unfold uacc in Hin; cbn in Hin; rewrite Hacc in Hin; destruct Hin.
      + intros Hm; destruct (G m fm Hm) as [So Gi]; split; [exact So | exact Gi].
    - intros k b Hb; destruct (I k b Hb) as (s0 & L & s1 & Hi1 & [HS HL] & Rp & Es).
      exists s0, L, s1; split; [exact Hi1|]; split; [split; [exact HS|]|split; assumption].
      intros a t; split.
      + intros HIn; apply HL in HIn as [Hj Ho]; split; [apply (Rewind.sw_item Σ γ n f f' Hn Ha'); exact Hj | exact Ho].
      + intros [Hj Ho]; apply HL; split; [apply (Rewind.sw_item Σ γ n f f' Hn Ha'); exact Hj | exact Ho].
  Qed.

  (** ** Safety *)
  Theorem ro_wf_step γ γ' : WF γ -> ROStep γ γ' -> WF γ'.
  Proof.
    intros W H; destruct H as [γ ℓ γ' H|γ n f acc w w' P evs Hn Hl Hd Hpar Hw Htr Hco].
    - exact (xpreservation K_eq_dec Σ xprog γ γ' ℓ W H).
    - exact (gr_wf γ n f acc w w' P Hn Hl Hw W).
  Qed.

  Corollary ro_wf_run γ γ' : WF γ -> RORun γ γ' -> WF γ'.
  Proof. intros W R; induction R as [|γ γ1 γ2 S R IH]; [exact W | exact (IH (ro_wf_step γ γ1 W S))]. Qed.

  (** ** Recovery *)
  Section Recovery.
    Hypothesis Hwb : forall a t, OpUsed Σ prog' a -> WellBehaved (Σ := Σ) a t.
    Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
      OpUsed Σ prog' a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq g1 g2.
    Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ),
      CoPair Σ prog' k a b -> ta <> tb -> yields a ta g ->
      forall x, After (CoPair Σ prog' k a) a ta x -> shifted_ok g (run b tb x) (run b tb (g x)).

    Theorem ro_sinvw_step γ γ' : SInvW K_eq_dec Σ prog' γ -> ROStep γ γ' -> SInvW K_eq_dec Σ prog' γ'.
    Proof.
      intros S0 H; destruct H as [γ ℓ γ' H|γ n f acc w w' P evs Hn Hl Hd Hpar Hw Htr Hco].
      - destruct (xstep_core K_eq_dec Σ xprog γ γ' ℓ H) as [S|[(n & f & _ & Hn & Hl & S)|(n & S)]].
        + exact (sinvw_step K_eq_dec Σ prog' Hwb HUI HRI γ γ' _ S0 S).
        + apply (sinvw_step K_eq_dec Σ prog' Hwb HUI HRI (recomp γ n f) γ' (LBegin n)); [|exact S].
          apply rc_sinvw; auto; rewrite Hl; reflexivity.
        + exact (sinvw_step K_eq_dec Σ prog' Hwb HUI HRI γ γ' _ S0 S).
      - exact (gr_sinvw γ n f acc w w' P Hn Hl Hw evs Htr Hco S0).
    Qed.

    (** Along any extended run, every binding's state is its initial state
        followed by exactly the operations still held: the items undone
        before a fiber grew leave no trace. *)
    Theorem ro_no_trace γ0 γ : SInvW K_eq_dec Σ prog' γ0 -> RORun γ0 γ -> INV Σ γ.
    Proof.
      intros S0 R.
      assert (G : forall γa γb, RORun γa γb -> SInvW K_eq_dec Σ prog' γa -> SInvW K_eq_dec Σ prog' γb).
      { intros γa γb Rab; induction Rab as [|γa γ1 γ2 S Rab IH]; [auto|].
        intros Sa; exact (IH (ro_sinvw_step γa γ1 Sa S)). }
      exact (sw_inv _ _ _ _ (G _ _ R S0)).
    Qed.
  End Recovery.
End RewindOpt.
