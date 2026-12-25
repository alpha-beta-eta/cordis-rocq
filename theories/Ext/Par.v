(** * Concurrency inside a fiber (edsl/FREER.md 25)

    A loading program may run branches side by side, [par A B]: the
    runtime interleaves their instructions on one undo stack, and while
    one branch waits for an external answer the others go on. Which
    interleaving a load takes depends on the schedule and on when answers
    arrive, so it is not a function of the program. But each load takes
    one: the instructions it runs, in the order they take effect, are the
    run of a sequential program, the interleaving. This file adds to the
    calculus the one step that this needs and proves that it keeps the
    invariants of safety and recovery.

    Model. A relation [sib c c'] says that [c'] is another interleaving of
    the same plugin as [c] ([Hsprovs]: same provided keys). [ps_pick] lets
    an inactive fiber take any sibling, a root or a child (which keeps its
    parent), a provider or not; the load that follows is an ordinary core
    load of that component. Since a load fixes its
    interleaving only as it goes, the pick is read with hindsight: given a
    runtime load, the interleaving is the order of the instructions it ran
    and the answers it landed, and the pick before its begin is that
    component. [Ext/Catch.v]'s [cs_home] is the special case of one fixed
    sibling.

    What the runtime does to make that reading hold, and which this file
    therefore does not state, is checked against it by a difftest
    (edsl/test/par.js: the log of a load with random choices of branch
    and random answer times, against the sequential program of the
    interleaving it took):
    - An instruction takes effect at one step of its branch; an external
      answer or an asynchronous acquisition at the step it lands. Neither
      reads the view or the bindings, so issuing it earlier changes nothing.
    - A branch that fails stops; no branch starts a new instruction; the
      answers still in flight land; then the load fails. So the failing
      instruction comes after those landings in the interleaving, and an
      answer that lands failing after it is dropped (its instruction comes
      after the failure and never ran).
    - When the view changes, the load diverts after its in-flight answers
      land, as a load without branches does.
    - Interleaving runs in every fiber, roots, children and providers,
      in rt.js and in the fork's @cordisjs/freer (edsl/FREER.md 34.3);
      [ps_pick] applies to any inactive fiber. A [par] nested in a branch
      runs its branches one after another, a fixed sibling. The difftest
      above runs its programs as roots, providers and children. A choice
      point inside a branch is a program failure.
      Rewinding never resumes inside a branch: [Ext/Rewind.v]'s resumption
      point there would be one branch's position only.

    Statements.
    - Safety. [par_wf_step], [par_wf_run]: every extended step keeps [WF].
    - Recovery. [par_sinvw_step], [par_no_trace]: along any extended run
      from an [SInvW] state, [INV] holds. Assumes what
      [StateInv.sinvw_step] assumes.
    - Conservativity. [prun_core]: every core run is an extended run.

    Proof. A pick changes the record of a fiber that holds nothing: no
    item, no view, no binding. The swap lemmas of [Ext/Rewind.v] apply as
    in [Ext/Catch.v]'s [Home] section, with [sw_wf_par] for a record that
    keeps its parent: the parent's accumulator, which holds the child's
    [USpawn], is untouched.

    Not covered. Termination and confluence: they are about a fixed
    component, and a pick changes it; a picking run is a core run between
    picks. Which interleavings a plugin has is a property of the front
    ends and the runtime, not of this file. *)

From Stdlib Require Import List PeanoNat Bool Lia Sorting.Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Recovery
  Termination StateInv Episode.
From Cordis Require Ext.Rewind.
Import ListNotations.

Section Par.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cprovs c := (provs Σ (prog c)).

  (** ** Siblings: other interleavings of the same plugin *)
  Variable sib : C -> C -> Prop.
  Hypothesis Hsprovs : forall c c', sib c c' -> cprovs c' = cprovs c.

  Inductive PStep : State -> State -> Prop :=
  | ps_core γ ℓ γ' : step γ ℓ = Some γ' -> PStep γ γ'
  | ps_pick γ n f c z :
      fibers γ n = Some f -> life f = Inactive Σ z -> sib (fcomp f) c ->
      PStep γ (set_fiber Σ γ n (mkFiber Σ c (parent f) (disposed f) (Inactive Σ z))).

  Inductive PRun : State -> State -> Prop :=
  | pr_nil γ : PRun γ γ
  | pr_cons γ γ1 γ2 : PStep γ γ1 -> PRun γ1 γ2 -> PRun γ γ2.

  (** ** Conservativity *)
  Lemma prun_core γ γ' ls : run_labels K_eq_dec Σ prog γ ls = Some γ' -> PRun γ γ'.
  Proof.
    revert γ; induction ls as [|l ls IH]; cbn; intros γ H.
    - injection H as <-; constructor.
    - destruct (step γ l) as [γ1|] eqn:E; [|discriminate].
      exact (pr_cons γ γ1 γ' (ps_core γ l γ1 E) (IH γ1 H)).
  Qed.

  (** ** The picked record *)
  Section Pick.
    Variables (γ : State) (n : nat) (f : Fiber) (c : C) (z : option Err).
    Hypothesis Hn : fibers γ n = Some f.
    Hypothesis Hl : life f = Inactive Σ z.
    Hypothesis Hc : cprovs c = cprovs (fcomp f).

    Let f' : Fiber := mkFiber Σ c (parent f) (disposed f) (Inactive Σ z).
    Local Notation γ' := (set_fiber Σ γ n f').

    Lemma pk_acc : acc_of (life f') = acc_of (life f).
    Proof. cbn; rewrite Hl; reflexivity. Qed.

    Lemma pk_nosp : forall m, ~ In (USpawn Σ m) (acc_of (life f)).
    Proof. rewrite Hl; intros m []. Qed.

    Lemma pk_wf : WF γ -> WF γ'.
    Proof.
      intros W.
      refine (Rewind.sw_wf_par K_eq_dec Σ prog γ n f f' Hn pk_acc _ _ pk_nosp _ _ (or_intror eq_refl) W);
        [cbn; rewrite Hl; reflexivity | cbn; exact Hc
        | intros k p []| cbn; discriminate].
    Qed.

    Lemma pk_sinvw : SInvW K_eq_dec Σ prog γ -> SInvW K_eq_dec Σ prog γ'.
    Proof.
      intros [[W PV] G I].
      split; [split| |].
      - exact (pk_wf W).
      - split.
        + intros m fm; cbn [set_fiber with_fibers Calculus.fibers Calculus.next]; unfold fupd.
          destruct (Nat.eqb_spec m n) as [->|].
          * intros [= <-]; split; [intros P0 acc0 w0 E; discriminate | intros k p t g []].
          * apply (pv_fib Σ prog γ PV).
        + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
          destruct (Rewind.sw_acc Σ γ n f f' Hn pk_acc m1 f1 H1) as (f10 & H10 & E1 & _).
          destruct (Rewind.sw_acc Σ γ n f f' Hn pk_acc m2 f2 H2) as (f20 & H20 & E2 & _).
          rewrite E1 in I1; rewrite E2 in I2.
          exact (pv_tok Σ prog γ PV m1 m2 f10 f20 k1 p1 g1 k2 p2 g2 t Hne H10 H20 I1 I2).
      - intros m fm; cbn [set_fiber with_fibers Calculus.fibers]; unfold fupd.
        destruct (Nat.eqb_spec m n) as [->|].
        + intros [= <-]; split; [constructor | intros k p t g []].
        + intros Hm; destruct (G m fm Hm) as [So Gi]; split; [exact So | exact Gi].
      - intros k b Hb; destruct (I k b Hb) as (s0 & L & s1 & Hi & [HS HL] & Rp & Es).
        exists s0, L, s1; split; [exact Hi|]; split; [split; [exact HS|]|split; assumption].
        intros a t; split.
        + intros HIn; apply HL in HIn as [Hi1 Ho]; split; [apply (Rewind.sw_item Σ γ n f f' Hn pk_acc); exact Hi1 | exact Ho].
        + intros [Hi1 Ho]; apply HL; split; [apply (Rewind.sw_item Σ γ n f f' Hn pk_acc); exact Hi1 | exact Ho].
    Qed.
  End Pick.

  (** ** Safety *)
  Theorem par_wf_step γ γ' : WF γ -> PStep γ γ' -> WF γ'.
  Proof.
    intros W H; destruct H as [γ ℓ γ' H|γ n f c z Hn Hl Hs].
    - exact (preservation K_eq_dec Σ prog γ γ' ℓ W H).
    - exact (pk_wf γ n f c z Hn Hl (Hsprovs _ _ Hs) W).
  Qed.

  Corollary par_wf_run γ γ' : WF γ -> PRun γ γ' -> WF γ'.
  Proof. intros W R; induction R as [|γ γ1 γ2 S R IH]; [exact W | exact (IH (par_wf_step γ γ1 W S))]. Qed.

  (** ** Recovery *)
  Section Recovery.
    Hypothesis Hwb : forall a t, OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t.
    Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
      OpUsed Σ prog a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq g1 g2.
    Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ),
      CoPair Σ prog k a b -> ta <> tb -> yields a ta g ->
      forall x, After (CoPair Σ prog k a) a ta x -> shifted_ok g (run b tb x) (run b tb (g x)).

    Theorem par_sinvw_step γ γ' : SInvW K_eq_dec Σ prog γ -> PStep γ γ' -> SInvW K_eq_dec Σ prog γ'.
    Proof.
      intros S0 H; destruct H as [γ ℓ γ' H|γ n f c z Hn Hl Hs].
      - exact (sinvw_step K_eq_dec Σ prog Hwb HUI HRI γ γ' ℓ S0 H).
      - exact (pk_sinvw γ n f c z Hn Hl (Hsprovs _ _ Hs) S0).
    Qed.

    (** Along any extended run, every binding's state is its initial state
        followed by exactly the operations still held. *)
    Theorem par_no_trace γ0 γ : SInvW K_eq_dec Σ prog γ0 -> PRun γ0 γ -> INV Σ γ.
    Proof.
      intros S0 R.
      assert (G : forall γa γb, PRun γa γb -> SInvW K_eq_dec Σ prog γa -> SInvW K_eq_dec Σ prog γb).
      { intros γa γb Rab; induction Rab as [|γa γ1 γ2 S Rab IH]; [auto|].
        intros Sa; exact (IH (par_sinvw_step γa γ1 Sa S)). }
      exact (sw_inv _ _ _ _ (G _ _ R S0)).
    Qed.
  End Recovery.
End Par.

