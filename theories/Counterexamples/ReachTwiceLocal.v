(** * L4 needs the whole state settled (docs/properties/LOCALITY.md, section 3.2)

    L1 ([Reach.reach_L1_unsettled]) and L5 ([ReachTight.reach_L5]) need
    settledness only inside the reach. L4 ([ReachOnce.reach_L4]) does
    not localize this way: here the start state is unsettled only
    outside the reach of the input, and a fiber in the reach begins
    twice ([twice_local]).

    The instance is [ReachTwice]'s, with the two inputs in the other
    order. From [ReachTwice.g0] (E and A Active), restart [E] first: the
    state [h0] is unsettled ([E] is unloading, [A] still Active against
    the old [E]). The one input at [h0] inserts [D] (fiber 4). Its reach
    is [D] alone ([D] provides nothing and spawns nothing), and [D] is
    not present at [h0], so every fiber of the reach present at [h0] is
    settled. The run [ReachTwice.bad] applies as before: [D] begins
    against the old [A], [A] leaves, [D] diverts, [E] and [A] reload,
    [D] begins again. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination.
From Cordis Require Reach ReachOnce Counterexamples.ReachTwice.
Import ListNotations.

Local Notation ΣT := ReachTwice.ΣT.
Local Notation progT := ReachTwice.progT.
Local Notation ST := (@State nat ΣT nat).
Local Notation stepT := (Calculus.step Nat.eq_dec ΣT progT).
Local Notation runT := (Calculus.run_labels Nat.eq_dec ΣT progT).

(** Restart [E] at [ReachTwice.g0]; then insert [D]. *)
Definition h0 : ST := ReachTwice.get (stepT ReachTwice.g0 (ORestart 0)).
Definition h1 : ST := ReachTwice.get (stepT h0 (OInsert 2)).

Lemma tinv_h0 : TInv Nat.eq_dec ΣT progT 1 h0.
Proof.
  apply (tinv_step Nat.eq_dec ΣT progT 1 ReachTwice.hypT_HK ReachTwice.g0 h0 (ORestart 0)
           ReachTwice.tinv_g0).
  apply ReachTwice.step_get; vm_compute; discriminate.
Qed.

Lemma step_h0 : stepT h0 (OInsert 2) = Some h1.
Proof. apply ReachTwice.step_get; vm_compute; discriminate. Qed.

Lemma tinv_h1 : TInv Nat.eq_dec ΣT progT 1 h1.
Proof. exact (tinv_step Nat.eq_dec ΣT progT 1 ReachTwice.hypT_HK h0 h1 (OInsert 2) tinv_h0 step_h0). Qed.

(** [D]'s component reaches no key: it provides nothing and spawns nothing. *)
Lemma spawnstar_D e : Reach.SpawnStar ΣT progT 2 e -> e = 2.
Proof.
  assert (G : forall c e, Reach.SpawnStar ΣT progT c e -> c = 2 -> e = 2).
  { clear e; induction 1 as [c|c d e _ IH Hs]; intros Ec; [exact Ec|].
    rewrite (IH Ec) in Hs; cbn in Hs; inversion Hs. }
  intros H; exact (G 2 e H eq_refl).
Qed.

Lemma feeds_D d : ~ Reach.FeedsS ΣT progT 2 d.
Proof.
  intros (e & k & Hs & Hp & _); rewrite (spawnstar_D e Hs) in Hp; cbn in Hp; exact Hp.
Qed.

(** The reach of the input is [D] alone. *)
Lemma cone_h1 x : Reach.ConeN ΣT progT h1 (eq (next ΣT h0)) x -> x = 4.
Proof.
  assert (Hn : next ΣT h0 = 4) by (vm_compute; reflexivity).
  induction 1 as [n Hs|m n fm fn _ IH Hm _ Hf|n m fn Hn' Hp _ IH].
  - rewrite Hn in Hs; symmetry; exact Hs.
  - subst m.
    assert (E : fm = mkFiber ΣT 2 None false (Inactive ΣT None))
      by (vm_compute in Hm; injection Hm as <-; reflexivity).
    subst fm; exfalso; exact (feeds_D _ Hf).
  - subst m; exfalso.
    pose proof (wf_names _ _ _ _ (t_wf _ _ _ _ _ tinv_h1) n fn Hn') as Hlt.
    assert (E5 : next ΣT h1 = 5) by (vm_compute; reflexivity); rewrite E5 in Hlt.
    do 5 (destruct n as [|n]; [vm_compute in Hn'; first [discriminate | injection Hn' as <-; cbn in Hp; discriminate]|]); lia.
Qed.

(** One input at [h0], whose reach has no unsettled fiber at [h0]; [h0]
    is unsettled elsewhere; then lifecycle steps only, and fiber 4 ([D],
    in the reach) begins twice. All other hypotheses of [reach_L4] hold
    ([ReachTwice.twice_hyps]: load bound, rank, no spawn). *)
Theorem twice_local :
  TInv Nat.eq_dec ΣT progT 1 h0 /\
  Reach.InputAt ΣT h0 (OInsert 2) (next ΣT h0) /\ stepT h0 (OInsert 2) = Some h1 /\
  (forall x g, Reach.ConeN ΣT progT h1 (eq (next ΣT h0)) x -> fibers ΣT h0 x = Some g ->
     settled_fiber ΣT progT h0 x g) /\
  ~ settled ΣT progT h0 /\
  ReachOnce.Lifecycle ReachTwice.bad /\ runT h1 ReachTwice.bad <> None /\
  ReachOnce.begins 4 ReachTwice.bad = 2.
Proof.
  split; [exact tinv_h0|].
  split; [left; exists 2; split; reflexivity|].
  split; [exact step_h0|].
  split.
  { intros x g Hc Hx; rewrite (cone_h1 x Hc) in Hx; vm_compute in Hx; discriminate. }
  split.
  { intros H.
    assert (E : exists f, fibers ΣT h0 0 = Some f) by (eexists; vm_compute; reflexivity).
    destruct E as (f & Hf); pose proof (H 0 f Hf) as S.
    vm_compute in Hf; injection Hf as <-; vm_compute in S; exact S. }
  split; [apply ReachTwice.lifecycle_of; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|].
  vm_compute; reflexivity.
Qed.
