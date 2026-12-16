From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Glitch GlitchFresh ReachTwice.
Import ListNotations.
(* Fresh is not trivial: in ReachTwice's bad schedule D (fiber 4) begins
   against a view that is not Fresh. *)
Lemma twice_not_fresh :
  target ΣT progT g2 4 = Some [(1, 3)] /\ stepT g2 (LBegin 4) <> None /\
  ~ Fresh ΣT progT g2 [(1, 3)].
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
  intros H. destruct (H 1 3 (or_introl (or_introl eq_refl))) as [Hv _].
  vm_compute in Hv. (* visible: owner A Active, so visible holds; look at target *)
  destruct (H 1 3 (or_introl (or_introl eq_refl))) as [_ (b & fo & Hb & Hp & Hfo & Ha & Ht)].
  vm_compute in Hb. injection Hb as <-. vm_compute in Ht. discriminate.
Qed.
Print Assumptions twice_not_fresh.
