From Stdlib Require Import List PeanoNat.
From Cordis Require Import Calculus ReachFiber ReachSpawn.
(* In ReachSpawn.twice, fiber 4 (the first P, component 3) is created and
   later disposed during run1; it is not allocated at g1. *)
Lemma not_alloc : next ReachSpawn.ΣT ReachSpawn.g1 <= 4. Proof. vm_compute. repeat constructor. Qed.
Lemma turns4 : ReachFiber.turns Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progS 4 ReachSpawn.g1 ReachSpawn.run1 = 2.
Proof. vm_compute. reflexivity. Qed.
Lemma pre4 : ReachFiber.pre_steps Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progS 3 ReachSpawn.g1 ReachSpawn.run1 = 0.
Proof. vm_compute. reflexivity. Qed.
(* So turns <= pre_steps + 1 fails for a fiber created during the run:
   the precondition n < next γ of turns_pre_le / fiber_pre is needed. *)
