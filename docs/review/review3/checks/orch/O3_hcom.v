(* The header of Escalate.v / EscalateEx.v says the counterexample's table fails the
   confluence tier's HCom; this was not stated in Rocq. It holds. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Recovery.
From Cordis Require Import Ext.EscalateEx.
Import ListNotations.
Module Sch := EscalateEx.Schedule.

Lemma schedule_not_HCom :
  ~ (forall (k : nat) (a b : Op Sch.ΣC) (ta tb : nat),
       CoPair Sch.ΣC Sch.prog k a b -> ta <> tb -> Commute (Σ := Sch.ΣC) a ta b tb).
Proof.
  intros H.
  assert (Cp : CoPair Sch.ΣC Sch.prog 0 Sch.CSet Sch.CCheck).
  { exists 1, 2; split; [apply at_here|]; split; [apply at_here|]. intros k []. }
  specialize (H 0 _ _ 0 1 Cp ltac:(discriminate) 0). cbn in H. exact H.
Qed.
Print Assumptions schedule_not_HCom.
