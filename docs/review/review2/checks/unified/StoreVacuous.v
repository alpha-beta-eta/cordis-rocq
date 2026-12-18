From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Summary Compose.
From Cordis Require Tiers Unified.
Import ListNotations.

(* Over a variable store, the unified Contract fails for every catalog,
   even the empty one; recovery alone (Revertible + Covers) holds there. *)
Definition VS := Tiers.VStore nat nat Nat.eq_dec.
Lemma store_contract_false (C : Type) (prog : C -> @Component nat VS C) G Kb rank Rb :
  ~ Unified.Contract VS prog G Kb rank Rb.
Proof.
  intros H. exact (Tiers.store_not_confluent nat nat Nat.eq_dec 0 0 1 ltac:(discriminate) G (Unified.ct_conf _ _ _ _ _ _ H)).
Qed.

(* the empty catalog over the store still meets the recovery tier *)
Definition empty (c : Empty_set) : @Component nat VS Empty_set := match c with end.
Lemma empty_recovery_tier : Revertible VS (Tiers.var_tier nat nat) /\ Covers VS empty (fun _ _ => False).
Proof.
  split; [exact (Tiers.store_revertible nat nat Nat.eq_dec)|].
  intros k a b (c & _). destruct c.
Qed.
Print Assumptions store_contract_false.
