(* subst_midrun needs the old table related to itself; SubstHandle's RH is not, once d > 0. *)
From Stdlib Require Import List Lia.
From Cordis Require Import Prelude Service Calculus Subst.
From Cordis Require Import Examples.SubstHandle.
Import ListNotations.
Lemma handle_not_self (C : Type) d w : d <> 0 ->
  ~ CompR Handles (RH d) (OH d) (@comp_user C 0 w) (@comp_user C 0 w).
Proof.
  intros Hd (_ & _ & _ & HP). cbn in HP.
  inversion HP as [| | |k s1 s2 P1 P2 Hs HQ|]; subst.
  inversion HQ as [| |k a1 a2 κ1 κ2 Hop Hκ| |]; subst.
  specialize (Hop 0 [] [] eq_refl). cbn in Hop. destruct Hop as (Hx & _).
  cbn in Hx. injection Hx as Hx. lia.
Qed.
Print Assumptions handle_not_self.
