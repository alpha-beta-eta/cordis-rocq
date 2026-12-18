(* upgrade_rollback compares two runs of the SAME compiled input list: a rejected upgrade
   is dropped by the compiler before it reaches the calculus.  survivors_ok is unconditional. *)
From Stdlib Require Import List.
From Cordis Require Import Ext.Reload.
Import ListNotations.
Section G.
  Context {C0 D : Type} (ok : C0 -> D -> bool).
  Lemma rejected_same_inputs ins p j c d c' τ :
    nth_error (utab ok ins) p = Some (Some (j, c, d)) -> ok c' (τ d) = false ->
    compile ok (ins ++ [UUpg p c' τ]) = compile ok ins.
  Proof.
    unfold compile, utab, cfold; rewrite fold_left_app; cbn [fold_left].
    destruct (fold_left (cstep ok) ins ([], 0, [])) as [[tab m] out]; cbn.
    intros E Ko; rewrite E, Ko; reflexivity.
  Qed.
End G.
About survivors_ok.
Print Assumptions rejected_same_inputs.
