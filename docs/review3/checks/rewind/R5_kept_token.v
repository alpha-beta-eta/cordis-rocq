(* The rewind in RewindEx really keeps the operation on key 0: the item
   (key 0, pid 3, token 5) that D holds in [g0] is still held, with the same
   token, at the end [r11] of the rewinding run, while the full reload [s1]
   performed it again (token 8). Only key 1's registration was redone in both. *)
From Stdlib Require Import List.
From Cordis Require Import Service Calculus Ext.Rewind Examples.RewindEx.
Import ListNotations.

Definition sig (u : Undo ΣR) : nat * nat * nat :=
  match u with UOp _ k p t _ => (k, p, t) | _ => (99, 99, 99) end.

Example kept_same_token :
  map sig (acc_of ΣR (life ΣR (fib g0 2)))  = [(1, 4, 6); (0, 3, 5)] /\
  map sig (acc_of ΣR (life ΣR (fib r11 2))) = [(1, 7, 8); (0, 3, 5)] /\
  map sig (acc_of ΣR (life ΣR (fib s1 2)))  = [(1, 7, 9); (0, 3, 8)].
Proof. vm_compute; repeat split; reflexivity. Qed.
