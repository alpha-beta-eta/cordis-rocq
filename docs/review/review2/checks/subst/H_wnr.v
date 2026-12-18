(* write_no_restart: gamma1 and the cold start gammac agree on [provided] only. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus EventBus.
From Cordis Require Import Examples.WriteNoRestart.
Import ListNotations.
Definition g1 := run_labels Nat.eq_dec _ (prog 1) (match run_labels Nat.eq_dec _ (prog 0) (init _) pre with Some g => g | None => init _ end) rst.
Definition gc := run_labels Nat.eq_dec _ (prog 1) (init _) pre.
Compute option_map (next _) g1.
Compute option_map (next _) gc.
Compute option_map (fun g => option_map (pid _) (binds _ g 0)) g1.
Compute option_map (fun g => option_map (pid _) (binds _ g 0)) gc.
