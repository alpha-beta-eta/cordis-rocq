From Stdlib Require Import List PeanoNat RelationClasses.
From Cordis Require Import Prelude Service Calculus.
Import ListNotations.
(* A counter service: the op increments and returns the old value. *)
Definition ΣN : Service :=
  {| St := nat; st_eq := eq; st_eq_equiv := @eq_equivalence nat; Op := unit; Out := nat;
     run := fun _ _ s => Some (S s, pred, s) |}.
(* 0 = P provides key 0 at 0.  1 = A reads key 0 once, becomes Active only
   if it read 1.  2 = B increments key 0, then fails. *)
Definition progN (c : nat) : @Component nat ΣN nat :=
  match c with
  | 0 => mkComponent [] [0] (PProvide 0 (0 : St ΣN) PDone) []
  | 1 => mkComponent [0] [] (POp 0 (tt : Op ΣN) (fun o => if Nat.eqb o 1 then PDone else PFail)) []
  | 2 => mkComponent [0] [] (POp 0 (tt : Op ΣN) (fun _ => PFail)) []
  | _ => mkComponent [] [] PDone []
  end.
Notation runN := (run_labels Nat.eq_dec ΣN progN).
Definition pre : list (@Label nat) := [OInsert 0; LBegin 0; LStep 0; LStep 0; OInsert 2; OInsert 1].
Eval vm_compute in (match runN (@init nat ΣN nat) pre with Some g => Some (names ΣN g, next ΣN g) | None => None end).
Definition sched : list (@Label nat) :=
  [LBegin 2; LStep 2; LBegin 3; LStep 3; LStep 3; LStep 2; LUndo 2; LUnloaded 2].
Definition tag (o : option (@State nat ΣN nat)) (n : nat) : nat :=
  match o with Some g => match fibers ΣN g n with
    | Some f => match life ΣN f with Inactive _ None => 1 | Inactive _ (Some _) => 5
                | Loading _ _ _ _ => 2 | Active _ _ _ => 3 | Unloading _ _ _ _ => 4 end
    | None => 0 end | None => 9 end.
(* A becomes Active only if its operation returned 1, i.e. it read B's write;
   B then fails and its write is undone: A committed on an aborted write. *)
Lemma reads_uncommitted :
  tag (runN (@init nat ΣN nat) pre) 3 = 1 /\
  tag (runN (@init nat ΣN nat) (pre ++ sched)) 3 = 3 /\
  tag (runN (@init nat ΣN nat) (pre ++ sched)) 2 = 5 /\
  match runN (@init nat ΣN nat) (pre ++ sched) with
  | Some g => option_map (bst ΣN) (binds ΣN g 0) = Some 1 | None => False end.
Proof. vm_compute. repeat split. Qed.
Print Assumptions reads_uncommitted.
