(** * Published contributions: three schedules (docs/extensions/PUBLISH.md, section 4)

    One contribution key [0], provided by component 0 with an empty table;
    every name is public and every priority 0. Each example resolves a name
    twice: from the binding's state (what readers see now) and from the
    contributions of Active fibers ([Ext/Publish.pub_ops]).

    - [clash_raw], [clash_pub]: a load that later fails turns a name another
      Active fiber holds into a conflict until it is undone; it never does so
      in the published table.
    - [teardown], [teardown_held]: the cost. A provider that has left Active
      is held by its dependent, so its contributions are still in the state,
      but they are no longer published.
    - [child_first]: the boundary. A child publishes when it is Active, before
      its parent commits, so what a load spawned may be seen although the
      load then fails. *)

From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Services.Contrib Ext.Publish.
Import ListNotations.

Definition ΣP : Service :=
  Contrib nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec (fun _ => true) (fun _ => 0).

Definition put (tag x v : nat) (P : @Prog nat ΣP nat) : @Prog nat ΣP nat :=
  POp (Σ := ΣP) 0 (Contribute (tag, x, v)) (fun _ => P).

Definition progP (c : nat) : @Component nat ΣP nat :=
  match c with
  | 0 => mkComponent [] [0] (PProvide (Σ := ΣP) 0 [] PDone) []
  | 1 => mkComponent [0] [] (put 1 7 1 PDone) []
  | 2 => mkComponent [0] [] (put 2 7 2 PFail) []
  | 3 => mkComponent [0] [1] (put 3 8 3 (PProvide (Σ := ΣP) 1 [] PDone)) []
  | 4 => mkComponent [1] [] PDone []
  | 5 => mkComponent [0] [] (PSpawn 1 PFail) []
  | _ => mkComponent [] [] PDone []
  end.

Definition runP := run_labels Nat.eq_dec ΣP progP (@init nat ΣP nat).

Definition resolveP (s : list (nat * nat * nat)) (x : nat) : Res nat nat :=
  resolve nat nat nat Nat.eq_dec Nat.eq_dec Nat.eq_dec (fun _ => true) (fun _ => 0) s 0 x.

Definition entries (l : list (Op ΣP)) : list (nat * nat * nat) :=
  flat_map (fun a : COp nat nat nat => match a with Contribute e => [e] | Read _ _ => [] end) l.

Definition raw (o : option (@State nat ΣP nat)) (x : nat) : option (Res nat nat) :=
  match o with
  | Some γ => match binds ΣP γ 0 with Some b => Some (resolveP (bst ΣP b) x) | None => None end
  | None => None
  end.

(** The provider's initial entries are empty here. *)
Definition published (o : option (@State nat ΣP nat)) (x : nat) : option (Res nat nat) :=
  match o with
  | Some γ =>
      match binds ΣP γ 0 with
      | Some b => Some (resolveP (entries (pub_ops Nat.eq_dec ΣP γ 0 (pid ΣP b))) x)
      | None => None
      end
  | None => None
  end.

Definition base : list (@Label nat) := [OInsert 0; LBegin 0; LStep 0; LStep 0].

(** ** A load that fails: fiber 2 is Active on name 7, fiber 4 loads *)
Definition clash := base ++ [OInsert 1; LBegin 2; LStep 2; LStep 2; OInsert 2; LBegin 4; LStep 4].
Definition clash_undone := clash ++ [LStep 4; LUndo 4; LUnloaded 4].

Example clash_raw :
  raw (runP clash) 7 = Some RConflict /\ raw (runP clash_undone) 7 = Some (ROne 1 1).
Proof. split; reflexivity. Qed.

Example clash_pub :
  published (runP clash) 7 = Some (ROne 1 1) /\ published (runP clash_undone) 7 = Some (ROne 1 1).
Proof. split; reflexivity. Qed.

(** ** Teardown: fiber 2 contributes name 8 and provides key 1 to fiber 5 *)
Definition both := base ++ [OInsert 3; LBegin 2; LStep 2; LStep 2; LStep 2; OInsert 4; LBegin 5; LStep 5].
Definition left := both ++ [ODispose 2; LLeave 2].

Example teardown :
  (raw (runP both) 8 = Some (ROne 3 3) /\ published (runP both) 8 = Some (ROne 3 3)) /\
  (raw (runP left) 8 = Some (ROne 3 3) /\ published (runP left) 8 = Some RAbsent).
Proof. repeat split; reflexivity. Qed.

(** The guard blocks the provider's first undo. *)
Example teardown_held : runP (left ++ [LUndo 2]) = None.
Proof. reflexivity. Qed.

(** ** Spawn: fiber 2 spawns fiber 3, which commits first; then 2 fails *)
Definition child := base ++ [OInsert 5; LBegin 2; LStep 2; LBegin 3; LStep 3; LStep 3].

Example child_first :
  published (runP child) 7 = Some (ROne 1 1) /\
  published (runP (child ++ [LStep 2])) 7 = Some (ROne 1 1).
Proof. split; reflexivity. Qed.
