(* A Rocq stage example. Replace the counter with a port of the target slice.
   This file proves its own implementation. It does not prove a source-language port.
   Compile with stage-rocq.toml. See references/rocq.md for the trust boundary. *)
From Corelib Require Import extraction.Extraction extraction.ExtrOcamlBasic.
Local Open Scope list_scope.
Local Notation "[]" := nil.
Local Notation "[ x ; .. ; y ]" := (cons x .. (cons y nil) ..).

Inductive operation := Add | Clear.
Record state := { count : nat; history : list operation }.
Definition initial : state := {| count := 0; history := [] |}.

(* Independent replay: the count since the most recent Clear. *)
Fixpoint replay (ops : list operation) : nat :=
  match ops with
  | [] => 0
  | Add :: rest => S (replay rest)
  | Clear :: _ => 0
  end.
Definition invariant (s : state) : Prop := count s = replay (history s).

Definition step (s : state) (op : operation) : state :=
  {| count := match op with Add => S (count s) | Clear => 0 end;
     history := op :: history s |}.

(* Obligation 1: a concrete constructor, without inconsistent premises. *)
Lemma construction_control : invariant initial.
Proof. reflexivity. Qed.

(* Obligations 2 and 3: invariant preservation and the operation result. *)
Lemma step_correct : forall s op,
  invariant s ->
  invariant (step s op) /\
  count (step s op) = match op with Add => S (count s) | Clear => 0 end.
Proof.
  intros s op H. destruct op; split; unfold invariant in *; cbn in *;
    try rewrite H; reflexivity.
Qed.

Fixpoint run (ops : list operation) (s : state) : state :=
  match ops with
  | [] => s
  | op :: rest => run rest (step s op)
  end.

Fixpoint reference_run (ops : list operation) (past : list operation) : list operation :=
  match ops with
  | [] => past
  | op :: rest => reference_run rest (op :: past)
  end.

(* Obligation 4: all finite lists, with the next call's premise preserved. *)
Theorem run_trace : forall ops s,
  invariant s ->
  invariant (run ops s) /\
  history (run ops s) = reference_run ops (history s).
Proof.
  induction ops as [|op rest IH]; intros s H.
  - cbn. split; [exact H | reflexivity].
  - cbn. apply IH. apply (proj1 (step_correct s op H)).
Qed.

Corollary from_initial : forall ops,
  count (run ops initial) = replay (reference_run ops []).
Proof.
  intro ops. destruct (run_trace ops initial construction_control) as [Hinv Hhist].
  unfold invariant in Hinv. rewrite Hhist in Hinv. exact Hinv.
Qed.

(* This reduction checks the pure witness in the kernel. The OCaml driver also runs it. *)
Definition witness : nat := count (run [Add; Add; Clear; Add] initial).
Example witness_correct : witness = 1.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions construction_control.
Print Assumptions run_trace.
Print Assumptions from_initial.

Extraction Language OCaml.
Extraction "stage.ml" initial step run witness.
