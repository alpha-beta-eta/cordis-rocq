(** * Frames on the rewind of RewindEx (Ext/RewindFrames.v)

    The run of [RewindEx.pre] loads [D], which registers on key 0 and then
    on key 1. Its two frames record the programs and outputs of the two
    registrations ([frames_loaded]). [D] then leaves and undoes the
    registration on key 1; the frame left leads to [P3], the program
    [RewindEx.st3] resumes from ([frames_resume]). [frames_inv] is
    [path_run] on that run, and [frames_react] a run with a reaction. *)

From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Prelude Service Calculus Preservation Registry.
From Cordis Require Import Ext.Rewind Ext.RewindFrames Examples.RewindEx.
Import ListNotations.

Local Notation frs := (frs_run Nat.eq_dec ΣR progR (@init nat ΣR Cm)).
Local Notation frz := (@frs0 nat ΣR Cm).

Definition undo1 : list (@Label Cm) := pre ++ [LLeave 2; LUndo 2].

Example frames_state : run_labels Nat.eq_dec ΣR progR (@init nat ΣR Cm) undo1 = Some r2.
Proof. vm_compute; reflexivity. Qed.

Example frames_loaded : map (at_ ΣR) (frs pre frz 2) = [P3; dbody].
Proof. vm_compute; reflexivity. Qed.

Example frames_resume :
  length (frs undo1 frz 2) = 1 /\
  focus ΣR (body ΣR (progR (D true true))) (frs undo1 frz 2) = Some P3.
Proof. vm_compute; split; reflexivity. Qed.

Example frames_inv : FrInv ΣR progR r2 (frs undo1 frz).
Proof. exact (path_run Nat.eq_dec ΣR progR undo1 r2 frames_state). Qed.

(** ** A reaction: the handler's item has a frame at [PDone] *)
Inductive Cr := Main | Hd.
Definition progH (c : Cr) : @Component nat ΣR Cr :=
  match c with
  | Main => mkComponent [] [0] (@PProvide nat ΣR Cr 0 empty_reg PDone) [Hd]
  | Hd => mkComponent [] [] PDone []
  end.
Definition react : list (@Label Cr) := [OInsert Main; LBegin 0; LStep 0; LStep 0; OReact 0 0].

Example frames_react :
  let fr := frs_run Nat.eq_dec ΣR progH (@init nat ΣR Cr) react (@frs0 nat ΣR Cr) in
  map (at_ ΣR) (fr 0) = [PDone; body ΣR (progH Main)] /\
  focus ΣR (body ΣR (progH Main)) (fr 0) = Some PDone /\
  focus ΣR (body ΣR (progH Main)) (tl (fr 0)) = Some PDone.
Proof. vm_compute; repeat split. Qed.
