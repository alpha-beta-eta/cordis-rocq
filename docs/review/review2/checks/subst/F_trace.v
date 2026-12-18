(* TraceR drops EVERY LStep / LUndo label on either side, not only those of skipped steps:
   the label correspondence in subst_skip constrains only the other labels. *)
From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus SubstSkip.
Import ListNotations.
Section F.
  Context {C : Type} (c : C).
  Definition emptyβ : nat -> nat -> Prop := fun _ _ => False.
  Lemma trace_loose :
    TraceR emptyβ [LStep 0; LUndo 0; LStep 0; LStep 0] (@nil (@Label C)) /\
    TraceR emptyβ [OInsert c; LStep 0] [OInsert c; LUndo 5; LUndo 6; LStep 9].
  Proof.
    split.
    - repeat (apply TR_L; [eexists; first [left; reflexivity | right; reflexivity]|]); constructor.
    - apply TR_ext; [reflexivity|].
      apply TR_L; [eexists; left; reflexivity|].
      repeat (apply TR_R; [eexists; first [left; reflexivity | right; reflexivity]|]); constructor.
  Qed.
End F.
Print Assumptions trace_loose.
