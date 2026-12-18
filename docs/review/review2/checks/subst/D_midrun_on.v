(* Positive check: subst_midrun's two hypotheses (old table self-related, rows related)
   are met by genuinely different tables: SubstOn's append -> prepend rewrite, under
   R = st_eq (permutation) and O = eq, for ANY old table over the listener service. *)
From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Subst Listeners.
From Cordis Require Import Examples.SubstOn.
Import ListNotations.
Section D.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Cb : Type) (cb_eq_dec : forall x y : Cb, {x = y} + {x <> y}).
  Context {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Local Notation L := (Listeners Cb cb_eq_dec).
  Local Notation RK := (fun _ : K => @st_eq L).
  Local Notation OK := (fun _ : K => @eq (Out L)).

  Lemma all_pub k : Pub L RK OK k.
  Proof. apply uniform_pub; [intros; reflexivity | apply wb_opr, listeners_well_behaved]. Qed.

  Theorem midrun_prepend (prog : C -> @Component K L C) c0 :
    let c' := mkComponent (deps L (prog c0)) (provs L (prog c0))
                          (prepend_all Cb cb_eq_dec (body L (prog c0))) (reacts L (prog c0)) in
    let prog' := fun c => if C_eq_dec c c0 then c' else prog c in
    forall ls1 ls2 γ, run_labels K_eq_dec L prog (@init K L C) ls1 = Some γ ->
      optR (Rel L RK OK) (run_labels K_eq_dec L prog (@init K L C) (ls1 ++ ls2))
                         (run_labels K_eq_dec L prog' γ ls2).
  Proof.
    intros c' prog'; apply subst_midrun.
    - intros c; apply compr_refl, onkeys_all, all_pub.
    - intros c; unfold prog'; destruct (C_eq_dec c c0) as [->|].
      + repeat split; cbn; [reflexivity..|]. apply prepend_all_rel.
      + apply compr_refl, onkeys_all, all_pub.
  Qed.
End D.
Print Assumptions midrun_prepend.
