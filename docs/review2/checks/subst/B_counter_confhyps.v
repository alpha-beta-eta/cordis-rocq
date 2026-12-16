(* SubstCounter.bare_conclusions: its confluence half assumes ConfHyps Counters Gs.
   Put n has inverse (fun _ => s), which depends on s: UniformInv fails, so ConfHyps is False. *)
From Cordis Require Import Prelude Service Calculus Compose.
From Cordis Require Import Examples.SubstCounter.
Lemma counters_no_confhyps Gs : ~ ConfHyps Counters Gs.
Proof.
  intros H. pose proof (ch_ui _ _ H) as U.
  specialize (U (Put 0) 0 0 1 0 0 (fun _ => 0) (fun _ => 1) 0 1 eq_refl eq_refl 0).
  cbn in U. discriminate.
Qed.
Print Assumptions counters_no_confhyps.
