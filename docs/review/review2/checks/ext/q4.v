From CordisErr Require Import Reconfigure.
(* chg := always true, rep := any function: rep_same holds vacuously, so
   reconfigure_agree is available for any rep, with no world involved. *)
Section T.
Context {K : Type} (Kd : forall x y : K, {x = y} + {x <> y}) (Σ : Cordis.Service.Service) {C : Type}
  (prog : C -> @Cordis.Calculus.Component K Σ C) (rep : C -> C).
Lemma rep_same_vacuous : forall c, (fun _ : C => true) c = false -> rep c = c.
Proof. intros c H; discriminate. Qed.
Check (Reconfigure.reconfigure_agree Kd Σ prog (fun _ => true) rep rep_same_vacuous).
End T.
