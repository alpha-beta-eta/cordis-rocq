(* C-point: the resume point of [es_done] / [es_deeper] is given by a premise
   ([Tr]/[Corr]), but it is not a free choice: when the service's operations
   are well behaved (the [Hwb] of the recovery tier), two witnesses for the
   same kept accumulator give the same continuation [P] (and the same events).
   So the rule is not wider than "resume at the unique point that produced the
   kept items". Uses [Episode.tr_det] and [Rewind.corr_len]. *)
From Stdlib Require Import List.
From Cordis Require Import Service Calculus Recovery Episode Ext.Rewind.
Import ListNotations.

Section U.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Hypothesis Hwb : forall a t, Recovery.OpUsed Σ prog a -> WellBehaved (Σ := Σ) a t.

  Lemma resume_point_unique (γ : State Σ) (c : C) (w : View) (acc : list (Undo Σ)) evs1 evs2 P1 P2 :
    Tr K_eq_dec Σ prog c (rho K_eq_dec Σ γ w) evs1 P1 -> Corr K_eq_dec Σ prog γ c w acc evs1 ->
    Tr K_eq_dec Σ prog c (rho K_eq_dec Σ γ w) evs2 P2 -> Corr K_eq_dec Σ prog γ c w acc evs2 ->
    evs1 = evs2 /\ P1 = P2.
  Proof.
    intros T1 C1 T2 C2.
    apply (tr_det K_eq_dec Σ prog Hwb c _ _ evs1 evs2 P1 P2 (fun _ _ => eq_refl) T1 T2).
    rewrite <- (corr_len K_eq_dec Σ prog γ c w acc evs1 C1), <- (corr_len K_eq_dec Σ prog γ c w acc evs2 C2).
    reflexivity.
  Qed.
End U.
Print Assumptions resume_point_unique.
