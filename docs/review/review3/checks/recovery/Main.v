(* Review 3, recovery group: types and assumptions of the main theorems, and
   the relations between the hypotheses of the old and new theorems.
   Reproduce from repo root: coqc -Q theories Cordis docs/review/review3/checks/recovery/Main.v *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Compose Summary
  RecoveryDep RecoveryAfter Reversible RecoveryLPU.
From Cordis Require Import Services.Tiers.
Import ListNotations.
Set Printing Width 160.

About recovery_after.
About recovery_from_init_after.
About summary_recovery_after.
About frozen_recovery.
About listeners_recovery.
About ex_recovery.
About recovery_lpu.
About shadows_agree.
About erase_cofinal.
About Recovery.recovery_from_init.

Print Assumptions recovery_after.
Print Assumptions recovery_from_init_after.
Print Assumptions summary_recovery_after.
Print Assumptions frozen_recovery.
Print Assumptions listeners_recovery.
Print Assumptions ex_recovery.
Print Assumptions ex_not_hind.
Print Assumptions ex_not_hind_dep.
Print Assumptions recovery_lpu.
Print Assumptions shadows_agree.
Print Assumptions Track_step.
Print Assumptions erase_rews.

(* 1. Hind gives HRA: the new shift hypothesis is a consequence of the old one.
   So on services with uniform inverses and programs with bounded bodies and
   complete provision, recovery_from_init_after subsumes recovery_from_init. *)
Section HindHRA.
  Context {K : Type} (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Lemma hind_hra :
    (forall k a b ta tb, CoPair Σ prog k a b -> ta <> tb -> RevertIndep (Σ := Σ) a ta b tb) ->
    forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ), CoPair Σ prog k a b -> ta <> tb ->
      yields (Σ := Σ) a ta g ->
      forall x, After (CoPair Σ prog k a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Proof. intros H k a b ta tb g Hc Ht Hy x _; exact (proj1 (H k a b ta tb Hc Ht g Hy) x). Qed.
End HindHRA.
Print Assumptions hind_hra.

(* 2. Hind does not give HUI: the variable store has no uniform inverses at all. *)
Lemma store_not_uniform (Var Val : Type) (de : forall x y : Var, {x = y} + {x <> y}) (x : Var) (v0 v1 : Val) :
  v0 <> v1 -> ~ UniformInv (VStore Var Val de).
Proof.
  intros Hv H.
  pose proof (H (SetVar Var Val x v0) 0 (fun _ => v0) (fun _ => v1) _ _ _ _ tt tt eq_refl eq_refl) as E.
  specialize (E (fun _ => v0) x); cbn in E; unfold vupd in E.
  destruct (de x x); [exact (Hv E) | contradiction].
Qed.
Print Assumptions store_not_uniform.
