(* Strengthening checks for RecoveryAfter (review 3, AS items).
   Reproduce from repo root: coqc -Q theories Cordis docs/review/review3/checks/recovery/Strengthen.v *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Recovery Termination Confluence StateInv RecoveryAfter.
Import ListNotations.

Section S.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (body Σ (prog c)).
  Hypothesis Total : forall c k, In k (provs Σ (prog c)) -> AllDoneProv Σ k (body Σ (prog c)).
  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HRA : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ), CoPair Σ prog k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ prog k a) a ta x -> shifted (Σ := Σ) g (run b tb x) (run b tb (g x)).

  Lemma sinv_reach ls (γ : @State K Σ C) :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> SInv K_eq_dec Σ prog Kb γ.
  Proof.
    assert (G : forall ls γ0 γ, SInv K_eq_dec Σ prog Kb γ0 ->
              run_labels K_eq_dec Σ prog γ0 ls = Some γ -> SInv K_eq_dec Σ prog Kb γ).
    { induction ls0 as [|l ls0 IH]; cbn; intros γ0 γ1 S0 H; [congruence|].
      destruct (step K_eq_dec Σ prog γ0 l) as [γ'|] eqn:E; [|discriminate].
      exact (IH γ' γ1 (sinv_step_after K_eq_dec Σ prog Kb HK Total Hwb HUI HRA γ0 γ' l S0 E) H). }
    intros H; exact (G ls _ γ (sinv_init K_eq_dec Σ prog Kb) H).
  Qed.

  (** AS: the general-start form of recovery_exact, from any reachable state
      where n holds nothing pending, under the hypotheses of RecoveryAfter. *)
  Theorem recovery_exact_after n ls0 (γ0 : @State K Σ C) ls γ σ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls0 = Some γ0 ->
    no_pending K_eq_dec Σ n γ0 ->
    shadow_run K_eq_dec Σ prog n γ0 ls (store Σ γ0) = Some (γ, σ) -> no_pending K_eq_dec Σ n γ ->
    forall k, match binds Σ γ k, σ k with
              | Some b, Some s => bst Σ b ≃ s
              | None, None => True
              | _, _ => False
              end.
  Proof.
    intros H0 P0 Hrun P1 k.
    destruct (recovery_after K_eq_dec Σ prog Kb HK Total Hwb HUI HRA n γ0 ls _ γ σ
                (sinv_reach ls0 γ0 H0) (R_store K_eq_dec Σ n γ0 P0) Hrun) as (_ & HR).
    specialize (HR k); unfold Rk, pend in HR.
    destruct (binds Σ γ k) as [b|]; [rewrite P1 in HR|]; exact HR.
  Qed.
End S.
Print Assumptions recovery_exact_after.
