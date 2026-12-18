From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus EventBus Events EventsOrder EventsSurv.
From Cordis Require Dynamic.
Import ListNotations.
About begin_any_order.
About emit_order.
About emit_survival_quiet.
About emit_exact.
About hook_exact.
Print Assumptions emit_survival_quiet.
(* emit_fifo is counter monotonicity: it holds for any two runs, nothing about emits. *)
Section F.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Lemma run_next_mono (γ γ' : @State K Σ C) ls :
    run_labels K_eq_dec Σ prog γ ls = Some γ' -> next Σ γ <= next Σ γ'.
  Proof.
    revert γ; induction ls as [|l ls IH]; cbn; intros γ H; [injection H as <-; lia|].
    destruct (step K_eq_dec Σ prog γ l) as [g|] eqn:Hs; [|discriminate].
    pose proof (Dynamic.step_next K_eq_dec Σ prog γ g l Hs). specialize (IH g H). lia.
  Qed.
  Lemma fifo_any (γ1 γ1' γ2 γ2' : @State K Σ C) l1 ls l2 x y :
    run_labels K_eq_dec Σ prog γ1 l1 = Some γ1' -> run_labels K_eq_dec Σ prog γ1' ls = Some γ2 ->
    run_labels K_eq_dec Σ prog γ2 l2 = Some γ2' ->
    next Σ γ1 <= x < next Σ γ1' -> next Σ γ2 <= y < next Σ γ2' -> x < y.
  Proof. intros _ H _ ? ?; pose proof (run_next_mono _ _ _ H); lia. Qed.
End F.
