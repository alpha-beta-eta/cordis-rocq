(* DS: the strengthened form of recover_auto.  At a settled state, a
   fiber that has not failed is Active exactly when every key it declares
   is visible (bound, owner Active).  No CInv0 (so no bound Kb and no
   complete provision), no rank, no WF.  For a root of an orchestrated
   execution, root_stays adds "same name, same component".
   coqc -Q theories Cordis docs/review/review3/checks/promises/RecoverVisible.v *)
From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Progress Confluence ReactSurv FailAbsent
  Dynamic Explain.
Import ListNotations.

Section S.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Lemma active_iff_visible (γ : @State K Σ C) n f :
    settled Σ prog γ -> fibers Σ γ n = Some f -> failedb Σ f = false ->
    (is_active Σ (life Σ f) = true <->
     forall k, In k (deps Σ (prog (comp Σ f))) -> exists p, visible Σ γ k = Some p).
  Proof.
    intros St Hn NF.
    destruct (settled_shape_nf Σ prog γ n f St Hn NF) as [Hd [[Hl Ht]|(acc & w & Hl & Ht)]].
    - split; [rewrite Hl; discriminate|].
      intros Hv; destruct (Confluence.resolve_some Σ γ _ Hv) as [w Hw].
      unfold Calculus.target in Ht; rewrite Hn, Hd in Ht; congruence.
    - split; [intros _|rewrite Hl; reflexivity].
      intros k Hk; unfold Calculus.target in Ht; rewrite Hn, Hd in Ht.
      exact (ReactSurv.resolve_some Σ γ _ w k Ht Hk).
  Qed.

  Theorem recover_visible ins (γ : @State K Σ C) rs i n :
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs -> settled Σ prog γ ->
    nth_error rs i = Some n -> ~ In (IDis i) ins ->
    exists f, fibers Σ γ n = Some f /\ nth_error (icomps ins) i = Some (comp Σ f) /\
      (failedb Σ f = false ->
       (is_active Σ (life Σ f) = true <->
        forall k, In k (deps Σ (prog (comp Σ f))) -> exists p, visible Σ γ k = Some p)).
  Proof.
    intros R St Hi Hd.
    destruct (root_stays K_eq_dec Σ prog ins γ rs i n R Hi Hd) as (f & Hf & _ & Hc & _).
    exists f; split; [exact Hf|split; [exact Hc|]].
    intros NF; exact (active_iff_visible γ n f St Hf NF).
  Qed.
End S.

Print Assumptions recover_visible.
