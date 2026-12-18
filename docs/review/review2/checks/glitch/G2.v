From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Preservation Glitch.
Import ListNotations.
Section S.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  (* The closure adds nothing: every Up fact is a single view entry of some fiber. *)
  Lemma up_is_some_view (γ : @State K Σ C) n (k : K) (p : nat) : Up Σ γ n k p ->
    exists m fm, fibers Σ γ m = Some fm /\ In (k, p) (view_of Σ (life Σ fm)).
  Proof. induction 1; eauto. Qed.
  (* P2c's uniqueness from wf_view alone, with no closure reasoning. *)
  Lemma p2c_from_wf_view (γ : @State K Σ C) n m (k : K) p p' :
    WF K_eq_dec Σ prog γ -> Up Σ γ n k p -> Up Σ γ m k p' -> p = p'.
  Proof.
    intros W H1 H2.
    destruct (up_is_some_view _ _ _ _ H1) as (a & fa & Ha & Hia).
    destruct (up_is_some_view _ _ _ _ H2) as (c & fc & Hc & Hic).
    destruct (wf_view _ _ _ _ W a fa k p Ha Hia) as (b1 & Hb1 & Hp1 & _).
    destruct (wf_view _ _ _ _ W c fc k p' Hc Hic) as (b2 & Hb2 & Hp2 & _).
    rewrite Hb1 in Hb2; injection Hb2 as <-; congruence.
  Qed.
End S.
Print Assumptions p2c_from_wf_view.
