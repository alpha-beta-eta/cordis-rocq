(* D: Explains really generalizes Structured.Blame.  At a settled state,
   under ActiveBinds, a reason for a fiber resting Inactive without failure
   gives a Blame chain (the RUnprovided root cannot occur there).
   coqc -Q theories Cordis docs/review/review3/checks/promises/ExplainBlame.v *)
From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Preservation Progress Structured Explain.
Import ListNotations.
About Blame.
About ActiveBinds.

Section S.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Lemma explains_blame (γ : @State K Σ C) n r :
    settled Σ prog γ -> ActiveBinds Σ prog γ ->
    Explains Σ prog γ n r ->
    (exists f, fibers Σ γ n = Some f /\ life Σ f = Inactive Σ None) ->
    Blame Σ prog γ n.
  Proof.
    intros St AB.
    unfold fdeps, fprovs in *.
    induction 1 as [n f e Hn Hl|n f k Hn Hl Hk Hb Hno|n f k p fp Hn Hl Hk Hb Hp Hin Ha
                   |n f k p fp r Hn Hl Hk Hb Hp Hin Ha Hx IH]; intros (g & Hg & Hlg).
    - rewrite Hn in Hg; injection Hg as <-; congruence.
    - eapply bl_missing; [exact Hn | exact Hk | exact Hno].
    - exfalso; exact (AB p fp k Hp Ha Hin Hb).
    - pose proof (St p fp Hp) as Sp; unfold settled_fiber in Sp.
      destruct (life Σ fp) as [[e|]| | |] eqn:Hlp; try discriminate; try contradiction.
      + eapply bl_failed; [exact Hn | exact Hk | exact Hp | exact Hin | exact Hlp].
      + eapply bl_waits; [exact Hn | exact Hk | exact Hp | exact Hin | exact Hlp | exact (proj2 Sp)
                         | exact (IH (ex_intro _ fp (conj Hp Hlp)))].
  Qed.
End S.
Print Assumptions explains_blame.
