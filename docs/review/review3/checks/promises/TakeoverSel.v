(* DS: takeover with "strictly highest candidate" replaced by "the name
   resolves" (select <> None); by select_top the former implies the latter,
   so this form is at least as strong.  The dependent is bound to the
   selected scope.
   cd keys && coqc -Q ../theories Cordis -Q theories CordisKeys -Q ../errors/theories CordisErr ../docs/review/review3/checks/promises/TakeoverSel.v *)
From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus.
From CordisKeys Require Import Scoped ScopedTerm ScopedProgress Takeover.
Import ListNotations.

Section S.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (xprog : C -> @XComponent N Σ C).
  Variable xrank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', KAbove Σ xprog c c' -> xrank c < xrank c'.
  Hypothesis Hbnd : forall c, xrank c <= Rb.
  Hypothesis kSub : forall c c', KSpawns Σ xprog c c' -> forall y, In y (globals Σ xprog c') -> In y (globals Σ xprog c).

  Theorem takeover_sel γ0 γ1 ls d fd :
    KReachable N_eq_dec Σ xprog γ0 -> krun N_eq_dec Σ xprog γ0 ls = Some γ1 ->
    kquiet N_eq_dec Σ xprog γ1 ->
    fibers Σ γ0 d = Some fd -> parent Σ fd = None -> disposed Σ fd = false -> ~ In (ODispose d) ls ->
    exists fd', fibers Σ γ1 d = Some fd' /\ base (comp Σ fd') = base (comp Σ fd) /\
      scope (comp Σ fd') = scope (comp Σ fd) /\
      ((forall e, life Σ fd' <> Inactive Σ (Some e)) ->
       (forall x, In (Local x) (xdeps Σ (xprog (base (comp Σ fd')))) ->
                  visible Σ γ1 (assoc_or N_eq_dec x (env (comp Σ fd')), x) <> None) ->
       (forall y, In y (globals Σ xprog (base (comp Σ fd'))) -> select N_eq_dec Σ xprog γ1 y <> None) ->
       is_active Σ (life Σ fd') = true /\
       forall y, In y (globals Σ xprog (base (comp Σ fd'))) ->
         assoc N_eq_dec y (sel (comp Σ fd')) = select N_eq_dec Σ xprog γ1 y).
  Proof.
    intros R H Q Hd Hp Hdis Hni.
    destruct (kreach_inv N_eq_dec Σ C_eq_dec xprog γ0 R) as [I0 SP0].
    destruct (root_persists N_eq_dec Σ C_eq_dec xprog γ0 γ1 ls d fd I0 SP0 H Hd Hp Hdis Hni)
      as (fd' & H1 & Eb & Es & _ & _).
    exists fd'; split; [exact H1|split; [exact Eb|split; [exact Es|]]].
    intros Hnf Hloc Hsel.
    exact (quiet_takeover N_eq_dec Σ xprog xrank Rb Hrank Hbnd kSub γ1 d fd'
             (kinv_krun N_eq_dec Σ C_eq_dec xprog γ0 γ1 ls I0 H) Q H1 Hnf Hsel Hloc).
  Qed.
End S.
Print Assumptions takeover_sel.
