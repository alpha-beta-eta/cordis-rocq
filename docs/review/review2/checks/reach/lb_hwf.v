From Stdlib Require Import Arith Wf_nat Wellfounded Lia.
From Cordis Require Import Calculus Progress ReachCost.

(* 1. The ReachCost bound depends on the global rank bound Rb even when the
   reach has fibers at rank 0 only: c r = 0 for r >= 1. *)
Definition c1 (r : nat) : nat := if Nat.eqb r 0 then 1 else 0.
(* Kb = 0, A = 0, so M = 24 *)
Lemma lb_rb0 : ReachCost.Lb 0 0 c1 1 = 24. Proof. vm_compute. reflexivity. Qed.
Lemma lb_rb1 : ReachCost.Lb 0 0 c1 2 = 13848. Proof. vm_compute. reflexivity. Qed.
(* Rb = 2: Lb 3 = 13848 + 13848*24*13848, about 4.6e9 *)
Lemma lb_step c r : ReachCost.Lb 0 0 c (S r) >= ReachCost.Lb 0 0 c r * 24 * ReachCost.Lb 0 0 c r.
Proof. cbn [ReachCost.Lb]. unfold ReachCost.M. nia. Qed.

(* 2. ReachTight's Hwf follows from Hrank. *)
Section Hwf.
  Context {K : Type} (Σ : Service.Service) {C : Type} (prog : C -> @Component K Σ C).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Variable Rb : nat.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  (* Hwf is upward well-foundedness; it follows from Hrank with a rank bound. *)
  Lemma hwf_from_rank : well_founded (fun c' c => Above Σ prog c c').
  Proof.
    apply (wf_incl _ _ (ltof C (fun c => Rb - rank c))).
    - intros x y H; unfold ltof; pose proof (Hrank _ _ H); pose proof (Hbnd x); lia.
    - exact (well_founded_ltof C _).
  Qed.
End Hwf.
Print Assumptions hwf_from_rank.
