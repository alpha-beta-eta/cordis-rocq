(** * Strict currency with spawn, for patient schedules (Fresh, P2 of docs/PROPERTIES.md)

    [GlitchFresh.v] proves Fresh after one input at a settled state,
    without spawn: a fiber begins, and activates, only against a view
    whose whole upstream is current. With spawn that argument is gone,
    and so is L4 for arbitrary schedules ([ReachSpawn.v]). For patient
    schedules ([ReachPatient.Patient]: [L-Begin] only where no other
    lifecycle step applies) both come back, spawn allowed, from any state
    meeting [TInv] and whatever inputs are in flight:

    - [fresh_begin_patient]: where a patient run begins a fiber, nothing
      is Loading or Unloading and every Active fiber agrees with its
      target ([ReachPatient.stuck_pinv]), which is [ActCur]; so the view
      it begins against is fresh ([GlitchFresh.fresh_of]).
    - [fresh_done_patient]: once a patient run has begun anything, the
      invariant [ReachPatient.PInv] holds at every later state
      ([pinv_after_begin]), and it includes [ActCur]; so a fiber that
      began in the run activates against a fresh view. The hypothesis
      that the fiber began in the run is needed: a load already in flight
      at the start may finish against an upstream that has since moved. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination Glitch
  GlitchFresh.
From Cordis Require ReachOnce ReachExists ReachPatient.
Import ListNotations.

Section GlitchPatient.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation target := (target Σ prog).
  Local Notation Lifecycle := (@ReachOnce.Lifecycle C).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (body Σ (prog c)).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).
  Local Notation PInv := (ReachPatient.PInv K_eq_dec Σ prog Kb).
  Local Notation Patient := (ReachPatient.Patient K_eq_dec Σ prog).

  Lemma patient_app (γ γ1 : State) ls l2 :
    Patient γ (ls ++ l2) -> run_labels γ ls = Some γ1 -> Patient γ1 l2.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ H Hr; cbn in Hr |- *; [injection Hr as <-; exact H|].
    inversion H as [|γ' ℓ' γa ls' Hs _ Hp]; subst.
    rewrite Hs in Hr; exact (IH γa Hp Hr).
  Qed.

  Lemma pinv_run (γ γ' : State) ls :
    PInv γ -> Patient γ ls -> Lifecycle ls -> run_labels γ ls = Some γ' -> PInv γ'.
  Proof.
    intros U H; revert U; induction H as [γ|γ ℓ γa ls Hs HB H IH]; intros U Hl Hr;
      cbn [run_labels] in Hr; [congruence|].
    rewrite Hs in Hr.
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    destruct (ReachPatient.lstep_present K_eq_dec Σ prog γ γa x ℓ Hin Hs) as [fx Hfx].
    pose proof (ReachPatient.p_t _ _ _ _ _ U) as T.
    assert (HC : forall m, ℓ = LBegin m -> ReachPatient.Calm Σ γ)
      by (intros m E; exact (proj2 (ReachPatient.stuck_pinv K_eq_dec Σ prog Kb rank Rb Hrank Hbnd γ T (HB m E)))).
    apply (IH (proj1 (ReachPatient.pinv_step K_eq_dec Σ prog Kb HK rank Hrank γ γa x ℓ fx U Hin Hs Hfx HC)));
      [intros ℓ' H'; exact (Hl ℓ' (or_intror H'))|exact Hr].
  Qed.

  (** Once a patient run has begun anything, [PInv] holds. *)
  Lemma pinv_after_begin (γ0 γ : State) ls :
    TInv γ0 -> Patient γ0 ls -> Lifecycle ls -> run_labels γ0 ls = Some γ ->
    (exists m, In (LBegin m) ls) -> PInv γ.
  Proof.
    intros T H; revert T; induction H as [γ0|γ0 ℓ γa ls Hs HB H IH]; intros T Hl Hr (m & Hm);
      [destruct Hm|].
    destruct ℓ as [c|m'|m'|m'|m'|m'|m'|m'|m'|m'|m'|m' i|m'];
      try (cbn [run_labels] in Hr; rewrite Hs in Hr;
           destruct Hm as [E|Hm]; [discriminate|];
           exact (IH (tinv_step K_eq_dec Σ prog Kb HK γ0 γa _ T Hs) (fun ℓ' H' => Hl ℓ' (or_intror H')) Hr
                     (ex_intro _ m Hm))).
    destruct (ReachPatient.stuck_pinv K_eq_dec Σ prog Kb rank Rb Hrank Hbnd γ0 T (HB m' eq_refl)) as [U _].
    exact (pinv_run γ0 γ (LBegin m' :: ls) U (ReachPatient.pt_cons _ _ _ _ _ _ _ Hs HB H) Hl Hr).
  Qed.

  (** Fresh at [L-Begin], with spawn: in a patient run, a fiber begins
      only against a view whose whole upstream is current. *)
  Theorem fresh_begin_patient (γ0 γ : State) ls x rest :
    TInv γ0 -> Patient γ0 (ls ++ LBegin x :: rest) -> run_labels γ0 ls = Some γ ->
    exists w, target γ x = Some w /\ Fresh Σ prog γ w.
  Proof.
    intros T0 H Hr.
    pose proof (patient_app γ0 γ ls _ H Hr) as Hp.
    inversion Hp as [|γ' ℓ' γa ls' Hs HB _]; subst.
    pose proof (ReachExists.tinv_run K_eq_dec Σ prog Kb HK γ0 γ ls T0 Hr) as T.
    destruct (ReachPatient.stuck_pinv K_eq_dec Σ prog Kb rank Rb Hrank Hbnd γ T (HB x eq_refl)) as [U _].
    destruct (ReachPatient.lstep_present K_eq_dec Σ prog γ γa x (LBegin x) (or_introl eq_refl) Hs) as [fx Hx].
    pose proof (ReachOnce.begin_inactive K_eq_dec Σ prog γ γa x fx Hs Hx) as Hlx.
    destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γa x fx None (LBegin x) Hx Hlx (or_introl eq_refl) Hs)
      as [(_ & w & _ & Ht & _)|(E & _)]; [|discriminate].
    exists w; split; [exact Ht|].
    apply (fresh_of Σ prog γ w (ReachPatient.p_act _ _ _ _ _ U)).
    intros k p; exact (target_visible Σ prog γ x w k p Ht).
  Qed.

  (** Fresh at [L-Done], with spawn: in a patient run, a fiber that began
      in the run activates only against a view whose whole upstream is
      current. *)
  Theorem fresh_done_patient (γ0 γ γ' : State) ls x f acc w :
    TInv γ0 -> Patient γ0 ls -> Lifecycle ls -> run_labels γ0 ls = Some γ -> In (LBegin x) ls ->
    fibers γ x = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep x) = Some γ' ->
    target γ x = Some w /\ Fresh Σ prog γ w.
  Proof.
    intros T0 H Hl Hr Hb Hx Hlx Hs.
    pose proof (pinv_after_begin γ0 γ ls T0 H Hl Hr (ex_intro _ x Hb)) as U.
    destruct (activation_current K_eq_dec Σ prog γ γ' x f acc w Hx Hlx Hs) as (Ht & Hv & _).
    split; [exact Ht | exact (fresh_of Σ prog γ w (ReachPatient.p_act _ _ _ _ _ U) Hv)].
  Qed.
End GlitchPatient.
