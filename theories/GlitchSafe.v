(** * Strict currency with spawn, for safe runs (Fresh, P2 of docs/PROPERTIES.md)

    [GlitchFresh.v] proves Fresh after one input at a settled state,
    without spawn: a fiber begins, and activates, only against a view
    whose whole upstream is current. [ReachSafe.v] brings L4 back with
    spawn for safe runs: no load fails while its fiber holds a spawn
    item ([ReachSafe.SafeRun]). The same two phases give Fresh.

    - Every state of a safe lifecycle run after one input at a settled
      state is in the down phase ([ReachOnce.DInv]) or the up phase with
      spawn ([ReachSafe.UInvS]) ([phase_run]).
    - Whenever a fiber begins, every Active fiber is current ([ActCur]):
      in the up phase by [UInvS]; in the down phase only the input's own
      fiber can begin, and then nothing else is moving
      ([ReachOnce.no_down]) ([actcur_begin]).
    - [fresh_begin_safe], [fresh_done_safe]: a fiber begins, and
      activates, only against a fresh view ([GlitchFresh.fresh_of]).
      Unlike [GlitchPatient.fresh_done_patient], the activating fiber
      need not have begun in the run: after one input at a settled state
      nothing is loading at the start. The same holds for a reaction as
      the input ([fresh_begin_react_safe], [fresh_done_react_safe]) and
      for runs with no load failure ([fresh_begin_nofail],
      [fresh_done_nofail]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination Reach Glitch
  GlitchFresh.
From Cordis Require ReachOnce ReachSafe.
Import ListNotations.

Section GlitchSafe.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation target := (target Σ prog).
  Local Notation Lifecycle := (@ReachOnce.Lifecycle C).
  Local Notation SafeStep := (ReachSafe.SafeStep K_eq_dec Σ prog).
  Local Notation SafeRun := (ReachSafe.SafeRun K_eq_dec Σ prog).
  Local Notation NoFailRun := (ReachSafe.NoFailRun K_eq_dec Σ prog).
  Local Notation ActCur := (ActCur Σ prog).
  Local Notation Fresh := (Fresh Σ prog).

  Variable Kb : nat.
  Hypothesis HK : forall c, Termination.Bounded Σ Kb (body Σ (prog c)).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).
  Local Notation DInv := (ReachOnce.DInv K_eq_dec Σ prog Kb).
  Local Notation UInvS := (ReachSafe.UInvS K_eq_dec Σ prog Kb).

  Definition PhaseS (n0 : nat) (γ : State) : Prop := DInv n0 γ \/ UInvS γ.

  Lemma phase_step n0 (γ γ' : State) x ℓ :
    PhaseS n0 γ -> SafeStep γ ℓ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> PhaseS n0 γ'.
  Proof.
    intros [D|U] Hss Hin Hs.
    - destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m];
        try (left; apply (ReachOnce.dinv_step K_eq_dec Σ prog Kb HK rank Hrank n0 γ γ' x _ D Hin);
             [discriminate | exact Hs]).
      pose proof (begin_n0 K_eq_dec Σ prog Kb n0 γ γ' m D Hs) as ->.
      right; exact (ReachSafe.d_to_u K_eq_dec Σ prog Kb HK rank Hrank n0 γ γ' D Hs).
    - right; exact (proj1 (ReachSafe.uinv_step K_eq_dec Σ prog Kb HK rank Hrank γ γ' x ℓ U Hss Hin Hs)).
  Qed.

  Lemma phase_run n0 (γ γ' : State) ls : PhaseS n0 γ -> Lifecycle ls -> SafeRun γ ls ->
    run_labels γ ls = Some γ' -> PhaseS n0 γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ P Hl Hsf Hr; cbn [Calculus.run_labels] in Hr;
      [injection Hr as <-; exact P|].
    destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
    cbn [ReachSafe.SafeRun] in Hsf; rewrite Hs in Hsf; destruct Hsf as [Hss Hsf].
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    exact (IH γa (phase_step n0 γ γa x ℓ P Hss Hin Hs) (fun ℓ' H => Hl ℓ' (or_intror H)) Hsf Hr).
  Qed.

  (** Whenever a fiber begins, every Active fiber is current. *)
  Lemma actcur_begin n0 (γ γ' : State) x : PhaseS n0 γ -> step γ (LBegin x) = Some γ' -> ActCur γ.
  Proof.
    intros [D|U] Hs; [|exact (ReachSafe.us_act _ _ _ _ _ U)].
    pose proof (begin_n0 K_eq_dec Σ prog Kb n0 γ γ' x D Hs) as ->.
    destruct (lstep_present K_eq_dec Σ prog γ γ' n0 (LBegin n0) (or_introl eq_refl) Hs) as [f0 H0].
    pose proof (ReachOnce.begin_inactive K_eq_dec Σ prog γ γ' n0 f0 Hs H0) as Hl0.
    intros y fy acc w Hy Hl.
    destruct (Nat.eq_dec y n0) as [->|Hyn]; [rewrite H0 in Hy; injection Hy as <-; congruence|].
    destruct (ReachOnce.d_act _ _ _ _ _ _ D y fy acc w Hy Hl) as [T|T]; [exact T|exfalso].
    apply (ReachOnce.no_down K_eq_dec Σ prog Kb rank Hrank n0 γ f0 None D H0 Hl0 y fy Hyn Hy).
    right; left; exists acc, w; auto.
  Qed.

  (** From the start of the down phase, a beginning fiber's view is fresh. *)
  Lemma fresh_begin_from n0 γ1 ls (γ γ' : State) x :
    DInv n0 γ1 -> Lifecycle ls -> SafeRun γ1 ls -> run_labels γ1 ls = Some γ ->
    step γ (LBegin x) = Some γ' -> exists w, target γ x = Some w /\ Fresh γ w.
  Proof.
    intros D Hl Hsf Hr Hs.
    pose proof (phase_run n0 γ1 γ ls (or_introl D) Hl Hsf Hr) as P.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x (LBegin x) (or_introl eq_refl) Hs) as [fx Hx].
    pose proof (ReachOnce.begin_inactive K_eq_dec Σ prog γ γ' x fx Hs Hx) as Hlx.
    destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γ' x fx None (LBegin x) Hx Hlx (or_introl eq_refl) Hs)
      as [(_ & w & _ & Ht & _)|(E & _)]; [|discriminate].
    exists w; split; [exact Ht|].
    apply (fresh_of Σ prog γ w (actcur_begin n0 γ γ' x P Hs)).
    intros k p; exact (target_visible Σ prog γ x w k p Ht).
  Qed.

  (** From the start of the down phase, an activating fiber's view is fresh. *)
  Lemma fresh_done_from n0 γ1 ls (γ γ' : State) x f acc w :
    DInv n0 γ1 -> Lifecycle ls -> SafeRun γ1 ls -> run_labels γ1 ls = Some γ ->
    fibers γ x = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep x) = Some γ' ->
    target γ x = Some w /\ Fresh γ w.
  Proof.
    intros D Hl Hsf Hr Hx Hlx Hs.
    destruct (phase_run n0 γ1 γ ls (or_introl D) Hl Hsf Hr) as [D'|U].
    - exfalso; exact (ReachOnce.d_load _ _ _ _ _ _ D' x f PDone acc w Hx Hlx).
    - destruct (activation_current K_eq_dec Σ prog γ γ' x f acc w Hx Hlx Hs) as (Ht & Hv & _).
      split; [exact Ht | exact (fresh_of Σ prog γ w (ReachSafe.us_act _ _ _ _ _ U) Hv)].
  Qed.

  (** ** Fresh with spawn *)

  (** Fresh at [L-Begin]: after one input at a settled state, along a
      safe run, a fiber begins only against a view whose whole upstream
      is current; component bodies may spawn. *)
  Theorem fresh_begin_safe γ0 ℓ0 n0 γ1 ls (γ γ' : State) x :
    TInv γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 ->
    Lifecycle ls -> SafeRun γ1 ls -> run_labels γ1 ls = Some γ -> step γ (LBegin x) = Some γ' ->
    exists w, target γ x = Some w /\ Fresh γ w.
  Proof.
    intros T0 S0 Hi H1.
    exact (fresh_begin_from n0 γ1 ls γ γ' x
             (ReachOnce.dinv_input K_eq_dec Σ prog Kb HK n0 γ0 ℓ0 γ1 T0 S0 Hi H1)).
  Qed.

  (** Fresh at [L-Done]: a fiber activates only against a view whose
      whole upstream is current. *)
  Theorem fresh_done_safe γ0 ℓ0 n0 γ1 ls (γ γ' : State) x f acc w :
    TInv γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 ->
    Lifecycle ls -> SafeRun γ1 ls -> run_labels γ1 ls = Some γ ->
    fibers γ x = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep x) = Some γ' ->
    target γ x = Some w /\ Fresh γ w.
  Proof.
    intros T0 S0 Hi H1.
    exact (fresh_done_from n0 γ1 ls γ γ' x f acc w
             (ReachOnce.dinv_input K_eq_dec Σ prog Kb HK n0 γ0 ℓ0 γ1 T0 S0 Hi H1)).
  Qed.

  (** A reaction at a settled state as the one input. *)
  Theorem fresh_begin_react_safe γ0 n i γ1 ls (γ γ' : State) x :
    TInv γ0 -> settled Σ prog γ0 -> step γ0 (OReact n i) = Some γ1 ->
    Lifecycle ls -> SafeRun γ1 ls -> run_labels γ1 ls = Some γ -> step γ (LBegin x) = Some γ' ->
    exists w, target γ x = Some w /\ Fresh γ w.
  Proof.
    intros T0 S0 H1.
    exact (fresh_begin_from (next Σ γ0) γ1 ls γ γ' x
             (ReachOnce.dinv_react K_eq_dec Σ prog Kb HK (next Σ γ0) γ0 n i γ1 T0 S0 eq_refl H1)).
  Qed.

  Theorem fresh_done_react_safe γ0 n i γ1 ls (γ γ' : State) x f acc w :
    TInv γ0 -> settled Σ prog γ0 -> step γ0 (OReact n i) = Some γ1 ->
    Lifecycle ls -> SafeRun γ1 ls -> run_labels γ1 ls = Some γ ->
    fibers γ x = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep x) = Some γ' ->
    target γ x = Some w /\ Fresh γ w.
  Proof.
    intros T0 S0 H1.
    exact (fresh_done_from (next Σ γ0) γ1 ls γ γ' x f acc w
             (ReachOnce.dinv_react K_eq_dec Σ prog Kb HK (next Σ γ0) γ0 n i γ1 T0 S0 eq_refl H1)).
  Qed.

  (** The same when no load fails in the run. *)
  Corollary fresh_begin_nofail γ0 ℓ0 n0 γ1 ls (γ γ' : State) x :
    TInv γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 ->
    Lifecycle ls -> NoFailRun γ1 ls -> run_labels γ1 ls = Some γ -> step γ (LBegin x) = Some γ' ->
    exists w, target γ x = Some w /\ Fresh γ w.
  Proof.
    intros T0 S0 Hi H1 Hl Hnf.
    exact (fresh_begin_safe γ0 ℓ0 n0 γ1 ls γ γ' x T0 S0 Hi H1 Hl
             (ReachSafe.nofail_safe K_eq_dec Σ prog γ1 ls Hnf)).
  Qed.

  Corollary fresh_done_nofail γ0 ℓ0 n0 γ1 ls (γ γ' : State) x f acc w :
    TInv γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 ->
    Lifecycle ls -> NoFailRun γ1 ls -> run_labels γ1 ls = Some γ ->
    fibers γ x = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep x) = Some γ' ->
    target γ x = Some w /\ Fresh γ w.
  Proof.
    intros T0 S0 Hi H1 Hl Hnf.
    exact (fresh_done_safe γ0 ℓ0 n0 γ1 ls γ γ' x f acc w T0 S0 Hi H1 Hl
             (ReachSafe.nofail_safe K_eq_dec Σ prog γ1 ls Hnf)).
  Qed.
End GlitchSafe.
