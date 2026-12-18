(** * Strict currency after one input (Fresh, P2 of docs/PROPERTIES.md)

    [Glitch.v] says every fiber's upstream holds one version per key
    (P2c), and that a fiber activates against its current target (P2a).
    It does not say the upstream is current: with two inputs in flight a
    dependent may begin, and even activate, while a provider upstream has
    lost its target ([ReachTwice.v]). Here: with one input, it cannot.

    - [fresh_of]: in a state where every Active fiber's target equals its
      view ([ActCur]), a view whose keys are all visible is fresh: every
      key in its upstream closure is visible under the pid recorded, and
      every fiber on the way is Active with target equal to its view
      ([Fresh]). This is [Glitch.settled_current] with [settled] weakened
      to [ActCur].
    - After one input at a settled state, under the hypotheses of
      [ReachOnce.v] (bounded bodies, a rank, no spawns), every state of a
      lifecycle run is in the down phase or the up phase ([phase_run]).
      Whenever a fiber begins, [ActCur] holds: in the up phase by [UInv];
      in the down phase only the input's own fiber can begin, and then
      nothing else is moving ([ReachOnce.no_down]).
    - [fresh_begin], [fresh_done]: a fiber begins, and activates, only
      against a fresh view: its whole upstream is current.
    - [twice_not_fresh]: with two inputs it fails. In [ReachTwice.v]'s bad
      schedule D (fiber 4) begins against a view whose key is visible
      while its provider A has lost its target. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Reach ReachOnce Glitch.
From Cordis Require ReachTwice.
Import ListNotations.

Section Fresh.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation target := (target Σ prog).
  Local Notation visible := (visible Σ).
  Local Notation step := (step K_eq_dec Σ prog).

  (** ** Fresh views *)
  Definition ActCur (γ : State) : Prop :=
    forall y fy acc w, fibers γ y = Some fy -> life fy = Active Σ acc w -> target γ y = Some w.

  (** [k] resolves to [p] upstream of the view [w]. *)
  Definition UpV (γ : State) (w : View) (k : K) (p : nat) : Prop :=
    In (k, p) w \/ exists k' b, In (k', pid b) w /\ binds γ k' = Some b /\ Up Σ γ (owner b) k p.

  (** Every key upstream is visible under the pid recorded, its owner
      Active with target equal to its view. *)
  Definition Fresh (γ : State) (w : View) : Prop :=
    forall k p, UpV γ w k p ->
      visible γ k = Some p /\
      exists b fo, binds γ k = Some b /\ pid b = p /\ fibers γ (owner b) = Some fo /\
        is_active (life fo) = true /\ target γ (owner b) = Some (view_of (life fo)).

  Lemma owner_current (γ : State) k p : ActCur γ -> visible γ k = Some p ->
    exists b fo, binds γ k = Some b /\ pid b = p /\ fibers γ (owner b) = Some fo /\
      is_active (life fo) = true /\ target γ (owner b) = Some (view_of (life fo)).
  Proof.
    intros A Hv; destruct (visible_owner Σ γ k p Hv) as (b & fo & Hb & Hp & Hfo & Hao).
    exists b, fo; repeat split; auto.
    destruct (active_view Σ _ Hao) as (acc & w & Hl & Hw); rewrite Hw; exact (A _ _ _ _ Hfo Hl).
  Qed.

  Lemma up_current (γ : State) n k p : ActCur γ -> Up Σ γ n k p ->
    (exists f, fibers γ n = Some f /\ is_active (life f) = true) ->
    visible γ k = Some p /\
    exists b fo, binds γ k = Some b /\ pid b = p /\ fibers γ (owner b) = Some fo /\
      is_active (life fo) = true /\ target γ (owner b) = Some (view_of (life fo)).
  Proof.
    intros A H; induction H as [n f k p Hn Hin|n f k' b k p Hn Hin Hb H IH];
      intros (f0 & Hn0 & Ha); rewrite Hn in Hn0; injection Hn0 as <-;
      destruct (active_view Σ _ Ha) as (acc & w & Hl & Hw); pose proof (A _ _ _ _ Hn Hl) as Tw;
      rewrite Hw in Hin.
    - pose proof (target_visible Σ prog γ n w k p Tw Hin) as Hv.
      split; [exact Hv | exact (owner_current γ k p A Hv)].
    - destruct (visible_owner Σ γ k' (pid b) (target_visible Σ prog γ n w k' (pid b) Tw Hin))
        as (b' & fo & Hb' & _ & Hfo & Hao).
      rewrite Hb in Hb'; injection Hb' as <-.
      apply IH; exists fo; auto.
  Qed.

  Theorem fresh_of (γ : State) w : ActCur γ -> (forall k p, In (k, p) w -> visible γ k = Some p) ->
    Fresh γ w.
  Proof.
    intros A Hw k p [Hin|(k' & b & Hin & Hb & Hup)].
    - pose proof (Hw k p Hin) as Hv; split; [exact Hv | exact (owner_current γ k p A Hv)].
    - destruct (visible_owner Σ γ k' (pid b) (Hw _ _ Hin)) as (b' & fo & Hb' & _ & Hfo & Hao).
      rewrite Hb in Hb'; injection Hb' as <-.
      apply (up_current γ (owner b) k p A Hup); exists fo; auto.
  Qed.

  (** ** One input: the two phases *)
  Variable Kb : nat.
  Hypothesis HK : forall c, Termination.Bounded Σ Kb (body Σ (prog c)).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hns : forall c c', ~ SpawnIn Σ c' (body Σ (prog c)).

  Local Notation DInv := (DInv K_eq_dec Σ prog Kb).
  Local Notation UInv := (UInv K_eq_dec Σ prog Kb).

  Definition Phase (n0 : nat) (γ : State) : Prop := DInv n0 γ \/ UInv γ.

  (** In the down phase only [n0] can begin. *)
  Lemma begin_n0 n0 (γ γ' : State) x : DInv n0 γ -> step γ (LBegin x) = Some γ' -> x = n0.
  Proof.
    intros D Hs.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x (LBegin x) (or_introl eq_refl) Hs) as [fx Hx].
    pose proof (begin_inactive K_eq_dec Σ prog γ γ' x fx Hs Hx) as Hl.
    destruct (inactive_step K_eq_dec Σ prog γ γ' x fx None (LBegin x) Hx Hl (or_introl eq_refl) Hs)
      as [(_ & w & _ & Ht & _)|(E & _)]; [|discriminate].
    destruct (Nat.eq_dec x n0) as [->|Hne]; [reflexivity|].
    rewrite (d_idle _ _ _ _ _ _ D x fx Hne Hx Hl) in Ht; discriminate.
  Qed.

  Lemma phase_step n0 (γ γ' : State) x ℓ : Phase n0 γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    Phase n0 γ'.
  Proof.
    intros [D|U] Hin Hs.
    - destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m];
        try (left; apply (dinv_step K_eq_dec Σ prog Kb HK rank Hrank n0 γ γ' x _ D Hin);
             [discriminate | exact Hs]).
      pose proof (begin_n0 n0 γ γ' m D Hs) as ->.
      right; exact (d_to_u K_eq_dec Σ prog Kb HK rank Hrank Hns n0 γ γ' D Hs).
    - right; exact (proj1 (uinv_step K_eq_dec Σ prog Kb HK rank Hrank Hns γ γ' x ℓ U Hin Hs)).
  Qed.

  Lemma phase_run n0 (γ γ' : State) ls : Phase n0 γ -> Lifecycle ls ->
    run_labels K_eq_dec Σ prog γ ls = Some γ' -> Phase n0 γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ P Hl Hr; cbn [run_labels] in Hr;
      [injection Hr as <-; exact P|].
    destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    exact (IH γa (phase_step n0 γ γa x ℓ P Hin Hs) (fun ℓ' H => Hl ℓ' (or_intror H)) Hr).
  Qed.

  (** Whenever a fiber begins, every Active fiber is current. *)
  Lemma actcur_begin n0 (γ γ' : State) x : Phase n0 γ -> step γ (LBegin x) = Some γ' -> ActCur γ.
  Proof.
    intros [D|U] Hs; [|exact (u_act _ _ _ _ _ U)].
    pose proof (begin_n0 n0 γ γ' x D Hs) as ->.
    destruct (lstep_present K_eq_dec Σ prog γ γ' n0 (LBegin n0) (or_introl eq_refl) Hs) as [f0 H0].
    pose proof (begin_inactive K_eq_dec Σ prog γ γ' n0 f0 Hs H0) as Hl0.
    intros y fy acc w Hy Hl.
    destruct (Nat.eq_dec y n0) as [->|Hyn]; [rewrite H0 in Hy; injection Hy as <-; congruence|].
    destruct (d_act _ _ _ _ _ _ D y fy acc w Hy Hl) as [T|T]; [exact T|exfalso].
    apply (no_down K_eq_dec Σ prog Kb rank Hrank n0 γ f0 None D H0 Hl0 y fy Hyn Hy).
    right; left; exists acc, w; auto.
  Qed.

  (** Fresh at [L-Begin]: after one input at a settled state, a fiber
      begins only against a view whose whole upstream is current. *)
  Theorem fresh_begin γ0 ℓ0 n0 γ1 ls (γ γ' : State) x :
    TInv K_eq_dec Σ prog Kb γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 ->
    Lifecycle ls -> run_labels K_eq_dec Σ prog γ1 ls = Some γ -> step γ (LBegin x) = Some γ' ->
    exists w, target γ x = Some w /\ Fresh γ w.
  Proof.
    intros T0 S0 Hi H1 Hl Hr Hs.
    pose proof (phase_run n0 γ1 γ ls (or_introl (dinv_input K_eq_dec Σ prog Kb HK n0 γ0 ℓ0 γ1 T0 S0 Hi H1)) Hl Hr) as P.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x (LBegin x) (or_introl eq_refl) Hs) as [fx Hx].
    pose proof (begin_inactive K_eq_dec Σ prog γ γ' x fx Hs Hx) as Hlx.
    destruct (inactive_step K_eq_dec Σ prog γ γ' x fx None (LBegin x) Hx Hlx (or_introl eq_refl) Hs)
      as [(_ & w & _ & Ht & _)|(E & _)]; [|discriminate].
    exists w; split; [exact Ht|].
    apply (fresh_of γ w (actcur_begin n0 γ γ' x P Hs)).
    intros k p; exact (target_visible Σ prog γ x w k p Ht).
  Qed.

  (** Fresh at [L-Done]: a fiber activates only against a view whose
      whole upstream is current. *)
  Theorem fresh_done γ0 ℓ0 n0 γ1 ls (γ γ' : State) x f acc w :
    TInv K_eq_dec Σ prog Kb γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 ->
    Lifecycle ls -> run_labels K_eq_dec Σ prog γ1 ls = Some γ ->
    fibers γ x = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep x) = Some γ' ->
    target γ x = Some w /\ Fresh γ w.
  Proof.
    intros T0 S0 Hi H1 Hl Hr Hx Hlx Hs.
    pose proof (phase_run n0 γ1 γ ls (or_introl (dinv_input K_eq_dec Σ prog Kb HK n0 γ0 ℓ0 γ1 T0 S0 Hi H1)) Hl Hr)
      as [D|U].
    - exfalso; exact (d_load _ _ _ _ _ _ D x f PDone acc w Hx Hlx).
    - destruct (activation_current K_eq_dec Σ prog γ γ' x f acc w Hx Hlx Hs) as (Ht & Hv & _).
      split; [exact Ht | exact (fresh_of γ w (u_act _ _ _ _ _ U) Hv)].
  Qed.
End Fresh.

(** Two inputs: in [ReachTwice.v]'s bad schedule, D (fiber 4) begins
    while its view [(k1, 3)] is visible (A is still Active) but A's target
    is [None] (E is unloading). So the view is not fresh, and Fresh is not
    trivial. *)
Lemma twice_not_fresh :
  target ReachTwice.ΣT ReachTwice.progT ReachTwice.g2 4 = Some [(1, 3)] /\
  ReachTwice.stepT ReachTwice.g2 (LBegin 4) <> None /\
  ~ Fresh ReachTwice.ΣT ReachTwice.progT ReachTwice.g2 [(1, 3)].
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
  intros H.
  destruct (H 1 3 (or_introl (or_introl eq_refl))) as [_ (b & fo & Hb & Hp & Hfo & Ha & Ht)].
  vm_compute in Hb. injection Hb as <-. vm_compute in Ht. discriminate.
Qed.
