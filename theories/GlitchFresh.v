(** * Strict currency wherever Active fibers are current (Fresh, P2 of docs/properties/PROPERTIES.md)

    [Glitch.v] says every fiber's upstream holds one version per key
    (P2c), and that a fiber activates against its current target (P2a).
    It does not say the upstream is current: with two inputs in flight a
    dependent may begin, and even activate, while a provider upstream has
    lost its target ([ReachTwice.v]). With one input it cannot; this file
    gives the step shared by every schedule class where that holds.

    - [fresh_of]: in a state where every Active fiber's target equals its
      view ([ActCur]), a view whose keys are all visible is fresh: every
      key in its upstream closure is visible under the pid recorded, and
      every fiber on the way is Active with target equal to its view
      ([Fresh]). This is [Glitch.settled_current] with [settled] weakened
      to [ActCur].
    - [fresh_begin_of], [fresh_done_of]: where [ActCur] holds, a fiber
      begins, and activates, only against a fresh view: its whole
      upstream is current. Each schedule class proves [ActCur] at those
      states and gets Fresh from here: one input at a settled state, safe
      runs with spawn and without ([GlitchSafe.v]: [fresh_begin_safe],
      and [fresh_begin] for bodies without spawn, where every run is
      safe); patient runs ([GlitchPatient.v]).
    - [twice_not_fresh]: with two inputs it fails. In [ReachTwice.v]'s bad
      schedule D (fiber 4) begins against a view whose key is visible
      while its provider A has lost its target. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Reach ReachOnce Glitch.
From Cordis Require Counterexamples.ReachTwice.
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

  (** ** Fresh wherever [ActCur] holds
      Each schedule class supplies [ActCur] at the state where a fiber
      begins or activates ([GlitchSafe], [GlitchPatient]); these two give
      Fresh from there. *)
  Theorem fresh_begin_of (γ γ' : State) x : ActCur γ -> step γ (LBegin x) = Some γ' ->
    exists w, target γ x = Some w /\ Fresh γ w.
  Proof.
    intros A Hs.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x (LBegin x) (or_introl eq_refl) Hs) as [fx Hx].
    pose proof (begin_inactive K_eq_dec Σ prog γ γ' x fx Hs Hx) as Hlx.
    destruct (inactive_step K_eq_dec Σ prog γ γ' x fx None (LBegin x) Hx Hlx (or_introl eq_refl) Hs)
      as [(_ & w & _ & Ht & _)|(E & _)]; [|discriminate].
    exists w; split; [exact Ht|].
    apply (fresh_of γ w A).
    intros k p; exact (target_visible Σ prog γ x w k p Ht).
  Qed.

  Theorem fresh_done_of (γ γ' : State) x f acc w : ActCur γ ->
    fibers γ x = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep x) = Some γ' ->
    target γ x = Some w /\ Fresh γ w.
  Proof.
    intros A Hx Hlx Hs.
    destruct (activation_current K_eq_dec Σ prog γ γ' x f acc w Hx Hlx Hs) as (Ht & Hv & _).
    split; [exact Ht | exact (fresh_of γ w A Hv)].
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
