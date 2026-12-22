(** * Episodes serialize at their begin (P2s, episode granularity; docs/properties/PROPERTIES.md P2)

    The opacity counterpart, for versions: an episode is a transaction,
    its reads are its view and its operations on keys it depends on, it
    commits when it reaches Active and aborts when it unloads. Opacity
    asks that every transaction, committed, aborted or still running,
    read from a single point of a serial history. Here the reads are the
    versions (pids) it sees, not the stored values: an operation acts on
    the store as it is, so another fiber's write that is later undone
    may be read. Values would need assumptions on the service.

    Here the serialization point of an episode is its [L-Begin]:

    - at that step the view consists of provisions that are committed
      (their owner is Active) and not withdrawn: every key of the view is
      visible under the pid recorded ([episode_serial], first part);
    - as long as the fiber stays installed, its view does not change
      ([view_const]), every pid in it is still the key's binding, so no
      provision it read has been withdrawn, and every operation it did on
      a key it depends on read that pid ([episode_serial], second part,
      with [GlitchTVC.tvc_reachable]). This covers the Unloading part of
      the life: aborted episodes read consistently too.

    Reads are visible in the calculus (the view sits in the fiber, and
    [held] consults it), so a withdrawal waits for every reader: the
    "read one point, keep it" structure that makes opacity hard elsewhere
    is a single step here. The input granularity of P2s, comparing with
    serial executions of the inputs, is not done. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation ReactTwo Glitch GlitchTVC.
Import ListNotations.

Section Serial.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation run := (run_labels K_eq_dec Σ prog).

  (** [n] stays installed from [γ] to [γ'], one step at a time. *)
  Inductive Live (n : nat) : State -> State -> Prop :=
  | live_nil γ f : fibers Σ γ n = Some f -> is_installed Σ (life Σ f) = true -> Live n γ γ
  | live_cons γ ℓ γ1 γ2 f : fibers Σ γ n = Some f -> is_installed Σ (life Σ f) = true ->
      step γ ℓ = Some γ1 -> Live n γ1 γ2 -> Live n γ γ2.

  (** An installed fiber that stays installed keeps its view. *)
  Lemma view_const (γ γ' : State) ℓ n f f' : WF γ -> step γ ℓ = Some γ' ->
    fibers Σ γ n = Some f -> is_installed Σ (life Σ f) = true ->
    fibers Σ γ' n = Some f' -> is_installed Σ (life Σ f') = true ->
    view_of Σ (life Σ f') = view_of Σ (life Σ f).
  Proof.
    intros W Hs Hn Hi Hn' Hi'.
    assert (Hne : n <> next Σ γ) by (pose proof (wf_names _ _ _ _ W n f Hn); lia).
    destruct (life_trans K_eq_dec Σ prog γ γ' ℓ n f' Hs Hn' Hne) as (f0 & H0 & T).
    rewrite Hn in H0; injection H0 as <-.
    destruct T; cbn in Hi, Hi' |- *; try reflexivity; discriminate.
  Qed.

  Lemma run_app' (γ γm : State) l1 l2 :
    run γ l1 = Some γm -> run γ (l1 ++ l2) = run γm l2.
  Proof.
    revert γ; induction l1 as [|ℓ l1 IH]; cbn; intros γ H; [congruence|].
    destruct (step γ ℓ); [exact (IH _ H)|discriminate].
  Qed.

  (** Along a live stretch the view is the one at its start. *)
  Lemma live_view n (γ γ' : State) : Live n γ γ' -> WF γ ->
    exists ls f f', run γ ls = Some γ' /\ fibers Σ γ n = Some f /\ fibers Σ γ' n = Some f' /\
      is_installed Σ (life Σ f') = true /\ view_of Σ (life Σ f') = view_of Σ (life Σ f).
  Proof.
    induction 1 as [γ f Hn Hi|γ ℓ γ1 γ2 f Hn Hi Hs HL IH]; intros W.
    - exists [], f, f; auto.
    - destruct (IH (preservation _ _ _ _ _ _ W Hs)) as (ls & f1 & f2 & Hr & H1 & H2 & Hi2 & Hv).
      assert (Hi1 : is_installed Σ (life Σ f1) = true)
        by (destruct HL; congruence).
      exists (ℓ :: ls), f, f2; cbn [run_labels]; rewrite Hs.
      repeat split; try assumption.
      rewrite Hv; exact (view_const γ γ1 ℓ n f f1 W Hs Hn Hi H1 Hi1).
  Qed.
  (** The episode of [n] begun by [L-Begin n] reads one committed snapshot,
      and keeps reading it, every pid still bound, for as long as it is
      installed: through Loading, Active and, if it aborts, Unloading. *)
  Theorem episode_serial ls (γ γ1 : State) n :
    run (init Σ) ls = Some γ -> step γ (LBegin n) = Some γ1 ->
    exists w,
      target Σ prog γ n = Some w /\
      (forall k p, In (k, p) w -> visible Σ γ k = Some p) /\
      forall γ', Live n γ1 γ' ->
        exists f', fibers Σ γ' n = Some f' /\ view_of Σ (life Σ f') = w /\
          (forall k p, In (k, p) w ->
             exists b, binds Σ γ' k = Some b /\ pid Σ b = p /\ owner Σ b <> n) /\
          (forall k p t g, In (UOp Σ k p t g) (acc_of Σ (life Σ f')) ->
             In k (deps Σ (prog (comp Σ f'))) -> lookup_view K_eq_dec k w = Some p).
  Proof.
    intros Hr Hs.
    pose proof (wf_reachable K_eq_dec Σ prog γ ls Hr) as W.
    pose proof Hs as Hs0; cbn [Calculus.step] in Hs.
    destruct (fibers Σ γ n) as [f|] eqn:Hn; [|discriminate].
    destruct (life Σ f) as [[]| | |] eqn:Hl; try discriminate.
    destruct (target Σ prog γ n) as [w|] eqn:Ht; [|discriminate].
    injection Hs as <-.
    exists w; split; [reflexivity|]; split.
    { intros k p Hin; exact (target_visible Σ prog γ n w k p Ht Hin). }
    intros γ' HL.
    destruct (live_view n _ γ' HL (preservation _ _ _ _ _ _ W Hs0))
      as (ls' & f1 & f' & Hr' & H1 & H' & Hi' & Hv).
    rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-; cbn in Hv.
    assert (Hrr : run (init Σ) (ls ++ LBegin n :: ls') = Some γ').
    { rewrite (run_app' _ _ _ _ Hr); cbn [run_labels]; rewrite Hs0; exact Hr'. }
    exists f'; split; [exact H'|]; split; [exact Hv|]; split.
    - intros k p Hin; rewrite <- Hv in Hin.
      exact (wf_view _ _ _ _ (wf_reachable K_eq_dec Σ prog γ' _ Hrr) n f' k p H' Hin).
    - intros k p t g Hin Hd; rewrite <- Hv.
      exact (tvc_reachable K_eq_dec Σ prog γ' _ n f' k p t g Hrr H' Hin Hd).
  Qed.
End Serial.
