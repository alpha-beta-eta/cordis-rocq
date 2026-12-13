(** * Withdrawn provisions are never used again

    Pids are drawn from the counter and never reused, so once a key's
    binding no longer carries pid [p], no later binding does, and no fiber
    can ever resolve the key to [p] again ([no_use_after_withdraw]). This
    is "no use after free" for provisions: a handle that was withdrawn
    stays dead. The disposed flag likewise never resets
    ([disposed_stays]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation.
From Cordis Require Dynamic ReactSurv.
Import ListNotations.

Section NoReuse.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation disposed := (disposed Σ).
  Local Notation step := (step K_eq_dec Σ prog).

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  (** A binding after a step either was there before under the same pid,
      or was just drawn. *)
  Lemma binds_step (γ γ' : State) ℓ k b' :
    step γ ℓ = Some γ' -> binds γ' k = Some b' ->
    (exists b, binds γ k = Some b /\ pid b = pid b') \/ pid b' = next γ.
  Proof.
    intros H Hk; destruct ℓ; crush H; cbn in Hk; unfold bupd, keqb in Hk;
      repeat match type of Hk with context [K_eq_dec ?a ?b] =>
        destruct (K_eq_dec a b) end; subst;
      try discriminate;
      try (injection Hk as <-);
      first [ right; reflexivity
            | left; eexists; split; [eassumption|reflexivity] ].
  Qed.

  (** Once no binding at [k] carries [p], none ever will. *)
  Lemma gone_run (γ γ' : State) ls k p :
    WF K_eq_dec Σ prog γ -> p < next γ ->
    (forall b, binds γ k = Some b -> pid b <> p) ->
    run_labels K_eq_dec Σ prog γ ls = Some γ' ->
    WF K_eq_dec Σ prog γ' /\ p < next γ' /\ (forall b, binds γ' k = Some b -> pid b <> p).
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ W Hlt Hg Hr.
    - injection Hr as <-; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      apply (IH γ1); [exact (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs)
                     | pose proof (Dynamic.step_next K_eq_dec Σ prog γ γ1 ℓ Hs); lia
                     | | exact Hr].
      intros b1 Hb1; destruct (binds_step γ γ1 ℓ k b1 Hs Hb1) as [(b & Hb & Hp)|Hp].
      + rewrite <- Hp; exact (Hg b Hb).
      + lia.
  Qed.

  Theorem no_use_after_withdraw (γ0 γ γ' : State) ℓ ls k b0 n f :
    WF K_eq_dec Σ prog γ0 -> binds γ0 k = Some b0 ->
    step γ0 ℓ = Some γ -> (forall b, binds γ k = Some b -> pid b <> pid b0) ->
    run_labels K_eq_dec Σ prog γ ls = Some γ' ->
    fibers γ' n = Some f -> ~ In (k, pid b0) (view_of (life f)) /\
    forall b, binds γ' k = Some b -> pid b <> pid b0.
  Proof.
    intros W0 Hb0 Hs Hg Hr Hn.
    pose proof (wf_pids K_eq_dec Σ prog γ0 W0 k b0 Hb0) as Hlt0.
    pose proof (Dynamic.step_next K_eq_dec Σ prog γ0 γ ℓ Hs) as Hnx.
    destruct (gone_run γ γ' ls k (pid b0) (preservation K_eq_dec Σ prog γ0 γ ℓ W0 Hs)
                ltac:(lia) Hg Hr) as (W' & _ & Hg').
    split; [|exact Hg'].
    intros Hin; destruct (wf_view K_eq_dec Σ prog γ' W' n f k (pid b0) Hn Hin) as (b & Hb & Hp & _).
    exact (Hg' b Hb Hp).
  Qed.

  (** The disposed flag never resets. *)
  Theorem disposed_stays (γ γ' : State) ℓ n f f' :
    WF K_eq_dec Σ prog γ -> step γ ℓ = Some γ' ->
    fibers γ n = Some f -> disposed f = true -> fibers γ' n = Some f' -> disposed f' = true.
  Proof.
    intros W Hs Hn Hd Hn'.
    assert (Hne : n <> next γ)
      by (pose proof (wf_names K_eq_dec Σ prog γ W n f Hn); lia).
    destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ' ℓ n f' Hs Hn' Hne)
      as (f0 & H0 & _ & _ & Hd0 & _).
    rewrite Hn in H0; injection H0 as <-; exact (Hd0 Hd).
  Qed.
End NoReuse.
