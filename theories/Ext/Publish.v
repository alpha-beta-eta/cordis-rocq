(** * Contributions published on Active (docs/extensions/PUBLISH.md, stage P1)

    A provision is visible to others only while its owner is Active
    ([Calculus.visible]), but an operation writes the service state at once,
    so a table derived from the raw state shows loads that have not
    finished and may still fail. This file defines what a fiber has
    published: the operation items it holds while Active, nothing in any
    other state. The calculus is unchanged; [pub] is read off its states.

    - [pub_step]: a step changes what fiber [m] has published only if it is
      [m]'s commit ([LStep m] at [PDone]) or makes [m] leave ([LLeave m],
      [ORestart m]). Loading steps, undo steps and every step of another
      fiber leave it alone.
    - [commit_publishes], [leave_hides]: the commit publishes all the items
      the load holds, in one step; leaving hides all of them, in one step,
      before any is undone.
    - [commit_current]: at the commit the fiber's target is its view, so
      what is published was computed from current dependencies.
    - [pub_settled]: in a settled state every fiber has published all the
      operation items it holds. Failed fibers are allowed: they hold none.
    - [pub_ops]: the operations published on the provision [p] of key [k],
      over all fibers. [pub_ops_step]: the list is the same after any step
      that is no fiber's commit or leaving.

    These hold for every service, with no service hypothesis. That the
    published operations determine a table is a matter of the service; it
    does for contribution keys ([Services/Contrib.v]), whose operations never
    fail and commute. Examples/PublishEx.v computes three schedules on them.

    Not here: [Read] still reads the raw state, and the readings on
    [resolve] and on local rewind are stage P2. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Recovery Progress StateInv.
Import ListNotations.

Section Publish.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation uops := (StateInv.uops Σ).
  Local Notation Itm := (K * nat * nat * (St Σ -> St Σ))%type.

  (** ** What a fiber has published *)
  Definition pubf (f : Fiber) : list Itm :=
    match life f with Active _ acc _ => uops acc | _ => [] end.

  Definition pub (γ : State) (m : nat) : list Itm :=
    match fibers γ m with Some f => pubf f | None => [] end.

  Definition commits (γ : State) (ℓ : Label) (m : nat) : Prop :=
    ℓ = LStep m /\
    exists f acc w, fibers γ m = Some f /\ life f = Loading Σ PDone acc w.

  Definition leaves (ℓ : Label) (m : nat) : Prop := ℓ = LLeave m \/ ℓ = ORestart m.

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.

  Lemma pub_step_fresh (γ γ' : State) ℓ m :
    fibers γ (next γ) = None -> step γ ℓ = Some γ' ->
    pub γ' m = pub γ m \/ commits γ ℓ m \/ leaves ℓ m.
  Proof.
    intros Hf H; unfold commits, leaves.
    destruct ℓ; crush H; unfold pub, pubf; cbn; unfold fupd;
      repeat match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); subst end;
      cbn; try congruence;
      repeat match goal with E : Calculus.fibers _ _ _ = _ |- _ => rewrite E end; cbn;
      repeat match goal with E : Calculus.life _ _ = _ |- _ => rewrite E end; cbn; auto; try congruence;
      right; left; split; auto; do 3 eexists; split; eauto.
  Qed.

  Lemma wf_fresh (γ : State) : WF K_eq_dec Σ prog γ -> fibers γ (next γ) = None.
  Proof.
    intros W; destruct (fibers γ (next γ)) as [f|] eqn:E; [|reflexivity].
    pose proof (wf_names K_eq_dec Σ prog γ W _ f E); lia.
  Qed.

  Theorem pub_step (γ γ' : State) ℓ m :
    WF K_eq_dec Σ prog γ -> step γ ℓ = Some γ' ->
    pub γ' m = pub γ m \/ commits γ ℓ m \/ leaves ℓ m.
  Proof. intros W; exact (pub_step_fresh γ γ' ℓ m (wf_fresh γ W)). Qed.

  (** ** The two switches *)
  Theorem commit_current (γ γ' : State) m f acc w :
    fibers γ m = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep m) = Some γ' ->
    target Σ prog γ m = Some w.
  Proof.
    intros Hm Hl; cbn; rewrite Hm, Hl; cbn; unfold target_is.
    destruct (target Σ prog γ m) as [w'|]; [|discriminate].
    destruct (view_eq_dec _ w w') as [<-|]; [reflexivity | discriminate].
  Qed.

  Theorem commit_publishes (γ γ' : State) m f acc w :
    fibers γ m = Some f -> life f = Loading Σ PDone acc w -> step γ (LStep m) = Some γ' ->
    pub γ m = [] /\ pub γ' m = uops acc.
  Proof.
    intros Hm Hl; cbn; rewrite Hm, Hl; cbn.
    destruct (target_is _ _ _ _ _ _); [|discriminate]; intros [= <-].
    unfold pub, pubf; rewrite Hm, Hl; cbn; unfold fupd; rewrite Nat.eqb_refl; split; reflexivity.
  Qed.

  Theorem leave_hides (γ γ' : State) ℓ m :
    leaves ℓ m -> step γ ℓ = Some γ' -> pub γ' m = [].
  Proof.
    intros [-> | ->] H; crush H; unfold pub, pubf; cbn; unfold fupd; rewrite Nat.eqb_refl; reflexivity.
  Qed.

  (** ** Settled states: everything held is published *)
  Theorem pub_settled (γ : State) m f :
    settled Σ prog γ -> fibers γ m = Some f -> pub γ m = uacc Σ f.
  Proof.
    intros H Hm; specialize (H m f Hm); unfold pub, pubf, uacc; rewrite Hm.
    unfold settled_fiber in H; destruct (life f); cbn; auto; contradiction.
  Qed.

  (** ** The operations published on one provision *)
  Definition itm_op (γ : State) (k : K) (p : nat) (x : Itm) : list (Op Σ) :=
    let '(k', p', t, _) := x in
    if keqb K_eq_dec k' k && Nat.eqb p' p
    then match oplog γ t with Some a => [a] | None => [] end
    else [].

  Definition pub_ops (γ : State) (k : K) (p : nat) : list (Op Σ) :=
    flat_map (fun m => flat_map (itm_op γ k p) (pub γ m)) (names Σ γ).

  Lemma step_oplog (γ γ' : State) ℓ t : step γ ℓ = Some γ' -> t < next γ -> oplog γ' t = oplog γ t.
  Proof.
    intros H Ht; destruct ℓ; crush H; cbn; try reflexivity;
      destruct (Nat.eqb_spec t (next γ)); try lia; reflexivity.
  Qed.

  Lemma step_next (γ γ' : State) ℓ : step γ ℓ = Some γ' -> next γ' = next γ \/ next γ' = S (next γ).
  Proof. intros H; destruct ℓ; crush H; cbn; auto. Qed.

  Lemma pub_token (γ : State) m k p t g : Prov Σ prog γ -> In (k, p, t, g) (pub γ m) -> t < next γ.
  Proof.
    intros PV; unfold pub, pubf; destruct (fibers γ m) as [f|] eqn:Hm; [|contradiction].
    destruct (life f) as [|P acc w|acc w|] eqn:Hl; try contradiction; intros Hin; apply in_uops in Hin.
    refine (proj1 (proj2 (proj2 (pv_fib Σ prog γ PV m f Hm) k p t g _))).
    rewrite Hl; exact Hin.
  Qed.

  Theorem pub_ops_step (γ γ' : State) ℓ k p :
    WF K_eq_dec Σ prog γ -> Prov Σ prog γ -> step γ ℓ = Some γ' ->
    (forall m, ~ commits γ ℓ m /\ ~ leaves ℓ m) ->
    pub_ops γ' k p = pub_ops γ k p.
  Proof.
    intros W PV H Hn.
    assert (E : forall m, pub γ' m = pub γ m).
    { intros m; destruct (Hn m) as [N1 N2].
      destruct (pub_step γ γ' ℓ m W H) as [E|[E|E]]; [exact E | contradiction | contradiction]. }
    assert (F : forall m, flat_map (itm_op γ' k p) (pub γ' m) = flat_map (itm_op γ k p) (pub γ m)).
    { intros m; rewrite E, !flat_map_concat_map; f_equal; apply map_ext_in.
      intros [[[k' p'] t] g] Hin; cbn.
      rewrite (step_oplog γ γ' ℓ t H (pub_token γ m k' p' t g PV Hin)); reflexivity. }
    unfold pub_ops, names.
    rewrite (flat_map_ext _ _ F).
    destruct (step_next γ γ' ℓ H) as [-> | ->]; [reflexivity|].
    rewrite seq_S, flat_map_app; cbn.
    unfold pub at 2; rewrite (wf_fresh γ W); cbn; apply app_nil_r.
  Qed.
End Publish.
