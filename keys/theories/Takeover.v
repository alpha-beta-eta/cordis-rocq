(** * Hygienic keys: when the winner leaves, the next one takes over

    A user expectation (docs/PROMISES.md): when two plugins export the
    same name, the one with
    the highest priority wins; when it leaves, the other takes over, and
    nobody has to reinsert the dependents or the loser.

    - Static, at a reachable quiet extended state ([kquiet]):
      - [quiet_sel]: every Active fiber that depends on an exported name
        [y] has a current selection: [y] is resolved ([select] is [Some s])
        and the fiber's selection for [y] is [s]. Resolution reads only the
        current candidates (fibers that export [y], with their key visible,
        and their priorities, [candidates]);
      - [select_top]: a candidate whose priority is strictly above every
        other candidate's is selected;
      - [quiet_takeover]: a present fiber that has not failed, whose
        exported dependencies are all resolved and whose private
        dependencies are visible, is Active and bound to the selected
        scopes. Whether it runs depends on nothing else;
      - [quiet_unresolved]: a fiber depending on an unresolved name is not
        Active, and the name has no candidate or is tied ([tied]): the
        reason is reported, as in [ScopedProgress.bt_none_reason].
    - Along executions:
      - [root_persists]: a root that is not disposed by the execution is
        still present at its end, with the same base component and scope;
        the run never removes it and never reinserts it. It rests on a new
        invariant [SpawnParent] (a [USpawn m] item is held by [m]'s
        parent, so retiring a child never touches a root);
      - [winner_gone]: a fiber disposed during an execution that ends
        quiet is gone at the end;
      - [takeover]: the two together. From a reachable state, an execution
        that disposes the winner (or anything else, except the dependent)
        and ends quiet leaves the dependent present, same base and scope:
        this part is unconditional, and it is what is new ([root_persists]).
        The rest is [quiet_takeover] at the endpoint, under premises about
        the endpoint: if there the dependent has not failed, its private
        dependencies are visible, and the remaining candidate [r] (Active
        and having provided the name, [candidate]) has the strictly highest
        priority, then the dependent is Active and bound to [r]'s scope.
        That the remaining one is a candidate at the end, and that the
        dependent has not failed at the end, are premises, not
        conclusions. [takeover_sel] states the same with "the name is
        resolved" ([select <> None]) in place of "strictly highest
        candidate", which the latter implies ([select_top]). If the
        highest priority is tied the dependent is not Active and the tie
        is reported ([takeover_tied]).
    - [TakeoverEx]: two exporters of one name with priorities 20 and 10 and a
      dependent; the dependent binds to the first, both exporters are
      Active; the winner is disposed and, with no input from the user,
      the dependent reloads and binds to the other one. [takeover] is
      applied to this run, all its premises discharged by computation.

    Nothing here says the loser does not reload, and in general it may:
    if the loser also depends on another name that only the winner
    exports, it loses that dependency when the winner leaves. What does
    hold is that the conflict itself neither fails the loser nor makes it
    reload, since the two live in different scopes
    ([Scoped.conflict_scope]); in [TakeoverEx] the loser is Active
    throughout.

    No axiom: every theorem here is closed under the global context.
    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress ReactSurv.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress.
From CordisKeys Require Examples.
Import ListNotations.

(** ** A child's undo item is held by its parent (core, any table) *)
Section SpawnParent.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation acc_of := (acc_of Σ).

  Definition SpawnParent (γ : State) : Prop :=
    forall x f m fm, fibers γ x = Some f -> In (USpawn Σ m) (acc_of (life f)) ->
                     fibers γ m = Some fm -> parent fm = Some x.

  Lemma spp_init : SpawnParent (@init K Σ C).
  Proof. cbn; intros; discriminate. Qed.

  Lemma spp_set_fiber (γ γ1 : State) x f f' :
    SpawnParent γ -> fibers γ x = Some f -> fibers γ1 = fibers γ -> parent f' = parent f ->
    (forall m, In (USpawn Σ m) (acc_of (life f')) -> In (USpawn Σ m) (acc_of (life f))) ->
    SpawnParent (set_fiber Σ γ1 x f').
  Proof.
    intros SP Hx E Hc Hi y fy m fm Hy Hin Hm.
    assert (L : forall z fz, fibers (set_fiber Σ γ1 x f') z = Some fz ->
              exists fz0, fibers γ z = Some fz0 /\ parent fz = parent fz0 /\
                (forall m, In (USpawn Σ m) (acc_of (life fz)) ->
                           In (USpawn Σ m) (acc_of (life fz0)))).
    { intros z fz H; cbn in H; unfold fupd in H; destruct (Nat.eqb_spec z x) as [->|_].
      - injection H as <-; exists f; auto.
      - rewrite E in H; exists fz; auto. }
    destruct (L y fy Hy) as (fy0 & Hy0 & _ & Hiy).
    destruct (L m fm Hm) as (fm0 & Hm0 & Hcm & _).
    rewrite Hcm; exact (SP y fy0 m fm0 Hy0 (Hiy m Hin) Hm0).
  Qed.

  Lemma spp_set_life (γ γ1 : State) x f (l : Life Σ) :
    SpawnParent γ -> fibers γ x = Some f -> fibers γ1 = fibers γ ->
    (forall m, In (USpawn Σ m) (acc_of l) -> In (USpawn Σ m) (acc_of (life f))) ->
    SpawnParent (set_life Σ γ1 x f l).
  Proof. intros SP Hx E Hi; unfold set_life; eapply spp_set_fiber; eauto. Qed.

  Lemma spp_add (γ : State) fnew :
    WF γ -> SpawnParent γ -> acc_of (life fnew) = [] ->
    SpawnParent (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next Σ γ) (Some fnew)))).
  Proof.
    intros W SP Ha y fy m fm; cbn; unfold fupd.
    destruct (Nat.eqb_spec y (next Σ γ)) as [->|Hy].
    - intros [= <-] Hin; rewrite Ha in Hin; destruct Hin.
    - intros Hfy Hin.
      pose proof (wf_spawn_lt K_eq_dec Σ prog γ W y fy m Hfy Hin) as Hm.
      destruct (Nat.eqb_spec m (next Σ γ)) as [->|_]; [lia|].
      apply (SP y fy m fm Hfy Hin).
  Qed.

  Lemma spp_spawn (γ : State) x f c (l : Life Σ) acc :
    WF γ -> SpawnParent γ -> fibers γ x = Some f -> acc_of (life f) = acc ->
    acc_of l = USpawn Σ (next Σ γ) :: acc ->
    SpawnParent (set_life Σ (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next Σ γ)
        (Some (mkFiber Σ c (Some x) false (Inactive Σ None)))))) x f l).
  Proof.
    intros W SP Hx Ha Hal.
    pose proof (wf_names K_eq_dec Σ prog γ W x f Hx) as HxN.
    set (N := next Σ γ) in *.
    assert (Old : forall z fz, z <> N ->
              fibers (set_life Σ (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) N
                 (Some (mkFiber Σ c (Some x) false (Inactive Σ None)))))) x f l) z = Some fz ->
              exists fz0, fibers γ z = Some fz0 /\ parent fz = parent fz0 /\
                (z <> x -> fz = fz0)).
    { intros z fz HzN H; cbn in H; unfold fupd in H.
      destruct (Nat.eqb_spec z x) as [->|Hzx].
      - injection H as <-; exists f; split; [exact Hx | split; [reflexivity | congruence]].
      - destruct (Nat.eqb_spec z N) as [->|_]; [contradiction|].
        exists fz; auto. }
    intros y fy m fm Hy Hin Hm.
    destruct (Nat.eqb_spec y N) as [Hye|HyN].
    - rewrite Hye in Hy; cbn in Hy; unfold fupd in Hy.
      destruct (Nat.eqb_spec N x) as [E|_]; [lia|].
      rewrite Nat.eqb_refl in Hy; injection Hy as <-; destruct Hin.
    - destruct (Old y fy HyN Hy) as (fy0 & Hy0 & _ & Ey).
      destruct (Nat.eqb_spec y x) as [->|Hyx].
      + cbn in Hy; unfold fupd in Hy; rewrite Nat.eqb_refl in Hy; injection Hy as <-.
        cbn in Hin; rewrite Hal in Hin; destruct Hin as [Hx'|Hin].
        * injection Hx' as Hme; rewrite <- Hme in Hm.
          cbn in Hm; unfold fupd in Hm.
          destruct (Nat.eqb_spec N x) as [E|_]; [lia|].
          rewrite Nat.eqb_refl in Hm; injection Hm as <-; reflexivity.
        * rewrite <- Ha in Hin.
          pose proof (wf_spawn_lt K_eq_dec Σ prog γ W x f m Hx Hin) as HmN.
          destruct (Old m fm ltac:(lia) Hm) as (fm0 & Hm0 & Hcm & _).
          rewrite Hcm; exact (SP x f m fm0 Hx Hin Hm0).
      + rewrite (Ey Hyx) in Hin.
        pose proof (wf_spawn_lt K_eq_dec Σ prog γ W y fy0 m Hy0 Hin) as HmN.
        destruct (Old m fm ltac:(lia) Hm) as (fm0 & Hm0 & Hcm & _).
        rewrite Hcm; exact (SP y fy0 m fm0 Hy0 Hin Hm0).
  Qed.

  Lemma spp_remove (γ : State) x :
    SpawnParent γ -> SpawnParent (with_fibers Σ γ (fupd Σ (fibers γ) x None)).
  Proof.
    intros SP y fy m fm; cbn; unfold fupd.
    destruct (Nat.eqb_spec y x); [discriminate|].
    destruct (Nat.eqb_spec m x); [intros _ _ H; discriminate H|].
    apply SP.
  Qed.

  Theorem spp_step (γ γ' : State) ℓ :
    WF γ -> SpawnParent γ -> step γ ℓ = Some γ' -> SpawnParent γ'.
  Proof.
    intros W SP H.
    assert (Same : forall γ1 x f (l : Life Σ),
              fibers γ x = Some f -> fibers γ1 = fibers γ ->
              (forall m, In (USpawn Σ m) (acc_of l) -> In (USpawn Σ m) (acc_of (life f))) ->
              SpawnParent (set_life Σ γ1 x f l)).
    { intros γ1 x f l Hx Ef Ei; eapply spp_set_life; eauto. }
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [Calculus.step] in H.
    - destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      apply spp_add; auto.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      eapply spp_set_fiber; eauto.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate; injection H as <-.
      apply Same; auto; intros m [].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-.
      apply Same; auto; intros m [].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w); [|discriminate]; injection H as <-.
      assert (Ha : acc_of (life f) = acc) by (rewrite Hl; reflexivity).
      destruct P as [| |k a κ|k s P'|c P'].
      + cbn [load_step]; apply Same; auto; intros m Hm; rewrite Ha; exact Hm.
      + cbn [load_step]; apply Same; auto; intros m Hm; rewrite Ha; exact Hm.
      + rewrite (load_step_op K_eq_dec Σ prog γ x f k a κ acc w).
        destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|] eqn:Hob.
        2: { apply Same; auto; intros m Hm; rewrite Ha; exact Hm. }
        destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|].
        * apply spp_set_life with (γ := γ); auto.
          intros m [E|Hm]; [discriminate | rewrite Ha; exact Hm].
        * apply Same; auto; intros m Hm; rewrite Ha; exact Hm.
      + cbn [load_step].
        destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))).
        2: { apply Same; auto; intros m Hm; rewrite Ha; exact Hm. }
        destruct (binds Σ γ k) as [b|] eqn:Hb.
        { apply Same; auto; intros m Hm; rewrite Ha; exact Hm. }
        apply spp_set_life with (γ := γ); auto.
        intros m [E|Hm]; [discriminate | rewrite Ha; exact Hm].
      + cbn [load_step].
        destruct (conflict K_eq_dec Σ prog γ c).
        { apply Same; auto; intros m Hm; rewrite Ha; exact Hm. }
        eapply (spp_spawn γ x f c _ acc W SP Hx Ha); reflexivity.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Same; auto; intros m Hm; rewrite Hl; exact Hm.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply Same; auto; intros m Hm; rewrite Hl; exact Hm.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      unheld H.
      assert (Ht : forall m, In (USpawn Σ m) acc -> In (USpawn Σ m) (acc_of (life f)))
        by (intros m Hm; rewrite Hl; right; exact Hm).
      destruct u as [k p t g|k p|m]; cbn [undo_step] in H.
      + destruct (binds Σ γ k) as [b|] eqn:Hb.
        * destruct (Nat.eqb (pid Σ b) p); injection H as <-.
          -- apply spp_set_life with (γ := γ); auto.
          -- apply Same; auto.
        * injection H as <-; apply Same; auto.
      + destruct (relied Σ γ x p); [discriminate|].
        destruct (binds Σ γ k) as [b|] eqn:Hb.
        * destruct (Nat.eqb (pid Σ b) p); injection H as <-.
          -- apply spp_set_life with (γ := γ); auto.
          -- apply Same; auto.
        * injection H as <-; apply Same; auto.
      + destruct (fibers γ m); [discriminate|]; injection H as <-; apply Same; auto.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (disposed g); [discriminate|]; injection H as <-.
      eapply spp_set_fiber; eauto.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      injection H as <-; apply Same; auto; intros m [].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z| | |]; try discriminate.
      destruct (disposed f && negb (has_child Σ γ x)); [|discriminate]; injection H as <-.
      apply spp_remove; exact SP.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|] eqn:Hc; [|discriminate].
      destruct (disposed f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      eapply (spp_spawn γ x f c _ acc W SP Hx ltac:(rewrite Hl; reflexivity)); reflexivity.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (disposed f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|] eqn:Hl; try discriminate; injection H as <-;
      (apply Same; auto; intros m Hm; rewrite Hl; exact Hm).
  Qed.

  (** ** A fiber is removed only once disposed, and disposed only by its
      own disposal or by its parent retiring it *)
  Definition Fwd (fz : Fiber) (o : option Fiber) : Prop :=
    exists fz', o = Some fz' /\ fcomp fz' = fcomp fz /\ parent fz' = parent fz /\ disposed fz' = disposed fz.

  Lemma fwd_set_life (γ γ1 : State) x fx (l : Life Σ) z fz :
    fibers γ x = Some fx -> fibers γ z = Some fz -> fibers γ1 z = fibers γ z ->
    Fwd fz (fibers (set_life Σ γ1 x fx l) z).
  Proof.
    intros Hx Hz E; rewrite (fibers_set_life Σ γ1 x fx l z).
    destruct (Nat.eqb_spec z x) as [->|_].
    - rewrite Hx in Hz; injection Hz as <-; eexists; repeat split; reflexivity.
    - rewrite E, Hz; eexists; repeat split; reflexivity.
  Qed.

  Theorem step_fwd (γ γ' : State) ℓ z fz :
    WF γ -> step γ ℓ = Some γ' -> fibers γ z = Some fz ->
    (ℓ = LRemove z /\ disposed fz = true) \/
    (exists x fx, ℓ = LRetireChild x /\ fibers γ x = Some fx /\ In (USpawn Σ z) (acc_of (life fx))) \/
    ℓ = ODispose z \/
    Fwd fz (fibers γ' z).
  Proof.
    intros W H Hz.
    pose proof (wf_names K_eq_dec Σ prog γ W z fz Hz) as HzN.
    assert (Nw : forall fnew, fibers (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next Σ γ) fnew))) z = fibers γ z).
    { intros fnew; cbn; unfold fupd; destruct (Nat.eqb_spec z (next Σ γ)); [lia | reflexivity]. }
    assert (Lf : forall γ1 x fx l, fibers γ x = Some fx -> fibers γ1 z = fibers γ z ->
                   Fwd fz (fibers (set_life Σ γ1 x fx l) z)).
    { intros γ1 x fx l Hx E; exact (fwd_set_life γ γ1 x fx l z fz Hx Hz E). }
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [Calculus.step] in H.
    - destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      do 3 right; rewrite Nw, Hz; eexists; repeat split; reflexivity.
    - destruct (Nat.eqb_spec x z) as [->|Hxz]; [right; right; left; reflexivity|].
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      do 3 right; cbn; unfold fupd; destruct (Nat.eqb_spec z x); [congruence|].
      rewrite Hz; eexists; repeat split; reflexivity.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[e|]| | |]; try discriminate; injection H as <-; (do 3 right; apply Lf; auto).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[e|]| | |]; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-; (do 3 right; apply Lf; auto).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |]; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w); [|discriminate]; injection H as <-.
      destruct P as [| |k a κ|k s P'|c P'].
      + cbn [load_step]; (do 3 right; apply Lf; auto).
      + cbn [load_step]; (do 3 right; apply Lf; auto).
      + rewrite (load_step_op K_eq_dec Σ prog γ x f k a κ acc w).
        destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|]; [|(do 3 right; apply Lf; auto)].
        destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|]; (do 3 right; apply Lf; auto).
      + cbn [load_step].
        destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))); [|(do 3 right; apply Lf; auto)].
        destruct (binds Σ γ k); (do 3 right; apply Lf; auto).
      + cbn [load_step].
        destruct (conflict K_eq_dec Σ prog γ c); (do 3 right; apply Lf; auto).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-; (do 3 right; apply Lf; auto).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-; (do 3 right; apply Lf; auto).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w e]; try discriminate.
      unheld H.
      destruct u as [k p t g|k p|m]; cbn [undo_step] in H.
      + destruct (binds Σ γ k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|];
          injection H as <-; (do 3 right; apply Lf; auto).
      + destruct (relied Σ γ x p); [discriminate|].
        destruct (binds Σ γ k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|];
          injection H as <-; (do 3 right; apply Lf; auto).
      + destruct (fibers γ m); [discriminate|]; injection H as <-; (do 3 right; apply Lf; auto).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w e] eqn:Hl; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (disposed g); [discriminate|]; injection H as <-.
      destruct (Nat.eqb_spec z m0) as [->|Hzm].
      + right; left; exists x, f; split; [reflexivity|split; [exact Hx|rewrite Hl; left; reflexivity]].
      + do 3 right; cbn; unfold fupd; destruct (Nat.eqb_spec z m0); [congruence|].
        rewrite Hz; eexists; repeat split; reflexivity.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w e]; try discriminate.
      injection H as <-; (do 3 right; apply Lf; auto).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [e| | |]; try discriminate.
      destruct (disposed f && negb (has_child Σ γ x)) eqn:Hd; [|discriminate]; injection H as <-.
      destruct (Nat.eqb_spec z x) as [->|Hzx].
      + rewrite Hx in Hz; injection Hz as <-.
        apply andb_true_iff in Hd as [Hd _].
        left; split; [reflexivity | exact Hd].
      + do 3 right; cbn; unfold fupd; destruct (Nat.eqb_spec z x); [congruence|].
        rewrite Hz; eexists; repeat split; reflexivity.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|]; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|]; [|discriminate].
      destruct (disposed f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      (do 3 right; apply Lf; auto).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (disposed f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|]; try discriminate; injection H as <-; (do 3 right; apply Lf; auto).
  Qed.
End SpawnParent.

(** ** Takeover in the hygienic-keys extension *)
Section Takeover.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (xprog : C -> @XComponent N Σ C).

  Local Notation XC := (@XC N C).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation prog' := (prog' N_eq_dec Σ xprog).
  Local Notation step := (step kdec Σ prog').
  Local Notation kstep := (kstep N_eq_dec Σ xprog).
  Local Notation krun := (krun N_eq_dec Σ xprog).
  Local Notation KReachable := (KReachable N_eq_dec Σ xprog).
  Local Notation select := (select N_eq_dec Σ xprog).
  Local Notation candidate := (candidate N_eq_dec Σ xprog).
  Local Notation candidates := (candidates N_eq_dec Σ xprog).
  Local Notation tied := (tied N_eq_dec Σ xprog).
  Local Notation globals := (globals Σ xprog).
  Local Notation choose := (choose N_eq_dec Σ xprog).
  Local Notation KInv := (KInv N_eq_dec Σ xprog).
  Local Notation kquiet := (kquiet N_eq_dec Σ xprog).
  Local Notation SpawnParent := (SpawnParent Σ).
  Local Notation assoc := (assoc N_eq_dec).
  Local Notation assoc_or := (assoc_or N_eq_dec).

  Variable xrank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', KAbove Σ xprog c c' -> xrank c < xrank c'.
  Hypothesis Hbnd : forall c, xrank c <= Rb.
  Hypothesis kSub : forall c c', KSpawns Σ xprog c c' -> forall y, In y (globals c') -> In y (globals c).

  Local Notation ksettled_of γ KI Q := (kquiet_settled N_eq_dec Σ xprog xrank Rb Hrank Hbnd kSub γ KI Q).

  (** *** Resolution *)
  Lemma omap_in {A B : Type} (g : A -> option B) l b :
    In b (omap g l) <-> exists a, In a l /\ g a = Some b.
  Proof.
    induction l as [|a l IH]; cbn; [split; [tauto | intros (? & [] & _)]|].
    destruct (g a) as [b'|] eqn:Ha; split.
    - intros [<-|H]; [exists a; auto|]; apply IH in H as (a' & ? & ?); exists a'; auto.
    - intros (a' & [<-|H] & E); [left; congruence | right; apply IH; exists a'; auto].
    - intros H; apply IH in H as (a' & ? & ?); exists a'; auto.
    - intros (a' & [<-|H] & E); [congruence | apply IH; exists a'; auto].
  Qed.

  Lemma select_cand (γ : State) y s :
    select γ y = Some s -> exists m p, candidate γ y m = Some (s, p).
  Proof.
    unfold Scoped.select.
    set (cs := candidates γ y).
    set (top := fold_right (fun c m => Nat.max (snd c) m) 0 cs).
    destruct (filter (fun c => Nat.eqb (snd c) top) cs) as [|[s' p] [|c2 l]] eqn:E;
      try discriminate.
    intros [= <-].
    assert (Hin : In (s', p) (filter (fun c => Nat.eqb (snd c) top) cs)) by (rewrite E; left; reflexivity).
    apply filter_In in Hin as [Hin _].
    unfold cs, Scoped.candidates in Hin; apply omap_in in Hin as (m & _ & Hm).
    exists m, p; exact Hm.
  Qed.

  Lemma cand_visible (γ : State) y m s p :
    candidate γ y m = Some (s, p) -> visible Σ γ (s, y) <> None.
  Proof.
    unfold Scoped.candidate.
    destruct (fibers γ m) as [f|]; [|discriminate].
    destruct (nmem N_eq_dec y (xexports Σ (xprog (base (fcomp f))))); [|discriminate].
    destruct (visible Σ γ (scope (fcomp f), y)) eqn:Hv; [|discriminate].
    intros [= <- _]; rewrite Hv; discriminate.
  Qed.

  Lemma cand_present (γ : State) y m c : candidate γ y m = Some c -> exists f, fibers γ m = Some f.
  Proof. unfold Scoped.candidate; destruct (fibers γ m) as [f|]; [eauto | discriminate]. Qed.

  Lemma fold_max_le (cs : list (Scope * nat)) p :
    (forall c, In c cs -> snd c <= p) -> fold_right (fun c m => Nat.max (snd c) m) 0 cs <= p.
  Proof.
    induction cs as [|c cs IH]; cbn; intros H; [lia|].
    pose proof (H c (or_introl eq_refl)); pose proof (IH (fun c' Hc => H c' (or_intror Hc))); lia.
  Qed.

  Lemma fold_max_ge (cs : list (Scope * nat)) c :
    In c cs -> snd c <= fold_right (fun c m => Nat.max (snd c) m) 0 cs.
  Proof. induction cs as [|c' cs IH]; cbn; [tauto|]; intros [<-|H]; [lia | specialize (IH H); lia]. Qed.

  Lemma filter_top (g : nat -> option (Scope * nat)) l m s p :
    NoDup l -> g m = Some (s, p) ->
    (forall m' s' p', m' <> m -> g m' = Some (s', p') -> p' < p) ->
    (In m l -> filter (fun c => Nat.eqb (snd c) p) (omap g l) = [(s, p)]) /\
    (~ In m l -> filter (fun c => Nat.eqb (snd c) p) (omap g l) = []).
  Proof.
    intros ND Hm Ho; induction l as [|a l IH]; cbn; [split; [tauto | reflexivity]|].
    apply NoDup_cons_iff in ND as [Na ND]; specialize (IH ND) as [IH1 IH2].
    destruct (Nat.eq_dec a m) as [->|Ham].
    - rewrite Hm; cbn; rewrite Nat.eqb_refl; split; [intros _; rewrite (IH2 Na); reflexivity|].
      intros H; exfalso; apply H; left; reflexivity.
    - assert (Ga : filter (fun c => Nat.eqb (snd c) p) (match g a with Some b => b :: omap g l | None => omap g l end)
                   = filter (fun c => Nat.eqb (snd c) p) (omap g l)).
      { destruct (g a) as [[s' p']|] eqn:Ea; [|reflexivity].
        cbn; pose proof (Ho a s' p' Ham Ea) as Lt.
        destruct (Nat.eqb_spec p' p); [lia | reflexivity]. }
      rewrite Ga; split.
      + intros [E|H]; [congruence | exact (IH1 H)].
      + intros H; apply IH2; intros H'; apply H; right; exact H'.
  Qed.

  (** A candidate whose priority is strictly above every other one's is
      selected. *)
  Theorem select_top (γ : State) y m s p :
    WF kdec Σ prog' γ ->
    candidate γ y m = Some (s, p) ->
    (forall m' s' p', m' <> m -> candidate γ y m' = Some (s', p') -> p' < p) ->
    select γ y = Some s.
  Proof.
    intros W Hm Ho.
    destruct (cand_present γ y m _ Hm) as (f & Hf).
    pose proof (wf_names kdec Σ prog' γ W m f Hf) as Hlt.
    assert (Hin : In m (names Σ γ)) by (unfold names; apply in_seq; lia).
    assert (ND : NoDup (names Σ γ)) by (unfold names; apply seq_NoDup).
    unfold Scoped.select, Scoped.candidates.
    set (cs := omap (candidate γ y) (names Σ γ)).
    assert (Top : fold_right (fun c m => Nat.max (snd c) m) 0 cs = p).
    { apply Nat.le_antisymm.
      - apply fold_max_le; intros [s' p'] Hc; unfold cs in Hc; apply omap_in in Hc as (m' & _ & Hm').
        destruct (Nat.eq_dec m' m) as [->|Hne]; [rewrite Hm in Hm'; injection Hm' as _ <-; cbn; lia|].
        cbn; pose proof (Ho m' s' p' Hne Hm'); lia.
      - change p with (snd (s, p)); apply fold_max_ge; unfold cs; apply omap_in; exists m; auto. }
    rewrite Top; unfold cs; rewrite (proj1 (filter_top (candidate γ y) (names Σ γ) m s p ND Hm Ho) Hin).
    reflexivity.
  Qed.

  Lemma tied_select (γ : State) y : tied γ y = true -> select γ y = None.
  Proof.
    unfold Scoped.tied, Scoped.select; cbv zeta.
    remember (filter (fun c => Nat.eqb (snd c) (fold_right (fun c m => Nat.max (snd c) m) 0 (candidates γ y)))
                (candidates γ y)) as l eqn:El; clear El.
    intros H; destruct l as [|[a b] [|c l]]; cbn in H |- *; try reflexivity; discriminate.
  Qed.

  Lemma globals_in c y : In (Global y) (xdeps Σ (xprog c)) -> In y (globals c).
  Proof.
    unfold Scoped.globals; intros H; apply omap_in; exists (Global y); auto.
  Qed.

  Lemma resolve_some (γ : State) ks :
    (forall k, In k ks -> visible Σ γ k <> None) -> resolve Σ γ ks <> None.
  Proof.
    induction ks as [|k ks IH]; cbn; [discriminate|]; intros H.
    destruct (visible Σ γ k) eqn:Hv; [|exfalso; exact (H k (or_introl eq_refl) Hv)].
    destruct (resolve Σ γ ks) eqn:Hr; [discriminate|].
    exfalso; exact (IH (fun k' Hk => H k' (or_intror Hk)) eq_refl).
  Qed.

  Lemma selected_some (γ : State) y : select γ y <> None -> selected N_eq_dec Σ xprog γ y = true.
  Proof. unfold Scoped.selected; destruct (select γ y); [reflexivity | congruence]. Qed.

  Lemma assoc_choose (γ : State) c y :
    In y (globals c) -> assoc y (choose γ c) = Some (match select γ y with Some s => s | None => [] end).
  Proof.
    intros H; unfold Scoped.choose.
    exact (assoc_map N_eq_dec (fun y => match select γ y with Some s => s | None => [] end) _ y H).
  Qed.

  (** A current selection points at the resolved scope of each exported
      dependency. *)
  Lemma fresh_sel (γ : State) f y :
    fresh N_eq_dec Σ xprog γ f = true -> In y (globals (base (fcomp f))) ->
    exists s, select γ y = Some s /\ assoc y (sel (fcomp f)) = Some s.
  Proof.
    intros F Hy; unfold Scoped.fresh in F; apply andb_true_iff in F as [A E].
    unfold Scoped.all_selected in A; rewrite forallb_forall in A.
    pose proof (A y Hy) as Sy; unfold Scoped.selected in Sy.
    destruct (select γ y) as [s|] eqn:Es; [|discriminate].
    exists s; split; [reflexivity|].
    destruct (list_eq_dec (ns_eq_dec N_eq_dec) (sel (fcomp f)) (choose γ (base (fcomp f)))) as [Eq|];
      [|discriminate].
    rewrite Eq, (assoc_choose γ _ y Hy), Es; reflexivity.
  Qed.

  (** *** At a quiet state *)

  (** Every Active dependent of [y] is bound to the resolved scope. *)
  Theorem quiet_sel (γ : State) n f y :
    KInv γ -> kquiet γ -> fibers γ n = Some f -> is_active Σ (life f) = true ->
    In y (globals (base (fcomp f))) ->
    exists s, select γ y = Some s /\ assoc y (sel (fcomp f)) = Some s.
  Proof.
    intros KI Q Hn Ha Hy.
    pose proof (ksettled_of γ KI Q n f Hn) as Hs; unfold ksettled_fiber in Hs.
    destruct (life f) as [z| | |]; try discriminate.
    destruct Hs as [_ F]; exact (fresh_sel γ f y F Hy).
  Qed.

  (** A dependent of an unresolved name is not Active; the name has no
      candidate or is tied. *)
  Theorem quiet_unresolved (γ : State) n f y :
    KInv γ -> kquiet γ -> fibers γ n = Some f -> In y (globals (base (fcomp f))) ->
    select γ y = None ->
    is_active Σ (life f) = false /\ (candidates γ y = [] \/ tied γ y = true).
  Proof.
    intros KI Q Hn Hy Es; split; [|exact (select_none N_eq_dec Σ xprog γ y Es)].
    destruct (is_active Σ (life f)) eqn:Ha; [|reflexivity].
    destruct (quiet_sel γ n f y KI Q Hn Ha Hy) as (s & E & _); congruence.
  Qed.

  (** A present fiber that has not failed, whose exported dependencies
      are resolved and whose private dependencies are visible, is Active
      and bound to the resolved scopes. *)
  Theorem quiet_takeover (γ : State) n f :
    KInv γ -> kquiet γ -> fibers γ n = Some f ->
    (forall e, life f <> Inactive Σ (Some e)) ->
    (forall y, In y (globals (base (fcomp f))) -> select γ y <> None) ->
    (forall x, In (Local x) (xdeps Σ (xprog (base (fcomp f)))) ->
               visible Σ γ (assoc_or x (env (fcomp f)), x) <> None) ->
    is_active Σ (life f) = true /\
    (forall y, In y (globals (base (fcomp f))) -> assoc y (sel (fcomp f)) = select γ y).
  Proof.
    intros KI Q Hn Hnf Hsel Hloc.
    pose proof (ksettled_of γ KI Q n f Hn) as Hs; unfold ksettled_fiber in Hs.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; try contradiction.
    - exfalso; exact (Hnf e eq_refl).
    - exfalso; destruct Hs as [Hd Hbt].
      unfold ScopedTerm.bt in Hbt; rewrite Hn, Hd in Hbt.
      assert (A : all_selected N_eq_dec Σ xprog γ (base (fcomp f)) = true).
      { unfold Scoped.all_selected; apply forallb_forall; intros y Hy; apply selected_some, Hsel, Hy. }
      rewrite A in Hbt; revert Hbt; apply resolve_some.
      intros k Hk; unfold Scoped.prog' in Hk; cbn [deps] in Hk.
      apply in_map_iff in Hk as ([x|y] & <- & Hd'); unfold ScopedTerm.rcomp in *; cbn [dkey base sel env] in *.
      + exact (Hloc x Hd').
      + pose proof (globals_in _ y Hd') as Hy.
        unfold Scoped.assoc_or; rewrite (assoc_choose γ _ y Hy).
        destruct (select γ y) as [s|] eqn:Es; [|exfalso; exact (Hsel y Hy Es)].
        destruct (select_cand γ y s Es) as (m & p & Hm); exact (cand_visible γ y m s p Hm).
    - destruct Hs as [_ F]; split; [reflexivity|].
      intros y Hy; destruct (fresh_sel γ f y F Hy) as (s & E1 & E2); congruence.
  Qed.

  (** *** Along executions *)
  Lemma krun_app (γ : State) l1 l2 :
    krun γ (l1 ++ l2) = match krun γ l1 with Some γ' => krun γ' l2 | None => None end.
  Proof.
    revert γ; induction l1 as [|ℓ l1 IH]; intros γ; cbn; [reflexivity|].
    destruct (kstep γ ℓ); [apply IH | reflexivity].
  Qed.

  Lemma kinv_krun (γ γ' : State) ls : KInv γ -> krun γ ls = Some γ' -> KInv γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ I H; [injection H as <-; exact I|].
    destruct (kstep γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    exact (IH γ1 (kinv_step N_eq_dec Σ C_eq_dec xprog γ γ1 ℓ I Hs) H).
  Qed.

  Lemma recomp_fibers (γ : State) n f m :
    fibers (recomp N_eq_dec Σ xprog γ n f) m =
    if Nat.eqb m n then Some (mkFiber Σ (rcomp N_eq_dec Σ xprog γ (fcomp f)) (fparent f) (disposed f) (life f))
    else fibers γ m.
  Proof. reflexivity. Qed.

  Lemma retick_fibers (γ : State) n f m :
    fibers (retick Σ γ n f) m =
    if Nat.eqb m n then Some (mkFiber Σ (mkXC (base (fcomp f)) (scope (fcomp f)) (env (fcomp f))
                                               (sel (fcomp f)) (next Σ γ)) (fparent f) (disposed f) (life f))
    else fibers γ m.
  Proof. reflexivity. Qed.

  Lemma spp_recomp (γ : State) n f :
    SpawnParent γ -> fibers γ n = Some f -> SpawnParent (recomp N_eq_dec Σ xprog γ n f).
  Proof. intros SP Hn; unfold Scoped.recomp; eapply spp_set_fiber; eauto. Qed.

  Lemma spp_retick (γ : State) n f :
    SpawnParent γ -> fibers γ n = Some f -> SpawnParent (retick Σ γ n f).
  Proof. intros SP Hn; unfold Scoped.retick; eapply spp_set_fiber; eauto. Qed.

  Lemma kspp_step (γ γ' : State) ℓ : KInv γ -> SpawnParent γ -> kstep γ ℓ = Some γ' -> SpawnParent γ'.
  Proof.
    intros KI SP H; pose proof (ki_wf N_eq_dec Σ xprog γ KI) as W.
    destruct (kstep_core N_eq_dec Σ xprog γ γ' ℓ H)
      as [St|[(m & f & _ & Hm & Hl & _ & _ & St)|[(m & St)|(m & i & f & _ & Hm & St)]]].
    - exact (spp_step kdec Σ prog' γ γ' _ W SP St).
    - refine (spp_step kdec Σ prog' _ γ' _ _ (spp_recomp γ m f SP Hm) St).
      apply wf_recomp; auto; rewrite Hl; reflexivity.
    - exact (spp_step kdec Σ prog' γ γ' _ W SP St).
    - exact (spp_step kdec Σ prog' _ γ' _ (wf_retick N_eq_dec Σ xprog γ m f W Hm) (spp_retick γ m f SP Hm) St).
  Qed.

  Lemma kspp_krun (γ γ' : State) ls : KInv γ -> SpawnParent γ -> krun γ ls = Some γ' -> SpawnParent γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ I SP H; [injection H as <-; exact SP|].
    destruct (kstep γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    exact (IH γ1 (kinv_step N_eq_dec Σ C_eq_dec xprog γ γ1 ℓ I Hs) (kspp_step γ γ1 ℓ I SP Hs) H).
  Qed.

  Lemma kreach_inv (γ : State) : KReachable γ -> KInv γ /\ SpawnParent γ.
  Proof.
    intros [ls H]; split.
    - exact (kinv_krun _ γ ls (kinv_init N_eq_dec Σ xprog) H).
    - exact (kspp_krun _ γ ls (kinv_init N_eq_dec Σ xprog) (spp_init Σ) H).
  Qed.

  (** What a root keeps along one step. *)
  Definition RootKeep (fd : Fiber) (o : option Fiber) : Prop :=
    exists fd', o = Some fd' /\ base (fcomp fd') = base (fcomp fd) /\ scope (fcomp fd') = scope (fcomp fd) /\
                fparent fd' = None /\ disposed fd' = false.

  Lemma core_root_keep (γ γ' : State) ℓ d fd :
    WF kdec Σ prog' γ -> SpawnParent γ -> step γ ℓ = Some γ' ->
    fibers γ d = Some fd -> fparent fd = None -> disposed fd = false -> ℓ <> ODispose d ->
    RootKeep fd (fibers γ' d).
  Proof.
    intros W SP St Hd Hp Hdis Hne.
    destruct (step_fwd kdec Σ prog' γ γ' ℓ d fd W St Hd)
      as [[_ E]|[(x & fx & _ & Hx & Hin)|[E|(fd' & E & Ec & Ep & Edis)]]].
    - congruence.
    - rewrite (SP x fx d fd Hx Hin Hd) in Hp; discriminate.
    - contradiction.
    - exists fd'; rewrite Ec; repeat split; congruence.
  Qed.

  Lemma refiber_keep (γ : State) n f x' d fd :
    fibers γ n = Some f -> base x' = base (fcomp f) -> scope x' = scope (fcomp f) ->
    fibers γ d = Some fd ->
    exists fd1, fibers (set_fiber Σ γ n (mkFiber Σ x' (fparent f) (disposed f) (life f))) d = Some fd1 /\
      base (fcomp fd1) = base (fcomp fd) /\ scope (fcomp fd1) = scope (fcomp fd) /\
      fparent fd1 = fparent fd /\ disposed fd1 = disposed fd.
  Proof.
    intros Hn Eb Es Hd; rewrite (fibers_refiber Σ).
    destruct (Nat.eqb_spec d n) as [->|_].
    - rewrite Hn in Hd; injection Hd as <-; eexists; repeat split; cbn; auto.
    - eexists; repeat split; [exact Hd|..]; reflexivity.
  Qed.

  Lemma kstep_root_keep (γ γ' : State) ℓ d fd :
    KInv γ -> SpawnParent γ -> kstep γ ℓ = Some γ' ->
    fibers γ d = Some fd -> fparent fd = None -> disposed fd = false -> ℓ <> ODispose d ->
    RootKeep fd (fibers γ' d).
  Proof.
    intros KI SP H Hd Hp Hdis Hne; pose proof (ki_wf N_eq_dec Σ xprog γ KI) as W.
    destruct (kstep_core N_eq_dec Σ xprog γ γ' ℓ H)
      as [St|[(m & f & -> & Hm & Hl & _ & _ & St)|[(m & St)|(m & i & f & -> & Hm & St)]]].
    - apply (core_root_keep γ γ' _ d fd W SP St Hd Hp Hdis).
      destruct ℓ; cbn; congruence.
    - destruct (refiber_keep γ m f (rcomp N_eq_dec Σ xprog γ (fcomp f)) d fd Hm eq_refl eq_refl Hd)
        as (fd1 & H1 & Eb & Es & Ep & Ed).
      assert (W1 : WF kdec Σ prog' (recomp N_eq_dec Σ xprog γ m f))
        by (apply wf_recomp; auto; rewrite Hl; reflexivity).
      destruct (core_root_keep _ γ' _ d fd1 W1 (spp_recomp γ m f SP Hm) St H1 ltac:(congruence) ltac:(congruence)
                  ltac:(discriminate)) as (fd' & E & Eb' & Es' & Ep' & Ed').
      exists fd'; repeat split; congruence.
    - apply (core_root_keep γ γ' _ d fd W SP St Hd Hp Hdis); discriminate.
    - destruct (refiber_keep γ m f (mkXC (base (fcomp f)) (scope (fcomp f)) (env (fcomp f)) (sel (fcomp f)) (next Σ γ))
                  d fd Hm eq_refl eq_refl Hd) as (fd1 & H1 & Eb & Es & Ep & Ed).
      destruct (core_root_keep _ γ' _ d fd1 (wf_retick N_eq_dec Σ xprog γ m f W Hm) (spp_retick γ m f SP Hm) St
                  H1 ltac:(congruence) ltac:(congruence) ltac:(discriminate)) as (fd' & E & Eb' & Es' & Ep' & Ed').
      exists fd'; repeat split; congruence.
  Qed.

  (** A root the execution does not dispose is still there at its end,
      with the same base component and scope: it was neither removed nor
      reinserted. *)
  Theorem root_persists (γ γ' : State) ls d fd :
    KInv γ -> SpawnParent γ -> krun γ ls = Some γ' ->
    fibers γ d = Some fd -> fparent fd = None -> disposed fd = false -> ~ In (ODispose d) ls ->
    RootKeep fd (fibers γ' d).
  Proof.
    revert γ fd; induction ls as [|ℓ ls IH]; cbn; intros γ fd I SP H Hd Hp Hdis Hni.
    - injection H as <-; exists fd; auto.
    - destruct (kstep γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      destruct (kstep_root_keep γ γ1 ℓ d fd I SP Hs Hd Hp Hdis ltac:(intros E; apply Hni; left; congruence))
        as (fd1 & H1 & Eb & Es & Ep & Ed).
      destruct (IH γ1 fd1 (kinv_step N_eq_dec Σ C_eq_dec xprog γ γ1 ℓ I Hs) (kspp_step γ γ1 ℓ I SP Hs) H H1 Ep Ed
                  ltac:(intros E; apply Hni; right; exact E)) as (fd' & E & Eb' & Es' & Ep' & Ed').
      exists fd'; repeat split; congruence.
  Qed.

  (** A disposed fiber stays disposed while present. *)
  Lemma kstep_back (γ γ' : State) ℓ x f' :
    kstep γ ℓ = Some γ' -> fibers γ' x = Some f' -> x < next Σ γ ->
    next Σ γ <= next Σ γ' /\ exists f, fibers γ x = Some f /\ (disposed f = true -> disposed f' = true).
  Proof.
    intros H Hx Hlt.
    destruct (kstep_core N_eq_dec Σ xprog γ γ' ℓ H)
      as [St|[(m & f & _ & Hm & _ & _ & _ & St)|[(m & St)|(m & i & f & _ & Hm & St)]]].
    - split; [exact (step_next' kdec Σ prog' γ γ' _ St)|].
      destruct (fiber_step kdec Σ prog' γ γ' _ x f' St Hx ltac:(lia)) as (f0 & H0 & _ & _ & Hd & _).
      exists f0; auto.
    - split; [exact (step_next' kdec Σ prog' _ γ' _ St)|].
      destruct (fiber_step kdec Σ prog' _ γ' _ x f' St Hx ltac:(cbn; lia)) as (f0 & H0 & _ & _ & Hd & _).
      rewrite recomp_fibers in H0; destruct (Nat.eqb_spec x m) as [->|_].
      + injection H0 as <-; exists f; auto.
      + exists f0; auto.
    - split; [exact (step_next' kdec Σ prog' γ γ' _ St)|].
      destruct (fiber_step kdec Σ prog' γ γ' _ x f' St Hx ltac:(lia)) as (f0 & H0 & _ & _ & Hd & _).
      exists f0; auto.
    - split; [exact (step_next' kdec Σ prog' _ γ' _ St)|].
      destruct (fiber_step kdec Σ prog' _ γ' _ x f' St Hx ltac:(cbn; lia)) as (f0 & H0 & _ & _ & Hd & _).
      rewrite retick_fibers in H0; destruct (Nat.eqb_spec x m) as [->|_].
      + injection H0 as <-; exists f; auto.
      + exists f0; auto.
  Qed.

  Lemma krun_back (γ γ' : State) ls x f' :
    krun γ ls = Some γ' -> fibers γ' x = Some f' -> x < next Σ γ ->
    exists f, fibers γ x = Some f /\ (disposed f = true -> disposed f' = true).
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ H Hx Hlt.
    - injection H as <-; exists f'; auto.
    - destruct (kstep γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      assert (Hn1 : forall γe ls', krun γ1 ls' = Some γe -> next Σ γ1 <= next Σ γe).
      { clear; intros γe ls'; revert γ1; induction ls' as [|ℓ' ls' IH]; cbn; intros γ1 H; [injection H as <-; lia|].
        destruct (kstep γ1 ℓ') as [γ2|] eqn:Hs'; [|discriminate].
        destruct (kstep_core N_eq_dec Σ xprog γ1 γ2 ℓ' Hs')
          as [St|[(m & f & _ & _ & _ & _ & _ & St)|[(m & St)|(m & i & f & _ & _ & St)]]];
          pose proof (step_next' kdec Σ prog' _ γ2 _ St); cbn in *; specialize (IH γ2 H); lia. }
      assert (Hnext : next Σ γ <= next Σ γ1).
      { destruct (kstep_core N_eq_dec Σ xprog γ γ1 ℓ Hs)
          as [St|[(m & f & _ & _ & _ & _ & _ & St)|[(m & St)|(m & i & f & _ & _ & St)]]];
          pose proof (step_next' kdec Σ prog' _ γ1 _ St); cbn in *; lia. }
      destruct (IH γ1 H Hx ltac:(lia)) as (f1 & H1 & Hd1).
      destruct (kstep_back γ γ1 ℓ x f1 Hs H1 Hlt) as (_ & f0 & H0 & Hd0).
      exists f0; auto.
  Qed.

  (** A fiber disposed during an execution that ends quiet is gone. *)
  Theorem winner_gone (γ γ' : State) ls1 ls2 w :
    KInv γ -> krun γ (ls1 ++ ODispose w :: ls2) = Some γ' -> kquiet γ' -> fibers γ' w = None.
  Proof.
    intros KI H Q; rewrite krun_app in H.
    destruct (krun γ ls1) as [γa|] eqn:Ha; [|discriminate].
    pose proof (kinv_krun γ γa ls1 KI Ha) as Ia.
    cbn [krun] in H; destruct (kstep γa (ODispose w)) as [γb|] eqn:Hb; [|discriminate].
    cbn [Scoped.kstep klab Calculus.step] in Hb.
    destruct (fibers γa w) as [fw|] eqn:Hw; [|discriminate]; injection Hb as <-.
    set (γb := set_fiber Σ γa w (mkFiber Σ (fcomp fw) (fparent fw) true (life fw))) in *.
    assert (Hwb : fibers γb w = Some (mkFiber Σ (fcomp fw) (fparent fw) true (life fw)))
      by (unfold γb; rewrite (fibers_refiber Σ), Nat.eqb_refl; reflexivity).
    assert (Ib : KInv γb).
    { apply (kinv_step N_eq_dec Σ C_eq_dec xprog γa γb (ODispose w) Ia).
      cbn [Scoped.kstep klab Calculus.step]; rewrite Hw; reflexivity. }
    pose proof (wf_names kdec Σ prog' γb (ki_wf N_eq_dec Σ xprog γb Ib) w _ Hwb) as Hlt.
    destruct (fibers γ' w) as [f'|] eqn:H'; [|reflexivity]; exfalso.
    destruct (krun_back γb γ' ls2 w f' H H' Hlt) as (f0 & H0 & Hd).
    rewrite Hwb in H0; injection H0 as <-; specialize (Hd eq_refl).
    pose proof (kinv_krun γb γ' ls2 Ib H) as I'.
    pose proof (ksettled_of γ' I' Q w f' H') as Hs; unfold ksettled_fiber in Hs.
    destruct (life f') as [[e|]| | |]; try contradiction.
    - congruence.
    - destruct Hs; congruence.
    - destruct Hs as [Ht _]; rewrite (target_disposed N_eq_dec Σ xprog γ' w f' H' Hd) in Ht; discriminate.
  Qed.

  (** *** The takeover theorem *)

  (** From a state reached by the extended rules, an execution that does
      not dispose the dependent [d] (it may dispose the winner, or
      anything else) and ends quiet leaves [d] present, same base and
      scope. If [d] has not failed, its private dependencies are visible,
      and for each exported dependency some candidate's priority is
      strictly above every other's, then [d] is Active and bound to those
      candidates' scopes. *)
  Theorem takeover (γ0 γ1 : State) ls d fd :
    KReachable γ0 -> krun γ0 ls = Some γ1 -> kquiet γ1 ->
    fibers γ0 d = Some fd -> fparent fd = None -> disposed fd = false -> ~ In (ODispose d) ls ->
    exists fd', fibers γ1 d = Some fd' /\ base (fcomp fd') = base (fcomp fd) /\
      scope (fcomp fd') = scope (fcomp fd) /\
      ((forall e, life fd' <> Inactive Σ (Some e)) ->
       (forall x, In (Local x) (xdeps Σ (xprog (base (fcomp fd)))) ->
                  visible Σ γ1 (assoc_or x (env (fcomp fd')), x) <> None) ->
       (forall y, In y (globals (base (fcomp fd))) ->
          exists r s p, candidate γ1 y r = Some (s, p) /\
            forall r' s' p', r' <> r -> candidate γ1 y r' = Some (s', p') -> p' < p) ->
       is_active Σ (life fd') = true /\
       forall y r s p, In y (globals (base (fcomp fd))) -> candidate γ1 y r = Some (s, p) ->
         (forall r' s' p', r' <> r -> candidate γ1 y r' = Some (s', p') -> p' < p) ->
         assoc y (sel (fcomp fd')) = Some s).
  Proof.
    intros R H Q Hd Hp Hdis Hni.
    destruct (kreach_inv γ0 R) as [I0 SP0].
    destruct (root_persists γ0 γ1 ls d fd I0 SP0 H Hd Hp Hdis Hni) as (fd' & H1 & Eb & Es & _ & _).
    exists fd'; split; [exact H1|split; [exact Eb|split; [exact Es|]]].
    pose proof (kinv_krun γ0 γ1 ls I0 H) as I1.
    pose proof (ki_wf N_eq_dec Σ xprog γ1 I1) as W1.
    intros Hnf Hloc Htop.
    rewrite <- Eb in Hloc, Htop.
    assert (Hsel : forall y, In y (globals (base (fcomp fd'))) -> select γ1 y <> None).
    { intros y Hy; destruct (Htop y Hy) as (r & s & p & Hc & Ho).
      rewrite (select_top γ1 y r s p W1 Hc Ho); discriminate. }
    destruct (quiet_takeover γ1 d fd' I1 Q H1 Hnf Hsel Hloc) as [Ha Hs].
    split; [exact Ha|].
    intros y r s p Hy Hc Ho; rewrite <- Eb in Hy.
    rewrite (Hs y Hy); exact (select_top γ1 y r s p W1 Hc Ho).
  Qed.

  (** The same with "the name is resolved" in place of "strictly highest
      candidate" (by [select_top] the latter implies the former): the
      dependent is bound to the selected scope of each exported
      dependency. *)
  Theorem takeover_sel (γ0 γ1 : State) ls d fd :
    KReachable γ0 -> krun γ0 ls = Some γ1 -> kquiet γ1 ->
    fibers γ0 d = Some fd -> fparent fd = None -> disposed fd = false -> ~ In (ODispose d) ls ->
    exists fd', fibers γ1 d = Some fd' /\ base (fcomp fd') = base (fcomp fd) /\
      scope (fcomp fd') = scope (fcomp fd) /\
      ((forall e, life fd' <> Inactive Σ (Some e)) ->
       (forall x, In (Local x) (xdeps Σ (xprog (base (fcomp fd)))) ->
                  visible Σ γ1 (assoc_or x (env (fcomp fd')), x) <> None) ->
       (forall y, In y (globals (base (fcomp fd))) -> select γ1 y <> None) ->
       is_active Σ (life fd') = true /\
       forall y, In y (globals (base (fcomp fd))) -> assoc y (sel (fcomp fd')) = select γ1 y).
  Proof.
    intros R H Q Hd Hp Hdis Hni.
    destruct (kreach_inv γ0 R) as [I0 SP0].
    destruct (root_persists γ0 γ1 ls d fd I0 SP0 H Hd Hp Hdis Hni) as (fd' & H1 & Eb & Es & _ & _).
    exists fd'; split; [exact H1|split; [exact Eb|split; [exact Es|]]].
    rewrite <- Eb; intros Hnf Hloc Hsel.
    exact (quiet_takeover γ1 d fd' (kinv_krun γ0 γ1 ls I0 H) Q H1 Hnf Hsel Hloc).
  Qed.

  (** If instead the highest priority left is tied, the dependent is not
      Active, and the tie is what [tied] reports. *)
  Theorem takeover_tied (γ0 γ1 : State) ls d fd y :
    KReachable γ0 -> krun γ0 ls = Some γ1 -> kquiet γ1 ->
    fibers γ0 d = Some fd -> fparent fd = None -> disposed fd = false -> ~ In (ODispose d) ls ->
    In y (globals (base (fcomp fd))) -> tied γ1 y = true ->
    exists fd', fibers γ1 d = Some fd' /\ is_active Σ (life fd') = false.
  Proof.
    intros R H Q Hd Hp Hdis Hni Hy Ht.
    destruct (kreach_inv γ0 R) as [I0 SP0].
    destruct (root_persists γ0 γ1 ls d fd I0 SP0 H Hd Hp Hdis Hni) as (fd' & H1 & Eb & _ & _ & _).
    exists fd'; split; [exact H1|].
    rewrite <- Eb in Hy.
    exact (proj1 (quiet_unresolved γ1 d fd' y (kinv_krun γ0 γ1 ls I0 H) Q H1 Hy (tied_select γ1 y Ht))).
  Qed.
End Takeover.

(** ** An instance: the winner leaves, the other one takes over

    Exporters 0 (priority 20) and 1 (priority 10) of [svc], and a
    dependent 2 ([Examples.consumer]). After [l0] all three are Active,
    the dependent registered under the winner's scope [[Rt 0]]. [l1]
    disposes the winner and runs lifecycle steps only: the dependent
    leaves, unloads, begins again and registers under [[Rt 1]]. Fiber 1
    stays Active throughout. *)
Module TakeoverEx.
  Import Examples.

  Definition inert (i : nat) : @XComponent nat ΣR nat :=
    @mkX nat ΣR nat [] [] [] (fun _ => 0) PDone [] i.

  Definition xprogT (c : nat) : @XComponent nat ΣR nat :=
    match c with 0 => exporter 20 0 | 1 => exporter 10 1 | 2 => consumer 2 | _ => inert c end.

  Definition xrankT (c : nat) : nat := match c with 2 => 1 | _ => 0 end.

  Local Notation XState := (@State (Key (N := nat)) ΣR (XC (N := nat) (C := nat))).
  Definition krunT := krun Nat.eq_dec ΣR xprogT.

  Definition l0 : list (@Calculus.Label nat) :=
    [OInsert 0; OInsert 1; OInsert 2; LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1;
     LBegin 2; LStep 2; LStep 2].
  Definition l1 : list (@Calculus.Label nat) :=
    [ODispose 0; LLeave 0; LLeave 2; LUndo 2; LUnloaded 2; LUndo 0; LUnloaded 0; LRemove 0;
     LBegin 2; LStep 2; LStep 2].

  Definition gA : XState := match krunT S0 l0 with Some γ => γ | None => S0 end.
  Definition gB : XState := match krunT gA l1 with Some γ => γ | None => S0 end.

  Lemma EA : krun Nat.eq_dec ΣR xprogT (@init _ ΣR _) l0 = Some gA.
  Proof. vm_compute; reflexivity. Qed.
  Lemma EB : krun Nat.eq_dec ΣR xprogT gA l1 = Some gB.
  Proof. vm_compute; reflexivity. Qed.

  (** Before: all three Active, the dependent bound to the winner. *)
  Example before_active : tags (Some gA) [0; 1; 2] = Some [Some 2; Some 2; Some 2].
  Proof. vm_compute; reflexivity. Qed.
  Example before_bound : (tool (Some gA) ([Rt 0], svc), tool (Some gA) ([Rt 1], svc)) = (Some (Some 42), Some None).
  Proof. vm_compute; reflexivity. Qed.

  (** After: the winner is gone, the dependent registered under the other. *)
  Example after_active : tags (Some gB) [0; 1; 2] = Some [None; Some 2; Some 2].
  Proof. vm_compute; reflexivity. Qed.
  Example after_bound : tool (Some gB) ([Rt 1], svc) = Some (Some 42).
  Proof. vm_compute; reflexivity. Qed.

  (** The premises of the theorems. *)
  Lemma HrankT : forall c c', KAbove ΣR xprogT c c' -> xrankT c < xrankT c'.
  Proof.
    intros c c' [(y & Hp & Hd)|[Hs|Hs]].
    - destruct c as [|[|[|c]]], c' as [|[|[|c']]]; cbn in Hp, Hd |- *;
        first [lia | contradiction | (destruct Hp as [<-|[]]; contradiction) | idtac].
    - destruct c as [|[|[|c]]]; cbn in Hs;
        repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; subst; clear H; cbn in * end.
    - destruct c as [|[|[|c]]]; cbn in Hs; contradiction.
  Qed.

  Lemma HbndT : forall c, xrankT c <= 1.
  Proof. intros [|[|[|c]]]; cbn; lia. Qed.

  Lemma kSubT : forall c c', KSpawns ΣR xprogT c c' -> forall y, In y (globals ΣR xprogT c') -> In y (globals ΣR xprogT c).
  Proof.
    intros c c' [Hs|Hs]; destruct c as [|[|[|c]]]; cbn in Hs;
      repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; subst; clear H; cbn in * end;
      contradiction.
  Qed.

  Lemma kstep_absent (γ : XState) n ℓ :
    fibers ΣR γ n = None -> In ℓ (lifecycle_labels n) -> kstep Nat.eq_dec ΣR xprogT γ ℓ = None.
  Proof.
    intros H Hl; repeat destruct Hl as [<-|Hl]; try contradiction;
      cbn [Scoped.kstep klab Calculus.step]; rewrite H; reflexivity.
  Qed.

  Lemma quietB : kquiet Nat.eq_dec ΣR xprogT gB.
  Proof.
    intros n ℓ Hl.
    destruct (fibers ΣR gB n) as [f|] eqn:Hn; [|exact (kstep_absent gB n ℓ Hn Hl)].
    pose proof (wf_names _ _ _ gB (ki_wf _ _ _ gB (kinv_krun Nat.eq_dec ΣR Nat.eq_dec xprogT gA gB l1
                  (kinv_krun Nat.eq_dec ΣR Nat.eq_dec xprogT (@init _ ΣR _) gA l0 (kinv_init Nat.eq_dec ΣR xprogT) EA) EB))
                  n f Hn) as Hlt.
    assert (Nx : next ΣR gB = 7) by (vm_compute; reflexivity).
    rewrite Nx in Hlt.
    do 7 (destruct n as [|n]; [repeat destruct Hl as [<-|Hl]; try contradiction; vm_compute; reflexivity|]); lia.
  Qed.

  Definition dummy : @Fiber (Key (N := nat)) ΣR (XC (N := nat) (C := nat)) :=
    mkFiber ΣR (mkXC 0 [] [] [] 0) None false (Inactive ΣR None).
  Definition fdA := match fibers ΣR gA 2 with Some f => f | None => dummy end.
  Definition fdB := match fibers ΣR gB 2 with Some f => f | None => dummy end.
  Lemma HdA : fibers ΣR gA 2 = Some fdA.
  Proof. vm_compute; reflexivity. Qed.
  Lemma HdB : fibers ΣR gB 2 = Some fdB.
  Proof. vm_compute; reflexivity. Qed.

  (** [takeover] applied to this run: the dependent is the same fiber,
      Active, bound to the remaining exporter's scope. *)
  Example ex_takeover :
    fibers ΣR gB 2 = Some fdB /\ base (comp ΣR fdB) = base (comp ΣR fdA) /\
    is_active ΣR (life ΣR fdB) = true /\ assoc Nat.eq_dec svc (sel (comp ΣR fdB)) = Some [Rt 1].
  Proof.
    assert (R : KReachable Nat.eq_dec ΣR xprogT gA) by (exists l0; exact EA).
    destruct (takeover Nat.eq_dec ΣR Nat.eq_dec xprogT xrankT 1 HrankT HbndT kSubT gA gB l1 2 fdA
                R EB quietB HdA ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
                ltac:(unfold l1; cbn [In]; intuition discriminate))
      as (fd' & H1 & Eb & _ & Imp).
    pose proof (f_equal (fun o => match o with Some g => g | None => fd' end) (eq_trans (eq_sym H1) HdB)) as E1.
    cbv beta iota in E1; subst fd'.
    assert (W : WF (key_eq_dec Nat.eq_dec) ΣR (prog' Nat.eq_dec ΣR xprogT) gB)
      by exact (ki_wf _ _ _ gB (kinv_krun Nat.eq_dec ΣR Nat.eq_dec xprogT gA gB l1 (proj1 (kreach_inv Nat.eq_dec ΣR Nat.eq_dec xprogT gA R)) EB)).
    assert (Top : forall r' s' p', r' <> 1 -> candidate Nat.eq_dec ΣR xprogT gB svc r' = Some (s', p') -> p' < 10).
    { intros r' s' p' Hne Hc.
      destruct (cand_present Nat.eq_dec ΣR xprogT gB svc r' _ Hc) as (f & Hf).
      pose proof (wf_names _ _ _ gB W r' f Hf) as Hlt.
      assert (Nx : next ΣR gB = 7) by (vm_compute; reflexivity); rewrite Nx in Hlt.
      do 7 (destruct r' as [|r'];
        [first [congruence
               | match type of Hc with
                 | context [candidate _ _ _ _ _ ?k] =>
                     assert (A : candidate Nat.eq_dec ΣR xprogT gB svc k = None) by (vm_compute; reflexivity)
                 end; congruence]|]);
      lia. }
    assert (C1 : candidate Nat.eq_dec ΣR xprogT gB svc 1 = Some ([Rt 1], 10)) by (vm_compute; reflexivity).
    assert (Ab : is_active ΣR (life ΣR fdB) = true) by (vm_compute; reflexivity).
    assert (Dd : xdeps ΣR (xprogT (base (comp ΣR fdA))) = [Global svc]) by (vm_compute; reflexivity).
    assert (Gd : globals ΣR xprogT (base (comp ΣR fdA)) = [svc]) by (vm_compute; reflexivity).
    destruct (Imp (fun e H => match eq_trans (eq_sym Ab) (f_equal (is_active ΣR) H) with end)
                  (fun x Hx => match (eq_ind _ (fun l => In (Local x) l) Hx _ Dd) with
                               | or_introl E => match E with end
                               | or_intror F => match F with end end)
                  ltac:(intros y Hy; rewrite Gd in Hy; destruct Hy as [<-|[]];
                        exists 1, [Rt 1], 10; split; [exact C1 | exact Top]))
      as [Ha Hs].
    split; [exact HdB|split; [exact Eb|split; [exact Ha|]]].
    apply (Hs svc 1 [Rt 1] 10); [rewrite Gd; left; reflexivity | exact C1 | exact Top].
  Qed.

  (** [winner_gone] applied to it: the disposed winner is gone. *)
  Example ex_winner_gone : fibers ΣR gB 0 = None.
  Proof.
    pose proof EB as H.
    assert (E : l1 = [] ++ ODispose 0 :: tl l1) by reflexivity.
    rewrite E in H.
    exact (winner_gone Nat.eq_dec ΣR Nat.eq_dec xprogT xrankT 1 HrankT HbndT kSubT gA gB [] (tl l1) 0
              (proj1 (kreach_inv Nat.eq_dec ΣR Nat.eq_dec xprogT gA (ex_intro _ l0 EA))) H quietB).
  Qed.
End TakeoverEx.
