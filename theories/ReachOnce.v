(** * Each fiber begins at most once after one input (docs/LOCALITY.md, L4)

    Start from a settled state [γ0] and apply one input at [n0]: an
    insertion, a disposal, a forced restart or a reset ([InputAt]),
    giving [γ1]. Suppose no component body spawns ([Hns]). Then along
    every run of lifecycle steps from [γ1], under any schedule, every
    fiber name performs [L-Begin] at most once ([reach_L4]).

    No scheduler is involved; the guard does the work. The run splits
    at [n0]'s own [L-Begin], if there is one.

    - Before it (the down phase, [DInv]) nothing begins. Bindings are
      only removed or updated in place, and no fiber becomes Active, so
      visibility only shrinks. A fiber other than [n0] that is idle, or
      unloading, has no target. A fiber that is moving (Unloading, Active
      without target, or disposed) has a cause of lower rank. The cause
      is [n0], or another moving fiber, that still holds an undo item
      for it: a provision the fiber resolves, or the fiber's spawn
      ([cause]). When [n0] is Inactive again its undo list is empty, so
      by induction on rank nothing else is moving ([no_down]). [n0]
      begins against a state settled everywhere else.
    - After it (the up phase, [UInv]) nothing leaves. Every Active or
      Loading fiber's target equals its view, so neither [L-Leave] nor
      [L-Divert] applies. A visible binding stays visible, because its
      Active owner cannot step. A failed load ends Inactive with an
      error, never idle. No fiber is disposed: without spawns no
      Unloading fiber holds a spawn item. So a fiber that has begun
      never returns to Inactive without an error, and cannot begin
      again.

    The down phase does not need the absence of spawn: nothing is Loading
    in it, so no step creates a fiber ([no_new], [others_nl]). Only the
    up phase does. With spawns it fails ([ReachSpawn.twice]): a loading
    fiber whose spawned children are Active fails, and its rollback takes
    visible bindings away. It holds again when no failing load holds a
    spawn item ([ReachSafe.reach_L4_safe]). *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Reach ReachTight.
Import ListNotations.

Section ReachOnce.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation target_is := (target_is K_eq_dec Σ prog).
  Local Notation may_step := (may_step K_eq_dec Σ prog).
  Local Notation load_step := (load_step K_eq_dec Σ prog).
  Local Notation visible := (@visible K Σ C).
  Local Notation resolve := (@resolve K Σ C).
  Local Notation held := (@held K Σ C).
  Local Notation set_fiber := (@set_fiber K Σ C).
  Local Notation mkFiber := (@mkFiber K Σ C).
  Local Notation undo_step := (@undo_step K K_eq_dec Σ C).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation WF := (WF K_eq_dec Σ prog).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  (** No component body spawns. *)
  Hypothesis Hns : forall c c', ~ SpawnIn Σ c' (cbody c).

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).

  Definition mkF (fx : Fiber) (L : Life) : Fiber :=
    mkFiber (fcomp fx) (parent fx) (disposed fx) L.

  (** ** Small facts about targets and visibility *)

  Lemma target_is_of γ x w : target γ x = Some w -> target_is γ x w = true.
  Proof.
    intros H; unfold Calculus.target_is; rewrite H.
    destruct (view_eq_dec K_eq_dec w w); [reflexivity|congruence].
  Qed.

  Lemma target_of_is γ x w : target_is γ x w = true -> target γ x = Some w.
  Proof.
    unfold Calculus.target_is; destruct (target γ x) as [w'|]; [|discriminate].
    destruct (view_eq_dec K_eq_dec w w'); [intros; subst; reflexivity|discriminate].
  Qed.

  Lemma undisposed γ y fy w : fibers γ y = Some fy -> target γ y = Some w -> disposed fy = false.
  Proof.
    intros Hy Ht; unfold Calculus.target in Ht; rewrite Hy in Ht.
    destruct (disposed fy); [discriminate|reflexivity].
  Qed.

  Lemma resolve_mono γ γ' ks w :
    (forall k p, visible γ k = Some p -> visible γ' k = Some p) ->
    resolve γ ks = Some w -> resolve γ' ks = Some w.
  Proof.
    intros Hv; revert w; induction ks as [|k ks IH]; intros w H; cbn in H |- *; [exact H|].
    destruct (visible γ k) as [p|] eqn:Hk; [|discriminate].
    destruct (resolve γ ks) as [w'|] eqn:Hr; [|discriminate].
    rewrite (Hv k p Hk), (IH w' eq_refl); exact H.
  Qed.

  Lemma resolve_same γ γ' ks :
    (forall k, visible γ' k = visible γ k) -> resolve γ' ks = resolve γ ks.
  Proof.
    intros Hv; induction ks as [|k ks IH]; cbn; [reflexivity|].
    rewrite Hv, IH; reflexivity.
  Qed.

  Lemma resolve_fail γ ks : resolve γ ks = None -> exists k, In k ks /\ visible γ k = None.
  Proof.
    induction ks as [|k ks IH]; cbn; [discriminate|].
    destruct (visible γ k) as [p|] eqn:Hk; [|intros _; exists k; auto].
    destruct (resolve γ ks) as [w|]; [discriminate|].
    intros _; destruct (IH eq_refl) as (k' & Hin & Hv); exists k'; auto.
  Qed.

  (** A visible binding at [γ'] was visible at [γ], if every fiber
      Active at [γ'] was Active at [γ] with the same life. *)
  Lemma vis_le γ γ' k p :
    WF γ -> WF γ' ->
    (forall o f', fibers γ' o = Some f' -> is_active (life f') = true ->
       exists f, fibers γ o = Some f /\ life f = life f') ->
    visible γ' k = Some p -> visible γ k = Some p.
  Proof.
    intros W W' Ha Hv; unfold Calculus.visible in Hv.
    destruct (binds γ' k) as [b'|] eqn:Hb'; [|discriminate].
    destruct (fibers γ' (owner b')) as [f'|] eqn:Hf'; [|discriminate].
    destruct (is_active (life f')) eqn:Hact; [|discriminate]; injection Hv as <-.
    destruct (wf_bind _ _ _ _ W' k b' Hb') as (fo & Hfo & _ & _ & Hup).
    rewrite Hf' in Hfo; injection Hfo as <-.
    destruct (Ha (owner b') f' Hf' Hact) as (f & Hf & Hl).
    rewrite <- Hl in Hup.
    destruct (wf_uprov _ _ _ _ W (owner b') f k (pid b') Hf Hup) as (b & Hb & Hp & Ho).
    unfold Calculus.visible; rewrite Hb, Ho, Hf, Hl, Hact, Hp; reflexivity.
  Qed.

  Lemma target_le γ γ' y w :
    (forall k p, visible γ' k = Some p -> visible γ k = Some p) ->
    (forall f', fibers γ' y = Some f' -> exists f, fibers γ y = Some f /\
       fcomp f = fcomp f' /\ (disposed f' = false -> disposed f = false)) ->
    target γ' y = Some w -> target γ y = Some w.
  Proof.
    intros Hv Hr Ht; unfold Calculus.target in *.
    destruct (fibers γ' y) as [f'|] eqn:Hy'; [|discriminate].
    destruct (Hr f' eq_refl) as (f & Hf & Hc & Hd); rewrite Hf.
    destruct (disposed f') eqn:Hd'; [discriminate|]; rewrite (Hd eq_refl), Hc.
    exact (resolve_mono γ' γ _ w Hv Ht).
  Qed.

  Lemma vis_set_life γ n f L k :
    fibers γ n = Some f -> is_active L = is_active (life f) ->
    visible (set_life Σ γ n f L) k = visible γ k.
  Proof.
    intros Hf HL; unfold Calculus.visible, set_life, Calculus.set_fiber, with_fibers.
    cbn [Calculus.binds Calculus.fibers].
    destruct (binds γ k) as [b|]; [|reflexivity].
    unfold fupd; destruct (Nat.eqb_spec (owner b) n) as [->|]; [|reflexivity].
    rewrite Hf; cbn [Calculus.life]; rewrite HL; reflexivity.
  Qed.

  Lemma target_set_life γ n f L y :
    fibers γ n = Some f -> (forall k, visible (set_life Σ γ n f L) k = visible γ k) ->
    target (set_life Σ γ n f L) y = target γ y.
  Proof.
    intros Hf Hv; unfold Calculus.target; rewrite fibers_set_life.
    destruct (Nat.eqb_spec y n) as [->|]; [rewrite Hf; cbn [Calculus.disposed Calculus.comp]|].
    - destruct (disposed f); [reflexivity|apply resolve_same; exact Hv].
    - destruct (fibers γ y) as [fy|]; [|reflexivity].
      destruct (disposed fy); [reflexivity|apply resolve_same; exact Hv].
  Qed.

  Lemma overlaps_in k l1 l2 : In k l1 -> In k l2 -> overlaps K_eq_dec l1 l2 = true.
  Proof.
    intros H1 H2; unfold overlaps; apply existsb_exists; exists k; split; [exact H1|].
    unfold kmem; apply existsb_exists; exists k; split; [exact H2|].
    unfold keqb; destruct (K_eq_dec k k); congruence.
  Qed.

  (** ** One fiber's own step, by its life *)

  Lemma inactive_step γ γ' x fx z ℓ :
    fibers γ x = Some fx -> life fx = Inactive Σ z -> In ℓ (lifecycle_labels x) ->
    step γ ℓ = Some γ' ->
    (ℓ = LBegin x /\ exists w, z = None /\ target γ x = Some w /\
       γ' = set_life Σ γ x fx (Loading Σ (cbody (fcomp fx)) [] w)) \/
    (ℓ = LRemove x /\ disposed fx = true /\ fibers γ' x = None).
  Proof.
    intros Hm Hl Hin Hs; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
      [cbn [step] in Hs; rewrite Hm, Hl in Hs; cbv beta iota in Hs; try discriminate|]);
      try contradiction.
    - left; split; [reflexivity|].
      destruct z as [e|]; cbv beta iota in Hs; [discriminate|].
      destruct (target γ x) as [w|] eqn:Ht; [|discriminate].
      injection Hs as <-; exists w; auto.
    - right; split; [reflexivity|].
      match type of Hs with context [if ?b then _ else _] => destruct b eqn:Hd end;
        [|discriminate].
      apply andb_prop in Hd; destruct Hd as [Hd _].
      injection Hs as <-; split; [exact Hd|].
      unfold with_fibers, fupd; cbn [Calculus.fibers]; rewrite Nat.eqb_refl; reflexivity.
  Qed.

  Lemma begin_inactive γ γ' x fx :
    step γ (LBegin x) = Some γ' -> fibers γ x = Some fx -> life fx = Inactive Σ None.
  Proof.
    intros Hs Hx; cbn [step] in Hs; rewrite Hx in Hs.
    destruct (life fx) as [[e|]|P acc w|acc w|acc w z]; cbv beta iota in Hs;
      try discriminate; reflexivity.
  Qed.

  Lemma loading_step γ γ' x fx P acc w ℓ :
    fibers γ x = Some fx -> life fx = Loading Σ P acc w -> In ℓ (lifecycle_labels x) ->
    step γ ℓ = Some γ' ->
    (may_step γ x P w = true /\ γ' = load_step γ x fx P acc w) \/
    (target_is γ x w = false /\ γ' = set_life Σ γ x fx (Unloading Σ acc w None)).
  Proof.
    intros Hm Hl Hin Hs; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
      [cbn [step] in Hs; rewrite Hm, Hl in Hs; cbv beta iota in Hs; try discriminate|]);
      try contradiction.
    - destruct (may_step γ x P w) eqn:H; [injection Hs as <-; left; auto|discriminate].
    - destruct (target_is γ x w) eqn:H; [discriminate|injection Hs as <-; right; auto].
  Qed.

  Lemma active_leave γ γ' x fx acc w ℓ :
    fibers γ x = Some fx -> life fx = Active Σ acc w -> In ℓ (lifecycle_labels x) ->
    step γ ℓ = Some γ' ->
    target_is γ x w = false /\ γ' = set_life Σ γ x fx (Unloading Σ acc w None).
  Proof.
    intros Hm Hl Hin Hs; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
      [cbn [step] in Hs; rewrite Hm, Hl in Hs; cbv beta iota in Hs; try discriminate|]);
      try contradiction.
    destruct (target_is γ x w); [discriminate|injection Hs as <-; split; reflexivity].
  Qed.

  Lemma unloading_step2 γ γ' x fx acc w z ℓ :
    fibers γ x = Some fx -> life fx = Unloading Σ acc w z -> In ℓ (lifecycle_labels x) ->
    step γ ℓ = Some γ' ->
    (exists u acc', acc = u :: acc' /\ held γ x acc = false /\
       undo_step γ x fx u acc' w z = Some γ') \/
    (exists m acc' g, acc = USpawn Σ m :: acc' /\ fibers γ m = Some g /\
       γ' = set_fiber γ m (mkFiber (fcomp g) (parent g) true (life g))) \/
    (acc = [] /\ γ' = set_life Σ γ x fx (Inactive Σ z)).
  Proof.
    intros Hm Hl Hin Hs; cbn in Hin.
    repeat (destruct Hin as [<-|Hin];
      [cbn [step] in Hs; rewrite Hm, Hl in Hs; cbv beta iota in Hs; try discriminate|]);
      try contradiction.
    - destruct acc as [|u acc']; [discriminate|].
      destruct (held γ x (u :: acc')) eqn:Hh; [discriminate|].
      left; exists u, acc'; auto.
    - destruct acc as [|u acc']; [discriminate|].
      destruct u as [k p t g|k p|m]; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      destruct (held γ x (USpawn Σ m :: acc') || disposed g); [discriminate|].
      injection Hs as <-; right; left; exists m, acc', g; auto.
    - destruct acc; [injection Hs as <-; right; right; auto|discriminate].
  Qed.

  (** What a load step does to the loading fiber's life. *)
  Lemma load_life γ x fx P acc w :
    exists L, fibers (load_step γ x fx P acc w) x = Some (mkF fx L) /\
      ((P = PDone /\ L = Active Σ acc w) \/
       (exists e, L = Unloading Σ acc w (Some e)) \/
       (exists P' u, L = Loading Σ P' (u :: acc) w /\
          (forall c, SpawnIn Σ c P' -> SpawnIn Σ c P) /\
          (forall m, u = USpawn Σ m -> exists c, SpawnIn Σ c P))).
  Proof.
    unfold Calculus.load_step, mkF; destruct P as [| |k a κ|k s P'|c P']; cbv zeta;
      repeat (match goal with |- context [match ?e with _ => _ end] => destruct e end);
      (eexists; rewrite fibers_set_life, Nat.eqb_refl; split; [reflexivity|]);
      first
        [ left; split; reflexivity
        | right; left; eexists; reflexivity
        | right; right; do 2 eexists; split; [reflexivity|]; split;
            [ intros; first [eapply spi_op; eassumption | eapply spi_prov; eassumption
                            | eapply spi_spawn; eassumption]
            | intros ? E; first [discriminate | eexists; apply spi_here]] ].
  Qed.

  (** A lifecycle step at [x] leaves every other fiber as it was, or
      disposes it when it is a child [x] holds; it creates none. *)
  Lemma others γ γ' x ℓ fx y fy' :
    TInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ x = Some fx ->
    y <> x -> fibers γ' y = Some fy' ->
    exists fy, fibers γ y = Some fy /\
      (fy' = fy \/ (fy' = mkFiber (fcomp fy) (parent fy) true (life fy) /\
                    In (USpawn Σ y) (acc_of (life fx)))).
  Proof.
    intros T Hin Hs Hx Hy Hy'.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hx) as (E1 & E2 & _).
    destruct (fibers γ y) as [fy|] eqn:Hfy.
    - exists fy; split; [reflexivity|].
      destruct (E1 y fy Hy Hfy) as [H|[H Hsp]]; rewrite H in Hy'; injection Hy' as <-;
        [left; reflexivity|right; split; [reflexivity|exact Hsp]].
    - exfalso; destruct (E2 y fy' Hfy Hy') as [_ Hsp]; exact (Hns _ _ Hsp).
  Qed.

  (** A step of a fiber that is not Loading creates no fiber, spawns or
      not; the down phase needs only this. *)
  Lemma no_new γ γ' x ℓ fx y :
    In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ x = Some fx ->
    (forall P acc w, life fx <> Loading Σ P acc w) -> fibers γ y = None -> fibers γ' y = None.
  Proof.
    intros Hin Hs Hx Hnl Hy.
    assert (Hyx : y <> x) by congruence.
    assert (SL : forall L, fibers (set_life Σ γ x fx L) y = None).
    { intros L; rewrite fibers_set_life; apply Nat.eqb_neq in Hyx; rewrite Hyx; exact Hy. }
    destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl.
    - destruct (inactive_step γ γ' x fx z ℓ Hx Hl Hin Hs) as [(_ & w & _ & _ & ->)|(-> & _ & _)].
      + apply SL.
      + cbn [step] in Hs; rewrite Hx, Hl in Hs; cbv beta iota in Hs.
        match type of Hs with context [if ?b then _ else _] => destruct b end; [|discriminate].
        injection Hs as <-; unfold with_fibers, fupd; cbn [Calculus.fibers].
        apply Nat.eqb_neq in Hyx; rewrite Hyx; exact Hy.
    - exfalso; exact (Hnl P acc w eq_refl).
    - destruct (active_leave γ γ' x fx acc w ℓ Hx Hl Hin Hs) as (_ & ->); apply SL.
    - destruct (unloading_step2 γ γ' x fx acc w z ℓ Hx Hl Hin Hs)
        as [(u & acc' & _ & _ & Hu)|[(m & acc' & g & _ & Hg & ->)|(_ & ->)]].
      + destruct (undo_step_shape K_eq_dec Σ γ γ' x fx u acc' w z Hu) as (Hf & _).
        rewrite Hf; apply SL.
      + unfold Calculus.set_fiber, with_fibers, fupd; cbn [Calculus.fibers].
        destruct (Nat.eqb_spec y m) as [->|]; [congruence|exact Hy].
      + apply SL.
  Qed.

  (** [others] for a stepping fiber that is not Loading, without [Hns]. *)
  Lemma others_nl γ γ' x ℓ fx y fy' :
    TInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ x = Some fx ->
    (forall P acc w, life fx <> Loading Σ P acc w) ->
    y <> x -> fibers γ' y = Some fy' ->
    exists fy, fibers γ y = Some fy /\
      (fy' = fy \/ (fy' = mkFiber (fcomp fy) (parent fy) true (life fy) /\
                    In (USpawn Σ y) (acc_of (life fx)))).
  Proof.
    intros T Hin Hs Hx Hnl Hy Hy'.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hx) as (E1 & _).
    destruct (fibers γ y) as [fy|] eqn:Hfy.
    - exists fy; split; [reflexivity|].
      destruct (E1 y fy Hy Hfy) as [H|[H Hsp]]; rewrite H in Hy'; injection Hy' as <-;
        [left; reflexivity|right; split; [reflexivity|exact Hsp]].
    - exfalso; rewrite (no_new γ γ' x ℓ fx y Hin Hs Hx Hnl Hfy) in Hy'; discriminate.
  Qed.

  Lemma kept γ γ' x ℓ fx y fy :
    TInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ x = Some fx ->
    y <> x -> fibers γ y = Some fy ->
    exists fy', fibers γ' y = Some fy' /\ life fy' = life fy.
  Proof.
    intros T Hin Hs Hx Hy Hfy.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hx) as (E1 & _).
    destruct (E1 y fy Hy Hfy) as [H|[H _]]; eexists; split; [exact H|reflexivity|exact H|reflexivity].
  Qed.

  (** ** Labelled runs *)

  Fixpoint begins (n : nat) (ls : list (@Label C)) : nat :=
    match ls with
    | [] => 0
    | LBegin m :: ls' => (if Nat.eqb m n then 1 else 0) + begins n ls'
    | _ :: ls' => begins n ls'
    end.

  Definition Lifecycle (ls : list (@Label C)) : Prop :=
    forall ℓ, In ℓ ls -> exists x, In ℓ (lifecycle_labels x).

  Definition idle (γ : State) (n : nat) : Prop :=
    exists f, fibers γ n = Some f /\ life f = Inactive Σ None.

  (** ** The up phase: nothing leaves *)

  Record UInv (γ : State) : Prop := {
    u_t : TInv γ;
    u_act : forall y fy acc w, fibers γ y = Some fy -> life fy = Active Σ acc w ->
      target γ y = Some w;
    u_load : forall y fy P acc w, fibers γ y = Some fy -> life fy = Loading Σ P acc w ->
      target γ y = Some w /\ (forall c, ~ SpawnIn Σ c P) /\ (forall m, ~ In (USpawn Σ m) acc);
    u_unl : forall y fy acc w z, fibers γ y = Some fy -> life fy = Unloading Σ acc w z ->
      (exists e, z = Some e) /\ (forall m, ~ In (USpawn Σ m) acc);
    u_disp : forall y fy, fibers γ y = Some fy -> disposed fy = false }.

  Lemma active_stuck γ γ' x fx acc w ℓ :
    UInv γ -> fibers γ x = Some fx -> life fx = Active Σ acc w ->
    In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> False.
  Proof.
    intros U Hx Hl Hin Hs.
    destruct (active_leave γ γ' x fx acc w ℓ Hx Hl Hin Hs) as (Ht & _).
    rewrite (target_is_of γ x w (u_act _ U x fx acc w Hx Hl)) in Ht; discriminate.
  Qed.

  Lemma vis_keep_U γ γ' x ℓ k p :
    UInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    visible γ k = Some p -> visible γ' k = Some p.
  Proof.
    intros U Hin Hs Hv; pose proof (u_t _ U) as T; pose proof (t_wf _ _ _ _ _ T) as W.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hfx].
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hfx)
      as (E1 & _ & _ & _ & E5).
    unfold Calculus.visible in Hv.
    destruct (binds γ k) as [b|] eqn:Hb; [|discriminate].
    destruct (fibers γ (owner b)) as [fo|] eqn:Hfo; [|discriminate].
    destruct (life fo) as [z|P acc w|acc w|acc w z] eqn:Hl; cbn in Hv; try discriminate.
    injection Hv as <-.
    assert (Hne : owner b <> x).
    { intros E; rewrite E, Hfx in Hfo; injection Hfo as <-.
      exact (active_stuck γ γ' x fx acc w ℓ U Hfx Hl Hin Hs). }
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo' & Hfo' & _ & Hko & _).
    rewrite Hfo in Hfo'; injection Hfo' as <-.
    assert (Hown : exists fo', fibers γ' (owner b) = Some fo' /\ life fo' = Active Σ acc w).
    { destruct (E1 (owner b) fo Hne Hfo) as [H|[H _]]; eexists; split; [exact H|exact Hl|exact H|exact Hl]. }
    destruct Hown as (fo' & Hfo' & Hl').
    unfold Calculus.visible.
    destruct (E5 k) as [Hk|[(b0 & b' & Hb0 & Hb' & Hp & Ho)|Hm]].
    - rewrite Hk, Hb, Hfo', Hl'; reflexivity.
    - rewrite Hb in Hb0; injection Hb0 as <-.
      rewrite Hb', Ho, Hfo', Hl', Hp; reflexivity.
    - exfalso.
      pose proof (wf_disjoint _ _ _ _ W (owner b) x fo fx Hne Hfo Hfx) as Hd.
      rewrite (overlaps_in k _ _ (kmem_In K_eq_dec k _ Hko) (kmem_In K_eq_dec k _ Hm)) in Hd.
      discriminate.
  Qed.

  Lemma target_keep_U γ γ' x ℓ y f f' w :
    UInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    fibers γ y = Some f -> fibers γ' y = Some f' -> fcomp f' = fcomp f ->
    disposed f' = disposed f -> target γ y = Some w -> target γ' y = Some w.
  Proof.
    intros U Hin Hs Hf Hf' Hc Hd Ht; unfold Calculus.target in *.
    rewrite Hf in Ht; rewrite Hf', Hc, Hd.
    destruct (disposed f); [discriminate|].
    exact (resolve_mono γ γ' _ w (fun k p => vis_keep_U γ γ' x ℓ k p U Hin Hs) Ht).
  Qed.

  Lemma uinv_step γ γ' x ℓ :
    UInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    UInv γ' /\ (forall y, y <> x -> fibers γ' y = fibers γ y) /\
    exists fx L, fibers γ x = Some fx /\ fibers γ' x = Some (mkF fx L) /\ L <> Inactive Σ None.
  Proof.
    intros U Hin Hs; pose proof (u_t _ U) as T.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hfx].
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hfx)
      as (E1 & _).
    assert (Hoth : forall y, y <> x -> fibers γ' y = fibers γ y).
    { intros y Hy; destruct (fibers γ' y) as [fy'|] eqn:Hy'.
      - destruct (others γ γ' x ℓ fx y fy' T Hin Hs Hfx Hy Hy') as (fy & Hfy & [->|(-> & Hsp)]);
          [symmetry; exact Hfy|exfalso].
        destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl; cbn in Hsp.
        + exact Hsp.
        + exact (proj2 (proj2 (u_load _ U x fx P acc w Hfx Hl)) y Hsp).
        + exact (active_stuck γ γ' x fx acc w ℓ U Hfx Hl Hin Hs).
        + exact (proj2 (u_unl _ U x fx acc w z Hfx Hl) y Hsp).
      - destruct (fibers γ y) as [fy|] eqn:Hfy; [|reflexivity].
        exfalso; destruct (E1 y fy Hy Hfy) as [H|[H _]]; congruence. }
    (* every case ends with a new record [mkF fx L] whose life is good *)
    assert (Build : forall L,
      fibers γ' x = Some (mkF fx L) ->
      (forall acc w, L = Active Σ acc w -> target γ x = Some w) ->
      (forall P acc w, L = Loading Σ P acc w -> target γ x = Some w /\
         (forall c, ~ SpawnIn Σ c P) /\ (forall m, ~ In (USpawn Σ m) acc)) ->
      (forall acc w z, L = Unloading Σ acc w z -> (exists e, z = Some e) /\
         (forall m, ~ In (USpawn Σ m) acc)) ->
      UInv γ').
    { intros L Hx' HA HL HU.
      assert (TK : forall y f f' w, fibers γ y = Some f -> fibers γ' y = Some f' ->
                fcomp f' = fcomp f -> disposed f' = disposed f -> target γ y = Some w ->
                target γ' y = Some w)
        by (intros; eapply target_keep_U; eassumption).
      constructor.
      - exact (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ T Hs).
      - intros y fy acc w Hy Hl; destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hx' in Hy; injection Hy as <-; cbn in Hl.
          exact (TK x fx _ w Hfx Hx' eq_refl eq_refl (HA acc w Hl)).
        + rewrite (Hoth y Hyx) in Hy.
          exact (TK y fy fy w Hy (eq_trans (Hoth y Hyx) Hy) eq_refl eq_refl (u_act _ U y fy acc w Hy Hl)).
      - intros y fy P acc w Hy Hl; destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hx' in Hy; injection Hy as <-; cbn in Hl.
          destruct (HL P acc w Hl) as (Ht & H2 & H3).
          split; [exact (TK x fx _ w Hfx Hx' eq_refl eq_refl Ht)|split; assumption].
        + rewrite (Hoth y Hyx) in Hy.
          destruct (u_load _ U y fy P acc w Hy Hl) as (Ht & H2 & H3).
          split; [exact (TK y fy fy w Hy (eq_trans (Hoth y Hyx) Hy) eq_refl eq_refl Ht)|split; assumption].
      - intros y fy acc w z Hy Hl; destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hx' in Hy; injection Hy as <-; cbn in Hl; exact (HU acc w z Hl).
        + rewrite (Hoth y Hyx) in Hy; exact (u_unl _ U y fy acc w z Hy Hl).
      - intros y fy Hy; destruct (Nat.eq_dec y x) as [->|Hyx].
        + rewrite Hx' in Hy; injection Hy as <-; exact (u_disp _ U x fx Hfx).
        + rewrite (Hoth y Hyx) in Hy; exact (u_disp _ U y fy Hy). }
    destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl.
    - destruct (inactive_step γ γ' x fx z ℓ Hfx Hl Hin Hs)
        as [(_ & w & -> & Ht & ->)|(_ & Hd & _)].
      + assert (Hx' : fibers (set_life Σ γ x fx (Loading Σ (cbody (fcomp fx)) [] w)) x =
                      Some (mkF fx (Loading Σ (cbody (fcomp fx)) [] w)))
          by (rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
        split; [|split; [exact Hoth|exists fx, (Loading Σ (cbody (fcomp fx)) [] w);
                                   split; [exact Hfx|split; [exact Hx'|discriminate]]]].
        apply (Build _ Hx'); [intros; discriminate| |intros; discriminate].
        intros P acc w' E; injection E as <- <- <-.
        split; [exact Ht|split; [intros c; apply Hns|intros m []]].
      + rewrite (u_disp _ U x fx Hfx) in Hd; discriminate.
    - destruct (u_load _ U x fx P acc w Hfx Hl) as (Ht & HnsP & Hnu).
      destruct (loading_step γ γ' x fx P acc w ℓ Hfx Hl Hin Hs) as [(Hm & ->)|(Hti & _)].
      + destruct (load_life γ x fx P acc w) as (L & Hx' & HLc).
        split; [|split; [exact Hoth|exists fx, L; split; [exact Hfx|split; [exact Hx'|]]]].
        * apply (Build L Hx').
          -- intros acc' w' E; destruct HLc as [(-> & EL)|[(e & EL)|(P' & u & EL & _)]];
               rewrite EL in E; try discriminate.
             injection E as <- <-; apply target_of_is; exact Hm.
          -- intros P' acc' w' E.
             destruct HLc as [(_ & EL)|[(e & EL)|(P'' & u & EL & Hsub & Hu)]];
               rewrite EL in E; try discriminate.
             injection E as <- <- <-.
             split; [exact Ht|split].
             ++ intros c Hc; exact (HnsP c (Hsub c Hc)).
             ++ intros m [Eu|Hm']; [destruct (Hu m Eu) as (c & Hc); exact (HnsP c Hc)|exact (Hnu m Hm')].
          -- intros acc' w' z E.
             destruct HLc as [(_ & EL)|[(e & EL)|(P'' & u & EL & _)]];
               rewrite EL in E; try discriminate.
             injection E as <- <- <-; split; [exists e; reflexivity|exact Hnu].
        * intros E; destruct HLc as [(_ & EL)|[(e & EL)|(P'' & u & EL & _)]]; rewrite EL in E; discriminate.
      + rewrite (target_is_of γ x w Ht) in Hti; discriminate.
    - exfalso; exact (active_stuck γ γ' x fx acc w ℓ U Hfx Hl Hin Hs).
    - destruct (u_unl _ U x fx acc w z Hfx Hl) as ((e & ->) & Hnu).
      destruct (unloading_step2 γ γ' x fx acc w (Some e) ℓ Hfx Hl Hin Hs)
        as [(u & acc' & -> & _ & Hu)|[(m & acc' & g & -> & _ & _)|(-> & ->)]].
      + destruct (undo_step_shape K_eq_dec Σ γ γ' x fx u acc' w (Some e) Hu) as (Hf & _).
        assert (Hx' : fibers γ' x = Some (mkF fx (Unloading Σ acc' w (Some e))))
          by (rewrite Hf, fibers_set_life, Nat.eqb_refl; reflexivity).
        split; [|split; [exact Hoth|eexists; eexists; split; [exact Hfx|split; [exact Hx'|discriminate]]]].
        apply (Build _ Hx'); [intros; discriminate|intros; discriminate|].
        intros a w' z E; injection E as <- <- <-.
        split; [exists e; reflexivity|intros m Hm; exact (Hnu m (or_intror Hm))].
      + exfalso; exact (Hnu m (or_introl eq_refl)).
      + assert (Hx' : fibers (set_life Σ γ x fx (Inactive Σ (Some e))) x =
                      Some (mkF fx (Inactive Σ (Some e))))
          by (rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
        split; [|split; [exact Hoth|eexists; eexists; split; [exact Hfx|split; [exact Hx'|discriminate]]]].
        apply (Build _ Hx'); intros; discriminate.
  Qed.

  Lemma u_count γ ls γ' n :
    UInv γ -> Lifecycle ls -> run_labels K_eq_dec Σ prog γ ls = Some γ' ->
    begins n ls <= 1 /\ (begins n ls = 1 -> idle γ n).
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ U Hl Hr; [cbn; split; [lia|discriminate]|].
    cbn [run_labels] in Hr; destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    destruct (uinv_step γ γa x ℓ U Hin Hs) as (Ua & Hoth & fx & L & Hfx & Hfx' & HL).
    destruct (IH γa Ua (fun ℓ' H => Hl ℓ' (or_intror H)) Hr) as [IH1 IH2].
    assert (Hidle : idle γa n -> idle γ n /\ n <> x).
    { intros (f & Hf & Hlf); destruct (Nat.eq_dec n x) as [->|Hnx].
      - rewrite Hfx' in Hf; injection Hf as <-; cbn in Hlf; contradiction.
      - split; [exists f; rewrite <- (Hoth n Hnx); auto|exact Hnx]. }
    destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m]; cbn [begins];
      try (split; [exact IH1|intros E; exact (proj1 (Hidle (IH2 E)))]).
    destruct (Nat.eqb_spec m n) as [->|Hmn].
    - assert (x = n) as -> by (cbn in Hin; intuition congruence).
      pose proof (begin_inactive γ γa n fx Hs Hfx) as Hli.
      assert (Hz : begins n ls = 0).
      { destruct (begins n ls) as [|[|k]] eqn:E; [reflexivity| |lia].
        exfalso; destruct (Hidle (IH2 eq_refl)) as [_ H]; exact (H eq_refl). }
      rewrite Hz; split; [lia|intros _; exists fx; auto].
    - cbn [Nat.add]; split; [exact IH1|intros E; exact (proj1 (Hidle (IH2 E)))].
  Qed.

  (** ** The down phase: nothing begins but [n0] *)

  Section Down.
    Variable n0 : nat.

    (** A fiber on its way down: unloading, Active without a target, or
        disposed. *)
    Definition DownF (γ : State) (y : nat) (fy : Fiber) : Prop :=
      (exists acc w z, life fy = Unloading Σ acc w z) \/
      (exists acc w, life fy = Active Σ acc w /\ target γ y = None) \/
      (exists z, life fy = Inactive Σ z /\ disposed fy = true).

    (** [y] still holds an undo item for [x]: a provision [x] resolves,
        or [x]'s spawn. *)
    Definition Link (fy : Fiber) (x : nat) (fx : Fiber) : Prop :=
      (exists k p, In (UProv Σ k p) (acc_of (life fy)) /\ is_installed Σ (life fx) = true /\
                   In (k, p) (view_of (life fx))) \/
      In (USpawn Σ x) (acc_of (life fy)).

    Record DInv (γ : State) : Prop := {
      d_t : TInv γ;
      d_load : forall y fy P acc w, fibers γ y = Some fy -> life fy <> Loading Σ P acc w;
      d_idle : forall y fy, y <> n0 -> fibers γ y = Some fy -> life fy = Inactive Σ None ->
        target γ y = None;
      d_unl : forall y fy acc w z, y <> n0 -> fibers γ y = Some fy ->
        life fy = Unloading Σ acc w z -> target γ y = None;
      d_act : forall y fy acc w, fibers γ y = Some fy -> life fy = Active Σ acc w ->
        target γ y = Some w \/ target γ y = None;
      d_disp : forall y fy, y <> n0 -> fibers γ y = Some fy -> disposed fy = true ->
        exists z fz, parent fy = Some z /\ fibers γ z = Some fz /\
          exists acc w e, life fz = Unloading Σ acc w e }.

    Lemma cause γ x fx :
      DInv γ -> x <> n0 -> fibers γ x = Some fx -> DownF γ x fx ->
      exists y fy, fibers γ y = Some fy /\ rank (fcomp fy) < rank (fcomp fx) /\
        (y = n0 \/ DownF γ y fy) /\ Link fy x fx.
    Proof.
      intros D Hx Hfx Hd; pose proof (d_t _ D) as T; pose proof (t_wf _ _ _ _ _ T) as W.
      destruct (disposed fx) eqn:Hdisp.
      - destruct (d_disp _ D x fx Hx Hfx Hdisp) as (z & fz & Hp & Hz & acc & w & e & Hl).
        destruct (wf_parent _ _ _ _ W x fx z Hfx Hp) as (fz' & Hz' & _ & Hsp).
        rewrite Hz in Hz'; injection Hz' as <-.
        exists z, fz; split; [exact Hz|split].
        + exact (child_rank K_eq_dec Σ prog Kb rank Hrank γ z fz x fx T Hz Hsp Hfx).
        + split; [right; left; exists acc, w, e; exact Hl|right; exact Hsp].
      - assert (Hi : is_installed Σ (life fx) = true /\ target γ x = None).
        { destruct Hd as [(acc & w & z & Hl)|[(acc & w & Hl & Ht)|(z & Hl & Hd')]].
          - rewrite Hl; split; [reflexivity|exact (d_unl _ D x fx acc w z Hx Hfx Hl)].
          - rewrite Hl; split; [reflexivity|exact Ht].
          - congruence. }
        destruct Hi as [Hi Ht].
        unfold Calculus.target in Ht; rewrite Hfx, Hdisp in Ht.
        destruct (resolve_fail γ _ Ht) as (k & Hk & Hv).
        pose proof (wf_view_keys _ _ _ _ W x fx Hfx Hi) as Hkeys; unfold fdeps in Hkeys.
        assert (Hkv : exists p, In (k, p) (view_of (life fx))).
        { assert (Hk' : In k (map fst (view_of (life fx)))) by (rewrite Hkeys; exact Hk).
          apply in_map_iff in Hk'; destruct Hk' as ([k' p] & E & Hin); cbn in E; subst k'.
          exists p; exact Hin. }
        destruct Hkv as (p & Hkp).
        destruct (wf_view _ _ _ _ W x fx k p Hfx Hkp) as (b & Hb & Hpb & _).
        destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & Hio & Hko & Hup).
        exists (owner b), fo; split; [exact Hfo|split].
        + exact (prov_rank K_eq_dec Σ prog rank Hrank fo fx k Hko Hk).
        + split.
          * destruct (Nat.eq_dec (owner b) n0) as [E|Hne]; [left; exact E|right].
            unfold Calculus.visible in Hv; rewrite Hb, Hfo in Hv.
            destruct (life fo) as [z|P acc w|acc w|acc w z] eqn:Hlo; cbn in Hio, Hv;
              try discriminate.
            -- exfalso; exact (d_load _ D (owner b) fo P acc w Hfo Hlo).
            -- left; exists acc, w, z; exact Hlo.
          * left; exists k, p; split; [rewrite <- Hpb; exact Hup|split; [exact Hi|exact Hkp]].
    Qed.

    (** Once [n0] is Inactive, nothing else is on its way down. *)
    Lemma no_down γ f0 z :
      DInv γ -> fibers γ n0 = Some f0 -> life f0 = Inactive Σ z ->
      forall x fx, x <> n0 -> fibers γ x = Some fx -> ~ DownF γ x fx.
    Proof.
      intros D H0 Hl0.
      assert (G : forall r x fx, rank (fcomp fx) < r -> x <> n0 -> fibers γ x = Some fx ->
                    ~ DownF γ x fx).
      { induction r as [|r IH]; intros x fx Hr Hx Hfx Hd; [lia|].
        destruct (cause γ x fx D Hx Hfx Hd) as (y & fy & Hy & Hry & Hdy & Hl).
        destruct (Nat.eq_dec y n0) as [->|Hyn].
        - rewrite H0 in Hy; injection Hy as <-.
          destruct Hl as [(k & p & Hin & _)|Hin]; rewrite Hl0 in Hin; cbn in Hin; contradiction.
        - destruct Hdy as [E|Hdy]; [contradiction|].
          exact (IH y fy ltac:(lia) Hyn Hy Hdy). }
      intros x fx; exact (G (S (rank (fcomp fx))) x fx (Nat.lt_succ_diag_r _)).
    Qed.

    (** The stepping fiber's own change in the down phase. *)
    Lemma own_D γ γ' x fx ℓ :
      TInv γ -> fibers γ x = Some fx -> (forall P acc w, life fx <> Loading Σ P acc w) ->
      (forall acc w, life fx = Active Σ acc w -> target γ x = Some w \/ target γ x = None) ->
      In ℓ (lifecycle_labels x) -> ℓ <> LBegin x -> step γ ℓ = Some γ' ->
      (exists z, life fx = Inactive Σ z /\ fibers γ' x = None) \/
      (exists acc w, life fx = Active Σ acc w /\ target γ x = None /\
         fibers γ' x = Some (mkF fx (Unloading Σ acc w None))) \/
      (exists acc w z, life fx = Unloading Σ acc w z /\
         (fibers γ' x = Some fx \/
          (exists u acc', acc = u :: acc' /\ fibers γ' x = Some (mkF fx (Unloading Σ acc' w z))) \/
          (acc = [] /\ fibers γ' x = Some (mkF fx (Inactive Σ z))))).
    Proof.
      intros T Hx Hnl Hact Hin Hne Hs.
      destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl.
      - destruct (inactive_step γ γ' x fx z ℓ Hx Hl Hin Hs) as [(E & _)|(_ & _ & Hn)];
          [contradiction|].
        left; exists z; auto.
      - exfalso; exact (Hnl P acc w eq_refl).
      - destruct (active_leave γ γ' x fx acc w ℓ Hx Hl Hin Hs) as (Ht & ->).
        right; left; exists acc, w; split; [reflexivity|split].
        + destruct (Hact acc w eq_refl) as [H|H]; [|exact H].
          rewrite (target_is_of γ x w H) in Ht; discriminate.
        + rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
      - right; right; exists acc, w, z; split; [reflexivity|].
        destruct (unloading_step2 γ γ' x fx acc w z ℓ Hx Hl Hin Hs)
          as [(u & acc' & -> & _ & Hu)|[(m & acc' & g & -> & Hg & ->)|(-> & ->)]].
        + right; left; exists u, acc'; split; [reflexivity|].
          destruct (undo_step_shape K_eq_dec Σ γ γ' x fx u acc' w z Hu) as (Hf & _).
          rewrite Hf, fibers_set_life, Nat.eqb_refl; reflexivity.
        + left.
          assert (Hmx : m <> x).
          { apply (own_item_ne K_eq_dec Σ prog Kb rank Hrank γ x fx m T Hx).
            rewrite Hl; left; reflexivity. }
          unfold Calculus.set_fiber, with_fibers, fupd; cbn [Calculus.fibers].
          destruct (Nat.eqb_spec x m); [congruence|exact Hx].
        + right; right; split; [reflexivity|rewrite fibers_set_life, Nat.eqb_refl; reflexivity].
    Qed.

    Lemma dinv_step γ γ' x ℓ :
      DInv γ -> In ℓ (lifecycle_labels x) -> ℓ <> LBegin x -> step γ ℓ = Some γ' -> DInv γ'.
    Proof.
      intros D Hin Hne Hs; pose proof (d_t _ D) as T; pose proof (t_wf _ _ _ _ _ T) as W.
      pose proof (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ T Hs) as T'.
      pose proof (t_wf _ _ _ _ _ T') as W'.
      destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hfx].
      pose proof (fun P acc w => d_load _ D x fx P acc w Hfx) as NL.
      pose proof (own_D γ γ' x fx ℓ T Hfx NL (fun acc w => d_act _ D x fx acc w Hfx) Hin Hne Hs) as Own.
      (* fibers Active at [γ'] were Active, with the same life, at [γ] *)
      assert (A : forall o f', fibers γ' o = Some f' -> is_active (life f') = true ->
                    exists f, fibers γ o = Some f /\ life f = life f').
      { intros o f' Ho Ha; destruct (Nat.eq_dec o x) as [->|Hox].
        - destruct Own as [(z & _ & Hn)|[(acc & w & _ & _ & Hn)|(acc & w & z & _ & [Hn|[(u & acc' & _ & Hn)|(_ & Hn)]])]];
            rewrite Hn in Ho; try discriminate; injection Ho as <-; try (cbn in Ha; discriminate).
          exists fx; auto.
        - destruct (others_nl γ γ' x ℓ fx o f' T Hin Hs Hfx NL Hox Ho) as (f & Hf & [->|(-> & _)]);
            exists f; auto. }
      assert (TL : forall y w, target γ' y = Some w -> target γ y = Some w).
      { intros y w; apply target_le; [intros k p; apply vis_le; auto|].
        intros f' Hy'; destruct (Nat.eq_dec y x) as [->|Hyx].
        - exists fx; split; [exact Hfx|].
          destruct Own as [(z & _ & Hn)|[(acc & w' & _ & _ & Hn)|(acc & w' & z & _ & [Hn|[(u & acc' & _ & Hn)|(_ & Hn)]])]];
            rewrite Hn in Hy'; try discriminate; injection Hy' as <-; split; auto.
        - destruct (others_nl γ γ' x ℓ fx y f' T Hin Hs Hfx NL Hyx Hy') as (f & Hf & [->|(-> & _)]);
            exists f; split; auto; split; [reflexivity|cbn; discriminate]. }
      assert (TN : forall y, target γ y = None -> target γ' y = None).
      { intros y H; destruct (target γ' y) as [w|] eqn:E; [|reflexivity].
        rewrite (TL y w E) in H; discriminate. }
      (* a fiber other than [x] keeps its life *)
      assert (Same : forall y fy', y <> x -> fibers γ' y = Some fy' ->
                       exists fy, fibers γ y = Some fy /\ life fy' = life fy).
      { intros y fy' Hyx Hy'.
        destruct (others_nl γ γ' x ℓ fx y fy' T Hin Hs Hfx NL Hyx Hy') as (fy & Hfy & [->|(-> & _)]);
          exists fy; auto. }
      (* a fiber that holds a spawn item and is Unloading (or is [x]) is
         Unloading after the step *)
      assert (Unl : forall z fz y, fibers γ z = Some fz -> In (USpawn Σ y) (acc_of (life fz)) ->
                (z = x \/ exists acc w e, life fz = Unloading Σ acc w e) ->
                exists fz', fibers γ' z = Some fz' /\ exists acc w e, life fz' = Unloading Σ acc w e).
      { intros z fz y Hz Hsp Hc; destruct (Nat.eq_dec z x) as [->|Hzx].
        - rewrite Hfx in Hz; injection Hz as <-.
          destruct Own as [(z & Hl & _)|[(acc & w & Hl & _ & Hn)|(acc & w & e & Hl & [Hn|[(u & acc' & _ & Hn)|(E & _)]])]].
          + rewrite Hl in Hsp; destruct Hsp.
          + eexists; split; [exact Hn|do 3 eexists; reflexivity].
          + eexists; split; [exact Hn|exists acc, w, e; exact Hl].
          + eexists; split; [exact Hn|do 3 eexists; reflexivity].
          + rewrite Hl, E in Hsp; destruct Hsp.
        - destruct Hc as [E|(acc & w & e & Hl)]; [contradiction|].
          destruct (kept γ γ' x ℓ fx z fz T Hin Hs Hfx Hzx Hz) as (fz' & Hz' & Hl').
          exists fz'; split; [exact Hz'|exists acc, w, e; rewrite Hl'; exact Hl]. }
      constructor.
      - exact T'.
      - intros y fy' P acc w Hy' Hl'; destruct (Nat.eq_dec y x) as [->|Hyx].
        + destruct Own as [(z & _ & Hn)|[(a & w' & _ & _ & Hn)|(a & w' & z & _ & [Hn|[(u & acc' & _ & Hn)|(_ & Hn)]])]];
            rewrite Hn in Hy'; try discriminate; injection Hy' as <-;
            first [cbn in Hl'; discriminate | exact (d_load _ D x fx P acc w Hfx Hl')].
        + destruct (Same y fy' Hyx Hy') as (fy & Hy & E); rewrite E in Hl'.
          exact (d_load _ D y fy P acc w Hy Hl').
      - intros y fy' Hyn Hy' Hl'; apply TN; destruct (Nat.eq_dec y x) as [->|Hyx].
        + destruct Own as [(z & _ & Hn)|[(a & w' & _ & _ & Hn)|(a & w' & z & Hl & [Hn|[(u & acc' & _ & Hn)|(_ & Hn)]])]];
            rewrite Hn in Hy'; try discriminate; injection Hy' as <-; cbn in Hl';
            first [ discriminate | rewrite Hl in Hl'; discriminate
                  | injection Hl' as ->; exact (d_unl _ D x fx a w' None Hyn Hfx Hl) ].
        + destruct (Same y fy' Hyx Hy') as (fy & Hy & E); rewrite E in Hl'.
          exact (d_idle _ D y fy Hyn Hy Hl').
      - intros y fy' acc w z Hyn Hy' Hl'; apply TN; destruct (Nat.eq_dec y x) as [->|Hyx].
        + destruct Own as [(z' & _ & Hn)|[(a & w' & _ & Ht & Hn)|(a & w' & z' & Hl & _)]].
          * rewrite Hn in Hy'; discriminate.
          * exact Ht.
          * exact (d_unl _ D x fx a w' z' Hyn Hfx Hl).
        + destruct (Same y fy' Hyx Hy') as (fy & Hy & E); rewrite E in Hl'.
          exact (d_unl _ D y fy acc w z Hyn Hy Hl').
      - intros y fy' acc w Hy' Hl'.
        assert (Hy : exists fy, fibers γ y = Some fy /\ life fy = Active Σ acc w).
        { destruct (Nat.eq_dec y x) as [->|Hyx].
          - destruct Own as [(z & _ & Hn)|[(a & w' & _ & _ & Hn)|(a & w' & z & Hl & [Hn|[(u & acc' & _ & Hn)|(_ & Hn)]])]];
              rewrite Hn in Hy'; try discriminate; injection Hy' as <-; cbn in Hl'; try discriminate.
            rewrite Hl in Hl'; discriminate.
          - destruct (Same y fy' Hyx Hy') as (fy & Hy & E); exists fy; rewrite <- E; auto. }
        destruct Hy as (fy & Hy & Hl).
        destruct (target γ' y) as [w'|] eqn:Ht; [|right; reflexivity].
        left; pose proof (TL y w' Ht) as Ht0.
        destruct (d_act _ D y fy acc w Hy Hl) as [H|H]; rewrite Ht0 in H; [exact H|discriminate].
      - intros y fy' Hyn Hy' Hd'.
        (* where the disposal comes from *)
        assert (Src : exists fy, fibers γ y = Some fy /\ parent fy' = parent fy /\
                  ((disposed fy = true) \/ (y <> x /\ In (USpawn Σ y) (acc_of (life fx))))).
        { destruct (Nat.eq_dec y x) as [->|Hyx].
          - exists fx; split; [exact Hfx|].
            destruct Own as [(z & _ & Hn)|[(a & w' & _ & _ & Hn)|(a & w' & z & _ & [Hn|[(u & acc' & _ & Hn)|(_ & Hn)]])]];
              rewrite Hn in Hy'; try discriminate; injection Hy' as <-; cbn in Hd' |- *;
              (split; [reflexivity|left; exact Hd']).
          - destruct (others_nl γ γ' x ℓ fx y fy' T Hin Hs Hfx NL Hyx Hy') as (fy & Hfy & [->|(-> & Hsp)]).
            + exists fy; split; [exact Hfy|split; [reflexivity|left; exact Hd']].
            + exists fy; split; [exact Hfy|split; [reflexivity|right; split; [exact Hyx|exact Hsp]]]. }
        destruct Src as (fy & Hy & Hp & [Hd|(Hyx & Hsp)]).
        + destruct (d_disp _ D y fy Hyn Hy Hd) as (z & fz & Hpz & Hz & acc & w & e & Hl).
          destruct (wf_parent _ _ _ _ W y fy z Hy Hpz) as (fz' & Hz' & _ & Hsp).
          rewrite Hz in Hz'; injection Hz' as <-.
          destruct (Unl z fz y Hz Hsp (or_intror (ex_intro _ acc (ex_intro _ w (ex_intro _ e Hl)))))
            as (fz' & Hz' & HU).
          exists z, fz'; split; [rewrite Hp; exact Hpz|split; [exact Hz'|exact HU]].
        + pose proof (t_so _ _ _ _ _ T x fx y fy Hfx Hsp Hy) as Hpx.
          destruct (Unl x fx y Hfx Hsp (or_introl eq_refl)) as (fx' & Hx' & HU).
          exists x, fx'; split; [rewrite Hp; exact Hpx|split; [exact Hx'|exact HU]].
    Qed.

    (** At [n0]'s [L-Begin] the down phase is over. *)
    Lemma d_to_u γ γ' : DInv γ -> step γ (LBegin n0) = Some γ' -> UInv γ'.
    Proof.
      intros D Hs; pose proof (d_t _ D) as T.
      destruct (lstep_present K_eq_dec Σ prog γ γ' n0 (LBegin n0) (or_introl eq_refl) Hs) as [f0 H0].
      pose proof (begin_inactive γ γ' n0 f0 Hs H0) as Hl0.
      destruct (inactive_step γ γ' n0 f0 None (LBegin n0) H0 Hl0 (or_introl eq_refl) Hs)
        as [(_ & w & _ & Ht & ->)|(E & _)]; [|discriminate].
      pose proof (no_down γ f0 None D H0 Hl0) as ND.
      set (L := Loading Σ (cbody (fcomp f0)) [] w).
      assert (Hv : forall k, visible (set_life Σ γ n0 f0 L) k = visible γ k)
        by (intros k; apply vis_set_life; [exact H0|rewrite Hl0; reflexivity]).
      assert (Htg : forall y, target (set_life Σ γ n0 f0 L) y = target γ y)
        by (intros y; apply target_set_life; [exact H0|exact Hv]).
      constructor.
      - exact (tinv_step K_eq_dec Σ prog Kb HK γ _ (LBegin n0) T Hs).
      - intros y fy acc w' Hy Hl; rewrite Htg; rewrite fibers_set_life in Hy.
        destruct (Nat.eqb_spec y n0) as [->|Hyn]; [injection Hy as <-; cbn in Hl; discriminate|].
        destruct (d_act _ D y fy acc w' Hy Hl) as [H|H]; [exact H|].
        exfalso; apply (ND y fy Hyn Hy); right; left; exists acc, w'; auto.
      - intros y fy P acc w' Hy Hl; rewrite Htg; rewrite fibers_set_life in Hy.
        destruct (Nat.eqb_spec y n0) as [->|Hyn].
        + injection Hy as <-; cbn in Hl; subst L; injection Hl as <- <- <-.
          split; [exact Ht|split; [intros c; apply Hns|intros m []]].
        + exfalso; exact (d_load _ D y fy P acc w' Hy Hl).
      - intros y fy acc w' z Hy Hl; rewrite fibers_set_life in Hy.
        destruct (Nat.eqb_spec y n0) as [->|Hyn]; [injection Hy as <-; cbn in Hl; discriminate|].
        exfalso; apply (ND y fy Hyn Hy); left; exists acc, w', z; exact Hl.
      - intros y fy Hy; rewrite fibers_set_life in Hy.
        destruct (Nat.eqb_spec y n0) as [->|Hyn].
        + injection Hy as <-; exact (undisposed γ n0 f0 w H0 Ht).
        + destruct (disposed fy) eqn:Hd; [exfalso|reflexivity].
          destruct (life fy) as [z|P acc w'|acc w'|acc w' z] eqn:Hl.
          * apply (ND y fy Hyn Hy); right; right; exists z; auto.
          * exact (d_load _ D y fy P acc w' Hy Hl).
          * destruct (d_act _ D y fy acc w' Hy Hl) as [H|H].
            -- rewrite (undisposed γ y fy w' Hy H) in Hd; discriminate.
            -- apply (ND y fy Hyn Hy); right; left; exists acc, w'; auto.
          * apply (ND y fy Hyn Hy); left; exists acc, w', z; exact Hl.
    Qed.

    Lemma d_count γ ls γ' n :
      DInv γ -> Lifecycle ls -> run_labels K_eq_dec Σ prog γ ls = Some γ' -> begins n ls <= 1.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ D Hl Hr; [cbn; lia|].
      cbn [run_labels] in Hr; destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
      destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
      assert (Hl' : Lifecycle ls) by (intros ℓ' H; apply Hl; right; exact H).
      destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m];
        try (cbn [begins]; apply (IH γa); [apply (dinv_step γ γa x _ D Hin); [discriminate|exact Hs]
                                          |exact Hl'|exact Hr]).
      assert (x = m) as -> by (cbn in Hin; intuition congruence).
      destruct (lstep_present K_eq_dec Σ prog γ γa m (LBegin m) Hin Hs) as [fm Hfm].
      pose proof (begin_inactive γ γa m fm Hs Hfm) as Hli.
      destruct (inactive_step γ γa m fm None (LBegin m) Hfm Hli Hin Hs)
        as [(_ & w & _ & Ht & Ha)|(E & _)]; [|discriminate].
      destruct (Nat.eq_dec m n0) as [->|Hmn];
        [|rewrite (d_idle _ D m fm Hmn Hfm Hli) in Ht; discriminate].
      pose proof (d_to_u γ γa D Hs) as Ua.
      destruct (u_count γa ls γ' n Ua Hl' Hr) as [H1 H2].
      cbn [begins]; destruct (Nat.eqb_spec n0 n) as [->|Hn]; [|cbn [Nat.add]; exact H1].
      assert (begins n ls = 0); [|lia].
      destruct (begins n ls) as [|[|k]] eqn:E; [reflexivity| |lia].
      exfalso; destruct (H2 eq_refl) as (f & Hf & Hlf).
      rewrite Ha, fibers_set_life, Nat.eqb_refl in Hf; injection Hf as <-; cbn in Hlf; discriminate.
    Qed.

    (** The state right after one input at a settled state starts the
        down phase. *)
    Lemma dinv_input γ0 ℓ0 γ1 :
      TInv γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 -> DInv γ1.
    Proof.
      intros T0 Hset Hi Hs.
      pose proof (t_wf _ _ _ _ _ T0) as W0.
      pose proof (tinv_step K_eq_dec Σ prog Kb HK γ0 γ1 ℓ0 T0 Hs) as T1.
      pose proof (t_wf _ _ _ _ _ T1) as W1.
      destruct (input_shape K_eq_dec Σ prog γ0 γ1 ℓ0 n0 Hi Hs) as [_ Hoth].
      (* what the input did to [n0] *)
      assert (N0 : forall f1, fibers γ1 n0 = Some f1 ->
                (forall P acc w, life f1 <> Loading Σ P acc w) /\
                (forall acc w, life f1 = Active Σ acc w -> disposed f1 = true /\
                   exists f0, fibers γ0 n0 = Some f0 /\ life f0 = life f1)).
      { intros f1 H1.
        destruct Hi as [(c & -> & ->)|[ -> |[ -> | -> ]]]; cbn [step] in Hs.
        - match type of Hs with context [if ?b then _ else _] => destruct b end; [discriminate|].
          injection Hs as <-; cbn in H1; unfold fupd in H1; rewrite Nat.eqb_refl in H1.
          injection H1 as <-; cbn; split; [intros; discriminate|intros; discriminate].
        - destruct (fibers γ0 n0) as [f|] eqn:Hf; [|discriminate]; injection Hs as <-.
          cbn in H1; unfold fupd in H1; rewrite Nat.eqb_refl in H1; injection H1 as <-; cbn.
          pose proof (Hset n0 f Hf) as S0; unfold Progress.settled_fiber in S0.
          split.
          + intros P acc w E; rewrite E in S0; exact S0.
          + intros acc w E; split; [reflexivity|exists f; auto].
        - destruct (restart_shape K_eq_dec Σ prog γ0 γ1 n0 Hs) as (f & acc & w & Hf & _ & _ & ->).
          rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-; cbn.
          split; intros; discriminate.
        - destruct (fibers γ0 n0) as [f|] eqn:Hf; [|discriminate].
          destruct (life f) as [[e|]| | |] eqn:Hl; try discriminate; injection Hs as <-.
          rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-; cbn.
          split; intros; discriminate. }
      assert (A : forall o f', fibers γ1 o = Some f' -> is_active (life f') = true ->
                    exists f, fibers γ0 o = Some f /\ life f = life f').
      { intros o f' Ho Ha; destruct (Nat.eq_dec o n0) as [->|Hon].
        - destruct (N0 f' Ho) as [_ HA].
          destruct (life f') as [z|P acc w|acc w|acc w z] eqn:Hl; cbn in Ha; try discriminate.
          destruct (HA acc w eq_refl) as [_ (f0 & Hf0 & E)]; exists f0; split; [exact Hf0|rewrite E; reflexivity].
        - exists f'; split; [rewrite <- (Hoth o Hon); exact Ho|reflexivity]. }
      assert (TN : forall y, y <> n0 -> target γ0 y = None -> target γ1 y = None).
      { intros y Hyn H; destruct (target γ1 y) as [w|] eqn:E; [|reflexivity].
        assert (target γ0 y = Some w); [|congruence].
        apply (target_le γ0 γ1 y w); [intros k p; apply vis_le; auto| |exact E].
        intros f' Hy'; exists f'; split; [rewrite <- (Hoth y Hyn); exact Hy'|auto]. }
      constructor.
      - exact T1.
      - intros y fy P acc w Hy Hl; destruct (Nat.eq_dec y n0) as [->|Hyn].
        + exact (proj1 (N0 fy Hy) P acc w Hl).
        + rewrite (Hoth y Hyn) in Hy; pose proof (Hset y fy Hy) as S0.
          unfold Progress.settled_fiber in S0; rewrite Hl in S0; exact S0.
      - intros y fy Hyn Hy Hl; apply (TN y Hyn).
        rewrite (Hoth y Hyn) in Hy; pose proof (Hset y fy Hy) as S0.
        unfold Progress.settled_fiber in S0; rewrite Hl in S0; exact (proj2 S0).
      - intros y fy acc w z Hyn Hy Hl.
        rewrite (Hoth y Hyn) in Hy; pose proof (Hset y fy Hy) as S0.
        unfold Progress.settled_fiber in S0; rewrite Hl in S0; contradiction.
      - intros y fy acc w Hy Hl; destruct (Nat.eq_dec y n0) as [->|Hyn].
        + destruct (proj2 (N0 fy Hy) acc w Hl) as [Hd _]; right.
          unfold Calculus.target; rewrite Hy, Hd; reflexivity.
        + rewrite (Hoth y Hyn) in Hy; pose proof (Hset y fy Hy) as S0.
          unfold Progress.settled_fiber in S0; rewrite Hl in S0.
          destruct (target γ1 y) as [w'|] eqn:E; [left|right; reflexivity].
          assert (target γ0 y = Some w'); [|congruence].
          apply (target_le γ0 γ1 y w'); [intros k p; apply vis_le; auto| |exact E].
          intros f' Hy'; exists f'; split; [rewrite <- (Hoth y Hyn); exact Hy'|auto].
      - intros y fy Hyn Hy Hd.
        rewrite (Hoth y Hyn) in Hy; pose proof (Hset y fy Hy) as S0.
        unfold Progress.settled_fiber in S0.
        destruct (life fy) as [[e|]|P acc w|acc w|acc w z]; try contradiction.
        + congruence.
        + destruct S0 as [S0 _]; congruence.
        + rewrite (undisposed γ0 y fy w Hy S0) in Hd; discriminate.
    Qed.

    (** A reaction at a settled state is also an input: its new child
        [n0 = next γ0] is the fiber it acts on, and the reacting fiber
        only gains the spawn item. *)
    Lemma dinv_react γ0 n i γ1 :
      TInv γ0 -> settled Σ prog γ0 -> n0 = next Σ γ0 -> step γ0 (OReact n i) = Some γ1 -> DInv γ1.
    Proof.
      intros T0 Hset Hn0 Hs.
      pose proof (tinv_step K_eq_dec Σ prog Kb HK γ0 γ1 _ T0 Hs) as T1.
      pose proof (t_wf _ _ _ _ _ T0) as W0.
      cbn [step] in Hs.
      destruct (fibers γ0 n) as [f|] eqn:Hf; [|discriminate].
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|]; [|discriminate].
      destruct (disposed f) eqn:Hd; [discriminate|].
      cbn [orb] in Hs; match type of Hs with context [if ?b then _ else _] => destruct b end;
        [discriminate|]; injection Hs as <-.
      assert (Hm : fibers γ0 n0 = None).
      { destruct (fibers γ0 n0) as [g|] eqn:E; [|reflexivity].
        pose proof (wf_names _ _ _ _ W0 n0 g E); lia. }
      assert (Hnm : n <> n0) by congruence.
      match goal with |- DInv ?g => set (γ1 := g) end.
      assert (Fy : forall y, fibers γ1 y =
                if Nat.eqb y n then Some (mkFiber (fcomp f) (parent f) false (Active Σ (USpawn Σ (next Σ γ0) :: acc) w))
                else if Nat.eqb y n0 then Some (mkFiber c (Some n) false (Inactive Σ None))
                else fibers γ0 y).
      { intros y; unfold γ1; rewrite fibers_set_life, Hd; cbn; unfold fupd; subst n0; reflexivity. }
      assert (Oth : forall y, y <> n -> y <> n0 -> fibers γ1 y = fibers γ0 y).
      { intros y H1 H2; rewrite Fy; apply Nat.eqb_neq in H1, H2; rewrite H1, H2; reflexivity. }
      assert (Vis : forall k, visible γ1 k = visible γ0 k).
      { intros k; unfold Calculus.visible; change (binds γ1) with (binds γ0).
        destruct (binds γ0 k) as [b|]; [|reflexivity].
        rewrite Fy; destruct (Nat.eqb_spec (owner b) n) as [->|H1]; [rewrite Hf, Hl; reflexivity|].
        destruct (Nat.eqb_spec (owner b) n0) as [->|H2]; [rewrite Hm; reflexivity|reflexivity]. }
      assert (Res : forall ks, resolve γ1 ks = resolve γ0 ks).
      { induction ks as [|k ks IH]; cbn; [reflexivity|]; rewrite Vis, IH; reflexivity. }
      assert (Tg : forall y, y <> n0 -> target γ1 y = target γ0 y).
      { intros y Hy; unfold Calculus.target; rewrite Fy.
        destruct (Nat.eqb_spec y n) as [->|H1]; [rewrite Hf, Hd; cbn; apply Res|].
        apply Nat.eqb_neq in Hy; rewrite Hy.
        destruct (fibers γ0 y) as [g|]; [|reflexivity].
        destruct (disposed g); [reflexivity|apply Res]. }
      assert (Sy : forall y fy, y <> n -> y <> n0 -> fibers γ1 y = Some fy ->
                     fibers γ0 y = Some fy /\ Progress.settled_fiber Σ prog γ0 y fy).
      { intros y fy H1 H2 Hy; rewrite (Oth y H1 H2) in Hy; split; [exact Hy|exact (Hset y fy Hy)]. }
      assert (Hn : fibers γ1 n = Some (mkFiber (fcomp f) (parent f) false (Active Σ (USpawn Σ (next Σ γ0) :: acc) w))).
      { rewrite Fy, Nat.eqb_refl; reflexivity. }
      assert (Hm1 : fibers γ1 n0 = Some (mkFiber c (Some n) false (Inactive Σ None))).
      { rewrite Fy; apply Nat.eqb_neq in Hnm; rewrite Nat.eqb_sym, Hnm, Nat.eqb_refl; reflexivity. }
      pose proof (Hset n f Hf) as Sn; unfold Progress.settled_fiber in Sn; rewrite Hl in Sn.
      constructor.
      - exact T1.
      - intros y fy P' acc' w' Hy E.
        destruct (Nat.eq_dec y n) as [->|H1]; [rewrite Hn in Hy; injection Hy as <-; discriminate|].
        destruct (Nat.eq_dec y n0) as [->|H2]; [rewrite Hm1 in Hy; injection Hy as <-; discriminate|].
        destruct (Sy y fy H1 H2 Hy) as [_ S0]; unfold Progress.settled_fiber in S0; rewrite E in S0; exact S0.
      - intros y fy H2 Hy E.
        destruct (Nat.eq_dec y n) as [->|H1]; [rewrite Hn in Hy; injection Hy as <-; discriminate|].
        destruct (Sy y fy H1 H2 Hy) as [_ S0]; unfold Progress.settled_fiber in S0; rewrite E in S0.
        rewrite (Tg y H2); exact (proj2 S0).
      - intros y fy acc' w' z' H2 Hy E.
        destruct (Nat.eq_dec y n) as [->|H1]; [rewrite Hn in Hy; injection Hy as <-; discriminate|].
        destruct (Sy y fy H1 H2 Hy) as [_ S0]; unfold Progress.settled_fiber in S0; rewrite E in S0; contradiction.
      - intros y fy acc' w' Hy E.
        destruct (Nat.eq_dec y n) as [->|H1].
        + rewrite Hn in Hy; injection Hy as <-; cbn in E; injection E as _ <-.
          left; rewrite (Tg n Hnm); exact Sn.
        + destruct (Nat.eq_dec y n0) as [->|H2]; [rewrite Hm1 in Hy; injection Hy as <-; discriminate|].
          destruct (Sy y fy H1 H2 Hy) as [_ S0]; unfold Progress.settled_fiber in S0; rewrite E in S0.
          left; rewrite (Tg y H2); exact S0.
      - intros y fy H2 Hy E.
        destruct (Nat.eq_dec y n) as [->|H1]; [rewrite Hn in Hy; injection Hy as <-; discriminate|].
        destruct (Sy y fy H1 H2 Hy) as [Hy0 S0]; unfold Progress.settled_fiber in S0.
        destruct (life fy) as [[e|]|P' acc' w'|acc' w'|acc' w' z']; try contradiction.
        + congruence.
        + destruct S0 as [S0 _]; congruence.
        + rewrite (undisposed γ0 y fy w' Hy0 S0) in E; discriminate.
    Qed.
  End Down.

  (** L4. One input at a settled state, then any run of lifecycle steps:
      without spawns, every fiber name begins at most once. *)
  Theorem reach_L4 γ0 ℓ0 n0 γ1 ls γ n :
    TInv γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 ->
    Lifecycle ls -> run_labels K_eq_dec Σ prog γ1 ls = Some γ -> begins n ls <= 1.
  Proof.
    intros T0 Hset Hi Hs Hl Hr.
    exact (d_count n0 γ1 ls γ n (dinv_input n0 γ0 ℓ0 γ1 T0 Hset Hi Hs) Hl Hr).
  Qed.

  (** L4 for a reaction as the one input: a reaction at a settled state,
      then any run of lifecycle steps, and every fiber name begins at most
      once. The handler is a component like any other, so it does not
      spawn either. *)
  Theorem reach_L4_react γ0 n i γ1 ls γ x :
    TInv γ0 -> settled Σ prog γ0 -> step γ0 (OReact n i) = Some γ1 ->
    Lifecycle ls -> run_labels K_eq_dec Σ prog γ1 ls = Some γ -> begins x ls <= 1.
  Proof.
    intros T0 Hset Hs Hl Hr.
    exact (d_count (next Σ γ0) γ1 ls γ x (dinv_react (next Σ γ0) γ0 n i γ1 T0 Hset eq_refl Hs) Hl Hr).
  Qed.
End ReachOnce.
