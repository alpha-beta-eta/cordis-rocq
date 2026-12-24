(** * L4 with spawn, when no loading fiber rolls back its spawns (docs/properties/LOCALITY.md, section 3.2)

    [ReachOnce.reach_L4] assumes no component body spawns, and
    [ReachSpawn.twice] shows that with spawn it fails already for one
    input: a loading fiber whose spawned children are Active fails, its
    rollback takes the children's bindings away in the middle of the up
    phase, and a dependent begins again.

    Here bodies may spawn. The run instead must not contain such a
    rollback: whenever a load step fails, the failing fiber holds no
    spawn item ([SafeStep], [SafeRun]). Then one input at a settled
    state, followed by any run of lifecycle steps under any schedule,
    begins every fiber name at most once ([reach_L4_safe]); likewise
    for a reaction as the input ([reach_L4_react_safe]). A run with no
    load failure at all is safe ([nofail_safe], [reach_L4_nofail]). The
    run of [ReachSpawn.twice] is not safe ([twice_unsafe]).

    The two phases of [ReachOnce] carry over.

    - The down phase ([ReachOnce.DInv]) never needed the absence of
      spawn: nothing is Loading in it, so no step creates a fiber
      ([ReachOnce.no_new]); [ReachOnce.dinv_step] no longer assumes it.
    - The up phase ([UInvS]) is [ReachOnce.UInv] without its conditions
      on spawn for Loading fibers. Every Active or Loading fiber's target
      equals its view, so nothing leaves or diverts, and visible bindings
      stay visible. A load step may now create a fiber: a fresh name,
      idle and not disposed. An Unloading fiber is one whose load failed;
      by safety it holds no spawn item, so it retires no child and no
      fiber is ever disposed. A fiber that has begun never returns to
      [Inactive None], and a fiber created in the run had no name before,
      so the count of [ReachOnce.u_count] goes through with "idle or
      absent" in place of "idle" ([u_countS]). *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Reach ReachTight.
From Cordis Require ReachOnce Counterexamples.ReachSpawn Counterexamples.ReactRace ReachExists.
Import ListNotations.

Section ReachSafe.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation target_is := (target_is K_eq_dec Σ prog).
  Local Notation load_step := (load_step K_eq_dec Σ prog).
  Local Notation visible := (@visible K Σ C).
  Local Notation resolve := (@resolve K Σ C).
  Local Notation mkFiber := (@mkFiber K Σ C).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation mkF := (ReachOnce.mkF Σ).
  Local Notation idle := (ReachOnce.idle Σ).
  Local Notation begins := ReachOnce.begins.
  Local Notation Lifecycle := ReachOnce.Lifecycle.

  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.

  Local Notation TInvW := (TInvW K_eq_dec Σ prog).
  Local Notation DInv := (ReachOnce.DInv K_eq_dec Σ prog).

  (** ** Safe runs *)

  (** A step is safe if a load that fails in it leaves the failing fiber
      holding no spawn item: it has no child to retire. *)
  Definition SafeStep (γ : State) (ℓ : @Label C) : Prop :=
    forall γ' x fx P acc w fx' acc' w' e,
      step γ ℓ = Some γ' -> fibers γ x = Some fx -> life fx = Loading Σ P acc w ->
      fibers γ' x = Some fx' -> life fx' = Unloading Σ acc' w' (Some e) ->
      forall m, ~ In (USpawn Σ m) acc'.

  Fixpoint SafeRun (γ : State) (ls : list (@Label C)) : Prop :=
    match ls with
    | [] => True
    | ℓ :: ls' => SafeStep γ ℓ /\
        match step γ ℓ with Some γ' => SafeRun γ' ls' | None => True end
    end.

  (** No load fails in the step. *)
  Definition NoFailStep (γ : State) (ℓ : @Label C) : Prop :=
    forall γ' x fx P acc w fx' acc' w' e,
      step γ ℓ = Some γ' -> fibers γ x = Some fx -> life fx = Loading Σ P acc w ->
      fibers γ' x = Some fx' -> life fx' = Unloading Σ acc' w' (Some e) -> False.

  Fixpoint NoFailRun (γ : State) (ls : list (@Label C)) : Prop :=
    match ls with
    | [] => True
    | ℓ :: ls' => NoFailStep γ ℓ /\
        match step γ ℓ with Some γ' => NoFailRun γ' ls' | None => True end
    end.

  Lemma nofail_safe γ ls : NoFailRun γ ls -> SafeRun γ ls.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ H; cbn in H |- *; [exact I|].
    destruct H as [H1 H2]; split.
    - intros γ' x fx P acc w fx' acc' w' e Hs Hx Hl Hx' Hl' m _.
      exact (H1 γ' x fx P acc w fx' acc' w' e Hs Hx Hl Hx' Hl').
    - destruct (step γ ℓ); [exact (IH _ H2)|exact I].
  Qed.

  (** ** Small facts *)

  Lemma target_is_of γ x w : target γ x = Some w -> target_is γ x w = true.
  Proof.
    intros H; unfold Calculus.target_is; rewrite H.
    destruct (view_eq_dec K_eq_dec w w); [reflexivity|congruence].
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

  Lemma overlaps_in k l1 l2 : In k l1 -> In k l2 -> overlaps K_eq_dec l1 l2 = true.
  Proof.
    intros H1 H2; unfold overlaps; apply existsb_exists; exists k; split; [exact H1|].
    unfold kmem; apply existsb_exists; exists k; split; [exact H2|].
    unfold keqb; destruct (K_eq_dec k k); congruence.
  Qed.

  (** A load step leaves every other fiber as it was, except that a spawn
      creates an idle child under a fresh name. *)
  Lemma load_fibers γ x fx P acc w y :
    WF γ -> y <> x ->
    fibers (load_step γ x fx P acc w) y = fibers γ y \/
    (fibers γ y = None /\
     exists c, fibers (load_step γ x fx P acc w) y = Some (mkFiber c (Some x) false (Inactive Σ None))).
  Proof.
    intros W Hyx; apply Nat.eqb_neq in Hyx as Hyx'.
    unfold Calculus.load_step; destruct P as [| |k a κ|k s P'|c P']; cbv zeta;
      repeat (match goal with |- context [match ?e with _ => _ end] => destruct e end);
      rewrite fibers_set_life, Hyx'; cbn; try (left; reflexivity).
    unfold fupd; destruct (Nat.eqb_spec y (next Σ γ)) as [->|]; [right|left; reflexivity].
    split; [|eexists; reflexivity].
    destruct (fibers γ (next Σ γ)) as [g|] eqn:E; [|reflexivity].
    pose proof (wf_names _ _ _ _ W (next Σ γ) g E); lia.
  Qed.

  (** ** The up phase, with spawn *)

  Record UInvS (γ : State) : Prop := {
    us_t : TInvW γ;
    us_act : forall y fy acc w, fibers γ y = Some fy -> life fy = Active Σ acc w ->
      target γ y = Some w;
    us_load : forall y fy P acc w, fibers γ y = Some fy -> life fy = Loading Σ P acc w ->
      target γ y = Some w;
    us_unl : forall y fy acc w z, fibers γ y = Some fy -> life fy = Unloading Σ acc w z ->
      (exists e, z = Some e) /\ (forall m, ~ In (USpawn Σ m) acc);
    us_disp : forall y fy, fibers γ y = Some fy -> disposed fy = false }.

  Lemma active_stuck γ γ' x fx acc w ℓ :
    UInvS γ -> fibers γ x = Some fx -> life fx = Active Σ acc w ->
    In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> False.
  Proof.
    intros U Hx Hl Hin Hs.
    destruct (ReachOnce.active_leave K_eq_dec Σ prog γ γ' x fx acc w ℓ Hx Hl Hin Hs) as (Ht & _).
    rewrite (target_is_of γ x w (us_act _ U x fx acc w Hx Hl)) in Ht; discriminate.
  Qed.

  (** A visible binding stays visible: its owner is Active and cannot step. *)
  Lemma vis_keep γ γ' x ℓ k p :
    UInvS γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    visible γ k = Some p -> visible γ' k = Some p.
  Proof.
    intros U Hin Hs Hv; pose proof (us_t _ U) as T; pose proof (tw_wf _ _ _ _ T) as W.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hfx].
    destruct (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' x ℓ fx T Hin Hs Hfx)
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

  Lemma target_keep γ γ' x ℓ y f f' w :
    UInvS γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    fibers γ y = Some f -> fibers γ' y = Some f' -> fcomp f' = fcomp f ->
    disposed f' = disposed f -> target γ y = Some w -> target γ' y = Some w.
  Proof.
    intros U Hin Hs Hf Hf' Hc Hd Ht; unfold Calculus.target in *.
    rewrite Hf in Ht; rewrite Hf', Hc, Hd.
    destruct (disposed f); [discriminate|].
    exact (resolve_mono γ γ' _ w (fun k p => vis_keep γ γ' x ℓ k p U Hin Hs) Ht).
  Qed.

  Lemma uinv_step γ γ' x ℓ :
    UInvS γ -> SafeStep γ ℓ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    UInvS γ' /\
    (forall y, y <> x -> fibers γ' y = fibers γ y \/ (fibers γ y = None /\ idle γ' y)) /\
    exists fx L, fibers γ x = Some fx /\ fibers γ' x = Some (mkF fx L) /\ L <> Inactive Σ None.
  Proof.
    intros U Hsafe Hin Hs; pose proof (us_t _ U) as T; pose proof (tw_wf _ _ _ _ T) as W.
    destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hfx].
    (* every case ends with a new record [mkF fx L] for [x], and the other
       fibers unchanged or newly created idle *)
    assert (Build : forall L,
      fibers γ' x = Some (mkF fx L) ->
      (forall y, y <> x -> fibers γ' y = fibers γ y \/
         (fibers γ y = None /\ exists c, fibers γ' y = Some (mkFiber c (Some x) false (Inactive Σ None)))) ->
      (forall acc w, L = Active Σ acc w -> target γ x = Some w) ->
      (forall P acc w, L = Loading Σ P acc w -> target γ x = Some w) ->
      (forall acc w z, L = Unloading Σ acc w z -> (exists e, z = Some e) /\
         (forall m, ~ In (USpawn Σ m) acc)) ->
      L <> Inactive Σ None ->
      UInvS γ' /\
      (forall y, y <> x -> fibers γ' y = fibers γ y \/ (fibers γ y = None /\ idle γ' y)) /\
      exists fx L, fibers γ x = Some fx /\ fibers γ' x = Some (mkF fx L) /\ L <> Inactive Σ None).
    { intros L Hx' Hoth HA HL HU HnI.
      assert (TK : forall y f w, fibers γ y = Some f -> fibers γ' y = Some f ->
                target γ y = Some w -> target γ' y = Some w)
        by (intros; eapply target_keep; eauto).
      assert (TKx : forall w, target γ x = Some w -> target γ' x = Some w)
        by (intros; eapply (target_keep γ γ' x ℓ x fx (mkF fx L)); eauto).
      split; [|split].
      - constructor.
        + exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ T Hs).
        + intros y fy acc w Hy Hl; destruct (Nat.eq_dec y x) as [->|Hyx].
          * rewrite Hx' in Hy; injection Hy as <-; cbn in Hl; exact (TKx w (HA acc w Hl)).
          * destruct (Hoth y Hyx) as [E|(_ & c & E)]; rewrite E in Hy;
              [|injection Hy as <-; discriminate].
            exact (TK y fy w Hy (eq_trans E Hy) (us_act _ U y fy acc w Hy Hl)).
        + intros y fy P acc w Hy Hl; destruct (Nat.eq_dec y x) as [->|Hyx].
          * rewrite Hx' in Hy; injection Hy as <-; cbn in Hl; exact (TKx w (HL P acc w Hl)).
          * destruct (Hoth y Hyx) as [E|(_ & c & E)]; rewrite E in Hy;
              [|injection Hy as <-; discriminate].
            exact (TK y fy w Hy (eq_trans E Hy) (us_load _ U y fy P acc w Hy Hl)).
        + intros y fy acc w z Hy Hl; destruct (Nat.eq_dec y x) as [->|Hyx].
          * rewrite Hx' in Hy; injection Hy as <-; cbn in Hl; exact (HU acc w z Hl).
          * destruct (Hoth y Hyx) as [E|(_ & c & E)]; rewrite E in Hy;
              [|injection Hy as <-; discriminate].
            exact (us_unl _ U y fy acc w z Hy Hl).
        + intros y fy Hy; destruct (Nat.eq_dec y x) as [->|Hyx].
          * rewrite Hx' in Hy; injection Hy as <-; exact (us_disp _ U x fx Hfx).
          * destruct (Hoth y Hyx) as [E|(_ & c & E)]; rewrite E in Hy;
              [exact (us_disp _ U y fy Hy)|injection Hy as <-; reflexivity].
      - intros y Hyx; destruct (Hoth y Hyx) as [E|(Hn & c & E)]; [left; exact E|right].
        split; [exact Hn|eexists; split; [exact E|reflexivity]].
      - exists fx, L; auto. }
    assert (SL : forall L y, y <> x -> fibers (set_life Σ γ x fx L) y = fibers γ y)
      by (intros L y Hyx; rewrite fibers_set_life; apply Nat.eqb_neq in Hyx; rewrite Hyx; reflexivity).
    assert (SLx : forall L, fibers (set_life Σ γ x fx L) x = Some (mkF fx L))
      by (intros L; rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl.
    - destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γ' x fx z ℓ Hfx Hl Hin Hs)
        as [(_ & w & -> & Ht & ->)|(_ & Hd & _)].
      + apply (Build _ (SLx _)); [intros y Hyx; left; apply SL; exact Hyx|intros; discriminate| |intros; discriminate|discriminate].
        intros P acc w' E; injection E as <- <- <-; exact Ht.
      + rewrite (us_disp _ U x fx Hfx) in Hd; discriminate.
    - pose proof (us_load _ U x fx P acc w Hfx Hl) as Ht.
      destruct (ReachOnce.loading_step K_eq_dec Σ prog γ γ' x fx P acc w ℓ Hfx Hl Hin Hs)
        as [(_ & Eg)|(Hti & _)].
      + destruct (ReachOnce.load_life K_eq_dec Σ prog γ x fx P acc w) as (L & Hx' & HLc).
        rewrite <- Eg in Hx'.
        apply (Build L Hx').
        * intros y Hyx; rewrite Eg; exact (load_fibers γ x fx P acc w y W Hyx).
        * intros acc' w' E; destruct HLc as [(_ & EL)|[(e & EL)|(P' & u & EL & _)]];
            rewrite EL in E; try discriminate.
          injection E as <- <-; exact Ht.
        * intros P' acc' w' E; destruct HLc as [(_ & EL)|[(e & EL)|(P'' & u & EL & _)]];
            rewrite EL in E; try discriminate.
          injection E as <- <- <-; exact Ht.
        * intros acc' w' z' E; destruct HLc as [(_ & EL)|[(e & EL)|(P'' & u & EL & _)]];
            rewrite EL in E; try discriminate.
          injection E as <- <- <-; split; [exists e; reflexivity|].
          exact (Hsafe γ' x fx P acc w (mkF fx L) acc w e Hs Hfx Hl Hx' (eq_trans (eq_refl : life (mkF fx L) = L) EL)).
        * intros E; destruct HLc as [(_ & EL)|[(e & EL)|(P'' & u & EL & _)]]; rewrite EL in E; discriminate.
      + rewrite (target_is_of γ x w Ht) in Hti; discriminate.
    - exfalso; exact (active_stuck γ γ' x fx acc w ℓ U Hfx Hl Hin Hs).
    - destruct (us_unl _ U x fx acc w z Hfx Hl) as ((e & ->) & Hnu).
      destruct (ReachOnce.unloading_step2 K_eq_dec Σ prog γ γ' x fx acc w (Some e) ℓ Hfx Hl Hin Hs)
        as [(u & acc' & -> & _ & Hu)|[(m & acc' & g & -> & _ & _)|(-> & ->)]].
      + destruct (undo_step_shape K_eq_dec Σ γ γ' x fx u acc' w (Some e) Hu) as (Hf & _).
        apply (Build (Unloading Σ acc' w (Some e))).
        * rewrite Hf; apply SLx.
        * intros y Hyx; left; rewrite Hf; apply SL; exact Hyx.
        * intros; discriminate.
        * intros; discriminate.
        * intros a w' z E; injection E as <- <- <-.
          split; [exists e; reflexivity|intros m Hm; exact (Hnu m (or_intror Hm))].
        * discriminate.
      + exfalso; exact (Hnu m (or_introl eq_refl)).
      + apply (Build _ (SLx _)); [intros y Hyx; left; apply SL; exact Hyx|intros; discriminate..|].
        intros E; injection E as E; discriminate.
  Qed.

  Lemma u_count γ ls γ' n :
    UInvS γ -> Lifecycle ls -> SafeRun γ ls -> run_labels K_eq_dec Σ prog γ ls = Some γ' ->
    begins n ls <= 1 /\ (begins n ls = 1 -> idle γ n \/ fibers γ n = None).
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ U Hl Hsf Hr; [cbn; split; [lia|discriminate]|].
    cbn [run_labels] in Hr; destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
    cbn [SafeRun] in Hsf; rewrite Hs in Hsf; destruct Hsf as [Hss Hsf].
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    destruct (uinv_step γ γa x ℓ U Hss Hin Hs) as (Ua & Hoth & fx & L & Hfx & Hfx' & HL).
    destruct (IH γa Ua (fun ℓ' H => Hl ℓ' (or_intror H)) Hsf Hr) as [IH1 IH2].
    assert (Hidle : idle γa n \/ fibers γa n = None -> (idle γ n \/ fibers γ n = None) /\ n <> x).
    { intros H.
      assert (Hnx : n <> x).
      { intros ->; destruct H as [(f & Hf & Hlf)|Hf]; rewrite Hfx' in Hf;
          [injection Hf as <-; cbn in Hlf; contradiction|discriminate]. }
      split; [|exact Hnx].
      destruct (Hoth n Hnx) as [E|(E & _)]; [|right; exact E].
      destruct H as [(f & Hf & Hlf)|Hf]; [left; exists f; rewrite <- E; auto|right; rewrite <- E; exact Hf]. }
    destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m]; cbn [begins];
      try (split; [exact IH1|intros E; exact (proj1 (Hidle (IH2 E)))]).
    destruct (Nat.eqb_spec m n) as [->|Hmn].
    - assert (x = n) as -> by (cbn in Hin; intuition congruence).
      pose proof (ReachOnce.begin_inactive K_eq_dec Σ prog γ γa n fx Hs Hfx) as Hli.
      assert (Hz : begins n ls = 0).
      { destruct (begins n ls) as [|[|k]] eqn:E; [reflexivity| |lia].
        exfalso; destruct (Hidle (IH2 eq_refl)) as [_ H]; exact (H eq_refl). }
      rewrite Hz; split; [lia|intros _; left; exists fx; auto].
    - cbn [Nat.add]; split; [exact IH1|intros E; exact (proj1 (Hidle (IH2 E)))].
  Qed.

  (** ** From the down phase to the up phase *)

  Section Down.
    Variable n0 : nat.

    Lemma d_to_u γ γ' : DInv n0 γ -> step γ (LBegin n0) = Some γ' -> UInvS γ'.
    Proof.
      intros D Hs; pose proof (ReachOnce.d_t _ _ _ _ _ D) as T.
      destruct (lstep_present K_eq_dec Σ prog γ γ' n0 (LBegin n0) (or_introl eq_refl) Hs) as [f0 H0].
      pose proof (ReachOnce.begin_inactive K_eq_dec Σ prog γ γ' n0 f0 Hs H0) as Hl0.
      destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γ' n0 f0 None (LBegin n0) H0 Hl0 (or_introl eq_refl) Hs)
        as [(_ & w & _ & Ht & ->)|(E & _)]; [|discriminate].
      pose proof (ReachOnce.no_down K_eq_dec Σ prog rank Hrank n0 γ f0 None D H0 Hl0) as ND.
      set (L := Loading Σ (cbody (fcomp f0)) [] w).
      assert (Hv : forall k, visible (set_life Σ γ n0 f0 L) k = visible γ k)
        by (intros k; apply ReachOnce.vis_set_life; [exact H0|rewrite Hl0; reflexivity]).
      assert (Htg : forall y, target (set_life Σ γ n0 f0 L) y = target γ y)
        by (intros y; apply ReachOnce.target_set_life; [exact H0|exact Hv]).
      constructor.
      - exact (tinvw_step K_eq_dec Σ prog γ _ (LBegin n0) T Hs).
      - intros y fy acc w' Hy Hl; rewrite Htg; rewrite fibers_set_life in Hy.
        destruct (Nat.eqb_spec y n0) as [->|Hyn]; [injection Hy as <-; cbn in Hl; discriminate|].
        destruct (ReachOnce.d_act _ _ _ _ _ D y fy acc w' Hy Hl) as [H|H]; [exact H|].
        exfalso; apply (ND y fy Hyn Hy); right; left; exists acc, w'; auto.
      - intros y fy P acc w' Hy Hl; rewrite Htg; rewrite fibers_set_life in Hy.
        destruct (Nat.eqb_spec y n0) as [->|Hyn].
        + injection Hy as <-; cbn in Hl; subst L; injection Hl as <- <- <-; exact Ht.
        + exfalso; exact (ReachOnce.d_load _ _ _ _ _ D y fy P acc w' Hy Hl).
      - intros y fy acc w' z Hy Hl; rewrite fibers_set_life in Hy.
        destruct (Nat.eqb_spec y n0) as [->|Hyn]; [injection Hy as <-; cbn in Hl; discriminate|].
        exfalso; apply (ND y fy Hyn Hy); left; exists acc, w', z; exact Hl.
      - intros y fy Hy; rewrite fibers_set_life in Hy.
        destruct (Nat.eqb_spec y n0) as [->|Hyn].
        + injection Hy as <-; exact (undisposed γ n0 f0 w H0 Ht).
        + destruct (disposed fy) eqn:Hd; [exfalso|reflexivity].
          destruct (life fy) as [z|P acc w'|acc w'|acc w' z] eqn:Hl.
          * apply (ND y fy Hyn Hy); right; right; exists z; auto.
          * exact (ReachOnce.d_load _ _ _ _ _ D y fy P acc w' Hy Hl).
          * destruct (ReachOnce.d_act _ _ _ _ _ D y fy acc w' Hy Hl) as [H|H].
            -- rewrite (undisposed γ y fy w' Hy H) in Hd; discriminate.
            -- apply (ND y fy Hyn Hy); right; left; exists acc, w'; auto.
          * apply (ND y fy Hyn Hy); left; exists acc, w', z; exact Hl.
    Qed.

    Lemma d_count γ ls γ' n :
      DInv n0 γ -> Lifecycle ls -> SafeRun γ ls ->
      run_labels K_eq_dec Σ prog γ ls = Some γ' -> begins n ls <= 1.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ D Hl Hsf Hr; [cbn; lia|].
      cbn [run_labels] in Hr; destruct (step γ ℓ) as [γa|] eqn:Hs; [|discriminate].
      cbn [SafeRun] in Hsf; rewrite Hs in Hsf; destruct Hsf as [_ Hsf].
      destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
      assert (Hl' : Lifecycle ls) by (intros ℓ' H; apply Hl; right; exact H).
      destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m];
        try (cbn [begins]; apply (IH γa);
             [apply (ReachOnce.dinv_step K_eq_dec Σ prog rank Hrank n0 γ γa x _ D Hin);
                [discriminate|exact Hs]
             |exact Hl'|exact Hsf|exact Hr]).
      assert (x = m) as -> by (cbn in Hin; intuition congruence).
      destruct (lstep_present K_eq_dec Σ prog γ γa m (LBegin m) Hin Hs) as [fm Hfm].
      pose proof (ReachOnce.begin_inactive K_eq_dec Σ prog γ γa m fm Hs Hfm) as Hli.
      destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γa m fm None (LBegin m) Hfm Hli Hin Hs)
        as [(_ & w & _ & Ht & Ha)|(E & _)]; [|discriminate].
      destruct (Nat.eq_dec m n0) as [->|Hmn];
        [|rewrite (ReachOnce.d_idle _ _ _ _ _ D m fm Hmn Hfm Hli) in Ht; discriminate].
      pose proof (d_to_u γ γa D Hs) as Ua.
      destruct (u_count γa ls γ' n Ua Hl' Hsf Hr) as [H1 H2].
      cbn [begins]; destruct (Nat.eqb_spec n0 n) as [->|Hn]; [|cbn [Nat.add]; exact H1].
      assert (begins n ls = 0); [|lia].
      destruct (begins n ls) as [|[|k]] eqn:E; [reflexivity| |lia].
      exfalso; destruct (H2 eq_refl) as [(f & Hf & Hlf)|Hf];
        rewrite Ha, fibers_set_life, Nat.eqb_refl in Hf; [injection Hf as <-; cbn in Hlf|]; discriminate.
    Qed.
  End Down.

  (** ** L4 with spawn *)

  (** One input at a settled state, then a safe run of lifecycle steps:
      component bodies may spawn, and every fiber name begins at most
      once. *)
  Theorem reach_L4_safe γ0 ℓ0 n0 γ1 ls γ n :
    TInvW γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 ->
    Lifecycle ls -> SafeRun γ1 ls -> run_labels K_eq_dec Σ prog γ1 ls = Some γ -> begins n ls <= 1.
  Proof.
    intros T0 Hset Hi Hs Hl Hsf Hr.
    exact (d_count n0 γ1 ls γ n (ReachOnce.dinv_input K_eq_dec Σ prog n0 γ0 ℓ0 γ1 T0 Hset Hi Hs) Hl Hsf Hr).
  Qed.

  (** The same when no load fails in the run. *)
  Corollary reach_L4_nofail γ0 ℓ0 n0 γ1 ls γ n :
    TInvW γ0 -> settled Σ prog γ0 -> InputAt Σ γ0 ℓ0 n0 -> step γ0 ℓ0 = Some γ1 ->
    Lifecycle ls -> NoFailRun γ1 ls -> run_labels K_eq_dec Σ prog γ1 ls = Some γ -> begins n ls <= 1.
  Proof.
    intros T0 Hset Hi Hs Hl Hnf Hr.
    exact (reach_L4_safe γ0 ℓ0 n0 γ1 ls γ n T0 Hset Hi Hs Hl (nofail_safe γ1 ls Hnf) Hr).
  Qed.

  (** A reaction at a settled state as the one input. *)
  Theorem reach_L4_react_safe γ0 n i γ1 ls γ x :
    TInvW γ0 -> settled Σ prog γ0 -> step γ0 (OReact n i) = Some γ1 ->
    Lifecycle ls -> SafeRun γ1 ls -> run_labels K_eq_dec Σ prog γ1 ls = Some γ -> begins x ls <= 1.
  Proof.
    intros T0 Hset Hs Hl Hsf Hr.
    exact (d_count (next Σ γ0) γ1 ls γ x
             (ReachOnce.dinv_react K_eq_dec Σ prog (next Σ γ0) γ0 n i γ1 T0 Hset eq_refl Hs) Hl Hsf Hr).
  Qed.
End ReachSafe.

(** The run of [ReachSpawn.twice] is not safe: [A] fails while holding
    the spawns of [G] and [P]. *)
Corollary twice_unsafe : ~ SafeRun Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progS ReachSpawn.g1 ReachSpawn.run1.
Proof.
  intros Hsf.
  destruct ReachSpawn.spawn_hyps as (_ & Hr & T0 & Hset & Hi & Hs & _).
  destruct ReachSpawn.twice as (Hl & Hrun & Hb).
  pose proof (reach_L4_safe Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progS ReachSpawn.rankS Hr
                ReachSpawn.g0 (OInsert 0) (next ReachSpawn.ΣT ReachSpawn.g0) ReachSpawn.g1
                ReachSpawn.run1 ReachSpawn.gr 1 (tinv_w _ _ _ _ _ T0) Hset Hi Hs Hl Hsf Hrun) as H.
  rewrite Hb in H; lia.
Qed.

(** ** Teardown-first runs with spawn

    [ReachExists.reach_L4_tfirst] assumes no body spawns. Its up phase
    starts at a state meeting [ReachOnce.UInv] ([ReachExists.stuck_uinv]),
    which is stronger than [UInvS] ([uinv_uinvS]), so [u_count] applies
    once the part from the first [L-Begin] on is safe ([TFirstS],
    [reach_L4_tfirst_safe]). Without spawn that part is always safe
    ([tfirst_of_hns]), which gives the original theorem back. *)
Section TFirstSafe.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation notbegin := ReachExists.notbegin.

  (** [ReachExists.TFirst], and safe from the first [L-Begin] on. *)
  Inductive TFirstS : State Σ -> list (@Label C) -> Prop :=
  | ts_nil γ : TFirstS γ []
  | ts_begin γ n ls :
      (forall m ℓ, In ℓ (lifecycle_labels m) -> notbegin ℓ = true -> step γ ℓ = None) ->
      SafeRun K_eq_dec Σ prog γ (LBegin n :: ls) ->
      TFirstS γ (LBegin n :: ls)
  | ts_other γ ℓ γ1 ls : notbegin ℓ = true -> step γ ℓ = Some γ1 -> TFirstS γ1 ls -> TFirstS γ (ℓ :: ls).

  Lemma uinv_uinvS γ : ReachOnce.UInv K_eq_dec Σ prog γ -> UInvS K_eq_dec Σ prog γ.
  Proof.
    intros [T A L U D]; split; [exact T|exact A| |exact U|exact D].
    intros y fy P acc w Hy Hl; exact (proj1 (L y fy P acc w Hy Hl)).
  Qed.

  (** L4 for every teardown-first run, with spawn in bodies: it suffices
      that the run is safe from its first [L-Begin] on. *)
  Theorem reach_L4_tfirst_safe (γ γ' : State Σ) ls n :
    TInvW K_eq_dec Σ prog γ -> TFirstS γ ls -> ReachOnce.Lifecycle ls ->
    run_labels K_eq_dec Σ prog γ ls = Some γ' -> ReachOnce.begins n ls <= 1.
  Proof.
    intros T H; revert γ' T; induction H as [γ|γ m ls Hst Hsf|γ ℓ γ1 ls Hnb Hs H IH]; intros γ' T Hl Hr.
    - cbn; lia.
    - exact (proj1 (u_count K_eq_dec Σ prog rank Hrank γ (LBegin m :: ls) γ' n
                      (uinv_uinvS γ (ReachExists.stuck_uinv K_eq_dec Σ prog rank Rb Hrank Hbnd γ T Hst))
                      Hl Hsf Hr)).
    - cbn [run_labels] in Hr; rewrite Hs in Hr.
      assert (E : ReachOnce.begins n (ℓ :: ls) = ReachOnce.begins n ls)
        by (destruct ℓ; try discriminate; reflexivity).
      rewrite E; apply (IH γ' (tinvw_step K_eq_dec Σ prog γ γ1 ℓ T Hs)); [|exact Hr].
      intros ℓ' H'; exact (Hl ℓ' (or_intror H')).
  Qed.

  (** [ReachExists.reach_L4_tfirst] is the special case: without spawn in
      bodies, every lifecycle run from a [ReachOnce.UInv] state is safe. *)
  Section Hns.
    Hypothesis Hns : forall c c', ~ SpawnIn Σ c' (body Σ (prog c)).

    Lemma uinv_safe γ ls :
      ReachOnce.UInv K_eq_dec Σ prog γ -> ReachOnce.Lifecycle ls -> SafeRun K_eq_dec Σ prog γ ls.
    Proof.
      revert γ; induction ls as [|ℓ ls IH]; intros γ U Hl; cbn; [exact I|].
      destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
      destruct (step γ ℓ) as [γa|] eqn:Hs.
      - destruct (ReachOnce.uinv_step K_eq_dec Σ prog rank Hrank Hns γ γa x ℓ U Hin Hs) as [Ua _].
        split; [|exact (IH γa Ua (fun ℓ' H => Hl ℓ' (or_intror H)))].
        intros γ' y fy P acc w fy' acc' w' e Hs' _ _ Hy' Hl'.
        rewrite Hs in Hs'; injection Hs' as <-.
        exact (proj2 (ReachOnce.u_unl _ _ _ _ Ua y fy' acc' w' (Some e) Hy' Hl')).
      - split; [|exact I].
        intros γ' y fy P acc w fy' acc' w' e Hs'; congruence.
    Qed.

    Lemma tfirst_of_hns γ ls :
      TInvW K_eq_dec Σ prog γ -> ReachExists.TFirst K_eq_dec Σ prog γ ls -> ReachOnce.Lifecycle ls ->
      TFirstS γ ls.
    Proof.
      intros T H; revert T; induction H as [γ|γ m ls Hst|γ ℓ γ1 ls Hnb Hs H IH]; intros T Hl.
      - constructor.
      - constructor; [exact Hst|].
        apply uinv_safe; [|exact Hl].
        exact (ReachExists.stuck_uinv K_eq_dec Σ prog rank Rb Hrank Hbnd γ T Hst).
      - apply (ts_other γ ℓ γ1 ls Hnb Hs).
        apply IH; [exact (tinvw_step K_eq_dec Σ prog γ γ1 ℓ T Hs)|].
        intros ℓ' H'; exact (Hl ℓ' (or_intror H')).
    Qed.

    Corollary reach_L4_tfirst_again (γ γ' : State Σ) ls n :
      TInvW K_eq_dec Σ prog γ -> ReachExists.TFirst K_eq_dec Σ prog γ ls -> ReachOnce.Lifecycle ls ->
      run_labels K_eq_dec Σ prog γ ls = Some γ' -> ReachOnce.begins n ls <= 1.
    Proof.
      intros T H Hl Hr; exact (reach_L4_tfirst_safe γ γ' ls n T (tfirst_of_hns γ ls T H Hl) Hl Hr).
    Qed.
  End Hns.
End TFirstSafe.
