(** * L4 with spawn, for patient schedules (docs/LOCALITY.md, section 3.2)

    With spawn, L4 fails for every schedule even after a single input
    ([ReachSpawn.twice]), and it fails for the rank-ordered schedule
    ([ReachSpawn.twice_rank]). Both counterexamples begin a fiber while
    another fiber is still loading, and the loading fiber later takes
    away what the new one read: by failing and retiring the children it
    spawned, or (blocked by the guard) by retiring a child once it can
    move again.

    A schedule is patient ([Patient]) when it takes [L-Begin] only where
    no other lifecycle step applies. Every patient lifecycle run, from
    any state the invariants hold at, begins each fiber at most once
    ([reach_L4_patient]); spawn is allowed. Where a patient run begins a
    fiber, nothing is Loading or Unloading and every Active fiber agrees
    with its target ([Progress.down_stuck]). From there only that one
    fiber moves until it is Active or has failed: the children it spawns
    are idle and cannot begin, since the loading fiber always has a step
    of its own. So no Active fiber is ever retired, nothing visible is
    withdrawn, and nothing that began becomes idle again ([PInv]).

    A patient run to a quiet state always exists ([patient_exists]), so
    the existential form of L4 holds with spawn too
    ([reach_L4_exists_spawn]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Progress Termination.
From Cordis Require Confluence Dynamic ReachOnce ReachExists ReachSpawn.
Import ListNotations.

Section ReachPatient.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation run_labels := (run_labels K_eq_dec Σ prog).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation next := (next Σ).
  Local Notation target := (target Σ prog).
  Local Notation visible := (visible Σ).
  Local Notation binds := (binds Σ).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation begins := (@ReachOnce.begins C).
  Local Notation Lifecycle := (@ReachOnce.Lifecycle C).
  Local Notation idle := (@ReachOnce.idle K Σ C).
  Local Notation mkF := (ReachOnce.mkF Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).
  Local Notation DownStuck := (DownStuck K_eq_dec Σ prog).

  Lemma lstep_present γ γ' n ℓ :
    In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> exists fn, fibers γ n = Some fn.
  Proof.
    intros Hin Hs; destruct (fibers γ n) as [fn|] eqn:Hn; [exists fn; reflexivity|].
    rewrite (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin) in Hs; discriminate.
  Qed.

  (** ** A fiber a lifecycle step creates is idle *)

  Lemma load_new γ x fx P acc w y f' :
    fibers γ x = Some fx -> fibers γ y = None ->
    fibers (load_step K_eq_dec Σ prog γ x fx P acc w) y = Some f' -> life f' = Inactive Σ None.
  Proof.
    intros Hx Hy; unfold Calculus.load_step; destruct P as [| |k a κ|k s P'|c P']; cbv zeta;
      repeat (match goal with |- context [match ?e with _ => _ end] => destruct e end);
      intros H; cbn in H; unfold fupd in H;
      repeat (match type of H with context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b) end);
      try (subst; congruence); injection H as <-; reflexivity.
  Qed.

  Lemma lstep_new γ γ' x ℓ y f' :
    In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    fibers γ y = None -> fibers γ' y = Some f' -> life f' = Inactive Σ None.
  Proof.
    intros Hin Hs Hy Hy'.
    destruct (lstep_present γ γ' x ℓ Hin Hs) as [fx Hx].
    assert (Hxy : y <> x) by (intros ->; congruence).
    assert (SL : forall γ1 l, fibers γ1 = fibers γ -> γ' = set_life Σ γ1 x fx l -> False).
    { intros γ1 l E ->; rewrite fibers_set_life in Hy'.
      destruct (Nat.eqb_spec y x); [contradiction|rewrite E in Hy'; congruence]. }
    destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl.
    - destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γ' x fx z ℓ Hx Hl Hin Hs)
        as [(_ & w & _ & _ & E)|(-> & _ & _)]; [exfalso; exact (SL γ _ eq_refl E)|].
      cbn [step] in Hs; rewrite Hx, Hl in Hs; cbv beta iota in Hs.
      match type of Hs with context [if ?b then _ else _] => destruct b end; [|discriminate].
      injection Hs as <-; cbn in Hy'; unfold fupd in Hy'.
      destruct (Nat.eqb_spec y x); [discriminate|congruence].
    - destruct (ReachOnce.loading_step K_eq_dec Σ prog γ γ' x fx P acc w ℓ Hx Hl Hin Hs)
        as [(_ & ->)|(_ & E)]; [exact (load_new γ x fx P acc w y f' Hx Hy Hy')|].
      exfalso; exact (SL γ _ eq_refl E).
    - destruct (ReachOnce.active_leave K_eq_dec Σ prog γ γ' x fx acc w ℓ Hx Hl Hin Hs) as (_ & E).
      exfalso; exact (SL γ _ eq_refl E).
    - destruct (ReachOnce.unloading_step2 K_eq_dec Σ prog γ γ' x fx acc w z ℓ Hx Hl Hin Hs)
        as [(u & acc' & _ & _ & Hu)|[(m & acc' & g & _ & Hg & ->)|(_ & E)]].
      + destruct (undo_step_shape K_eq_dec Σ γ γ' x fx u acc' w z Hu) as (γ1 & E & Hf).
        exfalso; exact (SL γ1 _ Hf E).
      + apply fibers_set_fiber_inv in Hy' as [(-> & _)|(_ & H)]; congruence.
      + exfalso; exact (SL γ _ eq_refl E).
  Qed.

  (** What a lifecycle step at [x] does to another fiber: nothing, or
      dispose a child [x] holds, or create an idle fiber at [next]. *)
  Definition OtherEff (γ γ' : State) (fx : Fiber) (y : nat) : Prop :=
    fibers γ' y = fibers γ y \/
    (exists fy, fibers γ y = Some fy /\
       fibers γ' y = Some (mkFiber Σ (fcomp fy) (parent fy) true (life fy)) /\
       In (USpawn Σ y) (acc_of Σ (life fx))) \/
    (fibers γ y = None /\ y = next γ /\
       exists f', fibers γ' y = Some f' /\ life f' = Inactive Σ None).

  Lemma other_eff γ γ' x ℓ fx y :
    TInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ x = Some fx ->
    y <> x -> OtherEff γ γ' fx y.
  Proof.
    intros T Hin Hs Hx Hy; unfold OtherEff.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hx) as (E1 & E2 & _).
    destruct (fibers γ y) as [fy|] eqn:Hfy.
    - destruct (E1 y fy Hy Hfy) as [H|[H Hsp]]; [left; exact H|].
      right; left; exists fy; auto.
    - destruct (fibers γ' y) as [fy'|] eqn:Hy'; [|left; reflexivity].
      right; right; split; [reflexivity|split; [exact (proj1 (E2 y fy' Hfy Hy'))|]].
      exists fy'; split; [reflexivity|exact (lstep_new γ γ' x ℓ y fy' Hin Hs Hfy Hy')].
  Qed.
  (** ** The invariant of patient runs *)

  (** The children an undo list holds are idle, if still present. *)
  Definition Kids (γ : State) (acc : list (@Undo K Σ)) : Prop :=
    forall m fm, In (USpawn Σ m) acc -> fibers γ m = Some fm -> exists z, life fm = Inactive Σ z.

  Record PInv (γ : State) : Prop := {
    p_t : TInv γ;
    p_act : forall y fy acc w, fibers γ y = Some fy -> life fy = Active Σ acc w ->
      target γ y = Some w;
    p_load : forall y fy P acc w, fibers γ y = Some fy -> life fy = Loading Σ P acc w ->
      target γ y = Some w /\ Kids γ acc;
    p_unl : forall y fy acc w z, fibers γ y = Some fy -> life fy = Unloading Σ acc w z ->
      (exists e, z = Some e) /\ Kids γ acc }.

  (** Nothing is Loading or Unloading. *)
  Definition Calm (γ : State) : Prop :=
    forall y fy, fibers γ y = Some fy ->
      match life fy with Loading _ _ _ _ | Unloading _ _ _ _ => False | _ => True end.

  Lemma active_stuck γ γ' x fx acc w ℓ :
    PInv γ -> fibers γ x = Some fx -> life fx = Active Σ acc w ->
    In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> False.
  Proof.
    intros U Hx Hl Hin Hs.
    destruct (ReachOnce.active_leave K_eq_dec Σ prog γ γ' x fx acc w ℓ Hx Hl Hin Hs) as (Ht & _).
    rewrite (ReachOnce.target_is_of K_eq_dec Σ prog γ x w (p_act _ U x fx acc w Hx Hl)) in Ht; discriminate.
  Qed.

  Lemma vis_keep γ γ' x ℓ k p :
    PInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    visible γ k = Some p -> visible γ' k = Some p.
  Proof.
    intros U Hin Hs Hv; pose proof (p_t _ U) as T; pose proof (t_wf _ _ _ _ _ T) as W.
    destruct (lstep_present γ γ' x ℓ Hin Hs) as [fx Hfx].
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
      rewrite (ReachOnce.overlaps_in K_eq_dec k _ _ (kmem_In K_eq_dec k _ Hko) (kmem_In K_eq_dec k _ Hm)) in Hd.
      discriminate.
  Qed.

  Lemma target_keep γ γ' x ℓ y f f' w :
    PInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' ->
    fibers γ y = Some f -> fibers γ' y = Some f' -> fcomp f' = fcomp f ->
    disposed f' = disposed f -> target γ y = Some w -> target γ' y = Some w.
  Proof.
    intros U Hin Hs Hf Hf' Hc Hd Ht; unfold Calculus.target in *.
    rewrite Hf in Ht; rewrite Hf', Hc, Hd.
    destruct (disposed f); [discriminate|].
    exact (ReachOnce.resolve_mono Σ γ γ' _ w (fun k p => vis_keep γ γ' x ℓ k p U Hin Hs) Ht).
  Qed.

  Lemma load_kid γ x fx P acc w P' m :
    fibers (load_step K_eq_dec Σ prog γ x fx P acc w) x =
      Some (mkF fx (Loading Σ P' (USpawn Σ m :: acc) w)) -> m = next γ.
  Proof.
    unfold Calculus.load_step; destruct P as [| |k a κ|k s P'0|c P'0]; cbv zeta;
      repeat (match goal with |- context [match ?e with _ => _ end] => destruct e end);
      intros H; rewrite fibers_set_life, Nat.eqb_refl in H; inversion H; subst; reflexivity.
  Qed.

  Definition GoodX (γ γ' : State) (x : nat) (L : @Life K Σ C) : Prop :=
    L <> Inactive Σ None /\
    (forall acc w, L = Active Σ acc w -> target γ x = Some w) /\
    (forall P acc w, L = Loading Σ P acc w -> target γ x = Some w /\ Kids γ' acc) /\
    (forall acc w z, L = Unloading Σ acc w z -> (exists e, z = Some e) /\ Kids γ' acc).

  Lemma pinv_step γ γ' x ℓ fx :
    PInv γ -> In ℓ (lifecycle_labels x) -> step γ ℓ = Some γ' -> fibers γ x = Some fx ->
    (forall n, ℓ = LBegin n -> Calm γ) ->
    PInv γ' /\ (forall fx', fibers γ' x = Some fx' -> life fx' <> Inactive Σ None).
  Proof.
    intros U Hin Hs Hx HC; pose proof (p_t _ U) as T; pose proof (t_wf _ _ _ _ _ T) as W.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hx) as (_ & _ & E3 & _).
    pose proof (fun y => other_eff γ γ' x ℓ fx y T Hin Hs Hx) as OE.
    (* the stepper's children are idle *)
    assert (SK : Kids γ (acc_of Σ (life fx))).
    { destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl; cbn [acc_of].
      - intros m fm [].
      - exact (proj2 (p_load _ U x fx P acc w Hx Hl)).
      - exfalso; exact (active_stuck γ γ' x fx acc w ℓ U Hx Hl Hin Hs).
      - exact (proj2 (p_unl _ U x fx acc w z Hx Hl)). }
    (* another fiber that is not idle afterwards was there, unchanged *)
    assert (OE' : forall y fy', y <> x -> fibers γ' y = Some fy' ->
              (forall z, life fy' <> Inactive Σ z) -> fibers γ y = Some fy').
    { intros y fy' Hy Hy' Hni.
      destruct (OE y Hy) as [E|[(fy & Hfy & E & Hk)|(_ & _ & f' & E & Hl)]].
      - rewrite <- E; exact Hy'.
      - rewrite E in Hy'; injection Hy' as <-; cbn in Hni.
        destruct (SK y fy Hk Hfy) as [z Hz]; exfalso; exact (Hni z Hz).
      - rewrite E in Hy'; injection Hy' as <-; exfalso; exact (Hni None Hl). }
    (* an idle stepper while something is busy is being removed *)
    assert (XI : forall z, life fx = Inactive Σ z -> ~ Calm γ -> fibers γ' x = None).
    { intros z Hl Hnc.
      destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γ' x fx z ℓ Hx Hl Hin Hs)
        as [(-> & _)|(_ & _ & H)]; [exfalso; exact (Hnc (HC x eq_refl))|exact H]. }
    assert (KK : forall acc, Kids γ acc -> ~ In (USpawn Σ x) acc -> Kids γ' acc).
    { intros acc K0 Hxk m fm Hm Hfm.
      destruct (Nat.eq_dec m x) as [->|Hmx]; [contradiction|].
      destruct (OE m Hmx) as [E|[(fy & Hfy & E & _)|(_ & _ & f' & E & Hl)]].
      - rewrite E in Hfm; exact (K0 m fm Hm Hfm).
      - rewrite E in Hfm; injection Hfm as <-; exact (K0 m fy Hm Hfy).
      - rewrite E in Hfm; injection Hfm as <-; exists None; exact Hl. }
    (* a busy fiber does not hold the stepper, unless the stepper is removed *)
    assert (BK : forall y fy acc, y <> x -> fibers γ y = Some fy -> Kids γ acc ->
               ~ Calm γ -> In (USpawn Σ x) acc -> fibers γ' x = None).
    { intros y fy acc Hyx Hy K0 Hnc Hk.
      destruct (K0 x fx Hk Hx) as [z Hz]; exact (XI z Hz Hnc). }
    assert (TK : forall y f f' w, fibers γ y = Some f -> fibers γ' y = Some f' ->
              fcomp f' = fcomp f -> disposed f' = disposed f -> target γ y = Some w ->
              target γ' y = Some w)
      by (intros; eapply target_keep; eassumption).
    assert (Build : (forall fx', fibers γ' x = Some fx' -> GoodX γ γ' x (life fx')) ->
                    PInv γ' /\ (forall fx', fibers γ' x = Some fx' -> life fx' <> Inactive Σ None)).
    { intros XL; split; [|intros fx' H; exact (proj1 (XL fx' H))].
      constructor.
      - exact (tinv_step K_eq_dec Σ prog Kb HK γ γ' ℓ T Hs).
      - intros y fy acc w Hy Hl; destruct (Nat.eq_dec y x) as [->|Hyx].
        + destruct (XL fy Hy) as (_ & HA & _); destruct (E3 fy Hy) as [Hc Hd].
          exact (TK x fx fy w Hx Hy Hc Hd (HA acc w Hl)).
        + assert (Hy0 : fibers γ y = Some fy) by (apply (OE' y fy Hyx Hy); rewrite Hl; discriminate).
          exact (TK y fy fy w Hy0 Hy eq_refl eq_refl (p_act _ U y fy acc w Hy0 Hl)).
      - intros y fy P acc w Hy Hl; destruct (Nat.eq_dec y x) as [->|Hyx].
        + destruct (XL fy Hy) as (_ & _ & HL & _); destruct (E3 fy Hy) as [Hc Hd].
          destruct (HL P acc w Hl) as [Ht Hk]; split; [exact (TK x fx fy w Hx Hy Hc Hd Ht)|exact Hk].
        + assert (Hy0 : fibers γ y = Some fy) by (apply (OE' y fy Hyx Hy); rewrite Hl; discriminate).
          destruct (p_load _ U y fy P acc w Hy0 Hl) as [Ht K0].
          split; [exact (TK y fy fy w Hy0 Hy eq_refl eq_refl Ht)|].
          intros m fm Hm Hfm; destruct (Nat.eq_dec m x) as [->|Hmx].
          * assert (Hnc : ~ Calm γ) by (intros Hc; pose proof (Hc y fy Hy0) as Hc'; rewrite Hl in Hc'; exact Hc').
            rewrite (BK y fy acc Hyx Hy0 K0 Hnc Hm) in Hfm; discriminate.
          * destruct (OE m Hmx) as [E|[(g & Hg & E & _)|(_ & _ & f' & E & Hl')]]; rewrite E in Hfm.
            -- exact (K0 m fm Hm Hfm).
            -- injection Hfm as <-; exact (K0 m g Hm Hg).
            -- injection Hfm as <-; exists None; exact Hl'.
      - intros y fy acc w z Hy Hl; destruct (Nat.eq_dec y x) as [->|Hyx].
        + destruct (XL fy Hy) as (_ & _ & _ & HU); exact (HU acc w z Hl).
        + assert (Hy0 : fibers γ y = Some fy) by (apply (OE' y fy Hyx Hy); rewrite Hl; discriminate).
          destruct (p_unl _ U y fy acc w z Hy0 Hl) as [He K0]; split; [exact He|].
          intros m fm Hm Hfm; destruct (Nat.eq_dec m x) as [->|Hmx].
          * assert (Hnc : ~ Calm γ) by (intros Hc; pose proof (Hc y fy Hy0) as Hc'; rewrite Hl in Hc'; exact Hc').
            rewrite (BK y fy acc Hyx Hy0 K0 Hnc Hm) in Hfm; discriminate.
          * destruct (OE m Hmx) as [E|[(g & Hg & E & _)|(_ & _ & f' & E & Hl')]]; rewrite E in Hfm.
            -- exact (K0 m fm Hm Hfm).
            -- injection Hfm as <-; exact (K0 m g Hm Hg).
            -- injection Hfm as <-; exists None; exact Hl'. }
    apply Build.
    (* the stepper's own new life, by cases *)
    assert (NX : forall acc, Kids γ acc -> (exists P w, life fx = Loading Σ P acc w) \/
                   (exists w z, life fx = Unloading Σ acc w z) -> ~ In (USpawn Σ x) acc).
    { intros acc K0 Hb Hk; destruct (K0 x fx Hk Hx) as [z Hz].
      destruct Hb as [(P & w & Hl)|(w & z' & Hl)]; rewrite Hl in Hz; discriminate. }
    destruct (life fx) as [z|P acc w|acc w|acc w z] eqn:Hl.
    - destruct (ReachOnce.inactive_step K_eq_dec Σ prog γ γ' x fx z ℓ Hx Hl Hin Hs)
        as [(_ & w & _ & Ht & ->)|(_ & _ & H)]; [|intros fx' Hx'; congruence].
      intros fx' Hx'; rewrite fibers_set_life, Nat.eqb_refl in Hx'; injection Hx' as <-; cbn [Calculus.life].
      split; [discriminate|split; [intros; discriminate|split; [|intros; discriminate]]].
      intros P acc w' E; injection E as <- <- <-; split; [exact Ht|intros m fm []].
    - destruct (p_load _ U x fx P acc w Hx Hl) as [Ht K0].
      pose proof (NX acc K0 (or_introl (ex_intro _ P (ex_intro _ w eq_refl)))) as Hnx.
      destruct (ReachOnce.loading_step K_eq_dec Σ prog γ γ' x fx P acc w ℓ Hx Hl Hin Hs)
        as [(_ & ->)|(Hti & _)].
      2: { rewrite (ReachOnce.target_is_of K_eq_dec Σ prog γ x w Ht) in Hti; discriminate. }
      destruct (ReachOnce.load_life K_eq_dec Σ prog γ x fx P acc w) as (L & Hx' & HLc).
      intros fx' Hx''; rewrite Hx' in Hx''; injection Hx'' as <-; cbn [Calculus.life ReachOnce.mkF].
      destruct HLc as [(_ & ->)|[(e & ->)|(P' & u & -> & _ & _)]].
      + split; [discriminate|split; [intros acc' w' E; injection E as <- <-; exact Ht|split; intros; discriminate]].
      + split; [discriminate|split; [intros; discriminate|split; [intros; discriminate|]]].
        intros acc' w' z' E; injection E as <- <- <-; split; [exists e; reflexivity|exact (KK acc K0 Hnx)].
      + split; [discriminate|split; [intros; discriminate|split; [|intros; discriminate]]].
        intros P'' acc' w' E; injection E as <- <- <-; split; [exact Ht|].
        intros m fm [Eu|Hm] Hfm; [|exact (KK acc K0 Hnx m fm Hm Hfm)].
        subst u; pose proof (load_kid γ x fx P acc w P' m Hx') as ->.
        pose proof (fresh_none K_eq_dec Σ prog γ W) as Hfr.
        assert (Hmx : next γ <> x) by (intros E; rewrite E, Hx in Hfr; discriminate).
        destruct (OE (next γ) Hmx) as [E|[(g & Hg & E & _)|(_ & _ & f' & E & Hl')]].
        * rewrite E, Hfr in Hfm; discriminate.
        * rewrite Hfr in Hg; discriminate.
        * rewrite E in Hfm; injection Hfm as <-; exists None; exact Hl'.
    - exfalso; exact (active_stuck γ γ' x fx acc w ℓ U Hx Hl Hin Hs).
    - destruct (p_unl _ U x fx acc w z Hx Hl) as [(e & ->) K0].
      pose proof (NX acc K0 (or_intror (ex_intro _ w (ex_intro _ (Some e) eq_refl)))) as Hnx.
      destruct (ReachOnce.unloading_step2 K_eq_dec Σ prog γ γ' x fx acc w (Some e) ℓ Hx Hl Hin Hs)
        as [(u & acc' & -> & _ & Hu)|[(m & acc' & g & -> & Hg & ->)|(-> & ->)]].
      + destruct (undo_step_shape K_eq_dec Σ γ γ' x fx u acc' w (Some e) Hu) as (γ1 & -> & _).
        intros fx' Hx'; rewrite fibers_set_life, Nat.eqb_refl in Hx'; injection Hx' as <-; cbn [Calculus.life].
        split; [discriminate|split; [intros; discriminate|split; [intros; discriminate|]]].
        intros a w' z' E; injection E as <- <- <-; split; [exists e; reflexivity|].
        apply KK; [intros m fm Hm; exact (K0 m fm (or_intror Hm))|intros Hm; exact (Hnx (or_intror Hm))].
      + assert (Hmx : m <> x).
        { intros ->; rewrite Hx in Hg; injection Hg as <-.
          destruct (K0 x fx (or_introl eq_refl) Hx) as [z' Hz]; rewrite Hl in Hz; discriminate. }
        intros fx' Hx'; apply fibers_set_fiber_inv in Hx' as [(E & _)|(_ & Hx')]; [congruence|].
        rewrite Hx in Hx'; injection Hx' as <-; rewrite Hl.
        split; [discriminate|split; [intros; discriminate|split; [intros; discriminate|]]].
        intros a w' z' E; injection E as <- <- <-; split; [exists e; reflexivity|exact (KK _ K0 Hnx)].
      + intros fx' Hx'; rewrite fibers_set_life, Nat.eqb_refl in Hx'; injection Hx' as <-; cbn [Calculus.life].
        split; [discriminate|split; [intros; discriminate|split; intros; discriminate]].
  Qed.

  (** ** Where no step but [L-Begin] applies *)

  Lemma stuck_pinv (γ : State) : TInv γ -> DownStuck γ -> PInv γ /\ Calm γ.
  Proof.
    intros T D.
    pose proof (down_stuck K_eq_dec Σ prog (Confluence.Hwf Σ prog rank Rb Hrank Hbnd) γ
                  (t_wf _ _ _ _ _ T) (t_inv2 _ _ _ _ _ T) D) as G.
    split; [split; [exact T| | |]|].
    - intros y fy acc w Hy Hl; pose proof (G y fy Hy) as Gy; rewrite Hl in Gy; exact Gy.
    - intros y fy P acc w Hy Hl; pose proof (G y fy Hy) as Gy; rewrite Hl in Gy; contradiction.
    - intros y fy acc w z Hy Hl; pose proof (G y fy Hy) as Gy; rewrite Hl in Gy; contradiction.
    - intros y fy Hy; pose proof (G y fy Hy) as Gy.
      destruct (life fy); [exact I|contradiction|exact I|contradiction].
  Qed.

  (** ** Patient runs *)

  (** [L-Begin] only where no other lifecycle step applies. *)
  Inductive Patient : State -> list (@Label C) -> Prop :=
  | pt_nil γ : Patient γ []
  | pt_cons γ ℓ γ1 ls :
      step γ ℓ = Some γ1 -> (forall n, ℓ = LBegin n -> DownStuck γ) -> Patient γ1 ls ->
      Patient γ (ℓ :: ls).

  (** [n] may still begin: it is idle, or not yet created. *)
  Definition Avail (γ : State) (n : nat) : Prop := idle γ n \/ next γ <= n.

  Lemma p_count γ ls n :
    PInv γ -> Patient γ ls -> Lifecycle ls ->
    begins n ls <= 1 /\ (begins n ls = 1 -> Avail γ n).
  Proof.
    intros U H; revert U; induction H as [γ|γ ℓ γa ls Hs HB H IH]; intros U Hl;
      [cbn; split; [lia|discriminate]|].
    pose proof (p_t _ U) as T; pose proof (t_wf _ _ _ _ _ T) as W.
    destruct (Hl ℓ (or_introl eq_refl)) as [x Hin].
    destruct (lstep_present γ γa x ℓ Hin Hs) as [fx Hfx].
    assert (HC : forall m, ℓ = LBegin m -> Calm γ)
      by (intros m E; exact (proj2 (stuck_pinv γ T (HB m E)))).
    destruct (pinv_step γ γa x ℓ fx U Hin Hs Hfx HC) as [Ua Hnx].
    destruct (IH Ua (fun ℓ' H' => Hl ℓ' (or_intror H'))) as [IH1 IH2].
    assert (Hav : Avail γa n -> Avail γ n /\ n <> x).
    { pose proof (Dynamic.step_next K_eq_dec Σ prog γ γa ℓ Hs) as Hnext.
      pose proof (wf_names _ _ _ _ W x fx Hfx) as Hxl.
      intros [(f & Hf & Hlf)|Hge].
      - destruct (Nat.eq_dec n x) as [->|Hnx']; [exfalso; exact (Hnx f Hf Hlf)|].
        split; [|exact Hnx'].
        destruct (other_eff γ γa x ℓ fx n T Hin Hs Hfx Hnx')
          as [E|[(fy & Hfy & E & _)|(_ & En & _)]].
        + left; exists f; rewrite <- E; auto.
        + left; exists fy; rewrite Hf in E; injection E as ->; auto.
        + right; lia.
      - split; [right; lia|intros ->; lia]. }
    destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m]; cbn [begins];
      try (split; [exact IH1|intros E; exact (proj1 (Hav (IH2 E)))]).
    destruct (Nat.eqb_spec m n) as [->|Hmn].
    - assert (x = n) as -> by (cbn in Hin; intuition congruence).
      pose proof (ReachOnce.begin_inactive K_eq_dec Σ prog γ γa n fx Hs Hfx) as Hli.
      assert (Hz : begins n ls = 0).
      { destruct (begins n ls) as [|[|k]] eqn:E; [reflexivity| |lia].
        exfalso; destruct (Hav (IH2 eq_refl)) as [_ Hne]; exact (Hne eq_refl). }
      rewrite Hz; split; [lia|intros _; left; exists fx; auto].
    - cbn [Nat.add]; split; [exact IH1|intros E; exact (proj1 (Hav (IH2 E)))].
  Qed.

  (** L4 with spawn: every patient lifecycle run, from any state meeting
      [TInv], begins each fiber at most once. *)
  Theorem reach_L4_patient γ ls n :
    TInv γ -> Patient γ ls -> Lifecycle ls -> begins n ls <= 1.
  Proof.
    intros T H; revert T; induction H as [γ|γ ℓ γa ls Hs HB H IH]; intros T Hl; [cbn; lia|].
    destruct ℓ as [c|m|m|m|m|m|m|m|m|m|m|m i|m];
      try (cbn [begins]; apply (IH (tinv_step K_eq_dec Σ prog Kb HK γ γa _ T Hs));
           intros ℓ' H'; exact (Hl ℓ' (or_intror H'))).
    destruct (stuck_pinv γ T (HB m eq_refl)) as [U _].
    exact (proj1 (p_count γ (LBegin m :: ls) n U (pt_cons γ (LBegin m) γa ls Hs HB H) Hl)).
  Qed.

  (** ** A patient run to a quiet state exists *)

  Lemma enabled_none ok γ :
    WF K_eq_dec Σ prog γ -> ReachExists.enabled_ok K_eq_dec Σ prog ok γ = false ->
    forall n ℓ, In ℓ (lifecycle_labels n) -> ok ℓ = true -> step γ ℓ = None.
  Proof.
    intros W E n ℓ Hin Hok.
    destruct (fibers γ n) as [f|] eqn:Hn; [|exact (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin)].
    destruct (step γ ℓ) as [γ'|] eqn:Hs; [|reflexivity].
    exfalso; apply (proj2 (not_true_iff_false _) E), existsb_exists.
    exists n; split; [exact (in_names K_eq_dec Σ prog γ n f W Hn)|].
    apply existsb_exists; exists ℓ; split; [exact Hin | rewrite Hok, Hs; reflexivity].
  Qed.

  Lemma enabled_some ok γ :
    ReachExists.enabled_ok K_eq_dec Σ prog ok γ = true ->
    exists n ℓ γ1, In ℓ (lifecycle_labels n) /\ ok ℓ = true /\ step γ ℓ = Some γ1.
  Proof.
    intros E; apply existsb_exists in E as (n & _ & E).
    apply existsb_exists in E as (ℓ & Hin & E).
    apply andb_true_iff in E as [Hok E].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    exists n, ℓ, γ1; auto.
  Qed.

  Theorem patient_exists (γ : State) :
    TInv γ -> exists ls γ',
      Lifecycle ls /\ Patient γ ls /\ run_labels γ ls = Some γ' /\ quiet K_eq_dec Σ prog γ'.
  Proof.
    intros T.
    pose proof (termination K_eq_dec Σ prog Kb HK rank Rb Hrank Hbnd γ T) as A.
    revert T; induction A as [γ _ IH]; intros T.
    pose proof (t_wf _ _ _ _ _ T) as W.
    assert (Go : forall n ℓ γ1, In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ1 ->
                 (forall m, ℓ = LBegin m -> DownStuck γ) ->
                 exists ls γ', Lifecycle ls /\ Patient γ ls /\ run_labels γ ls = Some γ' /\
                               quiet K_eq_dec Σ prog γ').
    { intros n ℓ γ1 Hin Hs HB.
      destruct (IH γ1 (conj T (ex_intro _ n (ex_intro _ ℓ (conj Hin Hs))))
                   (tinv_step K_eq_dec Σ prog Kb HK γ γ1 ℓ T Hs)) as (ls & δ & Hl & Hp & Hr & Hq).
      exists (ℓ :: ls), δ; split; [|split; [|split]].
      - intros ℓ' [<-|H]; [exists n; exact Hin | exact (Hl ℓ' H)].
      - exact (pt_cons γ ℓ γ1 ls Hs HB Hp).
      - cbn; rewrite Hs; exact Hr.
      - exact Hq. }
    destruct (ReachExists.enabled_ok K_eq_dec Σ prog ReachExists.notbegin γ) eqn:E1.
    - destruct (enabled_some _ γ E1) as (n & ℓ & γ1 & Hin & Hok & Hs).
      apply (Go n ℓ γ1 Hin Hs); intros m ->; discriminate.
    - assert (D : DownStuck γ).
      { intros n ℓ Hin Hne; apply (enabled_none _ γ W E1 n ℓ Hin).
        destruct ℓ; try reflexivity; exfalso; apply Hne; cbn in Hin; intuition congruence. }
      destruct (ReachExists.enabled_ok K_eq_dec Σ prog (fun _ => true) γ) eqn:E2.
      + destruct (enabled_some _ γ E2) as (n & ℓ & γ1 & Hin & _ & Hs).
        exact (Go n ℓ γ1 Hin Hs (fun _ _ => D)).
      + exists [], γ; split; [intros ℓ []|split; [constructor|split; [reflexivity|]]].
        intros n ℓ Hin; exact (enabled_none _ γ W E2 n ℓ Hin eq_refl).
  Qed.

  (** L4 in existential form, with spawn. *)
  Corollary reach_L4_exists_spawn (γ : State) :
    TInv γ -> exists ls γ',
      Lifecycle ls /\ run_labels γ ls = Some γ' /\ quiet K_eq_dec Σ prog γ' /\
      forall n, begins n ls <= 1.
  Proof.
    intros T; destruct (patient_exists γ T) as (ls & γ' & Hl & Hp & Hr & Hq).
    exists ls, γ'; split; [exact Hl|split; [exact Hr|split; [exact Hq|]]].
    intros n; exact (reach_L4_patient γ ls n T Hp Hl).
  Qed.

  Corollary reach_L4_reachable_spawn ls0 (γ : State) :
    run_labels (@init K Σ C) ls0 = Some γ -> exists ls γ',
      Lifecycle ls /\ run_labels γ ls = Some γ' /\ quiet K_eq_dec Σ prog γ' /\
      forall n, begins n ls <= 1.
  Proof.
    intros H; exact (reach_L4_exists_spawn γ (tinv_reachable K_eq_dec Σ prog Kb HK ls0 γ H)).
  Qed.

End ReachPatient.

(** Neither spawn counterexample of [ReachSpawn.v] is a patient run: in
    [twice] D begins while A is still loading, in [twice_rank] D begins
    while R can still [L-Leave]. Both follow from [reach_L4_patient], since
    each run begins a fiber twice. *)

Lemma run_tinv_spawn (prog : nat -> @Component nat ReachSpawn.ΣT nat) Kb
  (HK : forall c, Bounded ReachSpawn.ΣT Kb (body ReachSpawn.ΣT (prog c))) :
  forall L (γ γ' : @State nat ReachSpawn.ΣT nat),
    TInv Nat.eq_dec ReachSpawn.ΣT prog Kb γ ->
    Calculus.run_labels Nat.eq_dec ReachSpawn.ΣT prog γ L = Some γ' ->
    TInv Nat.eq_dec ReachSpawn.ΣT prog Kb γ'.
Proof.
  induction L as [|ℓ L IH]; intros γ γ' T H; cbn in H; [injection H as <-; exact T|].
  destruct (Calculus.step Nat.eq_dec ReachSpawn.ΣT prog γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
  exact (IH γ1 γ' (tinv_step Nat.eq_dec ReachSpawn.ΣT prog Kb HK γ γ1 ℓ T Hs) H).
Qed.

Lemma run_getR (γ : @State nat ReachSpawn.ΣT nat) L :
  Calculus.run_labels Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR γ L <> None ->
  Calculus.run_labels Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR γ L =
  Some (ReachSpawn.get (Calculus.run_labels Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR γ L)).
Proof. destruct (Calculus.run_labels _ _ _ γ L); [reflexivity|congruence]. Qed.

Lemma tinv_h0 : TInv Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR 2 ReachSpawn.h0.
Proof.
  apply (run_tinv_spawn ReachSpawn.progR 2 ReachSpawn.hypR_HK
    [OInsert 0; OInsert 3; LBegin 0; LStep 0; LStep 0; LStep 0; LBegin 3; LStep 3; LStep 3; LBegin 1; LStep 1]
    (@init nat ReachSpawn.ΣT nat));
    [exact (tinv_init _ _ _ _)|].
  unfold ReachSpawn.h0; apply run_getR; vm_compute; discriminate.
Qed.

Lemma tinv_h2 : TInv Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR 2 ReachSpawn.h2.
Proof.
  apply (run_tinv_spawn ReachSpawn.progR 2 ReachSpawn.hypR_HK [OInsert 2; ORestart 0] ReachSpawn.h0);
    [exact tinv_h0|].
  unfold ReachSpawn.h2; apply run_getR; vm_compute; discriminate.
Qed.

Lemma rankS_bnd : forall c, ReachSpawn.rankS c <= 5. Proof. intros; unfold ReachSpawn.rankS; lia. Qed.
Lemma rankR_bnd : forall c, ReachSpawn.rankR c <= 4. Proof. intros; unfold ReachSpawn.rankR; lia. Qed.

Corollary twice_not_patient :
  ~ Patient Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progS ReachSpawn.g1 ReachSpawn.run1.
Proof.
  intros P.
  destruct ReachSpawn.spawn_hyps as (HK & Hr & T0 & _ & _ & Hs & _).
  destruct ReachSpawn.twice as (Hl & _ & Hb).
  pose proof (reach_L4_patient Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progS 2 HK
               ReachSpawn.rankS 5 Hr rankS_bnd ReachSpawn.g1 ReachSpawn.run1 1
               (tinv_step _ _ _ _ HK _ _ _ T0 Hs) P Hl) as H.
  rewrite Hb in H; lia.
Qed.

Lemma lifecycle_run2 : ReachOnce.Lifecycle ReachSpawn.run2.
Proof. apply ReachSpawn.lifecycle_of; vm_compute; reflexivity. Qed.

Corollary twice_rank_not_patient :
  ~ Patient Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR ReachSpawn.h2 ReachSpawn.run2.
Proof.
  intros P.
  destruct ReachSpawn.twice_rank as (_ & _ & Hb & _).
  pose proof (reach_L4_patient Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR 2 ReachSpawn.hypR_HK
               ReachSpawn.rankR 4 ReachSpawn.hypR_rank rankR_bnd ReachSpawn.h2 ReachSpawn.run2 5
               tinv_h2 P lifecycle_run2) as H.
  rewrite Hb in H; lia.
Qed.
