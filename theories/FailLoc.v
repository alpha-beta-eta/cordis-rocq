(** * Failure is absence, on a set closed under providers (review I1)

    [FailAbsent.v] proves F at settled states of a table that has a rank
    everywhere and whose Active fibers all provide what they declare
    ([CInv0]). One component outside the question that lies about what it
    provides, or one never inserted that sits on a cycle, makes those
    theorems unusable for everyone. Here the premises are asked only of a
    set [U] of components closed under providers, as in [ClosureLoc.v]:

    - [Hclosed]: whoever provides a key a component of [U] declares is in
      [U];
    - [HrankU]: providers rank below their dependents inside [U] (no
      bound on the rank is needed: the fuel of [predict] need only reach
      the rank of the component asked about);
    - on the state ([FailOK]): well formed; the fibers of [U] settled
      ([URestF]) and providing what they declare ([ProvideOn], which
      holds at every reachable state as soon as the components of [U]
      provide completely, [failok_run]).

    Fibers of [U] may fail, and anything may happen outside [U]. The
    theorems are those of [FailAbsent.v] for a fiber of [U]:
    [predict_failed_loc], [fail_frame_loc], [fail_absent_loc],
    [fail_two_loc], [fail_dependent_loc]. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Waits Predict Locality FailAbsent ClosureLoc.
Import ListNotations.

Section FailLoc.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation target := (target Σ prog).
  Local Notation visible := (visible Σ).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation act := (act K_eq_dec Σ prog).
  Local Notation predict := (predict K_eq_dec Σ prog).
  Local Notation Cone := (Cone Σ prog).
  Local Notation failedb := (failedb Σ).
  Local Notation Live := (FailAbsent.Live Σ).
  Local Notation live_comps := (live_comps Σ).
  Local Notation PIF := (PIF Σ prog).

  Variable ub : C -> Prop.
  Hypothesis Hclosed : forall c c' k, ub c -> In k (cdeps c) -> In k (cprovs c') -> ub c'.
  Variable rank : C -> nat.
  Hypothesis HrankU : forall c c' k, ub c -> In k (cdeps c) -> In k (cprovs c') -> rank c' < rank c.

  (** The fibers of [U] are settled; failed ones included. *)
  Definition URestF (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> ub (fcomp f) -> settled_fiber Σ prog γ n f.

  Record FailOK (γ : State) : Prop := {
    fo_wf : WF K_eq_dec Σ prog γ;
    fo_set : URestF γ;
    fo_pif : ProvideOn Σ prog ub γ }.

  Lemma failok_run ls (γ : State) :
    (forall c k, ub c -> In k (cprovs c) -> AllDoneProv Σ k (body Σ (prog c))) ->
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> URestF γ -> FailOK γ.
  Proof.
    intros TotalU H R; constructor; [| exact R |].
    - exact (wf_run K_eq_dec Σ prog _ _ ls (wf_init K_eq_dec Σ prog) H).
    - exact (provide_on_run K_eq_dec Σ prog ub TotalU _ _ ls (provide_on_init Σ prog ub) H).
  Qed.

  (** [ClosureLoc.active_iff_loc] for a fiber of [U] that has not failed,
      whatever the other fibers did. *)
  Lemma active_iff_nf_loc (γ : State) n f :
    FailOK γ -> fibers γ n = Some f -> ub (fcomp f) -> failedb f = false ->
    (is_active (life f) = true <->
     forall k, In k (cdeps (fcomp f)) ->
       exists m fm, fibers γ m = Some fm /\ is_active (life fm) = true /\ In k (cprovs (fcomp fm))).
  Proof.
    intros O Hn Hu NF; pose proof (fo_wf _ O) as W.
    pose proof (fo_set _ O n f Hn Hu) as Sf.
    unfold Progress.settled_fiber in Sf; unfold FailAbsent.failedb in NF.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; try contradiction; try discriminate.
    - destruct Sf as [Hd Ht].
      split; [discriminate|]; intros Hall; exfalso.
      assert (Hv : forall k, In k (cdeps (fcomp f)) -> exists p, visible γ k = Some p).
      { intros k Hk; destruct (Hall k Hk) as (m & fm & Hm & Ha & Hp).
        pose proof (fo_pif _ O m fm Hm (Hclosed _ _ k Hu Hk Hp)) as PI; unfold Confluence.PIF in PI.
        destruct (life fm) as [z|P' acc' w'|acc' w'|acc' w' z] eqn:Hlm; try discriminate.
        destruct (PI k Hp) as [p Hpp].
        assert (Hin : In (UProv Σ k p) (acc_of Σ (life fm))) by (rewrite Hlm; exact Hpp).
        destruct (wf_uprov _ _ _ _ W m fm k p Hm Hin) as (b & Hb & Hpb & Ho).
        exists p; unfold Calculus.visible; rewrite Hb, Ho, Hm, Hlm; cbn; rewrite Hpb; reflexivity. }
      destruct (resolve_some Σ γ _ Hv) as [w Hw].
      unfold Calculus.target in Ht; rewrite Hn, Hd in Ht; congruence.
    - split; [intros _|reflexivity].
      intros k Hk.
      pose proof (resolve_spec Σ γ _ w (target_spec Σ prog γ n f w Hn Sf)) as [Hkeys Hvis].
      assert (Hin : exists p, In (k, p) w).
      { unfold fdeps in Hkeys; rewrite <- Hkeys in Hk.
        apply in_map_iff in Hk as ([k' p] & E & Hin); cbn in E; subst k'; eauto. }
      destruct Hin as [p Hin].
      destruct (visible_spec Σ γ k p (Hvis k p Hin)) as (b & fo & Hb & _ & Ho & Ha).
      destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo' & Ho' & _ & Hko & _).
      rewrite Ho in Ho'; injection Ho' as <-.
      exists (owner Σ b), fo; repeat split; auto.
      exact (kmem_In K_eq_dec k _ Hko).
  Qed.

  (** Fuel beyond the rank does not matter, for a component of [U]: the
      recursion only visits providers of its keys, which are in [U]. *)
  Lemma act_stable_loc L j1 : forall j2 c, ub c -> rank c < j1 -> rank c < j2 -> act L j1 c = act L j2 c.
  Proof.
    induction j1 as [|j1 IH]; intros j2 c Hu H1 H2; [lia|].
    destruct j2 as [|j2]; [lia|]; cbn.
    apply forallb_ext_in; intros k Hk; apply existsb_ext_in; intros c' _.
    destruct (kmem K_eq_dec k (cprovs c')) eqn:Hp; cbn; [|reflexivity].
    apply (kmem_In K_eq_dec) in Hp.
    pose proof (HrankU c c' k Hu Hk Hp) as Hlt.
    apply IH; [exact (Hclosed c c' k Hu Hk Hp) | lia | lia].
  Qed.

  (** ** The prediction, failures left out, on [U] *)
  Theorem predict_failed_loc (γ : State) n f Rb :
    FailOK γ -> fibers γ n = Some f -> ub (fcomp f) -> failedb f = false -> rank (fcomp f) <= Rb ->
    (is_active (life f) = true <-> predict (live_comps γ) Rb (fcomp f) = true).
  Proof.
    intros O Hn Hu Hnf Hbnd.
    pose proof (fo_wf _ O) as W.
    set (L := live_comps γ).
    assert (HL : forall c, In c L <-> Live γ c) by (intros c; exact (live_comps_spec K_eq_dec Σ prog γ c W)).
    assert (G : forall r n f, rank (fcomp f) < r -> fibers γ n = Some f -> ub (fcomp f) -> failedb f = false ->
              (is_active (life f) = true <-> act L (S (rank (fcomp f))) (fcomp f) = true)).
    { induction r as [|r IH]; intros n0 f0 Hr H0 U0 N0; [lia|].
      rewrite (active_iff_nf_loc γ n0 f0 O H0 U0 N0); cbn [Predict.act].
      rewrite forallb_forall; split.
      - intros Hall k Hk; apply existsb_exists.
        destruct (Hall k Hk) as (m & fm & Hm & Ha & Hp).
        pose proof (HrankU _ _ k U0 Hk Hp) as Hlt.
        pose proof (Hclosed _ _ k U0 Hk Hp) as Um.
        exists (fcomp fm); split.
        + apply HL; exists m, fm; split; [exact Hm|split; [exact (active_nf Σ fm Ha)|reflexivity]].
        + apply andb_true_iff; split; [exact (In_kmem K_eq_dec k _ Hp)|].
          rewrite (act_stable_loc L (rank (fcomp f0)) (S (rank (fcomp fm))) (fcomp fm) Um) by lia.
          apply (IH m fm ltac:(lia) Hm Um (active_nf Σ fm Ha)); exact Ha.
      - intros Hall k Hk.
        destruct (proj1 (existsb_exists _ _) (Hall k Hk)) as (c' & Hc' & Hb).
        apply andb_true_iff in Hb as [Hp Hac].
        apply (kmem_In K_eq_dec) in Hp.
        destruct (proj1 (HL c') Hc') as (m & fm & Hm & Hnfm & <-).
        pose proof (HrankU _ _ k U0 Hk Hp) as Hlt.
        pose proof (Hclosed _ _ k U0 Hk Hp) as Um.
        rewrite (act_stable_loc L (rank (fcomp f0)) (S (rank (fcomp fm))) (fcomp fm) Um) in Hac by lia.
        exists m, fm; split; [exact Hm|]; split; [|exact Hp].
        apply (IH m fm ltac:(lia) Hm Um Hnfm); exact Hac. }
    unfold Predict.predict.
    rewrite (act_stable_loc L (S Rb) (S (rank (fcomp f))) (fcomp f) Hu)
      by lia.
    exact (G (S (rank (fcomp f))) n f (Nat.lt_succ_diag_r _) Hn Hu Hnf).
  Qed.

  (** ** Outside the cone of what differs, activity on [U] agrees *)
  Theorem fail_frame_loc (P : C -> Prop) (γ γ' : State) n f n' f' :
    FailOK γ -> FailOK γ' ->
    (forall c, ~ P c -> (Live γ c <-> Live γ' c)) ->
    fibers γ n = Some f -> failedb f = false -> fibers γ' n' = Some f' -> failedb f' = false ->
    fcomp f = fcomp f' -> ub (fcomp f) -> ~ Cone P (fcomp f) ->
    is_active (life f) = is_active (life f').
  Proof.
    intros O O' HA Hn Hnf Hn' Hnf' Hc Hu Nc.
    pose proof (fo_wf _ O) as W; pose proof (fo_wf _ O') as W'.
    set (Rb := rank (fcomp f)).
    pose proof (predict_failed_loc γ n f Rb O Hn Hu Hnf (le_n _)) as E.
    pose proof (predict_failed_loc γ' n' f' Rb O' Hn' (eq_ind _ ub Hu _ Hc) Hnf'
                  ltac:(unfold Rb; rewrite Hc; lia)) as E'.
    rewrite <- Hc in E'.
    assert (HL : AgreeOut P (live_comps γ) (live_comps γ')).
    { intros c Hp; rewrite (live_comps_spec K_eq_dec Σ prog γ c W), (live_comps_spec K_eq_dec Σ prog γ' c W').
      exact (HA c Hp). }
    pose proof (predict_frame K_eq_dec Σ prog P _ _ Rb (fcomp f) HL Nc) as F.
    apply eq_true_iff_eq; rewrite E, E', F; reflexivity.
  Qed.

  (** F on [U]: a state with failures agrees, on the fibers of [U] that
      did not fail, with any state with no failure on [U] whose live
      components are the same. *)
  Theorem fail_absent_loc (γ γ' : State) n f n' f' :
    FailOK γ -> FailOK γ' ->
    (forall c, Live γ c <-> Live γ' c) ->
    fibers γ n = Some f -> failedb f = false -> fibers γ' n' = Some f' -> failedb f' = false ->
    fcomp f = fcomp f' -> ub (fcomp f) ->
    is_active (life f) = is_active (life f').
  Proof.
    intros O O' HL Hn Hnf Hn' Hnf' Hc Hu.
    apply (fail_frame_loc (fun _ => False) γ γ' n f n' f' O O'); auto.
    apply cone_false.
  Qed.

  (** Two states with the same components on [U], failures anywhere:
      outside the cone of the components that failed in either, no fiber
      of [U] has failed and activity agrees. *)
  Theorem fail_two_loc (γ γ' : State) n f n' f' :
    FailOK γ -> FailOK γ' ->
    (forall c, (exists m fm, fibers γ m = Some fm /\ fcomp fm = c) <->
               (exists m fm, fibers γ' m = Some fm /\ fcomp fm = c)) ->
    fibers γ n = Some f -> fibers γ' n' = Some f' -> fcomp f = fcomp f' -> ub (fcomp f) ->
    ~ Cone (fun c => FailedC Σ γ c \/ FailedC Σ γ' c) (fcomp f) ->
    failedb f = false /\ failedb f' = false /\ is_active (life f) = is_active (life f').
  Proof.
    intros O O' HP Hn Hn' Hc Hu Nc.
    assert (Hnf : failedb f = false).
    { destruct (failedb f) eqn:E; [exfalso|reflexivity].
      apply Nc; apply cone_base; left; exists n, f; auto. }
    assert (Hnf' : failedb f' = false).
    { destruct (failedb f') eqn:E; [exfalso|reflexivity].
      apply Nc; apply cone_base; right; exists n', f'; auto. }
    split; [exact Hnf|split; [exact Hnf'|]].
    apply (fail_frame_loc (fun c => FailedC Σ γ c \/ FailedC Σ γ' c) γ γ' n f n' f' O O'); auto.
    intros c Hp.
    assert (N1 : forall m fm, fibers γ m = Some fm -> fcomp fm = c -> failedb fm = false).
    { intros m fm Hm Hcm; destruct (failedb fm) eqn:E; [|reflexivity].
      exfalso; apply Hp; left; exists m, fm; auto. }
    assert (N2 : forall m fm, fibers γ' m = Some fm -> fcomp fm = c -> failedb fm = false).
    { intros m fm Hm Hcm; destruct (failedb fm) eqn:E; [|reflexivity].
      exfalso; apply Hp; right; exists m, fm; auto. }
    split.
    - intros (m & fm & Hm & _ & Hcm).
      destruct (proj1 (HP c) (ex_intro _ m (ex_intro _ fm (conj Hm Hcm)))) as (m' & fm' & Hm' & Hcm').
      exists m', fm'; split; [exact Hm'|split; [exact (N2 m' fm' Hm' Hcm')|exact Hcm']].
    - intros (m & fm & Hm & _ & Hcm).
      destruct (proj2 (HP c) (ex_intro _ m (ex_intro _ fm (conj Hm Hcm)))) as (m' & fm' & Hm' & Hcm').
      exists m', fm'; split; [exact Hm'|split; [exact (N1 m' fm' Hm' Hcm')|exact Hcm']].
  Qed.

  (** A fiber of [U] that declares a key only failed fibers may provide is
      not Active. *)
  Theorem fail_dependent_loc (γ : State) n f k :
    FailOK γ -> fibers γ n = Some f -> ub (fcomp f) -> In k (cdeps (fcomp f)) ->
    (forall m fm, fibers γ m = Some fm -> In k (cprovs (fcomp fm)) -> failedb fm = true) ->
    is_active (life f) = false.
  Proof.
    intros O Hn Hu Hk Hfail.
    destruct (is_active (life f)) eqn:Ha; [exfalso|reflexivity].
    destruct (proj1 (active_iff_nf_loc γ n f O Hn Hu (active_nf Σ f Ha)) Ha k Hk) as (m & fm & Hm & Ham & Hp).
    pose proof (Hfail m fm Hm Hp) as E; rewrite (active_nf Σ fm Ham) in E; discriminate.
  Qed.
End FailLoc.

(** The global theorems are the instance [U] = everything: [CInv0] gives
    [ProvideOn] and well-formedness, a settled state rests everywhere. *)
Lemma failok_global {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (Σ : Service) {C : Type} (prog : C -> @Component K Σ C) (γ : @State K Σ C) :
  CInv0 K_eq_dec Σ prog γ -> settled Σ prog γ -> FailOK K_eq_dec Σ prog (fun _ => True) γ.
Proof.
  intros CI St; pose proof CI as [I PI]; constructor.
  - exact (tw_wf K_eq_dec Σ prog γ (c0_t K_eq_dec Σ prog γ CI)).
  - intros n f Hn _; exact (St n f Hn).
  - intros n f Hn _; exact (PI n f Hn).
Qed.
