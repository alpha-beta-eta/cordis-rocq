(** * Failure is absence (docs/properties/LOCALITY.md §4.2, F)

    [Predict.predict_settled] reads the Active set of a settled state
    off its component list, but only when no fiber has failed. Here
    failures are allowed. At a settled state a fiber that has not failed
    is Active exactly when [predict] says so of its component, reading
    the list of components that have a fiber that has not failed
    ([live_comps], [predict_failed]). A failed fiber is simply left
    out, as if its component had never been inserted.

    - [fail_absent]: a settled state with failures agrees on activity
      with any settled state with no failure whose components are the
      ones that did not fail: the static assembly without the failed
      roots.
    - [fail_frame]: two settled states whose live components agree
      outside a set [P] agree on activity outside [P]'s cone
      ([Locality.Cone]).
    - [fail_two]: in particular, two settled states with the same
      components, in which different fibers may have failed, differ in
      activity only inside the cone of the components that failed in
      either. This corrects the paper's §4.4 remark that the two states
      differ in the failed fiber alone (LOCALITY.md §1.3): the
      difference is the failed fiber's reach.
    - [fail_dependent]: a fiber that declares a key that only failed
      fibers may provide is not Active.

    The theorems are about settled states, so they hold whatever made
    the failure, with or without errors/'s obligations; a quiet state
    there is settled ([ViewFail.vquiet_current]). As in [Locality.v],
    only the Active set is covered. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Waits Predict Locality.
Import ListNotations.

Section FailAbsent.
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
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation act := (act K_eq_dec Σ prog).
  Local Notation predict := (predict K_eq_dec Σ prog).
  Local Notation Cone := (Cone Σ prog).

  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.

  Local Notation CInv0 := (CInv0 K_eq_dec Σ prog).

  Definition failedb (f : Fiber) : bool :=
    match life f with Calculus.Inactive _ (Some _) => true | _ => false end.

  Lemma active_nf f : is_active (life f) = true -> failedb f = false.
  Proof. unfold failedb; destruct (life f) as [[e|]| | |]; cbn; congruence. Qed.

  (** A component with a fiber that has not failed. *)
  Definition Live (γ : State) (c : C) : Prop :=
    exists m fm, fibers γ m = Some fm /\ failedb fm = false /\ fcomp fm = c.

  Definition live_comps (γ : State) : list C :=
    flat_map (fun m => match fibers γ m with
                       | Some f => if failedb f then [] else [fcomp f]
                       | None => [] end) (names Σ γ).

  Lemma live_comps_spec (γ : State) c :
    WF K_eq_dec Σ prog γ -> In c (live_comps γ) <-> Live γ c.
  Proof.
    intros W; unfold live_comps; rewrite in_flat_map; split.
    - intros (m & _ & H); destruct (fibers γ m) as [f|] eqn:Hm; [|destruct H].
      destruct (failedb f) eqn:Hd; [destruct H|]; destruct H as [<-|[]].
      exists m, f; auto.
    - intros (m & f & Hm & Hd & <-); exists m; split; [exact (in_names K_eq_dec Σ prog γ m f W Hm)|].
      rewrite Hm, Hd; left; reflexivity.
  Qed.

  (** ** Settled fibers that have not failed *)

  Lemma settled_shape_nf (γ : State) n f :
    settled Σ prog γ -> fibers γ n = Some f -> failedb f = false ->
    disposed f = false /\
    ((life f = Inactive Σ None /\ target γ n = None) \/
     (exists acc w, life f = Active Σ acc w /\ target γ n = Some w)).
  Proof.
    intros St Hn NF; pose proof (St n f Hn) as Sf; unfold Progress.settled_fiber in Sf.
    unfold failedb in NF.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; try contradiction; try discriminate.
    - destruct Sf as [Hd Ht]; auto.
    - split; [|right; eauto].
      destruct (disposed f) eqn:Hd; [|reflexivity].
      unfold Calculus.target in Sf; rewrite Hn, Hd in Sf; discriminate.
  Qed.

  (** [Confluence.active_iff] for a fiber that has not failed, whatever
      the others did. *)
  Lemma active_iff_nf (γ : State) n f :
    CInv0 γ -> settled Σ prog γ -> fibers γ n = Some f -> failedb f = false ->
    (is_active (life f) = true <->
     forall k, In k (cdeps (fcomp f)) ->
       exists m fm, fibers γ m = Some fm /\ is_active (life fm) = true /\ In k (cprovs (fcomp fm))).
  Proof.
    intros CI St Hn NF.
    pose proof (tw_wf K_eq_dec Σ prog γ (c0_t _ _ _ _ CI)) as W.
    destruct (settled_shape_nf γ n f St Hn NF) as [Hd [[Hl Ht]|(acc & w & Hl & Ht)]].
    - split; [rewrite Hl; discriminate|].
      intros Hall; exfalso.
      assert (Hv : forall k, In k (cdeps (fcomp f)) -> exists p, visible Σ γ k = Some p).
      { intros k Hk; destruct (Hall k Hk) as (m & fm & Hm & Ha & Hp).
        destruct (active_binds K_eq_dec Σ prog γ m fm k CI Hm Ha Hp) as (b & Hb & Ho).
        exists (pid Σ b); unfold Calculus.visible; rewrite Hb, Ho, Hm, Ha; reflexivity. }
      destruct (resolve_some Σ γ _ Hv) as [w Hw].
      unfold Calculus.target in Ht; rewrite Hn, Hd in Ht; congruence.
    - split; [intros _|rewrite Hl; reflexivity].
      intros k Hk.
      pose proof (resolve_spec Σ γ _ w (target_spec Σ prog γ n f w Hn Ht)) as [Hkeys Hvis].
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

  (** ** The prediction, failures left out

      Any fuel at least the rank of the fiber's own component will do; no
      bound on the rank of the whole table is needed. *)

  Theorem predict_failed Rb (γ : State) n f :
    rank (fcomp f) <= Rb ->
    CInv0 γ -> settled Σ prog γ -> fibers γ n = Some f -> failedb f = false ->
    (is_active (life f) = true <-> predict (live_comps γ) Rb (fcomp f) = true).
  Proof.
    intros Hbnd CI St Hn Hnf.
    pose proof (tw_wf K_eq_dec Σ prog γ (c0_t _ _ _ _ CI)) as W.
    set (L := live_comps γ).
    assert (HL : forall c, In c L <-> Live γ c) by (intros c; exact (live_comps_spec γ c W)).
    assert (G : forall r n f, rank (fcomp f) < r -> fibers γ n = Some f -> failedb f = false ->
              (is_active (life f) = true <-> act L (S (rank (fcomp f))) (fcomp f) = true)).
    { induction r as [|r IH]; intros n0 f0 Hr H0 N0; [lia|].
      rewrite (active_iff_nf γ n0 f0 CI St H0 N0); cbn [Predict.act].
      rewrite forallb_forall; split.
      - intros Hall k Hk; apply existsb_exists.
        destruct (Hall k Hk) as (m & fm & Hm & Ha & Hp).
        assert (Hlt : rank (fcomp fm) < rank (fcomp f0))
          by (apply Hrank; left; exists k; split; [exact Hp | exact Hk]).
        exists (fcomp fm); split.
        + apply HL; exists m, fm; split; [exact Hm|split; [exact (active_nf fm Ha)|reflexivity]].
        + apply andb_true_iff; split; [exact (In_kmem K_eq_dec k _ Hp)|].
          rewrite (act_stable K_eq_dec Σ prog rank Hrank L (rank (fcomp f0)) (S (rank (fcomp fm))) (fcomp fm))
            by lia.
          apply (IH m fm ltac:(lia) Hm (active_nf fm Ha)); exact Ha.
      - intros Hall k Hk.
        destruct (proj1 (existsb_exists _ _) (Hall k Hk)) as (c' & Hc' & Hb).
        apply andb_true_iff in Hb as [Hp Hac].
        apply (kmem_In K_eq_dec) in Hp.
        destruct (proj1 (HL c') Hc') as (m & fm & Hm & Hnfm & <-).
        assert (Hlt : rank (fcomp fm) < rank (fcomp f0))
          by (apply Hrank; left; exists k; split; [exact Hp | exact Hk]).
        rewrite (act_stable K_eq_dec Σ prog rank Hrank L (rank (fcomp f0)) (S (rank (fcomp fm))) (fcomp fm))
          in Hac by lia.
        exists m, fm; split; [exact Hm|]; split; [|exact Hp].
        apply (IH m fm ltac:(lia) Hm Hnfm); exact Hac. }
    unfold Predict.predict.
    rewrite (act_stable K_eq_dec Σ prog rank Hrank L (S Rb) (S (rank (fcomp f))) (fcomp f))
      by lia.
    exact (G (S (rank (fcomp f))) n f (Nat.lt_succ_diag_r _) Hn Hnf).
  Qed.

  (** ** Outside the cone of what differs, activity agrees

      No bound on the rank: the fuel is the rank of the component asked
      about. *)

  Theorem fail_frame (P : C -> Prop) (γ γ' : State) n f n' f' :
    CInv0 γ -> settled Σ prog γ -> CInv0 γ' -> settled Σ prog γ' ->
    (forall c, ~ P c -> (Live γ c <-> Live γ' c)) ->
    fibers γ n = Some f -> failedb f = false -> fibers γ' n' = Some f' -> failedb f' = false ->
    fcomp f = fcomp f' -> ~ Cone P (fcomp f) ->
    is_active (life f) = is_active (life f').
  Proof.
    intros CI St CI' St' HA Hn Hnf Hn' Hnf' Hc Nc.
    pose proof (tw_wf K_eq_dec Σ prog γ (c0_t _ _ _ _ CI)) as W.
    pose proof (tw_wf K_eq_dec Σ prog γ' (c0_t _ _ _ _ CI')) as W'.
    set (Rb := rank (fcomp f)).
    pose proof (predict_failed Rb γ n f (le_n _) CI St Hn Hnf) as E.
    pose proof (predict_failed Rb γ' n' f' ltac:(unfold Rb; rewrite Hc; lia) CI' St' Hn' Hnf') as E'.
    rewrite <- Hc in E'.
    assert (HL : AgreeOut P (live_comps γ) (live_comps γ')).
    { intros c Hp; rewrite (live_comps_spec γ c W), (live_comps_spec γ' c W'); exact (HA c Hp). }
    pose proof (predict_frame K_eq_dec Σ prog P _ _ Rb (fcomp f) HL Nc) as F.
    apply eq_true_iff_eq; rewrite E, E', F; reflexivity.
  Qed.

  Lemma cone_false c : ~ Cone (fun _ => False) c.
  Proof. unfold Locality.Cone; induction 1; assumption. Qed.

  (** F: a settled state with failures agrees on activity with the static
      assembly of the components that did not fail, read as any settled
      state with no failure whose components are those. *)
  Theorem fail_absent (γ γ' : State) n f n' f' :
    CInv0 γ -> settled Σ prog γ -> CInv0 γ' -> settled Σ prog γ' -> NoFailed Σ γ' ->
    (forall c, Live γ c <-> exists m fm, fibers γ' m = Some fm /\ fcomp fm = c) ->
    fibers γ n = Some f -> failedb f = false -> fibers γ' n' = Some f' -> fcomp f = fcomp f' ->
    is_active (life f) = is_active (life f').
  Proof.
    intros CI St CI' St' NF' HL Hn Hnf Hn' Hc.
    assert (Hnf' : forall m fm, fibers γ' m = Some fm -> failedb fm = false).
    { intros m fm Hm; unfold failedb; destruct (life fm) as [[e|]| | |] eqn:Hl; try reflexivity.
      exfalso; exact (NF' m fm e Hm Hl). }
    apply (fail_frame (fun _ => False) γ γ' n f n' f' CI St CI' St'); auto.
    - intros c _; rewrite (HL c); split.
      + intros (m & fm & Hm & <-); exists m, fm; split; [exact Hm|split; [exact (Hnf' m fm Hm)|reflexivity]].
      + intros (m & fm & Hm & _ & <-); exists m, fm; auto.
    - exact (Hnf' n' f' Hn').
    - apply cone_false.
  Qed.

  (** A component with a failed fiber. *)
  Definition FailedC (γ : State) (c : C) : Prop :=
    exists m fm, fibers γ m = Some fm /\ failedb fm = true /\ fcomp fm = c.

  (** Two settled states with the same components, failures anywhere:
      outside the cone of the components that failed in either, no fiber
      has failed and activity agrees. *)
  Theorem fail_two (γ γ' : State) n f n' f' :
    CInv0 γ -> settled Σ prog γ -> CInv0 γ' -> settled Σ prog γ' ->
    (forall c, (exists m fm, fibers γ m = Some fm /\ fcomp fm = c) <->
               (exists m fm, fibers γ' m = Some fm /\ fcomp fm = c)) ->
    fibers γ n = Some f -> fibers γ' n' = Some f' -> fcomp f = fcomp f' ->
    ~ Cone (fun c => FailedC γ c \/ FailedC γ' c) (fcomp f) ->
    failedb f = false /\ failedb f' = false /\ is_active (life f) = is_active (life f').
  Proof.
    intros CI St CI' St' HP Hn Hn' Hc Nc.
    assert (Hnf : failedb f = false).
    { destruct (failedb f) eqn:E; [exfalso|reflexivity].
      apply Nc; apply cone_base; left; exists n, f; auto. }
    assert (Hnf' : failedb f' = false).
    { destruct (failedb f') eqn:E; [exfalso|reflexivity].
      apply Nc; apply cone_base; right; exists n', f'; auto. }
    split; [exact Hnf|split; [exact Hnf'|]].
    apply (fail_frame (fun c => FailedC γ c \/ FailedC γ' c) γ γ' n f n' f' CI St CI' St'); auto.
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

  (** A fiber that declares a key only failed fibers may provide is not
      Active. *)
  Theorem fail_dependent (γ : State) n f k :
    CInv0 γ -> settled Σ prog γ -> fibers γ n = Some f -> In k (cdeps (fcomp f)) ->
    (forall m fm, fibers γ m = Some fm -> In k (cprovs (fcomp fm)) -> failedb fm = true) ->
    is_active (life f) = false.
  Proof.
    intros CI St Hn Hk Hfail.
    destruct (is_active (life f)) eqn:Ha; [exfalso|reflexivity].
    destruct (proj1 (active_iff_nf γ n f CI St Hn (active_nf f Ha)) Ha k Hk) as (m & fm & Hm & Ham & Hp).
    pose proof (Hfail m fm Hm Hp) as E; rewrite (active_nf fm Ham) in E; discriminate.
  Qed.
End FailAbsent.
