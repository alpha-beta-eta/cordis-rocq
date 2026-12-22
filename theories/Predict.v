(** * Predicting the final configuration statically (research topic 5)

    docs/research/components-dsu.md C4: before running anything, compute from
    the component table which fibers end Active, and prove the prediction
    right. [Confluence.active_iff] says that at a settled state with no
    failure a fiber is Active exactly when every key it declares is
    provided by an Active fiber; ranks make that fixpoint equation have
    one solution ([Confluence.fix_unique]). [predict] computes the
    solution by recursion on rank, with the rank bound as fuel:

    - [predict_settled]: at any settled state with no failure (spawns
      allowed), a fiber is Active iff [predict] says so of its component,
      [predict] reading the list of components present;
    - [predict_static]: for a lifecycle run without spawns from a state
      [γ0], the list is that of [γ0]'s undisposed fibers
      ([present_comps]), so the outcome is known from [γ0] before the run.

    With spawns the children present at the end depend on operation
    results, so only the first theorem applies; failures are not
    predicted (both theorems ask [NoFailed]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Waits.
Import ListNotations.

Section Predict.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation Above := (Above Σ prog).

  (** ** The prediction *)

  (** [act L j c]: with [j] rounds of fuel, every key [c] declares is
      provided by a component of [L] that is itself predicted Active. *)
  Fixpoint act (L : list C) (j : nat) (c : C) : bool :=
    match j with
    | 0 => false
    | S j' => forallb (fun k => existsb (fun c' => kmem K_eq_dec k (cprovs c') && act L j' c') L)
                      (cdeps c)
    end.

  Definition predict (L : list C) (Rb : nat) (c : C) : bool := act L (S Rb) c.

  (** The components of the undisposed fibers of a state, in name order. *)
  Definition present_comps (γ : State) : list C :=
    flat_map (fun m => match fibers γ m with
                       | Some f => if disposed f then [] else [fcomp f]
                       | None => [] end) (names Σ γ).

  Lemma present_comps_spec (γ : State) c :
    WF K_eq_dec Σ prog γ ->
    In c (present_comps γ) <-> exists m f, fibers γ m = Some f /\ disposed f = false /\ fcomp f = c.
  Proof.
    intros W; unfold present_comps; rewrite in_flat_map; split.
    - intros (m & _ & H); destruct (fibers γ m) as [f|] eqn:Hm; [|destruct H].
      destruct (disposed f) eqn:Hd; [destruct H|]; destruct H as [<-|[]]; eauto.
    - intros (m & f & Hm & Hd & <-); exists m; split; [exact (in_names K_eq_dec Σ prog γ m f W Hm)|].
      rewrite Hm, Hd; left; reflexivity.
  Qed.

  (** ** Fuel beyond the rank does not matter *)
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above c c' -> rank c < rank c'.

  Lemma forallb_ext_in {A} (p q : A -> bool) l :
    (forall x, In x l -> p x = q x) -> forallb p l = forallb q l.
  Proof.
    induction l as [|x l IH]; intros H; cbn; [reflexivity|].
    rewrite (H x (or_introl eq_refl)), IH; [reflexivity|]; intros y Hy; apply H; right; exact Hy.
  Qed.

  Lemma existsb_ext_in {A} (p q : A -> bool) l :
    (forall x, In x l -> p x = q x) -> existsb p l = existsb q l.
  Proof.
    induction l as [|x l IH]; intros H; cbn; [reflexivity|].
    rewrite (H x (or_introl eq_refl)), IH; [reflexivity|]; intros y Hy; apply H; right; exact Hy.
  Qed.

  Lemma act_stable L j1 : forall j2 c, rank c < j1 -> rank c < j2 -> act L j1 c = act L j2 c.
  Proof.
    induction j1 as [|j1 IH]; intros j2 c H1 H2; [lia|].
    destruct j2 as [|j2]; [lia|]; cbn.
    apply forallb_ext_in; intros k Hk; apply existsb_ext_in; intros c' _.
    destruct (kmem K_eq_dec k (cprovs c')) eqn:Hp; cbn; [|reflexivity].
    assert (Hlt : rank c' < rank c) by (apply Hrank; left; exists k; split; [exact (kmem_In K_eq_dec k _ Hp) | exact Hk]).
    apply IH; lia.
  Qed.

  (** ** The prediction is right at every settled state *)
  (** The fuel [Rb] need only bound the ranks of the components in [L]. *)
  Theorem predict_settled Rb (γ : State) L n f :
    (forall c, In c L -> rank c <= Rb) ->
    CInv0 K_eq_dec Σ prog γ -> settled Σ prog γ -> NoFailed Σ γ ->
    (forall c, In c L <-> exists m fm, fibers γ m = Some fm /\ fcomp fm = c) ->
    fibers γ n = Some f ->
    (is_active (life f) = true <-> predict L Rb (fcomp f) = true).
  Proof.
    intros Hbnd CI St NF HL Hn.
    assert (G : forall r n f, rank (fcomp f) < r -> fibers γ n = Some f ->
              (is_active (life f) = true <-> act L (S (rank (fcomp f))) (fcomp f) = true)).
    { induction r as [|r IH]; intros n0 f0 Hr H0; [lia|].
      rewrite (active_iff K_eq_dec Σ prog γ n0 f0 CI St NF H0); cbn [act].
      rewrite forallb_forall; split.
      - intros Hall k Hk; apply existsb_exists.
        destruct (Hall k Hk) as (m & fm & Hm & Ha & Hp).
        assert (Hlt : rank (fcomp fm) < rank (fcomp f0))
          by (apply Hrank; left; exists k; split; [exact Hp | exact Hk]).
        exists (fcomp fm); split; [apply HL; eauto|].
        apply andb_true_iff; split; [unfold kmem; apply existsb_exists; exists k; split; [exact Hp|];
                                     unfold keqb; destruct (K_eq_dec k k); congruence|].
        rewrite (act_stable L (rank (fcomp f0)) (S (rank (fcomp fm))) (fcomp fm)) by lia.
        apply (IH m fm ltac:(lia) Hm); exact Ha.
      - intros Hall k Hk.
        destruct (proj1 (existsb_exists _ _) (Hall k Hk)) as (c' & Hc' & Hb).
        apply andb_true_iff in Hb as [Hp Hac].
        apply (kmem_In K_eq_dec) in Hp.
        destruct (proj1 (HL c') Hc') as (m & fm & Hm & <-).
        assert (Hlt : rank (fcomp fm) < rank (fcomp f0))
          by (apply Hrank; left; exists k; split; [exact Hp | exact Hk]).
        rewrite (act_stable L (rank (fcomp f0)) (S (rank (fcomp fm))) (fcomp fm)) in Hac by lia.
        exists m, fm; split; [exact Hm|]; split; [|exact Hp].
        apply (IH m fm ltac:(lia) Hm); exact Hac. }
    unfold predict.
    assert (HfL : In (fcomp f) L) by (apply HL; eauto).
    rewrite (act_stable L (S Rb) (S (rank (fcomp f))) (fcomp f)) by (pose proof (Hbnd (fcomp f) HfL); lia).
    exact (G (S (rank (fcomp f))) n f (Nat.lt_succ_diag_r _) Hn).
  Qed.

  (** ** Without spawns, the outcome is known from the start

      Bodies need not be bounded, and the fuel [Rb] need only bound the
      ranks of the components present at [γ0]. *)
  Theorem predict_static Rb (γ0 γ : State) n f :
    (forall c, In c (present_comps γ0) -> rank c <= Rb) ->
    (forall c c', ~ SpawnIn Σ c' (body Σ (prog c))) ->
    (forall c k, In k (cprovs c) -> AllDoneProv Σ k (body Σ (prog c))) ->
    CInv K_eq_dec Σ prog γ0 -> LRun K_eq_dec Σ prog γ0 γ ->
    quiet K_eq_dec Σ prog γ -> NoFailed Σ γ -> fibers γ n = Some f ->
    (is_active (life f) = true <-> predict (present_comps γ0) Rb (fcomp f) = true).
  Proof.
    intros Hbnd NoSpawn Total I0 R Q NF Hn.
    destruct (lrun_static K_eq_dec Σ prog rank Hrank NoSpawn Total γ0 γ I0 R) as [CI [T U]].
    pose proof (tw_wf K_eq_dec Σ prog γ (c_t _ _ _ _ CI)) as W.
    pose proof (tw_wf K_eq_dec Σ prog γ0 (c_t _ _ _ _ I0)) as W0.
    assert (St : settled Σ prog γ)
      by exact (quiet_settled_r K_eq_dec Σ prog rank γ Hrank W
                  (tw_inv2 K_eq_dec Σ prog γ (c_t _ _ _ _ CI)) Q).
    apply (predict_settled Rb γ _ n f Hbnd (cinv_0 K_eq_dec Σ prog γ CI) St NF); [|exact Hn].
    intros c; rewrite (present_comps_spec γ0 c W0); split.
    - intros (m & f0 & H0 & Hd & <-).
      destruct (U m f0 H0 Hd) as [fm Hm].
      destruct (T m fm Hm) as (f0' & H0' & Hc & _).
      rewrite H0 in H0'; injection H0' as <-; eauto.
    - intros (m & fm & Hm & <-).
      destruct (T m fm Hm) as (f0 & H0 & Hc & Hd).
      exists m, f0; split; [exact H0|]; split; [|congruence].
      rewrite <- Hd; exact (proj1 (settled_shape Σ prog γ m fm St NF Hm)).
  Qed.
End Predict.
