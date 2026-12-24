(** * L4 under rank-ordered scheduling (docs/properties/LOCALITY.md, section 3.2)

    [docs/research/incremental.md], topic D item 2: with several inputs in
    flight, [ReachTwice] shows a fiber may begin twice under some
    schedules. Here the schedule is constrained by rank: a fiber may take
    [L-Begin] only when no fiber of lower rank can take [L-Leave]
    ([RankOK]); lower fibers may still load, unload or undo. When no
    component body spawns ([Hns]), every run of this class, from any state
    meeting [TInvW] and whatever inputs are in flight, begins each fiber at
    most once ([reach_L4_rank]). Lowest rank first is such a schedule
    ([reach_L4_lowest]). [Hns] cannot be dropped
    ([ReachRankSpawn.rank_spawn_twice]).

    The argument. When [n] begins under [RankOK], every fiber it resolves
    a key to is Active with its target equal to its view, and so are their
    providers, down to the bottom ([begin_firm]): a provider ranks lower
    than its dependent, and an Active fiber whose target differs from its
    view could take [L-Leave]. Call such a fiber firm ([Firm]).

    Firm is not kept by every step: an old spawn item (left by a reaction)
    lets a parent that unloads retire a firm provider, which is disposed
    but stays Active, its keys visible, until it leaves. So [Firm] is
    widened to [Hold]: firm, or doomed ([TD]: the target is [None] for
    good). [TD] holds of a fiber that is gone, or disposed, or reads a key
    whose every present provider is not Active and doomed itself. In a
    lifecycle run under [Hns] no fiber is created ([back]), disposal is
    never undone, and a doomed fiber that is not Active never becomes
    Active ([nonactive_step]), so [TD] is kept by every step ([td_step]).
    A key has one present provider at most ([one_provider]); when a doomed
    provider of a key [n] reads leaves, [n] is doomed in turn
    ([owner_step], [reads_step]). So [Hold] is kept ([hold_step]), and
    after its begin [n] is [Locked]: its dependencies held and its target
    its view, or doomed; either way it cannot begin again. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence.
From Cordis Require ReachOnce ReachExists.
Import ListNotations.

Section ReachRank.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation owner := (owner Σ).
  Local Notation pid := (pid Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation visible := (@visible K Σ C).
  Local Notation resolve := (@resolve K Σ C).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation WF := (WF K_eq_dec Σ prog).

  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hns : forall c c', ~ SpawnIn Σ c' (cbody c).

  Local Notation TInvW := (TInvW K_eq_dec Σ prog).
  Local Notation Lifecycle := (@ReachOnce.Lifecycle C).

  (** ** Firm fibers: Active, target equal to view, providers firm *)
  Inductive Firm (γ : State) : nat -> Prop :=
  | firm_in x f acc w :
      fibers γ x = Some f -> life f = Active Σ acc w -> target γ x = Some w ->
      (forall k b, In k (cdeps (fcomp f)) -> binds γ k = Some b -> Firm γ (owner b)) ->
      Firm γ x.

  Lemma target_is_some γ x w : target γ x = Some w -> target_is K_eq_dec Σ prog γ x w = true.
  Proof.
    intros H; unfold target_is; rewrite H.
    destruct (view_eq_dec K_eq_dec w w); [reflexivity | contradiction].
  Qed.

  (** An Active fiber whose target is its view has no lifecycle step. *)
  Lemma settled_active_nostep γ x f acc w ℓ :
    fibers γ x = Some f -> life f = Active Σ acc w -> target γ x = Some w ->
    In ℓ (lifecycle_labels x) -> step γ ℓ = None.
  Proof.
    intros Hf Hl Ht Hin; cbn in Hin.
    repeat (destruct Hin as [<-|Hin]; [cbn [Calculus.step]; rewrite Hf, Hl;
              try rewrite (target_is_some γ x w Ht); reflexivity|]); destruct Hin.
  Qed.

  Lemma lstep_present γ γ' n ℓ :
    In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> exists fn, fibers γ n = Some fn.
  Proof.
    intros Hin Hs; destruct (fibers γ n) as [fn|] eqn:Hn; [exists fn; reflexivity|].
    rewrite (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin) in Hs; discriminate.
  Qed.

  Lemma resolve_bound γ ks w k : resolve γ ks = Some w -> In k ks -> exists p, visible γ k = Some p.
  Proof.
    revert w; induction ks as [|k' ks IH]; intros w H Hin; [destruct Hin|]; cbn in H.
    destruct (visible γ k') as [p|] eqn:Hv; [|discriminate].
    destruct (resolve γ ks) as [w'|] eqn:Hr; [|discriminate].
    destruct Hin as [<-|Hin]; [exists p; exact Hv | exact (IH w' eq_refl Hin)].
  Qed.

  Lemma visible_binds γ k p : visible γ k = Some p ->
    exists b fo, binds γ k = Some b /\ pid b = p /\ fibers γ (owner b) = Some fo /\
                 is_active Σ (life fo) = true.
  Proof.
    unfold Calculus.visible; destruct (binds γ k) as [b|]; [|discriminate].
    destruct (fibers γ (owner b)) as [fo|] eqn:Ho; [|discriminate].
    destruct (is_active Σ (life fo)) eqn:Ha; [|discriminate].
    intros [= <-]; exists b, fo; auto.
  Qed.

  (** ** What a step of another fiber leaves alone *)

  (** A binding owned by another present fiber keeps its pid and owner. *)
  Lemma other_binding γ γ' n ℓ fn k b :
    TInvW γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
    binds γ k = Some b -> owner b <> n ->
    exists b', binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b.
  Proof.
    intros T Hin Hs Hfn Hb Hon.
    pose proof (tw_wf _ _ _ _ T) as W.
    destruct (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn T Hin Hs Hfn) as (_ & _ & _ & _ & E5).
    destruct (E5 k) as [H|[(b0 & b' & Hb0 & Hb' & Hp & Ho)|Hm]].
    - exists b; rewrite H; auto.
    - rewrite Hb in Hb0; injection Hb0 as <-; exists b'; auto.
    - exfalso.
      destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hko & _).
      pose proof (wf_disjoint _ _ _ _ W (owner b) n fo fn Hon Hfo Hfn) as D.
      unfold overlaps in D.
      assert (E : existsb (fun k' => kmem K_eq_dec k' (fprovs Σ prog fn)) (fprovs Σ prog fo) = true).
      { apply existsb_exists; exists k; split; [exact (kmem_In K_eq_dec k _ Hko) | exact Hm]. }
      congruence.
  Qed.

  (** ** At a rank-ordered begin, the providers are firm *)
  (** No fiber of rank below [r] can take [L-Leave]. Lower fibers may
      still be loading, unloading or undoing: only an Active fiber that
      could leave would make a provider unfirm. *)
  Definition LowerStuck (γ : State) (r : nat) : Prop :=
    forall m fm, fibers γ m = Some fm -> rank (fcomp fm) < r -> step γ (LLeave m) = None.

  Lemma begin_firm γ r : TInvW γ -> LowerStuck γ r ->
    forall o fo, fibers γ o = Some fo -> rank (fcomp fo) < r -> is_active Σ (life fo) = true -> Firm γ o.
  Proof.
    intros T LS.
    pose proof (tw_wf _ _ _ _ T) as W.
    assert (G : forall N o fo, rank (fcomp fo) < N -> fibers γ o = Some fo -> rank (fcomp fo) < r ->
                  is_active Σ (life fo) = true -> Firm γ o).
    { induction N as [|N IH]; intros o fo HN Ho Hr Ha; [lia|].
      destruct (life fo) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      assert (Ht : target γ o = Some w).
      { pose proof (LS o fo Ho Hr) as S.
        cbn [Calculus.step] in S; rewrite Ho, Hl in S.
        unfold target_is in S; destruct (target γ o) as [w'|] eqn:E; [|discriminate].
        destruct (view_eq_dec K_eq_dec w w') as [->|]; [reflexivity | discriminate]. }
      apply (firm_in γ o fo acc w Ho Hl Ht).
      intros k b Hk Hb.
      assert (Hr' : resolve γ (cdeps (fcomp fo)) = Some w).
      { unfold Calculus.target in Ht; rewrite Ho in Ht; destruct (disposed fo); [discriminate | exact Ht]. }
      destruct (resolve_bound γ _ w k Hr' Hk) as (p & Hv).
      destruct (visible_binds γ k p Hv) as (b0 & fq & Hb0 & _ & Hfq & Haq).
      rewrite Hb in Hb0; injection Hb0 as <-.
      destruct (wf_bind _ _ _ _ W k b Hb) as (fq' & Hfq' & _ & Hko & _).
      rewrite Hfq in Hfq'; injection Hfq' as <-.
      pose proof (prov_rank K_eq_dec Σ prog rank Hrank fq fo k Hko Hk) as Hlt.
      apply (IH (owner b) fq); [lia | exact Hfq | lia | exact Haq]. }
    intros o fo Ho Hr Ha; exact (G (S (rank (fcomp fo))) o fo (le_n _) Ho Hr Ha).
  Qed.

  (** ** Rank-ordered runs *)
  Definition RankOK (γ : State) (n : nat) : Prop :=
    forall f, fibers γ n = Some f -> LowerStuck γ (rank (fcomp f)).

  (** Every [L-Begin] happens when no fiber of lower rank has another
      lifecycle step. *)
  Inductive RankRun : State -> list (@Label C) -> Prop :=
  | rr_nil γ : RankRun γ []
  | rr_cons γ ℓ γ1 ls :
      step γ ℓ = Some γ1 -> (forall n, ℓ = LBegin n -> RankOK γ n) -> RankRun γ1 ls ->
      RankRun γ (ℓ :: ls).

  (** Lowest rank first: every step is one of a fiber of least rank
      among those with a lifecycle step. *)
  Definition Lowest (γ : State) (x : nat) : Prop :=
    forall fx m fm ℓ, fibers γ x = Some fx -> fibers γ m = Some fm -> rank (fcomp fm) < rank (fcomp fx) ->
      In ℓ (lifecycle_labels m) -> step γ ℓ = None.

  Inductive LowRun : State -> list (@Label C) -> Prop :=
  | lw_nil γ : LowRun γ []
  | lw_cons γ ℓ x γ1 ls :
      In ℓ (lifecycle_labels x) -> Lowest γ x -> step γ ℓ = Some γ1 -> LowRun γ1 ls -> LowRun γ (ℓ :: ls).

  Lemma lowrun_rankrun γ ls : LowRun γ ls -> RankRun γ ls.
  Proof.
    induction 1 as [γ|γ ℓ x γ1 ls Hin Hlow Hs _ IH]; [exact (rr_nil γ)|].
    apply (rr_cons γ ℓ γ1 ls Hs); [|exact IH].
    intros n -> f Hf m fm Hm Hr.
    assert (x = n) by (cbn in Hin; intuition congruence); subst x.
    exact (Hlow f m fm (LLeave m) Hf Hm Hr ltac:(cbn; tauto)).
  Qed.


  (** ** What a lifecycle step can do to a record *)

  (** No fiber is created; components and disposal are kept, and so is
      the life of every fiber but the stepper. *)
  Lemma back γ γ' m ℓ x fx' :
    TInvW γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' -> fibers γ' x = Some fx' ->
    exists fx, fibers γ x = Some fx /\ fcomp fx' = fcomp fx /\
      (disposed fx = true -> disposed fx' = true) /\ (x <> m -> life fx' = life fx).
  Proof.
    intros T Hin Hs Hx'.
    destruct (lstep_present γ γ' m ℓ Hin Hs) as [fm Hfm].
    destruct (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' m ℓ fm T Hin Hs Hfm) as (E1 & E2 & E3 & _ & _).
    destruct (fibers γ x) as [fx|] eqn:Hx.
    - exists fx; split; [reflexivity|].
      destruct (Nat.eq_dec x m) as [->|Hxm].
      + rewrite Hfm in Hx; injection Hx as E; subst fx.
        destruct (E3 fx' Hx') as [Hc Hd]; split; [exact Hc|]; split; [rewrite Hd; auto | intros []; reflexivity].
      + destruct (E1 x fx Hxm Hx) as [H|[H _]]; rewrite Hx' in H; injection H as E; subst fx';
          cbn; repeat split; auto.
    - destruct (E2 x fx' Hx Hx') as [_ Hsp]; exfalso; exact (Hns _ _ Hsp).
  Qed.

  (** A fiber that is Active after its own step was not Active before,
      and its target was set. *)
  Lemma active_after γ γ' m ℓ fm fm' :
    In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' -> fibers γ m = Some fm -> fibers γ' m = Some fm' ->
    is_active Σ (life fm') = true -> is_active Σ (life fm) = false /\ target γ m <> None.
  Proof.
    intros Hin Hs Hfm Hfm' Ha.
    cbn in Hin; repeat destruct Hin as [<-|Hin]; try destruct Hin;
      cbn [Calculus.step] in Hs; rewrite Hfm in Hs.
    - (* L-Begin *)
      destruct (life fm) as [[z|]|P acc w|acc w|acc w z]; try discriminate.
      destruct (target γ m); [|discriminate]; injection Hs as <-.
      rewrite fibers_set_life, Nat.eqb_refl in Hfm'; injection Hfm' as <-; cbn in Ha; discriminate.
    - (* L-Step *)
      destruct (life fm) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ m P w) eqn:Hm; [|discriminate]; injection Hs as <-.
      destruct P as [| |k a κ|k s0 P'|c P']; cbn [load_step] in Hfm';
        repeat match type of Hfm' with context [match ?e with _ => _ end] => destruct e end;
        rewrite fibers_set_life, Nat.eqb_refl in Hfm'; injection Hfm' as <-; cbn in Ha; try discriminate.
      split; [reflexivity|].
      cbn in Hm; unfold target_is in Hm; destruct (target γ m); [discriminate | discriminate Hm].
    - (* L-Divert *)
      destruct (life fm) as [z|P acc w|acc w|acc w z]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ m w); [discriminate|]; injection Hs as <-.
      rewrite fibers_set_life, Nat.eqb_refl in Hfm'; injection Hfm' as <-; cbn in Ha; discriminate.
    - (* L-Leave *)
      destruct (life fm) as [z|P acc w|acc w|acc w z]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ m w); [discriminate|]; injection Hs as <-.
      rewrite fibers_set_life, Nat.eqb_refl in Hfm'; injection Hfm' as <-; cbn in Ha; discriminate.
    - (* L-Undo *)
      destruct (life fm) as [z|P acc w|acc w|[|u acc] w z]; try discriminate; unheld Hs.
      destruct (Ordering.undo_step_shape K_eq_dec Σ γ γ' m fm u acc w z Hs) as (γ1 & -> & _).
      rewrite fibers_set_life, Nat.eqb_refl in Hfm'; injection Hfm' as <-; cbn in Ha; discriminate.
    - (* L-RetireChild *)
      destruct (life fm) as [z|P acc w|acc w|[|[k p t g|k p|m0] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      destruct (held Σ γ m (USpawn Σ m0 :: acc) || disposed g); [discriminate|]; injection Hs as <-.
      apply fibers_set_fiber_inv in Hfm' as [[-> ->]|[_ H]].
      + rewrite Hfm in Hg; injection Hg as <-; cbn in Ha; rewrite Hl in Ha; discriminate.
      + rewrite Hfm in H; injection H as <-; rewrite Hl in Ha; discriminate.
    - (* L-Unloaded *)
      destruct (life fm) as [z|P acc w|acc w|[|u acc] w z]; try discriminate; injection Hs as <-.
      rewrite fibers_set_life, Nat.eqb_refl in Hfm'; injection Hfm' as <-; cbn in Ha; discriminate.
    - (* L-Remove *)
      destruct (life fm) as [z|P acc w|acc w|acc w z]; try discriminate.
      destruct (disposed fm && negb (has_child Σ γ m)); [|discriminate]; injection Hs as <-.
      cbn in Hfm'; unfold fupd in Hfm'; rewrite Nat.eqb_refl in Hfm'; discriminate.
  Qed.

  (** A key has one present provider at most. *)
  Lemma one_provider γ z m fz fm k :
    TInvW γ -> fibers γ z = Some fz -> fibers γ m = Some fm ->
    kmem K_eq_dec k ((fprovs Σ prog) fz) = true -> kmem K_eq_dec k ((fprovs Σ prog) fm) = true -> z = m.
  Proof.
    intros T Hz Hm Hkz Hkm; destruct (Nat.eq_dec z m) as [|Hne]; [assumption|exfalso].
    pose proof (wf_disjoint _ _ _ _ (tw_wf _ _ _ _ T) z m fz fm Hne Hz Hm) as D; unfold overlaps in D.
    assert (E : existsb (fun k' => kmem K_eq_dec k' ((fprovs Σ prog) fm)) ((fprovs Σ prog) fz) = true).
    { apply existsb_exists; exists k; split; [exact (kmem_In K_eq_dec k _ Hkz) | exact Hkm]. }
    congruence.
  Qed.

  (** ** Doomed fibers: the target is [None] for good *)
  Inductive TD (γ : State) : nat -> Prop :=
  | td_gone y : fibers γ y = None -> TD γ y
  | td_disp y fy : fibers γ y = Some fy -> disposed fy = true -> TD γ y
  | td_key y fy k :
      fibers γ y = Some fy -> In k (cdeps (fcomp fy)) ->
      (forall z fz, fibers γ z = Some fz -> kmem K_eq_dec k ((fprovs Σ prog) fz) = true ->
         is_active Σ (life fz) = false) ->
      (forall z fz, fibers γ z = Some fz -> kmem K_eq_dec k ((fprovs Σ prog) fz) = true -> TD γ z) ->
      TD γ y.

  Lemma td_target γ y : TInvW γ -> TD γ y -> target γ y = None.
  Proof.
    intros T H; pose proof (tw_wf _ _ _ _ T) as W.
    destruct H as [y Hy|y fy Hy Hd|y fy k Hy Hk Hna _]; unfold Calculus.target.
    - rewrite Hy; reflexivity.
    - rewrite Hy, Hd; reflexivity.
    - rewrite Hy; destruct (disposed fy); [reflexivity|].
      destruct (resolve γ (cdeps (fcomp fy))) as [w|] eqn:Hr; [|reflexivity].
      destruct (resolve_bound γ _ w k Hr Hk) as (p & Hv).
      destruct (visible_binds γ k p Hv) as (b & fo & Hb & _ & Hfo & Ha).
      destruct (wf_bind _ _ _ _ W k b Hb) as (fo' & Hfo' & _ & Hko & _).
      rewrite Hfo in Hfo'; injection Hfo' as <-.
      rewrite (Hna _ fo Hfo Hko) in Ha; discriminate.
  Qed.

  (** A fiber that is not Active, with target [None], stays not Active. *)
  Lemma nonactive_step γ γ' m ℓ z fz fz' :
    TInvW γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' ->
    fibers γ z = Some fz -> fibers γ' z = Some fz' ->
    is_active Σ (life fz) = false -> target γ z = None -> is_active Σ (life fz') = false.
  Proof.
    intros T Hin Hs Hz Hz' Hna Ht.
    destruct (is_active Σ (life fz')) eqn:Ha; [exfalso|reflexivity].
    destruct (Nat.eq_dec z m) as [->|Hzm].
    - destruct (active_after γ γ' m ℓ fz fz' Hin Hs Hz Hz' Ha) as [_ H]; exact (H Ht).
    - destruct (back γ γ' m ℓ z fz' T Hin Hs Hz') as (fx & Hx & _ & _ & Hl).
      rewrite Hz in Hx; injection Hx as <-.
      rewrite (Hl Hzm), Hna in Ha; discriminate.
  Qed.

  Lemma td_step γ γ' m ℓ y :
    TInvW γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' -> TD γ y -> TD γ' y.
  Proof.
    intros T Hin Hs H.
    induction H as [y Hy|y fy Hy Hd|y fy k Hy Hk Hna Htd IH].
    - apply td_gone; destruct (fibers γ' y) as [fy'|] eqn:Hy'; [|reflexivity].
      destruct (back γ γ' m ℓ y fy' T Hin Hs Hy') as (fx & Hx & _); congruence.
    - destruct (fibers γ' y) as [fy'|] eqn:Hy'; [|exact (td_gone γ' y Hy')].
      destruct (back γ γ' m ℓ y fy' T Hin Hs Hy') as (fx & Hx & _ & Hd' & _).
      rewrite Hy in Hx; injection Hx as <-.
      exact (td_disp γ' y fy' Hy' (Hd' Hd)).
    - destruct (fibers γ' y) as [fy'|] eqn:Hy'; [|exact (td_gone γ' y Hy')].
      destruct (back γ γ' m ℓ y fy' T Hin Hs Hy') as (fx & Hx & Hc & _).
      rewrite Hy in Hx; injection Hx as <-.
      apply (td_key γ' y fy' k Hy'); [rewrite Hc; exact Hk| |].
      + intros z fz' Hz' Hkz.
        destruct (back γ γ' m ℓ z fz' T Hin Hs Hz') as (fz & Hz & Hcz & _).
        assert (Hkz0 : kmem K_eq_dec k ((fprovs Σ prog) fz) = true)
          by (unfold Preservation.fprovs in *; rewrite <- Hcz; exact Hkz).
        exact (nonactive_step γ γ' m ℓ z fz fz' T Hin Hs Hz Hz' (Hna z fz Hz Hkz0)
                 (td_target γ z T (Htd z fz Hz Hkz0))).
      + intros z fz' Hz' Hkz.
        destruct (back γ γ' m ℓ z fz' T Hin Hs Hz') as (fz & Hz & Hcz & _).
        assert (Hkz0 : kmem K_eq_dec k ((fprovs Σ prog) fz) = true)
          by (unfold Preservation.fprovs in *; rewrite <- Hcz; exact Hkz).
        exact (IH z fz Hz Hkz0).
  Qed.

  (** ** Holding fibers: firm, or doomed *)
  Inductive Hold (γ : State) : nat -> Prop :=
  | hold_firm x f acc w :
      fibers γ x = Some f -> life f = Active Σ acc w -> target γ x = Some w ->
      (forall k b, In k (cdeps (fcomp f)) -> binds γ k = Some b -> Hold γ (owner b)) ->
      Hold γ x
  | hold_td x : TD γ x -> Hold γ x.

  Lemma firm_hold γ x : Firm γ x -> Hold γ x.
  Proof.
    induction 1 as [x f acc w Hf Hl Ht _ IH]; exact (hold_firm γ x f acc w Hf Hl Ht IH).
  Qed.

  Definition HoldDeps (γ : State) (f : Fiber) : Prop :=
    forall k b, In k (cdeps (fcomp f)) -> binds γ k = Some b -> Hold γ (owner b).

  (** The visible owner of a key takes a step: it was Active, so the step
      is its [L-Leave]; it holds, so it is doomed, and afterwards every
      present provider of the key is not Active and doomed. *)
  Lemma owner_step γ γ' m ℓ k b :
    TInvW γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' ->
    binds γ k = Some b -> owner b = m -> visible γ k <> None -> Hold γ m ->
    (forall z fz, fibers γ' z = Some fz -> kmem K_eq_dec k ((fprovs Σ prog) fz) = true ->
       is_active Σ (life fz) = false) /\
    (forall z fz, fibers γ' z = Some fz -> kmem K_eq_dec k ((fprovs Σ prog) fz) = true -> TD γ' z).
  Proof.
    intros T Hin Hs Hb Ho Hv Hm.
    pose proof (tw_wf _ _ _ _ T) as W.
    destruct (visible γ k) as [p|] eqn:Hv'; [clear Hv|contradiction].
    destruct (visible_binds γ k p Hv') as (b0 & fo & Hb0 & _ & Hfo & Ha).
    rewrite Hb in Hb0; injection Hb0 as <-.
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo' & Hfo' & _ & Hko & _).
    rewrite Hfo in Hfo'; injection Hfo' as <-.
    rewrite Ho in Hfo.
    assert (Htd : TD γ m).
    { destruct Hm as [x f acc w Hf Hl Ht _|x Htd]; [|exact Htd].
      rewrite (settled_active_nostep γ x f acc w ℓ Hf Hl Ht Hin) in Hs;
        discriminate. }
    assert (One : forall z fz', fibers γ' z = Some fz' -> kmem K_eq_dec k ((fprovs Σ prog) fz') = true ->
                    z = m /\ fibers γ m = Some fo).
    { intros z fz' Hz' Hkz.
      destruct (back γ γ' m ℓ z fz' T Hin Hs Hz') as (fz & Hz & Hcz & _).
      assert (Hkz0 : kmem K_eq_dec k ((fprovs Σ prog) fz) = true)
        by (unfold Preservation.fprovs in *; rewrite <- Hcz; exact Hkz).
      split; [exact (one_provider γ z m fz fo k T Hz Hfo Hkz0 Hko) | exact Hfo]. }
    split.
    - intros z fz' Hz' Hkz; destruct (One z fz' Hz' Hkz) as [-> _].
      destruct (is_active Σ (life fz')) eqn:Ha'; [|reflexivity].
      destruct (active_after γ γ' m ℓ fo fz' Hin Hs Hfo Hz' Ha') as [Hn _]; congruence.
    - intros z fz' Hz' Hkz; destruct (One z fz' Hz' Hkz) as [-> _].
      exact (td_step γ γ' m ℓ m T Hin Hs Htd).
  Qed.

  Lemma vis_keep γ γ' m ℓ k b :
    TInvW γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' ->
    binds γ k = Some b -> owner b <> m ->
    visible γ' k = visible γ k /\ exists b', binds γ' k = Some b' /\ owner b' = owner b.
  Proof.
    intros T Hin Hs Hb Hon.
    destruct (lstep_present γ γ' m ℓ Hin Hs) as [fm Hfm].
    destruct (other_binding γ γ' m ℓ fm k b T Hin Hs Hfm Hb Hon)
      as (b' & Hb' & Hp & Ho).
    split; [|exists b'; auto].
    unfold Calculus.visible; rewrite Hb, Hb', Ho, Hp.
    destruct (fibers γ (owner b)) as [fo|] eqn:Hfo.
    - destruct (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' m ℓ fm T Hin Hs Hfm) as (E1 & _).
      destruct (E1 (owner b) fo Hon Hfo) as [H|[H _]]; rewrite H; reflexivity.
    - destruct (fibers γ' (owner b)) as [fo'|] eqn:Hfo'; [|reflexivity].
      destruct (back γ γ' m ℓ (owner b) fo' T Hin Hs Hfo') as (fx & Hx & _); congruence.
  Qed.

  Lemma resolve_keep γ γ' ks :
    (forall k, In k ks -> visible γ' k = visible γ k) -> resolve γ' ks = resolve γ ks.
  Proof.
    intros V; induction ks as [|k ks IH]; cbn; [reflexivity|].
    rewrite (V k (or_introl eq_refl)), IH; [reflexivity|].
    intros k' H; apply V; right; exact H.
  Qed.

  Lemma dep_owner_dec (γ : State) m (ks : list K) :
    (exists k b, In k ks /\ binds γ k = Some b /\ owner b = m) \/
    (forall k b, In k ks -> binds γ k = Some b -> owner b <> m).
  Proof.
    induction ks as [|k ks IH]; [right; intros k b []|].
    destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eq_dec (owner b) m) as [E|Ne]|].
    - left; exists k, b; split; [left; reflexivity|]; auto.
    - destruct IH as [(k' & b' & H1 & H2 & H3)|IH]; [left; exists k', b'; split; [right|]; auto|].
      right; intros k' b' [<-|H] Hb'; [congruence | exact (IH k' b' H Hb')].
    - destruct IH as [(k' & b' & H1 & H2 & H3)|IH]; [left; exists k', b'; split; [right|]; auto|].
      right; intros k' b' [<-|H] Hb'; [congruence | exact (IH k' b' H Hb')].
  Qed.

  (** A fiber with target [Some w] whose dependencies are bound by
      holding fibers: after a step, it reads the same bindings with the
      same target, or it is doomed. *)
  Lemma reads_step γ γ' m ℓ x f f' w :
    TInvW γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' ->
    fibers γ x = Some f -> fibers γ' x = Some f' -> fcomp f' = fcomp f -> disposed f' = disposed f ->
    target γ x = Some w -> HoldDeps γ f ->
    (target γ' x = Some w /\
     forall k b', In k (cdeps (fcomp f)) -> binds γ' k = Some b' ->
       exists b, binds γ k = Some b /\ owner b' = owner b) \/ TD γ' x.
  Proof.
    intros T Hin Hs Hx Hx' Hc Hd Ht HD.
    assert (Hdp : disposed f = false).
    { unfold Calculus.target in Ht; rewrite Hx in Ht; destruct (disposed f); [discriminate | reflexivity]. }
    assert (Hr : resolve γ (cdeps (fcomp f)) = Some w).
    { unfold Calculus.target in Ht; rewrite Hx, Hdp in Ht; exact Ht. }
    destruct (dep_owner_dec γ m (cdeps (fcomp f))) as [(k & b & Hk & Hb & Ho)|No].
    - right.
      destruct (resolve_bound γ _ w k Hr Hk) as (p & Hv).
      assert (Hm : Hold γ m) by (rewrite <- Ho; exact (HD k b Hk Hb)).
      destruct (owner_step γ γ' m ℓ k b T Hin Hs Hb Ho ltac:(congruence) Hm) as [H1 H2].
      exact (td_key γ' x f' k Hx' ltac:(rewrite Hc; exact Hk) H1 H2).
    - left.
      assert (V : forall k, In k (cdeps (fcomp f)) ->
                exists b, binds γ k = Some b /\ visible γ' k = visible γ k /\
                  exists b', binds γ' k = Some b' /\ owner b' = owner b).
      { intros k Hk.
        destruct (resolve_bound γ _ w k Hr Hk) as (p & Hv).
        destruct (visible_binds γ k p Hv) as (b & fo & Hb & _).
        exists b; split; [exact Hb|].
        exact (vis_keep γ γ' m ℓ k b T Hin Hs Hb (No k b Hk Hb)). }
      split.
      + unfold Calculus.target; rewrite Hx', Hd, Hdp, Hc.
        rewrite <- Hr; apply resolve_keep.
        intros k Hk; destruct (V k Hk) as (b & _ & E & _); exact E.
      + intros k b' Hk Hb'.
        destruct (V k Hk) as (b & Hb & _ & b'' & Hb'' & Ho).
        rewrite Hb' in Hb''; injection Hb'' as <-; exists b; auto.
  Qed.

  Lemma hold_step γ γ' m ℓ x :
    TInvW γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' -> Hold γ x -> Hold γ' x.
  Proof.
    intros T Hin Hs H.
    induction H as [x f acc w Hf Hl Ht Hd IH|x Htd].
    2: exact (hold_td γ' x (td_step γ γ' m ℓ x T Hin Hs Htd)).
    assert (Hxm : x <> m).
    { intros ->; rewrite (settled_active_nostep γ m f acc w ℓ Hf Hl Ht Hin) in Hs;
        discriminate. }
    destruct (lstep_present γ γ' m ℓ Hin Hs) as [fm Hfm].
    destruct (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' m ℓ fm T Hin Hs Hfm) as (E1 & _).
    destruct (E1 x f Hxm Hf) as [Hf'|[Hf' _]].
    - destruct (reads_step γ γ' m ℓ x f f w T Hin Hs Hf Hf' eq_refl eq_refl Ht Hd) as [[Ht' Hb']|Htd].
      + apply (hold_firm γ' x f acc w Hf' Hl Ht').
        intros k b' Hk Hb; destruct (Hb' k b' Hk Hb) as (b & Hb0 & Ho); rewrite Ho.
        exact (IH k b Hk Hb0).
      + exact (hold_td γ' x Htd).
    - exact (hold_td γ' x (td_disp γ' x _ Hf' eq_refl)).
  Qed.

  Lemma deps_keep γ γ' m ℓ x f f' w :
    TInvW γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' ->
    fibers γ x = Some f -> fibers γ' x = Some f' -> fcomp f' = fcomp f -> disposed f' = disposed f ->
    target γ x = Some w -> HoldDeps γ f -> (target γ' x = Some w /\ HoldDeps γ' f') \/ TD γ' x.
  Proof.
    intros T Hin Hs Hx Hx' Hc Hd Ht HD.
    destruct (reads_step γ γ' m ℓ x f f' w T Hin Hs Hx Hx' Hc Hd Ht HD) as [[Ht' Hb']|Htd];
      [left|right; exact Htd].
    split; [exact Ht'|]; intros k b' Hk Hb; rewrite Hc in Hk.
    destruct (Hb' k b' Hk Hb) as (b & Hb0 & Ho); rewrite Ho.
    exact (hold_step γ γ' m ℓ (owner b) T Hin Hs (HD k b Hk Hb0)).
  Qed.

  (** ** After its begin, a fiber is locked or doomed *)
  Definition Locked (γ : State) (n : nat) : Prop :=
    TD γ n \/
    exists f, fibers γ n = Some f /\ disposed f = false /\
      ((exists P acc w, life f = Loading Σ P acc w /\ target γ n = Some w /\ HoldDeps γ f) \/
       (exists acc w, life f = Active Σ acc w /\ target γ n = Some w /\ HoldDeps γ f) \/
       (exists acc w e, life f = Unloading Σ acc w (Some e)) \/
       (exists e, life f = Inactive Σ (Some e))).

  Lemma locked_step γ γ' m ℓ n :
    TInvW γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' -> Locked γ n -> Locked γ' n.
  Proof.
    intros T Hin Hs [Htd|(f & Hf & Hdp & Hcase)]; [left; exact (td_step γ γ' m ℓ n T Hin Hs Htd)|].
    destruct (lstep_present γ γ' m ℓ Hin Hs) as [fm Hfm].
    destruct (Nat.eq_dec m n) as [->|Hmn].
    - (* a step of [n] itself *)
      rewrite Hf in Hfm; injection Hfm as <-.
      pose proof (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' n ℓ f T Hin Hs Hf) as (_ & _ & E3 & E4 & _).
      destruct (fibers γ' n) as [f'|] eqn:Hf'; [|rewrite (E4 eq_refl) in Hdp; discriminate].
      destruct (E3 f' eq_refl) as [Hc Hd'].
      destruct Hcase as [(P & acc & w & Hl & Ht & FD)|[(acc & w & Hl & Ht & FD)|[(acc & w & e & Hl)|(e & Hl)]]].
      + destruct (deps_keep γ γ' n ℓ n f f' w T Hin Hs Hf Hf' Hc Hd' Ht FD) as [[Ht' FD']|Htd];
          [|left; exact Htd].
        right; exists f'; split; [exact Hf'|]; split; [rewrite Hd'; exact Hdp|].
        cbn in Hin; repeat destruct Hin as [<-|Hin]; try destruct Hin;
          cbn [Calculus.step] in Hs; rewrite Hf, Hl in Hs; try discriminate.
        * (* L-Step *)
          destruct (may_step K_eq_dec Σ prog γ n P w); [|discriminate]; injection Hs as <-.
          destruct P as [| |k a κ|k s0 P'|c P']; cbn [load_step] in Hf';
            repeat match type of Hf' with context [match ?e with _ => _ end] => destruct e end;
            rewrite fibers_set_life, Nat.eqb_refl in Hf'; injection Hf' as <-; cbn [Calculus.life].
          all: first [ left; eexists _, _, w; split; [reflexivity | split; assumption]
                     | right; left; exists acc, w; split; [reflexivity | split; assumption]
                     | right; right; left; eexists _, w, _; reflexivity ].
        * (* L-Divert: the target is the view *)
          rewrite (target_is_some γ n w Ht) in Hs; discriminate.
      + rewrite (settled_active_nostep γ n f acc w ℓ Hf Hl Ht Hin) in Hs;
          discriminate.
      + right; exists f'; split; [exact Hf'|]; split; [rewrite Hd'; exact Hdp|].
        cbn in Hin; repeat destruct Hin as [<-|Hin]; try destruct Hin;
          cbn [Calculus.step] in Hs; rewrite Hf, Hl in Hs; try discriminate.
        * (* L-Undo *)
          destruct acc as [|u acc]; [discriminate|]; unheld Hs.
          destruct (Ordering.undo_step_shape K_eq_dec Σ γ γ' n f u acc w (Some e) Hs) as (γ1 & -> & _).
          rewrite fibers_set_life, Nat.eqb_refl in Hf'; injection Hf' as <-; cbn [Calculus.life].
          right; right; left; exists acc, w, e; reflexivity.
        * (* L-RetireChild: the child is another fiber *)
          destruct acc as [|[k p t g|k p|m0] acc]; try discriminate.
          destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
          destruct (held Σ γ n (USpawn Σ m0 :: acc) || disposed g); [discriminate|]; injection Hs as <-.
          apply fibers_set_fiber_inv in Hf' as [[<- ->]|[_ Hf']].
          -- cbn in Hd'; congruence.
          -- rewrite Hf in Hf'; injection Hf' as <-.
             right; right; left; exists (USpawn Σ m0 :: acc), w, e; exact Hl.
        * (* L-Unloaded *)
          destruct acc; [|discriminate]; injection Hs as <-.
          rewrite fibers_set_life, Nat.eqb_refl in Hf'; injection Hf' as <-; cbn [Calculus.life].
          right; right; right; exists e; reflexivity.
      + right; exists f'; split; [exact Hf'|]; split; [rewrite Hd'; exact Hdp|].
        cbn in Hin; repeat destruct Hin as [<-|Hin]; try destruct Hin;
          cbn [Calculus.step] in Hs; rewrite Hf, Hl in Hs; try discriminate.
        rewrite Hdp in Hs; cbn in Hs; discriminate.
    - (* a step of another fiber *)
      destruct (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' m ℓ fm T Hin Hs Hfm) as (E1 & _).
      destruct (E1 n f (fun E => Hmn (eq_sym E)) Hf) as [Hf'|[Hf' _]].
      2: { left; exact (td_disp γ' n _ Hf' eq_refl). }
      destruct Hcase as [(P & acc & w & Hl & Ht & FD)|[(acc & w & Hl & Ht & FD)|Hrest]].
      + destruct (deps_keep γ γ' m ℓ n f f w T Hin Hs Hf Hf' eq_refl eq_refl Ht FD) as [[Ht' FD']|Htd];
          [|left; exact Htd].
        right; exists f; split; [exact Hf'|]; split; [exact Hdp|]; left; exists P, acc, w; auto.
      + destruct (deps_keep γ γ' m ℓ n f f w T Hin Hs Hf Hf' eq_refl eq_refl Ht FD) as [[Ht' FD']|Htd];
          [|left; exact Htd].
        right; exists f; split; [exact Hf'|]; split; [exact Hdp|]; right; left; exists acc, w; auto.
      + right; exists f; split; [exact Hf'|]; split; [exact Hdp|]; right; right; exact Hrest.
  Qed.

  Lemma locked_nobegin γ n : TInvW γ -> Locked γ n -> step γ (LBegin n) = None.
  Proof.
    intros T [Htd|(f & Hf & _ & H)]; cbn [Calculus.step].
    - destruct (fibers γ n) as [f|]; [|reflexivity].
      rewrite (td_target γ n T Htd); destruct (life f) as [[z|]|P acc w|acc w|acc w z]; reflexivity.
    - rewrite Hf.
      destruct H as [(P & acc & w & Hl & _)|[(acc & w & Hl & _)|[(acc & w & e & Hl)|(e & Hl)]]];
        rewrite Hl; reflexivity.
  Qed.

  Lemma locked_run γ ls γ' n :
    TInvW γ -> Lifecycle ls -> run_labels K_eq_dec Σ prog γ ls = Some γ' -> Locked γ n ->
    ReachOnce.begins n ls = 0.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ T Hl Hr L; [reflexivity|].
    cbn [run_labels] in Hr; destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    destruct (Hl ℓ (or_introl eq_refl)) as (m & Hin).
    assert (E : ReachOnce.begins n (ℓ :: ls) = ReachOnce.begins n ls).
    { destruct ℓ; try reflexivity; cbn [ReachOnce.begins].
      destruct (Nat.eqb_spec n0 n) as [->|]; [|reflexivity].
      rewrite (locked_nobegin γ n T L) in Hs; discriminate. }
    rewrite E; apply (IH γ1).
    - exact (tinvw_step K_eq_dec Σ prog γ γ1 ℓ T Hs).
    - intros ℓ' H'; exact (Hl ℓ' (or_intror H')).
    - exact Hr.
    - exact (locked_step γ γ1 m ℓ n T Hin Hs L).
  Qed.

  Lemma begin_locked γ n γ1 :
    TInvW γ -> RankOK γ n -> step γ (LBegin n) = Some γ1 -> Locked γ1 n.
  Proof.
    intros T R Hs.
    pose proof (tw_wf _ _ _ _ T) as W.
    pose proof Hs as Hs0; cbn [Calculus.step] in Hs.
    destruct (fibers γ n) as [f|] eqn:Hf; [|discriminate].
    destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
    destruct (target γ n) as [w|] eqn:Ht; [|discriminate]; injection Hs as <-.
    assert (Hdp : disposed f = false).
    { unfold Calculus.target in Ht; rewrite Hf in Ht; destruct (disposed f); [discriminate | reflexivity]. }
    assert (FD : HoldDeps γ f).
    { intros k b Hk Hb.
      assert (Hr : resolve γ (cdeps (fcomp f)) = Some w).
      { unfold Calculus.target in Ht; rewrite Hf, Hdp in Ht; exact Ht. }
      destruct (resolve_bound γ _ w k Hr Hk) as (p & Hv).
      destruct (visible_binds γ k p Hv) as (b0 & fo & Hb0 & _ & Hfo & Ha).
      rewrite Hb in Hb0; injection Hb0 as <-.
      destruct (wf_bind _ _ _ _ W k b Hb) as (fo' & Hfo' & _ & Hko & _).
      rewrite Hfo in Hfo'; injection Hfo' as <-.
      apply firm_hold.
      exact (begin_firm γ (rank (fcomp f)) T (R f Hf) (owner b) fo Hfo
               (prov_rank K_eq_dec Σ prog rank Hrank fo f k Hko Hk) Ha). }
    set (f' := mkFiber Σ (fcomp f) (parent Σ f) (disposed f) (Loading Σ (cbody (fcomp f)) [] w)).
    assert (Hf' : fibers (set_life Σ γ n f (Loading Σ (cbody (fcomp f)) [] w)) n = Some f')
      by (rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    destruct (deps_keep γ _ n (LBegin n) n f f' w T ltac:(cbn; tauto) Hs0 Hf Hf' eq_refl eq_refl Ht FD)
      as [[Ht' FD']|Htd]; [|left; exact Htd].
    right; exists f'; split; [exact Hf'|]; split; [exact Hdp|].
    left; exists (cbody (fcomp f)), [], w; split; [reflexivity | split; assumption].
  Qed.

  (** L4 under rank-ordered scheduling, from any state meeting [TInvW]:
      old spawn items in undo lists are allowed. *)
  Theorem reach_L4_rank γ ls γ' n :
    TInvW γ -> Lifecycle ls -> RankRun γ ls ->
    run_labels K_eq_dec Σ prog γ ls = Some γ' -> ReachOnce.begins n ls <= 1.
  Proof.
    intros T Hl RR; revert γ' T Hl.
    induction RR as [γ|γ ℓ γ1 ls Hs Hok RR IH]; intros γ' T Hl Hr; [cbn; lia|].
    cbn [run_labels] in Hr; rewrite Hs in Hr.
    pose proof (tinvw_step K_eq_dec Σ prog γ γ1 ℓ T Hs) as T1.
    assert (Hl' : Lifecycle ls) by (intros ℓ' H'; exact (Hl ℓ' (or_intror H'))).
    destruct ℓ; try (exact (IH γ' T1 Hl' Hr)).
    cbn [ReachOnce.begins]; destruct (Nat.eqb_spec n0 n) as [->|Hne].
    - rewrite (locked_run γ1 ls γ' n T1 Hl' Hr (begin_locked γ n γ1 T (Hok n eq_refl) Hs)); lia.
    - exact (IH γ' T1 Hl' Hr).
  Qed.

  Corollary reach_L4_lowest γ ls γ' n :
    TInvW γ -> LowRun γ ls -> run_labels K_eq_dec Σ prog γ ls = Some γ' ->
    ReachOnce.begins n ls <= 1.
  Proof.
    intros T LR Hr; apply (reach_L4_rank γ ls γ' n T);
      [| exact (lowrun_rankrun γ ls LR) | exact Hr].
    clear -LR; induction LR as [|γ ℓ x γ1 ls Hin _ _ _ IH]; intros ℓ' H; [destruct H|].
    destruct H as [<-|H]; [exists x; exact Hin | exact (IH ℓ' H)].
  Qed.
End ReachRank.
