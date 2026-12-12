(** * Activity of a closed set of components (docs/LOCALITY.md §4.2, C-loc)

    Let [U] be a set of components closed under providers: whatever may
    provide a key a component of [U] declares is in [U] ([Hclosed]), and
    providers rank below their dependents inside [U] ([HrankU]). Nothing
    is assumed of the components outside [U]: they may fail, be stuck
    loading, have unbounded bodies or incomplete provisions, and need
    not be ranked.

    [LocalOK γ] asks only about the fibers of [U]: they are settled,
    none has failed, and each Active one holds a provision item for
    every key its component may provide ([Confluence.PIF]); and [γ] is
    well formed.

    - [active_iff_loc]: in such a state a fiber of [U] is Active exactly
      when every key it declares is provided by an Active fiber, which
      is then in [U] too;
    - [closure_agree] (the activity part of C-loc): two such states with
      the same components of [U] present agree on the activity of every
      fiber of [U], whatever happened outside.

    What this leaves out of C-loc (LOCALITY.md §4.2): the service states
    of the keys [U] provides, which outside fibers can change by
    operations, and deriving [LocalOK] at a quiet state from obligations
    on [U] alone. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence FailAbsent.
Import ListNotations.

Section ClosureLoc.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation target := (target Σ prog).
  Local Notation visible := (@visible K Σ C).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  Variable ub : C -> Prop.
  Hypothesis Hclosed : forall c c' k, ub c -> In k (cdeps c) -> In k (cprovs c') -> ub c'.
  Variable rank : C -> nat.
  Hypothesis HrankU : forall c c' k, ub c -> In k (cdeps c) -> In k (cprovs c') -> rank c' < rank c.

  Record LocalOK (γ : State) : Prop := {
    l_wf : WF K_eq_dec Σ prog γ;
    l_set : forall n f, fibers γ n = Some f -> ub (fcomp f) -> settled_fiber Σ prog γ n f;
    l_nf : forall n f, fibers γ n = Some f -> ub (fcomp f) -> failedb Σ f = false;
    l_pif : forall n f, fibers γ n = Some f -> ub (fcomp f) -> PIF Σ prog f }.

  Lemma active_iff_loc (γ : State) n f :
    LocalOK γ -> fibers γ n = Some f -> ub (fcomp f) ->
    (is_active (life f) = true <->
     forall k, In k (cdeps (fcomp f)) ->
       exists m fm, fibers γ m = Some fm /\ is_active (life fm) = true /\ In k (cprovs (fcomp fm))).
  Proof.
    intros O Hn Hu; pose proof (l_wf _ O) as W.
    pose proof (l_set _ O n f Hn Hu) as Sf; pose proof (l_nf _ O n f Hn Hu) as NF.
    unfold Progress.settled_fiber in Sf; unfold failedb in NF.
    destruct (life f) as [[e|]|P acc w|acc w|acc w z] eqn:Hl; try contradiction; try discriminate.
    - destruct Sf as [Hd Ht].
      split; [discriminate|]; intros Hall; exfalso.
      assert (Hv : forall k, In k (cdeps (fcomp f)) -> exists p, visible γ k = Some p).
      { intros k Hk; destruct (Hall k Hk) as (m & fm & Hm & Ha & Hp).
        pose proof (l_pif _ O m fm Hm (Hclosed _ _ k Hu Hk Hp)) as PI; unfold PIF in PI.
        destruct (life fm) as [z|P' acc' w'|acc' w'|acc' w' z] eqn:Hlm; try discriminate.
        destruct (PI k Hp) as [p Hpp].
        assert (Hin : In (UProv Σ k p) (acc_of (life fm))) by (rewrite Hlm; exact Hpp).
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

  (** C-loc, activity: the same components of [U], the same activity on
      [U], whatever the rest of the system did. *)
  Theorem closure_agree (γ γ' : State) n f n' f' :
    LocalOK γ -> LocalOK γ' ->
    (forall c, ub c ->
       ((exists m fm, fibers γ m = Some fm /\ fcomp fm = c) <->
        (exists m fm, fibers γ' m = Some fm /\ fcomp fm = c))) ->
    fibers γ n = Some f -> fibers γ' n' = Some f' -> fcomp f = fcomp f' -> ub (fcomp f) ->
    is_active (life f) = is_active (life f').
  Proof.
    intros O O' HP.
    assert (G : forall r x g y h, rank (fcomp g) < r -> ub (fcomp g) ->
              fibers γ x = Some g -> fibers γ' y = Some h -> fcomp g = fcomp h ->
              (is_active (life g) = true <-> is_active (life h) = true)).
    { induction r as [|r IH]; intros x g y h Hr Hu Hx Hy Hc; [lia|].
      assert (Hu' : ub (fcomp h)) by (rewrite <- Hc; exact Hu).
      rewrite (active_iff_loc γ x g O Hx Hu), (active_iff_loc γ' y h O' Hy Hu'), <- Hc.
      split; intros Hall k Hk; destruct (Hall k Hk) as (m & fm & Hm & Ha & Hp);
        pose proof (Hclosed _ _ k Hu Hk Hp) as Hum;
        pose proof (HrankU _ _ k Hu Hk Hp) as Hlt.
      - destruct (proj1 (HP _ Hum) (ex_intro _ m (ex_intro _ fm (conj Hm eq_refl))))
          as (m' & fm' & Hm' & Hc').
        exists m', fm'; split; [exact Hm'|split; [|rewrite Hc'; exact Hp]].
        apply (IH m fm m' fm' ltac:(lia) Hum Hm Hm' (eq_sym Hc')); exact Ha.
      - destruct (proj2 (HP _ Hum) (ex_intro _ m (ex_intro _ fm (conj Hm eq_refl))))
          as (m' & fm' & Hm' & Hc').
        exists m', fm'; split; [exact Hm'|split; [|rewrite Hc'; exact Hp]].
        rewrite <- Hc' in Hum, Hlt.
        apply (IH m' fm' m fm ltac:(lia) Hum Hm' Hm Hc'); exact Ha. }
    intros Hn Hn' Hc Hu; apply eq_true_iff_eq.
    exact (G _ n f n' f' (Nat.lt_succ_diag_r _) Hu Hn Hn' Hc).
  Qed.
End ClosureLoc.
