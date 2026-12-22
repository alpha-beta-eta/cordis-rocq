(** * Activity of a closed set of components (docs/properties/LOCALITY.md §4.2, C-loc)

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

    - [closure_agree_run]: on reachable states the provision part of
      [LocalOK] follows from [TotalProv] on [U] ([provide_on_step]), so
      only [U] settled and unfailed is left to ask.

    The service states of the keys [U] provides, which outside fibers can
    change by operations, are [ClosureProj.v]'s. *)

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
  (** ** Bindings of the keys of [U] *)

  (** A key of [U]: every component that may provide it is in [U]. *)
  Definition UKey (k : K) : Prop := forall c, In k (cprovs c) -> ub c.

  Lemma bind_owner (γ : State) k b :
    LocalOK γ -> UKey k -> binds Σ γ k = Some b ->
    exists fo, fibers γ (owner Σ b) = Some fo /\ is_active (life fo) = true /\
               In k (cprovs (fcomp fo)) /\ ub (fcomp fo).
  Proof.
    intros O Hk Hb.
    destruct (wf_bind _ _ _ _ (l_wf _ O) k b Hb) as (fo & Hfo & Hi & Hko & _).
    pose proof (kmem_In K_eq_dec k _ Hko) as Hp.
    pose proof (Hk _ Hp) as Hu.
    pose proof (l_set _ O _ fo Hfo Hu) as Sf; pose proof (l_nf _ O _ fo Hfo Hu) as NF.
    unfold Progress.settled_fiber in Sf; unfold failedb in NF.
    exists fo; split; [exact Hfo|split; [|split; [exact Hp|exact Hu]]].
    destruct (life fo) as [[e|]|P acc w|acc w|acc w z]; cbn in Hi |- *;
      try discriminate; try contradiction; reflexivity.
  Qed.

  Lemma active_bind (γ : State) m fm k :
    LocalOK γ -> fibers γ m = Some fm -> ub (fcomp fm) -> is_active (life fm) = true ->
    In k (cprovs (fcomp fm)) -> exists b, binds Σ γ k = Some b /\ owner Σ b = m.
  Proof.
    intros O Hm Hu Ha Hk.
    pose proof (l_pif _ O m fm Hm Hu) as PI; unfold PIF in PI.
    destruct (life fm) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
    destruct (PI k Hk) as [p Hp].
    assert (Hin : In (UProv Σ k p) (acc_of (life fm))) by (rewrite Hl; exact Hp).
    destruct (wf_uprov _ _ _ _ (l_wf _ O) m fm k p Hm Hin) as (b & Hb & _ & Ho); eauto.
  Qed.

  (** C-loc, bindings: a key of [U] is bound in one state iff it is in
      the other, and its owners are fibers of the same component. *)
  Theorem closure_binds (γ γ' : State) k b :
    LocalOK γ -> LocalOK γ' ->
    (forall c, ub c ->
       ((exists m fm, fibers γ m = Some fm /\ fcomp fm = c) <->
        (exists m fm, fibers γ' m = Some fm /\ fcomp fm = c))) ->
    UKey k -> binds Σ γ k = Some b ->
    exists b' fo fo', binds Σ γ' k = Some b' /\ fibers γ (owner Σ b) = Some fo /\
      fibers γ' (owner Σ b') = Some fo' /\ fcomp fo = fcomp fo'.
  Proof.
    intros O O' HP Hk Hb.
    destruct (bind_owner γ k b O Hk Hb) as (fo & Hfo & Ha & Hp & Hu).
    destruct (proj1 (HP _ Hu) (ex_intro _ _ (ex_intro _ fo (conj Hfo eq_refl)))) as (m' & fm' & Hm' & Hc').
    assert (Ha' : is_active (life fm') = true).
    { rewrite <- (closure_agree γ γ' _ fo m' fm' O O' HP Hfo Hm' (eq_sym Hc') Hu); exact Ha. }
    rewrite <- Hc' in Hp, Hu.
    destruct (active_bind γ' m' fm' k O' Hm' Hu Ha' Hp) as (b' & Hb' & Ho').
    exists b', fo, fm'; split; [exact Hb'|split; [exact Hfo|split; [rewrite Ho'; exact Hm'|exact (eq_sym Hc')]]].
  Qed.

  Corollary closure_unbound (γ γ' : State) k :
    LocalOK γ -> LocalOK γ' ->
    (forall c, ub c ->
       ((exists m fm, fibers γ m = Some fm /\ fcomp fm = c) <->
        (exists m fm, fibers γ' m = Some fm /\ fcomp fm = c))) ->
    UKey k -> (binds Σ γ k = None <-> binds Σ γ' k = None).
  Proof.
    intros O O' HP Hk; split; intros H.
    - destruct (binds Σ γ' k) as [b'|] eqn:Hb'; [exfalso|reflexivity].
      assert (HP' : forall c, ub c ->
                ((exists m fm, fibers γ' m = Some fm /\ fcomp fm = c) <->
                 (exists m fm, fibers γ m = Some fm /\ fcomp fm = c)))
        by (intros c Hc; symmetry; exact (HP c Hc)).
      destruct (closure_binds γ' γ k b' O' O HP' Hk Hb') as (b & _ & _ & Hb & _); congruence.
    - destruct (binds Σ γ k) as [b|] eqn:Hb; [exfalso|reflexivity].
      destruct (closure_binds γ γ' k b O O' HP Hk Hb) as (b' & _ & _ & Hb' & _); congruence.
  Qed.
End ClosureLoc.

(** ** [PIF] on [U] from [TotalProv] on [U]

    The provision part of [LocalOK] is not an assumption on the state:
    in every reachable state, each fiber of [U] satisfies [PIF] as soon
    as the components of [U] satisfy [TotalProv]. [PIF] reads only the
    fiber's own record, which only its own steps change; [TotalProv] is
    used where a fiber begins loading. Nothing is asked of the fibers
    outside [U]. *)
Section PIFLoc.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation PIF := (PIF Σ prog).

  Variable ub : C -> Prop.
  Hypothesis TotalU : forall c k, ub c -> In k (provs Σ (prog c)) -> AllDoneProv Σ k (body Σ (prog c)).

  Definition ProvideOn (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> ub (fcomp f) -> PIF f.

  Lemma pi_relife_on (γ γ1 : State) n f (l : Life) :
    ProvideOn γ ->
    (forall m fm, fibers γ1 m = Some fm ->
       fibers γ m = Some fm \/ exists z, life fm = Inactive Σ z) ->
    (ub (fcomp f) -> PIF (mkFiber Σ (fcomp f) (parent f) (disposed f) l)) ->
    ProvideOn (set_life Σ γ1 n f l).
  Proof.
    intros PI Hlk Hl m fm H Hu; apply fibers_set_life_inv in H as [[-> ->]|[_ H]]; [exact (Hl Hu)|].
    destruct (Hlk m fm H) as [H0|[z Hz]]; [exact (PI m fm H0 Hu) | unfold Confluence.PIF; rewrite Hz; exact Logic.I].
  Qed.

  Theorem provide_on_step (γ γ' : State) ℓ : ProvideOn γ -> step γ ℓ = Some γ' -> ProvideOn γ'.
  Proof.
    intros PI H.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x]; cbn [Calculus.step] in H.
    - destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      intros m fm; cbn; unfold fupd; destruct (Nat.eqb_spec m (next Σ γ));
        [intros [= <-] _; exact Logic.I | apply PI].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      intros m fm Hm Hu; apply fibers_set_fiber_inv in Hm as [[-> ->]|[_ Hm]].
      + apply (pi_same_life Σ prog f); [reflexivity | reflexivity | exact (PI _ f Hx Hu)].
      + exact (PI m fm Hm Hu).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      apply (pi_relife_on γ γ); [exact PI | intros; left; assumption | intros _; exact Logic.I].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-.
      apply (pi_relife_on γ γ); [exact PI | intros; left; assumption |].
      intros Hu k Hk; right; exact (TotalU _ k Hu Hk).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w); [|discriminate]; injection H as <-.
      pose proof (fun Hu => PI x f Hx Hu) as Pf; unfold Confluence.PIF in Pf; rewrite Hl in Pf.
      assert (Same : forall γ1 (l : Life), fibers γ1 = fibers γ ->
                (ub (fcomp f) -> PIF (mkFiber Σ (fcomp f) (parent f) (disposed f) l)) ->
                ProvideOn (set_life Σ γ1 x f l)).
      { intros γ1 l E Hl'; apply (pi_relife_on γ γ1); [exact PI | intros m fm; rewrite E; left; auto | exact Hl']. }
      destruct P as [| |k a κ|k s P'|c P'].
      + cbn [load_step]; apply Same; [reflexivity|]; intros Hu; unfold Confluence.PIF; cbn.
        intros k Hk; destruct (Pf Hu k Hk) as [Hp|Ha]; [exact Hp | inversion Ha].
      + cbn [load_step]; apply Same; [reflexivity | intros _; exact Logic.I].
      + rewrite (load_step_op K_eq_dec Σ prog γ x f k a κ acc w).
        destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|]; [|apply Same; [reflexivity | intros _; exact Logic.I]].
        destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|]; [|apply Same; [reflexivity | intros _; exact Logic.I]].
        apply Same; [reflexivity|]; intros Hu; unfold Confluence.PIF; cbn.
        intros k0 Hk0; destruct (Pf Hu k0 Hk0) as [(p & Hp)|Ha].
        * left; exists p; right; exact Hp.
        * right; inversion Ha; auto.
      + cbn [load_step].
        destruct (kmem K_eq_dec k (provs Σ (prog (fcomp f)))); [|apply Same; [reflexivity | intros _; exact Logic.I]].
        destruct (binds Σ γ k); [apply Same; [reflexivity | intros _; exact Logic.I]|].
        apply Same; [reflexivity|]; intros Hu; unfold Confluence.PIF; cbn.
        intros k0 Hk0; destruct (Pf Hu k0 Hk0) as [(p & Hp)|Ha].
        * left; exists p; right; exact Hp.
        * inversion Ha; subst.
          -- left; exists (next Σ γ); left; reflexivity.
          -- right; assumption.
      + cbn [load_step].
        destruct (conflict K_eq_dec Σ prog γ c); [apply Same; [reflexivity | intros _; exact Logic.I]|].
        apply (pi_relife_on γ); [exact PI | |].
        * intros m fm; cbn; unfold fupd.
          destruct (Nat.eqb_spec m (next Σ γ)) as [->|_];
            [intros [= <-]; right; eexists; reflexivity | intros Hm; left; exact Hm].
        * intros Hu; unfold Confluence.PIF; cbn; intros k0 Hk0; destruct (Pf Hu k0 Hk0) as [(p & Hp)|Ha].
          -- left; exists p; right; exact Hp.
          -- right; inversion Ha; auto.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply (pi_relife_on γ γ); [exact PI | intros; left; assumption | intros _; exact Logic.I].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-.
      apply (pi_relife_on γ γ); [exact PI | intros; left; assumption | intros _; exact Logic.I].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z]; try discriminate.
      unheld H.
      destruct (undo_step_shape K_eq_dec Σ γ γ' x f u acc w z H) as (γ1 & -> & E).
      apply (pi_relife_on γ γ1); [exact PI | intros m fm; rewrite E; left; auto | intros _; exact Logic.I].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      unheld H; destruct (disposed g); [discriminate|]; injection H as <-.
      intros m fm Hm Hu; apply fibers_set_fiber_inv in Hm as [[-> ->]|[_ Hm]].
      + apply (pi_same_life Σ prog g); [reflexivity | reflexivity | exact (PI _ g Hg Hu)].
      + exact (PI m fm Hm Hu).
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z]; try discriminate; injection H as <-.
      apply (pi_relife_on γ γ); [exact PI | intros; left; assumption | intros _; exact Logic.I].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z| | |]; try discriminate.
      destruct (disposed f && negb (has_child Σ γ x)); [|discriminate]; injection H as <-.
      intros m fm; cbn; unfold fupd; destruct (Nat.eqb_spec m x); [discriminate | apply PI].
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|]; [|discriminate].
      destruct (disposed f || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      pose proof (fun Hu => PI x f Hx Hu) as Pf; unfold Confluence.PIF in Pf; rewrite Hl in Pf.
      apply (pi_relife_on γ); [exact PI | |].
      + intros m fm; cbn; unfold fupd; destruct (Nat.eqb_spec m (next Σ γ)) as [->|_];
          [intros [= <-]; right; eexists; reflexivity | intros Hm; left; exact Hm].
      + intros Hu; unfold Confluence.PIF; cbn; intros k Hk; destruct (Pf Hu k Hk) as [p Hp]; exists p; right; exact Hp.
    - destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (disposed f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|]; try discriminate; injection H as <-;
      (apply (pi_relife_on γ γ); [exact PI | intros; left; assumption | intros _; exact Logic.I]).
  Qed.

  Lemma provide_on_run (γ γ' : State) ls :
    ProvideOn γ -> run_labels K_eq_dec Σ prog γ ls = Some γ' -> ProvideOn γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ PI H.
    - injection H as <-; exact PI.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 (provide_on_step γ γ1 ℓ PI Hs) H).
  Qed.

  Lemma provide_on_init : ProvideOn (@init K Σ C).
  Proof. intros n f H; discriminate. Qed.
End PIFLoc.

(** ** [closure_agree] on reachable states

    With [TotalProv] on [U], [LocalOK] at a reachable state reduces to
    the fibers of [U] being settled and unfailed. *)
Section ClosureRun.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).

  Variable ub : C -> Prop.
  Hypothesis Hclosed : forall c c' k, ub c -> In k (deps Σ (prog c)) -> In k (provs Σ (prog c')) -> ub c'.
  Variable rank : C -> nat.
  Hypothesis HrankU : forall c c' k, ub c -> In k (deps Σ (prog c)) -> In k (provs Σ (prog c')) -> rank c' < rank c.
  Hypothesis TotalU : forall c k, ub c -> In k (provs Σ (prog c)) -> AllDoneProv Σ k (body Σ (prog c)).

  (** The fibers of [U] are settled and none has failed. *)
  Definition URest (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> ub (fcomp f) -> settled_fiber Σ prog γ n f /\ failedb Σ f = false.

  Lemma wf_run (γ γ' : State) ls :
    WF K_eq_dec Σ prog γ -> run_labels K_eq_dec Σ prog γ ls = Some γ' -> WF K_eq_dec Σ prog γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; cbn; intros γ W H.
    - injection H as <-; exact W.
    - destruct (step K_eq_dec Σ prog γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      exact (IH γ1 (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs) H).
  Qed.

  Lemma localok_run ls (γ : State) :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> URest γ -> LocalOK K_eq_dec Σ prog ub γ.
  Proof.
    intros H R; constructor.
    - exact (wf_run _ _ ls (wf_init K_eq_dec Σ prog) H).
    - intros n f Hn Hu; exact (proj1 (R n f Hn Hu)).
    - intros n f Hn Hu; exact (proj2 (R n f Hn Hu)).
    - exact (provide_on_run K_eq_dec Σ prog ub TotalU _ _ ls (provide_on_init Σ prog ub) H).
  Qed.

  (** C-loc, activity, on reachable states: obligations on [U] only
      ([TotalProv] and a rank), and [U] settled and unfailed at both
      ends. *)
  Theorem closure_agree_run ls ls' (γ γ' : State) n f n' f' :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ ->
    run_labels K_eq_dec Σ prog (@init K Σ C) ls' = Some γ' ->
    URest γ -> URest γ' ->
    (forall c, ub c ->
       ((exists m fm, fibers γ m = Some fm /\ fcomp fm = c) <->
        (exists m fm, fibers γ' m = Some fm /\ fcomp fm = c))) ->
    fibers γ n = Some f -> fibers γ' n' = Some f' -> fcomp f = fcomp f' -> ub (fcomp f) ->
    is_active Σ (life f) = is_active Σ (life f').
  Proof.
    intros H H' R R'.
    exact (closure_agree K_eq_dec Σ prog ub Hclosed rank HrankU γ γ' n f n' f'
             (localok_run ls γ H R) (localok_run ls' γ' H' R')).
  Qed.
End ClosureRun.
