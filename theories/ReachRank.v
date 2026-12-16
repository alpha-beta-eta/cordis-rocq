(** * L4 under rank-ordered scheduling (docs/LOCALITY.md, section 3.2)

    [research/incremental.md], topic D item 2: with several inputs in
    flight, [ReachTwice] shows a fiber may begin twice under some
    schedules. Here the schedule is constrained by rank: a fiber may take
    [L-Begin] only when no fiber of lower rank has any other lifecycle
    step it could take ([RankOK]). When no component body spawns, every
    run of this class, from any state
    meeting [TInv] with no spawn item in any undo list ([NoSpawnInv]; it
    holds wherever no reaction has happened), and whatever inputs are in
    flight, begins each fiber at most once ([reach_L4_rank]). Lowest rank
    first is such a schedule ([reach_L4_lowest]).

    The argument. When [n] begins under [RankOK], every fiber it resolves
    a key to is Active with its target equal to its view, and so are their
    providers, down to the bottom ([begin_firm]): a provider ranks lower
    than its dependent, and an Active fiber whose target differs from its
    view could take [L-Leave]. Call such a fiber firm ([Firm]). A firm
    fiber has no lifecycle step, and no step of another fiber changes its
    record or the bindings it reads ([firm_step]): another present fiber
    never provides the same key ([wf_disjoint]) and, without spawn items,
    no parent can retire it. So [n]'s target stays its view: it cannot
    divert, and it never comes back to [Inactive None] ([Locked]). Without
    spawn, failing does not undo anything [n] reads either, which is
    where [ReachSpawn] breaks the bound. *)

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

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hns : forall c c', ~ SpawnIn Σ c' (cbody c).

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).
  Local Notation NS := (NoSpawnInv Σ).
  Local Notation Lifecycle := (@ReachOnce.Lifecycle C).

  Definition notbegin (ℓ : @Label C) : bool := match ℓ with LBegin _ => false | _ => true end.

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

  Lemma firm_nostep γ x ℓ : Firm γ x -> In ℓ (lifecycle_labels x) -> step γ ℓ = None.
  Proof. intros [x' f acc w Hf Hl Ht _] Hin; exact (settled_active_nostep γ x' f acc w ℓ Hf Hl Ht Hin). Qed.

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

  (** Without spawn items, another fiber's step keeps a record. *)
  Lemma other_keeps γ γ' n ℓ fn x fx :
    TInv γ -> NS γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
    x <> n -> fibers γ x = Some fx -> fibers γ' x = Some fx.
  Proof.
    intros T NSI Hin Hs Hfn Hxn Hx.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn T Hin Hs Hfn) as (E1 & _).
    destruct (E1 x fx Hxn Hx) as [H|[_ Hsp]]; [exact H|].
    exfalso; exact (NSI n fn x Hfn Hsp).
  Qed.

  (** A binding owned by another present fiber keeps its pid and owner. *)
  Lemma other_binding γ γ' n ℓ fn k b :
    TInv γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn ->
    binds γ k = Some b -> owner b <> n ->
    exists b', binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b.
  Proof.
    intros T Hin Hs Hfn Hb Hon.
    pose proof (t_wf _ _ _ _ _ T) as W.
    destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ fn T Hin Hs Hfn) as (_ & _ & _ & _ & E5).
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

  (** ** Firm fibers stay firm *)
  Lemma firm_step γ γ' n ℓ x :
    TInv γ -> NS γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> Firm γ x -> Firm γ' x.
  Proof.
    intros T NSI Hin Hs HF.
    destruct (lstep_present γ γ' n ℓ Hin Hs) as [fn Hfn].
    induction HF as [x f acc w Hf Hl Ht Hd IH].
    assert (Hxn : x <> n).
    { intros ->; rewrite (settled_active_nostep γ n f acc w ℓ Hf Hl Ht Hin) in Hs; discriminate. }
    pose proof (other_keeps γ γ' n ℓ fn x f T NSI Hin Hs Hfn Hxn Hf) as Hf'.
    (* each dependency is bound, by a firm fiber other than [n] *)
    assert (Dep : forall k, In k (cdeps (fcomp f)) ->
              exists b, binds γ k = Some b /\ owner b <> n /\
                exists b', binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b /\
                  fibers γ' (owner b) = fibers γ (owner b)).
    { intros k Hk.
      assert (Hr : resolve γ (cdeps (fcomp f)) = Some w).
      { unfold Calculus.target in Ht; rewrite Hf in Ht; destruct (disposed f); [discriminate | exact Ht]. }
      destruct (resolve_bound γ _ w k Hr Hk) as (p & Hv).
      destruct (visible_binds γ k p Hv) as (b & fo & Hb & _ & Hfo & _).
      assert (Hon : owner b <> n).
      { intros E; pose proof (Hd k b Hk Hb) as Fo; rewrite E in Fo.
        rewrite (firm_nostep γ n ℓ Fo Hin) in Hs; discriminate. }
      exists b; split; [exact Hb|]; split; [exact Hon|].
      destruct (other_binding γ γ' n ℓ fn k b T Hin Hs Hfn Hb Hon) as (b' & Hb' & Hp & Ho).
      exists b'; split; [exact Hb'|]; split; [exact Hp|]; split; [exact Ho|].
      rewrite (other_keeps γ γ' n ℓ fn (owner b) fo T NSI Hin Hs Hfn Hon Hfo); symmetry; exact Hfo. }
    assert (Vis : forall k, In k (cdeps (fcomp f)) -> visible γ' k = visible γ k).
    { intros k Hk; destruct (Dep k Hk) as (b & Hb & _ & b' & Hb' & Hp & Ho & Hfo).
      unfold Calculus.visible; rewrite Hb, Hb', Ho, Hfo, Hp; reflexivity. }
    apply (firm_in γ' x f acc w Hf' Hl).
    - rewrite <- Ht; unfold Calculus.target; rewrite Hf, Hf'.
      destruct (disposed f); [reflexivity|].
      clear -Vis; induction (cdeps (fcomp f)) as [|k ks IHk]; cbn; [reflexivity|].
      rewrite (Vis k (or_introl eq_refl)), IHk; [reflexivity|].
      intros k' Hk'; apply Vis; right; exact Hk'.
    - intros k b' Hk Hb'.
      destruct (Dep k Hk) as (b & Hb & _ & b'' & Hb'' & _ & Ho & _).
      rewrite Hb' in Hb''; injection Hb'' as <-; rewrite Ho.
      exact (IH k b Hk Hb).
  Qed.

  (** ** At a rank-ordered begin, the providers are firm *)
  Definition LowerStuck (γ : State) (r : nat) : Prop :=
    forall m fm ℓ, fibers γ m = Some fm -> rank (fcomp fm) < r ->
      In ℓ (lifecycle_labels m) -> notbegin ℓ = true -> step γ ℓ = None.

  Lemma begin_firm γ r : TInv γ -> LowerStuck γ r ->
    forall o fo, fibers γ o = Some fo -> rank (fcomp fo) < r -> is_active Σ (life fo) = true -> Firm γ o.
  Proof.
    intros T LS.
    pose proof (t_wf _ _ _ _ _ T) as W.
    assert (G : forall N o fo, rank (fcomp fo) < N -> fibers γ o = Some fo -> rank (fcomp fo) < r ->
                  is_active Σ (life fo) = true -> Firm γ o).
    { induction N as [|N IH]; intros o fo HN Ho Hr Ha; [lia|].
      destruct (life fo) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      assert (Ht : target γ o = Some w).
      { pose proof (LS o fo (LLeave o) Ho Hr ltac:(cbn; tauto) eq_refl) as S.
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

  (** ** After its begin, a fiber never begins again *)
  Definition FirmDeps (γ : State) (f : Fiber) : Prop :=
    forall k b, In k (cdeps (fcomp f)) -> binds γ k = Some b -> Firm γ (owner b).

  Definition Locked (γ : State) (n : nat) : Prop :=
    exists f, fibers γ n = Some f /\ disposed f = false /\
      ((exists P acc w, life f = Loading Σ P acc w /\ target γ n = Some w /\ FirmDeps γ f) \/
       (exists acc w, life f = Active Σ acc w /\ target γ n = Some w /\ FirmDeps γ f) \/
       (exists acc w e, life f = Unloading Σ acc w (Some e)) \/
       (exists e, life f = Inactive Σ (Some e))).

  (** A fiber whose dependencies are bound by firm fibers keeps its
      target across a step of another fiber, or of itself. *)
  Lemma deps_keep γ γ' m ℓ fm x f f' w :
    TInv γ -> NS γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' -> fibers γ m = Some fm ->
    fibers γ x = Some f -> fibers γ' x = Some f' -> fcomp f' = fcomp f -> disposed f' = disposed f ->
    target γ x = Some w -> FirmDeps γ f ->
    target γ' x = Some w /\ FirmDeps γ' f'.
  Proof.
    intros T NSI Hin Hs Hfm Hf Hf' Hc Hdp Ht FD.
    assert (Dep : forall k, In k (cdeps (fcomp f)) ->
              exists b, binds γ k = Some b /\ Firm γ (owner b) /\
                exists b', binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b /\
                  fibers γ' (owner b) = fibers γ (owner b)).
    { intros k Hk.
      assert (Hr : resolve γ (cdeps (fcomp f)) = Some w).
      { unfold Calculus.target in Ht; rewrite Hf in Ht; destruct (disposed f); [discriminate | exact Ht]. }
      destruct (resolve_bound γ _ w k Hr Hk) as (p & Hv).
      destruct (visible_binds γ k p Hv) as (b & fo & Hb & _ & Hfo & _).
      pose proof (FD k b Hk Hb) as Fo.
      assert (Hon : owner b <> m).
      { intros E; rewrite E in Fo; rewrite (firm_nostep γ m ℓ Fo Hin) in Hs; discriminate. }
      exists b; split; [exact Hb|]; split; [exact Fo|].
      destruct (other_binding γ γ' m ℓ fm k b T Hin Hs Hfm Hb Hon) as (b' & Hb' & Hp & Ho).
      exists b'; split; [exact Hb'|]; split; [exact Hp|]; split; [exact Ho|].
      rewrite (other_keeps γ γ' m ℓ fm (owner b) fo T NSI Hin Hs Hfm Hon Hfo); symmetry; exact Hfo. }
    split.
    - rewrite <- Ht; unfold Calculus.target; rewrite Hf, Hf', Hdp, Hc.
      destruct (disposed f); [reflexivity|].
      assert (Vis : forall k, In k (cdeps (fcomp f)) -> visible γ' k = visible γ k).
      { intros k Hk; destruct (Dep k Hk) as (b & Hb & _ & b' & Hb' & Hp & Ho & Hfo).
        unfold Calculus.visible; rewrite Hb, Hb', Ho, Hfo, Hp; reflexivity. }
      clear -Vis; induction (cdeps (fcomp f)) as [|k ks IHk]; cbn; [reflexivity|].
      rewrite (Vis k (or_introl eq_refl)), IHk; [reflexivity|].
      intros k' Hk'; apply Vis; right; exact Hk'.
    - intros k b' Hk Hb'; rewrite Hc in Hk.
      destruct (Dep k Hk) as (b & Hb & Fo & b'' & Hb'' & _ & Ho & _).
      rewrite Hb' in Hb''; injection Hb'' as <-; rewrite Ho.
      exact (firm_step γ γ' m ℓ (owner b) T NSI Hin Hs Fo).
  Qed.

  Lemma locked_step γ γ' m ℓ n :
    TInv γ -> NS γ -> In ℓ (lifecycle_labels m) -> step γ ℓ = Some γ' -> Locked γ n -> Locked γ' n.
  Proof.
    intros T NSI Hin Hs (f & Hf & Hdp & Hcase).
    destruct (lstep_present γ γ' m ℓ Hin Hs) as [fm Hfm].
    destruct (Nat.eq_dec m n) as [->|Hmn].
    - (* a step of [n] itself *)
      rewrite Hf in Hfm; injection Hfm as <-.
      pose proof (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' n ℓ f T Hin Hs Hf) as (_ & _ & E3 & E4 & _).
      destruct (fibers γ' n) as [f'|] eqn:Hf'; [|rewrite (E4 eq_refl) in Hdp; discriminate].
      destruct (E3 f' eq_refl) as [Hc Hd'].
      exists f'; split; [exact Hf'|]; split; [rewrite Hd'; exact Hdp|].
      destruct Hcase as [(P & acc & w & Hl & Ht & FD)|[(acc & w & Hl & Ht & FD)|[(acc & w & e & Hl)|(e & Hl)]]].
      + destruct (deps_keep γ γ' n ℓ f n f f' w T NSI Hin Hs Hf Hf Hf' Hc Hd' Ht FD) as [Ht' FD'].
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
      + rewrite (settled_active_nostep γ n f acc w ℓ Hf Hl Ht Hin) in Hs; discriminate.
      + cbn in Hin; repeat destruct Hin as [<-|Hin]; try destruct Hin;
          cbn [Calculus.step] in Hs; rewrite Hf, Hl in Hs; try discriminate.
        * (* L-Undo *)
          destruct acc as [|u acc]; [discriminate|]; unheld Hs.
          destruct (Ordering.undo_step_shape K_eq_dec Σ γ γ' n f u acc w (Some e) Hs) as (γ1 & -> & _).
          rewrite fibers_set_life, Nat.eqb_refl in Hf'; injection Hf' as <-; cbn [Calculus.life].
          right; right; left; exists acc, w, e; reflexivity.
        * (* L-RetireChild: no spawn item *)
          destruct acc as [|[k p t g|k p|m0] acc]; try discriminate.
          exfalso; apply (NSI n f m0 Hf); rewrite Hl; left; reflexivity.
        * (* L-Unloaded *)
          destruct acc; [|discriminate]; injection Hs as <-.
          rewrite fibers_set_life, Nat.eqb_refl in Hf'; injection Hf' as <-; cbn [Calculus.life].
          right; right; right; exists e; reflexivity.
      + cbn in Hin; repeat destruct Hin as [<-|Hin]; try destruct Hin;
          cbn [Calculus.step] in Hs; rewrite Hf, Hl in Hs; try discriminate.
        rewrite Hdp in Hs; cbn in Hs; discriminate.
    - (* a step of another fiber *)
      pose proof (other_keeps γ γ' m ℓ fm n f T NSI Hin Hs Hfm (fun E => Hmn (eq_sym E)) Hf) as Hf'.
      exists f; split; [exact Hf'|]; split; [exact Hdp|].
      destruct Hcase as [(P & acc & w & Hl & Ht & FD)|[(acc & w & Hl & Ht & FD)|Hrest]].
      + destruct (deps_keep γ γ' m ℓ fm n f f w T NSI Hin Hs Hfm Hf Hf' eq_refl eq_refl Ht FD) as [Ht' FD'].
        left; exists P, acc, w; auto.
      + destruct (deps_keep γ γ' m ℓ fm n f f w T NSI Hin Hs Hfm Hf Hf' eq_refl eq_refl Ht FD) as [Ht' FD'].
        right; left; exists acc, w; auto.
      + right; right; exact Hrest.
  Qed.

  Lemma locked_nobegin γ n : Locked γ n -> step γ (LBegin n) = None.
  Proof.
    intros (f & Hf & _ & H); cbn [Calculus.step]; rewrite Hf.
    destruct H as [(P & acc & w & Hl & _)|[(acc & w & Hl & _)|[(acc & w & e & Hl)|(e & Hl)]]];
      rewrite Hl; reflexivity.
  Qed.

  Lemma lifecycle_not_react (ℓ : @Label C) m : In ℓ (@lifecycle_labels C m) -> forall n i, ℓ <> OReact n i.
  Proof. intros Hin n i ->; cbn in Hin; intuition discriminate. Qed.

  Lemma locked_run γ ls γ' n :
    TInv γ -> NS γ -> Lifecycle ls -> run_labels K_eq_dec Σ prog γ ls = Some γ' -> Locked γ n ->
    ReachOnce.begins n ls = 0.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ T NSI Hl Hr L; [reflexivity|].
    cbn [run_labels] in Hr; destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    destruct (Hl ℓ (or_introl eq_refl)) as (m & Hin).
    assert (E : ReachOnce.begins n (ℓ :: ls) = ReachOnce.begins n ls).
    { destruct ℓ; try reflexivity; cbn [ReachOnce.begins].
      destruct (Nat.eqb_spec n0 n) as [->|]; [|reflexivity].
      rewrite (locked_nobegin γ n L) in Hs; discriminate. }
    rewrite E; apply (IH γ1).
    - exact (tinv_step K_eq_dec Σ prog Kb HK γ γ1 ℓ T Hs).
    - exact (ns_step K_eq_dec Σ prog Kb Hns γ γ1 ℓ (lifecycle_not_react ℓ m Hin) T NSI Hs).
    - intros ℓ' H'; exact (Hl ℓ' (or_intror H')).
    - exact Hr.
    - exact (locked_step γ γ1 m ℓ n T NSI Hin Hs L).
  Qed.

  (** ** Rank-ordered runs *)
  Definition RankOK (γ : State) (n : nat) : Prop :=
    forall f, fibers γ n = Some f -> LowerStuck γ (rank (fcomp f)).

  Lemma begin_locked γ n γ1 :
    TInv γ -> NS γ -> RankOK γ n -> step γ (LBegin n) = Some γ1 -> Locked γ1 n.
  Proof.
    intros T NSI R Hs.
    pose proof (t_wf _ _ _ _ _ T) as W.
    pose proof Hs as Hs0; cbn [Calculus.step] in Hs.
    destruct (fibers γ n) as [f|] eqn:Hf; [|discriminate].
    destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
    destruct (target γ n) as [w|] eqn:Ht; [|discriminate]; injection Hs as <-.
    assert (Hdp : disposed f = false).
    { unfold Calculus.target in Ht; rewrite Hf in Ht; destruct (disposed f); [discriminate | reflexivity]. }
    assert (FD : FirmDeps γ f).
    { intros k b Hk Hb.
      assert (Hr : resolve γ (cdeps (fcomp f)) = Some w).
      { unfold Calculus.target in Ht; rewrite Hf, Hdp in Ht; exact Ht. }
      destruct (resolve_bound γ _ w k Hr Hk) as (p & Hv).
      destruct (visible_binds γ k p Hv) as (b0 & fo & Hb0 & _ & Hfo & Ha).
      rewrite Hb in Hb0; injection Hb0 as <-.
      destruct (wf_bind _ _ _ _ W k b Hb) as (fo' & Hfo' & _ & Hko & _).
      rewrite Hfo in Hfo'; injection Hfo' as <-.
      exact (begin_firm γ (rank (fcomp f)) T (R f Hf) (owner b) fo Hfo
               (prov_rank K_eq_dec Σ prog rank Hrank fo f k Hko Hk) Ha). }
    set (f' := mkFiber Σ (fcomp f) (parent Σ f) (disposed f) (Loading Σ (cbody (fcomp f)) [] w)).
    assert (Hf' : fibers (set_life Σ γ n f (Loading Σ (cbody (fcomp f)) [] w)) n = Some f')
      by (rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
    destruct (deps_keep γ _ n (LBegin n) f n f f' w T NSI ltac:(cbn; tauto) Hs0 Hf Hf Hf'
                eq_refl eq_refl Ht FD) as [Ht' FD'].
    exists f'; split; [exact Hf'|]; split; [exact Hdp|].
    left; exists (cbody (fcomp f)), [], w; split; [reflexivity | split; assumption].
  Qed.

  (** Every [L-Begin] happens when no fiber of lower rank has another
      lifecycle step. *)
  Inductive RankRun : State -> list (@Label C) -> Prop :=
  | rr_nil γ : RankRun γ []
  | rr_cons γ ℓ γ1 ls :
      step γ ℓ = Some γ1 -> (forall n, ℓ = LBegin n -> RankOK γ n) -> RankRun γ1 ls ->
      RankRun γ (ℓ :: ls).

  (** L4 under rank-ordered scheduling, from any state with no spawn
      item, whatever inputs are in flight. *)
  Theorem reach_L4_rank γ ls γ' n :
    TInv γ -> NS γ -> Lifecycle ls -> RankRun γ ls ->
    run_labels K_eq_dec Σ prog γ ls = Some γ' -> ReachOnce.begins n ls <= 1.
  Proof.
    intros T NSI Hl RR; revert γ' T NSI Hl.
    induction RR as [γ|γ ℓ γ1 ls Hs Hok RR IH]; intros γ' T NSI Hl Hr; [cbn; lia|].
    cbn [run_labels] in Hr; rewrite Hs in Hr.
    destruct (Hl ℓ (or_introl eq_refl)) as (m & Hin).
    pose proof (tinv_step K_eq_dec Σ prog Kb HK γ γ1 ℓ T Hs) as T1.
    pose proof (ns_step K_eq_dec Σ prog Kb Hns γ γ1 ℓ (lifecycle_not_react ℓ m Hin) T NSI Hs) as N1.
    assert (Hl' : Lifecycle ls) by (intros ℓ' H'; exact (Hl ℓ' (or_intror H'))).
    destruct ℓ; try (exact (IH γ' T1 N1 Hl' Hr)).
    cbn [ReachOnce.begins]; destruct (Nat.eqb_spec n0 n) as [->|Hne].
    - rewrite (locked_run γ1 ls γ' n T1 N1 Hl' Hr (begin_locked γ n γ1 T NSI (Hok n eq_refl) Hs)); lia.
    - exact (IH γ' T1 N1 Hl' Hr).
  Qed.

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
    intros n -> f Hf m fm ℓ' Hm Hr Hin' _.
    assert (x = n) by (cbn in Hin; intuition congruence); subst x.
    exact (Hlow f m fm ℓ' Hf Hm Hr Hin').
  Qed.

  Corollary reach_L4_lowest γ ls γ' n :
    TInv γ -> NS γ -> LowRun γ ls -> run_labels K_eq_dec Σ prog γ ls = Some γ' ->
    ReachOnce.begins n ls <= 1.
  Proof.
    intros T NSI LR Hr; apply (reach_L4_rank γ ls γ' n T NSI); [| exact (lowrun_rankrun γ ls LR) | exact Hr].
    clear -LR; induction LR as [|γ ℓ x γ1 ls Hin _ _ _ IH]; intros ℓ' H; [destruct H|].
    destruct H as [<-|H]; [exists x; exact Hin | exact (IH ℓ' H)].
  Qed.

  (** Where no reaction has happened, there is no spawn item. *)
  Lemma ns_reachable ls γ :
    run_labels K_eq_dec Σ prog (@init K Σ C) ls = Some γ -> (forall ℓ n i, In ℓ ls -> ℓ <> OReact n i) ->
    TInv γ /\ NS γ.
  Proof.
    assert (G : forall ls γ0 γ, TInv γ0 -> NS γ0 -> run_labels K_eq_dec Σ prog γ0 ls = Some γ ->
                  (forall ℓ n i, In ℓ ls -> ℓ <> OReact n i) -> TInv γ /\ NS γ).
    { induction ls0 as [|ℓ ls0 IH]; intros γ0 γ1 T NSI Hr Hn; cbn in Hr; [injection Hr as <-; auto|].
      destruct (step γ0 ℓ) as [γa|] eqn:Hs; [|discriminate].
      apply (IH γa γ1); [exact (tinv_step K_eq_dec Σ prog Kb HK γ0 γa ℓ T Hs)
                        | exact (ns_step K_eq_dec Σ prog Kb Hns γ0 γa ℓ (fun n i => Hn ℓ n i (or_introl eq_refl)) T NSI Hs)
                        | exact Hr | intros ℓ' n i H; exact (Hn ℓ' n i (or_intror H))]. }
    intros Hr Hn; apply (G ls (@init K Σ C) γ); [exact (tinv_init K_eq_dec Σ prog Kb) | | exact Hr | exact Hn].
    intros x fx m H; cbn in H; discriminate.
  Qed.
End ReachRank.
