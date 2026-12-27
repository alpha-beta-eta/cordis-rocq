(** * Local rewind terminates (Ext/Rewind.v, continued)

    [Rewind.rewind_settles] says that from every state some extended run
    gets every fiber back to [PRun]. This file proves the strong form,
    for extended runs without orchestration ([EStep false]) in which only
    fibers that provide nothing rewind ([LeafStep]: an extended step after
    which every fiber not in [PRun] provides nothing; [PhL]: [PhI] with
    that):

    - [rewind_terminates]: [ERel] is well founded, i.e. every sequence of
      extended steps, each taken from a state with [TN] and [PhI]
      ([TN] is [TInvW] (no load bound) and [LeafNS]: no spawn item in
      the accumulator of a fiber that provides nothing; no [ProvideInv] is
      needed), stops; [rewind_no_infinite]: there is no
      infinite extended run from a [TN] state with [PhI].
    - [rewind_stuck]: a well-formed state with [PhI] from which no extended
      step is possible has every fiber in [PRun] and is [quiet] for the
      core rules. It needs only [WF] and the table hypothesis [Hprovs]
      (no rank, no [NoSpawn]), so it holds also at states reached by runs
      with orchestration ([Rewind.ext_wf_run]). A fiber that is rewinding or giving up can always undo an item
      or end its unload (it provides nothing, so [held] never blocks); a
      waiting one can always give up ([ORestart], or [LDivert] once
      disposed).
    - [rewind_converges]: both, from every state an extended run reaches
      from a [TN] start in [PRun]. [rewind_converges_orch]: both, from
      every state reached from [init] by a run that also takes
      orchestration steps other than reactions of leaves ([NRRun]): once
      that orchestration stops, the rewinds terminate.

    So every maximal extended run is finite and ends with every fiber back
    in [PRun] in a quiet state: the TLA properties [RSettled] /
    [RConverges] without orchestration. No fairness assumption is needed.
    In TLA weak fairness only rules out a run that stops at a state where
    a step is still enabled; here a maximal run does not stop there, and
    no run is infinite at all.

    Why no fairness is needed: a fiber that rewinds here is a root that
    provides nothing, so nothing depends on it. Its steps change no other
    fiber's record and no binding's pid or owner, hence no other fiber's
    target ([LFrame], [lframe_target]). The measure is lexicographic and
    well founded, built as in [TermWF]; it needs no bound on the bodies:
    - [PhiA]: the vector of [TermWF.PhiW], over the fibers that provide
      something (non-leaves), rank by rank. A core step of a non-leaf
      lowers it as in [TermWF.phiW_drop] ([nonleaf_drop]).
    - [Bs]: the list of the [nuE] of the leaves, in name order, ordered by
      [ListDec]. A step of a leaf keeps [PhiA] and replaces the leaf's
      entry by a smaller one or deletes it ([leaf_measure]); a step of a
      non-leaf may change [Bs] arbitrarily (it can change leaves'
      targets).
    [nuE] is a triple (class, D, m), ordered lexicographically ([ltE]),
    with [D] the number of declared keys of the fiber's current component
    and [m] a [TermWF.M]:
    - [PRun], with the target differing from the view in a load or an
      active fiber ([atv], the only time [es_rewind] is enabled):
      [(3, 0, muW)];
    - [PRew]: [(2, 0, (0, PDone, |acc|))];
    - [PWait]: [(1, D, (1, PDone, 0))];
    - [PGive]: [(1, D, (0, PDone, |acc|))];
    - [PRun] otherwise: [(0, 0, muW)].
    A core step of a running leaf lowers [muW] and never turns [atv] on
    ([atv_own]); [es_deeper] lowers [D] ([Rewind.deeper_progress]), so the
    cycle [PWait -> PGive -> PWait] is paid for by [D]; [es_resume] lands
    in [PRun] with the target equal to the view, class 0; a new rewind
    needs a new change of the target, which only a non-leaf step can
    bring, and that lowers [PhiA] ([ext_drop]). The numeric measure this
    file had before needed [Kb] to bound what a waiting fiber can still
    do in one round; the classes order the phases without it.

    Hypotheses: a rank with a bound, as in [TermWF] (no [HK]), the
    table hypotheses [Hdeps], [Hprovs], [Hbody] ([Hbody] keeps [TInvW]
    across the swaps), and [NoSpawnLeaf]: the program of a leaf (a
    component that provides nothing) does not spawn. Non-leaves may spawn.
    A leaf's step then creates no fiber and touches no other fiber
    ([LFrame], from [LeafNS]); it keeps its own [disposed] flag and is
    removed only once disposed, so no [childflag] moves ([cf_frame]) and
    every other fiber's [muW] stays ([muW_frame]). A
    fiber spawned by a non-leaf has a rank above its parent's ([Above]
    through [Spawns]), so it does not count at the ranks [nonleaf_drop]
    compares. No [Total] is needed. No axioms.

    Not covered: runs with reactions of leaves (a reaction puts a spawn
    item into the leaf's accumulator, which breaks [LeafNS]); an
    orchestration that never stops (inserts, disposals and restarts can
    go on for ever); rewinds of fibers that provide keys, which
    [Rewind.EStep] allows since 2026-12-27: their undos withdraw bindings
    and change their dependents' targets, which the measure does not pay
    for ([Rewind.rewind_settles] still gives a settling run for them). *)

From Stdlib Require Import List PeanoNat Bool Lia Wf_nat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination TermWF Confluence.
From Cordis Require Import Ext.Rewind.
Import ListNotations.

Section RewindTerm.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation View := (@View K).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation target_is := (target_is K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).

  Variable drop : C -> list K -> C.
  Hypothesis Hdeps : forall c ks, cdeps (drop c ks) = kdrop K_eq_dec ks (cdeps c).
  Hypothesis Hprovs : forall c ks, cprovs (drop c ks) = cprovs c.
  Hypothesis Hbody : forall c ks, cbody (drop c ks) = cbody c.
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Variable Rb : nat.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis NoSpawnLeaf : forall c c', cprovs c = [] -> ~ SpawnIn Σ c' (cbody c).

  Local Notation EStep0 := (EStep K_eq_dec Σ prog drop false).

  (** Termination is proved for rewinds of leaves. [Rewind.EStep] also lets
      a fiber that provides keys rewind; its undos withdraw bindings that
      other fibers' targets read, and the measure below does not pay for
      that. [Leaf]: every fiber not in [PRun] provides nothing. [LeafStep]:
      an extended step that ends in such a state; [PhL]: [Rewind.PhI] with
      [Leaf]. *)
  Definition Leaf (γ : State) (ph : @Ph K C) : Prop :=
    forall m f, fibers γ m = Some f -> ph m <> PRun -> cprovs (fcomp f) = [].
  Definition LeafStep (γ : State) (ph : @Ph K C) (γ' : State) (ph' : @Ph K C) : Prop :=
    EStep0 γ ph γ' ph' /\ Leaf γ' ph'.
  Inductive LeafRun : State -> @Ph K C -> State -> @Ph K C -> Prop :=
  | le_nil γ ph : LeafRun γ ph γ ph
  | le_cons γ ph γ1 ph1 γ2 ph2 : LeafStep γ ph γ1 ph1 -> LeafRun γ1 ph1 γ2 ph2 -> LeafRun γ ph γ2 ph2.
  Record PhL (γ : State) (ph : @Ph K C) : Prop := { pl_i : Rewind.PhI Σ prog drop γ ph; pl_leaf : Leaf γ ph }.

  Lemma phl_init (γ : State) : PhL γ (fun _ => PRun).
  Proof. split; [exact (phi_init Σ prog drop γ) | intros m f _ H; exfalso; exact (H eq_refl)]. Qed.

  Lemma leaf_upd (γ γ' : State) ph ph' m : Leaf γ ph ->
    (forall x, x <> m -> fibers γ' x = fibers γ x /\ ph' x = ph x) ->
    (forall f', fibers γ' m = Some f' -> ph' m <> PRun -> cprovs (fcomp f') = []) -> Leaf γ' ph'.
  Proof.
    intros L E Hm x fx Hx Hph; destruct (Nat.eq_dec x m) as [->|Hne]; [exact (Hm fx Hx Hph)|].
    destruct (E x Hne) as [E1 E2]; rewrite E1 in Hx; rewrite E2 in Hph; exact (L x fx Hx Hph).
  Qed.

  Local Notation PhI := PhL.
  Local Notation EStep := LeafStep.

  (** What termination keeps along a run: [TInv] with the load bound and
      no spawn item in the accumulator of a leaf ([LeafNS]). Non-leaves
      may hold spawn items. No [ProvideInv], so no [Total] is needed. *)
  Definition LeafNS (γ : State) : Prop :=
    forall n f m, fibers γ n = Some f -> cprovs (fcomp f) = [] -> ~ In (USpawn Σ m) (acc_of (life f)).

  Record TN (γ : State) : Prop := { tn_t : TInvW K_eq_dec Σ prog γ; tn_ns : LeafNS γ }.

  Lemma cinv_tn γ : Confluence.CInv K_eq_dec Σ prog γ -> TN γ.
  Proof. intros [T _ NS]; split; [assumption|]; intros n f m Hn _; exact (NS n f m Hn). Qed.

  Lemma rcinv_tn Kb γ : RCInv K_eq_dec Σ prog Kb γ -> TN γ.
  Proof. intros R; exact (cinv_tn γ (rc_cinv K_eq_dec Σ prog Kb γ R)). Qed.

  Lemma ln_relife (γ γ1 : State) n (f : Fiber) (l : Life) : LeafNS γ ->
    (forall m fm, fibers γ1 m = Some fm -> fibers γ m = Some fm \/ exists z, life fm = Inactive Σ z) ->
    (cprovs (fcomp f) = [] -> forall m, ~ In (USpawn Σ m) (acc_of l)) ->
    LeafNS (set_life Σ γ1 n f l).
  Proof.
    intros LN Hlk Hl x fx m H Hp; apply fibers_set_life_inv in H as [[-> ->]|[_ H]]; [exact (Hl Hp m)|].
    destruct (Hlk x fx H) as [H0|[z Hz]]; [exact (LN x fx m H0 Hp) | rewrite Hz; intros []].
  Qed.

  Lemma ln_set_fiber (γ : State) n (g : Fiber) : LeafNS γ -> (forall m, ~ In (USpawn Σ m) (acc_of (life g))) ->
    LeafNS (set_fiber Σ γ n g).
  Proof.
    intros LN Hg x fx m H Hp; apply fibers_set_fiber_inv in H as [[-> ->]|[_ H]];
      [exact (Hg m) | exact (LN x fx m H Hp)].
  Qed.

  (** A core step keeps [LeafNS] unless it is a reaction of a leaf. A
      non-leaf may spawn (its program or its reactions); a leaf's program
      does not ([NoSpawnLeaf]). *)
  Definition NonLeafReact (γ : State) (ℓ : @Label C) : Prop :=
    forall n i f, ℓ = OReact n i -> fibers γ n = Some f -> cprovs (fcomp f) <> [].

  Lemma ln_step (γ γ' : State) ℓ : NonLeafReact γ ℓ -> TInvW K_eq_dec Σ prog γ -> LeafNS γ ->
    step γ ℓ = Some γ' -> LeafNS γ'.
  Proof.
    intros Hnr I LN H.
    pose proof (tw_prov K_eq_dec Σ prog γ I) as PV.
    destruct ℓ as [c|x|x|x|x|x|x|x|x|x|x|x i|x].
    - (* OInsert *)
      cbn [Calculus.step] in H.
      destruct (Calculus.conflict _ _ _ _ _); [discriminate|]; injection H as <-.
      intros m fm y; cbn; unfold fupd; destruct (Nat.eqb_spec m (next γ));
        [intros [= <-] _ [] | apply LN].
    - (* ODispose *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate]; injection H as <-.
      intros m fm y Hm; apply fibers_set_fiber_inv in Hm as [[-> ->]|[_ Hm]].
      + exact (LN _ f y Hx).
      + exact (LN m fm y Hm).
    - (* OReset *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      apply (ln_relife γ γ); [exact LN | intros; left; assumption | intros _ m []].
    - (* LBegin *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate.
      destruct (Calculus.target _ _ _ _); [|discriminate]; injection H as <-.
      apply (ln_relife γ γ); [exact LN | intros; left; assumption | intros _ m []].
    - (* LStep *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (Calculus.may_step _ _ _ _ _ _ _); [|discriminate]; injection H as <-.
      assert (Nf : cprovs (fcomp f) = [] -> forall m, ~ In (USpawn Σ m) acc).
      { intros Hp m Hm; apply (LN x f m Hx Hp); rewrite Hl; exact Hm. }
      pose proof (proj1 (pv_fib Σ prog γ PV x f Hx) P acc w Hl) as Hsub.
      assert (Same : forall γ1 (l : Life), fibers γ1 = fibers γ ->
                (cprovs (fcomp f) = [] -> forall m, ~ In (USpawn Σ m) (acc_of l)) ->
                LeafNS (set_life Σ γ1 x f l)).
      { intros γ1 l E Hl'; apply (ln_relife γ γ1); [exact LN | intros m fm; rewrite E; left; auto | exact Hl']. }
      assert (Cons : forall u, (forall m, u <> USpawn Σ m) ->
                cprovs (fcomp f) = [] -> forall m, ~ In (USpawn Σ m) (u :: acc)).
      { intros u Hu Hp m [E|Hm]; [exact (Hu m E) | exact (Nf Hp m Hm)]. }
      destruct P as [| |k a κ|k s P'|c P'].
      + cbn [load_step]; apply Same; [reflexivity | exact Nf].
      + cbn [load_step]; apply Same; [reflexivity | exact Nf].
      + rewrite (load_step_op K_eq_dec Σ prog γ x f k a κ acc w).
        destruct (op_binding K_eq_dec Σ prog γ x f k w) as [b|]; [|apply Same; [reflexivity | exact Nf]].
        destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|]; [|apply Same; [reflexivity | exact Nf]].
        apply Same; [reflexivity|]; apply Cons; intros; discriminate.
      + cbn [load_step].
        destruct (kmem K_eq_dec k _); [|apply Same; [reflexivity | exact Nf]].
        destruct (binds γ k); [apply Same; [reflexivity | exact Nf]|].
        apply Same; [reflexivity|]; apply Cons; intros; discriminate.
      + cbn [load_step].
        destruct (Calculus.conflict _ _ _ _ _); [apply Same; [reflexivity | exact Nf]|].
        apply (ln_relife γ); [exact LN| |].
        * intros m fm; cbn; unfold fupd; destruct (Nat.eqb_spec m (next γ));
            [intros [= <-]; right; exists None; reflexivity | left; assumption].
        * intros Hp; exfalso; apply (NoSpawnLeaf (fcomp f) c Hp).
          apply (SpawnIn_Sub Σ c (PSpawn c P')); [exact Hsub | apply spi_here].
    - (* LDivert *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (Calculus.target_is _ _ _ _ _ _); [discriminate|]; injection H as <-.
      apply (ln_relife γ γ); [exact LN | intros; left; assumption |].
      intros Hp m Hm; apply (LN x f m Hx Hp); rewrite Hl; exact Hm.
    - (* LLeave *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (Calculus.target_is _ _ _ _ _ _); [discriminate|]; injection H as <-.
      apply (ln_relife γ γ); [exact LN | intros; left; assumption |].
      intros Hp m Hm; apply (LN x f m Hx Hp); rewrite Hl; exact Hm.
    - (* LUndo *)
      destruct (fibers γ x) as [f|] eqn:Hx.
      2: { cbn [Calculus.step] in H; rewrite Hx in H; discriminate. }
      destruct (undo_shape K_eq_dec Σ prog γ γ' x f H Hx) as (u & acc & w & z & Hl & Hn' & Ho).
      intros y fy m Hy Hp; destruct (Nat.eq_dec y x) as [->|Hyx].
      + rewrite Hn' in Hy; injection Hy as <-; cbn in Hp |- *; intros Hm.
        apply (LN x f m Hx Hp); rewrite Hl; right; exact Hm.
      + rewrite (Ho y Hyx) in Hy; exact (LN y fy m Hy Hp).
    - (* LRetireChild *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      destruct (held _ _ _ _ || disposed g); [discriminate|]; injection H as <-.
      intros y fy m Hy; apply fibers_set_fiber_inv in Hy as [[-> ->]|[_ Hy]];
        [exact (LN _ g m Hg) | exact (LN y fy m Hy)].
    - (* LUnloaded *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z]; try discriminate; injection H as <-.
      apply (ln_relife γ γ); [exact LN | intros; left; assumption | intros _ m []].
    - (* LRemove *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [z| | |]; try discriminate.
      destruct (disposed f && negb (has_child Σ γ x)); [|discriminate]; injection H as <-.
      intros m fm y; cbn; unfold fupd; destruct (Nat.eqb_spec m x); [discriminate | apply LN].
    - (* OReact: only of a non-leaf *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error _ i) as [c|]; [|discriminate].
      destruct (disposed f || Calculus.conflict _ _ _ _ _); [discriminate|]; injection H as <-.
      apply (ln_relife γ); [exact LN | |].
      + intros m fm; cbn; unfold fupd; destruct (Nat.eqb_spec m (next γ));
          [intros [= <-]; right; exists None; reflexivity | left; assumption].
      + intros Hp; exfalso; exact (Hnr x i f eq_refl Hx Hp).
    - (* ORestart *)
      cbn [Calculus.step] in H.
      destruct (fibers γ x) as [f|] eqn:Hx; [|discriminate].
      destruct (disposed f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|] eqn:Hl; try discriminate; injection H as <-;
      (apply (ln_relife γ γ); [exact LN | intros; left; assumption |];
       intros Hp m Hm; apply (LN x f m Hx Hp); rewrite Hl; exact Hm).
  Qed.

  Lemma core_tn γ γ' ℓ : NonLeafReact γ ℓ -> TN γ -> step γ ℓ = Some γ' -> TN γ'.
  Proof.
    intros Hr [T LN] H; split; [exact (tinvw_step K_eq_dec Σ prog γ γ' ℓ T H)|].
    exact (ln_step γ γ' ℓ Hr T LN H).
  Qed.

  Local Ltac ls T LN H := refine (ln_step _ _ _ _ T LN H); intros ? ? ? E; discriminate E.

  Lemma tn_step γ ph γ' ph' : TN γ -> PhI γ ph -> EStep γ ph γ' ph' -> TN γ' /\ PhI γ' ph'.
  Proof.
    intros C0 [PI _] [H HL].
    pose proof (tn_t _ C0) as T; pose proof (tn_ns _ C0) as LN.
    destruct (ext_tinvw K_eq_dec Σ prog drop Hdeps Hprovs Hbody false γ ph γ' ph' T PI H) as [T' PI'].
    split; [split; [exact T'|] | exact (Build_PhL _ _ PI' HL)].
    clear T' PI' HL.
    pose proof (ph_f _ _ _ _ _ PI) as F.
    destruct H as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv Hns [H|H]
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hl HKp Htr
                  |γ ph n f c ks P acc w t Hn Hp Hl Hd Hr Hw|γ ph n c ks γ' Hp [H|H]|γ ph n f c ks ks' acc w P Hn Hp Hc Hl HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1].
    - apply (ln_step γ γ' ℓ); [|exact T|exact LN|exact H].
      intros m i f ->; cbn in Hin; intuition discriminate.
    - discriminate.
    - ls T LN H. - ls T LN H. - ls T LN H. - ls T LN H.
    - apply ln_set_fiber; [exact LN|]; cbn [life acc_of].
      specialize (F n); rewrite Hn, Hp in F; cbn in F.
      destruct F as (f' & acc' & w' & [= <-] & _ & _ & Hl' & NS'); rewrite Hl in Hl'.
      injection Hl' as <- _; exact NS'.
    - apply ln_set_fiber; [exact LN|]; cbn [life acc_of].
      specialize (F n); rewrite Hn, Hp in F; cbn in F.
      destruct F as (f' & P' & acc' & w' & [= <-] & _ & _ & _ & Hl' & NS'); rewrite Hl in Hl'.
      injection Hl' as _ <- _; exact NS'.
    - ls T LN H. - ls T LN H.
    - apply ln_set_fiber; [exact LN|]; cbn [life acc_of].
      specialize (F n); rewrite Hn, Hp in F; cbn in F.
      destruct F as (f' & ks0 & acc' & w' & z & [= <-] & _ & _ & Hl' & NS' & _); rewrite Hl in Hl'.
      injection Hl' as <- _ _; exact NS'.
    - assert (LN1 : LeafNS γ1) by ls T LN H.
      apply ln_set_fiber; [exact LN1|]; cbn [life].
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      destruct (unloaded_shape K_eq_dec Σ prog γ γ1 n f H Hn) as (w & z & _ & ->).
      rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-; intros m [].
  Qed.

  Lemma tn_run γ ph γ' ph' : TN γ -> PhI γ ph -> LeafRun γ ph γ' ph' -> TN γ' /\ PhI γ' ph'.
  Proof.
    intros C0 PI R; induction R as [|γ ph γ1 ph1 γ2 ph2 S R IH]; [auto|].
    destruct (tn_step γ ph γ1 ph1 C0 PI S); auto.
  Qed.

  (** ** Leaves: fibers that provide nothing *)
  Definition leafb (f : Fiber) : bool := match cprovs (fcomp f) with [] => true | _ => false end.

  Lemma leafb_true f : leafb f = true <-> cprovs (fcomp f) = [].
  Proof. unfold leafb; destruct (cprovs (fcomp f)); split; congruence. Qed.

  (** A step that changes only fiber [n], a leaf, and keeps the pid and
      owner of every binding, changes no key's visibility. *)
  Definition LFrame (γ γ' : State) (n : nat) : Prop :=
    (forall m, m <> n -> fibers γ' m = fibers γ m) /\
    (forall k, binds γ' k = binds γ k \/
       exists b b', binds γ k = Some b /\ binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b).

  Lemma lframe_visible γ γ' n fn k :
    WF γ -> fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n ->
    visible Σ γ' k = visible Σ γ k.
  Proof.
    intros W Hn Hl [F1 F2]; apply leafb_true in Hl.
    assert (Ow : forall b, binds γ k = Some b -> fibers γ' (owner b) = fibers γ (owner b)).
    { intros b Hb; apply F1; exact (noprov_owner K_eq_dec Σ prog γ n fn k b W Hn Hl Hb). }
    unfold visible; destruct (F2 k) as [E|(b & b' & Hb & Hb' & Hp & Ho)].
    - rewrite E; destruct (binds γ k) as [b|] eqn:Hb; [rewrite (Ow b eq_refl)|]; reflexivity.
    - rewrite Hb, Hb', Ho, Hp, (Ow b Hb); reflexivity.
  Qed.

  Lemma lframe_resolve γ γ' n fn ks :
    WF γ -> fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n ->
    resolve Σ γ' ks = resolve Σ γ ks.
  Proof.
    intros W Hn Hl F; apply resolve_stable; intros k _; exact (lframe_visible γ γ' n fn k W Hn Hl F).
  Qed.

  Lemma lframe_target γ γ' n fn m :
    WF γ -> fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n -> m <> n ->
    target γ' m = target γ m.
  Proof.
    intros W Hn Hl F Hm; unfold Calculus.target; rewrite (proj1 F m Hm).
    destruct (fibers γ m) as [fm|]; [|reflexivity].
    destruct (disposed fm); [reflexivity|]; exact (lframe_resolve γ γ' n fn _ W Hn Hl F).
  Qed.

  (** A step that changes only fiber [n], keeps its [disposed] flag, and
      removes it only when it is disposed, changes no [childflag]. *)
  Lemma cf_frame (γ γ' : State) n (fn : Fiber) :
    fibers γ n = Some fn -> (forall m, m <> n -> fibers γ' m = fibers γ m) ->
    (forall fn', fibers γ' n = Some fn' -> disposed fn' = disposed fn) ->
    (fibers γ' n = None -> disposed fn = true) ->
    forall x, Termination.childflag Σ γ' x = Termination.childflag Σ γ x.
  Proof.
    intros Hn F Hd Hr x; unfold Termination.childflag.
    destruct (Nat.eq_dec x n) as [->|Hx]; [|rewrite (F x Hx); reflexivity].
    rewrite Hn; destruct (fibers γ' n) as [fn'|] eqn:E.
    - rewrite (Hd fn' eq_refl); reflexivity.
    - rewrite (Hr eq_refl); reflexivity.
  Qed.

  Lemma cf_set_fiber (γ : State) n (fn g : Fiber) : fibers γ n = Some fn -> disposed g = disposed fn ->
    forall x, Termination.childflag Σ (set_fiber Σ γ n g) x = Termination.childflag Σ γ x.
  Proof.
    intros Hn Hd; apply (cf_frame γ _ n fn Hn).
    - intros m Hm; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
    - intros fn' E; cbn in E; unfold fupd in E; rewrite Nat.eqb_refl in E; injection E as <-; exact Hd.
    - cbn; unfold fupd; rewrite Nat.eqb_refl; discriminate.
  Qed.

  Lemma cf_keep (γ : State) n (fn : Fiber) c p l : fibers γ n = Some fn ->
    forall x, Termination.childflag Σ (set_fiber Σ γ n (mkFiber Σ c p (disposed fn) l)) x =
              Termination.childflag Σ γ x.
  Proof. intros Hn; exact (cf_set_fiber γ n fn (mkFiber Σ c p (disposed fn) l) Hn eq_refl). Qed.

  (** ** A leaf's own core step only touches the leaf *)
  Lemma lframe_set_fiber γ n f : LFrame γ (set_fiber Σ γ n f) n.
  Proof.
    split; [intros m Hm; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity|].
    intros k; left; reflexivity.
  Qed.

  Lemma lframe_trans γ γ1 γ2 n : LFrame γ γ1 n -> LFrame γ1 γ2 n -> LFrame γ γ2 n.
  Proof.
    intros [A1 B1] [A2 B2]; split; [intros m Hm; rewrite A2, A1 by exact Hm; reflexivity|].
    intros k; destruct (B2 k) as [E2|(b1 & b2 & H1 & H2 & P2 & O2)]; destruct (B1 k) as [E1|(b & b1' & H & H1' & P1 & O1)].
    - left; congruence.
    - right; exists b, b1'; rewrite E2; auto.
    - right; exists b1, b2; rewrite <- E1; auto.
    - rewrite H1 in H1'; injection H1' as <-; right; exists b, b2; repeat split; congruence.
  Qed.

  Lemma lstep_lframe γ γ' n ℓ fn :
    TN γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn -> leafb fn = true ->
    LFrame γ γ' n.
  Proof.
    intros C0 Hin H Hn Hl.
    pose proof (tn_t _ C0) as T; pose proof (tn_ns _ C0) as NS.
    pose proof (proj1 (leafb_true fn) Hl) as Hpv.
    destruct (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn T Hin H Hn) as (E1 & E2 & _ & _ & EB).
    split.
    - intros m Hm; destruct (fibers γ m) as [fm|] eqn:Hfm.
      + destruct (E1 m fm Hm Hfm) as [E|[_ Hsp]]; [exact E | exfalso; exact (NS n fn m Hn Hpv Hsp)].
      + destruct (fibers γ' m) as [fm'|] eqn:Hfm'; [|reflexivity].
        destruct (E2 m fm' Hfm Hfm') as [_ Hs]; exfalso; exact (NoSpawnLeaf _ _ Hpv Hs).
    - intros k; destruct (EB k) as [E|[E|E]]; [left; exact E | right; exact E|].
      apply leafb_true in Hl; unfold fprovs in E; rewrite Hl in E; discriminate.
  Qed.

  (** What the leaf's own life can become in one lifecycle step. *)
  Lemma load_step_life γ n f P acc w f' :
    fibers (load_step K_eq_dec Σ prog γ n f P acc w) n = Some f' ->
    (exists P' acc', life f' = Loading Σ P' acc' w) \/ (P = PDone /\ life f' = Active Σ acc w) \/
    (exists acc' z, life f' = Unloading Σ acc' w z).
  Proof.
    assert (G : forall γ1 l, fibers (set_life Σ γ1 n f l) n = Some f' -> life f' = l).
    { intros γ1 l E; rewrite fibers_set_life, Nat.eqb_refl in E; injection E as <-; reflexivity. }
    unfold load_step; destruct P as [| |k a κ|k s P'|c P']; intros E.
    - right; left; split; [reflexivity | exact (G _ _ E)].
    - right; right; eexists _, _; exact (G _ _ E).
    - repeat match type of E with context [match ?e with _ => _ end] => destruct e end;
        apply G in E; eauto.
    - repeat match type of E with context [match ?e with _ => _ end] => destruct e end;
        apply G in E; eauto.
    - destruct (conflict _ _ _ _ _); apply G in E; eauto.
  Qed.

  Lemma own_shape γ γ' n ℓ f f' :
    In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some f -> fibers γ' n = Some f' ->
    (forall P' acc' w', life f' = Loading Σ P' acc' w' -> (exists P acc, life f = Loading Σ P acc w') \/ target γ n = Some w') /\
    (forall acc' w', life f' = Active Σ acc' w' -> target_is γ n w' = true).
  Proof.
    intros Hin H Hn Hn'.
    assert (G : forall γ1 g l, fibers (set_life Σ γ1 n g l) n = Some f' -> life f' = l).
    { intros γ1 g l E; rewrite fibers_set_life, Nat.eqb_refl in E; injection E as <-; reflexivity. }
    assert (U : forall acc w z, life f' = Unloading Σ acc w z ->
              (forall P' acc' w', life f' = Loading Σ P' acc' w' -> (exists P acc, life f = Loading Σ P acc w') \/ target γ n = Some w') /\
              (forall acc' w', life f' = Active Σ acc' w' -> target_is γ n w' = true)).
    { intros acc w z E; split; intros; congruence. }
    assert (Ina : forall z, life f' = Inactive Σ z ->
              (forall P' acc' w', life f' = Loading Σ P' acc' w' -> (exists P acc, life f = Loading Σ P acc w') \/ target γ n = Some w') /\
              (forall acc' w', life f' = Active Σ acc' w' -> target_is γ n w' = true)).
    { intros z E; split; intros; congruence. }
    cbn [lifecycle_labels In] in Hin;
      destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; cbn [Calculus.step] in H; rewrite Hn in H.
    - destruct (life f) as [[z|]|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (Calculus.target _ _ _ _) as [w|] eqn:Ht; [|discriminate]; injection H as <-.
      apply G in Hn'; split; intros; [right; congruence | congruence].
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (may_step _ _ _ _ _ _ _) eqn:Hm; [|discriminate]; injection H as <-.
      destruct (load_step_life γ n f P acc w f' Hn') as [(P' & acc' & E)|[[-> E]|(acc' & z & E)]].
      + split; intros; [left; exists P, acc; congruence | congruence].
      + split; intros; [congruence|]; rewrite E in H; injection H as <- <-; exact Hm.
      + exact (U _ _ _ E).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (Calculus.target_is _ _ _ _ _ _); [discriminate|]; injection H as <-; exact (U _ _ _ (G _ _ _ Hn')).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (Calculus.target_is _ _ _ _ _ _); [discriminate|]; injection H as <-; exact (U _ _ _ (G _ _ _ Hn')).
    - assert (H' : step γ (LUndo n) = Some γ') by (cbn [Calculus.step]; rewrite Hn; exact H).
      destruct (undo_shape K_eq_dec Σ prog γ γ' n f H' Hn) as (u & acc & w & z & _ & E & _).
      rewrite Hn' in E; injection E as ->; exact (U acc w z eq_refl).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct acc as [|[| |m] acc]; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      destruct (held _ _ _ _ || disposed g); [discriminate|]; injection H as <-.
      cbn in Hn'; unfold fupd in Hn'; destruct (Nat.eqb_spec n m) as [<-|].
      + injection Hn' as <-; rewrite Hg in Hn; injection Hn as <-; exact (U _ _ _ Hl).
      + rewrite Hn in Hn'; injection Hn' as <-; exact (U _ _ _ Hl).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct acc; [|discriminate]; injection H as <-; exact (Ina _ (G _ _ _ Hn')).
    - destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try discriminate.
      destruct (disposed f && negb (has_child _ _ _)); [|discriminate]; injection H as <-.
      cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; discriminate.
  Qed.

  (** ** The measure *)
  Local Notation M := (@TermWF.M K Σ C).
  Local Notation ltM := (@TermWF.ltM K Σ C).
  Local Notation muW := (TermWF.muW K_eq_dec Σ prog).
  Local Notation ListDecM := (ListDec ltM).

  Definition Dn (f : Fiber) : nat := length (cdeps (fcomp f)).

  (** The measure of a leaf: a class, a number of declared keys, and a
      fiber measure of [TermWF], ordered lexicographically. *)
  Definition Ent : Type := (nat * nat * M)%type.

  Inductive ltE : Ent -> Ent -> Prop :=
  | lte_cls c c' d d' x x' : c' < c -> ltE (c', d', x') (c, d, x)
  | lte_dn c d d' x x' : d' < d -> ltE (c, d', x') (c, d, x)
  | lte_m c d x x' : ltM x' x -> ltE (c, d, x') (c, d, x).

  Lemma ltE_wf : well_founded ltE.
  Proof.
    assert (G : forall c, (forall c', c' < c -> forall d x, Acc ltE (c', d, x)) ->
                forall d, (forall d', d' < d -> forall x, Acc ltE (c, d', x)) ->
                forall x, Acc ltM x -> Acc ltE (c, d, x)).
    { intros c IHc d IHd x Hx; induction Hx as [x _ IHx].
      constructor; intros y Hy; inversion Hy; subst; auto. }
    intros [[c d] x]; revert d x.
    induction c as [c IHc] using (well_founded_induction lt_wf).
    intros d; induction d as [d IHd] using (well_founded_induction lt_wf).
    intros x; apply G; [exact IHc | exact IHd | apply ltM_wf].
  Qed.

  Local Notation ListDecE := (ListDec ltE).

  (** A running leaf may still rewind only while its target differs from
      its view. *)
  Definition atv (γ : State) (n : nat) (f : Fiber) : bool :=
    match life f with
    | Loading _ _ _ w => negb (target_is γ n w)
    | Active _ _ w => negb (target_is γ n w)
    | _ => false
    end.

  (** Class 3: running, may rewind; 2: rewinding; 1: waiting or giving up
      (paid for by the declared keys, then waiting above giving up); 0:
      running at its target. Within a class the core measure, or the
      accumulator still to undo. *)
  Definition nuE (x : @Phase K C) (γ : State) (n : nat) (f : Fiber) : Ent :=
    match x with
    | PRun => (if atv γ n f then 3 else 0, 0, muW γ n f)
    | PRew _ => (2, 0, (0, PDone, length (acc_of (life f))))
    | PWait _ _ => (1, Dn f, (1, PDone, 0))
    | PGive _ => (1, Dn f, (0, PDone, length (acc_of (life f))))
    end.

  (** Non-leaves are measured as in [TermWF], rank by rank; leaves by
      [nuE], in name order. *)
  Definition contribA (γ : State) (r m : nat) : list M :=
    match fibers γ m with
    | Some f => if leafb f then [] else if Nat.eqb (rank (fcomp f)) r then [muW γ m f] else []
    | None => []
    end.
  Definition PhiA (γ : State) (r : nat) : list M := flat_map (contribA γ r) (names Σ γ).

  Definition contribB (γ : State) (ph : @Ph K C) (m : nat) : list Ent :=
    match fibers γ m with
    | Some f => if leafb f then [nuE (ph m) γ m f] else []
    | None => []
    end.
  Definition Bs (γ : State) (ph : @Ph K C) : list Ent := flat_map (contribB γ ph) (names Σ γ).

  Lemma fm_ext {A : Type} (g : nat -> list A) (γ : State) N :
    WF γ -> next γ <= N -> (forall x, fibers γ x = None -> g x = []) ->
    flat_map g (names Σ γ) = flat_map g (seq 0 N).
  Proof.
    intros W HN Hz; unfold names.
    replace N with (next γ + (N - next γ)) by lia.
    rewrite seq_app, flat_map_app.
    rewrite (fm_nil g (seq (0 + next γ) _)); [rewrite app_nil_r; reflexivity|].
    intros x Hx; apply in_seq in Hx; apply Hz.
    destruct (fibers γ x) eqn:E; [|reflexivity].
    apply (wf_names K_eq_dec Σ prog γ W) in E; lia.
  Qed.

  Lemma PhiA_ext γ r N : WF γ -> next γ <= N -> PhiA γ r = flat_map (contribA γ r) (seq 0 N).
  Proof. intros W HN; apply (fm_ext _ γ N W HN); intros x E; unfold contribA; rewrite E; reflexivity. Qed.

  Lemma Bs_ext γ ph N : WF γ -> next γ <= N -> Bs γ ph = flat_map (contribB γ ph) (seq 0 N).
  Proof. intros W HN; apply (fm_ext _ γ N W HN); intros x E; unfold contribB; rewrite E; reflexivity. Qed.

  (** The core measure only reads the target and whether each child is
      present and not disposed ([Termination.childflag]). *)
  Lemma muW_frame (γ γ' : State) m (fm : Fiber) :
    (forall x, Termination.childflag Σ γ' x = Termination.childflag Σ γ x) ->
    target γ' m = target γ m -> muW γ' m fm = muW γ m fm.
  Proof.
    intros CF Ht.
    assert (Ti : forall w, target_is γ' m w = target_is γ m w) by (intros w; unfold Calculus.target_is; rewrite Ht; reflexivity).
    assert (Wq : forall l, Wt Σ γ' l = Wt Σ γ l) by (intros l; apply Wt_ext; intros x _; apply CF).
    unfold TermWF.muW; rewrite Ht.
    destruct (life fm) as [[z|]|P acc w|acc w|acc w z]; rewrite ?Ti, ?Wq; reflexivity.
  Qed.

  Lemma nu_frame x (γ γ' : State) m (fm : Fiber) :
    (forall y, Termination.childflag Σ γ' y = Termination.childflag Σ γ y) ->
    target γ' m = target γ m -> nuE x γ' m fm = nuE x γ m fm.
  Proof.
    intros CF Ht; destruct x; cbn [nuE]; try reflexivity.
    assert (Ti : forall w, target_is γ' m w = target_is γ m w) by (intros w; unfold Calculus.target_is; rewrite Ht; reflexivity).
    rewrite (muW_frame γ γ' m fm CF Ht); unfold atv.
    destruct (life fm); rewrite ?Ti; reflexivity.
  Qed.

  (** A step that changes only a leaf [n], keeps it a leaf, changes no
      [childflag] and lowers its [nuE] keeps [PhiA] and lowers [Bs]. *)
  Lemma leaf_measure (γ : State) ph (γ' : State) ph' n (fn : Fiber) :
    WF γ -> WF γ' -> (forall x, Termination.childflag Σ γ' x = Termination.childflag Σ γ x) ->
    fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n ->
    (forall m, m <> n -> ph' m = ph m) ->
    (forall fn', fibers γ' n = Some fn' -> leafb fn' = true) ->
    (forall fn', fibers γ' n = Some fn' -> ltE (nuE (ph' n) γ' n fn') (nuE (ph n) γ n fn)) ->
    (forall r, PhiA γ' r = PhiA γ r) /\ ListDecE (Bs γ' ph') (Bs γ ph).
  Proof.
    intros W W' CF Hn Hl F Eph Hl' Hlt.
    assert (Oth : forall m fm, m <> n -> fibers γ m = Some fm ->
               fibers γ' m = Some fm /\ target γ' m = target γ m).
    { intros m fm Hm Hfm; split; [rewrite (proj1 F m Hm); exact Hfm|].
      exact (lframe_target γ γ' n fn m W Hn Hl F Hm). }
    set (N := next γ + next γ').
    assert (Hn0 : n < N) by (pose proof (wf_names K_eq_dec Σ prog γ W n fn Hn); lia).
    split.
    - intros r; rewrite (PhiA_ext γ' r N W') by lia; rewrite (PhiA_ext γ r N W) by lia.
      apply fm_ext_in; intros m _; unfold contribA.
      destruct (Nat.eq_dec m n) as [->|Hm].
      + rewrite Hn, Hl; destruct (fibers γ' n) as [fn'|] eqn:E; [rewrite (Hl' fn' eq_refl)|]; reflexivity.
      + destruct (fibers γ m) as [fm|] eqn:Hfm.
        * destruct (Oth m fm Hm Hfm) as (E & Ht); rewrite E, (muW_frame γ γ' m fm CF Ht); reflexivity.
        * rewrite (proj1 F m Hm), Hfm; reflexivity.
    - rewrite (Bs_ext γ' ph' N W') by lia; rewrite (Bs_ext γ ph N W) by lia.
      apply (flat_map_ld _ _ _ _ n); [apply seq_NoDup | apply in_seq; lia | |].
      + intros m _ Hm; unfold contribB.
        destruct (fibers γ m) as [fm|] eqn:Hfm.
        * destruct (Oth m fm Hm Hfm) as (E & Ht); rewrite E, (Eph m Hm), (nu_frame _ γ γ' m fm CF Ht); reflexivity.
        * rewrite (proj1 F m Hm), Hfm; reflexivity.
      + exists (nuE (ph n) γ n fn); unfold contribB; rewrite Hn, Hl; split; [reflexivity|].
        destruct (fibers γ' n) as [fn'|] eqn:E; [|left; reflexivity].
        rewrite (Hl' fn' eq_refl); right; exists (nuE (ph' n) γ' n fn').
        split; [exact (Hlt fn' eq_refl) | reflexivity].
  Qed.

  (** ** A step of a non-leaf lowers [PhiA] ([TermWF.phiW_drop] on
      non-leaves) *)
  Lemma nonleaf_drop γ γ' n ℓ fn :
    TN γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn -> leafb fn = false ->
    lexG ListDecM Rb (PhiA γ') (PhiA γ).
  Proof.
    intros C0 Hin H Hn Hnl.
    pose proof (tn_t _ C0) as I.
    pose proof (tinvw_step K_eq_dec Σ prog γ γ' ℓ I H) as I'.
    pose proof (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn I Hin H Hn) as EF.
    pose proof EF as (E1 & E2 & E3 & E5 & _).
    set (r0 := rank (fcomp fn)).
    assert (P1 : forall r, r <= r0 -> forall m, (m <> n \/ r < r0) -> contribA γ' r m = contribA γ r m).
    { intros r Hr m Hc; unfold contribA.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      - destruct Hc as [Hc|Hc]; [contradiction|].
        rewrite Hn, Hnl.
        destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        + destruct (E3 fn' eq_refl) as [Hc' _].
          assert (Hl' : leafb fn' = false) by (unfold leafb; rewrite Hc'; exact Hnl).
          rewrite Hl', Hc'.
          destruct (Nat.eqb_spec (rank (fcomp fn)) r); [subst r0; lia | reflexivity].
        + destruct (Nat.eqb_spec (rank (fcomp fn)) r); [subst r0; lia | reflexivity].
      - destruct (fibers γ m) as [fm|] eqn:Hm.
        + destruct (Compare_dec.le_lt_dec (rank (fcomp fm)) r0) as [Hle|Hgt].
          * destruct (muW_other K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn m fm I Hin H Hn Hmn Hm Hle) as [Hm' Hmu].
            rewrite Hm', Hmu; reflexivity.
          * destruct (E1 m fm Hmn Hm) as [Hm'|[Hm' _]]; rewrite Hm'; unfold leafb; cbn [Calculus.comp];
              (destruct (cprovs (fcomp fm)); [reflexivity|]);
              (destruct (Nat.eqb_spec (rank (fcomp fm)) r); [subst r0; lia | reflexivity]).
        + destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|reflexivity].
          (* a new fiber, spawned by [n]: its rank is above [r0] *)
          destruct (E2 m fm' Hm Hm') as [_ HS].
          assert (Hgt : rank (fcomp fn) < rank (fcomp fm')) by (apply Hrank; right; left; exact HS).
          unfold leafb; destruct (cprovs (fcomp fm')); [reflexivity|].
          destruct (Nat.eqb_spec (rank (fcomp fm')) r); [subst r0; lia | reflexivity]. }
    set (N := next γ + next γ').
    pose proof (tw_wf _ _ _ _ I) as W; pose proof (tw_wf _ _ _ _ I') as W'.
    exists r0; split; [apply Hbnd|]; split.
    - intros i Hi.
      rewrite (PhiA_ext γ' i N W') by lia; rewrite (PhiA_ext γ i N W) by lia.
      apply fm_ext_in; intros m _; apply P1; [lia | right; exact Hi].
    - rewrite (PhiA_ext γ' r0 N W') by lia; rewrite (PhiA_ext γ r0 N W) by lia.
      apply (flat_map_ld _ _ _ _ n).
      + apply seq_NoDup.
      + apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ W n fn Hn); lia.
      + intros m _ Hmn; apply P1; [lia | left; exact Hmn].
      + exists (muW γ n fn); unfold contribA; rewrite Hn, Hnl; subst r0; rewrite Nat.eqb_refl.
        split; [reflexivity|].
        destruct (fibers γ' n) as [fn'|] eqn:Hn'; [|left; reflexivity].
        right; exists (muW γ' n fn').
        destruct (E3 fn' eq_refl) as [Hc _].
        assert (Hl' : leafb fn' = false) by (unfold leafb; rewrite Hc; exact Hnl).
        rewrite Hl', Hc, Nat.eqb_refl.
        split; [exact (muW_drop K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn I Hin H Hn fn' Hn') | reflexivity].
  Qed.

  (** ** Every extended step lowers the measure *)
  Lemma divert_tis γ γ' n f P acc w :
    step γ (LDivert n) = Some γ' -> fibers γ n = Some f -> life f = Loading Σ P acc w -> target_is γ n w = false.
  Proof.
    cbn [Calculus.step]; intros H Hn Hl; rewrite Hn, Hl in H.
    destruct (Calculus.target_is _ _ _ _ _ _); [discriminate | reflexivity].
  Qed.

  Lemma leave_tis γ γ' n f acc w :
    step γ (LLeave n) = Some γ' -> fibers γ n = Some f -> life f = Active Σ acc w -> target_is γ n w = false.
  Proof.
    cbn [Calculus.step]; intros H Hn Hl; rewrite Hn, Hl in H.
    destruct (Calculus.target_is _ _ _ _ _ _); [discriminate | reflexivity].
  Qed.

  Lemma leafb_drop f c ks : cprovs c = [] -> fcomp f = drop c ks -> leafb f = true.
  Proof. intros Hp Hc; apply leafb_true; rewrite Hc, Hprovs; exact Hp. Qed.

  Lemma own_target γ γ' n fn fn' :
    WF γ -> fibers γ n = Some fn -> leafb fn = true -> LFrame γ γ' n -> fibers γ' n = Some fn' ->
    fcomp fn' = fcomp fn -> disposed fn' = disposed fn -> target γ' n = target γ n.
  Proof.
    intros W Hn Hl F Hn' Hc Hd; unfold Calculus.target; rewrite Hn', Hn, Hd, Hc.
    destruct (disposed fn); [reflexivity | exact (lframe_resolve γ γ' n fn _ W Hn Hl F)].
  Qed.

  (** A leaf's own core step does not make it able to rewind. *)
  Lemma atv_own γ γ' n ℓ fn fn' :
    In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' -> fibers γ n = Some fn -> fibers γ' n = Some fn' ->
    target γ' n = target γ n -> atv γ n fn = false -> atv γ' n fn' = false.
  Proof.
    intros Hin H Hn Hn' Ht Ha.
    destruct (own_shape γ γ' n ℓ fn fn' Hin H Hn Hn') as [OL OA].
    assert (Ti : forall w, target_is γ' n w = target_is γ n w) by (intros w; unfold Calculus.target_is; rewrite Ht; reflexivity).
    unfold atv; destruct (life fn') as [z|P' acc' w'|acc' w'|acc' w' z] eqn:L'; try reflexivity.
    - destruct (OL _ _ _ eq_refl) as [(P & acc & Lf)|Hw].
      + unfold atv in Ha; rewrite Lf in Ha; rewrite Ti; exact Ha.
      + rewrite Ti; unfold Calculus.target_is; rewrite Hw.
        destruct (view_eq_dec _ w' w'); [reflexivity | contradiction].
    - rewrite Ti, (OA _ _ eq_refl); reflexivity.
  Qed.

  Definition Drop (γ : State) (ph : @Ph K C) (γ' : State) (ph' : @Ph K C) : Prop :=
    lexG ListDecM Rb (PhiA γ') (PhiA γ) \/ ((forall r, PhiA γ' r = PhiA γ r) /\ ListDecE (Bs γ' ph') (Bs γ ph)).

  Lemma leaf_at γ ph n f : Leaf γ ph -> fibers γ n = Some f -> ph n <> PRun -> leafb f = true.
  Proof. intros L Hn Hp; apply leafb_true; exact (L n f Hn Hp). Qed.

  Lemma leaf_c γ ph n f c ks : Leaf γ ph -> fibers γ n = Some f -> ph n <> PRun -> fcomp f = drop c ks ->
    cprovs c = [].
  Proof. intros L Hn Hp Hc; rewrite <- (Hprovs c ks), <- Hc; exact (L n f Hn Hp). Qed.

  Theorem ext_drop γ ph γ' ph' : TN γ -> PhI γ ph -> EStep γ ph γ' ph' -> Drop γ ph γ' ph'.
  Proof.
    intros C0 [PI LP] [S HL].
    pose proof (tn_t _ C0) as T; pose proof (tw_wf _ _ _ _ T) as W.
    destruct (ext_wf_step K_eq_dec Σ prog drop Hdeps Hprovs Hbody false γ ph γ' ph' W PI S) as [W' _].
    pose proof (ph_f _ _ _ _ _ PI) as F.
    destruct S as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv Hns HS
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hlife HKp Htr
                  |γ ph n f c ks P acc w t Hn Hp Hlife Hd Hr Hw|γ ph n c ks γ' Hp HS|γ ph n f c ks ks' acc w P Hn Hp Hc Hlife HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1].
    - (* a core lifecycle step of a running fiber *)
      destruct (fibers γ n) as [fn|] eqn:Hn.
      2: { rewrite (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin) in H; discriminate. }
      destruct (leafb fn) eqn:Hl; [right | left; exact (nonleaf_drop γ γ' n ℓ fn C0 Hin H Hn Hl)].
      pose proof (lstep_lframe γ γ' n ℓ fn C0 Hin H Hn Hl) as LF.
      destruct (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn T Hin H Hn) as (_ & _ & E3 & E5 & _).
      pose proof (cf_frame γ γ' n fn Hn (proj1 LF) (fun fn' E => proj2 (E3 fn' E)) E5) as CF.
      apply (leaf_measure γ ph γ' ph n fn W W' CF Hn Hl LF (fun _ _ => eq_refl)).
      + intros fn' Hn'; destruct (E3 fn' Hn') as [Hc _]; unfold leafb; rewrite Hc; exact Hl.
      + intros fn' Hn'; rewrite Hp; cbn [nuE].
        pose proof (muW_drop K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn T Hin H Hn fn' Hn') as Hd.
        destruct (E3 fn' Hn') as [Hc Hdi].
        pose proof (atv_own γ γ' n ℓ fn fn' Hin H Hn Hn' (own_target γ γ' n fn fn' W Hn Hl LF Hn' Hc Hdi)) as Ha.
        destruct (atv γ n fn) eqn:Ea; [destruct (atv γ' n fn')|rewrite (Ha eq_refl)].
        * apply lte_m; exact Hd.
        * apply lte_cls; lia.
        * apply lte_m; exact Hd.
    - discriminate.
    - (* es_rewind *)
      right.
      assert (Hl : leafb f = true).
      { apply leafb_true; destruct HS as [H|H];
          [destruct (divert_shape K_eq_dec Σ prog γ γ' n f H Hn) as (P & acc & w & _ & ->)
          |destruct (leave_shape K_eq_dec Σ prog γ γ' n f H Hn) as (acc & w & _ & ->)];
          (refine (HL n (mkFiber Σ (fcomp f) (parent f) (disposed f) (Unloading Σ acc w None)) _ _);
           [rewrite fibers_set_life, Nat.eqb_refl; reflexivity | rewrite phset_eq; discriminate]). }
      assert (LF : LFrame γ γ' n).
      { destruct HS as [H|H]; [exact (lstep_lframe γ γ' n (LDivert n) f C0 ltac:(cbn; tauto) H Hn Hl)
                              | exact (lstep_lframe γ γ' n (LLeave n) f C0 ltac:(cbn; tauto) H Hn Hl)]. }
      assert (Sh : exists acc w, γ' = set_life Σ γ n f (Unloading Σ acc w None) /\ atv γ n f = true).
      { destruct HS as [H|H].
        - destruct (divert_shape K_eq_dec Σ prog γ γ' n f H Hn) as (P & acc & w & Hlf & ->).
          exists acc, w; split; [reflexivity|].
          unfold atv; rewrite Hlf, (divert_tis _ _ n f P acc w H Hn Hlf); reflexivity.
        - destruct (leave_shape K_eq_dec Σ prog γ γ' n f H Hn) as (acc & w & Hlf & ->).
          exists acc, w; split; [reflexivity|].
          unfold atv; rewrite Hlf, (leave_tis _ _ n f acc w H Hn Hlf); reflexivity. }
      destruct Sh as (acc & w & -> & Ha).
      apply (leaf_measure γ ph _ _ n f W W' (cf_keep γ n f _ _ _ Hn) Hn Hl LF (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-; exact Hl.
      + intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-.
        rewrite phset_eq, Hp; cbn [nuE]; rewrite Ha; apply lte_cls; lia.
    - (* es_undo *)
      right.
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      assert (Hl : leafb f = true)
        by (apply (leaf_at γ ph n f LP Hn); destruct Hp as [[ks Hp]|[c Hp]]; rewrite Hp; discriminate).
      pose proof (lstep_lframe γ γ' n (LUndo n) f C0 ltac:(cbn; tauto) H Hn Hl) as LF.
      destruct (undo_shape K_eq_dec Σ prog γ γ' n f H Hn) as (u & acc & w & z & Hlf & Hn' & _).
      assert (CF : forall x, Termination.childflag Σ γ' x = Termination.childflag Σ γ x).
      { apply (cf_frame γ γ' n f Hn (proj1 LF)); [intros fn' E | intros E]; rewrite Hn' in E;
          [injection E as <-; reflexivity | discriminate]. }
      apply (leaf_measure γ ph γ' ph n f W W' CF Hn Hl LF (fun _ _ => eq_refl)).
      + intros fn' E; rewrite Hn' in E; injection E as <-; exact Hl.
      + intros fn' E; rewrite Hn' in E; injection E as <-.
        destruct Hp as [[ks Hp]|[c Hp]]; rewrite Hp; cbn [nuE acc_of life]; unfold Dn; cbn [Calculus.comp];
          rewrite Hlf; cbn [acc_of length]; apply lte_m, lt_cnt; lia.
    - (* es_rew_unloaded *)
      right.
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      assert (Hl : leafb f = true) by (apply (leaf_at γ ph n f LP Hn); rewrite Hp; discriminate).
      pose proof (lstep_lframe γ γ' n (LUnloaded n) f C0 ltac:(cbn; tauto) H Hn Hl) as LF.
      destruct (unloaded_shape K_eq_dec Σ prog γ γ' n f H Hn) as (w & z & Hlf & ->).
      apply (leaf_measure γ ph _ _ n f W W' (cf_keep γ n f _ _ _ Hn) Hn Hl LF (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-; exact Hl.
      + intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-.
        rewrite phset_eq, Hp; cbn [nuE]; apply lte_cls; unfold atv; cbn [life]; lia.
    - (* es_done *)
      right.
      assert (Hl : leafb f = true) by (apply (leaf_at γ ph n f LP Hn); rewrite Hp; discriminate).
      apply (leaf_measure γ ph _ _ n f W W' (cf_keep γ n f _ _ _ Hn) Hn Hl (lframe_set_fiber γ n _) (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        apply leafb_true; cbn [Calculus.comp]; rewrite Hprovs; apply leafb_true; exact Hl.
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        rewrite phset_eq, Hp; cbn [nuE]; apply lte_cls; lia.
    - (* es_resume *)
      right.
      assert (Hpc : cprovs c = [] /\ fcomp f = drop c ks).
      { specialize (F n); rewrite Hn, Hp in F; cbn in F.
        destruct F as (f' & P' & acc' & w' & [= <-] & _ & _ & Hc & _); split; [|exact Hc].
        exact (leaf_c γ ph n f c ks LP Hn ltac:(rewrite Hp; discriminate) Hc). }
      destruct Hpc as [Hpc Hc].
      pose proof (leafb_drop f c ks Hpc Hc) as Hl.
      pose proof (lframe_set_fiber γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))) as LF.
      apply (leaf_measure γ ph _ _ n f W W' (cf_set_fiber γ n f (mkFiber Σ c (parent f) false (Loading Σ P acc t)) Hn (eq_sym Hd)) Hn Hl LF (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        apply leafb_true; exact Hpc.
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        assert (Ht : target (set_fiber Σ γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))) n = Some t).
        { unfold Calculus.target; cbn; unfold fupd; rewrite Nat.eqb_refl; cbn [Calculus.disposed Calculus.comp].
          rewrite (lframe_resolve γ _ n f _ W Hn Hl LF); exact Hr. }
        assert (Ti : target_is (set_fiber Σ γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))) n t = true).
        { unfold Calculus.target_is; rewrite Ht; destruct (view_eq_dec _ t t); [reflexivity | contradiction]. }
        rewrite phset_eq, Hp; cbn [nuE]; apply lte_cls; unfold atv; cbn [life]; rewrite Ti; cbn; lia.
    - (* es_give *)
      right.
      specialize (F n); rewrite Hp in F; cbn in F.
      destruct F as (f & P & acc & w & Hn & _ & _ & Hc & Hlf & _).
      pose proof (leaf_at γ ph n f LP Hn ltac:(rewrite Hp; discriminate)) as Hl.
      assert (E : γ' = set_life Σ γ n f (Unloading Σ acc w None)).
      { destruct HS as [H|H].
        - destruct (restart_shape K_eq_dec Σ prog γ γ' n H) as (f0 & acc0 & w0 & Hn0 & _ & (P0 & Hl0) & ->).
          rewrite Hn in Hn0; injection Hn0 as <-.
          destruct Hl0 as [Hl0|Hl0]; rewrite Hlf in Hl0; [injection Hl0 as _ <- <-; reflexivity | discriminate].
        - destruct (divert_shape K_eq_dec Σ prog γ γ' n f H Hn) as (P0 & acc0 & w0 & Hl0 & ->).
          rewrite Hlf in Hl0; injection Hl0 as _ <- <-; reflexivity. }
      subst γ'.
      apply (leaf_measure γ ph _ _ n f W W' (cf_keep γ n f _ _ _ Hn) Hn Hl (lframe_set_fiber γ n _) (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-; exact Hl.
      + intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-.
        rewrite phset_eq, Hp; cbn [nuE]; unfold Dn; cbn [Calculus.comp]; apply lte_m, lt_lvl; lia.
    - (* es_deeper *)
      right.
      assert (Hpc : cprovs c = []) by exact (leaf_c γ ph n f c ks LP Hn ltac:(rewrite Hp; discriminate) Hc).
      pose proof (leafb_drop f c ks Hpc Hc) as Hl.
      apply (leaf_measure γ ph _ _ n f W W' (cf_keep γ n f _ _ _ Hn) Hn Hl (lframe_set_fiber γ n _) (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        apply leafb_true; cbn [Calculus.comp]; rewrite Hprovs; exact Hpc.
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        rewrite phset_eq, Hp; cbn [nuE]; unfold Dn; cbn [Calculus.comp]; rewrite Hc.
        destruct (deeper_progress K_eq_dec Σ prog drop Hdeps c ks ks' Hne Hnew) as [Hlt _].
        apply lte_dn; exact Hlt.
    - (* es_unloaded *)
      right.
      specialize (F n); rewrite Hp in F; cbn in F.
      destruct F as (f & ks & acc & w & z & Hn & _ & Hc & Hlf & _ & _).
      assert (Hpc : cprovs c = []) by exact (leaf_c γ ph n f c ks LP Hn ltac:(rewrite Hp; discriminate) Hc).
      pose proof (leafb_drop f c ks Hpc Hc) as Hl.
      destruct (unloaded_shape K_eq_dec Σ prog γ γ1 n f H Hn) as (w0 & z0 & Hl0 & ->).
      rewrite Hlf in Hl0; injection Hl0 as -> <- <-.
      rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-.
      assert (LF : LFrame γ (set_fiber Σ (set_life Σ γ n f (Inactive Σ z)) n
                    (mkFiber Σ c (parent f) (disposed f) (Inactive Σ z))) n).
      { apply (lframe_trans _ _ _ n (lframe_set_fiber γ n _) (lframe_set_fiber _ n _)). }
      assert (CF : forall x, Termination.childflag Σ (set_fiber Σ (set_life Σ γ n f (Inactive Σ z)) n
                    (mkFiber Σ c (parent f) (disposed f) (Inactive Σ z))) x = Termination.childflag Σ γ x).
      { assert (E1 : fibers (set_life Σ γ n f (Inactive Σ z)) n =
                     Some (mkFiber Σ (fcomp f) (parent f) (disposed f) (Inactive Σ z)))
          by (rewrite fibers_set_life, Nat.eqb_refl; reflexivity).
        intros x; etransitivity; [exact (cf_keep _ n _ c (parent f) (Inactive Σ z) E1 x)|].
        exact (cf_keep γ n f _ _ _ Hn x). }
      apply (leaf_measure γ ph _ _ n f W W' CF Hn Hl LF (fun m Hm => phset_ne ph n _ m Hm)).
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        apply leafb_true; exact Hpc.
      + intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
        rewrite phset_eq, Hp; cbn [nuE]; apply lte_cls; unfold atv; cbn [life]; lia.
  Qed.

  (** ** Termination: there is no infinite extended run *)
  Definition ERel (s' s : State * @Ph K C) : Prop :=
    TN (fst s) /\ PhI (fst s) (snd s) /\ EStep (fst s) (snd s) (fst s') (snd s').

  (** Every extended run without orchestration is finite: from a [TN]
      state with [PhI], every sequence of [LeafStep] steps stops. No
      fairness is needed. *)
  Theorem rewind_terminates γ ph : Acc ERel (γ, ph).
  Proof.
    assert (G : forall v, Acc (lexG ListDecM Rb) v -> forall b, Acc ListDecE b -> forall γ ph,
                (forall r, PhiA γ r = v r) -> Bs γ ph = b -> Acc ERel (γ, ph)).
    { intros v Hv; induction Hv as [v _ IHv]; intros b Hb.
      induction Hb as [b _ IHb].
      intros γ0 ph0 Ev Eb; constructor; intros [γ1 ph1] (C0 & PI & S); cbn [fst snd] in *.
      destruct (ext_drop γ0 ph0 γ1 ph1 C0 PI S) as [(r & Hr & Heq & Hlt)|[E Lt]].
      - apply (IHv (PhiA γ1)) with (b := Bs γ1 ph1); [| apply (listdec_wf _ ltE_wf) | intros; reflexivity | reflexivity].
        exists r; split; [exact Hr|]; split; [intros i Hi; rewrite <- Ev; apply Heq; exact Hi | rewrite <- Ev; exact Hlt].
      - apply (IHb (Bs γ1 ph1)); [rewrite <- Eb; exact Lt | intros r; rewrite E; apply Ev | reflexivity]. }
    exact (G (PhiA γ) (lexG_wf _ (listdec_wf _ ltM_wf) Rb _) _ (listdec_wf _ ltE_wf _) γ ph (fun _ => eq_refl) eq_refl).
  Qed.

  Corollary rewind_no_infinite γ ph :
    TN γ -> PhI γ ph ->
    ~ exists g : nat -> State * @Ph K C, g 0 = (γ, ph) /\
        forall i, EStep (fst (g i)) (snd (g i)) (fst (g (S i))) (snd (g (S i))).
  Proof.
    intros C0 PI (g & G0 & Gs).
    assert (Inv : forall i, TN (fst (g i)) /\ PhI (fst (g i)) (snd (g i))).
    { induction i as [|i [Ci Pi]]; [rewrite G0; auto|].
      exact (tn_step _ _ _ _ Ci Pi (Gs i)). }
    assert (A : forall x, Acc ERel x -> forall i, g i = x -> False).
    { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
      refine (IHx (g (S i)) _ (S i) eq_refl).
      rewrite <- Ei; split; [exact (proj1 (Inv i))|]; split; [exact (proj2 (Inv i)) | exact (Gs i)]. }
    exact (A (γ, ph) (rewind_terminates γ ph) 0 G0).
  Qed.

  (** ** Where a run stops, every fiber is back in [PRun] and the state is quiet *)
  Lemma undo_exists γ m f u acc w z :
    WF γ -> fibers γ m = Some f -> life f = Unloading Σ (u :: acc) w z ->
    (forall x, ~ In (USpawn Σ x) (u :: acc)) -> cprovs (fcomp f) = [] ->
    exists γ', step γ (LUndo m) = Some γ'.
  Proof.
    intros W Hn Hl Hns Hpv.
    assert (NP : forall k p, ~ In (UProv Σ k p) (u :: acc)).
    { intros k p Hin; apply (noprov_acc K_eq_dec Σ prog γ m f k p W Hn Hpv); rewrite Hl; exact Hin. }
    cbn [Calculus.step]; rewrite Hn, Hl, (held_noprov Σ γ m (u :: acc) NP).
    destruct u as [k p t g|k p|x].
    - unfold undo_step; destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; eauto.
    - exfalso; exact (NP k p (or_introl eq_refl)).
    - exfalso; exact (Hns x (or_introl eq_refl)).
  Qed.

  Theorem rewind_stuck γ ph :
    WF γ -> PhI γ ph -> (forall γ' ph', ~ EStep γ ph γ' ph') ->
    AllRun ph /\ quiet K_eq_dec Σ prog γ.
  Proof.
    intros W [PI LP] Hs.
    assert (SL : forall m f l x, fibers γ m = Some f -> (x <> PRun -> ph m <> PRun) ->
              Leaf (set_life Σ γ m f l) (phset ph m x)).
    { intros m f l x Hn Hx; apply (leaf_upd γ _ ph _ m LP).
      - intros y Hy; rewrite fibers_set_life, phset_ne by exact Hy; apply Nat.eqb_neq in Hy; rewrite Hy; auto.
      - intros f' Hf' Hp'; rewrite fibers_set_life, Nat.eqb_refl in Hf'; injection Hf' as <-.
        rewrite phset_eq in Hp'; exact (LP m f Hn (Hx Hp')). }
    assert (UL : forall m f γ', fibers γ m = Some f -> step γ (LUndo m) = Some γ' -> Leaf γ' ph).
    { intros m f γ' Hn H; destruct (undo_shape K_eq_dec Σ prog γ γ' m f H Hn) as (u & acc & w & z & _ & Hn' & Ho).
      apply (leaf_upd γ _ ph _ m LP); [intros y Hy; split; [exact (Ho y Hy) | reflexivity]|].
      intros f' Hf' Hp'; rewrite Hn' in Hf'; injection Hf' as <-; exact (LP m f Hn Hp'). }
    assert (A : AllRun ph).
    { intros m; pose proof (ph_f _ _ _ _ _ PI m) as F.
      destruct (ph m) as [|ks|c ks|c] eqn:Hp; [reflexivity| | |]; exfalso; cbn in F.
      - destruct F as (f & acc & w & Hn & _ & _ & Hl & Hns).
        assert (Hpv : cprovs (fcomp f) = []) by (apply (LP m f Hn); rewrite Hp; discriminate).
        destruct acc as [|u acc].
        + apply (Hs (set_life Σ γ m f (Inactive Σ None)) (phset ph m PRun)); split.
          * eapply es_rew_unloaded; [exact Hp|]; cbn [Calculus.step]; rewrite Hn, Hl; reflexivity.
          * apply (SL m f _ PRun Hn); intros H; exfalso; exact (H eq_refl).
        + destruct (undo_exists γ m f u acc w None W Hn Hl Hns Hpv) as (γ' & H).
          apply (Hs γ' ph); split; [|exact (UL m f γ' Hn H)].
          apply es_undo with (n := m); [left; exists ks; exact Hp | exact H].
      - destruct F as (f & P & acc & w & Hn & _ & _ & _ & Hl & _).
        assert (H : step γ (ORestart m) = Some (set_life Σ γ m f (Unloading Σ acc w None)) \/
                    step γ (LDivert m) = Some (set_life Σ γ m f (Unloading Σ acc w None))).
        { destruct (disposed f) eqn:Hd; [right|left]; cbn [Calculus.step]; rewrite Hn; [|rewrite Hd]; rewrite Hl;
            [|reflexivity].
          unfold Calculus.target_is, Calculus.target; rewrite Hn, Hd; reflexivity. }
        apply (Hs (set_life Σ γ m f (Unloading Σ acc w None)) (phset ph m (PGive c))); split; [eapply es_give; [exact Hp | exact H]|].
        apply (SL m f _ _ Hn); intros _; rewrite Hp; discriminate.
      - destruct F as (f & ks & acc & w & z & Hn & _ & Hc & Hl & Hns & _).
        assert (Hpv : cprovs (fcomp f) = []) by (apply (LP m f Hn); rewrite Hp; discriminate).
        destruct acc as [|u acc].
        + assert (H : step γ (LUnloaded m) = Some (set_life Σ γ m f (Inactive Σ z))) by
            (cbn [Calculus.step]; rewrite Hn, Hl; reflexivity).
          apply (Hs (set_fiber Σ (set_life Σ γ m f (Inactive Σ z)) m (mkFiber Σ c (parent f) (disposed f) (Inactive Σ z))) (phset ph m PRun)); split.
          * refine (es_unloaded _ _ _ _ _ γ ph m c _ (mkFiber Σ (fcomp f) (parent f) (disposed f) (Inactive Σ z)) Hp H _).
            rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
          * apply (leaf_upd γ _ ph _ m LP).
            -- intros y Hy; rewrite phset_ne by exact Hy; split; [|reflexivity].
               cbn; unfold fupd; apply Nat.eqb_neq in Hy; rewrite Hy; reflexivity.
            -- intros f' _ Hp'; rewrite phset_eq in Hp'; exfalso; exact (Hp' eq_refl).
        + destruct (undo_exists γ m f u acc w z W Hn Hl Hns Hpv) as (γ' & H).
          apply (Hs γ' ph); split; [|exact (UL m f γ' Hn H)].
          apply es_undo with (n := m); [right; exists c; exact Hp | exact H]. }
    split; [exact A|].
    intros n ℓ Hin; destruct (step γ ℓ) as [γ'|] eqn:E; [|reflexivity].
    exfalso; apply (Hs γ' ph); split; [eapply es_run; [exact (A n) | exact Hin | exact E]|].
    intros m f _ Hm; exfalso; exact (Hm (A m)).
  Qed.

  (** From every state an extended run reaches from a [TN] start in
      [PRun]: no infinite run, and every run that cannot go on has every
      fiber back in [PRun] in a quiet state. *)
  Corollary rewind_converges γ0 γ ph :
    TN γ0 -> LeafRun γ0 (fun _ => PRun) γ ph ->
    (~ exists g : nat -> State * @Ph K C, g 0 = (γ, ph) /\
         forall i, EStep (fst (g i)) (snd (g i)) (fst (g (S i))) (snd (g (S i)))) /\
    ((forall γ' ph', ~ EStep γ ph γ' ph') -> AllRun ph /\ quiet K_eq_dec Σ prog γ).
  Proof.
    intros C0 R.
    destruct (tn_run γ0 _ γ ph C0 (phl_init γ0) R) as [Cg PI].
    split; [exact (rewind_no_infinite γ ph Cg PI) | exact (rewind_stuck γ ph (tw_wf _ _ _ _ (tn_t _ Cg)) PI)].
  Qed.

  (** ** A finite stretch of orchestration first

      [NRRun]: a run whose steps are extended steps without orchestration
      or orchestration steps allowed by [orch_ok] other than reactions of
      leaves (inserts, disposals, resets, restarts, and reactions of
      fibers that provide keys). [TN] and [PhI] are kept by both, so after
      any such run from [init], the rewinds terminate. *)
  Inductive NRStep : State -> @Ph K C -> State -> @Ph K C -> Prop :=
  | nr_ext γ ph γ' ph' : EStep γ ph γ' ph' -> NRStep γ ph γ' ph'
  | nr_orch γ ph ℓ γ' : orch_ok ph ℓ -> NonLeafReact γ ℓ -> step γ ℓ = Some γ' ->
      NRStep γ ph γ' ph.
  Inductive NRRun : State -> @Ph K C -> State -> @Ph K C -> Prop :=
  | nr_nil γ ph : NRRun γ ph γ ph
  | nr_cons γ ph γ1 ph1 γ2 ph2 : NRStep γ ph γ1 ph1 -> NRRun γ1 ph1 γ2 ph2 -> NRRun γ ph γ2 ph2.

  Lemma nr_tn γ ph γ' ph' : TN γ -> PhI γ ph -> NRStep γ ph γ' ph' -> TN γ' /\ PhI γ' ph'.
  Proof.
    intros C0 PI S0; destruct S0 as [? ? ? ? S|? ? ℓ ? Ho Hr H]; [exact (tn_step _ _ _ _ C0 PI S)|].
    split; [exact (core_tn γ γ' ℓ Hr C0 H)|].
    destruct PI as [PI LP]; pose proof (tw_wf _ _ _ _ (tn_t _ C0)) as W; split.
    - exact (phi_step K_eq_dec Σ prog drop Hbody true γ ph γ' ph W PI
               (es_orch K_eq_dec Σ prog drop true γ ph ℓ γ' eq_refl Ho H)).
    - intros x fx Hx Hph; destruct (fibers γ x) as [f0|] eqn:H0.
      + destruct (orch_comp K_eq_dec Σ prog γ γ' ph ℓ x f0 W Ho H H0) as (f' & H' & Ec).
        rewrite Hx in H'; injection H' as <-; rewrite Ec; exact (LP x f0 H0 Hph).
      + exfalso; exact (Hph (ph_none _ _ _ _ _ PI x H0)).
  Qed.

  Lemma tn_init : TN (@init K Σ C).
  Proof. split; [exact (tinvw_init K_eq_dec Σ prog) | intros n f m H; discriminate]. Qed.

  Lemma nr_tn_run γ ph γ' ph' : TN γ -> PhI γ ph -> NRRun γ ph γ' ph' -> TN γ' /\ PhI γ' ph'.
  Proof.
    intros C0 P0 R; induction R as [|x0 p0 x1 p1 x2 p2 S R IH]; [auto|].
    destruct (nr_tn _ _ _ _ C0 P0 S); auto.
  Qed.

  (** From every state reached by [NRRun] from a [TN] start in [PRun]
      (in particular from [init], [tn_init]). *)
  Corollary rewind_converges_orch γ0 γ ph :
    TN γ0 -> NRRun γ0 (fun _ => PRun) γ ph ->
    (~ exists g : nat -> State * @Ph K C, g 0 = (γ, ph) /\
         forall i, EStep (fst (g i)) (snd (g i)) (fst (g (S i))) (snd (g (S i)))) /\
    ((forall γ' ph', ~ EStep γ ph γ' ph') -> AllRun ph /\ quiet K_eq_dec Σ prog γ).
  Proof.
    intros C0 R.
    destruct (nr_tn_run _ _ _ _ C0 (phl_init _) R) as [Cg PI].
    split; [exact (rewind_no_infinite γ ph Cg PI) | exact (rewind_stuck γ ph (tw_wf _ _ _ _ (tn_t _ Cg)) PI)].
  Qed.

End RewindTerm.

Print Assumptions rewind_terminates.
Print Assumptions rewind_converges.
Print Assumptions rewind_converges_orch.
