(** * Local rewind terminates (Ext/Rewind.v, continued)

    [Rewind.rewind_settles] says that from every state some extended run
    gets every fiber back to [PRun]. This file proves the strong form,
    for extended runs without orchestration ([EStep false]), fibers that
    provide keys included:

    - [rewind_terminates]: [ERel] is well founded, i.e. every sequence of
      extended steps, each taken from a state with [TInvW] (no load bound)
      and [PhI], stops; [rewind_no_infinite]: there is no infinite
      extended run from such a state.
    - [rewind_stuck]: a state with [TInvW] and [PhI] from which no
      extended step is possible has every fiber in [PRun] and is [quiet]
      for the core rules. A waiting fiber can always give up ([ORestart],
      or [LDivert] once disposed); a giving-up one can always undo (none
      of its items is a provide item, [PvG]) or end its unload. Once none
      waits or gives up, every core lifecycle step is an extended step
      ([Rewind.lift_step]), so the state is [quiet], and a quiet state
      has no [Unloading] fiber ([Progress.quiet_settled_r]): no fiber is
      still rewinding. A rewinding fiber whose undo is [held] waits for
      its dependents; they are above it and can move.
    - [rewind_converges]: both, from every state an extended run reaches
      from a [TInvW] start in [PRun], with or without orchestration
      (reactions included): once the orchestration stops, the rewinds
      terminate. [rewind_converges_orch]: from [init].

    So every maximal extended run is finite and ends with every fiber back
    in [PRun] in a quiet state: the TLA properties [RSettled] /
    [RConverges] without orchestration. No fairness assumption is needed.
    In TLA weak fairness only rules out a run that stops at a state where
    a step is still enabled; here a maximal run does not stop there, and
    no run is infinite at all.

    Why no fairness is needed: a step of fiber [n] changes nothing that a
    fiber of rank at most that of [n] reads, other than [n] itself. Its
    own core steps keep the other fibers of rank at most its own, their
    targets and their measures ([TermWF.muW_other]); an undo of a provide
    item withdraws a binding, and the fibers whose targets read it declare
    its key, so they are above [n]. The steps of the rewind that only
    replace [n]'s record ([es_done], [es_resume], [es_deeper],
    [es_unloaded]) keep the bindings and the other fibers. The measure is
    [Phi]: for each rank, the list of the [nuE] of the fibers of that
    rank, in name order, ordered by [ListDec ltE]; ranks are compared
    lexicographically from the lowest ([lexG], as in [TermWF]). A step of
    [n] keeps the lists of the ranks below [n]'s, replaces [n]'s entry in
    its rank by a smaller one or deletes it, and may change the ranks
    above arbitrarily ([phi_drop]). [nuE] is a triple (class, D, m),
    ordered lexicographically ([ltE]), with [D] the number of declared
    keys of the fiber's current component and [m] a [TermWF.M]:
    - [PRun], with the target differing from the view in a load or an
      active fiber ([atv], the only time [es_rewind] is enabled):
      [(3, 0, muW)];
    - [PRew]: [(2, 0, muW)]: the fiber unloads, so [muW] counts its items
      with [Termination.Wt] (a spawn item of a child not yet disposed
      weighs 2), and [es_undo] and [es_retire] lower it as in [TermWF];
    - [PWait]: [(1, D, (1, PDone, 0))];
    - [PGive]: [(1, D, (0, PDone, |acc|))];
    - [PRun] otherwise: [(0, 0, muW)].
    A core step of a running fiber lowers [muW] and never turns [atv] on
    ([atv_own]); [es_deeper] lowers [D] ([Rewind.deeper_progress]), so the
    cycle [PWait -> PGive -> PWait] is paid for by [D]; [es_resume] lands
    in [PRun] with the target equal to the view, class 0; a new rewind
    needs a new change of the target, which only a step of a fiber below
    can bring, and that lowers [Phi] at a lower rank.

    Hypotheses: a rank with a bound, as in [TermWF] (no [HK]), the
    table hypotheses [Hdeps], [Hprovs], [Hbody] ([Hbody] keeps [TInvW]
    across the swaps), and [Hrank_drop]: dropping declared keys keeps the
    rank, so a fiber stays in its rank while it waits on a smaller
    component. [drop c ks] provides and spawns what [c] does, so it is
    [Above]-below exactly what [c] is below; a rank measured from the top
    ([Rb] minus the length of the longest [Above] chain upwards) satisfies
    [Hrank] and [Hrank_drop] together. No [Total], no [NoSpawn]. No
    axioms.

    The version of 2026-12-27 before this one covered only rewinds of
    fibers that provide nothing: their measure sat outside the ranks, and
    it needed [NoSpawnLeaf] and no reactions of such fibers before the
    run. Ranking every fiber's entry removes all three restrictions.

    Not covered: an orchestration that never stops (inserts, disposals
    and restarts can go on for ever). *)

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
  Local Notation TInvW := (TInvW K_eq_dec Σ prog).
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
  Hypothesis Hrank_drop : forall c ks, rank (drop c ks) = rank c.

  Local Notation EStep := (EStep K_eq_dec Σ prog drop false).
  Local Notation PhI := (Rewind.PhI Σ prog drop).
  Local Notation frank f := (rank (fcomp f)).

  Lemma rcinv_tw Kb γ : RCInv K_eq_dec Σ prog Kb γ -> TInvW γ.
  Proof. intros R; destruct (rc_cinv K_eq_dec Σ prog Kb γ R) as [T _ _]; exact T. Qed.

  (** ** What a step of [n] changes

      [EffW]: [Termination.Effects] with [n]'s component free to change
      within its rank. Every extended step of [n] has it ([ext_effw]). *)
  Definition EffW (γ γ' : State) n (fn : Fiber) : Prop :=
    (forall x fx, x <> n -> fibers γ x = Some fx ->
       fibers γ' x = Some fx \/
       (fibers γ' x = Some (mkFiber Σ (fcomp fx) (parent fx) true (life fx)) /\
        In (USpawn Σ x) (acc_of (life fn)))) /\
    (forall x fx', fibers γ x = None -> fibers γ' x = Some fx' ->
       x = next γ /\ SpawnIn Σ (fcomp fx') (cbody (fcomp fn))) /\
    (forall fn', fibers γ' n = Some fn' -> frank fn' = frank fn /\ disposed fn' = disposed fn) /\
    (fibers γ' n = None -> disposed fn = true) /\
    BindsOK K_eq_dec Σ prog γ γ' fn.

  Lemma eff_effw γ γ' n fn : Effects K_eq_dec Σ prog γ γ' n fn -> EffW γ γ' n fn.
  Proof.
    intros (E1 & E2 & E3 & E5 & EB); split; [exact E1|]; split.
    - exact E2.
    - split; [intros fn' H; destruct (E3 fn' H) as [-> ->]; auto | split; assumption].
  Qed.

  (** A step that replaces only [n]'s record, within its rank. *)
  Lemma effw_only γ γ' n fn : fibers γ n = Some fn ->
    (forall m, m <> n -> fibers γ' m = fibers γ m) -> (forall k, binds γ' k = binds γ k) ->
    (forall g, fibers γ' n = Some g -> frank g = frank fn /\ disposed g = disposed fn) ->
    fibers γ' n <> None -> EffW γ γ' n fn.
  Proof.
    intros Hn F B G Nn; split; [|split; [|split; [exact G|split]]].
    - intros x fx Hx Hfx; left; rewrite (F x Hx); exact Hfx.
    - intros x fx' Hx Hx'; destruct (Nat.eq_dec x n) as [->|Hne]; [congruence|].
      rewrite (F x Hne) in Hx'; congruence.
    - intros E; contradiction.
    - intros k; left; apply B.
  Qed.

  Lemma ew_lower γ γ' n fn x fx : TInvW γ -> EffW γ γ' n fn -> fibers γ n = Some fn ->
    x <> n -> fibers γ x = Some fx -> frank fx <= frank fn -> fibers γ' x = Some fx.
  Proof.
    intros I [E1 _] Hn Hxn Hx Hr.
    destruct (E1 x fx Hxn Hx) as [H|[_ Hin]]; [exact H|].
    pose proof (child_rank_w K_eq_dec Σ prog rank Hrank γ n fn x fx I Hn Hin Hx); lia.
  Qed.

  Lemma ew_visible γ γ' n fn c k : TInvW γ -> EffW γ γ' n fn -> fibers γ n = Some fn ->
    In k (cdeps c) -> rank c <= frank fn -> visible Σ γ' k = visible Σ γ k.
  Proof.
    intros I EF Hn Hk Hr.
    pose proof EF as (_ & _ & _ & _ & EB).
    pose proof (tw_wf _ _ _ _ I) as W.
    assert (PR : forall fo, kmem K_eq_dec k (fprovs Σ prog fo) = true -> frank fo < rank c).
    { intros fo Hko; apply Hrank; left; exists k; split; [exact (kmem_In K_eq_dec k _ Hko) | exact Hk]. }
    assert (Owner : forall b, binds γ k = Some b -> fibers γ' (owner b) = fibers γ (owner b)).
    { intros b Hb.
      destruct (wf_bind K_eq_dec Σ prog γ W k b Hb) as (fo & Ho & _ & Hko & _).
      assert (Hon : owner b <> n).
      { intros Heq; rewrite Heq, Hn in Ho; injection Ho as <-; pose proof (PR fn Hko); lia. }
      pose proof (PR fo Hko).
      rewrite Ho; exact (ew_lower γ γ' n fn (owner b) fo I EF Hn Hon Ho ltac:(lia)). }
    destruct (EB k) as [Eq|[(b & b' & Hb & Hb' & Hp & Ho)|Hkm]].
    - unfold visible; rewrite Eq.
      destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
      rewrite (Owner b eq_refl); reflexivity.
    - unfold visible; rewrite Hb, Hb', Ho, Hp, (Owner b Hb); reflexivity.
    - pose proof (PR fn Hkm); lia.
  Qed.

  Lemma ew_resolve γ γ' n fn c : TInvW γ -> EffW γ γ' n fn -> fibers γ n = Some fn ->
    rank c <= frank fn -> resolve Σ γ' (cdeps c) = resolve Σ γ (cdeps c).
  Proof.
    intros I EF Hn Hr; apply resolve_stable; intros k Hk; exact (ew_visible γ γ' n fn c k I EF Hn Hk Hr).
  Qed.

  Lemma ew_target γ γ' n fn m fm fm' : TInvW γ -> EffW γ γ' n fn -> fibers γ n = Some fn ->
    fibers γ m = Some fm -> fibers γ' m = Some fm' -> fcomp fm' = fcomp fm -> disposed fm' = disposed fm ->
    frank fm <= frank fn -> target γ' m = target γ m.
  Proof.
    intros I EF Hn Hm Hm' Hc Hd Hr; unfold Calculus.target; rewrite Hm, Hm', Hd, Hc.
    destruct (disposed fm); [reflexivity | exact (ew_resolve γ γ' n fn _ I EF Hn Hr)].
  Qed.

  Local Notation M := (@TermWF.M K Σ C).
  Local Notation ltM := (@TermWF.ltM K Σ C).
  Local Notation muW := (TermWF.muW K_eq_dec Σ prog).

  (** The other fibers of rank at most [n]'s keep their record, target and
      core measure ([TermWF.muW_other], for [EffW]). *)
  Lemma ew_other γ γ' n fn m fm : TInvW γ -> EffW γ γ' n fn -> fibers γ n = Some fn ->
    m <> n -> fibers γ m = Some fm -> frank fm <= frank fn ->
    fibers γ' m = Some fm /\ target γ' m = target γ m /\ muW γ' m fm = muW γ m fm.
  Proof.
    intros I EF Hn Hmn Hm Hr.
    pose proof (ew_lower γ γ' n fn m fm I EF Hn Hmn Hm Hr) as Hm'.
    pose proof (ew_target γ γ' n fn m fm fm I EF Hn Hm Hm' eq_refl eq_refl Hr) as Ht.
    split; [exact Hm'|]; split; [exact Ht|].
    assert (Hfl : forall x, In (USpawn Σ x) (acc_of (life fm)) ->
              Termination.childflag Σ γ' x = Termination.childflag Σ γ x).
    { intros x Hx; destruct EF as (E1 & E2 & E3 & E5 & _).
      unfold Termination.childflag.
      destruct (fibers γ x) as [fx|] eqn:Hfx.
      - destruct (Nat.eq_dec x n) as [->|Hxn].
        + rewrite Hn in Hfx; injection Hfx as <-.
          destruct (fibers γ' n) as [fn'|] eqn:Hn'.
          * destruct (E3 fn' eq_refl) as [_ ->]; reflexivity.
          * rewrite (E5 eq_refl); reflexivity.
        + destruct (E1 x fx Hxn Hfx) as [->|[_ Hinn]]; [reflexivity|].
          exfalso.
          pose proof (tw_so _ _ _ _ I m fm x fx Hm Hx Hfx) as P1.
          pose proof (tw_so _ _ _ _ I n fn x fx Hn Hinn Hfx) as P2.
          congruence.
      - destruct (fibers γ' x) as [fx'|] eqn:Hfx'; [|reflexivity].
        destruct (E2 x fx' Hfx Hfx') as [Hxe _].
        pose proof (wf_spawn_lt K_eq_dec Σ prog γ (tw_wf _ _ _ _ I) m fm x Hm Hx); lia. }
    unfold TermWF.muW.
    assert (Ti : forall w, target_is γ' m w = target_is γ m w)
      by (intros w; unfold Calculus.target_is; rewrite Ht; reflexivity).
    destruct (life fm) as [[e|]|P acc w|acc w|acc w z] eqn:Hl.
    - reflexivity.
    - rewrite Ht; reflexivity.
    - rewrite Ti; reflexivity.
    - rewrite Ti, (Wt_ext Σ γ γ' acc); [reflexivity|].
      intros x Hx; apply Hfl; exact Hx.
    - rewrite Ht, (Wt_ext Σ γ γ' acc); [reflexivity|].
      intros x Hx; apply Hfl; exact Hx.
  Qed.


  (** What a fiber's own life can become in one lifecycle step. *)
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

  Definition Dn (f : Fiber) : nat := length (cdeps (fcomp f)).

  (** The measure of a fiber: a class, a number of declared keys, and a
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
    | PRew _ => (2, 0, muW γ n f)
    | PWait _ _ => (1, Dn f, (1, PDone, 0))
    | PGive _ => (1, Dn f, (0, PDone, length (acc_of (life f))))
    end.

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

  (** ** The measure, rank by rank *)
  Definition contribE (γ : State) (ph : @Ph K C) (r m : nat) : list Ent :=
    match fibers γ m with
    | Some f => if Nat.eqb (frank f) r then [nuE (ph m) γ m f] else []
    | None => []
    end.
  Definition Phi (γ : State) (ph : @Ph K C) (r : nat) : list Ent := flat_map (contribE γ ph r) (names Σ γ).

  Lemma Phi_ext γ ph r N : WF γ -> next γ <= N -> Phi γ ph r = flat_map (contribE γ ph r) (seq 0 N).
  Proof. intros W HN; apply (fm_ext _ γ N W HN); intros x E; unfold contribE; rewrite E; reflexivity. Qed.

  Lemma nu_eq x (γ γ' : State) m (fm : Fiber) :
    target γ' m = target γ m -> muW γ' m fm = muW γ m fm -> nuE x γ' m fm = nuE x γ m fm.
  Proof.
    intros Ht Hm; destruct x; cbn [nuE]; try reflexivity.
    assert (Ti : forall w, target_is γ' m w = target_is γ m w) by (intros w; unfold Calculus.target_is; rewrite Ht; reflexivity).
    - rewrite Hm; unfold atv; destruct (life fm); rewrite ?Ti; reflexivity.
    - rewrite Hm; reflexivity.
  Qed.

  (** A step of [n] with [EffW] that keeps every other phase and lowers
      [n]'s entry lowers [Phi]: the ranks below [n]'s keep their lists,
      [n]'s rank loses or lowers [n]'s entry only. *)
  Theorem phi_drop γ ph γ' ph' n fn :
    TInvW γ -> WF γ' -> EffW γ γ' n fn -> fibers γ n = Some fn ->
    (forall m, m <> n -> ph' m = ph m) ->
    (forall fn', fibers γ' n = Some fn' -> ltE (nuE (ph' n) γ' n fn') (nuE (ph n) γ n fn)) ->
    lexG ListDecE Rb (Phi γ' ph') (Phi γ ph).
  Proof.
    intros I W' EF Hn Eph Hlt.
    pose proof EF as (E1 & E2 & E3 & _ & _).
    pose proof (tw_wf _ _ _ _ I) as W.
    set (r0 := frank fn).
    assert (P1 : forall r, r <= r0 -> forall m, (m <> n \/ r < r0) -> contribE γ' ph' r m = contribE γ ph r m).
    { intros r Hr m Hc; unfold contribE.
      destruct (Nat.eq_dec m n) as [->|Hmn].
      - destruct Hc as [Hc|Hc]; [contradiction|].
        rewrite Hn.
        destruct (fibers γ' n) as [fn'|] eqn:Hn'.
        + destruct (E3 fn' eq_refl) as [Hr' _]; rewrite Hr'.
          destruct (Nat.eqb_spec (frank fn) r); [subst r0; lia | reflexivity].
        + destruct (Nat.eqb_spec (frank fn) r); [subst r0; lia | reflexivity].
      - destruct (fibers γ m) as [fm|] eqn:Hm.
        + destruct (Compare_dec.le_lt_dec (frank fm) r0) as [Hle|Hgt].
          * destruct (ew_other γ γ' n fn m fm I EF Hn Hmn Hm Hle) as (Hm' & Ht & Hmu).
            rewrite Hm', (Eph m Hmn), (nu_eq _ γ γ' m fm Ht Hmu); reflexivity.
          * destruct (E1 m fm Hmn Hm) as [Hm'|[Hm' _]]; rewrite Hm'; cbn [Calculus.comp];
              (destruct (Nat.eqb_spec (frank fm) r); [subst r0; lia | reflexivity]).
        + destruct (fibers γ' m) as [fm'|] eqn:Hm'; [|reflexivity].
          destruct (E2 m fm' Hm Hm') as [_ HS].
          assert (frank fn < frank fm') by (apply Hrank; right; left; exact HS).
          destruct (Nat.eqb_spec (frank fm') r); [subst r0; lia | reflexivity]. }
    set (N := next γ + next γ').
    exists r0; split; [apply Hbnd|]; split.
    - intros i Hi.
      rewrite (Phi_ext γ' ph' i N W') by lia; rewrite (Phi_ext γ ph i N W) by lia.
      apply fm_ext_in; intros m _; apply P1; [lia | right; exact Hi].
    - rewrite (Phi_ext γ' ph' r0 N W') by lia; rewrite (Phi_ext γ ph r0 N W) by lia.
      apply (flat_map_ld _ _ _ _ n).
      + apply seq_NoDup.
      + apply in_seq; pose proof (wf_names K_eq_dec Σ prog γ W n fn Hn); lia.
      + intros m _ Hmn; apply P1; [lia | left; exact Hmn].
      + exists (nuE (ph n) γ n fn); unfold contribE; rewrite Hn; subst r0; rewrite Nat.eqb_refl.
        split; [reflexivity|].
        destruct (fibers γ' n) as [fn'|] eqn:Hn'; [|left; reflexivity].
        right; exists (nuE (ph' n) γ' n fn').
        destruct (E3 fn' eq_refl) as [Hr' _]; rewrite Hr', Nat.eqb_refl.
        split; [exact (Hlt fn' eq_refl) | reflexivity].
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

  (** A fiber's own core step does not make it able to rewind. *)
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

  Lemma core_effw γ γ' n ℓ fn : TInvW γ -> In ℓ (lifecycle_labels n) -> step γ ℓ = Some γ' ->
    fibers γ n = Some fn -> EffW γ γ' n fn.
  Proof. intros T Hin H Hn; exact (eff_effw _ _ _ _ (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn T Hin H Hn)). Qed.

  Lemma relife_effw γ n f l : fibers γ n = Some f -> EffW γ (set_life Σ γ n f l) n f.
  Proof. intros Hn; exact (eff_effw _ _ _ _ (effects_relife K_eq_dec Σ prog γ γ n f l Hn eq_refl (fun k => or_introl eq_refl))). Qed.

  Lemma setf_effw γ n f g : fibers γ n = Some f -> frank g = frank f -> disposed g = disposed f ->
    EffW γ (set_fiber Σ γ n g) n f.
  Proof.
    intros Hn Hr Hd; apply effw_only; [exact Hn | | intros k; reflexivity | |].
    - intros m Hm; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
    - intros g' E; cbn in E; unfold fupd in E; rewrite Nat.eqb_refl in E; injection E as <-; auto.
    - cbn; unfold fupd; rewrite Nat.eqb_refl; discriminate.
  Qed.

  Theorem ext_drop γ ph γ' ph' : TInvW γ -> PhI γ ph -> EStep γ ph γ' ph' ->
    lexG ListDecE Rb (Phi γ' ph') (Phi γ ph).
  Proof.
    intros T PI S.
    pose proof (tw_wf _ _ _ _ T) as W.
    destruct (ext_wf_step K_eq_dec Σ prog drop Hdeps Hprovs Hbody false γ ph γ' ph' W PI S) as [W' _].
    pose proof (ph_f _ _ _ _ _ PI) as F.
    destruct S as [γ ph n ℓ γ' Hp Hin H|γ ph ℓ γ' Hf Ho H|γ ph n f ks γ' Hn Hp Hpar Hpv HS
                  |γ ph n γ' Hp H|γ ph n ks γ' Hp H|γ ph n f ks acc w P Hn Hp Hlife HKp Htr
                  |γ ph n f c ks P acc w t Hn Hp Hlife Hd Hr Hw|γ ph n c ks γ' Hp HS|γ ph n f c ks ks' acc w P Hn Hp Hc Hlife HKp Hne Hnew Htr|γ ph n c γ1 f1 Hp H H1|γ ph n ks γ' Hp H].
    - (* a core lifecycle step of a running fiber *)
      destruct (fibers γ n) as [fn|] eqn:Hn.
      2: { rewrite (step_absent K_eq_dec Σ prog γ n ℓ Hn Hin) in H; discriminate. }
      pose proof (lstep_effects_w K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn T Hin H Hn) as EF.
      apply (phi_drop γ ph γ' ph n fn T W' (eff_effw _ _ _ _ EF) Hn (fun _ _ => eq_refl)).
      intros fn' Hn'; rewrite Hp; cbn [nuE].
      pose proof (muW_drop K_eq_dec Σ prog rank Hrank γ γ' n ℓ fn T Hin H Hn fn' Hn') as Hd.
      pose proof EF as (_ & _ & E3 & _ & _).
      destruct (E3 fn' Hn') as [Hc Hdi].
      pose proof (target_stable_w K_eq_dec Σ prog rank Hrank γ γ' n fn n fn fn' T EF Hn Hn Hn' Hc Hdi (le_n _)) as Ht.
      pose proof (atv_own γ γ' n ℓ fn fn' Hin H Hn Hn' Ht) as Ha.
      destruct (atv γ n fn) eqn:Ea; [destruct (atv γ' n fn')|rewrite (Ha eq_refl)].
      + apply lte_m; exact Hd.
      + apply lte_cls; lia.
      + apply lte_m; exact Hd.
    - discriminate.
    - (* es_rewind *)
      assert (EF : EffW γ γ' n f).
      { destruct HS as [H|H]; [exact (core_effw γ γ' n (LDivert n) f T ltac:(cbn; tauto) H Hn)
                              | exact (core_effw γ γ' n (LLeave n) f T ltac:(cbn; tauto) H Hn)]. }
      assert (Sh : exists acc w, γ' = set_life Σ γ n f (Unloading Σ acc w None) /\ atv γ n f = true).
      { destruct HS as [H|H].
        - destruct (divert_shape K_eq_dec Σ prog γ γ' n f H Hn) as (P & acc & w & Hlf & ->).
          exists acc, w; split; [reflexivity|].
          unfold atv; rewrite Hlf, (divert_tis _ _ n f P acc w H Hn Hlf); reflexivity.
        - destruct (leave_shape K_eq_dec Σ prog γ γ' n f H Hn) as (acc & w & Hlf & ->).
          exists acc, w; split; [reflexivity|].
          unfold atv; rewrite Hlf, (leave_tis _ _ n f acc w H Hn Hlf); reflexivity. }
      destruct Sh as (acc & w & -> & Ha).
      apply (phi_drop γ ph _ _ n f T W' EF Hn (fun m Hm => phset_ne ph n _ m Hm)).
      intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-.
      rewrite phset_eq, Hp; cbn [nuE]; rewrite Ha; apply lte_cls; lia.
    - (* es_undo *)
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      pose proof (core_effw γ γ' n (LUndo n) f T ltac:(cbn; tauto) H Hn) as EF.
      destruct (undo_shape K_eq_dec Σ prog γ γ' n f H Hn) as (u & acc & w & z & Hlf & Hn' & _).
      apply (phi_drop γ ph γ' ph n f T W' EF Hn (fun _ _ => eq_refl)).
      intros fn' E; rewrite Hn' in E; injection E as <-.
      destruct Hp as [[ks Hp]|[c Hp]]; rewrite Hp; cbn [nuE].
      + apply lte_m; exact (muW_drop K_eq_dec Σ prog rank Hrank γ γ' n (LUndo n) f T ltac:(cbn; tauto) H Hn _ Hn').
      + cbn [acc_of life]; unfold Dn; cbn [Calculus.comp];
          rewrite Hlf; cbn [acc_of length]; apply lte_m, lt_cnt; lia.
    - (* es_rew_unloaded *)
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      pose proof (core_effw γ γ' n (LUnloaded n) f T ltac:(cbn; tauto) H Hn) as EF.
      destruct (unloaded_shape K_eq_dec Σ prog γ γ' n f H Hn) as (w & z & Hlf & ->).
      apply (phi_drop γ ph _ _ n f T W' EF Hn (fun m Hm => phset_ne ph n _ m Hm)).
      intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-.
      rewrite phset_eq, Hp; cbn [nuE]; apply lte_cls; unfold atv; cbn [life]; lia.
    - (* es_done *)
      apply (phi_drop γ ph _ _ n f T W'
               (setf_effw γ n f (mkFiber Σ (drop (fcomp f) ks) (parent f) (disposed f) (Loading Σ P acc (wdrop K_eq_dec ks w)))
                  Hn (Hrank_drop _ _) eq_refl) Hn
               (fun m Hm => phset_ne ph n _ m Hm)).
      intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
      rewrite phset_eq, Hp; cbn [nuE]; apply lte_cls; lia.
    - (* es_resume *)
      assert (Hc : fcomp f = drop c ks).
      { specialize (F n); rewrite Hn, Hp in F; cbn in F.
        destruct F as (f' & P' & acc' & w' & [= <-] & _ & _ & Hc & _); exact Hc. }
      assert (Hrc : rank c = frank f) by (rewrite Hc, Hrank_drop; reflexivity).
      pose proof (setf_effw γ n f (mkFiber Σ c (parent f) false (Loading Σ P acc t)) Hn Hrc (eq_sym Hd)) as EF.
      apply (phi_drop γ ph _ _ n f T W' EF Hn (fun m Hm => phset_ne ph n _ m Hm)).
      intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
      assert (Ht : target (set_fiber Σ γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))) n = Some t).
      { unfold Calculus.target; cbn; unfold fupd; rewrite Nat.eqb_refl; cbn [Calculus.disposed Calculus.comp].
        rewrite (ew_resolve γ _ n f c T EF Hn (Nat.eq_le_incl _ _ Hrc)); exact Hr. }
      assert (Ti : target_is (set_fiber Σ γ n (mkFiber Σ c (parent f) false (Loading Σ P acc t))) n t = true).
      { unfold Calculus.target_is; rewrite Ht; destruct (view_eq_dec _ t t); [reflexivity | contradiction]. }
      rewrite phset_eq, Hp; cbn [nuE]; apply lte_cls; unfold atv; cbn [life]; rewrite Ti; cbn; lia.
    - (* es_give *)
      specialize (F n); rewrite Hp in F; cbn in F.
      destruct F as (f & P & acc & w & Hn & _ & _ & Hc & Hlf & _).
      assert (E : γ' = set_life Σ γ n f (Unloading Σ acc w None)).
      { destruct HS as [H|H].
        - destruct (restart_shape K_eq_dec Σ prog γ γ' n H) as (f0 & acc0 & w0 & Hn0 & _ & (P0 & Hl0) & ->).
          rewrite Hn in Hn0; injection Hn0 as <-.
          destruct Hl0 as [Hl0|Hl0]; rewrite Hlf in Hl0; [injection Hl0 as _ <- <-; reflexivity | discriminate].
        - destruct (divert_shape K_eq_dec Σ prog γ γ' n f H Hn) as (P0 & acc0 & w0 & Hl0 & ->).
          rewrite Hlf in Hl0; injection Hl0 as _ <- <-; reflexivity. }
      subst γ'.
      apply (phi_drop γ ph _ _ n f T W' (relife_effw γ n f _ Hn) Hn (fun m Hm => phset_ne ph n _ m Hm)).
      intros fn' Hn'; rewrite fibers_set_life, Nat.eqb_refl in Hn'; injection Hn' as <-.
      rewrite phset_eq, Hp; cbn [nuE]; unfold Dn; cbn [Calculus.comp]; apply lte_m, lt_lvl; lia.
    - (* es_deeper *)
      assert (Hrc : rank (drop c (ks ++ ks')) = frank f) by (rewrite Hc, !Hrank_drop; reflexivity).
      apply (phi_drop γ ph _ _ n f T W' (setf_effw γ n f (mkFiber Σ (drop c (ks ++ ks')) (parent f) (disposed f) (Loading Σ P acc (wdrop K_eq_dec ks' w))) Hn Hrc eq_refl) Hn (fun m Hm => phset_ne ph n _ m Hm)).
      intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
      rewrite phset_eq, Hp; cbn [nuE]; unfold Dn; cbn [Calculus.comp]; rewrite Hc.
      destruct (deeper_progress K_eq_dec Σ prog drop Hdeps c ks ks' Hne Hnew) as [Hlt _].
      apply lte_dn; exact Hlt.
    - (* es_unloaded *)
      specialize (F n); rewrite Hp in F; cbn in F.
      destruct F as (f & ks & acc & w & z & Hn & _ & Hc & Hlf & _ & _).
      destruct (unloaded_shape K_eq_dec Σ prog γ γ1 n f H Hn) as (w0 & z0 & Hl0 & ->).
      rewrite Hlf in Hl0; injection Hl0 as -> <- <-.
      rewrite fibers_set_life, Nat.eqb_refl in H1; injection H1 as <-.
      assert (Hrc : rank c = frank f) by (rewrite Hc, Hrank_drop; reflexivity).
      assert (EF : EffW γ (set_fiber Σ (set_life Σ γ n f (Inactive Σ z)) n
                    (mkFiber Σ c (parent f) (disposed f) (Inactive Σ z))) n f).
      { apply effw_only; [exact Hn | | intros k; reflexivity | |].
        - intros m Hm; cbn; unfold fupd; apply Nat.eqb_neq in Hm; rewrite Hm; reflexivity.
        - intros g' E; cbn in E; unfold fupd in E; rewrite Nat.eqb_refl in E; injection E as <-; auto.
        - cbn; unfold fupd; rewrite Nat.eqb_refl; discriminate. }
      apply (phi_drop γ ph _ _ n f T W' EF Hn (fun m Hm => phset_ne ph n _ m Hm)).
      intros fn' Hn'; cbn in Hn'; unfold fupd in Hn'; rewrite Nat.eqb_refl in Hn'; injection Hn' as <-.
      rewrite phset_eq, Hp; cbn [nuE]; apply lte_cls; unfold atv; cbn [life]; lia.
    - (* es_retire *)
      destruct (fibers γ n) as [f|] eqn:Hn.
      2: { cbn [Calculus.step] in H; rewrite Hn in H; discriminate. }
      pose proof (core_effw γ γ' n (LRetireChild n) f T ltac:(cbn; tauto) H Hn) as EF.
      apply (phi_drop γ ph γ' ph n f T W' EF Hn (fun _ _ => eq_refl)).
      intros fn' Hn'; rewrite Hp; cbn [nuE]; apply lte_m.
      exact (muW_drop K_eq_dec Σ prog rank Hrank γ γ' n (LRetireChild n) f T ltac:(cbn; tauto) H Hn _ Hn').
  Qed.

  (** ** Termination: there is no infinite extended run *)
  Definition ERel (s' s : State * @Ph K C) : Prop :=
    TInvW (fst s) /\ PhI (fst s) (snd s) /\ EStep (fst s) (snd s) (fst s') (snd s').

  (** Every extended run without orchestration is finite: from a [TInvW]
      state with [PhI], every sequence of extended steps stops. No
      fairness is needed. *)
  Theorem rewind_terminates γ ph : Acc ERel (γ, ph).
  Proof.
    assert (G : forall v, Acc (lexG ListDecE Rb) v -> forall γ ph, (forall r, Phi γ ph r = v r) -> Acc ERel (γ, ph)).
    { intros v Hv; induction Hv as [v _ IHv].
      intros γ0 ph0 Ev; constructor; intros [γ1 ph1] (T & PI & S); cbn [fst snd] in *.
      apply (IHv (Phi γ1 ph1)); [| intros; reflexivity].
      destruct (ext_drop γ0 ph0 γ1 ph1 T PI S) as (r & Hr & Heq & Hlt).
      exists r; split; [exact Hr|]; split; [intros i Hi; rewrite <- Ev; apply Heq; exact Hi | rewrite <- Ev; exact Hlt]. }
    exact (G (Phi γ ph) (lexG_wf _ (listdec_wf _ ltE_wf) Rb _) γ ph (fun _ => eq_refl)).
  Qed.

  Corollary rewind_no_infinite γ ph :
    TInvW γ -> PhI γ ph ->
    ~ exists g : nat -> State * @Ph K C, g 0 = (γ, ph) /\
        forall i, EStep (fst (g i)) (snd (g i)) (fst (g (S i))) (snd (g (S i))).
  Proof.
    intros T0 PI (g & G0 & Gs).
    assert (Inv : forall i, TInvW (fst (g i)) /\ PhI (fst (g i)) (snd (g i))).
    { induction i as [|i [Ti Pi]]; [rewrite G0; auto|].
      exact (ext_tinvw K_eq_dec Σ prog drop Hdeps Hprovs Hbody false _ _ _ _ Ti Pi (Gs i)). }
    assert (A : forall x, Acc ERel x -> forall i, g i = x -> False).
    { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
      refine (IHx (g (S i)) _ (S i) eq_refl).
      rewrite <- Ei; split; [exact (proj1 (Inv i))|]; split; [exact (proj2 (Inv i)) | exact (Gs i)]. }
    exact (A (γ, ph) (rewind_terminates γ ph) 0 G0).
  Qed.

  (** ** Where a run stops, every fiber is back in [PRun] and the state is quiet *)
  Lemma undo_exists γ m f u acc w z :
    fibers γ m = Some f -> life f = Unloading Σ (u :: acc) w z ->
    (forall x, ~ In (USpawn Σ x) (u :: acc)) -> NoUP Σ (u :: acc) ->
    exists γ', step γ (LUndo m) = Some γ'.
  Proof.
    intros Hn Hl Hns NP.
    cbn [Calculus.step]; rewrite Hn, Hl, (held_noprov Σ γ m (u :: acc) NP).
    destruct u as [k p t g|k p|x].
    - unfold undo_step; destruct (binds γ k) as [b|]; [destruct (Nat.eqb (pid b) p)|]; eauto.
    - exfalso; exact (NP k p (or_introl eq_refl)).
    - exfalso; exact (Hns x (or_introl eq_refl)).
  Qed.

  Theorem rewind_stuck γ ph :
    TInvW γ -> PhI γ ph -> (forall γ' ph', ~ EStep γ ph γ' ph') ->
    AllRun ph /\ quiet K_eq_dec Σ prog γ.
  Proof.
    intros T PI Hs.
    pose proof (tw_wf _ _ _ _ T) as W.
    (* no fiber waits or gives up: each of them has a step *)
    assert (N : forall m, ~ WG (ph m)).
    { intros m; pose proof (ph_f _ _ _ _ _ PI m) as F.
      destruct (ph m) as [|ks|c ks|c] eqn:Hp; cbn [WG]; [tauto|tauto| |]; intros _; cbn in F.
      - destruct F as (f & P & acc & w & Hn & _ & _ & _ & Hl & _).
        assert (H : step γ (ORestart m) = Some (set_life Σ γ m f (Unloading Σ acc w None)) \/
                    step γ (LDivert m) = Some (set_life Σ γ m f (Unloading Σ acc w None))).
        { destruct (disposed f) eqn:Hd; [right|left]; cbn [Calculus.step]; rewrite Hn; [|rewrite Hd]; rewrite Hl;
            [|reflexivity].
          unfold Calculus.target_is, Calculus.target; rewrite Hn, Hd; reflexivity. }
        exact (Hs _ _ (es_give K_eq_dec Σ prog drop false γ ph m c ks _ Hp H)).
      - destruct F as (f & ks & acc & w & z & Hn & _ & Hc & Hl & Hns & _ & NU).
        destruct acc as [|u acc].
        + assert (H : step γ (LUnloaded m) = Some (set_life Σ γ m f (Inactive Σ z))) by
            (cbn [Calculus.step]; rewrite Hn, Hl; reflexivity).
          refine (Hs _ _ (es_unloaded _ _ _ _ _ γ ph m c _ (mkFiber Σ (fcomp f) (parent f) (disposed f) (Inactive Σ z)) Hp H _)).
          rewrite fibers_set_life, Nat.eqb_refl; reflexivity.
        + destruct (undo_exists γ m f u acc w z Hn Hl Hns NU) as (γ' & H).
          exact (Hs γ' ph (es_undo K_eq_dec Σ prog drop false γ ph m γ' (or_intror (ex_intro _ c Hp)) H)). }
    (* so every core lifecycle step would be an extended step *)
    assert (Q : quiet K_eq_dec Σ prog γ).
    { intros n ℓ Hin; destruct (step γ ℓ) as [γ'|] eqn:E; [|reflexivity].
      exfalso; destruct (lift_step K_eq_dec Σ prog drop γ ph ℓ γ' PI N (ex_intro _ n Hin) E) as (ph1 & S1 & _).
      exact (Hs γ' ph1 S1). }
    split; [|exact Q].
    pose proof (quiet_settled_r K_eq_dec Σ prog rank γ Hrank W (tw_inv2 _ _ _ _ T) Q) as St.
    intros m; destruct (ph m) as [|ks|c ks|c] eqn:E.
    - reflexivity.
    - pose proof (ph_f _ _ _ _ _ PI m) as F; rewrite E in F; cbn in F.
      destruct F as (f & acc & w & Hm & _ & _ & Hl).
      pose proof (St m f Hm) as S; unfold settled_fiber in S; rewrite Hl in S; contradiction.
    - exfalso; apply (N m); rewrite E; exact I.
    - exfalso; apply (N m); rewrite E; exact I.
  Qed.

  (** From every state an extended run reaches from a [TInvW] start in
      [PRun], with or without orchestration (reactions included): no
      infinite run without orchestration, and every such run that cannot
      go on has every fiber back in [PRun] in a quiet state. *)
  Corollary rewind_converges b γ0 γ ph :
    TInvW γ0 -> ERun K_eq_dec Σ prog drop b γ0 (fun _ => PRun) γ ph ->
    (~ exists g : nat -> State * @Ph K C, g 0 = (γ, ph) /\
         forall i, EStep (fst (g i)) (snd (g i)) (fst (g (S i))) (snd (g (S i)))) /\
    ((forall γ' ph', ~ EStep γ ph γ' ph') -> AllRun ph /\ quiet K_eq_dec Σ prog γ).
  Proof.
    intros T0 R.
    destruct (ext_tinvw_run K_eq_dec Σ prog drop Hdeps Hprovs Hbody b γ0 _ γ ph T0 (phi_init Σ prog drop γ0) R) as [Tg PI].
    split; [exact (rewind_no_infinite γ ph Tg PI) | exact (rewind_stuck γ ph Tg PI)].
  Qed.

  (** From every state an extended run from [init] reaches, any
      orchestration and reactions included: once the orchestration
      stops, the rewinds terminate and settle. *)
  Corollary rewind_converges_orch γ ph :
    ERun K_eq_dec Σ prog drop true (@init K Σ C) (fun _ => PRun) γ ph ->
    (~ exists g : nat -> State * @Ph K C, g 0 = (γ, ph) /\
         forall i, EStep (fst (g i)) (snd (g i)) (fst (g (S i))) (snd (g (S i)))) /\
    ((forall γ' ph', ~ EStep γ ph γ' ph') -> AllRun ph /\ quiet K_eq_dec Σ prog γ).
  Proof. exact (rewind_converges true _ γ ph (tinvw_init K_eq_dec Σ prog)). Qed.

End RewindTerm.

Print Assumptions rewind_terminates.
Print Assumptions rewind_stuck.
Print Assumptions rewind_converges.
Print Assumptions rewind_converges_orch.
