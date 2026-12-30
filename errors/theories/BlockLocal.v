(** * Only the block moves (edsl/PARTS.md, P-3)

    A block ([part]) is a child fiber with dependencies of its own. When
    the provider of such a dependency is disposed, restarted or reset, or
    a new one is inserted, the block is torn down and rebuilt; the outer
    plugin and its other blocks should not notice. This is a corollary of
    L1 ([Reach.reach_L1_reachable]): the work is to bound the reach.

    - [kid_reachable]: at a reachable state the component of a child is one
      its parent's component spawns, in its program or as a handler
      ([Spawns]). So the "every child" edge of the reach stays among
      components a reached component may spawn;
    - [Sealed γ1 U]: a set [U] of components closed under [Spawns] whose
      provided keys are declared, among the fibers present at [γ1], by
      members of [U] only; [cone_sealed]: a reach that starts in [U] stays
      in [U];
    - [sealed_frozen]: from a settled reachable state, an input at a fiber
      of [U] leaves every fiber outside [U] as it was, record (undo list
      and view included) and target, along every run of lifecycle steps,
      and no lifecycle rule applies to it;
    - [block_local]: the case of blocks. [c0] is the component the input
      acts on, [Bk] the blocks. If whatever depends on a key of [c0] (or
      of what [c0] spawns) is one of the blocks (or of what [c0] spawns),
      and the blocks provide nothing, then only [c0], the blocks and what
      they spawn move;
    - [outer_local]: the outer fiber, in particular. That it is not under
      its own block follows from [Acyclic];
    - [late_sealed_frozen]: [sealed_frozen] for the runtime of [LateRef.v].

    The premises are needed ([Example]): an outer plugin that declares the
    key itself is torn down with everything it spawned, and a block that
    provides a key its sibling declares takes the sibling with it.

    What stays is the fiber's record: its life, undo list and view. The
    contents of the environment it provides are a binding, and the block
    writes there; that is what the cell of [#:late] is for.

    A block with a nested block does provide a key, the environment of the
    inner one; [block_local] does not apply, [sealed_frozen] does, with [U]
    holding both. Reactions during the run are not covered
    ([ReachReact.v] has L1 with them); a handler's component counts as
    spawned. Optional dependencies are not in the core calculus as used
    here.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia Relation_Operators.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery
  Progress Termination Confluence Dynamic Summary.
From Cordis Require Reach.
From Cordis Require Import Services.Registry Examples.Basic.
From CordisErr Require Import LateRef.
Import ListNotations.

Section BlockLocal.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Label := (@Label C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation target := (target Σ prog).
  Local Notation Spawns := (Spawns Σ prog).
  Local Notation LRun := (LRun K_eq_dec Σ prog).
  Local Notation Reachable := (Reachable K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation Prov := (Prov Σ prog).
  Local Notation SpawnStar := (Reach.SpawnStar Σ prog).
  Local Notation FeedsS := (Reach.FeedsS Σ prog).
  Local Notation ConeN := (Reach.ConeN Σ prog).
  Local Notation InZ := (Reach.InZ Σ prog).
  Local Notation InputAt := (Reach.InputAt Σ).

  (** ** A child's component is one its parent's component spawns *)
  Definition KidOf (γ : State) : Prop :=
    forall m fm q fq, fibers γ m = Some fm -> parent fm = Some q -> fibers γ q = Some fq ->
      Spawns (fcomp fq) (fcomp fm).

  (** Where a new fiber with a parent comes from. *)
  Lemma new_kid (γ γ' : State) ℓ m fm q :
    WF γ -> Prov γ -> step γ ℓ = Some γ' -> fibers γ m = None -> fibers γ' m = Some fm ->
    parent fm = Some q ->
    exists fq, fibers γ q = Some fq /\ Spawns (fcomp fq) (fcomp fm).
  Proof.
    intros W PV H Hm Hm' Hp.
    assert (Lift0 : forall γ1 n f l, fibers γ n = Some f -> fibers γ1 = fibers γ ->
              fibers (set_life Σ γ1 n f l) m = Some fm -> False).
    { intros γ1 n f l Hn E H1.
      apply fibers_set_life_inv in H1 as [[-> _]|[_ H1]]; [congruence | rewrite E in H1; congruence]. }
    assert (Old : forall n f l c, fibers γ n = Some f -> Spawns (fcomp f) c ->
              fibers (set_life Σ (bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next Σ γ)
                 (Some (mkFiber Σ c (Some n) false (Inactive Σ None)))))) n f l) m = Some fm ->
              exists fq, fibers γ q = Some fq /\ Spawns (fcomp fq) (fcomp fm)).
    { intros n f l c Hn Sp H1.
      apply fibers_set_life_inv in H1 as [[-> _]|[_ H1]]; [congruence|].
      cbn in H1; unfold fupd in H1; destruct (Nat.eqb_spec m (next Σ γ)); [|congruence].
      injection H1 as <-; cbn in Hp |- *; injection Hp as <-; exists f; auto. }
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step] in H.
    - destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      cbn in Hm'; unfold fupd in Hm'.
      destruct (Nat.eqb m (next Σ γ)); [injection Hm' as <-; discriminate Hp | congruence].
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; injection H as <-.
      apply fibers_set_fiber_inv in Hm' as [[-> _]|[_ Hm']]; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      exfalso; eapply Lift0; eauto.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [[z|]| | |]; try discriminate.
      destruct (target γ n); [|discriminate]; injection H as <-.
      exfalso; eapply Lift0; eauto.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ n P w); [|discriminate]; injection H as <-.
      destruct P as [| |k a κ|k s P'|c P']; cbn [load_step] in Hm'.
      + exfalso; eapply Lift0; eauto.
      + exfalso; eapply Lift0; eauto.
      + exfalso; cbv zeta in Hm'.
        repeat match type of Hm' with context [match ?e with _ => _ end] => destruct e end;
          (eapply Lift0; [exact Hn | | exact Hm']; reflexivity).
      + exfalso; cbv zeta in Hm'.
        repeat match type of Hm' with context [match ?e with _ => _ end] => destruct e end;
          (eapply Lift0; [exact Hn | | exact Hm']; reflexivity).
      + destruct (conflict K_eq_dec Σ prog γ c); [exfalso; eapply Lift0; eauto|]; cbv zeta in Hm'.
        refine (Old n f _ c Hn _ Hm'); left.
        pose proof (proj1 (pv_fib _ _ _ PV n f Hn) _ _ _ Hl) as F.
        exact (SpawnIn_Sub Σ c (PSpawn c P') _ F (spi_here Σ c P')).
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [|P acc w| |]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ n w); [discriminate|]; injection H as <-.
      exfalso; eapply Lift0; eauto.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| |acc w|]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ n w); [discriminate|]; injection H as <-.
      exfalso; eapply Lift0; eauto.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z]; try discriminate.
      unheld H.
      destruct (undo_step_shape K_eq_dec Σ γ γ' n f u acc w z H) as (γ1 & -> & E).
      exfalso; eapply Lift0; eauto.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|[k p t g|k p|m0] acc] w z]; try discriminate.
      destruct (fibers γ m0) as [g|] eqn:Hg; [|discriminate].
      match type of H with (if ?b then _ else _) = _ => destruct b end; [discriminate|]; injection H as <-.
      apply fibers_set_fiber_inv in Hm' as [[-> _]|[_ Hm']]; congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|u acc] w z]; try discriminate.
      injection H as <-; exfalso; eapply Lift0; eauto.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [z| | |]; try discriminate.
      match type of H with (if ?b then _ else _) = _ => destruct b end; [|discriminate]; injection H as <-.
      cbn in Hm'; unfold fupd in Hm'; destruct (Nat.eqb m n); congruence.
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| |acc w|]; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp f))) i) as [c|] eqn:Hi; [|discriminate].
      match type of H with (if ?b then _ else _) = _ => destruct b end; [discriminate|]; injection H as <-.
      exact (Old n f _ c Hn (or_intror (nth_error_In _ _ Hi)) Hm').
    - destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|]; try discriminate; injection H as <-;
        exfalso; eapply Lift0; eauto.
  Qed.

  Lemma kid_step (γ γ' : State) ℓ : WF γ -> Prov γ -> KidOf γ -> step γ ℓ = Some γ' -> KidOf γ'.
  Proof.
    intros W PV I H m fm q fq Hm Hp Hq.
    pose proof (preservation K_eq_dec Σ prog γ γ' ℓ W H) as W'.
    assert (Same' : forall x f f', fibers γ x = Some f -> fibers γ' x = Some f' ->
              fcomp f' = fcomp f /\ parent f' = parent f).
    { intros x f f' Hx Hx'; destruct (fiber_step K_eq_dec Σ prog γ γ' ℓ x f f' W H Hx Hx') as (E1 & E2 & _).
      split; congruence. }
    destruct (fibers γ m) as [gm|] eqn:Gm.
    - destruct (Same' m gm fm Gm Hm) as [Ec Ep]; rewrite Ep in Hp; rewrite Ec.
      destruct (wf_parent _ _ _ _ W m gm q Gm Hp) as (gq & Gq & _).
      destruct (Same' q gq fq Gq Hq) as [-> _]; exact (I m gm q gq Gm Hp Gq).
    - destruct (new_kid γ γ' ℓ m fm q W PV H Gm Hm Hp) as (gq & Gq & S).
      destruct (Same' q gq fq Gq Hq) as [-> _]; exact S.
  Qed.

  Lemma kid_run ls : forall γ γ' : State, WF γ -> Prov γ -> KidOf γ ->
    run_labels K_eq_dec Σ prog γ ls = Some γ' -> KidOf γ'.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ γ' W PV I H; cbn in H; [injection H as <-; exact I|].
    destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
    exact (IH γ1 γ' (preservation K_eq_dec Σ prog _ _ _ W Hs) (prov_step K_eq_dec Σ prog _ _ _ W PV Hs)
             (kid_step γ γ1 ℓ W PV I Hs) H).
  Qed.

  Theorem kid_reachable (γ : State) : Reachable γ -> KidOf γ.
  Proof.
    intros [ls Hr]; refine (kid_run ls _ γ (wf_init K_eq_dec Σ prog) (prov_init Σ prog) _ Hr).
    intros m fm q fq Hm; discriminate Hm.
  Qed.

  Lemma reachable_step (γ γ' : State) ℓ : Reachable γ -> step γ ℓ = Some γ' -> Reachable γ'.
  Proof.
    intros [ls Hr] Hs; exists (ls ++ [ℓ]); revert Hr; generalize (@init K Σ C).
    induction ls as [|l ls IH]; intros γ0 Hr; cbn in Hr |- *.
    - injection Hr as ->; rewrite Hs; reflexivity.
    - destruct (step γ0 l) as [γ1|]; [exact (IH γ1 Hr) | discriminate].
  Qed.

  (** ** Sealed sets of components *)
  Record Sealed (γ1 : State) (U : C -> Prop) : Prop := {
    se_spawn : forall c d, U c -> Spawns c d -> U d;
    se_key : forall c k n fn, U c -> In k (cprovs c) ->
      fibers γ1 n = Some fn -> In k (cdeps (fcomp fn)) -> U (fcomp fn)
  }.

  Lemma cone_sealed (γ1 : State) U n0 f0 :
    KidOf γ1 -> WF γ1 -> Sealed γ1 U -> fibers γ1 n0 = Some f0 -> U (fcomp f0) ->
    forall n, ConeN γ1 (eq n0) n -> forall fn, fibers γ1 n = Some fn -> U (fcomp fn).
  Proof.
    intros I W S H0 U0 n Hc.
    induction Hc as [n E|m n fm fn' _ IH Hm Hn F|n m fn' Hn Hp _ IH]; intros fn Hfn.
    - subst n; rewrite H0 in Hfn; injection Hfn as <-; exact U0.
    - destruct F as (e & k & Hs & Hk & Hd); rewrite Hn in Hfn; injection Hfn as <-.
      apply (se_key _ _ S e k n fn'); auto.
      assert (Um := IH fm Hm); clear - S Um Hs.
      induction Hs as [c|c d e Hs IHs Hin]; [exact Um|].
      exact (se_spawn _ _ S d e (IHs Um) (or_introl Hin)).
    - rewrite Hn in Hfn; injection Hfn as <-.
      destruct (wf_parent _ _ _ _ W n fn' m Hn Hp) as (fm & Hm & _).
      exact (se_spawn _ _ S _ _ (IH fm Hm) (I n fn' m fm Hn Hp Hm)).
  Qed.

  Theorem sealed_frozen (γ0 γ1 γ : State) ℓ n0 f0 U n fn :
    Reachable γ0 -> settled Σ prog γ0 -> InputAt γ0 ℓ n0 -> step γ0 ℓ = Some γ1 -> LRun γ1 γ ->
    fibers γ1 n0 = Some f0 -> U (fcomp f0) -> Sealed γ1 U ->
    fibers γ1 n = Some fn -> ~ U (fcomp fn) ->
    fibers γ n = fibers γ0 n /\ target γ n = target γ0 n /\
    forall ℓ', In ℓ' (lifecycle_labels n) -> step γ ℓ' = None.
  Proof.
    intros R St Hi Hs Hr H0 U0 Se Hn Nu.
    pose proof (reachable_step γ0 γ1 ℓ R Hs) as R1.
    apply (Reach.reach_L1_reachable K_eq_dec Σ prog γ0 ℓ n0 γ1 γ n R St Hi Hs Hr).
    intros [Hc|E]; [|congruence].
    exact (Nu (cone_sealed γ1 U n0 f0 (kid_reachable γ1 R1) (summary_wf K_eq_dec Σ prog γ1 R1) Se H0 U0 n Hc fn Hn)).
  Qed.

  (** ** Blocks *)

  (** [c], or a component it spawns, transitively, handlers included. *)
  Inductive Under (c : C) : C -> Prop :=
  | un_refl : Under c c
  | un_step d e : Under c d -> Spawns d e -> Under c e.

  Definition InBlocks (Bk : C -> Prop) (d : C) : Prop := exists b, Bk b /\ Under b d.

  (** Whatever is present and depends on a key provided on [c0]'s side is
      on that side or in a block. *)
  Definition OnlyBlocks (γ1 : State) (c0 : C) (Bk : C -> Prop) : Prop :=
    forall c k n fn, Under c0 c -> In k (cprovs c) -> fibers γ1 n = Some fn ->
      In k (cdeps (fcomp fn)) -> Under c0 (fcomp fn) \/ InBlocks Bk (fcomp fn).

  Lemma blocks_sealed (γ1 : State) c0 Bk :
    OnlyBlocks γ1 c0 Bk -> (forall d, InBlocks Bk d -> cprovs d = []) ->
    Sealed γ1 (fun d => Under c0 d \/ InBlocks Bk d).
  Proof.
    intros O Q; split.
    - intros c d [H|(b & Hb & H)] S; [left|right; exists b; split; [exact Hb|]]; exact (un_step _ _ _ H S).
    - intros c k n fn [H|H] Hk Hn Hd; [exact (O c k n fn H Hk Hn Hd)|].
      rewrite (Q c H) in Hk; destruct Hk.
  Qed.

  Theorem block_local (γ0 γ1 γ : State) ℓ n0 f0 Bk n fn :
    Reachable γ0 -> settled Σ prog γ0 -> InputAt γ0 ℓ n0 -> step γ0 ℓ = Some γ1 -> LRun γ1 γ ->
    fibers γ1 n0 = Some f0 ->
    OnlyBlocks γ1 (fcomp f0) Bk -> (forall d, InBlocks Bk d -> cprovs d = []) ->
    fibers γ1 n = Some fn -> ~ Under (fcomp f0) (fcomp fn) -> ~ InBlocks Bk (fcomp fn) ->
    fibers γ n = fibers γ0 n /\ target γ n = target γ0 n /\
    forall ℓ', In ℓ' (lifecycle_labels n) -> step γ ℓ' = None.
  Proof.
    intros R St Hi Hs Hr H0 O Q Hn N1 N2.
    apply (sealed_frozen γ0 γ1 γ ℓ n0 f0 (fun d => Under (fcomp f0) d \/ InBlocks Bk d) n fn); auto.
    - left; constructor.
    - exact (blocks_sealed γ1 _ Bk O Q).
    - tauto.
  Qed.

  (** Under an acyclic table a component is not under what it spawns. *)
  Lemma under_above c d : Under c d -> forall a, Above Σ prog a c -> clos_trans C (Above Σ prog) a d.
  Proof.
    induction 1 as [|d e _ IH S]; intros a A; [exact (t_step _ _ _ _ A)|].
    exact (t_trans _ _ _ _ _ (IH a A) (t_step _ _ _ _ (or_intror S))).
  Qed.

  (** The outer plugin [co] of a block [cb], hit by a change of a provider
      that does not have [co] under it. *)
  Corollary outer_local (γ0 γ1 γ : State) ℓ n0 f0 cb o fo :
    Acyclic Σ prog ->
    Reachable γ0 -> settled Σ prog γ0 -> InputAt γ0 ℓ n0 -> step γ0 ℓ = Some γ1 -> LRun γ1 γ ->
    fibers γ1 n0 = Some f0 ->
    OnlyBlocks γ1 (fcomp f0) (eq cb) -> (forall d, Under cb d -> cprovs d = []) ->
    fibers γ1 o = Some fo -> Spawns (fcomp fo) cb -> ~ Under (fcomp f0) (fcomp fo) ->
    fibers γ o = fibers γ0 o /\ target γ o = target γ0 o /\
    forall ℓ', In ℓ' (lifecycle_labels o) -> step γ ℓ' = None.
  Proof.
    intros Hac R St Hi Hs Hr H0 O Q Ho Sp N.
    apply (block_local γ0 γ1 γ ℓ n0 f0 (eq cb) o fo); auto.
    - intros d (b & <- & H); exact (Q d H).
    - intros (b & <- & H); exact (Hac _ (under_above cb _ H _ (or_intror Sp))).
  Qed.
End BlockLocal.

(** ** At the runtime of [LateRef.v]

    [σ0] is reached by runtime steps and settled; [ls] is any sequence of
    internal steps after the input. Outside [U] no issue, question or
    commit is possible either. *)
Theorem late_sealed_frozen {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}) (Σ : Service) (V : Type)
    {C : Type} (prog : C -> @Component K (Late Σ V) C)
    (HOwn : forall c k p, OpAt (Late Σ V) k p (body (Late Σ V) (prog c)) -> OwnOnly Σ V p)
    (ans : Answers Σ V) ls0 ls (σ0 σ1 σ : RState Σ V) ℓ n0 f0 U n fn :
  Gated Σ V ans ->
  rrun K_eq_dec Σ V prog ans (rinit Σ V) ls0 = Some σ0 -> settled (Late Σ V) prog (fst σ0) ->
  Reach.InputAt (Late Σ V) (fst σ0) ℓ n0 -> rstep K_eq_dec Σ V prog ans σ0 (RCore ℓ) = Some σ1 ->
  Forall internal ls -> rrun K_eq_dec Σ V prog ans σ1 ls = Some σ ->
  fibers (Late Σ V) (fst σ1) n0 = Some f0 -> U (comp (Late Σ V) f0) ->
  Sealed (Late Σ V) prog (fst σ1) U ->
  fibers (Late Σ V) (fst σ1) n = Some fn -> ~ U (comp (Late Σ V) fn) ->
  fibers (Late Σ V) (fst σ) n = fibers (Late Σ V) (fst σ0) n /\
  target (Late Σ V) prog (fst σ) n = target (Late Σ V) prog (fst σ0) n /\
  (forall ℓ', In ℓ' (lifecycle_labels n) -> rstep K_eq_dec Σ V prog ans σ (RCore ℓ') = None) /\
  rstep K_eq_dec Σ V prog ans σ (RIssue n) = None /\
  rstep K_eq_dec Σ V prog ans σ (RGet n) = None /\
  rstep K_eq_dec Σ V prog ans σ (RCommit n) = None.
Proof.
  intros HG R0 St Hi Hs Il R H0 U0 Se Hn Nu.
  pose proof (rinv_init K_eq_dec Σ V prog) as Ii.
  pose proof (rinv_run K_eq_dec Σ V prog HOwn ans ls0 _ _ HG Ii R0) as I0.
  pose proof (rinv_step K_eq_dec Σ V prog HOwn ans _ _ _ HG I0 Hs) as I1.
  pose proof (rinv_run K_eq_dec Σ V prog HOwn ans ls _ _ HG I1 R) as I2.
  pose proof (rrun_core K_eq_dec Σ V prog HOwn ans ls0 _ _ HG Ii R0) as C0.
  pose proof (rstep_core K_eq_dec Σ V prog ans _ _ _ I0 Hs) as Cs; cbn [core_of cstep] in Cs.
  pose proof (rrun_core K_eq_dec Σ V prog HOwn ans ls _ _ HG I1 R) as Cr.
  assert (Lr : LRun K_eq_dec (Late Σ V) prog (fst σ1) (fst σ)).
  { assert (Hc : Forall is_lifecycle (core_labels ls)).
    { clear - Il; induction Il as [|[m|m|m|l] ls H _ IH]; cbn; auto; constructor; auto.
      exists m; cbn; tauto. }
    revert Hc Cr; generalize (core_labels ls) (fst σ1) (fst σ); clear.
    intros l; induction l as [|a l IH]; intros γ γ' Hc H; cbn in H; [injection H as <-; constructor|].
    destruct (step K_eq_dec (Late Σ V) prog γ a) as [γa|] eqn:Ha; [|discriminate].
    inversion Hc; subst; econstructor; eauto. }
  destruct (sealed_frozen K_eq_dec (Late Σ V) prog (fst σ0) (fst σ1) (fst σ) ℓ n0 f0 U n fn
              (ex_intro _ _ C0) St Hi Cs Lr H0 U0 Se Hn Nu) as (E & T & N).
  assert (NL : forall f P acc w, fibers (Late Σ V) (fst σ) n = Some f -> life (Late Σ V) f <> Loading (Late Σ V) P acc w).
  { intros f P acc w Hf Hl; rewrite E in Hf; pose proof (St n f Hf) as S; unfold settled_fiber in S.
    rewrite Hl in S; exact S. }
  assert (NP : snd σ n = None).
  { destruct (snd σ n) as [p|] eqn:Hp; [|reflexivity].
    destruct (ri_fly _ _ _ _ _ I2 n p Hp) as (f & k & p' & κ & acc & w & Hf & Hl & _).
    destruct (NL f _ _ _ Hf Hl). }
  split; [exact E|]; split; [exact T|]; destruct σ as [γ q]; cbn [fst snd] in *.
  split; [|split; [|split]]; cbn [rstep].
  - intros ℓ' Hin; rewrite (N ℓ' Hin); destruct (blocked Σ V γ q ℓ'); reflexivity.
  - rewrite NP; destruct (fibers (Late Σ V) γ n) as [f|] eqn:Hf; [|reflexivity].
    destruct (life (Late Σ V) f) as [| P acc w | |] eqn:Hl; try reflexivity.
    destruct (NL f _ _ _ eq_refl Hl).
  - rewrite NP; reflexivity.
  - rewrite NP; reflexivity.
Qed.

(** ** Instances

    Component 0 is the outer plugin: it provides the blocks' environment
    (key 0) and spawns two blocks, 1 with key 1 and 2 with key 2, whose
    providers are 3 and 4. [table ds ps] gives the outer plugin the
    further dependencies [ds], and has block 1 provide the keys [ps] and
    block 2 declare them. The front end emits [table [] []]. Fibers: 0 the
    outer, 1 and 2 the providers; the blocks get their names when they are
    spawned. *)
Module Example.
  Definition provide_all (ps : list nat) : @Prog nat ΣR nat :=
    fold_right (fun k P => PProvide (Σ := ΣR) k empty_reg P) PDone ps.

  Definition table (ds ps : list nat) (c : nat) : @Component nat ΣR nat :=
    match c with
    | 0 => mkComponent ds [0] (PProvide (Σ := ΣR) 0 empty_reg (PSpawn 1 (PSpawn 2 PDone))) []
    | 1 => mkComponent [0; 1] ps (provide_all ps) []
    | 2 => mkComponent (0 :: 2 :: ps) [] PDone []
    | 3 => mkComponent [] [1] (provide_all [1]) []
    | 4 => mkComponent [] [2] (provide_all [2]) []
    | _ => mkComponent [] [] PDone []
    end.

  Section Drive.
    Variable prog : nat -> @Component nat ΣR nat.
    Local Notation State := (@State nat ΣR nat).
    Local Notation step := (step Nat.eq_dec ΣR prog).

    (** Take the first step there is among fibers below 12, [fuel] times;
        report the fibers that stepped. *)
    Fixpoint first_step (γ : State) (ls : list (nat * @Label nat)) : option (nat * State) :=
      match ls with
      | [] => None
      | (n, ℓ) :: ls' => match step γ ℓ with Some γ' => Some (n, γ') | None => first_step γ ls' end
      end.
    Definition labels : list (nat * @Label nat) :=
      flat_map (fun n => map (pair n) (lifecycle_labels n)) (seq 0 12).
    Fixpoint drive (fuel : nat) (γ : State) : list nat * State :=
      match fuel with
      | 0 => ([], γ)
      | S fuel' => match first_step γ labels with
                   | Some (n, γ') => let (ns, γ2) := drive fuel' γ' in (n :: ns, γ2)
                   | None => ([], γ)
                   end
      end.

    Definition from (γ : State) (ls : list (@Label nat)) : State :=
      match run_labels Nat.eq_dec ΣR prog γ ls with Some γ' => γ' | None => init ΣR end.
    Definition start : State := snd (drive 40 (from (init ΣR) [OInsert 0; OInsert 3; OInsert 4])).
    (** The fibers that step after the provider of key 1 is restarted. *)
    Definition moved : list nat := nodup Nat.eq_dec (fst (drive 60 (from start [ORestart 1]))).
    Definition comps : list (option nat) :=
      map (fun n => option_map (comp ΣR) (fibers ΣR start n)) (seq 0 9).
    Definition tags (γ : State) : list (option nat) := map (Basic.tag γ) (seq 0 9).

    Lemma drive_reachable fuel : forall γ, Reachable Nat.eq_dec ΣR prog γ ->
      Reachable Nat.eq_dec ΣR prog (snd (drive fuel γ)).
    Proof.
      induction fuel as [|fuel IH]; intros γ R; cbn [drive]; [exact R|].
      assert (G : forall ls n γ', first_step γ ls = Some (n, γ') -> exists ℓ, step γ ℓ = Some γ').
      { induction ls as [|[m ℓ] ls IHl]; intros n γ' H; cbn in H; [discriminate|].
        destruct (step γ ℓ) as [γa|] eqn:Hs; [injection H as <- <-; exists ℓ; exact Hs | exact (IHl n γ' H)]. }
      destruct (first_step γ labels) as [[n γ']|] eqn:E; [|exact R].
      destruct (G _ _ _ E) as [ℓ Hs].
      specialize (IH γ' (reachable_step Nat.eq_dec ΣR prog γ γ' ℓ R Hs)).
      destruct (drive fuel γ'); exact IH.
    Qed.

    Lemma start_reachable : Reachable Nat.eq_dec ΣR prog start.
    Proof.
      apply drive_reachable; unfold from.
      destruct (run_labels Nat.eq_dec ΣR prog (init ΣR) [OInsert 0; OInsert 3; OInsert 4]) as [γ|] eqn:E.
      - eexists; exact E.
      - exists []; reflexivity.
    Qed.
  End Drive.

  (** As the front end emits it, restarting the provider of key 1 (fiber 1)
      moves it and block 1 (fiber 4). *)
  Example comps_plain : comps (table [] []) = [Some 0; Some 3; Some 4; None; Some 1; Some 2; None; None; None].
  Proof. vm_compute; reflexivity. Qed.
  Example moved_plain : moved (table [] []) = [1; 4].
  Proof. vm_compute; reflexivity. Qed.

  (** An outer plugin that declares key 1 is torn down, and both its blocks
      with it: 5 and 6 are the old ones, 10 and 11 the new. *)
  Example moved_outer_dep : moved (table [1] []) = [6; 5; 1; 0; 10; 11].
  Proof. vm_compute; reflexivity. Qed.

  (** A block that provides a key its sibling declares takes it along. *)
  Example moved_block_provides : moved (table [] [3]) = [1; 4; 5].
  Proof. vm_compute; reflexivity. Qed.

  Local Notation plain := (table [] []).

  Lemma plain_leaf c d : c <> 0 -> Under ΣR plain c d -> d = c.
  Proof.
    intros Hc H; induction H as [|d e _ IH S]; [reflexivity|]; subst d; exfalso; clear - Hc S.
    destruct S as [S|S]; destruct c as [|[|[|[|[|c]]]]]; cbn in S; try contradiction;
      repeat match goal with X : SpawnIn _ _ _ |- _ => inversion X; clear X; subst end.
  Qed.

  Lemma start_settled : settled ΣR plain (start plain).
  Proof.
    intros n f H.
    do 9 (destruct n as [|n]; [vm_compute in H; try discriminate H; injection H as <-; vm_compute; reflexivity|]).
    vm_compute in H; discriminate H.
  Qed.

  (** Not only on that run: on every one, up to any point of it, the outer
      plugin (0), the other provider (2) and the other block (5) stay. *)
  Theorem only_the_block γ1 γ n :
    step Nat.eq_dec ΣR plain (start plain) (ORestart 1) = Some γ1 -> LRun Nat.eq_dec ΣR plain γ1 γ ->
    n = 0 \/ n = 2 \/ n = 5 -> fibers ΣR γ n = fibers ΣR (start plain) n.
  Proof.
    intros Hs Hr Hn.
    assert (P : forall m, option_map (comp ΣR) (fibers ΣR γ1 m) = option_map (comp ΣR) (fibers ΣR (start plain) m)).
    { intros m; vm_compute in Hs; injection Hs as <-.
      do 9 (destruct m as [|m]; [vm_compute; reflexivity|]); vm_compute; reflexivity. }
    assert (Q : forall m f, fibers ΣR γ1 m = Some f -> nth m (comps plain) None = Some (comp ΣR f)).
    { intros m f Hf; pose proof (P m) as E; rewrite Hf in E; cbn [option_map] in E; rewrite E.
      do 9 (destruct m as [|m]; [vm_compute; reflexivity|]); vm_compute in E; discriminate E. }
    assert (F : exists f1, fibers ΣR γ1 1 = Some f1 /\ comp ΣR f1 = 3).
    { pose proof (P 1) as E; destruct (fibers ΣR γ1 1) as [f1|]; [|vm_compute in E; discriminate E].
      exists f1; split; [reflexivity|]; vm_compute in E; injection E as E; exact E. }
    destruct F as (f1 & H1 & C1).
    destruct (fibers ΣR γ1 n) as [fn|] eqn:Hf.
    2: { pose proof (P n) as E; rewrite Hf in E; destruct Hn as [-> | [-> | ->]]; vm_compute in E; discriminate E. }
    assert (Cn : comp ΣR fn = 0 \/ comp ΣR fn = 4 \/ comp ΣR fn = 2).
    { pose proof (Q n fn Hf) as E; destruct Hn as [-> | [-> | ->]]; vm_compute in E; injection E as E; auto. }
    refine (proj1 (block_local Nat.eq_dec ΣR plain (start plain) γ1 γ (ORestart 1) 1 f1 (eq 1) n fn
                     (start_reachable plain) start_settled _ Hs Hr H1 _ _ Hf _ _)).
    - right; right; left; reflexivity.
    - rewrite C1; intros c k m fm U Hk Hm Hd.
      apply plain_leaf in U; [subst c|discriminate]; cbn in Hk; destruct Hk as [<-|[]].
      right; exists 1; split; [reflexivity|].
      destruct (comp ΣR fm) as [|[|[|[|[|c]]]]]; cbn in Hd; try constructor; exfalso; intuition discriminate.
    - intros d (b & <- & U); apply plain_leaf in U; [subst d; reflexivity | discriminate].
    - rewrite C1; intros U; apply plain_leaf in U; [lia | discriminate].
    - intros (b & <- & U); apply plain_leaf in U; [lia | discriminate].
  Qed.
End Example.
