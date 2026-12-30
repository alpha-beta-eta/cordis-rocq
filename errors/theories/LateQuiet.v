(** * At rest a call-time reference is up to date (edsl/PARTS.md, P-5)

    [(l <- read llm)] with [llm] in [#:late] expands to a cell and a block,
    a child fiber that declares [llm] and, once it has read it, puts the
    service into the cell ([cell-set]); releasing that clears the cell.
    [LiveCell.v] says the cell never holds a service whose provision is
    gone. This file says it does not lag behind either: once nothing can
    move, the cell holds the present provision of [llm] if there is one,
    and is empty if there is none.

    In the core calculus the write is an operation of the block, live
    while its undo item is in the block's accumulator, and what it wrote is
    the provision the block's view resolves the key to ([Fill], as in
    [LiveCell.v]).

    - [Does e P]: every path of [P] that reaches [Done] performs [e] (an
      operation, a provision, a spawn); [good_step]: so an Active fiber
      whose body does [e] holds its undo item, the child of a spawn being
      present and not disposed, as long as the orchestrator disposes
      roots only;
    - [fill_settled]: at a settled state, a block that has not failed and
      whose other dependencies are visible has filled the cell with [p]
      exactly when the key is visible under [p]: up to date if there is a
      provider, empty if there is none;
    - [safe_step]: a block whose operations are at declared keys and never
      fail never fails;
    - [cell_quiet]: for the expansion as the front end emits it: an Active
      outer fiber that provides the environment key and spawns the block
      has such a child, and each one it has fills the cell with [p] exactly
      when the key is visible under [p]. The block must not have failed
      ([BlockOk]: seen of the state, or by [Safe]). Nothing is asked of
      the services ([ConfHypsU] is not used) or of the other fibers;
    - [late_cell_quiet]: the same for the runtime of [LateRef.v], where
      acquisitions ask references while they load.

    That the outer fiber is Active matters: the cell answers only then
    ([LateRef.v]), and only then is the environment key visible.

    Not covered: optional dependencies, key hygiene and reactions are not
    in the core calculus as used here.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery
  Progress Termination Confluence Dynamic Summary.
From Cordis Require Import Services.Registry Examples.Basic.
From CordisErr Require Import LateRef.
Import ListNotations.

Section LateQuiet.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation Label := (@Label C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (comp Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation Inv0 := (Inv0 K_eq_dec Σ prog).

  (** ** What every path of a program does *)
  Inductive Evt : Type := EOpAt (k : K) (a : Op Σ) | EProv (k : K) | ESpawn (c : C).

  Inductive Does : Evt -> Prog -> Prop :=
  | do_fail e : Does e PFail
  | do_op_here k a κ : Does (EOpAt k a) (POp k a κ)
  | do_prov_here k s P : Does (EProv k) (PProvide k s P)
  | do_spawn_here c P : Does (ESpawn c) (PSpawn c P)
  | do_op e k a κ : (forall o, Does e (κ o)) -> Does e (POp k a κ)
  | do_prov e k s P : Does e P -> Does e (PProvide k s P)
  | do_spawn e c P : Does e P -> Does e (PSpawn c P).

  (** The undo item of [e] is in [acc]. *)
  Definition Held (γ : State) (acc : list Undo) (e : Evt) : Prop :=
    match e with
    | EOpAt k a => exists p t g, In (UOp Σ k p t g) acc /\ oplog Σ γ t = Some a
    | EProv k => exists p, In (UProv Σ k p) acc
    | ESpawn c => exists m fm, In (USpawn Σ m) acc /\ fibers γ m = Some fm /\
                               fcomp fm = c /\ disposed Σ fm = false
    end.

  Definition GoodF (γ : State) (f : @Fiber K Σ C) : Prop :=
    match life f with
    | Loading _ P acc _ => forall e, Does e (cbody (fcomp f)) -> Held γ acc e \/ Does e P
    | Active _ acc _ => forall e, Does e (cbody (fcomp f)) -> Held γ acc e
    | _ => True
    end.

  Definition Good (γ : State) : Prop := forall n f, fibers γ n = Some f -> GoodF γ f.

  (** The orchestrator disposes roots only. *)
  Definition RootsOnly (γ : State) (ℓ : Label) : Prop :=
    forall n f, ℓ = ODispose n -> fibers γ n = Some f -> parent Σ f = None.

  Lemma held_incl γ acc acc' e : incl acc acc' -> Held γ acc e -> Held γ acc' e.
  Proof.
    intros I; destruct e; cbn; [intros (p & t & g & H & E) | intros (p & H) | intros (m & fm & H & E)];
      repeat eexists; try (apply I; eassumption); try eassumption; apply E.
  Qed.

  Local Ltac crush H :=
    repeat match type of H with
      | context [match ?e with _ => _ end] => destruct e eqn:?; try discriminate
      end; injection H as <-.

  (** Old log entries stay. *)
  Lemma oplog_frame (γ γ' : State) ℓ t : step γ ℓ = Some γ' -> t < next Σ γ -> oplog Σ γ' t = oplog Σ γ t.
  Proof.
    intros H Ht.
    assert (E : (t =? next Σ γ) = false) by (apply Nat.eqb_neq; lia).
    destruct ℓ; cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbn zeta in H;
      crush H; cbn; try rewrite E; reflexivity.
  Qed.

  (** Every fiber present stays, with its component and its mark, unless
      it is the one disposed, retired or removed. *)
  Lemma fiber_frame (γ γ' : State) ℓ m fm :
    WF γ -> step γ ℓ = Some γ' -> fibers γ m = Some fm ->
    (exists fm', fibers γ' m = Some fm' /\ fcomp fm' = fcomp fm /\ disposed Σ fm' = disposed Σ fm) \/
    ℓ = ODispose m \/
    (ℓ = LRemove m /\ disposed Σ fm = true) \/
    (exists n f acc w z, ℓ = LRetireChild n /\ fibers γ n = Some f /\
       life f = Unloading Σ (USpawn Σ m :: acc) w z).
  Proof.
    intros W H Hm; pose proof (wf_names K_eq_dec Σ prog γ W m fm Hm) as Hlt.
    assert (Nx : (m =? next Σ γ) = false) by (apply Nat.eqb_neq; lia).
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step] in H;
    try solve [
      left; unfold load_step, undo_step in H; cbn zeta in H; crush H;
      cbn; unfold fupd; try rewrite Nx;
      repeat match goal with |- context [m =? ?x] => destruct (Nat.eqb_spec m x); [subst x|] end;
      rewrite ?Hm in *;
      repeat match goal with X : Some _ = Some _ |- _ => injection X as X; subst end;
      eexists; (split; [first [reflexivity | eassumption]|]); split; reflexivity ].
    - (* ODispose *)
      destruct (Nat.eq_dec m n) as [->|Ne]; [right; left; reflexivity|left].
      destruct (fibers γ n); [|discriminate]; injection H as <-; cbn; unfold fupd.
      apply Nat.eqb_neq in Ne; rewrite Ne; eauto.
    - (* LRetireChild *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f) as [| | |[|[| |m'] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ m') as [g|] eqn:Hg; [|discriminate].
      destruct (_ || _); [discriminate|]; injection H as <-.
      destruct (Nat.eq_dec m m') as [->|Ne].
      + right; right; right; exists n, f, acc, w, z; auto.
      + left; cbn; unfold fupd; apply Nat.eqb_neq in Ne; rewrite Ne; eauto.
    - (* LRemove *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life f); try discriminate.
      destruct (disposed Σ f && _) eqn:D; [|discriminate]; injection H as <-.
      destruct (Nat.eq_dec m n) as [->|Ne].
      + right; right; left; split; [reflexivity|]; rewrite Hm in Hn; injection Hn as <-.
        exact (proj1 (andb_prop _ _ D)).
      + left; cbn; unfold fupd; apply Nat.eqb_neq in Ne; rewrite Ne; eauto.
  Qed.

  (** What a fiber that is not unloading holds, it holds after a step. *)
  Lemma held_frame (γ γ' : State) ℓ x f e :
    Inv0 γ -> RootsOnly γ ℓ -> step γ ℓ = Some γ' ->
    fibers γ x = Some f -> (forall acc w z, life f <> Unloading Σ acc w z) ->
    Held γ (acc_of Σ (life f)) e -> Held γ' (acc_of Σ (life f)) e.
  Proof.
    intros I R H Hx NU; destruct e as [k a|k|c]; cbn.
    - intros (p & t & g & Hin & E); exists p, t, g; split; [exact Hin|].
      destruct (proj2 (pv_fib _ _ _ (i0_prov _ _ _ _ I) x f Hx) k p t g Hin) as (_ & Ht & _).
      rewrite (oplog_frame γ γ' ℓ t H Ht); exact E.
    - exact (fun X => X).
    - intros (m & fm & Hin & Hm & Hc & Hd).
      pose proof (i0_so _ _ _ _ I x f m fm Hx Hin Hm) as Hp.
      destruct (fiber_frame γ γ' ℓ m fm (i0_wf _ _ _ _ I) H Hm)
        as [(fm' & Hm' & Hc' & Hd')|[->|[[_ D]|(n & f' & acc & w & z & _ & Hn & Hl)]]].
      + exists m, fm'; repeat split; [exact Hin | exact Hm' | congruence | congruence].
      + rewrite (R m fm eq_refl Hm) in Hp; discriminate.
      + congruence.
      + assert (Hin' : In (USpawn Σ m) (acc_of Σ (life f'))) by (rewrite Hl; left; reflexivity).
        pose proof (i0_so _ _ _ _ I n f' m fm Hn Hin' Hm) as Hp'.
        rewrite Hp in Hp'; injection Hp' as ->; rewrite Hx in Hn; injection Hn as ->.
        destruct (NU _ _ _ Hl).
  Qed.

  Lemma good_keep (γ γ' : State) ℓ x f f' :
    Inv0 γ -> RootsOnly γ ℓ -> step γ ℓ = Some γ' ->
    fibers γ x = Some f -> GoodF γ f -> fcomp f' = fcomp f -> life f' = life f -> GoodF γ' f'.
  Proof.
    intros I R H Hx G Hc Hl; unfold GoodF in *; rewrite Hc, Hl.
    pose proof (fun e => held_frame γ γ' ℓ x f e I R H Hx) as F.
    destruct (life f) as [|P acc w|acc w|]; try exact Logic.I; intros e De; cbn in F.
    - destruct (G e De) as [A|A]; [left; exact (F e ltac:(discriminate) A) | right; exact A].
    - exact (F e ltac:(discriminate) (G e De)).
  Qed.

  Lemma set_life_at (γ : State) n f l x f' :
    fibers (set_life Σ γ n f l) x = Some f' ->
    (x = n /\ f' = mkFiber Σ (fcomp f) (parent Σ f) (disposed Σ f) l) \/ (x <> n /\ fibers γ x = Some f').
  Proof.
    rewrite fibers_set_life; destruct (Nat.eqb_spec x n) as [->|Ne]; [intros [= <-]; auto | auto].
  Qed.

  Theorem good_step (γ γ' : State) ℓ :
    Inv0 γ -> RootsOnly γ ℓ -> Good γ -> step γ ℓ = Some γ' -> Good γ'.
  Proof.
    intros I R G H x f' Hx'.
    pose proof (fun f a b c d => good_keep γ γ' ℓ x f f' I R H a b c d) as Keep.
    pose proof (fun f e => held_frame γ γ' ℓ x f e I R H) as F.
    assert (Triv : (exists z, life f' = Inactive Σ z) \/ (exists acc w z, life f' = Unloading Σ acc w z) -> GoodF γ' f')
      by (unfold GoodF; intros [(z & ->)|(acc & w & z & ->)]; exact Logic.I).
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step] in H.
    - (* OInsert *)
      destruct (conflict _ _ _ _ _); [discriminate|]; injection H as <-; cbn in Hx'; unfold fupd in Hx'.
      destruct (x =? next Σ γ); [injection Hx' as <-; apply Triv; cbn; eauto | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* ODispose *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; injection H as <-; cbn in Hx'; unfold fupd in Hx'.
      destruct (Nat.eqb_spec x n) as [->|];
        [injection Hx' as <-; exact (Keep f Hn (G n f Hn) eq_refl eq_refl) | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* OReset *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* LBegin *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f) as [[z|]| | |]; try discriminate.
      destruct (target Σ prog γ n); [|discriminate]; injection H as <-.
      apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [|exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
      cbn; intros e De; right; exact De.
    - (* LStep *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step _ _ _ _ _ _ _); [|discriminate].
      pose proof (wf_names K_eq_dec Σ prog γ (i0_wf _ _ _ _ I) n f Hn) as Hlt.
      assert (Nx : (n =? next Σ γ) = false) by (apply Nat.eqb_neq; lia).
      pose proof (G n f Hn) as Gn; unfold GoodF in Gn; rewrite Hl in Gn.
      assert (Fn : x = n -> forall e u, Held γ acc e -> Held γ' (u :: acc) e).
      { intros -> e u A; apply (held_incl γ' acc (u :: acc)); [intros y Hy; right; exact Hy|].
        specialize (F f e Hn ltac:(rewrite Hl; discriminate)); rewrite Hl in F; exact (F A). }
      assert (Fd : x = n -> forall e, Held γ acc e -> Held γ' acc e).
      { intros -> e A; specialize (F f e Hn ltac:(rewrite Hl; discriminate)); rewrite Hl in F; exact (F A). }
      injection H as H; unfold load_step in H; destruct P as [| |k a κ|k s P|c P]; cbn zeta in H.
      + subst γ'; apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [|exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
        cbn; intros e De; destruct (Gn e De) as [A|A]; [exact (Fd eq_refl e A) | inversion A].
      + subst γ'; apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto 6 | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
      + assert (Bad : forall γ1 z, fibers γ1 x = fibers γ x -> γ' = set_life Σ γ1 n f (Unloading Σ acc w z) -> GoodF γ' f').
        { intros γ1 z E1 E; rewrite E in Hx'; apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto 6|].
          rewrite E1 in Hx'; exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl). }
        destruct (if kmem _ _ _ then _ else _) as [p|]; [|exact (Bad γ _ eq_refl (eq_sym H))].
        destruct (binds Σ γ k) as [b|]; [|exact (Bad γ _ eq_refl (eq_sym H))].
        destruct (pid Σ b =? p); [|exact (Bad γ _ eq_refl (eq_sym H))].
        destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|]; [|exact (Bad (bump Σ γ) _ eq_refl (eq_sym H))].
        clear Bad; rewrite <- H in Hx'; apply set_life_at in Hx' as [[-> ->]|[_ Hx']];
          [|exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
        cbn; intros e De; destruct (Gn e De) as [A|A]; [left; exact (Fn eq_refl e _ A)|].
        inversion A; subst; [left | right; auto].
        exists p, (next Σ γ), g; split; [left; reflexivity|]; cbn; rewrite Nat.eqb_refl; reflexivity.
      + assert (Bad : forall z, γ' = set_life Σ γ n f (Unloading Σ acc w z) -> GoodF γ' f').
        { intros z E; rewrite E in Hx'; apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto 6|].
          exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl). }
        destruct (kmem _ _ _); [|exact (Bad _ (eq_sym H))].
        destruct (binds Σ γ k); [exact (Bad _ (eq_sym H))|].
        clear Bad; rewrite <- H in Hx'; apply set_life_at in Hx' as [[-> ->]|[_ Hx']];
          [|exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
        cbn; intros e De; destruct (Gn e De) as [A|A]; [left; exact (Fn eq_refl e _ A)|].
        inversion A; subst; [left | right; assumption]; eexists; left; reflexivity.
      + destruct (conflict _ _ _ _ _).
        { subst γ'; apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto 6 | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)]. }
        rewrite <- H in Hx'; apply set_life_at in Hx' as [[-> ->]|[_ Hx']].
        * cbn; intros e De; destruct (Gn e De) as [A|A]; [left; exact (Fn eq_refl e _ A)|].
          inversion A; subst; [left | right; assumption].
          eexists _, _; split; [left; reflexivity|]; split; [|split].
          -- cbn; unfold fupd; rewrite Nat.eqb_sym, Nx, Nat.eqb_refl; reflexivity.
          -- reflexivity.
          -- reflexivity.
        * cbn in Hx'; unfold fupd in Hx'; destruct (x =? next Σ γ);
            [injection Hx' as <-; apply Triv; cbn; eauto | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* LDivert *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f) as [|P acc w| |]; try discriminate.
      destruct (target_is _ _ _ _ _ _); [discriminate|]; injection H as <-.
      apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto 6 | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* LLeave *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f) as [| |acc w|]; try discriminate.
      destruct (target_is _ _ _ _ _ _); [discriminate|]; injection H as <-.
      apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto 6 | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* LUndo *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f) as [| | |[|u acc] w z]; try discriminate.
      destruct (held _ _ _ _); [discriminate|].
      destruct (undo_step_shape K_eq_dec Σ γ γ' n f u acc w z H) as (γ1 & -> & E).
      apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto 6|].
      rewrite E in Hx'; exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl).
    - (* LRetireChild *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f) as [| | |[|[| |m'] acc] w z]; try discriminate.
      destruct (fibers γ m') as [g|] eqn:Hg; [|discriminate].
      destruct (_ || _); [discriminate|]; injection H as <-; cbn in Hx'; unfold fupd in Hx'.
      destruct (Nat.eqb_spec x m') as [->|];
        [injection Hx' as <-; exact (Keep g Hg (G m' g Hg) eq_refl eq_refl) | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* LUnloaded *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f) as [| | |[|u acc] w z]; try discriminate; injection H as <-.
      apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* LRemove *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f); try discriminate.
      destruct (_ && _); [|discriminate]; injection H as <-; cbn in Hx'; unfold fupd in Hx'.
      destruct (x =? n); [discriminate | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* OReact *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (life f) as [| |acc w|] eqn:Hl; try discriminate.
      destruct (nth_error _ i) as [c|]; [|discriminate].
      destruct (_ || _); [discriminate|]; injection H as <-.
      pose proof (G n f Hn) as Gn; unfold GoodF in Gn; rewrite Hl in Gn.
      apply set_life_at in Hx' as [[-> ->]|[_ Hx']].
      + cbn [GoodF Calculus.life Calculus.comp]; unfold GoodF; cbn [Calculus.life Calculus.comp]; intros e De.
        apply (held_incl _ acc); [intros y Hy; right; exact Hy|].
        specialize (F f e Hn ltac:(rewrite Hl; discriminate)); rewrite Hl in F; exact (F (Gn e De)).
      + cbn in Hx'; unfold fupd in Hx'; destruct (x =? next Σ γ);
          [injection Hx' as <-; apply Triv; cbn; eauto | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)].
    - (* ORestart *)
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; destruct (disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|]; try discriminate; injection H as <-;
        (apply set_life_at in Hx' as [[-> ->]|[_ Hx']]; [apply Triv; cbn; eauto 6 | exact (Keep f' Hx' (G x f' Hx') eq_refl eq_refl)]).
  Qed.
  (** ** At a settled state *)

  (** The block [m] keeps the write [a] at [kc], made under a view that
      resolves [k] to [p]: the cell holds the provision [p] of [k]. *)
  Definition Fill (γ : State) (kc : K) (a : Op Σ) (k : K) (m p : nat) : Prop :=
    exists fm q t g, fibers γ m = Some fm /\ In (UOp Σ kc q t g) (acc_of Σ (life fm)) /\
      oplog Σ γ t = Some a /\ In (k, p) (view_of Σ (life fm)).

  Lemma active_provides (γ : State) n f acc w k :
    WF γ -> Good γ -> fibers γ n = Some f -> life f = Active Σ acc w -> Does (EProv k) (cbody (fcomp f)) ->
    exists p, visible Σ γ k = Some p.
  Proof.
    intros W G Hn Hl D; pose proof (G n f Hn) as Gn; unfold GoodF in Gn; rewrite Hl in Gn.
    destruct (Gn _ D) as (p & Hin); exists p.
    destruct (wf_uprov K_eq_dec Σ prog γ W n f k p Hn ltac:(rewrite Hl; exact Hin)) as (b & Hb & Hp & Ho).
    unfold visible; rewrite Hb, Ho, Hn, Hl; cbn; rewrite Hp; reflexivity.
  Qed.

  Lemma resolve_some (γ : State) ks : (forall k, In k ks -> visible Σ γ k <> None) -> resolve Σ γ ks <> None.
  Proof.
    induction ks as [|k ks IH]; cbn; intros H; [discriminate|].
    destruct (visible Σ γ k) as [p|] eqn:E; [|exfalso; exact (H k (or_introl eq_refl) E)].
    specialize (IH (fun k' Hk => H k' (or_intror Hk))); destruct (resolve Σ γ ks); [discriminate | exact IH].
  Qed.

  Lemma resolve_in (γ : State) ks : forall w k p, resolve Σ γ ks = Some w ->
    In (k, p) w -> visible Σ γ k = Some p.
  Proof.
    induction ks as [|k0 ks IH]; cbn; intros w k p H Hin; [injection H as <-; destruct Hin|].
    destruct (visible Σ γ k0) as [p0|] eqn:Hv; [|discriminate].
    destruct (resolve Σ γ ks) as [w0|]; [|discriminate]; injection H as <-.
    destruct Hin as [[= <- <-]|Hin]; [exact Hv | exact (IH w0 k p eq_refl Hin)].
  Qed.

  Lemma resolve_has (γ : State) ks : forall w k, resolve Σ γ ks = Some w -> In k ks -> exists p, In (k, p) w.
  Proof.
    induction ks as [|k0 ks IH]; cbn; intros w k H Hin; [destruct Hin|].
    destruct (visible Σ γ k0) as [p0|]; [|discriminate].
    destruct (resolve Σ γ ks) as [w0|]; [|discriminate]; injection H as <-.
    destruct Hin as [->|Hin]; [exists p0; left; reflexivity|].
    destruct (IH w0 k eq_refl Hin) as (p & Hp); exists p; right; exact Hp.
  Qed.

  Theorem fill_settled (γ : State) m fm kc a k :
    Good γ -> settled Σ prog γ -> fibers γ m = Some fm ->
    (forall e, life fm <> Inactive Σ (Some e)) ->
    Does (EOpAt kc a) (cbody (fcomp fm)) ->
    In k (cdeps (fcomp fm)) ->
    (forall k', In k' (cdeps (fcomp fm)) -> k' = k \/ visible Σ γ k' <> None) ->
    forall p, Fill γ kc a k m p <-> visible Σ γ k = Some p.
  Proof.
    intros G S Hm NF D Hk Hdeps p.
    pose proof (S m fm Hm) as Sm; pose proof (G m fm Hm) as Gm; unfold settled_fiber in Sm; unfold GoodF in Gm.
    destruct (life fm) as [[e|]| |acc w|] eqn:Hl; try contradiction; [destruct (NF e eq_refl)| |].
    - (* not loaded: the key is not visible *)
      destruct Sm as [Hd Ht]; split.
      + intros (fm' & q & t & g & Hm' & Hin & _); rewrite Hm in Hm'; injection Hm' as <-.
        rewrite Hl in Hin; destruct Hin.
      + intros Hv; exfalso; unfold target in Ht; rewrite Hm, Hd in Ht.
        refine (resolve_some γ _ _ Ht); intros k' Hk'; destruct (Hdeps k' Hk') as [->|V]; [congruence | exact V].
    - (* Active, under the view that is the present target *)
      unfold target in Sm; rewrite Hm in Sm; destruct (disposed Σ fm); [discriminate|]; split.
      + intros (fm' & q & t & g & Hm' & _ & _ & Hin); rewrite Hm in Hm'; injection Hm' as <-.
        rewrite Hl in Hin; exact (resolve_in γ _ w k p Sm Hin).
      + intros Hv; destruct (Gm _ D) as (q & t & g & Hin & Ho).
        destruct (resolve_has γ _ w k Sm Hk) as (p' & Hp').
        pose proof (resolve_in γ _ w k p' Sm Hp') as Hv'; rewrite Hv in Hv'; injection Hv' as <-.
        exists fm, q, t, g; rewrite Hl; auto.
  Qed.

  (** ** Blocks that do not fail *)

  (** Operations at declared keys only, none of which ever fails. The
      block of an expansion is one: it writes its cell, which is empty
      when it does (nobody else writes it, and the block cleared it before
      it loaded again), so [cell-set] does not refuse. *)
  Inductive Safe (ks : list K) : Prog -> Prop :=
  | sf_done : Safe ks PDone
  | sf_op k a κ : In k ks -> (forall t s, run a t s <> None) -> (forall o, Safe ks (κ o)) -> Safe ks (POp k a κ).

  Definition SafeF (f : @Fiber K Σ C) : Prop :=
    Safe (cdeps (fcomp f)) (cbody (fcomp f)) ->
    match life f with
    | Loading _ P _ _ => Safe (cdeps (fcomp f)) P
    | Inactive _ z | Unloading _ _ _ z => z = None
    | Active _ _ _ => True
    end.

  Definition SafeInv (γ : State) : Prop := forall n f, fibers γ n = Some f -> SafeF f.

  Lemma safe_relife (γ γ1 : State) n f l :
    SafeInv γ -> fibers γ1 = fibers γ -> fibers γ n = Some f ->
    SafeF (mkFiber Σ (fcomp f) (parent Σ f) (disposed Σ f) l) -> SafeInv (set_life Σ γ1 n f l).
  Proof.
    intros S E Hn Hf x f' Hx; apply set_life_at in Hx as [[-> ->]|[_ Hx]]; [exact Hf|].
    rewrite E in Hx; exact (S x f' Hx).
  Qed.

  Lemma lookup_in k (w : @View K) : In k (map fst w) -> exists p, lookup_view K_eq_dec k w = Some p /\ In (k, p) w.
  Proof.
    induction w as [|[k0 p0] w IH]; cbn; [intros []|]; unfold keqb.
    destruct (K_eq_dec k k0) as [->|Ne]; [intros _; exists p0; auto|].
    intros [E|H]; [destruct (Ne (eq_sym E))|].
    destruct (IH H) as (p & E & Hin); exists p; auto.
  Qed.

  (** A program step rewrites its fiber's life, and may add a new fiber. *)
  Lemma load_ex (γ : State) n f P acc w :
    exists γ1 l, load_step K_eq_dec Σ prog γ n f P acc w = set_life Σ γ1 n f l /\
      forall x f', fibers γ1 x = Some f' -> fibers γ x = Some f' \/ life f' = Inactive Σ None.
  Proof.
    unfold load_step; destruct P; cbn zeta;
      repeat match goal with |- context [match ?y with _ => _ end] => destruct y end;
      eexists _, _; (split; [reflexivity|]); cbn; intros x f'; unfold fupd;
      try (destruct (x =? next Σ γ); [intros [= <-]; right; reflexivity|]); auto.
  Qed.

  Theorem safe_step (γ γ' : State) ℓ : WF γ -> SafeInv γ -> step γ ℓ = Some γ' -> SafeInv γ'.
  Proof.
    intros W S H.
    assert (New : forall c q b, SafeF (mkFiber Σ c q b (Inactive Σ None))) by (intros c q b _; reflexivity).
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step] in H.
    2-13: destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; pose proof (S n f Hn) as Sn; unfold SafeF in Sn.
    - destruct (conflict _ _ _ _ _); [discriminate|]; injection H as <-; intros x f' Hx; cbn in Hx; unfold fupd in Hx.
      destruct (x =? next Σ γ); [injection Hx as <-; apply New | exact (S x f' Hx)].
    - injection H as <-; intros x f' Hx; cbn in Hx; unfold fupd in Hx.
      destruct (x =? n); [injection Hx as <-; exact Sn | exact (S x f' Hx)].
    - destruct (life f) as [[z|]| | |]; try discriminate; injection H as <-.
      apply (safe_relife γ γ n f _ S eq_refl Hn); intros _; reflexivity.
    - destruct (life f) as [[z|]| | |]; try discriminate; destruct (target Σ prog γ n); [|discriminate]; injection H as <-.
      apply (safe_relife γ γ n f _ S eq_refl Hn); exact (fun X => X).
    - destruct (life f) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step _ _ _ _ _ _ _); [|discriminate]; injection H as H.
      assert (Add : forall γ1 l, (forall x f', fibers γ1 x = Some f' -> SafeF f') ->
                (Safe (cdeps (fcomp f)) (cbody (fcomp f)) -> SafeF (mkFiber Σ (fcomp f) (parent Σ f) (disposed Σ f) l)) ->
                γ' = set_life Σ γ1 n f l -> SafeInv γ').
      { intros γ1 l S1 Hf -> x f' Hx; apply set_life_at in Hx as [[-> ->]|[_ Hx]]; [|exact (S1 x f' Hx)].
        intros Sf; exact (Hf Sf Sf). }
      assert (Oth : forall γ1, (forall x f', fibers γ1 x = Some f' -> fibers γ x = Some f' \/ life f' = Inactive Σ None) ->
                forall x f', fibers γ1 x = Some f' -> SafeF f').
      { intros γ1 O x f' Hx; destruct (O x f' Hx) as [Hx'|E]; [exact (S x f' Hx')|].
        intros _; rewrite E; reflexivity. }
      pose proof H as H0; unfold load_step in H; destruct P as [| |k a κ|k s P|c P]; cbn zeta in H.
      + apply (Add γ (Active Σ acc w) S); [intros _ _; exact Logic.I | exact (eq_sym H)].
      + refine (Add γ _ S _ (eq_sym H)); intros Sf; pose proof (Sn Sf) as X; inversion X.
      + destruct (kmem K_eq_dec k (cdeps (fcomp f))) eqn:Hk.
        * assert (R : In k (cdeps (fcomp f)) -> exists p b, lookup_view K_eq_dec k w = Some p /\
                        binds Σ γ k = Some b /\ pid Σ b = p).
          { intros Ik; pose proof (wf_view_keys K_eq_dec Σ prog γ W n f Hn ltac:(rewrite Hl; reflexivity)) as E.
            rewrite Hl in E; cbn in E; change (In k (fdeps Σ prog f)) in Ik; rewrite <- E in Ik; destruct (lookup_in k w Ik) as (p & Hp & Hin).
            destruct (wf_view K_eq_dec Σ prog γ W n f k p Hn ltac:(rewrite Hl; exact Hin)) as (b & Hb & Hpb & _).
            exists p, b; auto. }
          destruct (R (kmem_In K_eq_dec k _ Hk)) as (p & b & Hp & Hb & Hpb).
          rewrite Hp, Hb, Hpb, Nat.eqb_refl in H.
          destruct (run a (next Σ γ) (bst Σ b)) as [[[s' g] o]|] eqn:Hr.
          -- refine (Add _ _ _ _ (eq_sym H)); [exact S|]; intros Sf _; cbn.
             pose proof (Sn Sf) as X; inversion X; subst; auto.
          -- refine (Add (bump Σ γ) _ S _ (eq_sym H)); intros Sf; exfalso.
             pose proof (Sn Sf) as X; inversion X as [|k' a' κ' _ T _]; subst; exact (T _ _ Hr).
        * assert (No : Safe (cdeps (fcomp f)) (cbody (fcomp f)) -> False).
          { intros Sf; pose proof (Sn Sf) as X; inversion X as [|k' a' κ' Ik _ _]; subst.
            assert (T : kmem K_eq_dec k (cdeps (fcomp f)) = true); [|congruence].
            apply existsb_exists; exists k; split; [exact Ik|]; unfold keqb; destruct (K_eq_dec k k); congruence. }
          destruct (load_ex γ n f (POp k a κ) acc w) as (γ1 & l & E & O).
          exact (Add γ1 l (Oth γ1 O) (fun Sf => match No Sf with end) (eq_trans (eq_sym H0) E)).
      + destruct (load_ex γ n f (PProvide k s P) acc w) as (γ1 & l & E & O).
        refine (Add γ1 l (Oth γ1 O) (fun Sf => _) (eq_trans (eq_sym H0) E)); pose proof (Sn Sf) as X; inversion X.
      + destruct (load_ex γ n f (PSpawn c P) acc w) as (γ1 & l & E & O).
        refine (Add γ1 l (Oth γ1 O) (fun Sf => _) (eq_trans (eq_sym H0) E)); pose proof (Sn Sf) as X; inversion X.
    - destruct (life f) as [|P acc w| |]; try discriminate.
      destruct (target_is _ _ _ _ _ _); [discriminate|]; injection H as <-.
      apply (safe_relife γ γ n f _ S eq_refl Hn); intros _; reflexivity.
    - destruct (life f) as [| |acc w|]; try discriminate.
      destruct (target_is _ _ _ _ _ _); [discriminate|]; injection H as <-.
      apply (safe_relife γ γ n f _ S eq_refl Hn); intros _; reflexivity.
    - destruct (life f) as [| | |[|u acc] w z]; try discriminate.
      destruct (held _ _ _ _); [discriminate|].
      destruct (undo_step_shape K_eq_dec Σ γ γ' n f u acc w z H) as (γ1 & -> & E).
      apply (safe_relife γ γ1 n f _ S E Hn); exact Sn.
    - destruct (life f) as [| | |[|[| |m'] acc] w z]; try discriminate.
      destruct (fibers γ m') as [g|] eqn:Hg; [|discriminate].
      destruct (_ || _); [discriminate|]; injection H as <-; intros x f' Hx; cbn in Hx; unfold fupd in Hx.
      destruct (x =? m'); [injection Hx as <-; exact (S m' g Hg) | exact (S x f' Hx)].
    - destruct (life f) as [| | |[|u acc] w z]; try discriminate; injection H as <-.
      apply (safe_relife γ γ n f _ S eq_refl Hn); exact Sn.
    - destruct (life f); try discriminate; destruct (_ && _); [|discriminate]; injection H as <-.
      intros x f' Hx; cbn in Hx; unfold fupd in Hx; destruct (x =? n); [discriminate | exact (S x f' Hx)].
    - destruct (life f) as [| |acc w|]; try discriminate; destruct (nth_error _ i) as [c|]; [|discriminate].
      destruct (_ || _); [discriminate|]; injection H as <-.
      intros x f' Hx; apply set_life_at in Hx as [[-> ->]|[_ Hx]]; [intros _; exact Logic.I|].
      cbn in Hx; unfold fupd in Hx; destruct (x =? next Σ γ); [injection Hx as <-; apply New | exact (S x f' Hx)].
    - destruct (disposed Σ f); [discriminate|].
      destruct (life f) as [|P acc w|acc w|]; try discriminate; injection H as <-;
        (apply (safe_relife γ γ n f _ S eq_refl Hn); intros _; reflexivity).
  Qed.

  (** ** The expansion, at rest *)
  Lemma good_init : Good (@init K Σ C).
  Proof. intros n f H; discriminate. Qed.

  Lemma safe_init : SafeInv (@init K Σ C).
  Proof. intros n f H; discriminate. Qed.

  Lemma lifecycle_roots (γ : State) ℓ : is_lifecycle ℓ -> RootsOnly γ ℓ.
  Proof. intros (m & Hin) n f ->; cbn in Hin; exfalso; intuition discriminate. Qed.

  (** An input disposes the root it names. *)
  Lemma orch_roots (γ : State) rs done x ℓ : Ledger Σ γ rs done -> olabel rs x = Some ℓ -> RootsOnly γ ℓ.
  Proof.
    intros L Ho n f -> Hn; destruct x as [c|i|i|i]; cbn in Ho; try discriminate;
      destruct (nth_error rs i) as [n'|] eqn:E; cbn in Ho; try discriminate; injection Ho as ->.
    destruct (lg_at _ _ _ _ L i n E) as [[N _]|(f' & Hf & Hp & _)]; congruence.
  Qed.

  Lemma drun_good (γ γ' : State) rs ins rs' done :
    DRun K_eq_dec Σ prog γ rs ins γ' rs' -> Ledger Σ γ rs done -> Inv0 γ -> Good γ -> SafeInv γ ->
    Inv0 γ' /\ Good γ' /\ SafeInv γ'.
  Proof.
    intros R; revert done; induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH];
      intros done L I G S; [auto| |].
    - apply (IH done); [exact (ledger_life_w K_eq_dec Σ prog γ γ1 rs done ℓ L (i0_wf _ _ _ _ I) (i0_so _ _ _ _ I) Hl Hs)
        | exact (inv0_step K_eq_dec Σ prog γ γ1 ℓ I Hs)
        | exact (good_step γ γ1 ℓ I (lifecycle_roots γ ℓ Hl) G Hs) | exact (safe_step γ γ1 ℓ (i0_wf _ _ _ _ I) S Hs)].
    - apply (IH (done ++ [x])); [exact (ledger_orch K_eq_dec Σ prog γ γ1 rs done x ℓ L Ho Hs)
        | exact (inv0_step K_eq_dec Σ prog γ γ1 ℓ I Hs)
        | exact (good_step γ γ1 ℓ I (orch_roots γ rs done x ℓ L Ho) G Hs) | exact (safe_step γ γ1 ℓ (i0_wf _ _ _ _ I) S Hs)].
  Qed.

  (** The outer component [co] provides the environment key [ke] and
      spawns the block [cb]; the block declares [ke] and [k], and writes
      ([a] at [kc]) on every path. *)
  Record Expansion (co cb : C) (ke k kc : K) (a : Op Σ) : Prop := {
    ex_env : Does (EProv ke) (cbody co);
    ex_spawn : Does (ESpawn cb) (cbody co);
    ex_key : In k (cdeps cb);
    ex_deps : forall k', In k' (cdeps cb) -> k' = k \/ k' = ke;
    ex_write : Does (EOpAt kc a) (cbody cb)
  }.

  (** No fiber of the block's component has failed: seen of the state, or
      by [Safe]. *)
  Definition BlockOk (cb : C) (γ : State) : Prop :=
    Safe (cdeps cb) (cbody cb) \/
    forall m fm e, fibers γ m = Some fm -> fcomp fm = cb -> life fm <> Inactive Σ (Some e).

  Theorem cell_quiet co cb ke k kc a ins (γ : State) rs o fo acc w :
    Expansion co cb ke k kc a -> Acyclic Σ prog ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins γ rs -> quiet K_eq_dec Σ prog γ ->
    BlockOk cb γ -> fibers γ o = Some fo -> fcomp fo = co -> life fo = Active Σ acc w ->
    (exists m fm, fibers γ m = Some fm /\ parent Σ fm = Some o /\ fcomp fm = cb) /\
    (forall m fm, fibers γ m = Some fm -> parent Σ fm = Some o -> fcomp fm = cb ->
       forall p, Fill γ kc a k m p <-> visible Σ γ k = Some p).
  Proof.
    intros X Hac D Q Bk Ho <- Hl.
    destruct (drun_good _ _ _ _ _ [] D (ledger_init Σ) (inv0_init K_eq_dec Σ prog) good_init safe_init) as (I & G & S).
    pose proof (quiet_settled_a K_eq_dec Σ prog γ Hac (i0_wf _ _ _ _ I) (i0_inv2 _ _ _ _ I) Q) as St.
    split.
    - pose proof (G o fo Ho) as Go; unfold GoodF in Go; rewrite Hl in Go.
      destruct (Go _ (ex_spawn _ _ _ _ _ _ X)) as (m & fm & Hin & Hm & Hc & _).
      exists m, fm; split; [exact Hm|]; split; [|exact Hc].
      refine (i0_so _ _ _ _ I o fo m fm Ho _ Hm); rewrite Hl; exact Hin.
    - intros m fm Hm _ Hc; subst cb; apply (fill_settled γ m fm kc a k G St Hm).
      + intros e E; destruct Bk as [Sf|Nf]; [|exact (Nf m fm e Hm eq_refl E)].
        pose proof (S m fm Hm Sf) as Sm; rewrite E in Sm; discriminate.
      + exact (ex_write _ _ _ _ _ _ X).
      + exact (ex_key _ _ _ _ _ _ X).
      + intros k' Hk'; destruct (ex_deps _ _ _ _ _ _ X k' Hk') as [-> | ->]; [left; reflexivity | right].
        destruct (active_provides γ o fo acc w ke (i0_wf _ _ _ _ I) G Ho Hl (ex_env _ _ _ _ _ _ X)) as (p & E).
        congruence.
  Qed.
End LateQuiet.

(** ** With acquisitions that ask references while they load

    The states the runtime of [LateRef.v] reaches are core states over
    [Late], so the same holds of them: P-5 for the plugins P-6 is about. *)
Theorem late_cell_quiet {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}) (Σ : Service) (V : Type)
    {C : Type} (prog : C -> @Component K (Late Σ V) C)
    (HOwn : forall c k p, OpAt (Late Σ V) k p (body (Late Σ V) (prog c)) -> OwnOnly Σ V p)
    (ans : Answers Σ V) co cb ke k kc a ins (σ : RState Σ V) rs o fo acc w :
  Gated Σ V ans -> Expansion (Late Σ V) prog co cb ke k kc a -> Acyclic (Late Σ V) prog ->
  RDRun K_eq_dec Σ V prog ans (rinit Σ V) [] ins σ rs -> rquiet K_eq_dec Σ V prog ans σ ->
  BlockOk (Late Σ V) prog cb (fst σ) ->
  fibers (Late Σ V) (fst σ) o = Some fo -> comp (Late Σ V) fo = co -> life (Late Σ V) fo = Active (Late Σ V) acc w ->
  (exists m fm, fibers (Late Σ V) (fst σ) m = Some fm /\ parent (Late Σ V) fm = Some o /\ comp (Late Σ V) fm = cb) /\
  (forall m fm, fibers (Late Σ V) (fst σ) m = Some fm -> parent (Late Σ V) fm = Some o -> comp (Late Σ V) fm = cb ->
     forall p, Fill (Late Σ V) (fst σ) kc a k m p <-> visible (Late Σ V) (fst σ) k = Some p).
Proof.
  intros HG X Hac R Q Bk Ho Hc Hl.
  destruct (rdrun_core K_eq_dec Σ V prog HOwn ans _ _ _ _ _ HG (rinv_init K_eq_dec Σ V prog) R) as [D I].
  exact (cell_quiet K_eq_dec (Late Σ V) prog co cb ke k kc a ins (fst σ) rs o fo acc w X Hac D
           (proj2 (rquiet_core K_eq_dec Σ V prog ans σ I Q)) Bk Ho Hc Hl).
Qed.

(** ** An instance

    Component 0 is the outer plugin (key 0 is the block's environment, a
    registry whose name 7 stands for the cell), 1 its block, 2 the
    call-time service at key 1. Fiber 0 is the outer, 2 its block, 3 the
    service if it is inserted (names and pids share one counter). *)
Module Example.
  Definition write : Op ΣR := Register nat nat 7 1.

  Definition progQ (c : nat) : @Component nat ΣR nat :=
    match c with
    | 0 => mkComponent [] [0] (PProvide (Σ := ΣR) 0 empty_reg (PSpawn 1 PDone)) []
    | 1 => mkComponent [0; 1] [] (POp (Σ := ΣR) 0 write (fun _ => PDone)) []
    | _ => mkComponent [] [1] (PProvide (Σ := ΣR) 1 empty_reg PDone) []
    end.

  Lemma expansion : Expansion ΣR progQ 0 1 0 1 0 write.
  Proof.
    split; cbn; [constructor | constructor; constructor | auto | intuition | constructor].
  Qed.

  Lemma acyclic : Acyclic ΣR progQ.
  Proof.
    apply (acyclic_rank ΣR progQ (fun c => match c with 1 => 1 | _ => 0 end)).
    intros c c' [(k & H1 & H2)|[H|H]].
    - destruct c as [|[|c]], c' as [|[|c']]; cbn in *; try contradiction; lia.
    - destruct c as [|[|c]]; cbn in H; repeat (inversion H; clear H; subst; try lia);
        repeat match goal with X : SpawnIn _ _ _ |- _ => inversion X; clear X; subst; try lia end.
    - destruct c as [|[|c]]; destruct H.
  Qed.

  Definition after ls := match run_labels Nat.eq_dec ΣR progQ (@init nat ΣR nat) ls with
                         | Some γ => γ | None => @init nat ΣR nat end.
  Definition outer : list (@Label nat) := [LBegin 0; LStep 0; LStep 0; LStep 0].

  (** Without the service the block waits; with it, it has written. *)
  Definition alone := after (OInsert 0 :: outer).
  Definition served := after (OInsert 0 :: outer ++ [OInsert 2; LBegin 3; LStep 3; LStep 3; LBegin 2; LStep 2; LStep 2]).

  Example alone_state : (Basic.tag alone 0, Basic.tag alone 2, visible ΣR alone 1) = (Some 2, Some 0, None).
  Proof. vm_compute; reflexivity. Qed.
  Example served_state : (Basic.tag served 0, Basic.tag served 2, visible ΣR served 1) = (Some 2, Some 2, Some 4).
  Proof. vm_compute; reflexivity. Qed.
  Example served_fill : Fill ΣR served 0 write 1 2 4.
  Proof. do 4 eexists; split; [vm_compute; reflexivity|]; split; [left; reflexivity|]; split; [reflexivity | cbn; auto]. Qed.
End Example.
