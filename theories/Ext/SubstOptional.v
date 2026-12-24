(** * Substitutability for optional dependencies (docs/properties/PROPERTIES.md, P1)

    [SubstSkip.v] relates two catalogs of core components. Here the two
    catalogs are tables of components with optional dependencies
    ([Optional.v]): related rows ([XCompS]) declare the same required,
    optional and provided keys and the same reactions, and for every set
    [S] of present optional keys their variants [xbody _ (∈ S)] are related
    as in [SubstSkip.v]. Optional keys are never solo keys: which of them
    is present must look the same from both sides.

    The extension reads more of the state than the core: [X-Begin] chooses
    a fiber's presence from which optional keys are visible, and [X-Step],
    [X-Divert], [X-Leave] ask whether that presence still holds ([fresh]).
    Visibility of a key that is not solo agrees on related states
    ([SubstSkip.visible_S]), so presence and freshness agree too
    ([present_S], [fresh_S]); re-choosing presence keeps the relation
    ([recomp_S]). The right side's internal steps ([SubstSkip.IRun]) are
    taken at the partner of the left fiber and leave visibility and
    components in place ([SubstSkip.Frame]), so they stay fresh.

    - [xstep_sim], [xrun_sim], [xsubst]: every extended execution of the
      left table is matched by one of the right, with related end states
      and corresponding labels.
    - [xsubst_back]: the other direction ([xcomps_flip]). *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus SubstSkip.
From Cordis Require Preservation Optional OptProgress.
Import ListNotations.

Section SubstOptional.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).

  Local Notation XComponent := (@Optional.XComponent K Σ C).
  Local Notation C' := (@Optional.C' K C).
  Local Notation State := (@State K Σ C').
  Local Notation Fiber := (@Fiber K Σ C').
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation comp := (comp Σ).
  Local Notation kmem := (kmem K_eq_dec).

  (** ** Related rows *)
  Definition XCompS (x1 x2 : XComponent) : Prop :=
    (Optional.xdeps Σ) x1 = (Optional.xdeps Σ) x2 /\ (Optional.xopt Σ) x1 = (Optional.xopt Σ) x2 /\
    (Optional.xprovs Σ) x1 = (Optional.xprovs Σ) x2 /\ (Optional.xreacts Σ) x1 = (Optional.xreacts Σ) x2 /\
    (forall S, ProgS Σ R O G ((Optional.xdeps Σ) x1 ++ filter (fun k => kmem k ((Optional.xopt Σ) x1)) S)
                 ((Optional.xprovs Σ) x1) (fun _ => False) (fun _ => False)
                 ((Optional.xbody Σ) x1 (fun k => kmem k S)) ((Optional.xbody Σ) x2 (fun k => kmem k S))) /\
    (forall k, In k ((Optional.xdeps Σ) x1) -> G k = false) /\
    (forall k, In k ((Optional.xopt Σ) x1) -> G k = false).

  Lemma progs_lift D Pr H1 H2 (P1 P2 : @Prog K Σ C) :
    ProgS Σ R O G D Pr H1 H2 P1 P2 ->
    ProgS Σ R O G D Pr H1 H2 (Optional.lift Σ (C:=C) P1) (Optional.lift Σ (C:=C) P2).
  Proof.
    induction 1; cbn [Optional.lift].
    - constructor.
    - constructor.
    - constructor; auto.
    - constructor; auto.
    - constructor; auto.
    - apply PS_SkipL; auto.
    - apply PS_SkipR; auto.
    - apply PS_ReadL; auto.
    - apply PS_ReadR; auto.
    - apply PS_ProvL; auto.
    - apply PS_ProvR; auto.
  Qed.

  Lemma kmem_in' k ks : kmem k ks = true -> In k ks.
  Proof.
    unfold Calculus.kmem; intros E; apply existsb_exists in E as (x & Hx & E).
    unfold keqb in E; destruct (K_eq_dec k x) as [->|]; [exact Hx | discriminate].
  Qed.

  Context (xprog1 xprog2 : C -> XComponent) (Hx : forall c, XCompS (xprog1 c) (xprog2 c)).

  Local Notation prog1 := (Optional.prog' K_eq_dec Σ xprog1).
  Local Notation prog2 := (Optional.prog' K_eq_dec Σ xprog2).
  Local Notation step1 := (step K_eq_dec Σ prog1).
  Local Notation step2 := (step K_eq_dec Σ prog2).
  Local Notation run2 := (run_labels K_eq_dec Σ prog2).
  Local Notation xstep1 := (Optional.xstep K_eq_dec Σ xprog1).
  Local Notation xstep2 := (Optional.xstep K_eq_dec Σ xprog2).
  Local Notation xrun1 := (Optional.xrun K_eq_dec Σ xprog1).
  Local Notation xrun2 := (Optional.xrun K_eq_dec Σ xprog2).
  Local Notation WF1 := (Preservation.WF K_eq_dec Σ prog1).
  Local Notation WF2 := (Preservation.WF K_eq_dec Σ prog2).
  Local Notation Rel := (Rel Σ R O G prog1).

  Lemma Hcat : forall x, CompS Σ R O G (prog1 x) (prog2 x).
  Proof.
    intros [c S]; destruct (Hx c) as (Hd & Ho & Hp & Hr & Hb & Hg & Hgo).
    unfold Optional.prog'; cbn [fst snd deps provs body reacts].
    rewrite <- Hd, <- Ho, <- Hp, <- Hr.
    split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split.
    - apply progs_lift, Hb.
    - intros k Hk; apply in_app_or in Hk as [Hk|Hk]; [apply Hg, Hk|].
      apply filter_In in Hk as [_ Hk]; apply Hgo, kmem_in', Hk.
  Qed.

  (** ** Presence agrees on related states *)
  Lemma is_visible_S β (γ1 γ2 : State) k : Rel β γ1 γ2 -> G k = false ->
    Optional.is_visible Σ γ1 k = Optional.is_visible Σ γ2 k.
  Proof.
    intros H Hg; pose proof (visible_S Σ R O G prog1 β γ1 γ2 H k Hg) as Hv.
    unfold Optional.is_visible.
    revert Hv; repeat match goal with |- context [match ?e with Some _ => _ | None => _ end] => destruct e end; cbn; tauto.
  Qed.

  Lemma present_S β (γ1 γ2 : State) c : Rel β γ1 γ2 ->
    Optional.present Σ xprog1 γ1 c = Optional.present Σ xprog2 γ2 c.
  Proof.
    intros H; unfold Optional.present; destruct (Hx c) as (_ & Ho & _ & _ & _ & _ & Hgo).
    rewrite <- Ho; apply filter_ext_in; intros k Hk; apply (is_visible_S β); auto.
  Qed.

  Lemma fresh_S β (γ1 γ2 : State) f1 f2 : Rel β γ1 γ2 -> comp f1 = comp f2 ->
    Optional.fresh K_eq_dec Σ xprog1 γ1 f1 = Optional.fresh K_eq_dec Σ xprog2 γ2 f2.
  Proof. intros H Hc; unfold Optional.fresh; rewrite Hc, (present_S β γ1 γ2 _ H); reflexivity. Qed.

  (** Re-choosing presence at related Inactive fibers keeps the relation:
      both sides choose the same keys. *)
  Lemma recomp_S β (γ1 γ2 : State) n m f1 f2 : Rel β γ1 γ2 -> β n m ->
    fibers γ1 n = Some f1 -> fibers γ2 m = Some f2 -> is_installed Σ (life f1) = false ->
    Rel β (Optional.recomp Σ xprog1 γ1 n f1) (Optional.recomp Σ xprog2 γ2 m f2).
  Proof.
    intros H Hm E1 E2 Hi.
    pose proof (fibs_of Σ R O G prog1 β γ1 γ2 n m f1 f2 H Hm E1 E2) as (Hc & Hp & Hd & Hl).
    unfold Optional.recomp; apply (rel_set_fiber Σ R O G prog1 β γ1 γ2 H); [exact Hm|].
    cbn [Calculus.comp Calculus.parent Calculus.disposed Calculus.life].
    split; [rewrite Hc, (present_S β γ1 γ2 _ H); reflexivity|].
    split; [exact Hp|]; split; [exact Hd|].
    clear -Hl Hi; destruct f1 as [c1 p1 d1 l1], f2 as [c2 p2 d2 l2]; cbn in *.
    destruct l1, l2; cbn in Hl, Hi |- *; try discriminate; try contradiction; exact Hl.
  Qed.

  (** ** Labels *)
  Definition unx (ℓ : @Label C') : @Label C :=
    match ℓ with
    | OInsert x => OInsert (fst x)
    | ODispose n => ODispose n
    | OReset n => OReset n
    | LBegin n => LBegin n
    | LStep n => LStep n
    | LDivert n => LDivert n
    | LLeave n => LLeave n
    | LUndo n => LUndo n
    | LRetireChild n => LRetireChild n
    | LUnloaded n => LUnloaded n
    | LRemove n => LRemove n
    | OReact n i => OReact n i
    | ORestart n => ORestart n
    end.

  (** The labels the extension reads as the core rule. *)
  Definition Plain (ℓ : @Label C) : Prop :=
    match ℓ with LBegin _ | LStep _ | LDivert _ | LLeave _ => False | _ => True end.

  Lemma plain_label β (γ : State) ℓ ℓ2 : Plain ℓ -> LabelR β ((@Optional.xlab K C) ℓ) ℓ2 ->
    LabelR β ℓ (unx ℓ2) /\ xstep2 γ (unx ℓ2) = step2 γ ℓ2.
  Proof.
    intros Hp Hl; destruct ℓ; cbn in Hp; try contradiction;
      destruct ℓ2; cbn in Hl |- *; try contradiction; subst; auto.
  Qed.

  Lemma internal_unx ℓ : Internal ℓ -> Internal (unx ℓ).
  Proof. intros (x & [E|E]); subst; exists x; auto. Qed.

  Lemma internal_xlab ℓ : Internal ((@Optional.xlab K C) ℓ) -> Internal ℓ.
  Proof. intros (x & [E|E]); destruct ℓ; cbn in E; try discriminate; injection E as ->; exists x; auto. Qed.

  Lemma labelr_mono' β β' (ℓ1 ℓ2 : @Label C) : Incl β β' -> LabelR β ℓ1 ℓ2 -> LabelR β' ℓ1 ℓ2.
  Proof. intros I; destruct ℓ1, ℓ2; cbn; intuition. Qed.

  Lemma run2_app' (γ : State) l1 l2 :
    run2 γ (l1 ++ l2) = match run2 γ l1 with Some γ' => run2 γ' l2 | None => None end.
  Proof.
    revert γ; induction l1 as [|ℓ l1 IH]; intros γ; cbn [run_labels app]; [reflexivity|].
    destruct (step2 γ ℓ); [apply IH | reflexivity].
  Qed.

  Lemma xrun2_app (γ : State) l1 l2 :
    xrun2 γ (l1 ++ l2) = match xrun2 γ l1 with Some γ' => xrun2 γ' l2 | None => None end.
  Proof.
    revert γ; induction l1 as [|ℓ l1 IH]; intros γ; cbn [Optional.xrun app]; [reflexivity|].
    destruct (xstep2 γ ℓ); [apply IH | reflexivity].
  Qed.

  (** ** The right side's internal steps are extended steps *)

  (** Before an internal [L-Step] matching the left's [L-Step n], the
      partner of [n] is fresh. *)
  Definition FrAt (β : nat -> nat -> Prop) (ℓ1 : @Label C') (γ : State) : Prop :=
    forall n x, ℓ1 = LStep n -> β n x ->
      exists f, fibers γ x = Some f /\ Optional.fresh K_eq_dec Σ xprog2 γ f = true.

  Lemma fresh_frame (γ γ' : State) f f' : Frame Σ γ γ' -> comp f' = comp f ->
    Optional.fresh K_eq_dec Σ xprog2 γ' f' = Optional.fresh K_eq_dec Σ xprog2 γ f.
  Proof.
    intros (Hv & _) Hc; unfold Optional.fresh, Optional.present; rewrite Hc.
    rewrite (filter_ext (Optional.is_visible Σ γ') (Optional.is_visible Σ γ)); [reflexivity|].
    intros k; unfold Optional.is_visible; rewrite Hv; reflexivity.
  Qed.

  Lemma irun_x β ℓ1 ls : forall (γ γ' : State),
    IRun K_eq_dec Σ prog2 β ℓ1 γ ls -> run2 γ ls = Some γ' -> FrAt β ℓ1 γ ->
    xrun2 γ (map unx ls) = Some γ' /\ FrAt β ℓ1 γ'.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ γ' Hir Hrun Fr.
    - cbn in Hrun; injection Hrun as <-; split; [reflexivity | exact Fr].
    - inversion Hir as [|γ0 ℓ0 γm ls0 Hs Hok Hir' E0 E1]; subst.
      cbn [run_labels] in Hrun; rewrite Hs in Hrun.
      cbn [map Optional.xrun].
      destruct Hok as [(n & x & E1 & -> & Hb & Hfr)|(x & n & -> & En)].
      + destruct (Fr n x E1 Hb) as (f & Ef & Ff).
        assert (Xs : xstep2 γ (unx (LStep x)) = Some γm).
        { cbn [unx Optional.xstep]; rewrite Ef, Ff; exact Hs. }
        rewrite Xs; apply IH; auto.
        intros n' x' E' Hb'; rewrite E1 in E'; injection E' as <-.
        destruct (Fr n x' E1 Hb') as (g & Eg & Fg).
        destruct Hfr as (Hv & Hf); destruct (Hf x' g Eg) as (g' & Eg' & Hc').
        exists g'; split; [exact Eg'|]; rewrite (fresh_frame γ γm g g' (conj Hv Hf) Hc'); exact Fg.
      + assert (Xs : xstep2 γ (unx (LUndo x)) = Some γm) by exact Hs.
        rewrite Xs; apply IH; auto.
        intros n' x' E'; exfalso; destruct En as [E|[E|E]]; rewrite E in E'; discriminate.
  Qed.

  Lemma irun_nil β ℓ1 (γ : State) ls : IRun K_eq_dec Σ prog2 β ℓ1 γ ls ->
    (forall n, ℓ1 <> LStep n /\ ℓ1 <> LUndo n /\ ℓ1 <> LRetireChild n /\ ℓ1 <> LUnloaded n) -> ls = [].
  Proof.
    intros Hir N; destruct Hir as [|γ ℓ γm ls Hs Hok _]; [reflexivity|]; exfalso.
    destruct Hok as [(n & x & E & _)|(x & n & _ & [E|[E|E]])]; destruct (N n) as (A & B & C1 & D); auto.
  Qed.

  (** ** One step *)
  Definition XSim (β : nat -> nat -> Prop) (γ1' γ2 : State) (ℓ1 : @Label C) : Prop :=
    exists β' ls γ2', Incl β β' /\ Forall Internal ls /\ Rel β' γ1' γ2' /\
      ((Internal ℓ1 /\ xrun2 γ2 ls = Some γ2') \/
       (exists ℓ2, LabelR β' ℓ1 ℓ2 /\ xrun2 γ2 (ls ++ [ℓ2]) = Some γ2')).

  Lemma incl_refl' β : Incl β β.
  Proof. intros a b h; exact h. Qed.

  (** A core simulation of the left step under [xlab ℓ] is an extended
      one, once the matching right label is an extended step. *)
  Lemma sim_x β (γ1' γ2 : State) ℓ :
    Sim K_eq_dec Σ R O G prog1 prog2 β γ1' γ2 ((@Optional.xlab K C) ℓ) ->
    FrAt β ((@Optional.xlab K C) ℓ) γ2 ->
    (forall β' (γm γ2' : State) ℓ2, Incl β β' -> Rel β' γ1' γ2' -> FrAt β ((@Optional.xlab K C) ℓ) γm ->
       LabelR β' ((@Optional.xlab K C) ℓ) ℓ2 -> step2 γm ℓ2 = Some γ2' ->
       exists ℓ2', LabelR β' ℓ ℓ2' /\ xstep2 γm ℓ2' = Some γ2') ->
    XSim β γ1' γ2 ℓ.
  Proof.
    intros (β' & ls & γ2' & I & Hls & Hr & Hc & Hir) Fr Fin.
    exists β', (map unx ls), γ2'; split; [exact I|].
    split; [apply Forall_map; eapply Forall_impl; [apply internal_unx | exact Hls]|].
    split; [exact Hr|].
    destruct Hc as [[Hi Hc]|(ℓ2 & Hl & Hc)].
    - left; split; [apply internal_xlab, Hi|].
      exact (proj1 (irun_x _ _ _ _ _ Hir Hc Fr)).
    - right; rewrite run2_app' in Hc.
      destruct (run2 γ2 ls) as [γm|] eqn:Hm; [|discriminate].
      destruct (irun_x _ _ _ _ _ Hir Hm Fr) as (Xm & Frm).
      cbn [run_labels] in Hc; destruct (step2 γm ℓ2) as [γ2''|] eqn:S2; [|discriminate].
      injection Hc as <-.
      destruct (Fin β' γm γ2'' ℓ2 I Hr Frm Hl S2) as (ℓ2' & Hl' & Xs).
      exists ℓ2'; split; [exact Hl'|].
      rewrite xrun2_app, Xm; cbn [Optional.xrun]; rewrite Xs; reflexivity.
  Qed.

  Lemma not_lstep_fr β ℓ1 (γ : State) : (forall n, ℓ1 <> LStep n) -> FrAt β ℓ1 γ.
  Proof. intros N n x E; exfalso; exact (N n E). Qed.

  Theorem xstep_sim β (γ1 γ2 γ1' : State) ℓ : WF1 γ1 -> WF2 γ2 -> Rel β γ1 γ2 ->
    xstep1 γ1 ℓ = Some γ1' -> XSim β γ1' γ2 ℓ.
  Proof.
    intros W1 W2 H Hs.
    assert (Gen : Plain ℓ -> XSim β γ1' γ2 ℓ).
    { intros Hp.
      assert (S1 : step1 γ1 ((@Optional.xlab K C) ℓ) = Some γ1').
      { destruct ℓ; cbn in Hp; try contradiction; exact Hs. }
      apply sim_x; [exact (step_sim K_eq_dec Σ R O G prog1 prog2 Hcat β γ1 γ2 _ γ1' W1 W2 H S1)| |].
      - apply not_lstep_fr; intros n E; destruct ℓ; cbn in Hp, E; try contradiction; discriminate.
      - intros β' γm γ2' ℓ2 _ _ _ Hl S2; destruct (plain_label β' γm ℓ ℓ2 Hp Hl) as (Hl' & E).
        exists (unx ℓ2); split; [exact Hl'|]; rewrite E; exact S2. }
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; try (apply Gen; exact I).
    - (* LBegin *)
      cbn [Optional.xstep] in Hs.
      destruct (fibers γ1 n) as [f1|] eqn:E1; [|discriminate].
      destruct (life f1) as [[z|]| | |] eqn:L1; try discriminate.
      destruct (pair_of Σ R O G prog1 β γ1 γ2 n f1 H E1) as (m & f2 & Hm & E2 & Hf).
      pose proof Hf as (Hc & _ & _ & Hl); rewrite L1 in Hl.
      destruct (life f2) as [[z'|]| | |] eqn:L2; cbn in Hl; try contradiction; try discriminate.
      assert (Hi : is_installed Σ (life f1) = false) by (rewrite L1; reflexivity).
      pose proof (recomp_S β γ1 γ2 n m f1 f2 H Hm E1 E2 Hi) as H'.
      pose proof (Optional.wf_recomp K_eq_dec Σ xprog1 γ1 n f1 W1 E1 Hi) as W1'.
      pose proof (Optional.wf_recomp K_eq_dec Σ xprog2 γ2 m f2 W2 E2 ltac:(rewrite L2; reflexivity)) as W2'.
      destruct (step_sim K_eq_dec Σ R O G prog1 prog2 Hcat β _ _ (LBegin n) γ1' W1' W2' H' Hs)
        as (β' & ls & γ2' & I & _ & Hr & Hc' & Hir).
      assert (Ls : ls = []).
      { eapply irun_nil; [exact Hir|]; intros x; repeat split; discriminate. }
      subst ls; exists β', [], γ2'; split; [exact I|]; split; [constructor|]; split; [exact Hr|].
      destruct Hc' as [[(x & [E|E]) _]|(ℓ2 & Hl2 & Hc')]; try discriminate.
      right; destruct ℓ2; cbn in Hl2; try contradiction.
      pose proof (r_fun _ _ _ _ _ _ _ _ Hr _ _ _ Hl2 (I _ _ Hm)) as ->.
      exists (LBegin m); split; [exact Hl2|].
      cbn [app run_labels] in Hc'; cbn [app Optional.xrun Optional.xstep]; rewrite E2, L2.
      destruct (step2 (Optional.recomp Σ xprog2 γ2 m f2) (LBegin m)); [exact Hc' | discriminate].
    - (* LStep *)
      cbn [Optional.xstep] in Hs.
      destruct (fibers γ1 n) as [f1|] eqn:E1; [|discriminate].
      destruct (Optional.fresh K_eq_dec Σ xprog1 γ1 f1) eqn:F1; [|discriminate].
      destruct (pair_of Σ R O G prog1 β γ1 γ2 n f1 H E1) as (m & f2 & Hm & E2 & Hf).
      pose proof Hf as (Hc & _ & _ & _).
      apply sim_x; [exact (step_sim K_eq_dec Σ R O G prog1 prog2 Hcat β γ1 γ2 (LStep n) γ1' W1 W2 H Hs)| |].
      + intros n' x E Hb; cbn in E; injection E as <-.
        pose proof (r_fun _ _ _ _ _ _ _ _ H _ _ _ Hb Hm) as ->.
        exists f2; split; [exact E2|]; rewrite <- (fresh_S β γ1 γ2 f1 f2 H Hc); exact F1.
      + intros β' γm γ2' ℓ2 I Hr Fr Hl S2; destruct ℓ2; cbn in Hl; try contradiction.
        pose proof (r_fun _ _ _ _ _ _ _ _ Hr _ _ _ Hl (I _ _ Hm)) as ->.
        destruct (Fr n m eq_refl Hm) as (g & Eg & Fg).
        exists (LStep m); split; [exact Hl|]; cbn [Optional.xstep]; rewrite Eg, Fg; exact S2.
    - (* LDivert *)
      cbn [Optional.xstep] in Hs.
      destruct (fibers γ1 n) as [f1|] eqn:E1; [|discriminate].
      destruct (pair_of Σ R O G prog1 β γ1 γ2 n f1 H E1) as (m & f2 & Hm & E2 & Hf).
      pose proof Hf as (Hc & _ & _ & Hl).
      pose proof (fresh_S β γ1 γ2 f1 f2 H Hc) as EF.
      destruct (Optional.fresh K_eq_dec Σ xprog1 γ1 f1) eqn:F1.
      + destruct (step_sim K_eq_dec Σ R O G prog1 prog2 Hcat β γ1 γ2 (LDivert n) γ1' W1 W2 H Hs)
          as (β' & ls & γ2' & I & _ & Hr & Hc' & Hir).
        assert (Ls : ls = []).
        { eapply irun_nil; [exact Hir|]; intros x; repeat split; discriminate. }
        subst ls; exists β', [], γ2'; split; [exact I|]; split; [constructor|]; split; [exact Hr|].
        destruct Hc' as [[(x & [E|E]) _]|(ℓ2 & Hl2 & Hc')]; try discriminate.
        right; destruct ℓ2; cbn in Hl2; try contradiction.
        pose proof (r_fun _ _ _ _ _ _ _ _ Hr _ _ _ Hl2 (I _ _ Hm)) as ->.
        exists (LDivert m); split; [exact Hl2|].
        cbn [app run_labels] in Hc'; cbn [app Optional.xrun Optional.xstep]; rewrite E2, <- EF.
        destruct (step2 γ2 (LDivert m)); [exact Hc' | discriminate].
      + destruct (life f1) as [|P a w| |] eqn:L1; try discriminate; injection Hs as <-.
        destruct (life f2) as [|P2 a2 w2| |] eqn:L2; cbn in Hl; try contradiction.
        destruct Hl as (_ & Ha & Hw).
        exists β, [], (set_life Σ γ2 m f2 (Unloading Σ a2 w2 None)).
        split; [apply incl_refl'|]; split; [constructor|]; split.
        * apply (rel_set_life Σ R O G prog1); auto; cbn; auto.
        * right; exists (LDivert m); split; [exact Hm|].
          cbn [app Optional.xrun Optional.xstep]; rewrite E2, <- EF, L2; reflexivity.
    - (* LLeave *)
      cbn [Optional.xstep] in Hs.
      destruct (fibers γ1 n) as [f1|] eqn:E1; [|discriminate].
      destruct (pair_of Σ R O G prog1 β γ1 γ2 n f1 H E1) as (m & f2 & Hm & E2 & Hf).
      pose proof Hf as (Hc & _ & _ & Hl).
      pose proof (fresh_S β γ1 γ2 f1 f2 H Hc) as EF.
      destruct (Optional.fresh K_eq_dec Σ xprog1 γ1 f1) eqn:F1.
      + destruct (step_sim K_eq_dec Σ R O G prog1 prog2 Hcat β γ1 γ2 (LLeave n) γ1' W1 W2 H Hs)
          as (β' & ls & γ2' & I & _ & Hr & Hc' & Hir).
        assert (Ls : ls = []).
        { eapply irun_nil; [exact Hir|]; intros x; repeat split; discriminate. }
        subst ls; exists β', [], γ2'; split; [exact I|]; split; [constructor|]; split; [exact Hr|].
        destruct Hc' as [[(x & [E|E]) _]|(ℓ2 & Hl2 & Hc')]; try discriminate.
        right; destruct ℓ2; cbn in Hl2; try contradiction.
        pose proof (r_fun _ _ _ _ _ _ _ _ Hr _ _ _ Hl2 (I _ _ Hm)) as ->.
        exists (LLeave m); split; [exact Hl2|].
        cbn [app run_labels] in Hc'; cbn [app Optional.xrun Optional.xstep]; rewrite E2, <- EF.
        destruct (step2 γ2 (LLeave m)); [exact Hc' | discriminate].
      + destruct (life f1) as [| |a w|] eqn:L1; try discriminate; injection Hs as <-.
        destruct (life f2) as [| |a2 w2|] eqn:L2; cbn in Hl; try contradiction.
        destruct Hl as (Ha & Hw).
        exists β, [], (set_life Σ γ2 m f2 (Unloading Σ a2 w2 None)).
        split; [apply incl_refl'|]; split; [constructor|]; split.
        * apply (rel_set_life Σ R O G prog1); auto; cbn; auto.
        * right; exists (LLeave m); split; [exact Hm|].
          cbn [app Optional.xrun Optional.xstep]; rewrite E2, <- EF, L2; reflexivity.
  Qed.

  (** ** Executions *)
  Lemma xrun_wf (xprog : C -> XComponent) (γ : State) ls γ' :
    Preservation.WF K_eq_dec Σ (Optional.prog' K_eq_dec Σ xprog) γ ->
    Optional.xrun K_eq_dec Σ xprog γ ls = Some γ' ->
    Preservation.WF K_eq_dec Σ (Optional.prog' K_eq_dec Σ xprog) γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ W; cbn [Optional.xrun]; [intros [= <-]; exact W|].
    destruct (Optional.xstep K_eq_dec Σ xprog γ ℓ) as [γm|] eqn:Hs; [|discriminate].
    apply IH; exact (Optional.xpreservation K_eq_dec Σ xprog _ _ _ W Hs).
  Qed.

  Lemma incl_trans' β1 β2 β3 : Incl β1 β2 -> Incl β2 β3 -> Incl β1 β3.
  Proof. intros I J a b h; apply J, I, h. Qed.

  Theorem xrun_sim ls1 : forall β (γ1 γ2 γ1' : State), WF1 γ1 -> WF2 γ2 -> Rel β γ1 γ2 ->
    xrun1 γ1 ls1 = Some γ1' ->
    exists β' ls2 γ2', Incl β β' /\ xrun2 γ2 ls2 = Some γ2' /\ Rel β' γ1' γ2' /\ TraceR β' ls1 ls2.
  Proof.
    induction ls1 as [|ℓ ls1 IH]; intros β γ1 γ2 γ1' W1 W2 H Hrun; cbn [Optional.xrun] in Hrun.
    - injection Hrun as <-; exists β, [], γ2.
      split; [apply incl_refl' | split; [reflexivity | split; [exact H | constructor]]].
    - destruct (xstep1 γ1 ℓ) as [γm|] eqn:Hs; [|discriminate].
      destruct (xstep_sim _ _ _ _ _ W1 W2 H Hs) as (β1 & ls & γ2m & I1 & Hls & Hr1 & Hc).
      assert (Hxs : exists lsx, xrun2 γ2 lsx = Some γ2m /\
                     forall β' tr1 tr2, Incl β1 β' -> TraceR β' tr1 tr2 -> TraceR β' (ℓ :: tr1) (lsx ++ tr2)).
      { destruct Hc as [[Hi Hc]|(ℓ2 & Hl & Hc)]; [exists ls | exists (ls ++ [ℓ2])]; split; auto;
          intros β' tr1 tr2 I Ht.
        - apply trace_internals; auto; apply TR_L; auto.
        - rewrite <- app_assoc; apply trace_internals; auto; cbn; apply TR_ext; auto.
          eapply labelr_mono'; eauto. }
      destruct Hxs as (lsx & Hrx & Htr).
      pose proof (Optional.xpreservation K_eq_dec Σ xprog1 _ _ _ W1 Hs) as W1m.
      pose proof (xrun_wf xprog2 _ _ _ W2 Hrx) as W2m.
      destruct (IH _ _ _ _ W1m W2m Hr1 Hrun) as (β' & ls2 & γ2' & I & Hr2 & Hr & Ht).
      exists β', (lsx ++ ls2), γ2'; split; [eapply incl_trans'; eauto|].
      split; [rewrite xrun2_app, Hrx; exact Hr2|].
      split; [exact Hr|]; apply Htr; auto.
  Qed.

  (** Every extended execution of the left table is matched by one of the
      right, with related end states and corresponding labels. *)
  Theorem xsubst ls1 (γ1 : State) :
    xrun1 (@init K Σ C') ls1 = Some γ1 ->
    exists β ls2 γ2, xrun2 (@init K Σ C') ls2 = Some γ2 /\ Rel β γ1 γ2 /\ TraceR β ls1 ls2.
  Proof.
    intros Hrun.
    destruct (xrun_sim ls1 empty _ _ _ (Preservation.wf_init _ _ _) (Preservation.wf_init _ _ _)
                (rel_init Σ R O G prog1) Hrun) as (β & ls2 & γ2 & _ & H2 & Hr & Ht).
    exists β, ls2, γ2; auto.
  Qed.

  (** ** Ending quiet *)
  Local Notation xquiet1 := (OptProgress.xquiet K_eq_dec Σ xprog1).
  Local Notation xquiet2 := (OptProgress.xquiet K_eq_dec Σ xprog2).

  (** A quiet extended state is quiet for the core reading of its
      components: the core begins only where the extension would after
      re-choosing presence ([OptProgress.begin_recomp]), and a stale
      Loading or Active fiber could divert or leave. *)
  Lemma xquiet_core (xprog : C -> XComponent) (γ : State) :
    OptProgress.xquiet K_eq_dec Σ xprog γ -> quiet K_eq_dec Σ (Optional.prog' K_eq_dec Σ xprog) γ.
  Proof.
    intros Q n ℓ Hin.
    assert (QD := Q n (LDivert n) ltac:(cbn; tauto)); assert (QL := Q n (LLeave n) ltac:(cbn; tauto)).
    cbn in Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
      [pose proof (Q n (LBegin n) ltac:(cbn; tauto)) as Qn | pose proof (Q n (LStep n) ltac:(cbn; tauto)) as Qn
      | pose proof (Q n (LDivert n) ltac:(cbn; tauto)) as Qn | pose proof (Q n (LLeave n) ltac:(cbn; tauto)) as Qn
      | pose proof (Q n (LUndo n) ltac:(cbn; tauto)) as Qn | pose proof (Q n (LRetireChild n) ltac:(cbn; tauto)) as Qn
      | pose proof (Q n (LUnloaded n) ltac:(cbn; tauto)) as Qn | pose proof (Q n (LRemove n) ltac:(cbn; tauto)) as Qn];
      cbn [Optional.xstep Optional.xlab] in Qn, QD, QL; try exact Qn.
    - cbn [step]; destruct (fibers γ n) as [f|] eqn:Hf; [|reflexivity].
      destruct (life f) as [[z|]| | |] eqn:Hl; try reflexivity.
      destruct (target Σ (Optional.prog' K_eq_dec Σ xprog) γ n) as [w|] eqn:Ht; [|reflexivity].
      exfalso; destruct (OptProgress.begin_recomp K_eq_dec Σ xprog γ n f w Hf Ht) as (w' & Ht').
      cbn [step] in Qn; rewrite OptProgress.fibers_recomp, Nat.eqb_refl in Qn; cbn [Calculus.life] in Qn.
      rewrite Hl, Ht' in Qn; discriminate.
    - destruct (fibers γ n) as [f|] eqn:Hf; [|cbn [step]; rewrite Hf; reflexivity].
      destruct (Optional.fresh K_eq_dec Σ xprog γ f); [exact Qn|].
      cbn [step]; rewrite Hf; destruct (life f) eqn:Hl; try reflexivity; discriminate.
    - destruct (fibers γ n) as [f|] eqn:Hf; [|cbn [step]; rewrite Hf; reflexivity].
      destruct (Optional.fresh K_eq_dec Σ xprog γ f); [exact Qn|].
      cbn [step]; rewrite Hf; destruct (life f) eqn:Hl; try reflexivity; discriminate.
    - destruct (fibers γ n) as [f|] eqn:Hf; [|cbn [step]; rewrite Hf; reflexivity].
      destruct (Optional.fresh K_eq_dec Σ xprog γ f); [exact Qn|].
      cbn [step]; rewrite Hf; destruct (life f) eqn:Hl; try reflexivity; discriminate.
  Qed.

  (** Quiet carries over from the left to a right side that is quiet for
      the core. *)
  Lemma xquiet_transfer β (γ1 γ2 : State) :
    Rel β γ1 γ2 -> xquiet1 γ1 -> quiet K_eq_dec Σ prog2 γ2 -> xquiet2 γ2.
  Proof.
    intros H Q1 Q2 n ℓ Hin.
    assert (Partner : forall f2, fibers γ2 n = Some f2 -> exists n1 f1, β n1 n /\ fibers γ1 n1 = Some f1 /\
              FibS Σ R O G prog1 β f1 f2).
    { intros f2 E2; destruct (r_dom2 _ _ _ _ _ _ _ _ H _ _ E2) as [n1 Hn].
      pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hn) as Hf; rewrite E2 in Hf.
      destruct (fibers γ1 n1) as [f1|] eqn:E1; cbn in Hf; [|contradiction].
      exists n1, f1; auto. }
    cbn in Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
      [pose proof (Q2 n (LBegin n) ltac:(cbn; tauto)) as Qc | pose proof (Q2 n (LStep n) ltac:(cbn; tauto)) as Qc
      | pose proof (Q2 n (LDivert n) ltac:(cbn; tauto)) as Qc | pose proof (Q2 n (LLeave n) ltac:(cbn; tauto)) as Qc
      | pose proof (Q2 n (LUndo n) ltac:(cbn; tauto)) as Qc | pose proof (Q2 n (LRetireChild n) ltac:(cbn; tauto)) as Qc
      | pose proof (Q2 n (LUnloaded n) ltac:(cbn; tauto)) as Qc | pose proof (Q2 n (LRemove n) ltac:(cbn; tauto)) as Qc];
      cbn [Optional.xstep Optional.xlab]; try exact Qc.
    - destruct (fibers γ2 n) as [f2|] eqn:E2; [|reflexivity].
      destruct (life f2) as [[z|]| | |] eqn:L2; try reflexivity.
      destruct (Partner f2 eq_refl) as (n1 & f1 & Hn & E1 & Hc & Hp & Hd & Hl).
      rewrite L2 in Hl; destruct (life f1) as [z1| | |] eqn:L1; cbn in Hl; try contradiction; subst z1.
      pose proof (Q1 n1 (LBegin n1) ltac:(cbn; tauto)) as Q1n; cbn [Optional.xstep] in Q1n.
      rewrite E1, L1 in Q1n.
      assert (Hrec := recomp_S β γ1 γ2 n1 n f1 f2 H Hn E1 E2 ltac:(rewrite L1; reflexivity)).
      pose proof (target_S Σ R O G prog1 prog2 β _ _ Hrec Hcat n1 n Hn) as Ht.
      cbn [step] in Q1n |- *; rewrite OptProgress.fibers_recomp, Nat.eqb_refl in Q1n |- *.
      cbn [Calculus.life] in Q1n |- *; rewrite L1 in Q1n; rewrite L2.
      destruct (target Σ prog1 (Optional.recomp Σ xprog1 γ1 n1 f1) n1); [discriminate|].
      destruct (target Σ prog2 (Optional.recomp Σ xprog2 γ2 n f2) n); [contradiction | reflexivity].
    - destruct (fibers γ2 n) as [f2|] eqn:E2; [|reflexivity].
      destruct (Optional.fresh K_eq_dec Σ xprog2 γ2 f2); [exact Qc | reflexivity].
    - destruct (fibers γ2 n) as [f2|] eqn:E2; [|reflexivity].
      destruct (Optional.fresh K_eq_dec Σ xprog2 γ2 f2) eqn:Fr; [exact Qc|].
      destruct (life f2) as [|P2 a2 w2| |] eqn:L2; try reflexivity; exfalso.
      destruct (Partner f2 eq_refl) as (n1 & f1 & Hn & E1 & Hc & Hp & Hd & Hl).
      rewrite L2 in Hl; destruct (life f1) as [|P1 a1 w1| |] eqn:L1; cbn in Hl; try contradiction.
      pose proof (Q1 n1 (LDivert n1) ltac:(cbn; tauto)) as Q1n; cbn [Optional.xstep] in Q1n.
      rewrite E1, (fresh_S β γ1 γ2 f1 f2 H Hc), Fr, L1 in Q1n; discriminate.
    - destruct (fibers γ2 n) as [f2|] eqn:E2; [|reflexivity].
      destruct (Optional.fresh K_eq_dec Σ xprog2 γ2 f2) eqn:Fr; [exact Qc|].
      destruct (life f2) as [| |a2 w2|] eqn:L2; try reflexivity; exfalso.
      destruct (Partner f2 eq_refl) as (n1 & f1 & Hn & E1 & Hc & Hp & Hd & Hl).
      rewrite L2 in Hl; destruct (life f1) as [| |a1 w1|] eqn:L1; cbn in Hl; try contradiction.
      pose proof (Q1 n1 (LLeave n1) ltac:(cbn; tauto)) as Q1n; cbn [Optional.xstep] in Q1n.
      rewrite E1, (fresh_S β γ1 γ2 f1 f2 H Hc), Fr, L1 in Q1n; discriminate.
  Qed.

  Lemma xrun_undo2 (γ : State) ls :
    Forall (UndoL (C := C')) ls -> xrun2 γ (map unx ls) = run2 γ ls.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ F; [reflexivity|].
    inversion F as [|? ? [x ->] F']; subst; cbn [map unx Optional.xrun run_labels Optional.xstep Optional.xlab].
    destruct (step2 γ (LUndo x)); [exact (IH _ F') | reflexivity].
  Qed.

  (** A left execution ending quiet is matched by a right execution
      ending quiet: catching up takes only [L-Undo] steps, which the
      extension reads as the core rule. *)
  Theorem xsubst_quiet ls1 (γ1 : State) :
    xrun1 (@init K Σ C') ls1 = Some γ1 -> xquiet1 γ1 ->
    exists β ls2 γ2, xrun2 (@init K Σ C') ls2 = Some γ2 /\ Rel β γ1 γ2 /\ TraceR β ls1 ls2 /\ xquiet2 γ2.
  Proof.
    intros Hrun Q.
    destruct (xsubst ls1 γ1 Hrun) as (β & ls2 & γ2 & H2 & Hr & Ht).
    pose proof (xrun_wf xprog1 _ _ _ (Preservation.wf_init _ _ _) Hrun) as W1.
    pose proof (xrun_wf xprog2 _ _ _ (Preservation.wf_init _ _ _) H2) as W2.
    destruct (catch_up_undo K_eq_dec Σ R O G prog1 prog2 Hcat β γ1 γ2 W1 W2 (xquiet_core xprog1 γ1 Q) Hr)
      as (ls & γ2' & F & H3 & Hr' & Q').
    exists β, (ls2 ++ map unx ls), γ2'; split; [rewrite xrun2_app, H2, xrun_undo2; [exact H3 | exact F]|].
    split; [exact Hr'|]; split.
    - apply trace_app_internal; [exact Ht|].
      apply Forall_map; apply (Forall_impl _ (fun ℓ (Hu : UndoL ℓ) => internal_unx ℓ
        (let (x, E) := Hu in ex_intro _ x (or_intror E))) F).
    - exact (xquiet_transfer β γ1 γ2' Hr' Q Q').
  Qed.
End SubstOptional.

Section Flip.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).

  Local Notation fR := (fun k (x y : St Σ) => R k y x).
  Local Notation fO := (fun k (x y : Out Σ) => O k y x).

  Lemma xcomps_flip (x1 x2 : @Optional.XComponent K Σ C) :
    XCompS K_eq_dec Σ R O G x1 x2 -> XCompS K_eq_dec Σ fR fO G x2 x1.
  Proof.
    intros (Hd & Ho & Hp & Hr & Hb & Hg & Hgo).
    split; [auto|]; split; [auto|]; split; [auto|]; split; [auto|]; split; [|split].
    - intros S; rewrite <- Hd, <- Ho, <- Hp; apply progs_flip, Hb.
    - intros k Hk; apply Hg; rewrite Hd; exact Hk.
    - intros k Hk; apply Hgo; rewrite Ho; exact Hk.
  Qed.

  Context (xprog1 xprog2 : C -> @Optional.XComponent K Σ C)
          (Hcx : forall c, XCompS K_eq_dec Σ R O G (xprog1 c) (xprog2 c)).

  (** Every extended execution of the right table is matched by one of
      the left. *)
  Theorem xsubst_back ls2 γ2 :
    Optional.xrun K_eq_dec Σ xprog2 (@init K Σ (@Optional.C' K C)) ls2 = Some γ2 ->
    exists β ls1 γ1, Optional.xrun K_eq_dec Σ xprog1 (@init K Σ (@Optional.C' K C)) ls1 = Some γ1 /\
      Rel Σ fR fO G (Optional.prog' K_eq_dec Σ xprog2) β γ2 γ1 /\ TraceR β ls2 ls1.
  Proof. exact (xsubst K_eq_dec Σ fR fO G xprog2 xprog1 (fun c => xcomps_flip _ _ (Hcx c)) ls2 γ2). Qed.

  (** The same, ending quiet. *)
  Theorem xsubst_quiet_back ls2 γ2 :
    Optional.xrun K_eq_dec Σ xprog2 (@init K Σ (@Optional.C' K C)) ls2 = Some γ2 ->
    OptProgress.xquiet K_eq_dec Σ xprog2 γ2 ->
    exists β ls1 γ1, Optional.xrun K_eq_dec Σ xprog1 (@init K Σ (@Optional.C' K C)) ls1 = Some γ1 /\
      Rel Σ fR fO G (Optional.prog' K_eq_dec Σ xprog2) β γ2 γ1 /\ TraceR β ls2 ls1 /\
      OptProgress.xquiet K_eq_dec Σ xprog1 γ1.
  Proof. exact (xsubst_quiet K_eq_dec Σ fR fO G xprog2 xprog1 (fun c => xcomps_flip _ _ (Hcx c)) ls2 γ2). Qed.
End Flip.
