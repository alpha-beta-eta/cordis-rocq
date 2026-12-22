(** * Projecting a run onto a closed set of components (docs/properties/LOCALITY.md §4.2, C-loc)

    The service-state part of C-loc. [U] ([ub]) is closed under
    providers and co-providers, under spawning both ways, and holds
    every component that may operate on a key [U] may provide
    ([Foot(U) ⊆ U]). Every state of a run is projected onto [U]
    ([proj]): the fibers of [U], the bindings they own, the counter and
    the logs. A step of a fiber of [U] is a step of the program that
    replaces the outside components by an empty one ([progU]) on the
    projection ([sim_step]); a step outside [U] only extends the
    projection by a larger counter and log entries above it ([Ext],
    [frame_step]), which keeps every invariant the core confluence
    proof uses. Along the run the projection keeps them for [progU]
    ([JInv]), with the inputs renumbered as [U] sees them ([tr]): an
    insertion outside [U] is one that is at once disposed and gone.

    [closure_state]: two runs whose inputs leave [U] the same roots
    ([scomps (tr ins1) = scomps (tr ins2)]; inputs outside [U] may differ
    freely), at whose ends the fibers of [U] are settled and none of them failed, agree on [U],
    service state included. Nothing is assumed of the outside
    components beyond the closure conditions. [closure_stateR]: the
    same with reactions anywhere ([ReactConf.DRunR]), given the same
    surviving reactions on the fibers of [U] ([RxMatchU]). *)

From Stdlib Require Import List PeanoNat Bool Lia Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode SpawnConf Dynamic.
From Cordis Require ReactSurv ReactConf ProjEpisode.
Import ListNotations.

Section Ext.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation WF := (WF K_eq_dec Σ prog).

  (** [γ'] is [γ] with a larger counter and new log entries above it. *)
  Record Ext (γ γ' : State) : Prop := {
    x_next : next γ <= next γ';
    x_fib : forall m, fibers γ' m = fibers γ m;
    x_bind : forall k, binds γ' k = binds γ k;
    x_op : forall t, t < next γ -> oplog γ' t = oplog γ t;
    x_ini : forall p, p < next γ -> inilog γ' p = inilog γ p }.

  Lemma ext_trans γ1 γ2 γ3 : Ext γ1 γ2 -> Ext γ2 γ3 -> Ext γ1 γ3.
  Proof.
    intros [N1 F1 B1 O1 I1] [N2 F2 B2 O2 I2]; constructor.
    - lia.
    - intros m; rewrite F2, F1; reflexivity.
    - intros k; rewrite B2, B1; reflexivity.
    - intros t Ht; rewrite O2 by lia; exact (O1 t Ht).
    - intros p Hp; rewrite I2 by lia; exact (I1 p Hp).
  Qed.

  Lemma wf_ext γ γ' : WF γ -> Ext γ γ' -> WF γ'.
  Proof.
    intros W X; pose proof (x_fib _ _ X) as Ef; pose proof (x_bind _ _ X) as Eb.
    pose proof (x_next _ _ X) as Hn.
    constructor.
    - intros n f H; rewrite Ef in H; pose proof (wf_names _ _ _ _ W n f H); lia.
    - intros k b H; rewrite Eb in H; pose proof (wf_pids _ _ _ _ W k b H); lia.
    - intros n f m H Hm; rewrite Ef in H; pose proof (wf_spawn_lt _ _ _ _ W n f m H Hm); lia.
    - intros m fm q H Hp; rewrite Ef in H; rewrite Ef; exact (wf_parent _ _ _ _ W m fm q H Hp).
    - intros m n fm fn Hmn Hm Hn'; rewrite Ef in Hm, Hn'; exact (wf_disjoint _ _ _ _ W m n fm fn Hmn Hm Hn').
    - intros n f k p H Hin; rewrite Ef in H; rewrite Eb; exact (wf_view _ _ _ _ W n f k p H Hin).
    - intros n f H; rewrite Ef in H; exact (wf_view_keys _ _ _ _ W n f H).
    - intros k b H; rewrite Eb in H; rewrite Ef; exact (wf_bind _ _ _ _ W k b H).
    - intros n f k p H Hin; rewrite Ef in H; rewrite Eb; exact (wf_uprov _ _ _ _ W n f k p H Hin).
    - intros n f H; rewrite Ef in H; exact (wf_uprov_unique _ _ _ _ W n f H).
  Qed.

  Lemma tinv_ext γ γ' : TInvW K_eq_dec Σ prog γ -> Ext γ γ' -> TInvW K_eq_dec Σ prog γ'.
  Proof.
    intros [W Pv I2 SO] X; pose proof (x_fib _ _ X) as Ef; pose proof (x_bind _ _ X) as Eb.
    constructor.
    - exact (wf_ext γ γ' W X).
    - destruct Pv as [PF TD]; constructor.
      + intros m f H; rewrite Ef in H; exact (ProvF_mono Σ prog _ _ f (x_next _ _ X) (PF m f H)).
      + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2; rewrite Ef in H1, H2.
        exact (TD m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2).
    - destruct I2 as [PU SP]; constructor.
      + intros k1 k2 b1 b2 H1 H2; rewrite Eb in H1, H2; exact (PU k1 k2 b1 b2 H1 H2).
      + intros x f m fm Hx Hin Hm; rewrite Ef in Hx, Hm; exact (SP x f m fm Hx Hin Hm).
    - intros x f m fm Hx Hin Hm; rewrite Ef in Hx, Hm; exact (SO x f m fm Hx Hin Hm).
  Qed.

  Lemma cinv0_ext γ γ' : CInv0 K_eq_dec Σ prog γ -> Ext γ γ' -> CInv0 K_eq_dec Σ prog γ'.
  Proof.
    intros [T PI] X; constructor; [exact (tinv_ext γ γ' T X)|].
    intros m f H; rewrite (x_fib _ _ X) in H; exact (PI m f H).
  Qed.

  Lemma sinv_ext γ γ' : SInv K_eq_dec Σ prog γ -> Ext γ γ' -> SInv K_eq_dec Σ prog γ'.
  Proof.
    intros SI X; pose proof (x_fib _ _ X) as Ef; pose proof (x_bind _ _ X) as Eb.
    assert (F : FR Σ γ γ').
    { intros m f' H; right; exists f', []; rewrite Ef in H; auto. }
    constructor.
    - exact (cinv0_ext γ γ' (s_c _ _ _ _ SI) X).
    - exact (gf_frame K_eq_dec Σ prog γ γ' SI F (x_op _ _ X)).
    - apply (inv_frame K_eq_dec Σ prog γ γ' SI); [intros k b H; rewrite Eb in H; exact H
                                                    | exact (x_ini _ _ X) | exact (x_op _ _ X) |].
      intros k b t _; unfold Item; split; intros (m & fm & g & H & I); exists m, fm, g;
        [rewrite Ef in H | rewrite Ef]; auto.
  Qed.

  Lemma sinvw_ext γ γ' : SInvW K_eq_dec Σ prog γ -> Ext γ γ' -> SInvW K_eq_dec Σ prog γ'.
  Proof.
    intros SI X; pose proof (x_fib _ _ X) as Ef; pose proof (x_bind _ _ X) as Eb.
    assert (F : FR Σ γ γ').
    { intros m f' H; right; exists f', []; rewrite Ef in H; auto. }
    constructor.
    - destruct (sw_c _ _ _ _ SI) as [W [PF TD]]; split; [exact (wf_ext γ γ' W X)|]; constructor.
      + intros m f H; rewrite Ef in H; exact (ProvF_mono Σ prog _ _ f (x_next _ _ X) (PF m f H)).
      + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2; rewrite Ef in H1, H2.
        exact (TD m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2).
    - exact (gf_frame_w K_eq_dec Σ prog γ γ' SI F (x_op _ _ X)).
    - apply (inv_frame_w K_eq_dec Σ prog γ γ' SI); [intros k b H; rewrite Eb in H; exact H
                                                    | exact (x_ini _ _ X) | exact (x_op _ _ X) |].
      intros k b t _; unfold Item; split; intros (m & fm & g & H & I); exists m, fm, g;
        [rewrite Ef in H | rewrite Ef]; auto.
  Qed.

  Lemma pinv_ext γ γ' : PInv K_eq_dec Σ prog γ -> Ext γ γ' -> PInv K_eq_dec Σ prog γ'.
  Proof.
    intros [SI EP] X; constructor; [exact (sinv_ext γ γ' SI X)|].
    apply (ep_frame K_eq_dec Σ prog γ γ' SI EP (x_ini _ _ X) (x_op _ _ X)).
    - intros m fm' H _; rewrite (x_fib _ _ X) in H; exists fm'; auto.
    - intros m f' H; right; exists f'; rewrite (x_fib _ _ X) in H; auto.
  Qed.

  Lemma sl_ext γ γ' : SLInv Σ γ -> Ext γ γ' -> SLInv Σ γ'.
  Proof.
    intros [SLl SLn SLp] X; pose proof (x_fib _ _ X) as Ef; constructor.
    - intros n f m H Hin; rewrite Ef in H; unfold Live; rewrite Ef; exact (SLl n f m H Hin).
    - intros n f H; rewrite Ef in H; exact (SLn n f H).
    - intros m fm q H Hp; rewrite Ef in H; exact (SLp m fm q H Hp).
  Qed.

  Lemma ledger_ext γ γ' rs done : Ledger Σ γ rs done -> Ext γ γ' -> Ledger Σ γ' rs done.
  Proof.
    intros [Ll Ln Lt Ld La Lr] X; pose proof (x_fib _ _ X) as Ef; constructor; auto.
    - intros n Hn; pose proof (Lt n Hn); pose proof (x_next _ _ X); lia.
    - intros i n Hn; rewrite Ef; exact (La i n Hn).
    - intros n f H Hp; rewrite Ef in H; exact (Lr n f H Hp).
  Qed.
End Ext.

(** ** Quiet on an upward-closed set of components

    [quiet_settled] asks every fiber to be stuck and [Above] to be
    well-founded on all components. Its proof only looks upward from the
    fiber at hand: at the fibers that depend on it, and at its children.
    So it is enough that the fibers of a set closed upward under [Above]
    be stuck, and that [Above] be well-founded from that set. *)
Section QuietOn.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation target := (target Σ prog).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).

  Variable P : C -> Prop.
  Hypothesis Pup : forall c c', P c -> Above Σ prog c c' -> P c'.
  Hypothesis Pacc : forall c, P c -> Acc (fun c' c => Above Σ prog c c') c.

  (** No fiber of a component in [P] can take a lifecycle step. *)
  Definition QuietOn (γ : State) : Prop :=
    forall n f ℓ, fibers γ n = Some f -> P (fcomp f) -> In ℓ (lifecycle_labels n) -> step γ ℓ = None.

  (** Only the components of fibers present in [γ] are looked at above
      a fiber: well-foundedness of [Above] restricted to them
      ([Progress.AboveIn]), from [P], is enough. *)
  Theorem quiet_settled_on_in (γ : State) :
    (forall c, P c -> Acc (AboveIn Σ prog γ) c) ->
    WF γ -> Inv2 Σ prog γ -> QuietOn γ ->
    forall n f, fibers γ n = Some f -> P (fcomp f) -> settled_fiber Σ prog γ n f.
  Proof.
    intros HAcc W [PU SP] Q.
    assert (NoLoad : forall m fm P0 acc w, fibers γ m = Some fm -> P (fcomp fm) ->
              life fm = Loading Σ P0 acc w -> False).
    { intros m fm P0 acc w Hm Pm Hl.
      pose proof (Q m fm (LStep m) Hm Pm ltac:(cbn; tauto)) as E1.
      pose proof (Q m fm (LDivert m) Hm Pm ltac:(cbn; tauto)) as E2.
      cbn [Calculus.step] in E1, E2; rewrite Hm, Hl in E1, E2.
      destruct P0; cbn [may_step] in E1; try discriminate;
        destruct (target_is K_eq_dec Σ prog γ m w); discriminate. }
    assert (NoLeave : forall m fm acc w, fibers γ m = Some fm -> P (fcomp fm) ->
              life fm = Active Σ acc w -> target γ m <> Some w -> False).
    { intros m fm acc w Hm Pm Hl Ht.
      pose proof (Q m fm (LLeave m) Hm Pm ltac:(cbn; tauto)) as E.
      cbn [Calculus.step] in E; rewrite Hm, Hl in E.
      destruct (target_is K_eq_dec Σ prog γ m w) eqn:Et; [|discriminate].
      apply (target_is_spec K_eq_dec Σ prog) in Et; contradiction. }
    assert (NoU : forall c, Acc (AboveIn Σ prog γ) c -> P c ->
              forall n f, fibers γ n = Some f -> fcomp f = c ->
              forall acc w z, life f <> Unloading Σ acc w z).
    { intros c HAc; induction HAc as [c _ IH].
      intros Pc n f Hn Hc acc w z Hl.
      assert (Pn : P (fcomp f)) by (rewrite Hc; exact Pc).
      destruct acc as [|u acc].
      { pose proof (Q n f (LUnloaded n) Hn Pn ltac:(cbn; tauto)) as E.
        cbn [Calculus.step] in E; rewrite Hn, Hl in E; discriminate. }
      pose proof (Q n f (LUndo n) Hn Pn ltac:(cbn; tauto)) as E.
      cbn [Calculus.step] in E; rewrite Hn, Hl in E.
      assert (Blocked : forall m fm, fibers γ m = Some fm -> Above Σ prog c (fcomp fm) ->
                target γ m = None -> is_installed Σ (life fm) = true -> False).
      { intros m fm Hm HA Ht Hi.
        assert (Pm : P (fcomp fm)) by exact (Pup c _ Pc HA).
        destruct (life fm) as [z'|P' acc' w'|acc' w'|acc' w' z'] eqn:Hlm.
        - discriminate.
        - exact (NoLoad m fm P' acc' w' Hm Pm Hlm).
        - apply (NoLeave m fm acc' w' Hm Pm Hlm); rewrite Ht; discriminate.
        - exact (IH (fcomp fm) (conj HA (ex_intro _ m (ex_intro _ fm (conj Hm eq_refl))))
                    Pm m fm Hm eq_refl acc' w' z' Hlm). }
      assert (NoRelied : forall k p, In (UProv Σ k p) (u :: acc) ->
                relied Σ γ n p = true -> False).
      { intros k p Hu0 Hr.
        unfold relied in Hr; apply existsb_exists in Hr as (m & _ & Hm).
        apply andb_true_iff in Hm as [Hmn Hres].
        apply negb_true_iff, Nat.eqb_neq in Hmn.
        unfold resolves in Hres.
        destruct (fibers γ m) as [fm|] eqn:Hfm; [|discriminate].
        apply andb_true_iff in Hres as [Hinst Hex].
        apply existsb_exists in Hex as ([k' p'] & Hin' & Hp'); cbn in Hp'.
        apply Nat.eqb_eq in Hp'; subst p'.
        assert (Hu : In (UProv Σ k p) (acc_of Σ (life f))) by (rewrite Hl; exact Hu0).
        destruct (wf_uprov K_eq_dec Σ prog γ W n f k p Hn Hu) as (b0 & Hb0 & Hpb0 & Hob0).
        destruct (wf_view K_eq_dec Σ prog γ W m fm k' p Hfm Hin') as (b1 & Hb1 & Hpb1 & _).
        assert (Hkk : k' = k) by (apply (PU k' k b1 b0 Hb1 Hb0); congruence).
        subst k'.
        assert (Hkd : In k (deps Σ (prog (fcomp fm)))).
        { pose proof (wf_view_keys K_eq_dec Σ prog γ W m fm Hfm Hinst) as Hk.
          unfold fdeps in Hk; rewrite <- Hk; apply in_map_iff; exists (k, p); auto. }
        apply (Blocked m fm Hfm); [| |exact Hinst].
        + left; exists k; split; [|exact Hkd].
          destruct (wf_bind K_eq_dec Σ prog γ W k b0 Hb0) as (fo & Ho & _ & Hko & _).
          rewrite Hob0, Hn in Ho; injection Ho as <-.
          rewrite <- Hc; apply (kmem_In K_eq_dec); exact Hko.
        + apply (target_none Σ prog γ m fm k Hfm Hkd).
          unfold visible; rewrite Hb0, Hob0, Hn, Hl; reflexivity. }
      assert (Hh : held Σ γ n (u :: acc) = false).
      { destruct (held Σ γ n (u :: acc)) eqn:Hh; [|reflexivity].
        exfalso; unfold held in Hh; apply existsb_exists in Hh as (u' & Hin & Hu').
        destruct u' as [k p t g|k p|m]; try discriminate.
        exact (NoRelied k p Hin Hu'). }
      rewrite Hh in E.
      destruct u as [k p t g|k p|m]; cbn [undo_step] in E.
      - destruct (binds Σ γ k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|]; discriminate.
      - destruct (relied Σ γ n p) eqn:Hr.
        + exact (NoRelied k p (or_introl eq_refl) Hr).
        + destruct (binds Σ γ k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|]; discriminate.
      - destruct (fibers γ m) as [fm|] eqn:Hfm; [|discriminate].
        pose proof (Q n f (LRetireChild n) Hn Pn ltac:(cbn; tauto)) as E4.
        cbn [Calculus.step] in E4; rewrite Hn, Hl, Hfm, Hh in E4; cbn [orb] in E4.
        destruct (disposed fm) eqn:Hd; [|discriminate].
        assert (HA : Above Σ prog c (fcomp fm)).
        { right; rewrite <- Hc.
          apply (SP n f m fm Hn); [rewrite Hl; left; reflexivity | exact Hfm]. }
        destruct (is_installed Σ (life fm)) eqn:Hi.
        + apply (Blocked m fm Hfm HA); [|exact Hi].
          unfold Calculus.target; rewrite Hfm, Hd; reflexivity.
        + destruct (life fm) as [z'| | |] eqn:Hlm; try discriminate.
          pose proof (Q m fm (LRemove m) Hfm (Pup c _ Pc HA) ltac:(cbn; tauto)) as E5.
          cbn [Calculus.step] in E5; rewrite Hfm, Hlm, Hd in E5.
          rewrite (has_child_inactive K_eq_dec Σ prog γ m fm W Hfm) in E5 by (rewrite Hlm; reflexivity).
          discriminate. }
    intros n f Hn Pn; unfold settled_fiber.
    destruct (life f) as [[e|]|P0 acc w|acc w|acc w z] eqn:Hl.
    - destruct (disposed f) eqn:Hd; [|reflexivity].
      pose proof (Q n f (LRemove n) Hn Pn ltac:(cbn; tauto)) as E.
      cbn [Calculus.step] in E; rewrite Hn, Hl, Hd in E.
      rewrite (has_child_inactive K_eq_dec Σ prog γ n f W Hn) in E by (rewrite Hl; reflexivity).
      discriminate.
    - assert (Hd : disposed f = false).
      { destruct (disposed f) eqn:Hd; [|reflexivity].
        pose proof (Q n f (LRemove n) Hn Pn ltac:(cbn; tauto)) as E.
        cbn [Calculus.step] in E; rewrite Hn, Hl, Hd in E.
        rewrite (has_child_inactive K_eq_dec Σ prog γ n f W Hn) in E by (rewrite Hl; reflexivity).
        discriminate. }
      split; [exact Hd|].
      destruct (target γ n) as [w|] eqn:Ht; [|reflexivity].
      pose proof (Q n f (LBegin n) Hn Pn ltac:(cbn; tauto)) as E.
      cbn [Calculus.step] in E; rewrite Hn, Hl, Ht in E; discriminate.
    - exact (NoLoad n f P0 acc w Hn Pn Hl).
    - destruct (target γ n) as [w'|] eqn:Ht.
      + destruct (view_eq_dec K_eq_dec w w') as [->|Hne]; [reflexivity|].
        exfalso; apply (NoLeave n f acc w Hn Pn Hl); rewrite Ht; congruence.
      + exfalso; apply (NoLeave n f acc w Hn Pn Hl); rewrite Ht; discriminate.
    - exact (NoU (fcomp f) (HAcc _ Pn) Pn n f Hn eq_refl acc w z Hl).
  Qed.

  Theorem quiet_settled_on (γ : State) :
    WF γ -> Inv2 Σ prog γ -> QuietOn γ ->
    forall n f, fibers γ n = Some f -> P (fcomp f) -> settled_fiber Σ prog γ n f.
  Proof.
    apply quiet_settled_on_in; intros c Pc; pose proof (Pacc c Pc) as A; revert Pc.
    induction A as [c _ IH]; intros Pc; constructor; intros c' [HA _]; exact (IH c' HA (Pup c c' Pc HA)).
  Qed.
End QuietOn.

(** ** The projection *)

Section Proj.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation WF := (WF K_eq_dec Σ prog).

  Variable ub : C -> bool.

  (** A key of [U]: every component that may provide it is in [U]. *)
  Definition UK (k : K) : Prop := forall c, In k (cprovs c) -> ub c = true.

  (** [U] is closed under providers and co-providers, under spawning
      both ways, and holds every component that may operate on its keys. *)
  Hypothesis Hdep : forall c c' k, ub c = true -> In k (cdeps c) -> In k (cprovs c') -> ub c' = true.
  Hypothesis Hcop : forall c c' k, ub c = true -> In k (cprovs c) -> In k (cprovs c') -> ub c' = true.
  Hypothesis Hkid : forall c c', Spawns Σ prog c c' -> ub c = ub c'.
  Hypothesis Hfoot : forall c c' k a, ub c = true -> In k (cprovs c) -> OpAt Σ k a (cbody c') ->
    ub c' = true.

  Definition dummy : @Component K Σ C := mkComponent [] [] PDone [].
  Definition progU (c : C) : @Component K Σ C := if ub c then prog c else dummy.

  Definition projF (o : option Fiber) : option Fiber :=
    match o with Some f => if ub (fcomp f) then Some f else None | None => None end.

  Definition projB (γ : State) (k : K) : option (Binding Σ) :=
    match binds γ k with
    | Some b => match fibers γ (owner b) with
                | Some fo => if ub (fcomp fo) then Some b else None
                | None => None end
    | None => None
    end.

  Definition proj (γ : State) : State :=
    mkState Σ (next γ) (fun m => projF (fibers γ m)) (projB γ) (oplog γ) (inilog γ).

  Lemma progU_in c : ub c = true -> progU c = prog c.
  Proof. intros H; unfold progU; rewrite H; reflexivity. Qed.

  Lemma proj_fib_u γ m f : fibers γ m = Some f -> ub (fcomp f) = true -> fibers (proj γ) m = Some f.
  Proof. intros H Hu; cbn; rewrite H; cbn; rewrite Hu; reflexivity. Qed.

  Lemma proj_fib_inv γ m f : fibers (proj γ) m = Some f -> fibers γ m = Some f /\ ub (fcomp f) = true.
  Proof.
    cbn; destruct (fibers γ m) as [g|]; cbn; [|discriminate].
    destruct (ub (fcomp g)) eqn:Hu; [intros [= <-]; auto|discriminate].
  Qed.

  (** A key a fiber of [U] depends on, or provides, is a key of [U]. *)
  Lemma uk_dep c k : ub c = true -> In k (cdeps c) -> UK k.
  Proof. intros Hu Hk c' Hp; exact (Hdep c c' k Hu Hk Hp). Qed.

  Lemma uk_prov c k : ub c = true -> In k (cprovs c) -> UK k.
  Proof. intros Hu Hk c' Hp; exact (Hcop c c' k Hu Hk Hp). Qed.

  (** At a key of [U] the projection keeps the binding. *)
  Lemma projB_uk γ k : WF γ -> UK k -> projB γ k = binds γ k.
  Proof.
    intros W Hk; unfold projB; destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hko & _).
    rewrite Hfo; rewrite (Hk _ (kmem_In K_eq_dec k _ Hko)); reflexivity.
  Qed.

  Lemma visible_uk γ k : WF γ -> UK k -> visible Σ (proj γ) k = visible Σ γ k.
  Proof.
    intros W Hk; unfold Calculus.visible.
    change (binds (proj γ) k) with (projB γ k); rewrite (projB_uk γ k W Hk).
    destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hko & _).
    rewrite (proj_fib_u γ _ fo Hfo (Hk _ (kmem_In K_eq_dec k _ Hko))), Hfo; reflexivity.
  Qed.

  Lemma resolve_uk γ ks : WF γ -> (forall k, In k ks -> UK k) ->
    resolve Σ (proj γ) ks = resolve Σ γ ks.
  Proof.
    intros W; induction ks as [|k ks IH]; intros H; cbn; [reflexivity|].
    rewrite (visible_uk γ k W (H k (or_introl eq_refl))), IH; [reflexivity|].
    intros k' Hk'; apply H; right; exact Hk'.
  Qed.

  Lemma target_u γ n f : WF γ -> fibers γ n = Some f -> ub (fcomp f) = true ->
    target Σ progU (proj γ) n = target Σ prog γ n.
  Proof.
    intros W Hn Hu; unfold Calculus.target; rewrite (proj_fib_u γ n f Hn Hu), Hn.
    destruct (disposed f); [reflexivity|].
    rewrite (progU_in _ Hu); apply resolve_uk; [exact W|].
    intros k Hk; exact (uk_dep _ k Hu Hk).
  Qed.

  Lemma target_is_u γ n f w : WF γ -> fibers γ n = Some f -> ub (fcomp f) = true ->
    target_is K_eq_dec Σ progU (proj γ) n w = target_is K_eq_dec Σ prog γ n w.
  Proof. intros W Hn Hu; unfold Calculus.target_is; rewrite (target_u γ n f W Hn Hu); reflexivity. Qed.

  Lemma names_proj γ : names Σ (proj γ) = names Σ γ.
  Proof. reflexivity. Qed.

  Lemma resolves_proj γ m p : resolves Σ (proj γ) m p = true -> resolves Σ γ m p = true.
  Proof.
    unfold resolves; destruct (fibers (proj γ) m) as [f|] eqn:Hm; [|discriminate].
    apply proj_fib_inv in Hm as [Hm _]; rewrite Hm; exact (fun H => H).
  Qed.

  Lemma relied_proj γ n p : relied Σ (proj γ) n p = true -> relied Σ γ n p = true.
  Proof.
    unfold relied; rewrite names_proj; intros H; apply existsb_exists in H as (m & Hin & Hm).
    apply existsb_exists; exists m; split; [exact Hin|].
    apply andb_prop in Hm as [H1 H2]; rewrite H1, (resolves_proj γ m p H2); reflexivity.
  Qed.

  Lemma held_proj γ n acc : held Σ γ n acc = false -> held Σ (proj γ) n acc = false.
  Proof.
    unfold held; induction acc as [|u acc IH]; cbn [existsb]; [reflexivity|].
    intros H; apply orb_false_iff in H as [H1 H2]; rewrite (IH H2), orb_false_r.
    destruct u as [k p t g|k p|m]; try reflexivity.
    destruct (relied Σ (proj γ) n p) eqn:E; [|reflexivity].
    rewrite (relied_proj γ n p E) in H1; discriminate.
  Qed.

  Lemma has_child_back γ n : has_child Σ (proj γ) n = true -> has_child Σ γ n = true.
  Proof.
    unfold has_child; rewrite names_proj; intros E.
    apply existsb_exists in E as (m & Hin & Hm).
    destruct (fibers (proj γ) m) as [f|] eqn:Hf; [|discriminate].
    apply proj_fib_inv in Hf as [Hf _].
    apply existsb_exists; exists m; split; [exact Hin|rewrite Hf; exact Hm].
  Qed.

  Lemma has_child_proj γ n : has_child Σ γ n = false -> has_child Σ (proj γ) n = false.
  Proof.
    intros H; destruct (has_child Σ (proj γ) n) eqn:E; [|reflexivity].
    rewrite (has_child_back γ n E) in H; discriminate.
  Qed.

  (** Conflicts of a component of [U] are with components of [U]. *)
  Lemma conflict_u γ c : ub c = true ->
    conflict K_eq_dec Σ progU (proj γ) c = conflict K_eq_dec Σ prog γ c.
  Proof.
    intros Hu; unfold conflict; rewrite names_proj, (progU_in c Hu).
    apply eq_true_iff_eq; rewrite !existsb_exists; split; intros (m & Hin & Hm); exists m; split; auto.
    - destruct (fibers (proj γ) m) as [f|] eqn:Hf; [|discriminate].
      apply proj_fib_inv in Hf as [Hf Hfu]; rewrite Hf; rewrite (progU_in _ Hfu) in Hm; exact Hm.
    - destruct (fibers γ m) as [f|] eqn:Hf; [|discriminate].
      apply existsb_exists in Hm as (k & Hk & Hk2).
      assert (Hfu : ub (fcomp f) = true)
        by exact (Hcop c (fcomp f) k Hu Hk (kmem_In K_eq_dec k _ Hk2)).
      rewrite (proj_fib_u γ m f Hf Hfu), (progU_in _ Hfu).
      apply existsb_exists; exists k; auto.
  Qed.
  (** ** Pointwise equal states *)

  Record StEq (a b : State) : Prop := {
    e_next : next a = next b;
    e_fib : forall m, fibers a m = fibers b m;
    e_bind : forall k, binds a k = binds b k;
    e_op : forall t, oplog a t = oplog b t;
    e_ini : forall p, inilog a p = inilog b p }.

  Lemma steq_trans a b c : StEq a b -> StEq b c -> StEq a c.
  Proof.
    intros [N1 F1 B1 O1 I1] [N2 F2 B2 O2 I2]; constructor; congruence.
  Qed.

  Lemma steq_ext a b : StEq a b -> Ext Σ a b.
  Proof.
    intros [N F B O I]; constructor; [lia|intros; symmetry; auto ..].
  Qed.

  Lemma steq_set_fiber a b n f : StEq a b -> StEq (set_fiber Σ a n f) (set_fiber Σ b n f).
  Proof.
    intros [N F B O I]; constructor; cbn; auto.
    intros m; unfold fupd; rewrite F; reflexivity.
  Qed.

  Lemma steq_set_life a b n f L : StEq a b -> StEq (set_life Σ a n f L) (set_life Σ b n f L).
  Proof. apply steq_set_fiber. Qed.

  Lemma steq_bump a b : StEq a b -> StEq (bump Σ a) (bump Σ b).
  Proof. intros [N F B O I]; constructor; cbn; auto. Qed.

  Lemma steq_log_op a b t op : StEq a b -> StEq (log_op Σ a t op) (log_op Σ b t op).
  Proof. intros [N F B O I]; constructor; cbn; auto; intros t'; rewrite O; reflexivity. Qed.

  Lemma steq_log_ini a b p s : StEq a b -> StEq (log_ini Σ a p s) (log_ini Σ b p s).
  Proof. intros [N F B O I]; constructor; cbn; auto; intros p'; rewrite I; reflexivity. Qed.

  (** ** The projection commutes with the updates of a step of [U] *)

  Lemma proj_set_fiber γ n f fo :
    fibers γ n = Some fo -> fcomp f = fcomp fo -> ub (fcomp f) = true ->
    StEq (set_fiber Σ (proj γ) n f) (proj (set_fiber Σ γ n f)).
  Proof.
    intros Hn Hc Hu; constructor; cbn; auto.
    - intros m; unfold fupd; destruct (Nat.eqb_spec m n); cbn; [rewrite Hu|]; reflexivity.
    - intros k; unfold projB; cbn; destruct (binds γ k) as [b|]; [|reflexivity].
      unfold fupd; destruct (Nat.eqb_spec (owner b) n) as [E|_]; [|reflexivity].
      rewrite E, Hn, Hu, <- Hc, Hu; reflexivity.
  Qed.

  Lemma proj_set_life γ n f L :
    fibers γ n = Some f -> ub (fcomp f) = true ->
    StEq (set_life Σ (proj γ) n f L) (proj (set_life Σ γ n f L)).
  Proof. intros Hn Hu; exact (proj_set_fiber γ n (mkFiber Σ (fcomp f) (parent f) (disposed f) L) f Hn eq_refl Hu). Qed.

  Lemma proj_bupd_some γ k b fo :
    fibers γ (owner b) = Some fo -> ub (fcomp fo) = true ->
    StEq (with_binds Σ (proj γ) (bupd K_eq_dec Σ (binds (proj γ)) k (Some b)))
         (proj (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k (Some b)))).
  Proof.
    intros Ho Hu; constructor; cbn; auto.
    intros k'; unfold projB, bupd; cbn; destruct (keqb K_eq_dec k' k); [|reflexivity].
    rewrite Ho, Hu; reflexivity.
  Qed.

  Lemma proj_bupd_none γ k :
    StEq (with_binds Σ (proj γ) (bupd K_eq_dec Σ (binds (proj γ)) k None))
         (proj (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k None))).
  Proof.
    constructor; cbn; auto.
    intros k'; unfold projB, bupd; cbn; destruct (keqb K_eq_dec k' k); reflexivity.
  Qed.

  Lemma proj_fupd_new γ m g :
    WF γ -> fibers γ m = None -> ub (fcomp g) = true ->
    StEq (with_fibers Σ (proj γ) (fupd Σ (fibers (proj γ)) m (Some g)))
         (proj (with_fibers Σ γ (fupd Σ (fibers γ) m (Some g)))).
  Proof.
    intros W Hm Hu; constructor; cbn; auto.
    - intros m'; unfold fupd; destruct (Nat.eqb_spec m' m); cbn; [rewrite Hu|]; reflexivity.
    - intros k; unfold projB; cbn; destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
      destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _).
      unfold fupd; destruct (Nat.eqb_spec (owner b) m) as [E|_]; [congruence|reflexivity].
  Qed.

  Lemma proj_bump γ : StEq (bump Σ (proj γ)) (proj (bump Σ γ)).
  Proof. constructor; reflexivity. Qed.

  Lemma proj_log_op γ t op : StEq (log_op Σ (proj γ) t op) (proj (log_op Σ γ t op)).
  Proof. constructor; reflexivity. Qed.

  Lemma proj_log_ini γ p s : StEq (log_ini Σ (proj γ) p s) (proj (log_ini Σ γ p s)).
  Proof. constructor; reflexivity. Qed.
  Lemma binds_proj γ k : binds (proj γ) k = projB γ k.
  Proof. reflexivity. Qed.

  (** ** A load step of [U] *)

  Lemma sim_load γ x fx P acc w :
    WF γ -> fibers γ x = Some fx -> ub (fcomp fx) = true -> (forall c, SpawnIn Σ c P -> ub c = true) ->
    StEq (load_step K_eq_dec Σ progU (proj γ) x fx P acc w) (proj (load_step K_eq_dec Σ prog γ x fx P acc w)).
  Proof.
    intros W Hx Hu HP.
    assert (Hfail : forall L, StEq (set_life Σ (proj γ) x fx L) (proj (set_life Σ γ x fx L)))
      by (intros L; exact (proj_set_life γ x fx L Hx Hu)).
    assert (Hxn : x <> next γ) by (pose proof (wf_names _ _ _ _ W x fx Hx); lia).
    unfold Calculus.load_step; cbv zeta; rewrite (progU_in _ Hu).
    destruct P as [| |k a κ|k s P'|c P'].
    - apply Hfail.
    - apply Hfail.
    - assert (Tail : forall b fo p, fibers γ (owner b) = Some fo -> ub (fcomp fo) = true ->
        StEq (match run a (next γ) (bst Σ b) with
              | Some (s', g, o) =>
                  set_life Σ (bump Σ (log_op Σ (with_binds Σ (proj γ)
                    (bupd K_eq_dec Σ (binds (proj γ)) k (Some (mkBinding Σ (pid b) (owner b) s'))))
                    (next γ) a)) x fx (Loading Σ (κ o) (UOp Σ k p (next γ) g :: acc) w)
              | None => set_life Σ (bump Σ (proj γ)) x fx (Unloading Σ acc w (Some EOp))
              end)
             (proj (match run a (next γ) (bst Σ b) with
              | Some (s', g, o) =>
                  set_life Σ (bump Σ (log_op Σ (with_binds Σ γ
                    (bupd K_eq_dec Σ (binds γ) k (Some (mkBinding Σ (pid b) (owner b) s'))))
                    (next γ) a)) x fx (Loading Σ (κ o) (UOp Σ k p (next γ) g :: acc) w)
              | None => set_life Σ (bump Σ γ) x fx (Unloading Σ acc w (Some EOp))
              end))).
      { intros b fo p Hfo Hfu; destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|].
        - eapply steq_trans; [apply steq_set_life, steq_bump, steq_log_op;
                              exact (proj_bupd_some γ k (mkBinding Σ (pid b) (owner b) s') fo Hfo Hfu)|].
          eapply steq_trans; [apply steq_set_life, steq_bump, proj_log_op|].
          eapply steq_trans; [apply steq_set_life, proj_bump|].
          apply proj_set_life; [cbn; exact Hx|exact Hu].
        - eapply steq_trans; [apply steq_set_life, proj_bump|].
          apply proj_set_life; [cbn; exact Hx|exact Hu]. }
      rewrite !binds_proj.
      destruct (kmem K_eq_dec k (deps Σ (prog (fcomp fx)))) eqn:Hd.
      + assert (Hk : UK k) by exact (uk_dep _ k Hu (kmem_In K_eq_dec k _ Hd)).
        rewrite (projB_uk γ k W Hk).
        destruct (lookup_view K_eq_dec k w) as [p|]; destruct (binds γ k) as [b|] eqn:Hb;
          try exact (Hfail _).
        destruct (Nat.eqb (pid b) p); [|exact (Hfail _)].
        destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hko & _).
        exact (Tail b fo p Hfo (Hk _ (kmem_In K_eq_dec k _ Hko))).
      + destruct (binds γ k) as [b|] eqn:Hb.
        * destruct (Nat.eqb_spec (owner b) x) as [Ho|Ho].
          -- assert (Hpb : projB γ k = Some b) by (unfold projB; rewrite Hb, Ho, Hx, Hu; reflexivity).
             assert (E : Nat.eqb (owner b) x = true) by (apply Nat.eqb_eq; exact Ho).
             rewrite Hpb, E, Nat.eqb_refl.
             apply (Tail b fx (pid b)); [rewrite Ho; exact Hx|exact Hu].
          -- assert (E : Nat.eqb (owner b) x = false) by (apply Nat.eqb_neq; exact Ho).
             destruct (projB γ k) as [b'|] eqn:Hb'; [|exact (Hfail _)].
             assert (b' = b) as -> by (unfold projB in Hb'; rewrite Hb in Hb';
               destruct (fibers γ (owner b)) as [fo|]; [destruct (ub (fcomp fo))|]; congruence).
             cbn iota; try rewrite E; exact (Hfail _).
        * assert (Hpb : projB γ k = None) by (unfold projB; rewrite Hb; reflexivity).
          rewrite Hpb; exact (Hfail _).
    - rewrite !binds_proj.
      destruct (kmem K_eq_dec k (provs Σ (prog (fcomp fx)))) eqn:Hk; [|exact (Hfail _)].
      assert (Hku : UK k) by exact (uk_prov _ k Hu (kmem_In K_eq_dec k _ Hk)).
      rewrite (projB_uk γ k W Hku).
      destruct (binds γ k) as [b|]; [exact (Hfail _)|].
      eapply steq_trans; [apply steq_set_life, steq_bump, steq_log_ini;
                          exact (proj_bupd_some γ k (mkBinding Σ (next γ) x s) fx Hx Hu)|].
      eapply steq_trans; [apply steq_set_life, steq_bump, proj_log_ini|].
      eapply steq_trans; [apply steq_set_life, proj_bump|].
      apply proj_set_life; [cbn; exact Hx|exact Hu].
    - assert (Hc : ub c = true) by (apply HP; constructor).
      rewrite (conflict_u γ c Hc).
      destruct (conflict K_eq_dec Σ prog γ c); [exact (Hfail _)|].
      assert (Hm : fibers γ (next γ) = None).
      { destruct (fibers γ (next γ)) as [g|] eqn:E; [|reflexivity].
        pose proof (wf_names _ _ _ _ W _ g E); lia. }
      eapply steq_trans; [apply steq_set_life, steq_bump;
                          exact (proj_fupd_new γ (next γ) (mkFiber Σ c (Some x) false (Inactive Σ None)) W Hm Hc)|].
      eapply steq_trans; [apply steq_set_life, proj_bump|].
      apply proj_set_life; [|exact Hu].
      cbn; unfold fupd; destruct (Nat.eqb_spec x (next γ)); [contradiction|exact Hx].
  Qed.

  (** ** An undo step of [U] *)

  Lemma sim_undo γ x fx u acc w z γ' :
    WF γ -> fibers γ x = Some fx -> ub (fcomp fx) = true ->
    (forall k p t g, u = UOp Σ k p t g -> UK k) -> (forall k p, u = UProv Σ k p -> UK k) ->
    undo_step K_eq_dec Σ γ x fx u acc w z = Some γ' ->
    exists γ'', undo_step K_eq_dec Σ (proj γ) x fx u acc w z = Some γ'' /\ StEq γ'' (proj γ').
  Proof.
    intros W Hx Hu Hop Hpv Hs.
    assert (Hfail : forall a, (forall y, fibers a y = fibers γ y) ->
              StEq (set_life Σ (proj a) x fx (Unloading Σ acc w z)) (proj (set_life Σ a x fx (Unloading Σ acc w z)))).
    { intros a Ha; apply proj_set_life; [rewrite Ha; exact Hx|exact Hu]. }
    unfold Calculus.undo_step in Hs |- *; destruct u as [k p t g|k p|m].
    - rewrite binds_proj, (projB_uk γ k W (Hop k p t g eq_refl)).
      destruct (binds γ k) as [b|] eqn:Hb.
      + destruct (Nat.eqb (pid b) p); injection Hs as <-; eexists; split; [reflexivity| |reflexivity|].
        * destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hko & _).
          eapply steq_trans; [apply steq_set_life;
            exact (proj_bupd_some γ k (mkBinding Σ (pid b) (owner b) (g (bst Σ b))) fo Hfo
                     (Hop k p t g eq_refl _ (kmem_In K_eq_dec k _ Hko)))|].
          apply Hfail; reflexivity.
        * apply Hfail; reflexivity.
      + injection Hs as <-; eexists; split; [reflexivity|apply Hfail; reflexivity].
    - destruct (relied Σ γ x p) eqn:Hr; [discriminate|].
      assert (Hr' : relied Σ (proj γ) x p = false).
      { destruct (relied Σ (proj γ) x p) eqn:E; [|reflexivity].
        rewrite (relied_proj γ x p E) in Hr; discriminate. }
      rewrite Hr', binds_proj, (projB_uk γ k W (Hpv k p eq_refl)).
      destruct (binds γ k) as [b|] eqn:Hb.
      + destruct (Nat.eqb (pid b) p); injection Hs as <-; eexists; split; [reflexivity| |reflexivity|].
        * eapply steq_trans; [apply steq_set_life; exact (proj_bupd_none γ k)|].
          apply Hfail; reflexivity.
        * apply Hfail; reflexivity.
      + injection Hs as <-; eexists; split; [reflexivity|apply Hfail; reflexivity].
    - destruct (fibers γ m) as [g|] eqn:Hm; [discriminate|].
      assert (Hm' : fibers (proj γ) m = None) by (cbn; rewrite Hm; reflexivity).
      rewrite Hm'; injection Hs as <-; eexists; split; [reflexivity|apply Hfail; reflexivity].
  Qed.
  (** ** A step of a fiber of [U] *)

  Definition actor (ℓ : @Label C) : option nat :=
    match ℓ with
    | OInsert _ => None
    | ODispose n | OReset n | LBegin n | LStep n | LDivert n | LLeave n | LUndo n
    | LRetireChild n | LUnloaded n | LRemove n | ORestart n | OReact n _ => Some n
    end.

  Lemma u_spawn γ x fx P acc w c :
    Prov Σ prog γ -> fibers γ x = Some fx -> ub (fcomp fx) = true ->
    life fx = Loading Σ P acc w -> SpawnIn Σ c P -> ub c = true.
  Proof.
    intros PV Hx Hu Hl Hs.
    assert (Hsub : Sub Σ P (cbody (fcomp fx))) by exact (proj1 (pv_fib _ _ _ PV x fx Hx) P acc w Hl).
    rewrite <- (Hkid _ _ (or_introl (SpawnIn_Sub Σ c _ _ Hsub Hs))); exact Hu.
  Qed.

  Lemma decl_uk γ x fx k p t g :
    Decl K_eq_dec Σ prog γ -> fibers γ x = Some fx -> ub (fcomp fx) = true ->
    In (UOp Σ k p t g) (acc_of (life fx)) -> UK k.
  Proof.
    intros D Hx Hu Hin; destruct (D x fx Hx k p t g Hin) as [H|H].
    - exact (uk_dep _ k Hu (kmem_In K_eq_dec k _ H)).
    - exact (uk_prov _ k Hu (kmem_In K_eq_dec k _ H)).
  Qed.

  Lemma uprov_uk γ x fx k p :
    WF γ -> fibers γ x = Some fx -> ub (fcomp fx) = true ->
    In (UProv Σ k p) (acc_of (life fx)) -> UK k.
  Proof.
    intros W Hx Hu Hin; destruct (wf_uprov _ _ _ _ W x fx k p Hx Hin) as (b & Hb & _ & Ho).
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & Hk & _).
    rewrite Ho, Hx in Hfo; injection Hfo as <-; exact (uk_prov _ k Hu (kmem_In K_eq_dec k _ Hk)).
  Qed.

  Lemma proj_remove γ n f z :
    WF γ -> fibers γ n = Some f -> life f = Inactive Σ z ->
    StEq (with_fibers Σ (proj γ) (fupd Σ (fibers (proj γ)) n None))
         (proj (with_fibers Σ γ (fupd Σ (fibers γ) n None))).
  Proof.
    intros W Hn Hl; constructor; cbn; auto.
    - intros m; unfold fupd; destruct (Nat.eqb_spec m n); reflexivity.
    - intros k; unfold projB; cbn; destruct (binds γ k) as [b|] eqn:Hb; [|reflexivity].
      destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & Hi & _).
      unfold fupd; destruct (Nat.eqb_spec (owner b) n) as [E|_]; [|reflexivity].
      rewrite E, Hn in Hfo; injection Hfo as <-; rewrite Hl in Hi; discriminate.
  Qed.

  Lemma sim_step γ γ' ℓ x fx :
    WF γ -> Prov Σ prog γ -> Inv2 Σ prog γ -> Decl K_eq_dec Σ prog γ ->
    actor ℓ = Some x -> fibers γ x = Some fx -> ub (fcomp fx) = true ->
    step K_eq_dec Σ prog γ ℓ = Some γ' ->
    exists γ'', step K_eq_dec Σ progU (proj γ) ℓ = Some γ'' /\ StEq γ'' (proj γ').
  Proof.
    intros W PV I2 D Ha Hx Hu H.
    assert (Hpx : fibers (proj γ) x = Some fx) by exact (proj_fib_u γ x fx Hx Hu).
    assert (Ok : forall L, exists γ'', Some (set_life Σ (proj γ) x fx L) = Some γ'' /\
                                       StEq γ'' (proj (set_life Σ γ x fx L)))
      by (intros L; eexists; split; [reflexivity|exact (proj_set_life γ x fx L Hx Hu)]).
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [actor] in Ha; try discriminate;
      injection Ha as ->; cbn [Calculus.step] in H |- *; rewrite Hpx; rewrite Hx in H.
    - (* ODispose *)
      injection H as <-; eexists; split; [reflexivity|].
      exact (proj_set_fiber γ x (mkFiber Σ (fcomp fx) (parent fx) true (life fx)) fx Hx eq_refl Hu).
    - (* OReset *)
      destruct (life fx) as [[z|]| | |]; try discriminate; injection H as <-; apply Ok.
    - (* LBegin *)
      rewrite (target_u γ x fx W Hx Hu), (progU_in _ Hu).
      destruct (life fx) as [[z|]| | |]; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-; apply Ok.
    - (* LStep *)
      destruct (life fx) as [|P acc w| |] eqn:Hl; try discriminate.
      assert (Em : may_step K_eq_dec Σ progU (proj γ) x P w = may_step K_eq_dec Σ prog γ x P w).
      { unfold may_step; destruct P; try reflexivity; exact (target_is_u γ x fx w W Hx Hu). }
      rewrite Em; destruct (may_step K_eq_dec Σ prog γ x P w); [|discriminate].
      injection H as <-; eexists; split; [reflexivity|].
      apply sim_load; [exact W|exact Hx|exact Hu|].
      intros c Hc; exact (u_spawn γ x fx P acc w c PV Hx Hu Hl Hc).
    - (* LDivert *)
      destruct (life fx) as [|P acc w| |]; try discriminate.
      rewrite (target_is_u γ x fx w W Hx Hu).
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-; apply Ok.
    - (* LLeave *)
      destruct (life fx) as [| |acc w|]; try discriminate.
      rewrite (target_is_u γ x fx w W Hx Hu).
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-; apply Ok.
    - (* LUndo *)
      destruct (life fx) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      destruct (held Σ γ x (u :: acc)) eqn:Hh; [discriminate|].
      rewrite (held_proj γ x _ Hh).
      apply (sim_undo γ x fx u acc w z γ' W Hx Hu); [| |exact H].
      + intros k p t g ->; apply (decl_uk γ x fx k p t g D Hx Hu); rewrite Hl; left; reflexivity.
      + intros k p ->; apply (uprov_uk γ x fx k p W Hx Hu); rewrite Hl; left; reflexivity.
    - (* LRetireChild *)
      destruct (life fx) as [| | |[|[| |m] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      assert (Hgu : ub (fcomp g) = true).
      { rewrite <- (Hkid _ _ (i2_spawn _ _ _ I2 x fx m g Hx ltac:(rewrite Hl; left; reflexivity) Hg)); exact Hu. }
      rewrite (proj_fib_u γ m g Hg Hgu).
      destruct (held Σ γ x (USpawn Σ m :: acc)) eqn:Hh; [discriminate|].
      rewrite (held_proj γ x _ Hh); cbn [orb] in H |- *.
      destruct (disposed g); [discriminate|]; injection H as <-; eexists; split; [reflexivity|].
      exact (proj_set_fiber γ m (mkFiber Σ (fcomp g) (parent g) true (life g)) g Hg eq_refl Hgu).
    - (* LUnloaded *)
      destruct (life fx) as [| | |[|u acc] w z]; try discriminate; injection H as <-; apply Ok.
    - (* LRemove *)
      destruct (life fx) as [z| | |] eqn:Hl; try discriminate.
      destruct (disposed fx); cbn [andb] in H |- *; [|discriminate].
      destruct (has_child Σ γ x) eqn:Hc; [discriminate|].
      rewrite (has_child_proj γ x Hc); injection H as <-; eexists; split; [reflexivity|].
      exact (proj_remove γ x fx z W Hx Hl).
    - (* OReact *)
      destruct (life fx) as [| |acc w|]; try discriminate.
      rewrite (progU_in _ Hu).
      destruct (nth_error (reacts Σ (prog (fcomp fx))) i) as [c|] eqn:Hc; [|discriminate].
      assert (Hcu : ub c = true) by (rewrite <- (Hkid _ _ (or_intror (nth_error_In _ _ Hc))); exact Hu).
      rewrite (conflict_u γ c Hcu).
      destruct (disposed fx || conflict K_eq_dec Σ prog γ c); [discriminate|].
      injection H as <-; eexists; split; [reflexivity|].
      assert (Hxn : x <> next γ) by (pose proof (wf_names _ _ _ _ W x fx Hx); lia).
      eapply steq_trans; [apply steq_set_life, steq_bump;
        exact (proj_fupd_new γ (next γ) (mkFiber Σ c (Some x) false (Inactive Σ None)) W
                 (fresh_none K_eq_dec Σ prog γ W) Hcu)|].
      eapply steq_trans; [apply steq_set_life, proj_bump|].
      apply proj_set_life; [|exact Hu].
      cbn; unfold fupd; destruct (Nat.eqb_spec x (next γ)); [contradiction|exact Hx].
    - (* ORestart *)
      destruct (disposed fx); [discriminate|].
      destruct (life fx) as [|P acc w|acc w|]; try discriminate; injection H as <-; apply Ok.
  Qed.

  Lemma sim_insert γ γ' c :
    WF γ -> ub c = true -> step K_eq_dec Σ prog γ (OInsert c) = Some γ' ->
    exists γ'', step K_eq_dec Σ progU (proj γ) (OInsert c) = Some γ'' /\ StEq γ'' (proj γ').
  Proof.
    intros W Hc H; cbn [Calculus.step] in H |- *; rewrite (conflict_u γ c Hc).
    destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
    eexists; split; [reflexivity|].
    eapply steq_trans; [apply steq_bump;
      exact (proj_fupd_new γ (next γ) (mkFiber Σ c None false (Inactive Σ None)) W
               (fresh_none K_eq_dec Σ prog γ W) Hc)|].
    apply proj_bump.
  Qed.

  (** ** A step outside [U] leaves the projection but extended *)

  Definition NotU (γ : State) (n : nat) : Prop := forall f, fibers γ n = Some f -> ub (fcomp f) = false.

  Lemma ext_set_fiber γ n f fo :
    fibers γ n = Some fo -> ub (fcomp fo) = false -> fcomp f = fcomp fo ->
    Ext Σ (proj γ) (proj (set_fiber Σ γ n f)).
  Proof.
    intros Hn Hu Hc; constructor; cbn; auto.
    - intros m; unfold fupd; destruct (Nat.eqb_spec m n) as [->|_]; [|reflexivity].
      rewrite Hn; cbn; rewrite Hc, Hu; reflexivity.
    - intros k; unfold projB; cbn; destruct (binds γ k) as [b|]; [|reflexivity].
      unfold fupd; destruct (Nat.eqb_spec (owner b) n) as [E|_]; [|reflexivity].
      rewrite E, Hn, Hc, Hu; reflexivity.
  Qed.

  Lemma ext_set_life γ n f L :
    fibers γ n = Some f -> ub (fcomp f) = false -> Ext Σ (proj γ) (proj (set_life Σ γ n f L)).
  Proof. intros Hn Hu; exact (ext_set_fiber γ n (mkFiber Σ (fcomp f) (parent f) (disposed f) L) f Hn Hu eq_refl). Qed.

  Lemma ext_bump γ : Ext Σ (proj γ) (proj (bump Σ γ)).
  Proof. constructor; cbn; auto. Qed.

  Lemma ext_log_op γ t a : next γ <= t -> Ext Σ (proj γ) (proj (log_op Σ γ t a)).
  Proof.
    intros Ht; constructor; cbn; auto.
    intros t' Ht'; destruct (Nat.eqb_spec t' t); [lia|reflexivity].
  Qed.

  Lemma ext_log_ini γ p s : next γ <= p -> Ext Σ (proj γ) (proj (log_ini Σ γ p s)).
  Proof.
    intros Hp; constructor; cbn; auto.
    intros p' Hp'; destruct (Nat.eqb_spec p' p); [lia|reflexivity].
  Qed.

  Lemma ext_bupd γ k o :
    (forall b, binds γ k = Some b -> NotU γ (owner b)) -> (forall b, o = Some b -> NotU γ (owner b)) ->
    Ext Σ (proj γ) (proj (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k o))).
  Proof.
    intros Hold Hnew; constructor; cbn; auto.
    intros k'; unfold projB, bupd, keqb; cbn; destruct (K_eq_dec k' k) as [->|_]; [|reflexivity].
    assert (L : forall ob, (forall b, ob = Some b -> NotU γ (owner b)) ->
              match ob with
              | Some b => match fibers γ (owner b) with
                          | Some fo => if ub (fcomp fo) then Some b else None | None => None end
              | None => None end = None).
    { intros [b|] Hb; [|reflexivity].
      destruct (fibers γ (owner b)) as [fo|] eqn:Hfo; [|reflexivity].
      rewrite (Hb b eq_refl fo Hfo); reflexivity. }
    rewrite (L o Hnew), (L (binds γ k) Hold); reflexivity.
  Qed.

  Lemma ext_fupd γ m o :
    NotU γ m -> (forall g, o = Some g -> ub (fcomp g) = false) ->
    Ext Σ (proj γ) (proj (with_fibers Σ γ (fupd Σ (fibers γ) m o))).
  Proof.
    intros Hm Ho.
    assert (L : forall ob, (forall g, ob = Some g -> ub (fcomp g) = false) -> projF ob = None)
      by (intros [g|] Hg; cbn; [rewrite (Hg g eq_refl)|]; reflexivity).
    assert (Lm : projF (fibers γ m) = None)
      by (apply L; intros g Hg; exact (Hm g Hg)).
    constructor; cbn; auto.
    - intros m'; unfold fupd; destruct (Nat.eqb_spec m' m) as [->|_]; [|reflexivity].
      rewrite (L o Ho), Lm; reflexivity.
    - intros k; unfold projB; cbn; destruct (binds γ k) as [b|]; [|reflexivity].
      unfold fupd; destruct (Nat.eqb_spec (owner b) m) as [->|_]; [|reflexivity].
      destruct o as [g|]; [rewrite (Ho g eq_refl)|];
        destruct (fibers γ m) as [f|] eqn:Hf; try rewrite (Hm f Hf); reflexivity.
  Qed.

  Lemma notu_of γ x fx : fibers γ x = Some fx -> ub (fcomp fx) = false -> NotU γ x.
  Proof. intros Hx Hu f Hf; rewrite Hx in Hf; injection Hf as <-; exact Hu. Qed.

  Lemma notu_none γ x : fibers γ x = None -> NotU γ x.
  Proof. intros Hx f Hf; congruence. Qed.

  (** An outside fiber never meets a binding owned by [U]: on a key a
      component of [U] may provide, only [U] may operate. *)
  Lemma owner_out γ x fx k a b :
    WF γ -> fibers γ x = Some fx -> ub (fcomp fx) = false -> OpAt Σ k a (cbody (fcomp fx)) ->
    binds γ k = Some b -> NotU γ (owner b).
  Proof.
    intros W Hx Hu Ha Hb fo Hfo; destruct (ub (fcomp fo)) eqn:E; [|reflexivity].
    destruct (wf_bind _ _ _ _ W k b Hb) as (fo' & Hfo' & _ & Hk & _).
    rewrite Hfo in Hfo'; injection Hfo' as <-.
    rewrite (Hfoot _ _ k a E (kmem_In K_eq_dec k _ Hk) Ha) in Hu; discriminate.
  Qed.

  Lemma frame_load γ x fx P acc w :
    WF γ -> fibers γ x = Some fx -> ub (fcomp fx) = false -> Sub Σ P (cbody (fcomp fx)) ->
    Ext Σ (proj γ) (proj (load_step K_eq_dec Σ prog γ x fx P acc w)).
  Proof.
    intros W Hx Hu Hsub.
    assert (Fail : forall γ1 L, (forall m, fibers γ1 m = fibers γ m) ->
              Ext Σ (proj γ1) (proj (set_life Σ γ1 x fx L)))
      by (intros γ1 L E; apply ext_set_life; [rewrite E; exact Hx|exact Hu]).
    assert (Hxn : x <> next γ) by (pose proof (wf_names _ _ _ _ W x fx Hx); lia).
    unfold Calculus.load_step; cbv zeta.
    destruct P as [| |k a κ|k s P'|c P'];
      try (apply (Fail γ); reflexivity).
    - assert (Ha : OpAt Σ k a (cbody (fcomp fx))) by (eapply Sub_OpAt; [exact Hsub|apply at_here]).
      assert (Op : forall b p, binds γ k = Some b ->
        Ext Σ (proj γ) (proj (match run a (next γ) (bst Σ b) with
              | Some (s', g, o) =>
                  set_life Σ (bump Σ (log_op Σ (with_binds Σ γ
                    (bupd K_eq_dec Σ (binds γ) k (Some (mkBinding Σ (pid b) (owner b) s'))))
                    (next γ) a)) x fx (Loading Σ (κ o) (UOp Σ k p (next γ) g :: acc) w)
              | None => set_life Σ (bump Σ γ) x fx (Unloading Σ acc w (Some EOp))
              end))).
      { intros b p Hb; pose proof (owner_out γ x fx k a b W Hx Hu Ha Hb) as Ho.
        destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|].
        + eapply ext_trans; [|apply Fail; reflexivity].
          eapply ext_trans; [|apply ext_bump].
          eapply ext_trans; [|apply ext_log_op; cbn; lia].
          apply ext_bupd; [intros b' Hb'; rewrite Hb in Hb'; injection Hb' as <-; exact Ho
                          | intros b' [= <-]; exact Ho].
        + eapply ext_trans; [|apply Fail; reflexivity]; apply ext_bump. }
      destruct (kmem K_eq_dec k (deps Σ (prog (fcomp fx)))).
      + destruct (lookup_view K_eq_dec k w) as [p|]; [|apply (Fail γ); reflexivity].
        destruct (binds γ k) as [b|] eqn:Hb; [|apply (Fail γ); reflexivity].
        destruct (Nat.eqb (pid b) p); [exact (Op b p eq_refl)|apply (Fail γ); reflexivity].
      + destruct (binds γ k) as [b|] eqn:Hb; [|apply (Fail γ); reflexivity].
        destruct (Nat.eqb (owner b) x); cbn beta iota; [|apply (Fail γ); reflexivity].
        rewrite Nat.eqb_refl; exact (Op b (pid b) eq_refl).
    - destruct (kmem K_eq_dec k (provs Σ (prog (fcomp fx)))); [|apply (Fail γ); reflexivity].
      destruct (binds γ k) as [b|] eqn:Hb; [apply (Fail γ); reflexivity|].
      eapply ext_trans; [|apply Fail; reflexivity].
      eapply ext_trans; [|apply ext_bump].
      eapply ext_trans; [|apply ext_log_ini; cbn; lia].
      apply ext_bupd; [intros b' Hb'; congruence | intros b' [= <-]; exact (notu_of γ x fx Hx Hu)].
    - destruct (conflict K_eq_dec Σ prog γ c); [apply (Fail γ); reflexivity|].
      assert (Hc : ub c = false).
      { rewrite <- (Hkid _ _ (or_introl (SpawnIn_Sub Σ c _ _ Hsub (spi_here Σ c P')))); exact Hu. }
      eapply ext_trans; [|apply ext_set_life; [|exact Hu]];
        [|cbn; unfold fupd; destruct (Nat.eqb_spec x (next γ)); [contradiction|exact Hx]].
      eapply ext_trans; [|apply ext_bump].
      apply ext_fupd; [exact (notu_none γ _ (fresh_none K_eq_dec Σ prog γ W)) | intros g [= <-]; exact Hc].
  Qed.

  Lemma frame_undo γ x fx u acc w z γ' :
    WF γ -> Prov Σ prog γ -> fibers γ x = Some fx -> ub (fcomp fx) = false ->
    In u (acc_of (life fx)) -> undo_step K_eq_dec Σ γ x fx u acc w z = Some γ' ->
    Ext Σ (proj γ) (proj γ').
  Proof.
    intros W PV Hx Hu Hin H.
    assert (Fail : forall γ1, (forall m, fibers γ1 m = fibers γ m) ->
              Ext Σ (proj γ1) (proj (set_life Σ γ1 x fx (Unloading Σ acc w z))))
      by (intros γ1 E; apply ext_set_life; [rewrite E; exact Hx|exact Hu]).
    unfold Calculus.undo_step in H; destruct u as [k p t g|k p|m].
    - destruct (proj2 (pv_fib _ _ _ PV x fx Hx) k p t g Hin) as (_ & _ & a & _ & _ & _ & Ha & _).
      destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|]; injection H as <-;
        try (apply (Fail γ); reflexivity).
      pose proof (owner_out γ x fx k a b W Hx Hu Ha Hb) as Ho.
      eapply ext_trans; [|apply Fail; reflexivity].
      apply ext_bupd; [intros b' Hb'; rewrite Hb in Hb'; injection Hb' as <-; exact Ho
                      | intros b' [= <-]; exact Ho].
    - destruct (relied Σ γ x p); [discriminate|].
      destruct (wf_uprov _ _ _ _ W x fx k p Hx Hin) as (b0 & Hb0 & Hp0 & Ho0).
      destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|]; injection H as <-;
        try (apply (Fail γ); reflexivity).
      eapply ext_trans; [|apply Fail; reflexivity]; apply ext_bupd; [|intros b' [=]].
      intros b' Hb'; rewrite Hb in Hb'; injection Hb' as <-.
      assert (owner b = x) as -> by congruence; exact (notu_of γ x fx Hx Hu).
    - destruct (fibers γ m); [discriminate|]; injection H as <-; apply (Fail γ); reflexivity.
  Qed.

  Lemma frame_step γ γ' ℓ x :
    WF γ -> Prov Σ prog γ -> Inv2 Σ prog γ ->
    actor ℓ = Some x -> NotU γ x ->
    step K_eq_dec Σ prog γ ℓ = Some γ' -> Ext Σ (proj γ) (proj γ').
  Proof.
    intros W PV I2 Ha Hout H.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [actor] in Ha; try discriminate;
      injection Ha as ->; cbn [Calculus.step] in H;
      destruct (fibers γ x) as [fx|] eqn:Hx; try discriminate;
      pose proof (Hout fx Hx) as Hu.
    - injection H as <-; exact (ext_set_fiber γ x (mkFiber Σ (fcomp fx) (parent fx) true (life fx)) fx Hx Hu eq_refl).
    - destruct (life fx) as [[z|]| | |]; try discriminate; injection H as <-; exact (ext_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [[z|]| | |]; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-; exact (ext_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w); [|discriminate]; injection H as <-.
      exact (frame_load γ x fx P acc w W Hx Hu (proj1 (pv_fib _ _ _ PV x fx Hx) P acc w Hl)).
    - destruct (life fx) as [|P acc w| |]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-; exact (ext_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [| |acc w|]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-; exact (ext_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      destruct (held Σ γ x (u :: acc)); [discriminate|].
      exact (frame_undo γ x fx u acc w z γ' W PV Hx Hu ltac:(rewrite Hl; left; reflexivity) H).
    - destruct (life fx) as [| | |[|[| |m] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      destruct (held Σ γ x (USpawn Σ m :: acc) || disposed g); [discriminate|]; injection H as <-.
      assert (Hgu : ub (fcomp g) = false).
      { rewrite <- (Hkid _ _ (i2_spawn _ _ _ I2 x fx m g Hx ltac:(rewrite Hl; left; reflexivity) Hg)); exact Hu. }
      exact (ext_set_fiber γ m (mkFiber Σ (fcomp g) (parent g) true (life g)) g Hg Hgu eq_refl).
    - destruct (life fx) as [| | |[|u acc] w z]; try discriminate; injection H as <-; exact (ext_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [z| | |]; try discriminate.
      destruct (disposed fx && negb (has_child Σ γ x)); [|discriminate]; injection H as <-.
      apply ext_fupd; [exact (notu_of γ x fx Hx Hu)|intros g [=]].
    - destruct (life fx) as [| |acc w|]; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp fx))) i) as [c|] eqn:Hc; [|discriminate].
      destruct (disposed fx || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      assert (Hcu : ub c = false) by (rewrite <- (Hkid _ _ (or_intror (nth_error_In _ _ Hc))); exact Hu).
      assert (Hxn : x <> next γ) by (pose proof (wf_names _ _ _ _ W x fx Hx); lia).
      eapply ext_trans; [|apply ext_set_life; [|exact Hu]];
        [|cbn; unfold fupd; destruct (Nat.eqb_spec x (next γ)); [contradiction|exact Hx]].
      eapply ext_trans; [|apply ext_bump].
      apply ext_fupd; [exact (notu_none γ _ (fresh_none K_eq_dec Σ prog γ W)) | intros g [= <-]; exact Hcu].
    - destruct (disposed fx); [discriminate|].
      destruct (life fx) as [|P acc w|acc w|]; try discriminate; injection H as <-; exact (ext_set_life γ x fx _ Hx Hu).
  Qed.

  Lemma frame_insert γ γ' c :
    WF γ -> ub c = false -> step K_eq_dec Σ prog γ (OInsert c) = Some γ' -> Ext Σ (proj γ) (proj γ').
  Proof.
    intros W Hc H; cbn [Calculus.step] in H.
    destruct (conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
    eapply ext_trans; [|apply ext_bump].
    apply ext_fupd; [exact (notu_none γ _ (fresh_none K_eq_dec Σ prog γ W)) | intros g [= <-]; exact Hc].
  Qed.
  (** ** Inputs as the projection sees them

      An insertion outside [U] draws a name that the projection never
      sees: it appears there as an insertion at once disposed and gone.
      An input on an outside root is dropped. *)
  Definition selU (pre : list C) (i : nat) : bool :=
    match nth_error pre i with Some c => ub c | None => false end.

  Definition trx (pre : list C) (x : @Input C) : list (@Input C) :=
    match x with
    | IIns c => if ub c then [IIns c] else [IIns c; IDis (length pre)]
    | IDis i | IRestart i | IReset i => if selU pre i then [x] else []
    end.

  Fixpoint trf (pre : list C) (ins : list (@Input C)) : list (@Input C) :=
    match ins with [] => [] | x :: r => trx pre x ++ trf (pre ++ icomps [x]) r end.

  Definition tr (ins : list (@Input C)) : list (@Input C) := trf [] ins.

  Lemma trf_app pre l1 l2 : trf pre (l1 ++ l2) = trf pre l1 ++ trf (pre ++ icomps l1) l2.
  Proof.
    revert pre; induction l1 as [|x l1 IH]; intros pre.
    - cbn [app trf icomps]; rewrite app_nil_r; reflexivity.
    - cbn [app trf]; rewrite IH.
      assert (E : pre ++ icomps (x :: l1) = (pre ++ icomps [x]) ++ icomps l1)
        by (rewrite <- app_assoc, <- icomps_app; reflexivity).
      rewrite E, app_assoc; reflexivity.
  Qed.

  Lemma tr_snoc done x : tr (done ++ [x]) = tr done ++ trx (icomps done) x.
  Proof. unfold tr; rewrite trf_app; cbn [trf app]; rewrite app_nil_r; reflexivity. Qed.

  Lemma icomps_trf pre l : icomps (trf pre l) = icomps l.
  Proof.
    revert pre; induction l as [|x l IH]; intros pre; [reflexivity|].
    cbn [trf]; rewrite icomps_app, IH.
    change (x :: l) with ([x] ++ l); rewrite (icomps_app [x] l); f_equal.
    destruct x as [c|i|i|i]; cbn; [destruct (ub c)|destruct (selU pre i)..]; reflexivity.
  Qed.

  Lemma icomps_tr l : icomps (tr l) = icomps l.
  Proof. apply icomps_trf. Qed.

  (** An insertion outside [U], on the projection. *)
  Lemma ledger_out_ins (G G' : State) rs D c :
    Ledger Σ G rs D -> Ext Σ G G' -> next G < next G' -> fibers G (next G) = None ->
    Ledger Σ G' (rs ++ [next G]) (D ++ [IIns c; IDis (length rs)]).
  Proof.
    intros L X Hlt HN.
    assert (Nin : ~ In (next G) rs) by (intros A; pose proof (lg_lt _ _ _ _ L _ A); lia).
    assert (Ic : icomps (D ++ [IIns c; IDis (length rs)]) = icomps D ++ [c]) by (rewrite icomps_app; reflexivity).
    assert (Di : forall j, In (IDis j) (D ++ [IIns c; IDis (length rs)]) <-> In (IDis j) D \/ j = length rs).
    { intros j; rewrite in_app_iff; cbn; split.
      - intros [A|[A|[A|[]]]]; [left; exact A|discriminate|injection A as ->; right; reflexivity].
      - intros [A| ->]; [left; exact A|right; right; left; reflexivity]. }
    constructor.
    - rewrite Ic, !length_app, (lg_len _ _ _ _ L); reflexivity.
    - apply NoDup_app; [exact (lg_nodup _ _ _ _ L) | constructor; [intros [] | constructor] |].
      intros a A [<-|[]]; exact (Nin A).
    - intros m Hm; apply in_app_iff in Hm as [Hm|[<-|[]]]; [|exact Hlt].
      pose proof (lg_lt _ _ _ _ L m Hm); pose proof (x_next _ _ _ X); lia.
    - intros j Hj; apply Di in Hj as [Hj| ->]; rewrite length_app; cbn;
        [pose proof (lg_dis _ _ _ _ L j Hj); lia | lia].
    - intros j m Hm; rewrite Ic, (x_fib _ _ _ X m).
      destruct (Nat.lt_ge_cases j (length rs)) as [Hj|Hj].
      + rewrite nth_error_app1 in Hm by exact Hj.
        destruct (lg_at _ _ _ _ L j m Hm) as [[N D0]|(f & Hf & Pf & Cf & Df)].
        * left; split; [exact N|apply Di; left; exact D0].
        * right; exists f; split; [exact Hf|]; split; [exact Pf|]; split.
          -- rewrite nth_error_app1; [exact Cf|rewrite <- (lg_len _ _ _ _ L); exact Hj].
          -- rewrite Di; split; [intros A; left; apply Df; exact A|intros [A|A]; [apply Df; exact A|lia]].
      + rewrite nth_error_app2 in Hm by exact Hj.
        destruct (j - length rs) as [|q] eqn:Eq; cbn in Hm; [|destruct q; discriminate].
        injection Hm as <-; left; split; [exact HN|apply Di; right; lia].
    - intros m f Hm Hp; rewrite (x_fib _ _ _ X) in Hm; apply in_app_iff; left; exact (lg_root _ _ _ _ L m f Hm Hp).
  Qed.

  (** ** Obligations, on [U] only *)
  Variable Kb : nat.
  Hypothesis HK : forall c, ub c = true -> Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', ub c = true -> ub c' = true -> Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Total : forall c k, ub c = true -> In k (cprovs c) -> AllDoneProv Σ k (cbody c).
  (** The operations some component of [U] performs: the service
      hypotheses are asked of these only. *)
  Definition OpU (a : Op Σ) : Prop := exists c k, ub c = true /\ OpAt Σ k a (cbody c).
  Hypothesis Hwb : forall a t, OpU a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
    OpU a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : St Σ),
    OpU a ->
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.

  (** Two operations at one key that two fibers of [U] may perform. *)
  Definition CoPairU (k : K) (a b : Op Σ) : Prop :=
    exists c c', ub c = true /\ ub c' = true /\ OpAt Σ k a (cbody c) /\ OpAt Σ k b (cbody c') /\
                 (forall k', In k' (cprovs c) -> ~ In k' (cprovs c')).

  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ), CoPairU k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPairU k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPairU k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  (** The same obligations for the projected program. *)
  Lemma progU_out c : ub c = false -> progU c = dummy.
  Proof. intros H; unfold progU; rewrite H; reflexivity. Qed.

  Lemma HKU c : Bounded Σ Kb (body Σ (progU c)).
  Proof.
    destruct (ub c) eqn:E; [rewrite (progU_in c E); exact (HK c E)|rewrite (progU_out c E); constructor].
  Qed.

  Definition rankU (c : C) : nat := if ub c then rank c else 0.

  Lemma not_spawn_done c : ~ SpawnIn Σ c (body Σ dummy).
  Proof. intros H; inversion H. Qed.

  Lemma not_op_done (k : K) (a : Op Σ) : ~ OpAt Σ k a (body Σ dummy).
  Proof. intros H; inversion H. Qed.

  Lemma HrankU c c' : Above Σ progU c c' -> rankU c < rankU c'.
  Proof.
    intros H; unfold rankU.
    destruct (ub c) eqn:Ec.
    2: { exfalso; unfold Above, Spawns in H; rewrite (progU_out c Ec) in H; cbn in H.
         destruct H as [(k & [] & _)|[H|[]]]; exact (not_spawn_done _ H). }
    destruct (ub c') eqn:Ec'.
    - apply Hrank; [exact Ec|exact Ec'|].
      unfold Above, Spawns in H |- *; rewrite (progU_in c Ec), (progU_in c' Ec') in H; exact H.
    - exfalso; unfold Above, Spawns in H; rewrite (progU_in c Ec), (progU_out c' Ec') in H; cbn in H.
      destruct H as [(k & _ & [])|H].
      rewrite (Hkid c c' H) in Ec; congruence.
  Qed.

  (** A bound on the rank of [U] bounds [rankU] (used by [LiveLoc]; the
      confluence results here need no bound). *)
  Lemma HbndU (Rb : nat) (Hbnd : forall c, ub c = true -> rank c <= Rb) c : rankU c <= Rb.
  Proof. unfold rankU; destruct (ub c) eqn:E; [exact (Hbnd c E)|lia]. Qed.

  Lemma TotalU c k : In k (provs Σ (progU c)) -> AllDoneProv Σ k (body Σ (progU c)).
  Proof.
    destruct (ub c) eqn:E; [rewrite (progU_in c E); exact (Total c k E)|rewrite (progU_out c E); intros []].
  Qed.

  Lemma copair_u k a b : CoPair Σ progU k a b -> CoPairU k a b.
  Proof.
    intros (c & c' & H1 & H2 & H3).
    destruct (ub c) eqn:Ec; [|rewrite (progU_out c Ec) in H1; destruct (not_op_done _ _ H1)].
    destruct (ub c') eqn:Ec'; [|rewrite (progU_out c' Ec') in H2; destruct (not_op_done _ _ H2)].
    rewrite (progU_in c Ec) in H1, H3; rewrite (progU_in c' Ec') in H2, H3.
    exists c, c'; auto.
  Qed.

  Lemma after_mono (G G' : Op Σ -> Prop) a ta x :
    (forall b, G b -> G' b) -> After G a ta x -> After G' a ta x.
  Proof.
    intros HG H; induction H as [x x' g o Hr|w b tb w' h o Hw IH Hb Hne Hr].
    - exact (af_run _ _ _ _ _ _ _ Hr).
    - exact (af_step _ _ _ _ _ _ _ _ _ IH (HG b Hb) Hne Hr).
  Qed.

  Lemma HRIU k a b ta tb g : CoPair Σ progU k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ progU k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Proof.
    intros Hc Hne Hy x Ha; apply (HRI k a b ta tb g (copair_u k a b Hc) Hne Hy).
    exact (after_mono _ _ a ta x (copair_u k a) Ha).
  Qed.

  Lemma HComU k a b ta tb : CoPair Σ progU k a b -> ta <> tb -> Commute (Σ := Σ) a ta b tb.
  Proof. intros Hc Hne; exact (HCom k a b ta tb (copair_u k a b Hc) Hne). Qed.

  Lemma usedU a : OpUsed Σ progU a -> OpU a.
  Proof.
    intros (c & k & H).
    destruct (ub c) eqn:Ec; [|rewrite (progU_out c Ec) in H; destruct (not_op_done _ _ H)].
    rewrite (progU_in c Ec) in H; exists c, k; auto.
  Qed.

  Lemma HwbU a t : OpUsed Σ progU a -> WellBehaved (Σ := Σ) a t.
  Proof. intros H; exact (Hwb a t (usedU a H)). Qed.

  Lemma HUIU (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ) :
    OpUsed Σ progU a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Proof. intros H; exact (HUI a t s1 s2 s1' s2' g1 g2 o1 o2 (usedU a H)). Qed.

  Lemma HTIU (a : Op Σ) (t t' : nat) (s : St Σ) :
    OpUsed Σ progU a ->
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Proof. intros H; exact (HTI a t t' s (usedU a H)). Qed.

  Local Notation PInvU := (PInv K_eq_dec Σ progU).

  Lemma pinvU_step γ γ' ℓ : (forall n i, ℓ <> OReact n i) -> PInvU γ ->
    step K_eq_dec Σ progU γ ℓ = Some γ' -> PInvU γ'.
  Proof. exact (pinv_step K_eq_dec Σ progU rankU HrankU TotalU HwbU HUIU HTIU HRIU HComU γ γ' ℓ). Qed.

  (** ** The invariant along a run

      The run itself keeps the invariants that need no obligation; its
      projection keeps those of the core confluence proof, for [progU]. *)
  Record JInv (γ : State) (rs : list nat) (done : list (@Input C)) : Prop := {
    j_wf : WF γ;
    j_pv : Prov Σ prog γ;
    j_i2 : Inv2 Σ prog γ;
    j_dc : Decl K_eq_dec Σ prog γ;
    j_comp : forall i n f, nth_error rs i = Some n -> fibers γ n = Some f ->
               nth_error (icomps done) i = Some (fcomp f);
    j_lg : Ledger Σ (proj γ) rs (tr done);
    j_pi : PInvU (proj γ);
    j_sl : SLInv Σ (proj γ) }.

  Lemma proj_init : Ext Σ (@init K Σ C) (proj (@init K Σ C)).
  Proof. constructor; cbn; auto. Qed.

  Lemma jinv_init : JInv (@init K Σ C) [] [].
  Proof.
    constructor.
    - exact (wf_init K_eq_dec Σ prog).
    - exact (prov_init Σ prog).
    - exact (inv2_init Σ prog).
    - exact (decl_init K_eq_dec Σ prog).
    - intros [|i] n f E; discriminate.
    - eapply ledger_ext; [exact (ledger_init Σ)|exact proj_init].
    - eapply pinv_ext; [exact (pinv_init K_eq_dec Σ progU)|exact proj_init].
    - eapply sl_ext; [|exact proj_init]; split; intros; discriminate.
  Qed.

  Lemma lifecycle_actor ℓ : is_lifecycle ℓ -> exists x, actor ℓ = Some x.
  Proof. intros [n Hn]; exists n; cbn in Hn; intuition (subst; reflexivity). Qed.

  Lemma step_actor γ γ' ℓ x : actor ℓ = Some x -> step K_eq_dec Σ prog γ ℓ = Some γ' ->
    exists fx, fibers γ x = Some fx.
  Proof.
    intros Ha H; destruct (fibers γ x) as [fx|] eqn:Hx; [eauto|exfalso].
    destruct ℓ; cbn [actor] in Ha; try discriminate; injection Ha as ->;
      cbn [Calculus.step] in H; rewrite Hx in H; discriminate.
  Qed.

  (** Names already drawn keep their component. *)
  Lemma comp_old γ γ' ℓ rs done :
    JInv γ rs done -> step K_eq_dec Σ prog γ ℓ = Some γ' ->
    forall i n f, nth_error rs i = Some n -> fibers γ' n = Some f ->
      nth_error (icomps done) i = Some (fcomp f).
  Proof.
    intros J H i n f Hn Hf.
    assert (Hlt : n < next γ) by exact (lg_lt _ _ _ _ (j_lg _ _ _ J) n (nth_error_In _ _ Hn)).
    destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ' ℓ n f H Hf ltac:(lia)) as (f0 & Hf0 & Ec & _).
    rewrite Ec; exact (j_comp _ _ _ J i n f0 Hn Hf0).
  Qed.

  Lemma jinv_base γ γ' ℓ rs done :
    JInv γ rs done -> step K_eq_dec Σ prog γ ℓ = Some γ' ->
    WF γ' /\ Prov Σ prog γ' /\ Inv2 Σ prog γ' /\ Decl K_eq_dec Σ prog γ'.
  Proof.
    intros J H; pose proof (j_wf _ _ _ J) as W; pose proof (j_pv _ _ _ J) as PV.
    split; [exact (preservation K_eq_dec Σ prog γ γ' ℓ W H)|].
    split; [exact (prov_step K_eq_dec Σ prog γ γ' ℓ W PV H)|].
    split; [exact (inv2_step K_eq_dec Σ prog γ γ' ℓ W PV (j_i2 _ _ _ J) H)|].
    exact (decl_step K_eq_dec Σ prog γ γ' ℓ W (j_dc _ _ _ J) H).
  Qed.

  Lemma jinv_life γ γ' rs done ℓ :
    JInv γ rs done -> is_lifecycle ℓ -> step K_eq_dec Σ prog γ ℓ = Some γ' -> JInv γ' rs done.
  Proof.
    intros J Hl H.
    destruct (jinv_base γ γ' ℓ rs done J H) as (W' & PV' & I2' & D').
    destruct (lifecycle_actor ℓ Hl) as [x Ha].
    destruct (step_actor γ γ' ℓ x Ha H) as [fx Hx].
    assert (P : Ledger Σ (proj γ') rs (tr done) /\ PInvU (proj γ') /\ SLInv Σ (proj γ')).
    { destruct (ub (fcomp fx)) eqn:Hu.
      - destruct (sim_step γ γ' ℓ x fx (j_wf _ _ _ J) (j_pv _ _ _ J) (j_i2 _ _ _ J) (j_dc _ _ _ J)
                    Ha Hx Hu H) as (γ'' & H'' & E).
        pose proof (steq_ext _ _ E) as X.
        split; [|split].
        + eapply ledger_ext; [|exact X].
          exact (ledger_life K_eq_dec Σ progU (proj γ) γ'' rs (tr done) ℓ (j_lg _ _ _ J) (j_pi _ _ _ J) Hl H'').
        + eapply pinv_ext; [|exact X].
          exact (pinvU_step (proj γ) γ'' ℓ (lifecycle_not_react ℓ Hl) (j_pi _ _ _ J) H'').
        + eapply sl_ext; [|exact X].
          exact (sl_step K_eq_dec Σ progU (proj γ) γ'' ℓ (j_pi _ _ _ J) (j_sl _ _ _ J) Hl H'').
      - pose proof (frame_step γ γ' ℓ x (j_wf _ _ _ J) (j_pv _ _ _ J) (j_i2 _ _ _ J) Ha
                      (notu_of γ x fx Hx Hu) H) as X.
        split; [|split].
        + eapply ledger_ext; [exact (j_lg _ _ _ J)|exact X].
        + eapply pinv_ext; [exact (j_pi _ _ _ J)|exact X].
        + eapply sl_ext; [exact (j_sl _ _ _ J)|exact X]. }
    destruct P as (L & PI & SL).
    constructor; try assumption.
    exact (comp_old γ γ' ℓ rs done J H).
  Qed.

  (** An input on a root already drawn: [U]'s or not, as its component. *)
  Lemma jinv_root γ γ' rs done x ℓ i n :
    JInv γ rs done -> nth_error rs i = Some n -> olabel rs x = Some ℓ -> actor ℓ = Some n ->
    (forall m j, ℓ <> OReact m j) -> radd Σ rs γ x = rs ->
    trx (icomps done) x = (if selU (icomps done) i then [x] else []) ->
    (forall fn, fibers γ n = Some fn -> ub (fcomp fn) = true -> parent fn = None -> SLInv Σ (proj γ) ->
       forall γ'', step K_eq_dec Σ progU (proj γ) ℓ = Some γ'' -> SLInv Σ γ'') ->
    step K_eq_dec Σ prog γ ℓ = Some γ' -> JInv γ' (radd Σ rs γ x) (done ++ [x]).
  Proof.
    intros J Hn Ho Ha Hr Er Et Hsl H.
    destruct (jinv_base γ γ' ℓ rs done J H) as (W' & PV' & I2' & D').
    destruct (step_actor γ γ' ℓ n Ha H) as [fn Hfn].
    assert (Es : selU (icomps done) i = ub (fcomp fn))
      by (unfold selU; rewrite (j_comp _ _ _ J i n fn Hn Hfn); reflexivity).
    assert (Ic : icomps (done ++ [x]) = icomps done).
    { rewrite icomps_app; destruct x; cbn in Ho |- *; try (rewrite app_nil_r; reflexivity).
      injection Ho as <-; discriminate (Ha). }
    assert (Etr : tr (done ++ [x]) = tr done ++ (if ub (fcomp fn) then [x] else []))
      by (rewrite tr_snoc, Et, Es; reflexivity).
    rewrite Er; constructor; try assumption.
    - rewrite Ic; exact (comp_old γ γ' ℓ rs done J H).
    - rewrite Etr; destruct (ub (fcomp fn)) eqn:Hu.
      + destruct (sim_step γ γ' ℓ n fn (j_wf _ _ _ J) (j_pv _ _ _ J) (j_i2 _ _ _ J) (j_dc _ _ _ J)
                    Ha Hfn Hu H) as (γ'' & H'' & E).
        eapply ledger_ext; [|exact (steq_ext _ _ E)].
        pose proof (ledger_orch K_eq_dec Σ progU (proj γ) γ'' rs (tr done) x ℓ (j_lg _ _ _ J)
                      (p_s _ _ _ _ (j_pi _ _ _ J)) Ho H'') as L.
        destruct x; cbn [radd] in L, Er |- *; try exact L.
        exfalso; apply (f_equal (@length nat)) in Er; rewrite length_app in Er; cbn in Er; lia.
      + rewrite app_nil_r; eapply ledger_ext; [exact (j_lg _ _ _ J)|].
        exact (frame_step γ γ' ℓ n (j_wf _ _ _ J) (j_pv _ _ _ J) (j_i2 _ _ _ J) Ha (notu_of γ n fn Hfn Hu) H).
    - destruct (ub (fcomp fn)) eqn:Hu.
      + destruct (sim_step γ γ' ℓ n fn (j_wf _ _ _ J) (j_pv _ _ _ J) (j_i2 _ _ _ J) (j_dc _ _ _ J)
                    Ha Hfn Hu H) as (γ'' & H'' & E).
        eapply pinv_ext; [|exact (steq_ext _ _ E)].
        exact (pinvU_step (proj γ) γ'' ℓ Hr (j_pi _ _ _ J) H'').
      + eapply pinv_ext; [exact (j_pi _ _ _ J)|].
        exact (frame_step γ γ' ℓ n (j_wf _ _ _ J) (j_pv _ _ _ J) (j_i2 _ _ _ J) Ha (notu_of γ n fn Hfn Hu) H).
    - destruct (ub (fcomp fn)) eqn:Hu.
      + destruct (sim_step γ γ' ℓ n fn (j_wf _ _ _ J) (j_pv _ _ _ J) (j_i2 _ _ _ J) (j_dc _ _ _ J)
                    Ha Hfn Hu H) as (γ'' & H'' & E).
        eapply sl_ext; [|exact (steq_ext _ _ E)].
        destruct (lg_at _ _ _ _ (j_lg _ _ _ J) i n Hn) as [[N _]|(f & Hf & Pf & _)].
        * rewrite (proj_fib_u γ n fn Hfn Hu) in N; discriminate.
        * apply proj_fib_inv in Hf as [Hf _]; rewrite Hfn in Hf; injection Hf as <-.
          exact (Hsl fn Hfn Hu Pf (j_sl _ _ _ J) γ'' H'').
      + eapply sl_ext; [exact (j_sl _ _ _ J)|].
        exact (frame_step γ γ' ℓ n (j_wf _ _ _ J) (j_pv _ _ _ J) (j_i2 _ _ _ J) Ha (notu_of γ n fn Hfn Hu) H).
  Qed.

  Lemma jinv_orch γ γ' rs done x ℓ :
    JInv γ rs done -> olabel rs x = Some ℓ -> step K_eq_dec Σ prog γ ℓ = Some γ' ->
    JInv γ' (radd Σ rs γ x) (done ++ [x]).
  Proof.
    intros J Ho H.
    destruct x as [c|i|i|i].
    - (* an insertion *)
      cbn [olabel] in Ho; injection Ho as <-.
      destruct (jinv_base γ γ' _ rs done J H) as (W' & PV' & I2' & D').
      pose proof (j_wf _ _ _ J) as W.
      pose proof (lg_len _ _ _ _ (j_lg _ _ _ J)) as Hlen; rewrite icomps_tr in Hlen.
      assert (Hγ' : γ' = bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ)
                           (Some (mkFiber Σ c None false (Inactive Σ None)))))).
      { cbn [Calculus.step] in H; destruct (conflict K_eq_dec Σ prog γ c); [discriminate|].
        injection H as <-; reflexivity. }
      cbn [radd]; constructor; try assumption.
      + intros j m f Hm Hf; rewrite icomps_app; cbn [icomps].
        destruct (Nat.lt_ge_cases j (length rs)) as [Hj|Hj].
        * rewrite nth_error_app1 in Hm by exact Hj.
          rewrite nth_error_app1 by lia; exact (comp_old γ γ' _ rs done J H j m f Hm Hf).
        * rewrite nth_error_app2 in Hm by exact Hj.
          destruct (j - length rs) as [|q] eqn:Eq; cbn in Hm; [|destruct q; discriminate].
          injection Hm as <-; subst γ'; cbn in Hf; unfold fupd in Hf; rewrite Nat.eqb_refl in Hf.
          injection Hf as <-; rewrite nth_error_app2 by lia; rewrite <- Hlen, Eq; reflexivity.
      + rewrite tr_snoc; cbn [trx]; destruct (ub c) eqn:Hu.
        * destruct (sim_insert γ γ' c W Hu H) as (γ'' & H'' & E).
          eapply ledger_ext; [|exact (steq_ext _ _ E)].
          exact (ledger_orch K_eq_dec Σ progU (proj γ) γ'' rs (tr done) (IIns c) _ (j_lg _ _ _ J)
                   (p_s _ _ _ _ (j_pi _ _ _ J)) eq_refl H'').
        * rewrite <- Hlen.
          apply (ledger_out_ins (proj γ) (proj γ') rs (tr done) c (j_lg _ _ _ J)
                   (frame_insert γ γ' c W Hu H)).
          -- subst γ'; cbn; lia.
          -- cbn; rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
      + destruct (ub c) eqn:Hu.
        * destruct (sim_insert γ γ' c W Hu H) as (γ'' & H'' & E).
          eapply pinv_ext; [|exact (steq_ext _ _ E)].
          exact (pinvU_step (proj γ) γ'' (OInsert c) ltac:(intros; discriminate) (j_pi _ _ _ J) H'').
        * eapply pinv_ext; [exact (j_pi _ _ _ J)|exact (frame_insert γ γ' c W Hu H)].
      + destruct (ub c) eqn:Hu.
        * destruct (sim_insert γ γ' c W Hu H) as (γ'' & H'' & E).
          eapply sl_ext; [|exact (steq_ext _ _ E)].
          exact (sl_insert K_eq_dec Σ progU (proj γ) γ'' c (j_pi _ _ _ J) (j_sl _ _ _ J) H'').
        * eapply sl_ext; [exact (j_sl _ _ _ J)|exact (frame_insert γ γ' c W Hu H)].
    - (* a disposal *)
      cbn [olabel] in Ho; destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate].
      injection Ho as <-.
      apply (jinv_root γ γ' rs done (IDis i) (ODispose n) i n J Hn ltac:(cbn; rewrite Hn; reflexivity)
               eq_refl ltac:(intros; discriminate) eq_refl eq_refl); [|exact H].
      intros fn Hfn Hu Pn SL γ'' H''.
      exact (sl_dispose K_eq_dec Σ progU (proj γ) γ'' n fn (j_pi _ _ _ J) SL
               (proj_fib_u γ n fn Hfn Hu) Pn H'').
    - (* a restart *)
      cbn [olabel] in Ho; destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate].
      injection Ho as <-.
      apply (jinv_root γ γ' rs done (IRestart i) (ORestart n) i n J Hn ltac:(cbn; rewrite Hn; reflexivity)
               eq_refl ltac:(intros; discriminate) eq_refl eq_refl); [|exact H].
      intros fn _ _ _ SL γ'' H''; exact (sl_restart K_eq_dec Σ progU (proj γ) γ'' n SL H'').
    - (* a reset *)
      cbn [olabel] in Ho; destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate].
      injection Ho as <-.
      apply (jinv_root γ γ' rs done (IReset i) (OReset n) i n J Hn ltac:(cbn; rewrite Hn; reflexivity)
               eq_refl ltac:(intros; discriminate) eq_refl eq_refl); [|exact H].
      intros fn _ _ _ SL γ'' H''; exact (sl_reset K_eq_dec Σ progU (proj γ) γ'' n SL H'').
  Qed.
  Lemma jinv_run γ rs ins γ' rs' done :
    DRun K_eq_dec Σ prog γ rs ins γ' rs' -> JInv γ rs done -> JInv γ' rs' (done ++ ins).
  Proof.
    intros R; revert done;
      induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH];
      intros done J.
    - rewrite app_nil_r; exact J.
    - apply IH; exact (jinv_life γ γ1 rs done ℓ J Hl Hs).
    - replace (done ++ x :: ins) with ((done ++ [x]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      apply IH; exact (jinv_orch γ γ1 rs done x ℓ J Ho Hs).
  Qed.

  (** ** The fibers of [U] at rest *)
  Definition USettled (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> ub (fcomp f) = true ->
      settled_fiber Σ prog γ n f /\ forall e, life f <> Inactive Σ (Some e).

  Lemma usettled_proj γ : WF γ -> USettled γ -> settled Σ progU (proj γ) /\ NoFailed Σ (proj γ).
  Proof.
    intros W US; split.
    - intros n f Hn; apply proj_fib_inv in Hn as [Hn Hu].
      destruct (US n f Hn Hu) as [S _]; unfold settled_fiber in *.
      rewrite (target_u γ n f W Hn Hu); exact S.
    - intros n f e Hn; apply proj_fib_inv in Hn as [Hn Hu]; exact (proj2 (US n f Hn Hu) e).
  Qed.

  (** ** C-loc, service-state part

      Two executions from the initial state whose inputs leave [U] the
      same roots ([scomps (tr ins1) = scomps (tr ins2)]: insertions,
      disposals and restarts outside [U], and roots of [U] later disposed,
      may differ), at the end of which the fibers of [U] are settled and none of them
      failed, agree on [U]: on its fibers up to renaming, on the
      bindings [U] owns and on the service state under them. Nothing is
      assumed of the components outside [U] beyond the closure
      conditions: they may fail, load without bound, provide partially,
      and need no rank. *)
  Theorem closure_state ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins1 γ1 rs1 ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins2 γ2 rs2 ->
    scomps (tr ins1) = scomps (tr ins2) ->
    USettled γ1 -> USettled γ2 ->
    AgreeL Σ (slab rs1 (tr ins1)) (slab rs2 (tr ins2)) (proj γ1) (proj γ2).
  Proof.
    intros R1 R2 Es U1 U2.
    pose proof (jinv_run _ _ _ _ _ [] R1 jinv_init) as J1.
    pose proof (jinv_run _ _ _ _ _ [] R2 jinv_init) as J2.
    cbn [app] in J1, J2.
    destruct (usettled_proj γ1 (j_wf _ _ _ J1) U1) as [St1 NF1].
    destruct (usettled_proj γ2 (j_wf _ _ _ J2) U2) as [St2 NF2].
    apply (final_agree K_eq_dec Σ progU rankU HrankU HwbU HTIU HComU).
    - split; [split; [exact (j_pi _ _ _ J1)|split; assumption]|exact (j_sl _ _ _ J1)].
    - split; [split; [exact (j_pi _ _ _ J2)|split; assumption]|exact (j_sl _ _ _ J2)].
    - exact (ledger_rootinj Σ progU (proj γ1) rs1 (tr ins1) (j_lg _ _ _ J1) St1 NF1).
    - exact (ledger_rootinj Σ progU (proj γ2) rs2 (tr ins2) (j_lg _ _ _ J2) St2 NF2).
    - exact (ledger_match Σ progU (proj γ1) (proj γ2) rs1 rs2 (tr ins1) (tr ins2)
               (j_lg _ _ _ J1) (j_lg _ _ _ J2) Es St1 NF1).
    - exact (ledger_match Σ progU (proj γ2) (proj γ1) rs2 rs1 (tr ins2) (tr ins1)
               (j_lg _ _ _ J2) (j_lg _ _ _ J1) (eq_sym Es) St2 NF2).
  Qed.

  (** ** With reactions

      The same, for executions with reactions ([ReactConf.DRunR]): the
      projection keeps the episode invariant with reactions
      ([ReactConf.PInvR]) in place of [PInv], and the end states are
      compared by [ReactConf.final_agreeR]. A reaction of a fiber of [U]
      spawns a component of [U] ([Hkid]: handlers count as [Spawns]) and
      is a step of the projection; one outside spawns outside, and only
      extends it. *)
  Local Notation PInvRU := (ReactConf.PInvR K_eq_dec Σ progU).

  Lemma pinvR_ext γ γ' : PInvRU γ -> Ext Σ γ γ' -> PInvRU γ'.
  Proof.
    intros [TI SI EP] X; constructor; [eapply tinv_ext; eassumption | eapply sinvw_ext; eassumption|].
    apply (ReactConf.ep_frameR K_eq_dec Σ progU γ γ' SI EP (x_ini _ _ _ X) (x_op _ _ _ X)).
    - intros m fm' H _; rewrite (x_fib _ _ _ X) in H; exists fm'; auto.
    - intros m f' H; right; exists f'; rewrite (x_fib _ _ _ X) in H; auto.
  Qed.

  Lemma pinvRU_step γ γ' ℓ : PInvRU γ -> step K_eq_dec Σ progU γ ℓ = Some γ' -> PInvRU γ'.
  Proof. exact (ReactConf.pinv_stepR K_eq_dec Σ progU rankU HrankU HwbU HUIU HTIU HRIU HComU γ γ' ℓ). Qed.

  Record JInvR (γ : State) (rs : list nat) (done : list (@Input C)) : Prop := {
    jr_wf : WF γ;
    jr_pv : Prov Σ prog γ;
    jr_i2 : Inv2 Σ prog γ;
    jr_dc : Decl K_eq_dec Σ prog γ;
    jr_comp : forall i n f, nth_error rs i = Some n -> fibers γ n = Some f ->
               nth_error (icomps done) i = Some (fcomp f);
    jr_lg : Ledger Σ (proj γ) rs (tr done);
    jr_pi : PInvRU (proj γ);
    jr_sl : SLInv Σ (proj γ) }.

  Lemma jinvR_init : JInvR (@init K Σ C) [] [].
  Proof.
    constructor.
    - exact (wf_init K_eq_dec Σ prog).
    - exact (prov_init Σ prog).
    - exact (inv2_init Σ prog).
    - exact (decl_init K_eq_dec Σ prog).
    - intros [|i] n f E; discriminate.
    - eapply ledger_ext; [exact (ledger_init Σ)|exact proj_init].
    - eapply pinvR_ext; [exact (ReactConf.pinvR_init K_eq_dec Σ progU)|exact proj_init].
    - eapply sl_ext; [|exact proj_init]; split; intros; discriminate.
  Qed.

  (** Names already drawn keep their component. *)
  Lemma comp_oldR γ γ' ℓ rs done :
    JInvR γ rs done -> step K_eq_dec Σ prog γ ℓ = Some γ' ->
    forall i n f, nth_error rs i = Some n -> fibers γ' n = Some f ->
      nth_error (icomps done) i = Some (fcomp f).
  Proof.
    intros J H i n f Hn Hf.
    assert (Hlt : n < next γ) by exact (lg_lt _ _ _ _ (jr_lg _ _ _ J) n (nth_error_In _ _ Hn)).
    destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ' ℓ n f H Hf ltac:(lia)) as (f0 & Hf0 & Ec & _).
    rewrite Ec; exact (jr_comp _ _ _ J i n f0 Hn Hf0).
  Qed.

  Lemma jinvR_base γ γ' ℓ rs done :
    JInvR γ rs done -> step K_eq_dec Σ prog γ ℓ = Some γ' ->
    WF γ' /\ Prov Σ prog γ' /\ Inv2 Σ prog γ' /\ Decl K_eq_dec Σ prog γ'.
  Proof.
    intros J H; pose proof (jr_wf _ _ _ J) as W; pose proof (jr_pv _ _ _ J) as PV.
    split; [exact (preservation K_eq_dec Σ prog γ γ' ℓ W H)|].
    split; [exact (prov_step K_eq_dec Σ prog γ γ' ℓ W PV H)|].
    split; [exact (inv2_step K_eq_dec Σ prog γ γ' ℓ W PV (jr_i2 _ _ _ J) H)|].
    exact (decl_step K_eq_dec Σ prog γ γ' ℓ W (jr_dc _ _ _ J) H).
  Qed.


  (** A lifecycle step or a reaction. *)
  Lemma jinvR_life γ γ' rs done ℓ :
    JInvR γ rs done -> (is_lifecycle ℓ \/ exists n i, ℓ = OReact n i) ->
    step K_eq_dec Σ prog γ ℓ = Some γ' -> JInvR γ' rs done.
  Proof.
    intros J Hl H.
    destruct (jinvR_base γ γ' ℓ rs done J H) as (W' & PV' & I2' & D').
    assert (Ha : exists x, actor ℓ = Some x).
    { destruct Hl as [Hl|(n & i & ->)]; [exact (lifecycle_actor ℓ Hl)|exists n; reflexivity]. }
    destruct Ha as [x Ha].
    destruct (step_actor γ γ' ℓ x Ha H) as [fx Hx].
    assert (P : Ledger Σ (proj γ') rs (tr done) /\ PInvRU (proj γ') /\ SLInv Σ (proj γ')).
    { destruct (ub (fcomp fx)) eqn:Hu.
      - destruct (sim_step γ γ' ℓ x fx (jr_wf _ _ _ J) (jr_pv _ _ _ J) (jr_i2 _ _ _ J) (jr_dc _ _ _ J)
                    Ha Hx Hu H) as (γ'' & H'' & E).
        pose proof (steq_ext _ _ E) as X.
        pose proof (ReactConf.pr_s _ _ _ _ (jr_pi _ _ _ J)) as SI.
        split; [|split].
        + eapply ledger_ext; [|exact X].
          apply (ReactConf.ledger_rk K_eq_dec Σ progU (proj γ) γ'' rs (tr done) ℓ (jr_lg _ _ _ J) SI); [|exact H''].
          destruct Hl as [Hl|(n & i & ->)].
          * exact (ProjEpisode.rk_stepS_w K_eq_dec Σ progU (proj γ) γ'' ℓ (ReactConf.pr_t _ _ _ _ (jr_pi _ _ _ J)) SI Hl H'').
          * exact (ReactConf.rk_react K_eq_dec Σ progU (proj γ) γ'' n i SI H'').
        + eapply pinvR_ext; [|exact X].
          exact (pinvRU_step (proj γ) γ'' ℓ (jr_pi _ _ _ J) H'').
        + eapply sl_ext; [|exact X].
          destruct Hl as [Hl|(n & i & ->)].
          * exact (ProjEpisode.sl_stepS_w K_eq_dec Σ progU (proj γ) γ'' ℓ (ReactConf.pr_t _ _ _ _ (jr_pi _ _ _ J)) SI (jr_sl _ _ _ J) Hl H'').
          * exact (ReactConf.sl_react K_eq_dec Σ progU (proj γ) γ'' n i SI (jr_sl _ _ _ J) H'').
      - pose proof (frame_step γ γ' ℓ x (jr_wf _ _ _ J) (jr_pv _ _ _ J) (jr_i2 _ _ _ J) Ha
                      (notu_of γ x fx Hx Hu) H) as X.
        split; [|split].
        + eapply ledger_ext; [exact (jr_lg _ _ _ J)|exact X].
        + eapply pinvR_ext; [exact (jr_pi _ _ _ J)|exact X].
        + eapply sl_ext; [exact (jr_sl _ _ _ J)|exact X]. }
    destruct P as (L & PI & SL).
    constructor; try assumption.
    exact (comp_oldR γ γ' ℓ rs done J H).
  Qed.

  (** An input on a root already drawn: [U]'s or not, as its component. *)
  Lemma jinvR_root γ γ' rs done x ℓ i n :
    JInvR γ rs done -> nth_error rs i = Some n -> olabel rs x = Some ℓ -> actor ℓ = Some n ->
    (forall m j, ℓ <> OReact m j) -> radd Σ rs γ x = rs ->
    trx (icomps done) x = (if selU (icomps done) i then [x] else []) ->
    (forall fn, fibers γ n = Some fn -> ub (fcomp fn) = true -> parent fn = None -> SLInv Σ (proj γ) ->
       forall γ'', step K_eq_dec Σ progU (proj γ) ℓ = Some γ'' -> SLInv Σ γ'') ->
    step K_eq_dec Σ prog γ ℓ = Some γ' -> JInvR γ' (radd Σ rs γ x) (done ++ [x]).
  Proof.
    intros J Hn Ho Ha Hr Er Et Hsl H.
    destruct (jinvR_base γ γ' ℓ rs done J H) as (W' & PV' & I2' & D').
    destruct (step_actor γ γ' ℓ n Ha H) as [fn Hfn].
    assert (Es : selU (icomps done) i = ub (fcomp fn))
      by (unfold selU; rewrite (jr_comp _ _ _ J i n fn Hn Hfn); reflexivity).
    assert (Ic : icomps (done ++ [x]) = icomps done).
    { rewrite icomps_app; destruct x; cbn in Ho |- *; try (rewrite app_nil_r; reflexivity).
      injection Ho as <-; discriminate (Ha). }
    assert (Etr : tr (done ++ [x]) = tr done ++ (if ub (fcomp fn) then [x] else []))
      by (rewrite tr_snoc, Et, Es; reflexivity).
    rewrite Er; constructor; try assumption.
    - rewrite Ic; exact (comp_oldR γ γ' ℓ rs done J H).
    - rewrite Etr; destruct (ub (fcomp fn)) eqn:Hu.
      + destruct (sim_step γ γ' ℓ n fn (jr_wf _ _ _ J) (jr_pv _ _ _ J) (jr_i2 _ _ _ J) (jr_dc _ _ _ J)
                    Ha Hfn Hu H) as (γ'' & H'' & E).
        eapply ledger_ext; [|exact (steq_ext _ _ E)].
        pose proof (ledger_orch_w K_eq_dec Σ progU (proj γ) γ'' rs (tr done) x ℓ (jr_lg _ _ _ J)
                      (sinvw_wf K_eq_dec Σ progU _ (ReactConf.pr_s _ _ _ _ (jr_pi _ _ _ J))) Ho H'') as L.
        destruct x; cbn [radd] in L, Er |- *; try exact L.
        exfalso; apply (f_equal (@length nat)) in Er; rewrite length_app in Er; cbn in Er; lia.
      + rewrite app_nil_r; eapply ledger_ext; [exact (jr_lg _ _ _ J)|].
        exact (frame_step γ γ' ℓ n (jr_wf _ _ _ J) (jr_pv _ _ _ J) (jr_i2 _ _ _ J) Ha (notu_of γ n fn Hfn Hu) H).
    - destruct (ub (fcomp fn)) eqn:Hu.
      + destruct (sim_step γ γ' ℓ n fn (jr_wf _ _ _ J) (jr_pv _ _ _ J) (jr_i2 _ _ _ J) (jr_dc _ _ _ J)
                    Ha Hfn Hu H) as (γ'' & H'' & E).
        eapply pinvR_ext; [|exact (steq_ext _ _ E)].
        exact (pinvRU_step (proj γ) γ'' ℓ (jr_pi _ _ _ J) H'').
      + eapply pinvR_ext; [exact (jr_pi _ _ _ J)|].
        exact (frame_step γ γ' ℓ n (jr_wf _ _ _ J) (jr_pv _ _ _ J) (jr_i2 _ _ _ J) Ha (notu_of γ n fn Hfn Hu) H).
    - destruct (ub (fcomp fn)) eqn:Hu.
      + destruct (sim_step γ γ' ℓ n fn (jr_wf _ _ _ J) (jr_pv _ _ _ J) (jr_i2 _ _ _ J) (jr_dc _ _ _ J)
                    Ha Hfn Hu H) as (γ'' & H'' & E).
        eapply sl_ext; [|exact (steq_ext _ _ E)].
        destruct (lg_at _ _ _ _ (jr_lg _ _ _ J) i n Hn) as [[N _]|(f & Hf & Pf & _)].
        * rewrite (proj_fib_u γ n fn Hfn Hu) in N; discriminate.
        * apply proj_fib_inv in Hf as [Hf _]; rewrite Hfn in Hf; injection Hf as <-.
          exact (Hsl fn Hfn Hu Pf (jr_sl _ _ _ J) γ'' H'').
      + eapply sl_ext; [exact (jr_sl _ _ _ J)|].
        exact (frame_step γ γ' ℓ n (jr_wf _ _ _ J) (jr_pv _ _ _ J) (jr_i2 _ _ _ J) Ha (notu_of γ n fn Hfn Hu) H).
  Qed.

  Lemma jinvR_orch γ γ' rs done x ℓ :
    JInvR γ rs done -> olabel rs x = Some ℓ -> step K_eq_dec Σ prog γ ℓ = Some γ' ->
    JInvR γ' (radd Σ rs γ x) (done ++ [x]).
  Proof.
    intros J Ho H.
    destruct x as [c|i|i|i].
    - (* an insertion *)
      cbn [olabel] in Ho; injection Ho as <-.
      destruct (jinvR_base γ γ' _ rs done J H) as (W' & PV' & I2' & D').
      pose proof (jr_wf _ _ _ J) as W.
      pose proof (lg_len _ _ _ _ (jr_lg _ _ _ J)) as Hlen; rewrite icomps_tr in Hlen.
      assert (Hγ' : γ' = bump Σ (with_fibers Σ γ (fupd Σ (fibers γ) (next γ)
                           (Some (mkFiber Σ c None false (Inactive Σ None)))))).
      { cbn [Calculus.step] in H; destruct (conflict K_eq_dec Σ prog γ c); [discriminate|].
        injection H as <-; reflexivity. }
      cbn [radd]; constructor; try assumption.
      + intros j m f Hm Hf; rewrite icomps_app; cbn [icomps].
        destruct (Nat.lt_ge_cases j (length rs)) as [Hj|Hj].
        * rewrite nth_error_app1 in Hm by exact Hj.
          rewrite nth_error_app1 by lia; exact (comp_oldR γ γ' _ rs done J H j m f Hm Hf).
        * rewrite nth_error_app2 in Hm by exact Hj.
          destruct (j - length rs) as [|q] eqn:Eq; cbn in Hm; [|destruct q; discriminate].
          injection Hm as <-; subst γ'; cbn in Hf; unfold fupd in Hf; rewrite Nat.eqb_refl in Hf.
          injection Hf as <-; rewrite nth_error_app2 by lia; rewrite <- Hlen, Eq; reflexivity.
      + rewrite tr_snoc; cbn [trx]; destruct (ub c) eqn:Hu.
        * destruct (sim_insert γ γ' c W Hu H) as (γ'' & H'' & E).
          eapply ledger_ext; [|exact (steq_ext _ _ E)].
          exact (ledger_orch_w K_eq_dec Σ progU (proj γ) γ'' rs (tr done) (IIns c) _ (jr_lg _ _ _ J)
                   (sinvw_wf K_eq_dec Σ progU _ (ReactConf.pr_s _ _ _ _ (jr_pi _ _ _ J))) eq_refl H'').
        * rewrite <- Hlen.
          apply (ledger_out_ins (proj γ) (proj γ') rs (tr done) c (jr_lg _ _ _ J)
                   (frame_insert γ γ' c W Hu H)).
          -- subst γ'; cbn; lia.
          -- cbn; rewrite (fresh_none K_eq_dec Σ prog γ W); reflexivity.
      + destruct (ub c) eqn:Hu.
        * destruct (sim_insert γ γ' c W Hu H) as (γ'' & H'' & E).
          eapply pinvR_ext; [|exact (steq_ext _ _ E)].
          exact (pinvRU_step (proj γ) γ'' (OInsert c) (jr_pi _ _ _ J) H'').
        * eapply pinvR_ext; [exact (jr_pi _ _ _ J)|exact (frame_insert γ γ' c W Hu H)].
      + destruct (ub c) eqn:Hu.
        * destruct (sim_insert γ γ' c W Hu H) as (γ'' & H'' & E).
          eapply sl_ext; [|exact (steq_ext _ _ E)].
          exact (ProjEpisode.sl_insertS_w K_eq_dec Σ progU (proj γ) γ'' c (ReactConf.pr_s _ _ _ _ (jr_pi _ _ _ J)) (jr_sl _ _ _ J) H'').
        * eapply sl_ext; [exact (jr_sl _ _ _ J)|exact (frame_insert γ γ' c W Hu H)].
    - (* a disposal *)
      cbn [olabel] in Ho; destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate].
      injection Ho as <-.
      apply (jinvR_root γ γ' rs done (IDis i) (ODispose n) i n J Hn ltac:(cbn; rewrite Hn; reflexivity)
               eq_refl ltac:(intros; discriminate) eq_refl eq_refl); [|exact H].
      intros fn Hfn Hu Pn SL γ'' H''.
      exact (ProjEpisode.sl_disposeS_w K_eq_dec Σ progU (proj γ) γ'' n fn (ReactConf.pr_t _ _ _ _ (jr_pi _ _ _ J)) SL
               (proj_fib_u γ n fn Hfn Hu) Pn H'').
    - (* a restart *)
      cbn [olabel] in Ho; destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate].
      injection Ho as <-.
      apply (jinvR_root γ γ' rs done (IRestart i) (ORestart n) i n J Hn ltac:(cbn; rewrite Hn; reflexivity)
               eq_refl ltac:(intros; discriminate) eq_refl eq_refl); [|exact H].
      intros fn _ _ _ SL γ'' H''; exact (sl_restart K_eq_dec Σ progU (proj γ) γ'' n SL H'').
    - (* a reset *)
      cbn [olabel] in Ho; destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate].
      injection Ho as <-.
      apply (jinvR_root γ γ' rs done (IReset i) (OReset n) i n J Hn ltac:(cbn; rewrite Hn; reflexivity)
               eq_refl ltac:(intros; discriminate) eq_refl eq_refl); [|exact H].
      intros fn _ _ _ SL γ'' H''; exact (sl_reset K_eq_dec Σ progU (proj γ) γ'' n SL H'').
  Qed.

  Lemma jinvR_run γ rs ins γ' rs' done :
    ReactConf.DRunR K_eq_dec Σ prog γ rs ins γ' rs' -> JInvR γ rs done -> JInvR γ' rs' (done ++ ins).
  Proof.
    intros R; revert done;
      induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs ins n i γ1 γ2 rs2 Hs R IH
                     |γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH];
      intros done J.
    - rewrite app_nil_r; exact J.
    - apply IH; exact (jinvR_life γ γ1 rs done ℓ J (or_introl Hl) Hs).
    - apply IH; exact (jinvR_life γ γ1 rs done _ J (or_intror (ex_intro _ n (ex_intro _ i eq_refl))) Hs).
    - replace (done ++ x :: ins) with ((done ++ [x]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      apply IH; exact (jinvR_orch γ γ1 rs done x ℓ J Ho Hs).
  Qed.

  (** With reactions, [RxMatch] stated on the projections. *)
  Theorem closure_stateR_proj ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    ReactConf.DRunR K_eq_dec Σ prog (@init K Σ C) [] ins1 γ1 rs1 ->
    ReactConf.DRunR K_eq_dec Σ prog (@init K Σ C) [] ins2 γ2 rs2 ->
    scomps (tr ins1) = scomps (tr ins2) ->
    USettled γ1 -> USettled γ2 ->
    ReactConf.RxMatch K_eq_dec Σ progU (slab rs1 (tr ins1)) (slab rs2 (tr ins2)) (proj γ1) (proj γ2) ->
    AgreeL Σ (slab rs1 (tr ins1)) (slab rs2 (tr ins2)) (proj γ1) (proj γ2).
  Proof.
    intros R1 R2 Es U1 U2 RX.
    pose proof (jinvR_run _ _ _ _ _ [] R1 jinvR_init) as J1.
    pose proof (jinvR_run _ _ _ _ _ [] R2 jinvR_init) as J2.
    cbn [app] in J1, J2.
    destruct (usettled_proj γ1 (jr_wf _ _ _ J1) U1) as [St1 NF1].
    destruct (usettled_proj γ2 (jr_wf _ _ _ J2) U2) as [St2 NF2].
    apply (ReactConf.final_agreeR K_eq_dec Σ progU rankU HrankU HwbU HTIU HComU); [| | | | | |exact RX].
    - split; [split; [exact (jr_pi _ _ _ J1)|split; assumption]|exact (jr_sl _ _ _ J1)].
    - split; [split; [exact (jr_pi _ _ _ J2)|split; assumption]|exact (jr_sl _ _ _ J2)].
    - exact (ledger_rootinj Σ progU (proj γ1) rs1 (tr ins1) (jr_lg _ _ _ J1) St1 NF1).
    - exact (ledger_rootinj Σ progU (proj γ2) rs2 (tr ins2) (jr_lg _ _ _ J2) St2 NF2).
    - exact (ledger_match Σ progU (proj γ1) (proj γ2) rs1 rs2 (tr ins1) (tr ins2)
               (jr_lg _ _ _ J1) (jr_lg _ _ _ J2) Es St1 NF1).
    - exact (ledger_match Σ progU (proj γ2) (proj γ1) rs2 rs1 (tr ins2) (tr ins1)
               (jr_lg _ _ _ J2) (jr_lg _ _ _ J1) (eq_sym Es) St2 NF2).
  Qed.

  (** ** Surviving reactions, read off the run itself

      A fiber of [U] carries on the projection the reactions it carries
      in the run: its record, the initial-state log and its children are
      the same there, its children being in [U] by [Hkid]. *)
  Lemma cn_proj rt γ n x : SpawnConf.CN Σ rt (proj γ) n x -> SpawnConf.CN Σ rt γ n x.
  Proof.
    intros H; induction H as [n f Hn Hp|n f p fp x j Hn Hp Hfp HC IH Hs].
    - apply proj_fib_inv in Hn as [Hn _]; eapply SpawnConf.cn_root; eassumption.
    - apply proj_fib_inv in Hn as [Hn _]; apply proj_fib_inv in Hfp as [Hfp _].
      eapply SpawnConf.cn_child; eassumption.
  Qed.

  Lemma tr_progU c ρ evs P : ub c = true ->
    Tr K_eq_dec Σ progU c ρ evs P -> Tr K_eq_dec Σ prog c ρ evs P.
  Proof.
    intros Hu H; induction H as [|evs k a κ s0 s1 s' g o T IH R Rp X|evs k s P T IH|evs c' P T IH].
    - rewrite (progU_in c Hu); constructor.
    - eapply tr_op; [exact IH| |exact Rp|exact X].
      unfold resolveI in *; rewrite (progU_in c Hu) in R; exact R.
    - apply tr_prov; exact IH.
    - apply tr_spawn; exact IH.
  Qed.

  Lemma corr_proj γ c w acc evs : ub c = true ->
    (forall m fm, In (USpawn Σ m) acc -> fibers γ m = Some fm -> ub (fcomp fm) = true) ->
    Corr K_eq_dec Σ progU (proj γ) c w acc evs -> Corr K_eq_dec Σ prog γ c w acc evs.
  Proof.
    intros Hu HS H; revert HS.
    induction H as [|k p t g a acc evs Co IH Ho Hk|k p s0 acc evs Co IH Hi|m c' acc evs Co IH Hf];
      intros HS.
    - constructor.
    - apply co_op; [apply IH; intros m fm Hin; apply HS; right; exact Hin | exact Ho |].
      rewrite (progU_in c Hu) in Hk; exact Hk.
    - apply co_prov; [apply IH; intros m fm Hin; apply HS; right; exact Hin | exact Hi].
    - apply co_spawn; [apply IH; intros m' fm Hin; apply HS; right; exact Hin|].
      intros fm Hm; apply Hf; apply proj_fib_u; [exact Hm | exact (HS m fm (or_introl eq_refl) Hm)].
  Qed.

  Lemma rx_proj γ n rs : Inv2 Σ prog γ ->
    ReactConf.Rx K_eq_dec Σ progU (proj γ) n rs -> ReactConf.Rx K_eq_dec Σ prog γ n rs.
  Proof.
    intros I2 (f & acc & w & evs & Hn & Hl & T & Co).
    apply proj_fib_inv in Hn as [Hn Hu].
    exists f, acc, w, evs; split; [exact Hn|]; split; [exact Hl|]; split.
    - apply (tr_progU _ _ _ _ Hu); eapply tr_ext; [|exact T]; intros k; reflexivity.
    - apply (corr_proj γ _ w acc _ Hu); [|exact Co].
      intros m fm Hin Hm.
      assert (Hin' : In (USpawn Σ m) (acc_of (life f))) by (rewrite Hl; exact Hin).
      pose proof (i2_spawn _ _ _ I2 n f m fm Hn Hin' Hm) as Sp.
      rewrite <- (Hkid _ _ Sp); exact Hu.
  Qed.

  (** Fibers of [U] with the same canonical name carry the same
      surviving reactions. Nothing is asked of the fibers outside [U]. *)
  Definition RxMatchU (la lb : nat -> nat) (γa γb : State) : Prop :=
    forall x na nb fa fb rsa rsb,
      SpawnConf.CN Σ la γa na x -> SpawnConf.CN Σ lb γb nb x ->
      fibers γa na = Some fa -> ub (fcomp fa) = true -> fibers γb nb = Some fb -> ub (fcomp fb) = true ->
      ReactConf.Rx K_eq_dec Σ prog γa na rsa -> ReactConf.Rx K_eq_dec Σ prog γb nb rsb -> rsa = rsb.

  Lemma rxmatch_proj la lb γa γb : Inv2 Σ prog γa -> Inv2 Σ prog γb -> RxMatchU la lb γa γb ->
    ReactConf.RxMatch K_eq_dec Σ progU la lb (proj γa) (proj γb).
  Proof.
    intros Ia Ib R x na nb rsa rsb Ca Cb Ra Rb'.
    assert (Fa : exists fa, fibers (proj γa) na = Some fa) by (destruct Ra as (fa & _ & _ & _ & H & _); eauto).
    assert (Fb : exists fb, fibers (proj γb) nb = Some fb) by (destruct Rb' as (fb & _ & _ & _ & H & _); eauto).
    destruct Fa as [fa Fa]; destruct Fb as [fb Fb].
    apply proj_fib_inv in Fa as [Fa Ua]; apply proj_fib_inv in Fb as [Fb Ub].
    exact (R x na nb fa fb rsa rsb (cn_proj _ _ _ _ Ca) (cn_proj _ _ _ _ Cb) Fa Ua Fb Ub
             (rx_proj γa na rsa Ia Ra) (rx_proj γb nb rsb Ib Rb')).
  Qed.

  (** C-loc, service-state part, with reactions: as [closure_state], for
      executions with reactions anywhere, once the fibers of [U] with the
      same canonical name carry the same surviving reactions. *)
  Theorem closure_stateR ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    ReactConf.DRunR K_eq_dec Σ prog (@init K Σ C) [] ins1 γ1 rs1 ->
    ReactConf.DRunR K_eq_dec Σ prog (@init K Σ C) [] ins2 γ2 rs2 ->
    scomps (tr ins1) = scomps (tr ins2) ->
    USettled γ1 -> USettled γ2 ->
    RxMatchU (slab rs1 (tr ins1)) (slab rs2 (tr ins2)) γ1 γ2 ->
    AgreeL Σ (slab rs1 (tr ins1)) (slab rs2 (tr ins2)) (proj γ1) (proj γ2).
  Proof.
    intros R1 R2 Es U1 U2 RX.
    pose proof (jinvR_run _ _ _ _ _ [] R1 jinvR_init) as J1.
    pose proof (jinvR_run _ _ _ _ _ [] R2 jinvR_init) as J2.
    apply (closure_stateR_proj ins1 ins2 γ1 γ2 rs1 rs2 R1 R2 Es U1 U2).
    exact (rxmatch_proj _ _ γ1 γ2 (jr_i2 _ _ _ J1) (jr_i2 _ _ _ J2) RX).
  Qed.
End Proj.

(** ** C-loc with quiet ends

    [closure_state] asks that the fibers of [U] end settled. That follows
    from the end state being quiet on [U] and on everything above it
    (its dependents, and what they may spawn, transitively), once a rank
    on those components forbids an ascending cycle: an outside fiber
    that depends on [U] can hold [U]'s unloading, and so can whatever
    holds it. That the fibers of [U] did not fail stays a hypothesis: it
    is an outcome of the operations run, not of the schedule. *)
Section QuietEnd.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation WF := (WF K_eq_dec Σ prog).

  Variable ub : C -> bool.

  (** [U] and everything above it. *)
  Inductive Up : C -> Prop :=
  | up_in c : ub c = true -> Up c
  | up_above c c' : Up c -> Above Σ prog c c' -> Up c'.

  Definition UNoFailed (γ : State) : Prop :=
    forall n f e, fibers γ n = Some f -> ub (fcomp f) = true -> life f <> Inactive Σ (Some e).

  (** No bound on the rank: the fibers of [γ] are finitely many, so
      the depth is taken above the ranks present ([max_rank]). *)
  Lemma usettled_quiet (rank : C -> nat) γ :
    (forall c c', Up c -> Above Σ prog c c' -> rank c < rank c') ->
    WF γ -> Inv2 Σ prog γ -> QuietOn K_eq_dec Σ prog Up γ -> UNoFailed γ -> USettled Σ prog ub γ.
  Proof.
    intros Hr W I Q NF n f Hn Hu; split; [|intros e; exact (NF n f e Hn Hu)].
    assert (G : forall d c, Up c -> max_rank Σ rank γ - rank c <= d -> Acc (AboveIn Σ prog γ) c).
    { induction d as [|d IH]; intros c Hc Hd; constructor; intros c' [HA (m & fm & Hm & <-)];
        pose proof (Hr c _ Hc HA); pose proof (max_rank_spec K_eq_dec Σ prog rank γ m fm W Hm).
      - lia.
      - apply IH; [exact (up_above c _ Hc HA)|lia]. }
    apply (quiet_settled_on_in K_eq_dec Σ prog Up (fun c c' Hc HA => up_above c c' Hc HA) γ
             (fun c Hc => G _ c Hc (le_n _)) W I Q n f Hn (up_in _ Hu)).
  Qed.

  Lemma drun_base γ rs ins γ' rs' :
    DRun K_eq_dec Σ prog γ rs ins γ' rs' -> WF γ -> Prov Σ prog γ -> Inv2 Σ prog γ ->
    WF γ' /\ Inv2 Σ prog γ'.
  Proof.
    intros R; induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 _ Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 _ Hs R IH];
      intros W PV I; [auto| |];
      apply IH; [exact (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs)
                | exact (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV Hs)
                | exact (inv2_step K_eq_dec Σ prog γ γ1 ℓ W PV I Hs)
                | exact (preservation K_eq_dec Σ prog γ γ1 ℓ W Hs)
                | exact (prov_step K_eq_dec Σ prog γ γ1 ℓ W PV Hs)
                | exact (inv2_step K_eq_dec Σ prog γ γ1 ℓ W PV I Hs)].
  Qed.

  Hypothesis Hdep : forall c c' k, ub c = true -> In k (cdeps c) -> In k (cprovs c') -> ub c' = true.
  Hypothesis Hcop : forall c c' k, ub c = true -> In k (cprovs c) -> In k (cprovs c') -> ub c' = true.
  Hypothesis Hkid : forall c c', Spawns Σ prog c c' -> ub c = ub c'.
  Hypothesis Hfoot : forall c c' k a, ub c = true -> In k (cprovs c) -> OpAt Σ k a (cbody c') ->
    ub c' = true.
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Up c -> Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Total : forall c k, ub c = true -> In k (cprovs c) -> AllDoneProv Σ k (cbody c).
  Hypothesis Hwb : forall a t, (exists c k, ub c = true /\ OpAt Σ k a (cbody c)) -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : St Σ) (g1 g2 : St Σ -> St Σ) (o1 o2 : Out Σ),
    (exists c k, ub c = true /\ OpAt Σ k a (cbody c)) ->
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : St Σ),
    (exists c k, ub c = true /\ OpAt Σ k a (cbody c)) ->
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : St Σ -> St Σ), CoPairU Σ prog ub k a b ->
    ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPairU Σ prog ub k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPairU Σ prog ub k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  (** Two runs whose inputs leave [U] the same roots, each ending quiet on [U] and above
      it with no fiber of [U] failed, agree on [U], service state
      included. The components above [U] need a rank and nothing else;
      the others need nothing. *)
  Theorem closure_quiet ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins1 γ1 rs1 ->
    DRun K_eq_dec Σ prog (@init K Σ C) [] ins2 γ2 rs2 ->
    scomps (tr ub ins1) = scomps (tr ub ins2) ->
    QuietOn K_eq_dec Σ prog Up γ1 -> QuietOn K_eq_dec Σ prog Up γ2 ->
    UNoFailed γ1 -> UNoFailed γ2 ->
    AgreeL Σ (slab rs1 (tr ub ins1)) (slab rs2 (tr ub ins2)) (proj Σ ub γ1) (proj Σ ub γ2).
  Proof.
    intros R1 R2 Es Q1 Q2 N1 N2.
    pose proof (wf_init K_eq_dec Σ prog) as W0.
    destruct (drun_base _ _ _ _ _ R1 W0 (prov_init Σ prog) (inv2_init Σ prog)) as [W1 I1].
    destruct (drun_base _ _ _ _ _ R2 W0 (prov_init Σ prog) (inv2_init Σ prog)) as [W2 I2].
    apply (closure_state K_eq_dec Σ prog ub Hdep Hcop Hkid Hfoot rank
             (fun c c' Hc _ HA => Hrank c c' (up_in c Hc) HA)
             Total Hwb HUI HTI HRI HCom ins1 ins2 γ1 γ2 rs1 rs2 R1 R2 Es).
    - exact (usettled_quiet rank γ1 Hrank W1 I1 Q1 N1).
    - exact (usettled_quiet rank γ2 Hrank W2 I2 Q2 N2).
  Qed.
End QuietEnd.
