(** * Hygienic keys with optional dependencies: confluence with spawn
    (keys/DESIGN.md, section 7)

    Counterpart of [ScopedSpawn.kspawn_confluence] for the composition of
    [KeysOptional.v]: two executions of lifecycle steps of [kostep] from a
    common state that end quiet with no fiber failed agree up to renaming
    once the stale choices of their Inactive roots are normalised
    ([onorm]): canonical names name every fiber once, the same names occur
    with the same components (presence and selection included) and
    activity, corresponding fibers own each key, each key's service states
    are ≃, and every exported name has the same resolution and the same
    ties.

    Scope: spawned components and reaction components declare no optional
    name ([ONoOpt]; the parent may). A child then never changes its
    component: X-Begin's re-choice of presence ([orecomp]) is the identity
    on it, its presence being empty, so the core's trace invariant
    ([Episode.Corr], a child's component is the one its parent spawned)
    holds along the run as for the keys extension alone. With optional
    names on children, a child's first begin replaces the component its
    parent spawned by one read off the parent's selection, which that
    invariant does not allow; that case is [KeysOptionalSpawnB.v].

    What the proof changes in [ScopedSpawn]'s:
    - A root's re-choice of presence changes its base component (the
      second component of [(c, S)]) while it is Inactive, as the keys
      extension already changes its selection; the refibering relation
      ([ORF]) and what roots keep ([OKRootKeep]) fix only the first
      component. Provisions, exports and priorities read the first
      component only, so everything the core invariants say is kept.
    - Final states are normalised ([onorm]): an Inactive root takes the
      presence and the selection its next begin would choose; every root
      then has a current presence ([PFresh]) as well as a current
      selection.
    - In the rank induction two corresponding roots agree on everything
      but presence and selection; presence agrees because the exporters of
      an optional name have lower rank ([OAbove]), then the selection as in
      [ScopedSpawn].

    The hypotheses are those of [KeysOptionalLive] ([OptNotReq], [OAbove],
    [OSub]), every path to [Done] provides, and the core's hypotheses on
    the service ([ScopedSpawn]). Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress ScopedConf ScopedSpawn
  KeysOptional KeysOptionalLive KeysOptionalConf.
Import ListNotations.

Section KeysOptionalSpawn.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (oprog : C -> @OComponent N Σ C).

  Local Notation CC := (@C' N C).
  Local Notation XC := (@XC N CC).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation owner := (owner Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation rsX := (rsX Σ oprog).
  Local Notation T := (tableK N_eq_dec Σ oprog rsX).
  Local Notation prog' := (Scoped.prog' N_eq_dec Σ T).
  Local Notation step := (Calculus.step kdec Σ prog').
  Local Notation kostep := (KeysOptional.kostep N_eq_dec Σ oprog).
  Local Notation orecomp := (KeysOptional.orecomp N_eq_dec Σ oprog).
  Local Notation expected := (KeysOptional.expected N_eq_dec Σ oprog).
  Local Notation present := (KeysOptional.present N_eq_dec Σ oprog).
  Local Notation chosen := (KeysOptional.chosen N_eq_dec Σ oprog).
  Local Notation select := (Scoped.select N_eq_dec Σ T).
  Local Notation candidate := (Scoped.candidate N_eq_dec Σ T).
  Local Notation candidates := (Scoped.candidates N_eq_dec Σ T).
  Local Notation choose := (Scoped.choose N_eq_dec Σ T).
  Local Notation all_selected := (Scoped.all_selected N_eq_dec Σ T).
  Local Notation globals := (Scoped.globals Σ T).
  Local Notation fresh := (Scoped.fresh N_eq_dec Σ T).
  Local Notation rcomp := (ScopedTerm.rcomp N_eq_dec Σ T).
  Local Notation target := (Calculus.target Σ prog').
  Local Notation WF := (WF kdec Σ prog').
  Local Notation SI := (SI N_eq_dec Σ T).
  Local Notation oopt c := (oopt Σ (oprog c)).
  Local Notation oprovs c := (oprivs Σ (oprog c) ++ oexports Σ (oprog c)).

  (** ** Hypotheses *)
  Variable Sp : C -> C -> Prop.
  Hypothesis Sp_body : forall c T d, SpawnIn Σ d (obody Σ (oprog c) T) -> Sp c d.
  Hypothesis Sp_reacts : forall c d, In d (oreacts Σ (oprog c)) -> Sp c d.
  Variable Kb : nat.
  Hypothesis oHK : forall c T, Termination.Bounded Σ Kb (obody Σ (oprog c) T).
  Variable orank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c d, OAbove Σ oprog Sp c d -> orank c < orank d.
  Hypothesis Hbnd : forall c, orank c <= Rb.
  Hypothesis Onr : OptNotReq Σ oprog.
  Hypothesis oSub : OSub Σ oprog Sp.
  Hypothesis oTotal : forall c T y, In y (oprovs c) -> AllDoneProv Σ y (obody Σ (oprog c) T).
  (** Spawned and reaction components declare no optional name. *)
  Hypothesis ONoOpt : forall c d, Sp c d -> oopt d = [].

  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : Key) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair Σ prog' k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ prog' k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : Key) (a b : Op Σ) (ta tb : nat), CoPair Σ prog' k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Local Notation OKInv := (OKInv N_eq_dec Σ C_eq_dec oprog Sp Kb).
  Local Notation bt' := (bt' N_eq_dec Σ oprog rsX).
  Local Notation obase := (obase N_eq_dec Σ oprog).
  Local Notation oxc := (oxc N_eq_dec Σ oprog).
  Local Notation ofr := (ofr N_eq_dec Σ oprog rsX).
  Local Notation koquiet := (KeysOptionalLive.koquiet N_eq_dec Σ oprog).
  Local Notation kosettled := (KeysOptionalLive.kosettled N_eq_dec Σ oprog).
  Local Notation KOLRun := (KOLRun N_eq_dec Σ oprog).

  Definition xr (x : CC) : nat := orank (fst x).
  Local Notation rank' := (fun x : XC => xr (base x)).

  (** ** The keys hypotheses for the table [T] *)
  Lemma tHK : forall x, Termination.Bounded Σ Kb (xbody Σ (T x)).
  Proof. exact (HK_K N_eq_dec Σ oprog Kb oHK rsX). Qed.

  Lemma tRank : forall x y, KAbove Σ T x y -> xr x < xr y.
  Proof. exact (rank_K N_eq_dec Σ oprog Sp Sp_body orank Hrank rsX (rsX_ok Σ oprog Sp Sp_reacts)). Qed.

  Lemma tTot : forall x y, In y (xprovs Σ T x) -> AllDoneProv Σ y (xbody Σ (T x)).
  Proof. exact (tTotal N_eq_dec Σ oprog oTotal). Qed.

  Lemma kspawns_snd x y : KSpawns Σ T x y -> snd y = [].
  Proof.
    intros [Hs|Hs].
    - cbn in Hs; destruct (spawnin_olift Σ _ _ Hs) as (d0 & -> & _); reflexivity.
    - cbn in Hs; unfold KeysOptionalLive.rsX in Hs; apply in_map_iff in Hs as (c & <- & _); reflexivity.
  Qed.

  Lemma kspawns_sp x y : KSpawns Σ T x y -> Sp (fst x) (fst y).
  Proof. exact (spawns_K N_eq_dec Σ oprog Sp Sp_body rsX x y (rsX_ok Σ oprog Sp Sp_reacts)). Qed.

  Lemma chosen_nil c : chosen c [] = [].
  Proof. reflexivity. Qed.

  Lemma tSub : forall x y, KSpawns Σ T x y -> forall z, In z (globals y) -> In z (globals x).
  Proof.
    intros [c Sc] [d Sd] H z Hz.
    pose proof (kspawns_snd _ _ H) as E; cbn in E; subst Sd.
    pose proof (kspawns_sp _ _ H) as Hsp; cbn in Hsp.
    rewrite globals_K in Hz |- *; rewrite chosen_nil, app_nil_r in Hz.
    apply in_or_app; left; exact (oSub c d Hsp z Hz).
  Qed.

  Local Notation HK2 := (HK' N_eq_dec Σ T Kb tHK).
  Local Notation Total2 := (Total' N_eq_dec Σ T tTot).
  Local Notation Hrank2 := (Hrank2 N_eq_dec Σ T xr tRank).
  Local Notation PInv := (PInv kdec Σ prog' Kb).
  Local Notation TInv := (TInv kdec Σ prog' Kb).
  Local Notation pinv_step := (pinv_step kdec Σ prog' Kb HK2 rank' Hrank2 Total2 (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) HRI HCom).
  Local Notation FinalS := (FinalS kdec Σ prog' Kb).
  Local Notation Final := (Final kdec Σ prog' Kb).

  Lemma pinv_tinv (γ : State) : PInv γ -> TInv γ.
  Proof. intros P; exact (c0_t _ _ _ _ _ (s_c _ _ _ _ _ (p_s _ _ _ _ _ P))). Qed.

  Lemma okinv_si (γ : State) : OKInv γ -> SI γ.
  Proof. intros [[K _] _]; exact (si_K N_eq_dec Σ oprog _ rsX γ (ki_si _ _ _ _ K)). Qed.

  (** ** Children: no presence, so nothing to re-choose *)
  Lemma child_shape (γ : State) m fm q :
    TInv γ -> fibers γ m = Some fm -> fparent fm = Some q ->
    snd (base (fcomp fm)) = [] /\ oopt (fst (base (fcomp fm))) = [].
  Proof.
    intros TI Hm Hq.
    destruct (wf_parent _ _ _ _ (t_wf _ _ _ _ _ TI) m fm q Hm Hq) as (fq & Hfq & _ & Hu).
    pose proof (spawns_base N_eq_dec Σ T Kb γ TI q fq m fm Hfq Hu Hm) as Hs.
    split; [exact (kspawns_snd _ _ Hs) | exact (ONoOpt _ _ (kspawns_sp _ _ Hs))].
  Qed.

  Lemma filter_negb_nil (l : list (N * Scope)) :
    filter (fun p => negb (nmem N_eq_dec (fst p) [])) l = l.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    change (a :: filter (fun p => negb (nmem N_eq_dec (fst p) [])) l = a :: l); rewrite IH; reflexivity.
  Qed.

  (** ** Changing the components of Inactive fibers, the first component of
      the base kept *)
  Definition ORF (γ : State) (F : nat -> option Fiber) : Prop :=
    (forall m fm, F m = Some fm ->
       exists fm0, fibers γ m = Some fm0 /\ life fm = life fm0 /\ fparent fm = fparent fm0 /\
                   disposed fm = disposed fm0 /\ fst (base (fcomp fm)) = fst (base (fcomp fm0)) /\
                   scope (fcomp fm) = scope (fcomp fm0) /\ env (fcomp fm) = env (fcomp fm0) /\
                   tick (fcomp fm) = tick (fcomp fm0) /\
                   (is_installed (life fm0) = true -> fm = fm0)) /\
    (forall m fm0, fibers γ m = Some fm0 -> exists fm, F m = Some fm).

  Definition ORF2 (γ : State) (F : nat -> option Fiber) : Prop :=
    ORF γ F /\
    (forall m fm fm0, F m = Some fm -> fibers γ m = Some fm0 -> fparent fm0 <> None -> fm = fm0).

  Lemma orf_installed (γ : State) F m fm0 :
    ORF γ F -> fibers γ m = Some fm0 -> is_installed (life fm0) = true -> F m = Some fm0.
  Proof.
    intros [R1 R2] H0 Hi; destruct (R2 m fm0 H0) as [fm Hm].
    destruct (R1 m fm Hm) as (fm0' & H0' & _ & _ & _ & _ & _ & _ & _ & E).
    rewrite H0 in H0'; injection H0' as <-; rewrite Hm, (E Hi); reflexivity.
  Qed.

  Lemma fprovs_obs (f f' : Fiber) :
    fst (base (fcomp f)) = fst (base (fcomp f')) -> scope (fcomp f) = scope (fcomp f') ->
    fprovs Σ prog' f = fprovs Σ prog' f'.
  Proof. intros Eb Es; unfold fprovs; exact (provs_ostatic N_eq_dec Σ oprog _ _ Eb Es). Qed.

  Lemma orf_wf (γ : State) F : WF γ -> ORF γ F -> WF (with_fibers Σ γ F).
  Proof.
    intros W R; pose proof R as [R1 R2].
    destruct W as [Wn Wp Ws Wpar Wd Wv Wk Wb Wu Wuu]; split; cbn [Calculus.next Calculus.binds Calculus.fibers with_fibers] in *.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & _); eauto.
    - exact Wp.
    - intros m fm m' H I; destruct (R1 m fm H) as (fm0 & H0 & El & _); rewrite El in I; eauto.
    - intros m fm q H Hq; destruct (R1 m fm H) as (fm0 & H0 & _ & Ep & _); rewrite Ep in Hq.
      destruct (Wpar m fm0 q H0 Hq) as (fq & Hq0 & Iq & Uq).
      exists fq; split; [exact (orf_installed γ F q fq R Hq0 Iq) | auto].
    - intros m m' fm fm' Hne H H'.
      destruct (R1 m fm H) as (fm0 & H0 & _ & _ & _ & Eb & Es & _).
      destruct (R1 m' fm' H') as (fm0' & H0' & _ & _ & _ & Eb' & Es' & _).
      rewrite (fprovs_obs _ _ Eb Es), (fprovs_obs _ _ Eb' Es'); eauto.
    - intros m fm k p H I; destruct (R1 m fm H) as (fm0 & H0 & El & _); rewrite El in I; eauto.
    - intros m fm H I; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & Eq).
      rewrite El in I; rewrite (Eq I); eauto.
    - intros k b Hb; destruct (Wb k b Hb) as (fo & Ho & Io & Ko & Uo).
      exists fo; repeat split; auto; exact (orf_installed γ F _ fo R Ho Io).
    - intros m fm k p H I; destruct (R1 m fm H) as (fm0 & H0 & El & _); rewrite El in I; eauto.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _).
      pose proof (Wuu m fm0 H0) as U; rewrite El; exact U.
  Qed.

  Lemma orf_item (γ : State) F k p t :
    ORF γ F -> (Item Σ (with_fibers Σ γ F) k p t <-> Item Σ γ k p t).
  Proof.
    intros [R1 R2]; unfold Item, uacc; cbn [Calculus.fibers with_fibers]; split.
    - intros (m & fm & g & H & I); destruct (R1 m fm H) as (fm0 & H0 & El & _).
      rewrite El in I; eauto.
    - intros (m & fm0 & g & H0 & I); destruct (R2 m fm0 H0) as [fm H].
      destruct (R1 m fm H) as (fm0' & H0' & El & _); rewrite H0 in H0'; injection H0' as <-.
      exists m, fm, g; rewrite El; auto.
  Qed.

  Lemma orf2_tinv (γ : State) F : TInv γ -> ORF2 γ F -> TInv (with_fibers Σ γ F).
  Proof.
    intros [W [PF PT] [U Sp'] LB SO] [R E2]; pose proof R as [R1 R2].
    assert (Hpar : forall x fx m, F x = Some fx -> In (USpawn Σ m) (acc_of (life fx)) ->
              fibers γ x = Some fx /\
              forall fm, F m = Some fm -> fibers γ m = Some fm /\ fparent fm = Some x).
    { intros x fx m Hx Hu.
      destruct (R1 x fx Hx) as (fx0 & Hx0 & El & _ & _ & _ & _ & _ & _ & Ei).
      assert (Ins : is_installed (life fx0) = true) by (rewrite El in Hu; exact (ScopedSpawn.acc_installed Σ _ _ Hu)).
      pose proof (Ei Ins) as Efx; subst fx; split; [exact Hx0|].
      intros fm Hm; destruct (R1 m fm Hm) as (fm0 & Hm0 & _ & Ep & _).
      pose proof (SO x fx0 m fm0 Hx0 Hu Hm0) as Hp0.
      rewrite (E2 m fm fm0 Hm Hm0 ltac:(rewrite Hp0; discriminate)); auto. }
    split.
    - exact (orf_wf γ F W R).
    - split.
      + intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & E).
        destruct (is_installed (life fm0)) eqn:Hi.
        * rewrite (E eq_refl); exact (PF m fm0 H0).
        * destruct (life fm0) as [z| | |] eqn:L; try discriminate.
          exact (ProvF_inactive Σ prog' _ fm z El).
      + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
        destruct (R1 m1 f1 H1) as (f1' & H1' & E1 & _), (R1 m2 f2 H2) as (f2' & H2' & Ee & _).
        rewrite E1 in I1; rewrite Ee in I2; exact (PT m1 m2 f1' f2' k1 p1 g1 k2 p2 g2 t Hne H1' H2' I1 I2).
    - split; [exact U|].
      intros x fx m fm Hx Hu Hm; destruct (Hpar x fx m Hx Hu) as [Hx0 Hc].
      destruct (Hc fm Hm) as [Hm0 _]; exact (Sp' x fx m fm Hx0 Hu Hm0).
    - intros m fm P acc w H Hl; destruct (R1 m fm H) as (fm0 & H0 & El & _).
      rewrite El in Hl; exact (LB m fm0 P acc w H0 Hl).
    - intros x fx m fm Hx Hu Hm; destruct (Hpar x fx m Hx Hu) as [_ Hc].
      exact (proj2 (Hc fm Hm)).
  Qed.

  Lemma orf2_pinv (γ : State) F : PInv γ -> ORF2 γ F -> PInv (with_fibers Σ γ F).
  Proof.
    intros [[[T0 PI] SG SI0] EP] R2; pose proof R2 as [R E2]; pose proof R as [R1 R0].
    pose proof (orf2_tinv γ F T0 R2) as T'.
    pose proof T0 as [_ _ _ _ SO].
    split; [split; [split|..]|].
    - exact T'.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); exact (PI m fm0 H0).
      + unfold PIF; rewrite El; destruct (life fm0); try discriminate; exact Logic.I.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); exact (SG m fm0 H0).
      + unfold GF, uacc; rewrite El; destruct (life fm0); try discriminate; cbn.
        split; [constructor | intros k p t g []].
    - intros k b Hb; destruct (SI0 k b Hb) as (s0 & L & s & Hi & [Hs HL] & Rp & E).
      exists s0, L, s; split; [exact Hi|]; split; [split; [exact Hs|]|split; [exact Rp | exact E]].
      intros a t; rewrite (HL a t); cbn [Calculus.oplog with_fibers].
      rewrite (orf_item γ F k (pid Σ b) t R); reflexivity.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); pose proof (EP m fm0 H0) as Ep.
        assert (Hcorr : forall c w acc evs, acc = acc_of (life fm0) ->
                  Corr kdec Σ prog' γ c w acc evs ->
                  Corr kdec Σ prog' (with_fibers Σ γ F) c w acc evs).
        { intros c w acc evs Ea Co; apply (corr_mono kdec Σ prog' γ _ c w acc evs Co);
            [intros; reflexivity | intros; reflexivity|].
          intros x Hx fm' Hm'; cbn [Calculus.fibers with_fibers] in Hm'.
          destruct (R1 x fm' Hm') as (fx0 & Hx0 & _).
          rewrite Ea in Hx; pose proof (SO m fm0 x fx0 H0 Hx Hx0) as Hp.
          rewrite (E2 x fm' fx0 Hm' Hx0 ltac:(rewrite Hp; discriminate)); eauto. }
        unfold epl in *; destruct (life fm0) as [|P acc w|acc w|] eqn:L; try exact Logic.I;
          destruct Ep as (evs & Tr0 & Co); exists evs; split; try exact Tr0;
          apply Hcorr; auto.
      + unfold epl; rewrite El; destruct (life fm0); try discriminate; exact Logic.I.
  Qed.

  Lemma orf2_sl (γ : State) F : SLInv Σ γ -> ORF2 γ F -> SLInv Σ (with_fibers Σ γ F).
  Proof.
    intros SL [R _]; pose proof R as [R1 R2].
    split; cbn [Calculus.fibers with_fibers].
    - intros n f m H Hin; destruct (R1 n f H) as (f0 & H0 & El & _).
      rewrite El in Hin |- *; destruct (sl_live _ _ SL n f0 m H0 Hin) as [Hh|(fm0 & Hm0 & Hd)];
        [left; exact Hh | right].
      destruct (R2 m fm0 Hm0) as [fm Hm]; destruct (R1 m fm Hm) as (fm0' & Hm0' & _ & _ & Ed & _).
      rewrite Hm0 in Hm0'; injection Hm0' as <-; exists fm; split; [exact Hm | congruence].
    - intros n f H; destruct (R1 n f H) as (f0 & H0 & El & _); rewrite El; exact (sl_nodup _ _ SL n f0 H0).
    - intros m fm q H Hq; destruct (R1 m fm H) as (fm0 & H0 & _ & Ep & _).
      rewrite Ep in Hq; exact (sl_par _ _ SL m fm0 q H0 Hq).
  Qed.

  Lemma visible_orf (γ : State) F k : ORF γ F -> visible Σ (with_fibers Σ γ F) k = visible Σ γ k.
  Proof.
    intros [R1 R2]; unfold visible; cbn [Calculus.binds Calculus.fibers with_fibers].
    destruct (binds γ k) as [b|]; [|reflexivity].
    destruct (F (owner b)) as [fo|] eqn:Ho.
    - destruct (R1 _ fo Ho) as (fo0 & H0 & El & _); rewrite H0, El; reflexivity.
    - destruct (fibers γ (owner b)) as [fo0|] eqn:H0; [|reflexivity].
      destruct (R2 _ fo0 H0) as [fo Hfo]; congruence.
  Qed.

  Lemma candidates_orf (γ : State) F y : ORF γ F -> candidates (with_fibers Σ γ F) y = candidates γ y.
  Proof.
    intros R; pose proof R as [R1 R2]; unfold Scoped.candidates.
    change (names Σ (with_fibers Σ γ F)) with (names Σ γ).
    apply omap_ext_in; intros m _.
    destruct (F m) as [fm|] eqn:HF.
    - destruct (R1 m fm HF) as (fm0 & H0 & _ & _ & _ & Eb & Es & _).
      apply (cand_eq N_eq_dec Σ oprog (with_fibers Σ γ F) γ y m fm fm0 HF H0 Eb Es).
      rewrite (visible_orf γ F _ R); reflexivity.
    - destruct (fibers γ m) as [fm0|] eqn:H0.
      + destruct (R2 m fm0 H0) as [fm HF']; congruence.
      + unfold Scoped.candidate; cbn [Calculus.fibers with_fibers]; rewrite HF, H0; reflexivity.
  Qed.

  Lemma select_orf (γ : State) F y : ORF γ F -> select (with_fibers Σ γ F) y = select γ y.
  Proof. intros R; unfold Scoped.select; rewrite (candidates_orf γ F y R); reflexivity. Qed.

  Lemma tied_orf (γ : State) F y :
    ORF γ F -> tied N_eq_dec Σ T (with_fibers Σ γ F) y = tied N_eq_dec Σ T γ y.
  Proof. intros R; unfold Scoped.tied; rewrite (candidates_orf γ F y R); reflexivity. Qed.

  Lemma choose_orf (γ : State) F c : ORF γ F -> choose (with_fibers Σ γ F) c = choose γ c.
  Proof. intros R; apply (choose_ext N_eq_dec Σ T); intros y _; apply (select_orf γ F y R). Qed.

  Lemma present_orf (γ : State) F c : ORF γ F -> present (with_fibers Σ γ F) c = present γ c.
  Proof.
    intros R; unfold KeysOptional.present; apply filter_ext; intros y; unfold Scoped.selected.
    rewrite (sel_X N_eq_dec Σ oprog (with_fibers Σ γ F) y), (sel_X N_eq_dec Σ oprog γ y), (select_orf γ F y R).
    reflexivity.
  Qed.

  (** ** Roots keep the first component of their base *)
  Definition OKRootKeep (γ γ' : State) : Prop :=
    (forall m f', fibers γ' m = Some f' -> fparent f' = None ->
       exists f, fibers γ m = Some f /\ fparent f = None /\ fst (base (fcomp f)) = fst (base (fcomp f')) /\
                 scope (fcomp f) = scope (fcomp f') /\ env (fcomp f) = env (fcomp f') /\
                 tick (fcomp f) = tick (fcomp f') /\ disposed f = disposed f') /\
    (forall m f, fibers γ m = Some f -> fparent f = None -> disposed f = false ->
       exists f', fibers γ' m = Some f' /\ fparent f' = None /\ disposed f' = false).

  Lemma okrk_refl (γ : State) : OKRootKeep γ γ.
  Proof. split; intros m f H P; [exists f; auto 10 | intros D; exists f; auto]. Qed.

  Lemma okrk_trans (γ1 γ2 γ3 : State) : OKRootKeep γ1 γ2 -> OKRootKeep γ2 γ3 -> OKRootKeep γ1 γ3.
  Proof.
    intros [A1 B1] [A2 B2]; split.
    - intros m f3 H3 P3; destruct (A2 m f3 H3 P3) as (f2 & H2 & P2 & C2 & S2 & E2 & T2 & D2).
      destruct (A1 m f2 H2 P2) as (f1 & H1 & P1 & C1 & S1 & E1 & T1 & D1); exists f1; repeat split; congruence.
    - intros m f1 H1 P1 D1; destruct (B1 m f1 H1 P1 D1) as (f2 & H2 & P2 & D2); exact (B2 m f2 H2 P2 D2).
  Qed.

  Lemma okrk_of (γ γ' : State) : KRootKeep Σ γ γ' -> OKRootKeep γ γ'.
  Proof.
    intros [A B]; split; [|exact B].
    intros m f' H P; destruct (A m f' H P) as (f & Hf & Pf & Cb & Cs & Ce & Ct & Cd).
    exists f; rewrite Cb; auto 10.
  Qed.

  Lemma okrk_orf (γ : State) F : ORF γ F -> OKRootKeep γ (with_fibers Σ γ F).
  Proof.
    intros [R1 R2]; split; cbn [Calculus.fibers with_fibers].
    - intros m f' H P; destruct (R1 m f' H) as (f & Hf & _ & Ep & Ed & Eb & Es & Ee & Et & _).
      exists f; repeat split; congruence.
    - intros m f Hf P D; destruct (R2 m f Hf) as [f' H].
      destruct (R1 m f' H) as (f0 & H0 & _ & Ep & Ed & _); rewrite Hf in H0; injection H0 as <-.
      exists f'; repeat split; congruence.
  Qed.

  (** ** Re-choosing presence is a refibering *)
  Lemma orecomp_with (γ : State) n f : orecomp γ n f = with_fibers Σ γ (fibers (orecomp γ n f)).
  Proof. reflexivity. Qed.

  Lemma orf2_orecomp (γ : State) n f :
    TInv γ -> fibers γ n = Some f -> life f = Inactive Σ None -> ORF2 γ (fibers (orecomp γ n f)).
  Proof.
    intros TI Hn Hl.
    assert (Ech : forall q, fparent f = Some q ->
              mkFiber Σ (ox N_eq_dec Σ oprog γ f) (fparent f) (disposed f) (life f) = f).
    { intros q Hq; destruct (child_shape γ n f q TI Hn Hq) as [Es Eo].
      destruct f as [[[c S0] s e sl t] p d l]; cbn in Hq, Es, Eo; subst p S0.
      unfold ox, osel, KeysOptional.expected; cbn [Calculus.parent Calculus.comp base fst snd].
      rewrite Eo; cbn [filter]; rewrite filter_negb_nil, chosen_nil; cbn [map]; rewrite app_nil_r.
      reflexivity. }
    split; [split|].
    - intros m fm H; rewrite orecomp_eq, fibers_refiber in H.
      destruct (Nat.eqb_spec m n) as [->|].
      + injection H as <-; exists f; cbn; repeat split; try reflexivity; [exact Hn|].
        rewrite Hl; discriminate.
      + exists fm; repeat split; auto.
    - intros m fm0 H0; rewrite orecomp_eq, fibers_refiber; destruct (Nat.eqb_spec m n); eauto.
    - intros m fm fm0 H H0 Hp; rewrite orecomp_eq, fibers_refiber in H.
      destruct (Nat.eqb_spec m n) as [->|]; [|congruence].
      rewrite Hn in H0; injection H0 as <-; injection H as <-.
      destruct (fparent f) as [q|] eqn:Hq; [exact (Ech q eq_refl) | contradiction].
  Qed.

  (** ** Lifecycle runs keep the invariants and the roots *)
  Definition OI (γ : State) : Prop := PInv γ /\ SLInv Σ γ /\ OKInv γ.

  Lemma kostep_inv (γ γ' : State) n ℓ :
    OI γ -> In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = Some γ' -> OI γ' /\ OKRootKeep γ γ'.
  Proof.
    intros (P & SL & OK) Hin H.
    pose proof (okinv_si γ OK) as S0.
    pose proof (okinv_step N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts Kb oHK Onr γ γ' ℓ OK H) as OK'.
    pose proof (t_wf _ _ _ _ _ (pinv_tinv γ P)) as W.
    destruct (kostep_cases' N_eq_dec Σ oprog γ γ' ℓ H)
      as [St|[(q & f & _ & Hq & Hl & St)|(q & f & acc & w & Hq & _ & Hl & ->)]].
    - destruct (kstep_inv N_eq_dec Σ T Kb tHK xr tRank tTot Hwb HUI HTI HRI HCom γ γ' n (olab ℓ)
                  P SL S0 (olab_lifecycle ℓ n Hin) St) as (P' & SL' & _ & K).
      split; [split; [exact P' | split; [exact SL' | exact OK']] | exact (okrk_of _ _ K)].
    - pose proof (orf2_orecomp γ q f (pinv_tinv γ P) Hq Hl) as R2.
      pose proof (orf2_pinv γ _ P R2) as Pr; pose proof (orf2_sl γ _ SL R2) as SLr.
      pose proof (okrk_orf γ _ (proj1 R2)) as Kr.
      rewrite <- orecomp_with in Pr, SLr, Kr.
      pose proof (si_orecomp N_eq_dec Σ oprog Onr rsX γ q f W S0 Hq Hl) as Sr.
      assert (Hin1 : In (@LBegin C q) (lifecycle_labels q)) by (cbn; auto).
      destruct (kstep_inv N_eq_dec Σ T Kb tHK xr tRank tTot Hwb HUI HTI HRI HCom _ γ' q (olab (LBegin q))
                  Pr SLr Sr (olab_lifecycle _ q Hin1) St) as (P' & SL' & _ & K).
      split; [split; [exact P' | split; [exact SL' | exact OK']] | exact (okrk_trans _ _ _ Kr (okrk_of _ _ K))].
    - assert (Hl' : (exists P, life f = Loading Σ P acc w) \/ life f = Active Σ acc w)
        by (destruct Hl as [(P0 & Hl & _)|(Hl & _)]; [left; exists P0; exact Hl | right; exact Hl]).
      destruct (KeysOptional.forced_core N_eq_dec Σ oprog γ q f
                  (match life f with Loading _ _ _ _ => LDivert q | _ => LLeave q end) Hq
                  (fun P0 acc' w' E => ltac:(rewrite E; reflexivity))
                  (fun acc' w' E => ltac:(rewrite E; reflexivity)) acc w Hl') as [St|St].
      + assert (Hlc : is_lifecycle (match life f with Loading _ _ _ _ => @LDivert XC q | _ => LLeave q end))
          by (exists q; destruct (life f); cbn; tauto).
        split; [split; [exact (pinv_step γ _ _ (lifecycle_not_react _ Hlc) P St)|]|].
        * split; [exact (sl_step kdec Σ prog' Kb γ _ _ P SL Hlc St) | exact OK'].
        * exact (okrk_of _ _ (krk_of Σ _ _ (rk_step kdec Σ prog' Kb γ _ _ P Hlc St))).
      + assert (NR : forall a b, @ORestart XC q <> OReact a b) by (intros a b E; discriminate E).
        split; [split; [exact (pinv_step γ _ _ NR P St)|]|].
        * split; [exact (sl_restart kdec Σ prog' γ _ q SL St) | exact OK'].
        * exact (okrk_of _ _ (krk_restart N_eq_dec Σ T γ _ q St)).
  Qed.

  Lemma kolrun_inv (γ0 γ : State) : OI γ0 -> KOLRun γ0 γ -> OI γ /\ OKRootKeep γ0 γ.
  Proof.
    intros I0 R; induction R as [γ|γ n ℓ γ1 γ2 Hin Hs R IH].
    - split; [exact I0 | apply okrk_refl].
    - destruct (kostep_inv γ γ1 n ℓ I0 Hin Hs) as [I1 K1].
      destruct (IH I1) as [I2 K2]; split; [exact I2 | exact (okrk_trans _ _ _ K1 K2)].
  Qed.

  (** ** Final states *)
  Lemma final_kosettled (γ : State) : OI γ -> koquiet γ -> kosettled γ.
  Proof.
    intros (_ & _ & OK) Q; exact (koquiet_settled N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts Kb orank Rb
                                  Hrank Hbnd Onr oSub γ OK Q).
  Qed.

  Lemma child_ofresh (γ : State) n f q :
    TInv γ -> fibers γ n = Some f -> fparent f = Some q -> KeysOptional.ofresh N_eq_dec Σ oprog γ f = true.
  Proof.
    intros TI Hn Hq; destruct (child_shape γ n f q TI Hn Hq) as [Es Eo].
    unfold KeysOptional.ofresh, KeysOptional.expected; rewrite Hq; cbv zeta; rewrite Eo, Es; cbn.
    reflexivity.
  Qed.

  (** At a quiet state every child has both choices current. *)
  Lemma quiet_child_ofr (γ : State) n f q :
    OI γ -> koquiet γ -> NoFailed Σ γ -> fibers γ n = Some f -> fparent f = Some q -> ofr γ f = true.
  Proof.
    intros I Q NF Hn Hq.
    pose proof (pinv_tinv γ (proj1 I)) as TI.
    pose proof (final_kosettled γ I Q) as St.
    destruct (wf_parent _ _ _ _ (t_wf _ _ _ _ _ TI) n f q Hn Hq) as (fq & Hfq & Iq & _).
    destruct (koshape N_eq_dec Σ oprog γ q fq St NF Hfq) as [_ [[Lq _]|(accq & wq & Lq & _ & Fq)]];
      [rewrite Lq in Iq; discriminate|].
    unfold KeysOptionalLive.ofr in Fq |- *; apply andb_true_iff in Fq as [Fq _].
    apply andb_true_iff; split; [|exact (child_ofresh γ n f q TI Hn Hq)].
    exact (child_fresh N_eq_dec Σ T tSub γ n f q fq (kinv_tinv N_eq_dec Σ T Kb γ TI (okinv_si γ (proj2 (proj2 I))))
             Hn Hq Hfq Fq).
  Qed.

  (** Normalisation: an Inactive root takes what its next begin chooses. *)
  Definition onfib (γ : State) (f : Fiber) : Fiber :=
    match fparent f with
    | Some _ => f
    | None => if is_installed (life f) then f
              else mkFiber Σ (rcomp γ (oxc γ f)) (fparent f) (disposed f) (life f)
    end.

  Definition onorm (γ : State) : State :=
    with_fibers Σ γ (fun m => option_map (onfib γ) (fibers γ m)).

  Lemma orf_norm (γ : State) : ORF γ (fun m => option_map (onfib γ) (fibers γ m)).
  Proof.
    split.
    - intros m fm H; destruct (fibers γ m) as [fm0|] eqn:H0; [|discriminate].
      cbn in H; injection H as <-; exists fm0; unfold onfib.
      destruct (fparent fm0) as [q|] eqn:Hp; [repeat split; auto|].
      destruct (is_installed (life fm0)) eqn:Hi.
      + repeat split; auto.
      + repeat split; try reflexivity; intros E; congruence.
    - intros m fm0 H0; rewrite H0; eexists; reflexivity.
  Qed.

  Lemma orf2_norm (γ : State) : ORF2 γ (fun m => option_map (onfib γ) (fibers γ m)).
  Proof.
    split; [exact (orf_norm γ)|].
    intros m fm fm0 H H0 Hp; rewrite H0 in H; cbn in H; injection H as <-.
    unfold onfib; destruct (fparent fm0) as [q|]; [reflexivity | contradiction].
  Qed.

  Lemma onfib_life (γ : State) f : life (onfib γ f) = life f.
  Proof. unfold onfib; destruct (fparent f); [|destruct (is_installed (life f))]; reflexivity. Qed.

  Lemma onfib_disposed (γ : State) f : disposed (onfib γ f) = disposed f.
  Proof. unfold onfib; destruct (fparent f); [|destruct (is_installed (life f))]; reflexivity. Qed.

  Lemma onfib_parent (γ : State) f : fparent (onfib γ f) = fparent f.
  Proof. unfold onfib; destruct (fparent f) eqn:E; [|destruct (is_installed (life f))]; cbn; congruence. Qed.

  Lemma final_onorm (γ : State) : OI γ -> koquiet γ -> NoFailed Σ γ -> FinalS (onorm γ).
  Proof.
    intros I Q NF; pose proof I as (P & SL & OK).
    pose proof (pinv_tinv γ P) as TI; pose proof (t_wf _ _ _ _ _ TI) as W.
    pose proof (okinv_si γ OK) as S0.
    pose proof (final_kosettled γ I Q) as St.
    split; [|exact (orf2_sl γ _ SL (orf2_norm γ))].
    split; [exact (orf2_pinv γ _ P (orf2_norm γ))|]; split.
    - intros n fm H; unfold onorm in H; cbn [Calculus.fibers with_fibers] in H.
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
      pose proof (St n f Hn) as Sf; unfold KeysOptionalLive.kosettled_fiber, settled_fiber in *.
      rewrite onfib_life, onfib_disposed.
      assert (Ht : target (onorm γ) n =
                   if disposed f then None else resolve Σ γ (deps Σ (prog' (fcomp (onfib γ f))))).
      { unfold Calculus.target, onorm; cbn [Calculus.fibers with_fibers]; rewrite Hn; cbn [option_map].
        rewrite onfib_disposed; destruct (disposed f); [reflexivity|].
        apply resolve_ext; intros k; exact (visible_orf γ _ k (orf_norm γ)). }
      rewrite Ht.
      destruct (life f) as [[z|]|P0 acc w|acc w|acc w z] eqn:Hl; try exact Sf.
      + destruct Sf as [Hd Hbt]; split; [exact Hd|]; rewrite Hd.
        destruct (fparent f) as [q|] eqn:Hp.
        { unfold onfib; rewrite Hp.
          pose proof (quiet_child_ofr γ n f q I Q NF Hn Hp) as Ff.
          rewrite (bt'_ofr N_eq_dec Σ oprog rsX γ n f Hn Ff) in Hbt.
          unfold Calculus.target in Hbt; rewrite Hn, Hd in Hbt; exact Hbt. }
        unfold onfib; rewrite Hp, Hl; cbn [is_installed Calculus.comp].
        unfold KeysOptionalLive.bt' in Hbt; rewrite Hn, Hd in Hbt.
        destruct (all_selected γ (obase γ f)) eqn:A; [exact Hbt|].
        unfold Scoped.all_selected in A; apply Bool.not_true_iff_false in A.
        destruct (existsb (fun y => negb (Scoped.selected N_eq_dec Σ T γ y)) (globals (obase γ f))) eqn:Ex.
        * apply existsb_exists in Ex as (y & Hy & Ey).
          apply (resolve_none Σ γ ([], y)); [|exact (empty_invisible N_eq_dec Σ T γ y W S0)].
          cbn [Scoped.prog' deps]; unfold ScopedTerm.rcomp; cbn [base].
          apply in_map_iff; exists (Global y); split.
          -- unfold Scoped.dkey, Scoped.assoc_or; cbn [sel]; unfold Scoped.choose.
             rewrite (assoc_map N_eq_dec _ _ y Hy).
             unfold Scoped.selected in Ey; destruct (select γ y); [discriminate | reflexivity].
          -- unfold Scoped.globals in Hy; apply omap_In in Hy as (d & Hdd & E).
             destruct d as [y'|y']; [discriminate|]; injection E as ->; exact Hdd.
        * exfalso; apply A; apply forallb_forall; intros y Hy.
          destruct (Scoped.selected N_eq_dec Σ T γ y) eqn:Es; [reflexivity|].
          assert (existsb (fun y => negb (Scoped.selected N_eq_dec Σ T γ y)) (globals (obase γ f)) = true)
            by (apply existsb_exists; exists y; rewrite Es; auto).
          congruence.
      + destruct Sf as [Ht' _].
        unfold Calculus.target in Ht'; rewrite Hn in Ht'.
        unfold onfib; destruct (fparent f); [exact Ht'|]; rewrite Hl; cbn [is_installed]; exact Ht'.
    - intros n fm e H; unfold onorm in H; cbn [Calculus.fibers with_fibers] in H.
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
      rewrite onfib_life; exact (NF n f e Hn).
  Qed.

  (** Every fiber's selection is current, every root's presence too. *)
  Definition Fresh (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> sel (fcomp f) = choose γ (base (fcomp f)).

  Definition PFresh (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> fparent f = None -> snd (base (fcomp f)) = present γ (fst (base (fcomp f))).

  Lemma sel_of_fresh (γ : State) f : fresh γ f = true -> sel (fcomp f) = choose γ (base (fcomp f)).
  Proof.
    intros F; unfold Scoped.fresh in F; apply andb_true_iff in F as [_ F].
    destruct (list_eq_dec (ns_eq_dec N_eq_dec) (sel (fcomp f)) (choose γ (base (fcomp f)))) as [E|];
      [exact E | discriminate].
  Qed.

  Lemma fresh_onorm (γ : State) : OI γ -> koquiet γ -> NoFailed Σ γ -> Fresh (onorm γ).
  Proof.
    intros I Q NF n fm H.
    pose proof (final_kosettled γ I Q) as St.
    unfold onorm in H |- *; rewrite (choose_orf γ _ _ (orf_norm γ)).
    cbn [Calculus.fibers with_fibers] in H.
    destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
    destruct (fparent f) as [q|] eqn:Hp.
    { unfold onfib; rewrite Hp; apply sel_of_fresh.
      pose proof (quiet_child_ofr γ n f q I Q NF Hn Hp) as F.
      unfold KeysOptionalLive.ofr in F; apply andb_true_iff in F as [F _]; exact F. }
    destruct (koshape N_eq_dec Σ oprog γ n f St NF Hn) as [_ [[Hl _]|(acc & w & Hl & _ & F)]];
      unfold onfib; rewrite Hp, Hl; cbn [is_installed].
    - reflexivity.
    - unfold KeysOptionalLive.ofr in F; apply andb_true_iff in F as [F _]; exact (sel_of_fresh γ f F).
  Qed.

  Lemma pfresh_onorm (γ : State) : OI γ -> koquiet γ -> NoFailed Σ γ -> PFresh (onorm γ).
  Proof.
    intros I Q NF n fm H Hp.
    pose proof (final_kosettled γ I Q) as St.
    unfold onorm in H |- *; rewrite (present_orf γ _ _ (orf_norm γ)).
    cbn [Calculus.fibers with_fibers] in H.
    destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
    rewrite onfib_parent in Hp.
    destruct (koshape N_eq_dec Σ oprog γ n f St NF Hn) as [_ [[Hl _]|(acc & w & Hl & _ & F)]];
      unfold onfib; rewrite Hp, Hl; cbn [is_installed].
    - cbn; exact (expected_root N_eq_dec Σ oprog γ f Hp).
    - unfold KeysOptionalLive.ofr in F; apply andb_true_iff in F as [_ F].
      rewrite <- (ofresh_expected N_eq_dec Σ oprog γ f F); exact (expected_root N_eq_dec Σ oprog γ f Hp).
  Qed.

  Lemma si_onorm (γ : State) : OI γ -> SI (onorm γ).
  Proof.
    intros (P & SL & OK).
    pose proof (okinv_si γ OK) as S0; pose proof (t_wf _ _ _ _ _ (pinv_tinv γ P)) as W.
    destruct S0 as [U B Par Ld Ne Ch].
    pose proof (orf2_norm γ) as [R E2]; pose proof R as [R1 R2].
    assert (Fwd : forall m fm0, fibers γ m = Some fm0 ->
              exists fm, option_map (onfib γ) (fibers γ m) = Some fm /\ scope (fcomp fm) = scope (fcomp fm0)).
    { intros m fm0 H0; destruct (R2 m fm0 H0) as [fm H].
      destruct (R1 m fm H) as (fm0' & H0' & _ & _ & _ & _ & Es & _).
      rewrite H0 in H0'; injection H0' as <-; eauto. }
    unfold onorm; split; cbn [Calculus.next Calculus.fibers with_fibers].
    - intros m m' fm fm' Hm Hm' E.
      destruct (R1 m fm Hm) as (fm0 & H0 & _ & _ & _ & _ & Es & _).
      destruct (R1 m' fm' Hm') as (fm0' & H0' & _ & _ & _ & _ & Es' & _).
      apply (U m m' fm0 fm0' H0 H0'); congruence.
    - intros m fm Hm; destruct (R1 m fm Hm) as (fm0 & H0 & _ & _ & _ & _ & Es & _); rewrite Es.
      exact (B m fm0 H0).
    - intros m fm j s Hm Hs; destruct (R1 m fm Hm) as (fm0 & H0 & _ & Ep & _ & _ & Es & _).
      rewrite Es in Hs; destruct (Par m fm0 j s H0 Hs) as (q & fq & Pq & Hq & Eq).
      destruct (Fwd q fq Hq) as (fq' & Hq' & Eq').
      exists q, fq'; split; [congruence|]; split; [exact Hq'|]; congruence.
    - intros m fm Hm P0 acc w L.
      destruct (R1 m fm Hm) as (fm0 & H0 & El & _ & _ & _ & _ & _ & _ & Ei).
      assert (Efm : fm = fm0) by (apply Ei; rewrite <- El, L; reflexivity); subst fm.
      destruct (Ld m fm0 H0 P0 acc w L) as (j & Q & EP & K).
      exists j, Q; split; [exact EP|].
      intros m' fm' j' Hm' Hs; destruct (R1 m' fm' Hm') as (fm1 & H1 & _ & _ & _ & _ & Es1 & _).
      rewrite Es1 in Hs; exact (K m' fm1 j' H1 Hs).
    - intros m fm Hm; destruct (R1 m fm Hm) as (fm0 & H0 & _ & _ & _ & _ & Es & _); rewrite Es.
      exact (Ne m fm0 H0).
    - intros m fm q fq Hm Hp Hq.
      destruct (R1 m fm Hm) as (fm0 & H0 & _ & Ep & _).
      assert (Hp0 : fparent fm0 = Some q) by (rewrite <- Ep; exact Hp).
      rewrite (E2 m fm fm0 Hm H0 ltac:(rewrite Hp0; discriminate)).
      destruct (wf_parent _ _ _ _ W m fm0 q H0 Hp0) as (fq0 & Hq0 & Iq & _).
      rewrite (orf_installed γ _ q fq0 R Hq0 Iq) in Hq; injection Hq as <-.
      exact (Ch m fm0 q fq0 H0 Hp0 Hq0).
  Qed.

  (** ** The rank induction, with roots matched up to presence and selection *)
  Local Notation Corresp := (Corresp kdec Σ prog' rank').

  Definition RootsMatchO (la lb : nat -> nat) (γa γb : State) : Prop :=
    forall n fa, fibers γa n = Some fa -> fparent fa = None ->
      exists nb fb, fibers γb nb = Some fb /\ fparent fb = None /\ lb nb = la n /\
                    fst (base (fcomp fb)) = fst (base (fcomp fa)) /\ scope (fcomp fb) = scope (fcomp fa) /\
                    env (fcomp fb) = env (fcomp fa) /\ tick (fcomp fb) = tick (fcomp fa).

  Lemma present_corr la lb (γa γb : State) r c :
    FinalS γa -> FinalS γb -> SI γa -> SI γb -> RootInj Σ la γa -> RootInj Σ lb γb ->
    Corresp la lb γa γb r -> Corresp lb la γb γa r -> orank c <= r ->
    present γa c = present γb c.
  Proof.
    intros Fa Fb Sa Sb RIa RIb Cab Cba Hr; unfold KeysOptional.present; apply filter_ext_in; intros y Hy.
    assert (HE : forall c', In y (xexports Σ (T c')) -> xr c' < r).
    { intros c' He; assert (xr c' < orank c); [|lia].
      apply Hrank; left; exists y; split; [apply in_or_app; right; exact He | right; exact Hy]. }
    unfold Scoped.selected.
    rewrite (sel_X N_eq_dec Σ oprog γa y), (sel_X N_eq_dec Σ oprog γb y).
    rewrite (proj1 (select_corr N_eq_dec Σ T Kb xr la lb γa γb r y Fa Fb Sa Sb RIa RIb Cab Cba HE)).
    reflexivity.
  Qed.

  Lemma corr_stepO la lb (γa γb : State) r :
    FinalS γa -> FinalS γb -> SI γa -> SI γb -> Fresh γa -> Fresh γb -> PFresh γa -> PFresh γb ->
    RootInj Σ la γa -> RootInj Σ lb γb -> RootsMatchO la lb γa γb ->
    Corresp la lb γa γb r -> Corresp lb la γb γa r -> Corresp la lb γa γb (Datatypes.S r).
  Proof.
    intros Fa Fb Sa Sb Fra Frb Pra Prb RIa RIb RM IHab IHba x na fa CNa Ha Hr.
    assert (Hr' : rank' (fcomp fa) <= r) by (cbn in Hr |- *; lia).
    pose proof (p_s _ _ _ _ _ (proj1 (proj1 Fb))) as SIb.
    assert (Find : exists nb fb, CN Σ lb γb nb x /\ fibers γb nb = Some fb /\ fcomp fb = fcomp fa).
    { inversion CNa as [n f Hn Hp|n f p fp y j Hn Hp Hfp Hy Hj]; subst; rewrite Ha in Hn; injection Hn as <-.
      - destruct (RM na fa Ha Hp) as (nb & fb & Hfb & Hpb & Hl & Eb & Es & Ee & Et).
        exists nb, fb; split; [rewrite <- Hl; exact (cn_root Σ lb γb nb fb Hfb Hpb)|]; split; [exact Hfb|].
        assert (Ep : snd (base (fcomp fb)) = snd (base (fcomp fa))).
        { rewrite (Pra na fa Ha Hp), (Prb nb fb Hfb Hpb), Eb.
          symmetry; apply (present_corr la lb γa γb r _ Fa Fb Sa Sb RIa RIb IHab IHba); exact Hr'. }
        assert (Eb' : base (fcomp fb) = base (fcomp fa)).
        { destruct (base (fcomp fb)) as [cb Sb'], (base (fcomp fa)) as [ca Sa']; cbn in *; congruence. }
        rewrite (xc_eta (fcomp fb)), (xc_eta (fcomp fa)), (Fra na fa Ha), (Frb nb fb Hfb), Eb', Es, Ee, Et.
        f_equal; symmetry; exact (choose_corr N_eq_dec Σ T Kb xr tRank la lb γa γb r _ Fa Fb Sa Sb RIa RIb IHab IHba Hr').
      - destruct (final_fiber kdec Σ prog' Kb γa p fp (proj1 Fa) Hfp) as [E|(accp & wp & evp & Lp & Tp & Cp)].
        { unfold SpawnAt in Hj; rewrite E in Hj; cbn in Hj; destruct j; discriminate. }
        unfold SpawnAt in Hj; rewrite Lp in Hj; cbn [acc_of] in Hj.
        destruct (f2_nth _ _ _ j na (f2_rev _ _ _ (corr_f2 _ _ _ _ _ _ _ _ Cp)) Hj) as (c' & Hc' & Hca).
        pose proof (Hca fa Ha) as Ec.
        assert (Hsp : SpawnIn Σ c' (body Σ (prog' (fcomp fp)))).
        { apply (tr_spawnin kdec Σ prog' _ _ _ _ c' Tp); apply (proj2 (in_rev _ _)); exact (nth_error_In _ _ Hc'). }
        assert (Hrp : rank' (fcomp fp) < r).
        { pose proof (Hrank2 (fcomp fp) c' (or_intror (or_introl Hsp))); rewrite <- Ec in *; lia. }
        destruct (IHab y p fp Hy Hfp Hrp) as (pb & fpb & CNpb & Hfpb & Hcpb & Hapb & Hevp).
        rewrite Lp in Hapb; cbn in Hapb.
        destruct (final_fiber kdec Σ prog' Kb γb pb fpb (proj1 Fb) Hfpb) as [E|(accpb & wpb & evpb & Lpb & Tpb & Cpb)];
          [rewrite E in Hapb; discriminate|].
        pose proof (Hevp accp wp evp accpb wpb evpb Lp Lpb Tp Cp Tpb Cpb) as Eev.
        rewrite Eev in Hc'.
        destruct (f2_nth_r _ _ _ j c' (f2_rev _ _ _ (corr_f2 _ _ _ _ _ _ _ _ Cpb)) Hc') as (nb & Hnb & Hcb).
        assert (Inb : In nb (spawns Σ (acc_of (life fpb)))).
        { rewrite Lpb; apply (proj2 (in_rev _ _)); exact (nth_error_In _ _ Hnb). }
        destruct (sl_live _ _ (proj2 Fb) pb fpb nb Hfpb Inb) as [(a1 & w1 & z1 & E)|(fb & Hfb & _)];
          [rewrite Lpb in E; discriminate|].
        pose proof (t_so kdec Σ prog' Kb γb (c0_t kdec Σ prog' Kb γb (s_c _ _ _ _ _ SIb)) pb fpb nb fb Hfpb
                      (proj1 (in_spawns _ _ _) Inb) Hfb) as Hpar.
        exists nb, fb; split; [|split; [exact Hfb | rewrite (Hcb fb Hfb); exact (eq_sym Ec)]].
        apply (cn_child Σ lb γb nb fb pb fpb y j Hfb Hpar Hfpb CNpb); unfold SpawnAt; rewrite Lpb; exact Hnb. }
    destruct Find as (nb & fb & CNb & Hb & Hc).
    destruct (corr_pair kdec Σ prog' Kb rank' Hrank2 (wb_all _ Hwb) la lb γa γb r na fa nb fb Fa Fb IHab IHba Ha Hb Hc Hr')
      as [Hact Htr].
    exists nb, fb; auto.
  Qed.

  Lemma corresp_allO l1 l2 (γ1 γ2 : State) :
    FinalS γ1 -> FinalS γ2 -> SI γ1 -> SI γ2 -> Fresh γ1 -> Fresh γ2 -> PFresh γ1 -> PFresh γ2 ->
    RootInj Σ l1 γ1 -> RootInj Σ l2 γ2 ->
    RootsMatchO l1 l2 γ1 γ2 -> RootsMatchO l2 l1 γ2 γ1 ->
    forall r, Corresp l1 l2 γ1 γ2 r /\ Corresp l2 l1 γ2 γ1 r.
  Proof.
    intros F1 F2 S1 S2 Fr1 Fr2 Pr1 Pr2 RI1 RI2 R12 R21 r; induction r as [|r [IH12 IH21]].
    - split; intros x na fa _ _ Hr; lia.
    - split; [exact (corr_stepO l1 l2 γ1 γ2 r F1 F2 S1 S2 Fr1 Fr2 Pr1 Pr2 RI1 RI2 R12 IH12 IH21)
             | exact (corr_stepO l2 l1 γ2 γ1 r F2 F1 S2 S1 Fr2 Fr1 Pr2 Pr1 RI2 RI1 R21 IH21 IH12)].
  Qed.

  (** ** Two final states with matching roots agree up to renaming *)
  Local Notation CoPair_sym := (Recovery.CoPair_sym Σ prog').

  Theorem final_agreeO l1 l2 (γ1 γ2 : State) :
    FinalS γ1 -> FinalS γ2 -> SI γ1 -> SI γ2 -> Fresh γ1 -> Fresh γ2 -> PFresh γ1 -> PFresh γ2 ->
    RootInj Σ l1 γ1 -> RootInj Σ l2 γ2 ->
    RootsMatchO l1 l2 γ1 γ2 -> RootsMatchO l2 l1 γ2 γ1 ->
    AgreeL Σ l1 l2 γ1 γ2.
  Proof.
    intros F1 F2 Si1 Si2 Fr1 Fr2 Pr1 Pr2 RI1 RI2 RM12 RM21; unfold AgreeL.
    pose proof (proj2 F1) as S1; pose proof (proj2 F2) as S2.
    pose proof (proj1 (proj1 F1)) as P1; pose proof (proj1 (proj1 F2)) as P2.
    destruct (corresp_allO l1 l2 γ1 γ2 F1 F2 Si1 Si2 Fr1 Fr2 Pr1 Pr2 RI1 RI2 RM12 RM21 (Datatypes.S Rb)) as [C12 C21].
    assert (Hr : forall c : XC, rank' c < Datatypes.S Rb)
      by (intros c; pose proof (Hbnd (fst (base c))); unfold xr; cbn; lia).
    pose proof (p_s _ _ _ _ _ P1) as SI1; pose proof (p_s _ _ _ _ _ P2) as SI2.
    pose proof (sinv_wf _ _ _ _ _ SI1) as W1; pose proof (sinv_wf _ _ _ _ _ SI2) as W2.
    assert (Own : forall la lb (γa γb : State) (Fa : FinalS γa) (Fb : FinalS γb),
              Corresp la lb γa γb (Datatypes.S Rb) ->
              forall k ba x, binds γa k = Some ba -> CN Σ la γa (owner ba) x ->
              exists bb, binds γb k = Some bb /\ CN Σ lb γb (owner bb) x).
    { intros la lb γa γb Fa Fb Cab k ba x Hba Hx.
      pose proof (p_s _ _ _ _ _ (proj1 (proj1 Fa))) as SIa; pose proof (p_s _ _ _ _ _ (proj1 (proj1 Fb))) as SIb.
      destruct (wf_bind kdec Σ prog' γa (sinv_wf _ _ _ _ _ SIa) k ba Hba) as (fo & Hfo & _ & Hkp & Hup).
      destruct (final_fiber kdec Σ prog' Kb γa _ fo (proj1 Fa) Hfo) as [E|(acc & w & evs & Lo & _ & _)];
        [rewrite E in Hup; destruct Hup|].
      destruct (Cab x _ fo Hx Hfo (Hr _)) as (ob & fob & CNb & Hfob & Hc & Ha & _).
      rewrite Lo in Ha; cbn in Ha.
      assert (Hkb : In k (provs Σ (prog' (fcomp fob)))) by (rewrite Hc; exact (kmem_In kdec k _ Hkp)).
      pose proof (proj2 (owner_iff kdec Σ prog' Kb γb k ob (s_c _ _ _ _ _ SIb) (proj1 (proj2 (proj1 Fb)))
                           (proj2 (proj2 (proj1 Fb)))) (ex_intro _ fob (conj Hfob (conj Ha Hkb)))) as E.
      destruct (binds γb k) as [bb|]; [|discriminate]; injection E as E.
      exists bb; split; [reflexivity | rewrite E; exact CNb]. }
    split; [intros n f H; exact (cn_total kdec Σ prog' Kb l1 γ1 n f SI1 S1 H)|].
    split; [intros n f H; exact (cn_total kdec Σ prog' Kb l2 γ2 n f SI2 S2 H)|].
    split; [intros n x x'; exact (cn_fun Σ l1 γ1 n x x' S1)|].
    split; [intros n x x'; exact (cn_fun Σ l2 γ2 n x x' S2)|].
    split.
    { intros x n1 f1 Hx H1; destruct (C12 x n1 f1 Hx H1 (Hr _)) as (n2 & f2 & A & B & C' & D & _).
      exists n2, f2; auto. }
    split.
    { intros x n2 f2 Hx H2; destruct (C21 x n2 f2 Hx H2 (Hr _)) as (n1 & f1 & A & B & C' & D & _).
      exists n1, f1; auto. }
    split; [exact (Own l1 l2 γ1 γ2 F1 F2 C12)|].
    split; [exact (Own l2 l1 γ2 γ1 F2 F1 C21)|].
    intros k b1 b2 Hb1 Hb2.
    destruct (s_inv _ _ _ _ _ SI1 k b1 Hb1) as (s01 & L1 & s1 & Hi1 & PL1 & Rp1 & E1).
    destruct (s_inv _ _ _ _ _ SI2 k b2 Hb2) as (s02 & L2 & s2 & Hi2 & PL2 & Rp2 & E2).
    destruct (wf_bind kdec Σ prog' γ1 W1 k b1 Hb1) as (fo1 & Hfo1 & _ & _ & Hup1).
    destruct (wf_bind kdec Σ prog' γ2 W2 k b2 Hb2) as (fo2 & Hfo2 & _ & _ & Hup2).
    destruct (cn_total kdec Σ prog' Kb l1 γ1 _ fo1 SI1 S1 Hfo1) as [x Hx].
    destruct (Own l1 l2 γ1 γ2 F1 F2 C12 k b1 x Hb1 Hx) as (b2' & Hb2' & Hx2).
    rewrite Hb2 in Hb2'; injection Hb2' as <-.
    destruct (C12 x _ fo1 Hx Hfo1 (Hr _)) as (o2 & fo2' & CN2 & Hfo2' & Hc0 & Ha0 & Htr).
    rewrite <- (cn_inj Σ l2 γ2 _ _ x RI2 Hx2 CN2) in Hfo2'; rewrite Hfo2 in Hfo2'; injection Hfo2' as <-.
    destruct (final_fiber kdec Σ prog' Kb γ1 _ fo1 (proj1 F1) Hfo1) as [E|(acc1 & w1 & evs1 & L1' & T1 & C1)];
      [rewrite E in Hup1; destruct Hup1|].
    destruct (final_fiber kdec Σ prog' Kb γ2 _ fo2 (proj1 F2) Hfo2) as [E|(acc2 & w2 & evs2 & L2' & T2 & C2)];
      [rewrite E in Hup2; destruct Hup2|].
    pose proof (Htr acc1 w1 evs1 acc2 w2 evs2 L1' L2' T1 C1 T2 C2) as Eev.
    pose proof (wf_uprov_unique kdec Σ prog' γ1 W1 _ fo1 Hfo1) as U1; rewrite L1' in U1, Hup1.
    pose proof (wf_uprov_unique kdec Σ prog' γ2 W2 _ fo2 Hfo2) as U2; rewrite L2' in U2, Hup2.
    destruct (corr_find kdec Σ prog' γ1 _ w1 acc1 evs1 k (pid Σ b1) C1 U1 Hup1) as (s1' & Hi1' & Hf1).
    destruct (corr_find kdec Σ prog' γ2 _ w2 acc2 evs2 k (pid Σ b2) C2 U2 Hup2) as (s2' & Hi2' & Hf2).
    assert (s02 = s01) by (rewrite Eev in Hf1; congruence); subst s02.
    destruct (final_blocks kdec Σ prog' Kb (wb_all _ Hwb) HCom γ1 k b1 L1 (Calculus.next Σ γ1) s01 s1 (proj1 F1) (le_n _) Hb1 PL1 Rp1)
      as (x1 & X1 & Ex1).
    destruct (final_blocks kdec Σ prog' Kb (wb_all _ Hwb) HCom γ2 k b2 L2 (Calculus.next Σ γ2) s01 s2 (proj1 F2) (le_n _) Hb2 PL2 Rp2)
      as (x2 & X2 & Ex2).
    assert (EM : Permutation (filter nonnil (map (map fst) (map (blockAt kdec Σ γ1 k) (seq 0 (Calculus.next Σ γ1)))))
                             (filter nonnil (map (map fst) (map (blockAt kdec Σ γ2 k) (seq 0 (Calculus.next Σ γ2)))))).
    { rewrite !map_map.
      apply (perm_bij_blocks _ _ (fun a b => exists x, CN Σ l1 γ1 a x /\ CN Σ l2 γ2 b x));
        [apply seq_NoDup | apply seq_NoDup | | | | |].
      - intros a _; unfold blockAt, itemsAt; destruct (fibers γ1 a) as [fa|] eqn:Ha; [|left; reflexivity].
        right; destruct (cn_total kdec Σ prog' Kb l1 γ1 a fa SI1 S1 Ha) as [y Hy].
        destruct (C12 y a fa Hy Ha (Hr _)) as (b & fb & Hyb & Hb & _).
        exists b; split; [apply in_seq; pose proof (wf_names kdec Σ prog' γ2 W2 b fb Hb); lia | exists y; auto].
      - intros b _; unfold blockAt, itemsAt; destruct (fibers γ2 b) as [fb|] eqn:Hb; [|left; reflexivity].
        right; destruct (cn_total kdec Σ prog' Kb l2 γ2 b fb SI2 S2 Hb) as [y Hy].
        destruct (C21 y b fb Hy Hb (Hr _)) as (a & fa & Hya & Ha & _).
        exists a; split; [apply in_seq; pose proof (wf_names kdec Σ prog' γ1 W1 a fa Ha); lia | exists y; auto].
      - intros a b b' (y & Ha & Hb) (y' & Ha' & Hb').
        rewrite (cn_fun Σ l1 γ1 a y y' S1 Ha Ha') in Hb; exact (cn_inj Σ l2 γ2 b b' y' RI2 Hb Hb').
      - intros a a' b (y & Ha & Hb) (y' & Ha' & Hb').
        rewrite (cn_fun Σ l2 γ2 b y y' S2 Hb Hb') in Ha; exact (cn_inj Σ l1 γ1 a a' y' RI1 Ha Ha').
      - intros a b (y & Ha & Hb).
        destruct (cn_present Σ l1 γ1 a y Ha) as [fa Hfa]; destruct (cn_present Σ l2 γ2 b y Hb) as [fb Hfb].
        destruct (C12 y a fa Ha Hfa (Hr _)) as (b' & fb' & Hb' & Hfb' & _ & Hact & Htr').
        rewrite <- (cn_inj Σ l2 γ2 _ _ y RI2 Hb Hb') in Hfb'; rewrite Hfb in Hfb'; injection Hfb' as <-.
        unfold blockAt, itemsAt; rewrite Hfa, Hfb, !map_rev; f_equal.
        destruct (final_fiber kdec Σ prog' Kb γ1 a fa (proj1 F1) Hfa) as [Ea|(acca & wa & evsa & La & Ta & Ca)];
          destruct (final_fiber kdec Σ prog' Kb γ2 b fb (proj1 F2) Hfb) as [Eb|(accb & wb & evsb & Lb & Tb & Cb)].
        + unfold uacc; rewrite Ea, Eb; reflexivity.
        + rewrite Ea, Lb in Hact; discriminate.
        + rewrite La, Eb in Hact; discriminate.
        + unfold uacc; rewrite La, Lb; cbn [acc_of].
          rewrite (corr_ops kdec Σ prog' γ1 _ _ _ _ k Ca), (corr_ops kdec Σ prog' γ2 _ _ _ _ k Cb); f_equal.
          exact (Htr' acca wa evsa accb wb evsb La Lb Ta Ca Tb Cb). }
    pose proof (replay_blocks (CoPair Σ prog' k) Hwb HTI (CoPair_sym k) (HCom k) _ _ s01 x1 x2
                  (blocks_cross kdec Σ prog' Kb γ1 k _ SI1 (seq_NoDup _ _)) EM X1 X2) as Es.
    transitivity s1; [exact E1|]; transitivity x1; [exact Ex1|]; transitivity x2; [exact Es|].
    transitivity s2; symmetry; assumption.
  Qed.

  (** ** Confluence with spawn *)
  Lemma roots_matchO (γ0 γ1 γ2 : State) :
    OKRootKeep γ0 γ1 -> OKRootKeep γ0 γ2 -> Final γ1 ->
    RootsMatchO (fun n => n) (fun n => n) γ1 γ2.
  Proof.
    intros [A1 _] [A2 B2] F1 n fa Ha Hp.
    destruct (A1 n fa Ha Hp) as (f0 & H0 & P0 & Cb0 & Cs0 & Ce0 & Ct0 & D0).
    destruct (settled_shape Σ prog' γ1 n fa (proj1 (proj2 F1)) (proj2 (proj2 F1)) Ha) as [Hd _].
    destruct (B2 n f0 H0 P0 ltac:(congruence)) as (fb & Hb & Pb & _).
    destruct (A2 n fb Hb Pb) as (f0' & H0' & _ & Cb1 & Cs1 & Ce1 & Ct1 & _).
    rewrite H0 in H0'; injection H0' as <-.
    exists n, fb; split; [exact Hb|]; split; [exact Pb|]; split; [reflexivity|].
    repeat split; congruence.
  Qed.

  (** Two lifecycle runs of [kostep] from a common state, ending quiet with
      no failure, agree up to renaming once the stale presences and
      selections of their Inactive roots are normalised ([onorm] changes
      nothing else: bindings, parents, lives, the first components of base
      components and scopes stay as they are, and Active fibers and
      children are untouched); and every exported name is resolved alike,
      with the same ties. *)
  Theorem kospawn_confluence (γ0 γ1 γ2 : State) :
    PInv γ0 -> SLInv Σ γ0 -> OKInv γ0 ->
    KOLRun γ0 γ1 -> KOLRun γ0 γ2 ->
    koquiet γ1 -> koquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    Agree Σ (onorm γ1) (onorm γ2) /\
    (forall y, select γ1 y = select γ2 y /\ tied N_eq_dec Σ T γ1 y = tied N_eq_dec Σ T γ2 y).
  Proof.
    intros P0 S0 O0 R1 R2 Q1 Q2 NF1 NF2.
    assert (I0 : OI γ0) by (split; [exact P0 | split; [exact S0 | exact O0]]).
    destruct (kolrun_inv γ0 γ1 I0 R1) as [I1 K1].
    destruct (kolrun_inv γ0 γ2 I0 R2) as [I2 K2].
    pose proof (final_onorm γ1 I1 Q1 NF1) as F1; pose proof (final_onorm γ2 I2 Q2 NF2) as F2.
    pose proof (fresh_onorm γ1 I1 Q1 NF1) as Fr1; pose proof (fresh_onorm γ2 I2 Q2 NF2) as Fr2.
    pose proof (pfresh_onorm γ1 I1 Q1 NF1) as Pr1; pose proof (pfresh_onorm γ2 I2 Q2 NF2) as Pr2.
    pose proof (si_onorm γ1 I1) as N1; pose proof (si_onorm γ2 I2) as N2.
    pose proof (okrk_trans _ _ _ K1 (okrk_orf γ1 _ (orf_norm γ1))) as K1'.
    pose proof (okrk_trans _ _ _ K2 (okrk_orf γ2 _ (orf_norm γ2))) as K2'.
    assert (RI : forall γ : State, RootInj Σ (fun n => n) γ) by (intros γ n n' f f' _ _ _ _ E; exact E).
    assert (RM12 := roots_matchO γ0 _ _ K1' K2' (proj1 F1)).
    assert (RM21 := roots_matchO γ0 _ _ K2' K1' (proj1 F2)).
    split; [exact (final_agreeO _ _ (onorm γ1) (onorm γ2) F1 F2 N1 N2 Fr1 Fr2 Pr1 Pr2 (RI _) (RI _) RM12 RM21)|].
    intros y.
    destruct (corresp_allO _ _ (onorm γ1) (onorm γ2) F1 F2 N1 N2 Fr1 Fr2 Pr1 Pr2 (RI _) (RI _) RM12 RM21
                (Datatypes.S Rb)) as [C12 C21].
    assert (HE : forall c', In y (xexports Σ (T c')) -> xr c' < Datatypes.S Rb)
      by (intros c' _; pose proof (Hbnd (fst c')); unfold xr; lia).
    destruct (select_corr N_eq_dec Σ T Kb xr _ _ (onorm γ1) (onorm γ2) _ y F1 F2 N1 N2 (RI _) (RI _) C12 C21 HE)
      as [Es Et].
    unfold onorm in Es, Et; rewrite (select_orf γ1 _ y (orf_norm γ1)), (select_orf γ2 _ y (orf_norm γ2)) in Es.
    rewrite (tied_orf γ1 _ y (orf_norm γ1)), (tied_orf γ2 _ y (orf_norm γ2)) in Et.
    auto.
  Qed.

  (** The theorem's hypotheses on the start state hold initially. *)
  Lemma ostart_init : PInv (@init Key Σ XC) /\ SLInv Σ (@init Key Σ XC) /\ OKInv (@init Key Σ XC).
  Proof.
    split; [exact (pinv_init kdec Σ prog' Kb)|]; split; [|exact (okinv_init N_eq_dec Σ C_eq_dec oprog Sp Kb)].
    split; intros; discriminate.
  Qed.
End KeysOptionalSpawn.
