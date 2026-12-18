(** * Extension 1: confluence with spawn, for optional dependencies

    Counterpart of [SpawnConf.spawn_confluence]: two extended lifecycle
    executions from a common state that end quiet with no fiber failed
    agree up to renaming ([xspawn_confluence]): canonical names name every
    fiber once, the same names occur with the same components and
    activity, corresponding fibers own each key, and each key's service
    states are ≃.

    Spawned children and handlers may declare optional dependencies. Then
    [X-Begin] re-chooses a child's presence set, and its component
    [(c, [])], the spawn target in its parent's program, becomes [(c, S)].
    Two exact checks of the core no longer hold, and the proof replaces
    both by checks on the base component [c]:
    - [Progress.SpawnProv] (a child's component is one its parent's
      program spawns). At each state [γ] the core lemmas are applied to a
      table [TG [γ]] that differs from [prog'] only in its handler lists,
      to which it adds the components of the children present in [γ]
      (as [OptProgress.progG] does); no rule other than [O-React] reads
      handler lists, so [TG [γ]] and [prog'] take the same steps
      ([step_tbl]). Ranks still rise along [TG [γ]], since a child's base
      is one its parent's base spawns ([XSpawnProv], [above_TG]).
    - The [co_spawn] case of [Episode.Corr] (a child's component is the
      trace's spawn event). The trace invariant is read on base
      components ([theories/ProjEpisode.v], with [bse (c, S) = (c, [])]).

    The invariant along extended executions is [XP]. Re-choosing the
    presence of any Inactive fiber, root or child, keeps it ([xp_rf]).

    At the end, final states are normalised ([norm], as in [OptState.v]):
    every Inactive fiber takes the final presence, so that every fiber's
    presence is current ([Fresh]). The rank induction is
    [ProjEpisode.final_agreeB], applied to the table [TG [γ1; γ2]]. Two
    corresponding fibers, roots or children, are first known to have the
    same base component; that they have the same presence follows from
    the correspondence at lower ranks, because each optional key is
    provided by a fiber of lower rank ([present_corr], [fill]). *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic.
From Cordis Require Import Ext.Optional Ext.OptProgress Ext.OptConfluence Ext.OptState ProjEpisode.
Import ListNotations.

Section OptSpawn.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (xprog : C -> @XComponent K Σ C).

  Local Notation CC := (@Optional.C' K C).
  Local Notation State := (@State K Σ CC).
  Local Notation Fiber := (@Fiber K Σ CC).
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
  Local Notation bst := (bst Σ).
  Local Notation prog' := (prog' K_eq_dec Σ xprog).
  Local Notation step := (step K_eq_dec Σ prog').
  Local Notation xstep := (xstep K_eq_dec Σ xprog).
  Local Notation recomp := (recomp Σ xprog).
  Local Notation present := (present Σ xprog).
  Local Notation WF := (WF K_eq_dec Σ prog').
  Local Notation xdeps c := (xdeps Σ (xprog c)).
  Local Notation xopt c := (xopt Σ (xprog c)).
  Local Notation xprovs c := (xprovs Σ (xprog c)).

  (** ** Hypotheses *)
  Variable Kb : nat.
  Hypothesis xHK : forall c T, Bounded Σ Kb (xbody Σ (xprog c) T).
  Variable xrank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', XAbove Σ xprog c c' -> xrank c < xrank c'.
  Hypothesis Hbnd : forall c, xrank c <= Rb.
  Hypothesis xTotal : forall c T k, In k (xprovs c) -> AllDoneProv Σ k (xbody Σ (xprog c) T).

  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S),
    CoPair Σ prog' k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ prog' k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair Σ prog' k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Local Notation rank' := (fun x : CC => xrank (fst x)).

  Lemma spawnin_lift_snd (y : CC) (P : @Prog K Σ C) : SpawnIn Σ y (lift Σ P) -> snd y = [].
  Proof.
    induction P as [| |k a κ IH|k s Q IH|c Q IH]; cbn; intros H; inversion H; subst; eauto.
  Qed.

  Lemma Hrank2 : forall x y, Above Σ prog' x y -> rank' x < rank' y.
  Proof.
    intros x y [(k & Hp & Hd)|[Hs|Hr]]; apply Hrank.
    - left; exists k; split; [exact Hp|].
      unfold Optional.prog' in Hd; cbn [deps] in Hd.
      apply in_app_or in Hd as [Hd|Hd]; [left; exact Hd|].
      right; apply filter_In in Hd as [_ Hd].
      unfold kmem, keqb in Hd; apply existsb_exists in Hd as (k' & Hk' & E).
      destruct (K_eq_dec k k') as [->|]; [exact Hk' | discriminate].
    - right; left; unfold Optional.prog' in Hs; cbn [body] in Hs.
      eexists; exact (spawnin_lift Σ _ _ Hs).
    - right; right; unfold Optional.prog' in Hr; cbn [reacts] in Hr.
      apply in_map_iff in Hr as (c & <- & Hc); exact Hc.
  Qed.

  Local Notation HK' := (HK' K_eq_dec Σ xprog Kb xHK).
  Local Notation Total' := (Total' K_eq_dec Σ xprog xTotal).

  (** ** Tables that differ from [prog'] only in their handler lists *)
  Definition tblR (R : CC -> list CC) (x : CC) : @Component K Σ CC :=
    mkComponent (deps Σ (prog' x)) (provs Σ (prog' x)) (body Σ (prog' x)) (R x).

  (** [prog'] with the components of the children present in the states
      [γs] added as handlers. *)
  Definition RG (γs : list State) (x : CC) : list CC :=
    reacts Σ (prog' x) ++ flat_map (fun γ => kids K_eq_dec Σ C_eq_dec γ x) γs.

  Local Notation TG γs := (tblR (RG γs)).

  Lemma step_tbl R (γ : State) ℓ :
    (forall n i, ℓ <> OReact n i) -> Calculus.step K_eq_dec Σ (tblR R) γ ℓ = step γ ℓ.
  Proof. intros H; destruct ℓ; try reflexivity; exfalso; eapply H; reflexivity. Qed.

  Lemma above_TG γs x y :
    Forall (XSpawnProv Σ xprog) γs -> Above Σ (TG γs) x y -> rank' x < rank' y.
  Proof.
    intros XP [(k & Hp & Hd)|[Hs|Hr]].
    - apply (Hrank2 x y); left; exists k; split; [exact Hp | exact Hd].
    - apply (Hrank2 x y); right; left; exact Hs.
    - unfold tblR, RG in Hr; cbn [reacts] in Hr; apply in_app_or in Hr as [Hr|Hr].
      + apply (Hrank2 x y); right; right; exact Hr.
      + apply in_flat_map in Hr as (γ & Hγ & Hr).
        apply Hrank; right.
        apply (spawns_G K_eq_dec Σ C_eq_dec xprog γ x y (proj1 (Forall_forall _ _) XP γ Hγ)).
        right; unfold progG; cbn [reacts]; apply in_or_app; right; exact Hr.
  Qed.

  Lemma inv2_TG γs (γ : State) : In γ γs -> WF γ -> PidUnique Σ γ -> Inv2 Σ (TG γs) γ.
  Proof.
    intros Hin W U; split; [exact U|].
    intros x f m fm Hx Hu Hm; right.
    unfold tblR, RG; cbn [reacts]; apply in_or_app; right; apply in_flat_map; exists γ; split; [exact Hin|].
    unfold kids; apply in_flat_map; exists x; split; [exact (in_names K_eq_dec Σ prog' γ x f W Hx)|].
    rewrite Hx; match goal with |- context [if ?d then _ else _] => destruct d as [_|N]; [|contradiction N; reflexivity] end.
    unfold spawned_comps; apply in_flat_map; exists (USpawn Σ m); split; [exact Hu|].
    rewrite Hm; left; reflexivity.
  Qed.

  (** *** The core's invariants do not read handler lists *)
  Lemma wf_of_tbl R (γ : State) : Preservation.WF K_eq_dec Σ (tblR R) γ -> WF γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  Lemma wf_to_tbl R (γ : State) : WF γ -> Preservation.WF K_eq_dec Σ (tblR R) γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  Lemma prov_of_tbl R (γ : State) : Prov Σ (tblR R) γ -> Prov Σ prog' γ.
  Proof. intros [P T]; split; assumption. Qed.

  Lemma sinv_conv R1 R2 (γ : State) :
    SInv K_eq_dec Σ (tblR R1) Kb γ -> Inv2 Σ (tblR R2) γ -> SInv K_eq_dec Σ (tblR R2) Kb γ.
  Proof.
    intros [[[W [PF PT] _ LB SO] PI] G I] I2.
    split; [split; [split|]|..].
    - exact (wf_to_tbl R2 γ (wf_of_tbl R1 γ W)).
    - split; assumption.
    - exact I2.
    - exact LB.
    - exact SO.
    - exact PI.
    - exact G.
    - exact I.
  Qed.

  Lemma tr_conv R1 R2 c ρ evs P :
    Tr K_eq_dec Σ (tblR R1) c ρ evs P -> Tr K_eq_dec Σ (tblR R2) c ρ evs P.
  Proof.
    intros H; induction H as [|evs k a κ s0 s1 s' g o T IH R Rp X|evs k s P T IH|evs c' P T IH].
    - exact (tr_nil K_eq_dec Σ (tblR R2) c ρ).
    - eapply tr_op; [exact IH | exact R | exact Rp | exact X].
    - apply tr_prov; exact IH.
    - apply tr_spawn; exact IH.
  Qed.

  Lemma corr_conv R1 R2 (γ : State) c w acc evs :
    Corr K_eq_dec Σ (tblR R1) γ c w acc evs -> Corr K_eq_dec Σ (tblR R2) γ c w acc evs.
  Proof.
    intros H; induction H as [|k p t g a acc evs H IH Ho Hr|k p s acc evs H IH Hi|m c' acc evs H IH Hc].
    - apply co_nil.
    - apply co_op; [exact IH | exact Ho | exact Hr].
    - apply co_prov; [exact IH | exact Hi].
    - apply co_spawn; [exact IH | exact Hc].
  Qed.

  (** *** The table's hypotheses *)
  Definition bse' (x : CC) : CC := (fst x, []).

  Lemma HK_T R : forall x, Bounded Σ Kb (body Σ (tblR R x)).
  Proof. exact HK'. Qed.

  Lemma Total_T R : forall x k, In k (provs Σ (tblR R x)) -> AllDoneProv Σ k (body Σ (tblR R x)).
  Proof. exact Total'. Qed.

  Lemma HRI_T R : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S),
    CoPair Σ (tblR R) k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ (tblR R) k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Proof. exact HRI. Qed.

  Lemma HCom_T R : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair Σ (tblR R) k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.
  Proof. exact HCom. Qed.

  Lemma Hbse_T R : forall c c', SpawnIn Σ c' (body Σ (tblR R c)) -> bse' c' = c'.
  Proof.
    intros c [c0 s] H; pose proof (spawnin_lift_snd (c0, s) _ H) as E; cbn in E; subst s; reflexivity.
  Qed.

  Lemma Hbse_rank : forall c, rank' (bse' c) = rank' c.
  Proof. reflexivity. Qed.

  Local Notation PInvB R := (PInvB K_eq_dec Σ (tblR R) Kb bse').
  Local Notation EPInvB R := (EPInvB K_eq_dec Σ (tblR R) bse').

  Lemma ep_conv R1 R2 (γ : State) : EPInvB R1 γ -> EPInvB R2 γ.
  Proof.
    intros E m f H; specialize (E m f H); unfold eplB in *.
    destruct (life f); try exact Logic.I; destruct E as (evs & T & Co); exists evs;
      split; first [exact (tr_conv R1 R2 _ _ _ _ T) | exact (corr_conv R1 R2 _ _ _ _ _ Co)].
  Qed.

  Lemma pinvB_conv R1 R2 (γ : State) : PInvB R1 γ -> Inv2 Σ (tblR R2) γ -> PInvB R2 γ.
  Proof.
    intros [SI EP] I2; split; [exact (sinv_conv R1 R2 γ SI I2) | exact (ep_conv R1 R2 γ EP)].
  Qed.

  (** ** The invariant along extended executions *)
  Record XP (γ : State) : Prop := {
    xp_xs : XSpawnProv Σ xprog γ;
    xp_p : PInvB (RG [γ]) γ
  }.

  Lemma xp_init : XP (@init K Σ CC).
  Proof.
    split; [cbn; intros; discriminate|].
    exact (pinvB_init K_eq_dec Σ (TG [@init K Σ CC]) Kb bse').
  Qed.

  Lemma sinv_parts R (γ : State) :
    SInv K_eq_dec Σ (tblR R) Kb γ -> WF γ /\ Prov Σ prog' γ /\ PidUnique Σ γ.
  Proof.
    intros [[[W P I2 _ _] _] _ _]; split; [exact (wf_of_tbl R γ W)|].
    split; [exact (prov_of_tbl R γ P) | exact (i2_pid Σ _ γ I2)].
  Qed.

  Lemma xinv_xp (γ : State) : XP γ -> XInv K_eq_dec Σ xprog γ.
  Proof.
    intros [XS [SI _]]; destruct (sinv_parts _ γ SI) as (W & P & U).
    exact (Build_XInv K_eq_dec Σ xprog γ W P U XS).
  Qed.

  Lemma Hrank_T (γ : State) : XSpawnProv Σ xprog γ -> forall x y, Above Σ (TG [γ]) x y -> rank' x < rank' y.
  Proof. intros XS x y; apply above_TG; constructor; [exact XS | constructor]. Qed.

  (** Every core step but a reaction keeps the invariant. *)
  Lemma xp_core (γ γ' : State) ℓ : XP γ -> (forall n i, ℓ <> OReact n i) -> step γ ℓ = Some γ' -> XP γ'.
  Proof.
    intros P NR H; pose proof (xinv_xp γ P) as XI; destruct P as [XS P].
    assert (HT : Calculus.step K_eq_dec Σ (TG [γ]) γ ℓ = Some γ') by (rewrite step_tbl; assumption).
    pose proof (pinv_stepB K_eq_dec Σ (TG [γ]) Kb (HK_T _) rank' (Hrank_T γ XS) (Total_T _)
                  (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) (HRI_T _) (HCom_T _) bse' (Hbse_T _) γ γ' ℓ NR P HT) as P'.
    pose proof (xinv_core K_eq_dec Σ C_eq_dec xprog γ γ' ℓ XI H) as [_ _ _ XS'].
    destruct (sinv_parts _ γ' (pb_s _ _ _ _ _ _ P')) as (W' & _ & U').
    split; [exact XS' | exact (pinvB_conv _ _ γ' P' (inv2_TG [γ'] γ' (or_introl eq_refl) W' U'))].
  Qed.

  (** ** Changing the components of Inactive fibers *)
  Lemma acc_installed (l : @Life K Σ CC) u : In u (acc_of l) -> is_installed l = true.
  Proof. destruct l; cbn; [intros []|reflexivity..]. Qed.

  Lemma xp_rf (γ : State) F : XP γ -> RF Σ γ F -> XP (with_fibers Σ γ F).
  Proof.
    intros [XS [[[[W [PF PT] I2 LB SO] PI] SG SI] EP]] R; pose proof R as [R1 R2].
    set (γF := with_fibers Σ γ F).
    (* a fiber holding an item is installed, so unchanged *)
    assert (Hacc : forall x fx u, F x = Some fx -> In u (acc_of (life fx)) -> fibers γ x = Some fx).
    { intros x fx u Hx Hu.
      destruct (R1 x fx Hx) as (fx0 & Hx0 & El & _ & _ & _ & Ei).
      assert (Ins : is_installed (life fx0) = true) by (rewrite El in Hu; exact (acc_installed _ _ Hu)).
      rewrite (Ei Ins); exact Hx0. }
    assert (W' : WF γF) by exact (rf_wf K_eq_dec Σ xprog γ F (wf_of_tbl _ γ W) R).
    assert (U' : PidUnique Σ γF) by exact (i2_pid Σ _ γ I2).
    split.
    - intros x fx m fm Hx Hu Hm; cbn [Calculus.fibers with_fibers] in Hx, Hm.
      pose proof (Hacc x fx _ Hx Hu) as Hx0.
      destruct (R1 m fm Hm) as (fm0 & Hm0 & _ & _ & _ & Ec & _).
      rewrite Ec; exact (XS x fx m fm0 Hx0 Hu Hm0).
    - split; [split; [split; [split|]|..]|].
      + exact (wf_to_tbl _ γF W').
      + split.
        * intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
          destruct (is_installed (life fm0)) eqn:Hi.
          -- rewrite (E eq_refl); exact (PF m fm0 H0).
          -- destruct (life fm0) as [z| | |] eqn:L; try discriminate.
             exact (ProvF_inactive Σ (TG [γF]) _ fm z El).
        * intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2'.
          destruct (R1 m1 f1 H1) as (f1' & H1' & E1 & _), (R1 m2 f2 H2) as (f2' & H2' & Ee & _).
          rewrite E1 in I1; rewrite Ee in I2'; exact (PT m1 m2 f1' f2' k1 p1 g1 k2 p2 g2 t Hne H1' H2' I1 I2').
      + exact (inv2_TG [γF] γF (or_introl eq_refl) W' U').
      + intros m fm P acc w H Hl; destruct (R1 m fm H) as (fm0 & H0 & El & _).
        rewrite El in Hl; exact (LB m fm0 P acc w H0 Hl).
      + intros x fx m fm Hx Hu Hm; cbn [Calculus.fibers with_fibers] in Hx, Hm.
        pose proof (Hacc x fx _ Hx Hu) as Hx0.
        destruct (R1 m fm Hm) as (fm0 & Hm0 & _ & Ep & _).
        rewrite Ep; exact (SO x fx m fm0 Hx0 Hu Hm0).
      + intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
        destruct (is_installed (life fm0)) eqn:Hi.
        * rewrite (E eq_refl); exact (PI m fm0 H0).
        * unfold PIF; rewrite El; destruct (life fm0); try discriminate; exact Logic.I.
      + intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
        destruct (is_installed (life fm0)) eqn:Hi.
        * rewrite (E eq_refl); exact (SG m fm0 H0).
        * unfold GF, uacc; rewrite El; destruct (life fm0); try discriminate; cbn.
          split; [constructor | intros k p t g []].
      + intros k b Hb; destruct (SI k b Hb) as (s0 & L & s & Hi & [Hs HL] & Rp & E).
        exists s0, L, s; split; [exact Hi|]; split; [split; [exact Hs|]|split; [exact Rp | exact E]].
        intros a t; unfold γF; rewrite (HL a t); cbn [Calculus.oplog with_fibers].
        rewrite (rf_item Σ γ F k (pid Σ b) t R); reflexivity.
      + intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
        destruct (is_installed (life fm0)) eqn:Hi.
        * rewrite (E eq_refl); pose proof (EP m fm0 H0) as Ep.
          assert (Hcorr : forall c w acc evs, acc = acc_of (life fm0) ->
                    Corr K_eq_dec Σ (TG [γ]) (proj Σ bse' γ) c w acc evs ->
                    Corr K_eq_dec Σ (TG [γF]) (proj Σ bse' γF) c w acc evs).
          { intros c w acc evs Ea Co; apply (corr_conv (RG [γ]) (RG [γF])).
            apply (corr_keepB K_eq_dec Σ (TG [γ]) bse' γ γF c w acc evs Co);
              [intros; reflexivity | intros; reflexivity|].
            intros x Hx fm' Hm'; cbn [Calculus.fibers with_fibers] in Hm'.
            destruct (R1 x fm' Hm') as (fx0 & Hx0 & _ & _ & _ & Ec & _).
            exists fx0; split; [exact Hx0 | unfold bse'; rewrite Ec; reflexivity]. }
          unfold eplB in *; destruct (life fm0) as [|P acc w|acc w|] eqn:L; try exact Logic.I;
            destruct Ep as (evs & T & Co); exists evs;
            (split; [exact (tr_conv _ _ _ _ _ _ T) | apply Hcorr; auto]).
        * unfold eplB; rewrite El; destruct (life fm0); try discriminate; exact Logic.I.
  Qed.

  Lemma rf_sl (γ : State) F : SLInv Σ γ -> RF Σ γ F -> SLInv Σ (with_fibers Σ γ F).
  Proof.
    intros SL R; pose proof R as [R1 R2].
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

  (** ** Base-level root keeping *)
  Definition XRootKeep (γ γ' : State) : Prop :=
    (forall m f', fibers γ' m = Some f' -> fparent f' = None ->
       exists f, fibers γ m = Some f /\ fparent f = None /\ fst (fcomp f) = fst (fcomp f') /\
                 disposed f = disposed f') /\
    (forall m f, fibers γ m = Some f -> fparent f = None -> disposed f = false ->
       exists f', fibers γ' m = Some f' /\ fparent f' = None /\ disposed f' = false).

  Lemma xrk_refl (γ : State) : XRootKeep γ γ.
  Proof. split; intros m f H P; [exists f; auto | intros D; exists f; auto]. Qed.

  Lemma xrk_trans (γ1 γ2 γ3 : State) : XRootKeep γ1 γ2 -> XRootKeep γ2 γ3 -> XRootKeep γ1 γ3.
  Proof.
    intros [A1 B1] [A2 B2]; split.
    - intros m f3 H3 P3; destruct (A2 m f3 H3 P3) as (f2 & H2 & P2 & C2 & D2).
      destruct (A1 m f2 H2 P2) as (f1 & H1 & P1 & C1 & D1); exists f1; repeat split; congruence.
    - intros m f1 H1 P1 D1; destruct (B1 m f1 H1 P1 D1) as (f2 & H2 & P2 & D2); exact (B2 m f2 H2 P2 D2).
  Qed.

  Lemma xrk_of (γ γ' : State) : RootKeep Σ γ γ' -> XRootKeep γ γ'.
  Proof.
    intros [A B]; split; [|exact B].
    intros m f' H P; destruct (A m f' H P) as (f & Hf & Pf & Cf & Df); exists f; rewrite Cf; auto.
  Qed.

  Lemma xrk_rf (γ : State) F : RF Σ γ F -> XRootKeep γ (with_fibers Σ γ F).
  Proof.
    intros [R1 R2]; split; cbn [Calculus.fibers with_fibers].
    - intros m f' H P; destruct (R1 m f' H) as (f & Hf & _ & Ep & Ed & Ec & _).
      exists f; repeat split; congruence.
    - intros m f Hf P D; destruct (R2 m f Hf) as [f' H].
      destruct (R1 m f' H) as (f0 & H0 & _ & Ep & Ed & _); rewrite Hf in H0; injection H0 as <-.
      exists f'; repeat split; congruence.
  Qed.

  Lemma xrk_restart (γ γ' : State) n : step γ (ORestart n) = Some γ' -> XRootKeep γ γ'.
  Proof.
    intros H; destruct (restart_shape K_eq_dec Σ prog' γ γ' n H) as (f & acc & w & Hn & _ & _ & ->).
    split.
    - intros m fm Hm P; cbn [set_life set_fiber with_fibers Calculus.fibers] in Hm; unfold fupd in Hm.
      destruct (Nat.eqb_spec m n) as [->|]; [injection Hm as <-; exists f; auto|exists fm; auto].
    - intros m f0 H0 P D; cbn [set_life set_fiber with_fibers Calculus.fibers]; unfold fupd.
      destruct (Nat.eqb_spec m n) as [->|]; [rewrite Hn in H0; injection H0 as <-; cbn; eauto|eauto].
  Qed.

  (** ** Extended runs keep [XP], [SLInv], and the roots *)
  Lemma xp_lstep (γ γ' : State) ℓ :
    XP γ -> SLInv Σ γ -> is_lifecycle ℓ -> step γ ℓ = Some γ' ->
    XP γ' /\ SLInv Σ γ' /\ XRootKeep γ γ'.
  Proof.
    intros P SL Hlc H.
    pose proof (lifecycle_not_react _ Hlc) as NR.
    assert (HT : Calculus.step K_eq_dec Σ (TG [γ]) γ ℓ = Some γ') by (rewrite step_tbl; assumption).
    pose proof (pb_s _ _ _ _ _ _ (xp_p γ P)) as SI.
    split; [exact (xp_core γ γ' ℓ P NR H)|].
    split; [exact (sl_stepS K_eq_dec Σ (TG [γ]) Kb γ γ' ℓ SI SL Hlc HT)|].
    exact (xrk_of _ _ (rk_stepS K_eq_dec Σ (TG [γ]) Kb γ γ' ℓ SI Hlc HT)).
  Qed.

  Lemma xstep_inv (γ γ' : State) n ℓ :
    XP γ -> SLInv Σ γ -> In ℓ (@lifecycle_labels C n) -> xstep γ ℓ = Some γ' ->
    XP γ' /\ SLInv Σ γ' /\ XRootKeep γ γ'.
  Proof.
    intros P SL Hin H.
    destruct (xstep_core K_eq_dec Σ xprog γ γ' ℓ H) as [St|[(m & f & _ & Hm & Hl & St)|(m & St)]].
    - exact (xp_lstep γ γ' _ P SL (@xlab_lifecycle K C n ℓ Hin) St).
    - assert (Hlc : is_lifecycle (@LBegin CC m)) by (exists m; cbn; auto).
      assert (Hi : is_installed (life f) = false) by (rewrite Hl; reflexivity).
      pose proof (rf_recomp Σ xprog γ m f Hm Hi) as R.
      pose proof (xp_rf γ _ P R) as Pr; pose proof (rf_sl γ _ SL R) as SLr.
      pose proof (xrk_rf γ _ R) as Kr.
      rewrite <- recomp_with in Pr, SLr, Kr.
      destruct (xp_lstep _ γ' _ Pr SLr Hlc St) as (P' & S' & K').
      split; [exact P'|]; split; [exact S' | exact (xrk_trans _ _ _ Kr K')].
    - assert (NR : forall a b, @ORestart CC m <> OReact a b) by (intros a b E; discriminate E).
      split; [exact (xp_core γ γ' _ P NR St)|].
      split; [exact (sl_restart K_eq_dec Σ prog' γ γ' m SL St)|].
      exact (xrk_restart γ γ' m St).
  Qed.

  Lemma xlrun_inv (γ0 γ : State) :
    XP γ0 -> SLInv Σ γ0 -> XLRun K_eq_dec Σ xprog γ0 γ ->
    XP γ /\ SLInv Σ γ /\ XRootKeep γ0 γ.
  Proof.
    intros P0 S0 R; induction R as [γ|γ n ℓ γ1 γ2 Hin Hs R IH].
    - split; [exact P0 | split; [exact S0 | apply xrk_refl]].
    - destruct (xstep_inv γ γ1 n ℓ P0 S0 Hin Hs) as (P1 & S1 & K1).
      destruct (IH P1 S1) as (P2 & S2 & K2); split; [exact P2 | split; [exact S2 | exact (xrk_trans _ _ _ K1 K2)]].
  Qed.

  (** ** Final states, normalised *)
  Local Notation norm := (norm Σ xprog).
  Local Notation nfib := (nfib Σ xprog).

  Lemma nfib_life (γ : State) f : life (nfib γ f) = life f.
  Proof. unfold OptState.nfib; destruct (is_installed (life f)); reflexivity. Qed.

  Lemma nfib_disposed (γ : State) f : disposed (nfib γ f) = disposed f.
  Proof. unfold OptState.nfib; destruct (is_installed (life f)); reflexivity. Qed.

  (** A quiet extended state, normalised: the invariants hold, it is
      settled, and no fiber failed. *)
  Lemma final_norm (γ : State) :
    XP γ -> SLInv Σ γ -> xquiet K_eq_dec Σ xprog γ -> NoFailed Σ γ ->
    XP (norm γ) /\ SLInv Σ (norm γ) /\ settled Σ prog' (norm γ) /\ NoFailed Σ (norm γ).
  Proof.
    intros P SL Q NF.
    destruct (xquiet_settled K_eq_dec Σ C_eq_dec xprog xrank Rb Hrank Hbnd γ (xinv_xp γ P) Q) as [St _].
    split; [exact (xp_rf γ _ P (rf_norm Σ xprog γ))|].
    split; [exact (rf_sl γ _ SL (rf_norm Σ xprog γ))|]; split.
    - intros n fm H; unfold OptState.norm in H; cbn [Calculus.fibers with_fibers] in H.
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
      pose proof (St n f Hn) as Sf; unfold settled_fiber in *.
      rewrite nfib_life, nfib_disposed, (target_norm K_eq_dec Σ xprog γ n f Hn).
      destruct (life f) as [[z|]|P0 acc w|acc w|acc w z] eqn:Hl; try exact Sf.
      + destruct Sf as [Hd _]; split; [exact Hd|]; rewrite Hd.
        unfold OptState.nfib; rewrite Hl; cbn [is_installed Calculus.comp].
        pose proof (Q n (LBegin n) ltac:(cbn; auto)) as Hq.
        cbn [Optional.xstep] in Hq; rewrite Hn, Hl in Hq; cbn [Calculus.step] in Hq.
        rewrite fibers_recomp, Nat.eqb_refl in Hq; cbn [Calculus.life] in Hq; rewrite Hl in Hq.
        unfold Calculus.target in Hq; rewrite fibers_recomp, Nat.eqb_refl in Hq.
        cbn [Calculus.disposed Calculus.comp] in Hq; rewrite Hd in Hq.
        rewrite (resolve_ext Σ _ γ _ (fun k => visible_recomp Σ xprog γ n f k Hn)) in Hq.
        destruct (resolve Σ γ _); [discriminate Hq | reflexivity].
      + unfold Calculus.target in Sf; rewrite Hn in Sf.
        unfold OptState.nfib; rewrite Hl; cbn [is_installed]; exact Sf.
    - intros n fm e H; unfold OptState.norm in H; cbn [Calculus.fibers with_fibers] in H.
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
      rewrite nfib_life; exact (NF n f e Hn).
  Qed.

  (** Every fiber's presence is current. *)
  Definition Fresh (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> snd (fcomp f) = present γ (fst (fcomp f)).

  Lemma present_norm (γ : State) c : present (norm γ) c = present γ c.
  Proof.
    unfold Optional.present; apply filter_ext; intros k; unfold is_visible, OptState.norm.
    rewrite (visible_rf Σ γ _ k (rf_norm Σ xprog γ)); reflexivity.
  Qed.

  Lemma fresh_norm (γ : State) :
    XP γ -> xquiet K_eq_dec Σ xprog γ -> NoFailed Σ γ -> Fresh (norm γ).
  Proof.
    intros P Q NF n fm H.
    destruct (xquiet_settled K_eq_dec Σ C_eq_dec xprog xrank Rb Hrank Hbnd γ (xinv_xp γ P) Q) as [St Fr].
    rewrite present_norm.
    unfold OptState.norm in H; cbn [Calculus.fibers with_fibers] in H.
    destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
    destruct (settled_shape Σ prog' γ n f St NF Hn) as [_ [[Hl _]|(acc & w & Hl & _)]];
      unfold OptState.nfib; rewrite Hl; cbn [is_installed].
    - reflexivity.
    - pose proof (Fr n f acc w Hn Hl) as F; unfold Optional.fresh in F.
      destruct (list_eq_dec K_eq_dec (present γ (fst (fcomp f))) (snd (fcomp f))) as [E|];
        [symmetry; exact E | discriminate].
  Qed.

  (** ** Two final states, under one table *)
  Local Notation FinalSB γs := (FinalSB K_eq_dec Σ (TG γs) Kb bse').
  Local Notation CorrespB γs := (CorrespB K_eq_dec Σ (TG γs) rank' bse').

  Lemma finalSB_of γs (γ : State) :
    In γ γs -> XP γ -> SLInv Σ γ -> settled Σ prog' γ -> NoFailed Σ γ -> FinalSB γs γ.
  Proof.
    intros Hin P SL St NF.
    destruct (sinv_parts _ γ (pb_s _ _ _ _ _ _ (xp_p γ P))) as (W & _ & U).
    split; [|exact SL]; split; [exact (pinvB_conv _ _ γ (xp_p γ P) (inv2_TG γs γ Hin W U))|].
    split; [exact St | exact NF].
  Qed.

  (** *** Presence follows the correspondence at lower ranks *)
  Lemma vis_active R (γ : State) k :
    CInv0 K_eq_dec Σ (tblR R) Kb γ ->
    (is_visible Σ γ k = true <->
     exists m fm, fibers γ m = Some fm /\ is_active (life fm) = true /\ In k (provs Σ (prog' (fcomp fm)))).
  Proof.
    intros CI; pose proof (wf_of_tbl R γ (t_wf K_eq_dec Σ (tblR R) Kb γ (c0_t _ _ _ _ _ CI))) as W.
    unfold is_visible, visible; split.
    - destruct (binds γ k) as [b|] eqn:Hb; [|discriminate].
      destruct (fibers γ (owner b)) as [fo|] eqn:Ho; [|discriminate].
      destruct (is_active (life fo)) eqn:Ha; [|discriminate]; intros _.
      destruct (wf_bind K_eq_dec Σ prog' γ W k b Hb) as (fo' & Ho' & _ & Hk & _).
      rewrite Ho in Ho'; injection Ho' as <-.
      exists (owner b), fo; repeat split; auto; exact (kmem_In K_eq_dec k _ Hk).
    - intros (m & fm & Hm & Ha & Hk).
      destruct (active_binds K_eq_dec Σ (tblR R) Kb γ m fm k CI Hm Ha Hk) as (b & Hb & Ho).
      rewrite Hb, Ho, Hm, Ha; reflexivity.
  Qed.

  Lemma vis_transfer γs la lb (γa γb : State) r c k :
    Forall (XSpawnProv Σ xprog) γs ->
    FinalSB γs γa -> FinalSB γs γb -> CorrespB γs la lb γa γb r -> xrank c <= r -> In k (xopt c) ->
    is_visible Σ γa k = true -> is_visible Σ γb k = true.
  Proof.
    intros XS Fa Fb Cab Hr Hk Va.
    pose proof (pb_s _ _ _ _ _ _ (proj1 (proj1 Fa))) as SIa.
    pose proof (pb_s _ _ _ _ _ _ (proj1 (proj1 Fb))) as SIb.
    apply (vis_active _ γa k (s_c _ _ _ _ _ SIa)) in Va as (m & fm & Hm & Ham & Hp).
    assert (Hlt : rank' (fcomp fm) < r).
    { assert (HA : XAbove Σ xprog (fst (fcomp fm)) c) by (left; exists k; split; [exact Hp | right; exact Hk]).
      pose proof (Hrank _ _ HA); cbn; lia. }
    destruct (cn_total K_eq_dec Σ (TG γs) Kb la γa m fm SIa (proj2 Fa) Hm) as [y Hy].
    destruct (Cab y m fm Hy Hm Hlt) as (nb & fb & _ & Hb & Hc & Hact & _).
    apply (vis_active _ γb k (s_c _ _ _ _ _ SIb)); exists nb, fb; rewrite Hc, Hact; auto.
  Qed.

  Lemma present_corr γs la lb (γa γb : State) r c :
    Forall (XSpawnProv Σ xprog) γs ->
    FinalSB γs γa -> FinalSB γs γb -> CorrespB γs la lb γa γb r -> CorrespB γs lb la γb γa r ->
    xrank c <= r -> present γa c = present γb c.
  Proof.
    intros XS Fa Fb Cab Cba Hr; unfold Optional.present; apply filter_ext_in; intros k Hk.
    destruct (is_visible Σ γa k) eqn:Va, (is_visible Σ γb k) eqn:Vb; try reflexivity.
    - rewrite (vis_transfer γs la lb γa γb r c k XS Fa Fb Cab Hr Hk Va) in Vb; discriminate.
    - rewrite (vis_transfer γs lb la γb γa r c k XS Fb Fa Cba Hr Hk Vb) in Va; discriminate.
  Qed.

  (** Two fibers with the same base and current presence, below the
      correspondence, have the same component. *)
  Lemma fill γs la lb (γa γb : State) r :
    Forall (XSpawnProv Σ xprog) γs ->
    FinalSB γs γa -> FinalSB γs γb -> Fresh γa -> Fresh γb ->
    CorrespB γs la lb γa γb r -> CorrespB γs lb la γb γa r -> FillAt Σ rank' bse' γa γb r.
  Proof.
    intros XS Fa Fb Fra Frb Cab Cba na fa nb fb Ha Hb Hbse Hr.
    pose proof (Fra na fa Ha) as Ea; pose proof (Frb nb fb Hb) as Eb.
    destruct (fcomp fa) as [ca sa], (fcomp fb) as [cb sb]; unfold bse' in Hbse; cbn in *.
    injection Hbse as ->; subst sa sb.
    f_equal; symmetry; exact (present_corr γs la lb γa γb r ca XS Fa Fb Cab Cba Hr).
  Qed.

  (** ** Two final states with matching roots agree up to renaming *)
  Definition RootsMatchX (la lb : nat -> nat) (γa γb : State) : Prop :=
    forall n fa, fibers γa n = Some fa -> fparent fa = None ->
      exists nb fb, fibers γb nb = Some fb /\ fparent fb = None /\ lb nb = la n /\
                    fst (fcomp fb) = fst (fcomp fa).

  Lemma rm_bse la lb (γa γb : State) : RootsMatchX la lb γa γb -> RootsMatchB Σ bse' la lb γa γb.
  Proof.
    intros RM n fa Ha Pa; destruct (RM n fa Ha Pa) as (nb & fb & Hb & Pb & Hl & Ec).
    exists nb, fb; repeat split; try assumption; unfold bse'; rewrite Ec; reflexivity.
  Qed.

  Theorem final_agreeX l1 l2 (γ1 γ2 : State) :
    XP γ1 -> XP γ2 -> SLInv Σ γ1 -> SLInv Σ γ2 ->
    settled Σ prog' γ1 -> settled Σ prog' γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    Fresh γ1 -> Fresh γ2 -> RootInj Σ l1 γ1 -> RootInj Σ l2 γ2 ->
    RootsMatchX l1 l2 γ1 γ2 -> RootsMatchX l2 l1 γ2 γ1 ->
    AgreeL Σ l1 l2 γ1 γ2.
  Proof.
    intros P1 P2 SL1 SL2 St1 St2 NF1 NF2 Fr1 Fr2 RI1 RI2 RM12 RM21.
    set (γs := [γ1; γ2]).
    assert (XS : Forall (XSpawnProv Σ xprog) γs)
      by (constructor; [exact (xp_xs _ P1) | constructor; [exact (xp_xs _ P2) | constructor]]).
    assert (F1 : FinalSB γs γ1) by (apply finalSB_of; [left; reflexivity | assumption..]).
    assert (F2 : FinalSB γs γ2) by (apply finalSB_of; [right; left; reflexivity | assumption..]).
    apply (final_agreeB K_eq_dec Σ (TG γs) Kb rank' Rb (fun x y => above_TG γs x y XS) (fun x => Hbnd (fst x))
             (wb_all _ Hwb) (ti_all _ HTI) (HCom_T _) bse' Hbse_rank l1 l2 γ1 γ2 F1 F2 RI1 RI2 (rm_bse _ _ _ _ RM12) (rm_bse _ _ _ _ RM21)).
    intros r C12 C21; split.
    - exact (fill γs l1 l2 γ1 γ2 r XS F1 F2 Fr1 Fr2 C12 C21).
    - exact (fill γs l2 l1 γ2 γ1 r XS F2 F1 Fr2 Fr1 C21 C12).
  Qed.

  (** ** Confluence with spawn *)
  Lemma roots_matchX (γ0 γ1 γ2 : State) :
    XRootKeep γ0 γ1 -> XRootKeep γ0 γ2 -> settled Σ prog' γ1 -> NoFailed Σ γ1 ->
    RootsMatchX (fun n => n) (fun n => n) γ1 γ2.
  Proof.
    intros [A1 _] [A2 B2] St1 NF1 n fa Ha Hp.
    destruct (A1 n fa Ha Hp) as (f0 & H0 & P0 & C0 & D0).
    destruct (settled_shape Σ prog' γ1 n fa St1 NF1 Ha) as [Hd _].
    destruct (B2 n f0 H0 P0 ltac:(congruence)) as (fb & Hb & Pb & _).
    destruct (A2 n fb Hb Pb) as (f0' & H0' & _ & C0' & _).
    rewrite H0 in H0'; injection H0' as <-.
    exists n, fb; split; [exact Hb|]; split; [exact Pb | split; [reflexivity | congruence]].
  Qed.

  (** Two extended lifecycle runs from a common state, ending quiet with no
      failure, agree up to renaming once the stale presence of their
      Inactive fibers is normalised ([norm] changes nothing else: the
      bindings, parents, lives and base components stay as they are). *)
  Theorem xspawn_confluence (γ0 γ1 γ2 : State) :
    XP γ0 -> SLInv Σ γ0 ->
    XLRun K_eq_dec Σ xprog γ0 γ1 -> XLRun K_eq_dec Σ xprog γ0 γ2 ->
    xquiet K_eq_dec Σ xprog γ1 -> xquiet K_eq_dec Σ xprog γ2 ->
    NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    Agree Σ (norm γ1) (norm γ2).
  Proof.
    intros P0 S0 R1 R2 Q1 Q2 NF1 NF2.
    destruct (xlrun_inv γ0 γ1 P0 S0 R1) as (P1 & S1 & K1).
    destruct (xlrun_inv γ0 γ2 P0 S0 R2) as (P2 & S2 & K2).
    destruct (final_norm γ1 P1 S1 Q1 NF1) as (P1' & S1' & St1 & NF1').
    destruct (final_norm γ2 P2 S2 Q2 NF2) as (P2' & S2' & St2 & NF2').
    pose proof (fresh_norm γ1 P1 Q1 NF1) as Fr1; pose proof (fresh_norm γ2 P2 Q2 NF2) as Fr2.
    pose proof (xrk_trans _ _ _ K1 (xrk_rf γ1 _ (rf_norm Σ xprog γ1))) as K1'.
    pose proof (xrk_trans _ _ _ K2 (xrk_rf γ2 _ (rf_norm Σ xprog γ2))) as K2'.
    assert (RI : forall γ : State, RootInj Σ (fun n => n) γ) by (intros γ n n' f f' _ _ _ _ E; exact E).
    exact (final_agreeX _ _ (norm γ1) (norm γ2) P1' P2' S1' S2' St1 St2 NF1' NF2' Fr1 Fr2 (RI _) (RI _)
             (roots_matchX γ0 _ _ K1' K2' St1 NF1') (roots_matchX γ0 _ _ K2' K1' St2 NF2')).
  Qed.

  (** From the initial state. *)
  Corollary xspawn_confluence_init (γ1 γ2 : State) :
    XLRun K_eq_dec Σ xprog (@init K Σ CC) γ1 -> XLRun K_eq_dec Σ xprog (@init K Σ CC) γ2 ->
    xquiet K_eq_dec Σ xprog γ1 -> xquiet K_eq_dec Σ xprog γ2 ->
    NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    Agree Σ (norm γ1) (norm γ2).
  Proof.
    apply xspawn_confluence; [exact xp_init | split; cbn; intros; discriminate].
  Qed.
End OptSpawn.
