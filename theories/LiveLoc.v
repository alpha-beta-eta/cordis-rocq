(** * Liveness by closure (Live-loc)

    docs/properties/LOCALITY.md, Live-loc. Fix a set [U] of components (a boolean
    [ub]) closed under providers of its dependencies, under components
    providing one of its keys, and under spawning in both directions. The
    obligations ([Bounded], a rank) are asked of [U] only; components
    outside may be unbounded, unranked, and run for ever.

    1. Without fairness, the fibers of [U] take finitely many lifecycle
       steps in any execution of lifecycle steps ([finitely_many_U]).
       The measure is the termination measure of [Termination.v], taken
       on the projection of the state onto [U] ([ClosureProj.proj]) under
       the table cut down to [U] ([progU]). A step of a fiber of [U] is a
       step there ([sim_step]) and lowers it; a step outside changes the
       projection only in the values of bindings ([ExtV]), which the
       measure does not read. The C-loc proof needed more ([Foot(U) ⊆
       U]) because it compared values; counting steps does not. The
       bound on the rank of [U] ([Hbnd]) is needed although the
       conclusion does not mention it: [LiveLocBound.live_loc_needs_bound]
       is an infinite spawn chain inside [U] meeting every other
       hypothesis, with infinitely many steps of [U].

    2. Local deadlock freedom ([local_progress]), for any set [pb] closed
       upward (users of its keys, spawned components): [pb] is settled,
       or a lifecycle step of a fiber of [pb] applies. Fibers outside
       [pb] are never what it waits for. The closure is upward here,
       while 1 needs it downward: [U] can wait for an outside fiber that
       resolves a binding of [U], and that fiber's own progress is
       outside the reach of [U]'s obligations.

    3. Settlement ([eventually_settled]), for [U] closed both ways: under
       fairness toward [U] ([FairU]: while a fiber of [U] can step, some
       fiber of [U] eventually steps), [U] is settled at some point,
       however the rest of the system runs. [FairU] is stated on [U] as a
       group, and follows from weak fairness per action ([wfair_fairU],
       [eventually_settled_wf]): a lifecycle step of a fiber of [U],
       once possible, stays possible across outside steps
       ([out_persist]), which is where the upward closure is used.
       Once settled, [U] stays settled ([stays_settled]; with the above,
       [settles_for_good]); this needs only the closure of 1. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering Recovery Progress
  Termination Confluence StateInv Episode SpawnConf Dynamic ClosureProj.
From Cordis Require ReactSurv.
Import ListNotations.

(** ** Extension up to binding values *)
Section ExtV.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (p : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).

  Definition shape (o : option (Binding Σ)) : option (nat * nat) :=
    option_map (fun b => (pid b, owner b)) o.

  Record ExtV (γ γ' : State) : Prop := {
    v_next : next γ <= next γ';
    v_fib : forall m, fibers γ' m = fibers γ m;
    v_bind : forall k, shape (binds γ' k) = shape (binds γ k)
  }.

  Lemma extv_trans γ1 γ2 γ3 : ExtV γ1 γ2 -> ExtV γ2 γ3 -> ExtV γ1 γ3.
  Proof.
    intros [N1 F1 B1] [N2 F2 B2]; constructor; [lia | intros m; rewrite F2; apply F1 | intros k; rewrite B2; apply B1].
  Qed.

  Lemma ext_extv γ γ' : Ext Σ γ γ' -> ExtV γ γ'.
  Proof. intros X; constructor; [exact (x_next _ _ _ X) | exact (x_fib _ _ _ X) | intros k; rewrite (x_bind _ _ _ X); reflexivity]. Qed.

  Lemma shape_fwd (γ γ' : State) k b' :
    ExtV γ γ' -> binds γ' k = Some b' ->
    exists b, binds γ k = Some b /\ pid b = pid b' /\ owner b = owner b'.
  Proof.
    intros X H; pose proof (v_bind _ _ X k) as E; rewrite H in E.
    destruct (binds γ k) as [b|]; [|discriminate].
    injection E as E1 E2; exists b; auto.
  Qed.

  Lemma shape_bwd (γ γ' : State) k b :
    ExtV γ γ' -> binds γ k = Some b ->
    exists b', binds γ' k = Some b' /\ pid b' = pid b /\ owner b' = owner b.
  Proof.
    intros X H; pose proof (v_bind _ _ X k) as E; rewrite H in E.
    destruct (binds γ' k) as [b'|]; [|discriminate].
    injection E as E1 E2; exists b'; auto.
  Qed.

  Lemma wf_extv γ γ' : WF K_eq_dec Σ p γ -> ExtV γ γ' -> WF K_eq_dec Σ p γ'.
  Proof.
    intros W X; pose proof (v_fib _ _ X) as Ef; pose proof (v_next _ _ X) as Hn.
    constructor.
    - intros n f H; rewrite Ef in H; pose proof (wf_names _ _ _ _ W n f H); lia.
    - intros k b' H; destruct (shape_fwd γ γ' k b' X H) as (b & Hb & <- & _).
      pose proof (wf_pids _ _ _ _ W k b Hb); lia.
    - intros n f m H Hm; rewrite Ef in H; pose proof (wf_spawn_lt _ _ _ _ W n f m H Hm); lia.
    - intros m fm q H Hp; rewrite Ef in H; rewrite Ef; exact (wf_parent _ _ _ _ W m fm q H Hp).
    - intros m n fm fn Hmn Hm Hn'; rewrite Ef in Hm, Hn'; exact (wf_disjoint _ _ _ _ W m n fm fn Hmn Hm Hn').
    - intros n f k q H Hin; rewrite Ef in H.
      destruct (wf_view _ _ _ _ W n f k q H Hin) as (b & Hb & Hp & Ho).
      destruct (shape_bwd γ γ' k b X Hb) as (b' & Hb' & Ep & Eo).
      exists b'; split; [exact Hb'|]; split; congruence.
    - intros n f H; rewrite Ef in H; exact (wf_view_keys _ _ _ _ W n f H).
    - intros k b' H; destruct (shape_fwd γ γ' k b' X H) as (b & Hb & Ep & Eo).
      rewrite <- Ep, <- Eo, Ef; exact (wf_bind _ _ _ _ W k b Hb).
    - intros n f k q H Hin; rewrite Ef in H.
      destruct (wf_uprov _ _ _ _ W n f k q H Hin) as (b & Hb & Hp & Ho).
      destruct (shape_bwd γ γ' k b X Hb) as (b' & Hb' & Ep & Eo).
      exists b'; split; [exact Hb'|]; split; congruence.
    - intros n f H; rewrite Ef in H; exact (wf_uprov_unique _ _ _ _ W n f H).
  Qed.

  Lemma tinv_extv Kb γ γ' : TInv K_eq_dec Σ p Kb γ -> ExtV γ γ' -> TInv K_eq_dec Σ p Kb γ'.
  Proof.
    intros [W Pv I2 LB SO] X; pose proof (v_fib _ _ X) as Ef.
    constructor.
    - exact (wf_extv γ γ' W X).
    - destruct Pv as [PF TD]; constructor.
      + intros m f H; rewrite Ef in H; exact (ProvF_mono Σ p _ _ f (v_next _ _ X) (PF m f H)).
      + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2; rewrite Ef in H1, H2.
        exact (TD m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2).
    - destruct I2 as [PU SP]; constructor.
      + intros k1 k2 b1' b2' H1 H2 Hp.
        destruct (shape_fwd γ γ' k1 b1' X H1) as (b1 & Hb1 & E1 & _).
        destruct (shape_fwd γ γ' k2 b2' X H2) as (b2 & Hb2 & E2 & _).
        apply (PU k1 k2 b1 b2 Hb1 Hb2); congruence.
      + intros x f m fm Hx Hin Hm; rewrite Ef in Hx, Hm; exact (SP x f m fm Hx Hin Hm).
    - intros n f P acc w H; rewrite Ef in H; exact (LB n f P acc w H).
    - intros x f m fm Hx Hin Hm; rewrite Ef in Hx, Hm; exact (SO x f m fm Hx Hin Hm).
  Qed.

  Lemma visible_extv γ γ' k : ExtV γ γ' -> visible Σ γ' k = visible Σ γ k.
  Proof.
    intros X; unfold visible.
    pose proof (v_bind _ _ X k) as E.
    destruct (binds γ' k) as [b'|], (binds γ k) as [b|]; cbn in E; try discriminate; [|reflexivity].
    injection E as Ep Eo; rewrite Eo, (v_fib _ _ X), Ep; reflexivity.
  Qed.

  Lemma resolve_extv γ γ' ks : ExtV γ γ' -> resolve Σ γ' ks = resolve Σ γ ks.
  Proof.
    intros X; induction ks as [|k ks IH]; cbn; [reflexivity|].
    rewrite (visible_extv γ γ' k X), IH; reflexivity.
  Qed.

  Lemma target_extv γ γ' n : ExtV γ γ' -> target Σ p γ' n = target Σ p γ n.
  Proof.
    intros X; unfold target; rewrite (v_fib _ _ X).
    destruct (fibers γ n) as [f|]; [|reflexivity].
    destruct (Calculus.disposed Σ f); [reflexivity|]; apply resolve_extv; exact X.
  Qed.

  Lemma mu_extv Kb γ γ' n f : ExtV γ γ' -> mu K_eq_dec Σ p Kb γ' n f = mu K_eq_dec Σ p Kb γ n f.
  Proof.
    intros X.
    assert (Hc : forall l, Wt Σ γ' l = Wt Σ γ l).
    { intros l; apply Wt_ext; intros x _; unfold childflag; rewrite (v_fib _ _ X); reflexivity. }
    assert (Ht : target Σ p γ' n = target Σ p γ n) by exact (target_extv γ γ' n X).
    unfold mu, target_is, muU; rewrite Ht.
    destruct (life Σ f) as [[e|]|P acc w|acc w|acc w z]; rewrite ?Hc; reflexivity.
  Qed.

  Lemma Phi_extv Kb rank γ γ' r :
    WF K_eq_dec Σ p γ -> WF K_eq_dec Σ p γ' -> ExtV γ γ' ->
    Phi K_eq_dec Σ p Kb rank γ' r = Phi K_eq_dec Σ p Kb rank γ r.
  Proof.
    intros W W' X.
    rewrite (Phi_ext K_eq_dec Σ p Kb rank γ' r (next γ + next γ') W') by lia.
    rewrite (Phi_ext K_eq_dec Σ p Kb rank γ r (next γ + next γ') W) by lia.
    apply sumf_eq; intros m _; unfold contrib; rewrite (v_fib _ _ X).
    destruct (fibers γ m) as [f|]; [|reflexivity].
    rewrite (mu_extv Kb γ γ' m f X); reflexivity.
  Qed.
End ExtV.

(** ** A step outside [U] changes the projection only in binding values *)
Section FrameV.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C) (ub : C -> bool).
  Hypothesis Hkid : forall c c', Spawns Σ prog c c' -> ub c = ub c'.

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation acc_of := (acc_of Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation proj := (@ClosureProj.proj K Σ C ub).
  Local Notation NotU := (@ClosureProj.NotU K Σ C ub).
  Local Notation notu_of := (@ClosureProj.notu_of K Σ C ub).
  Local Notation notu_none := (@ClosureProj.notu_none K Σ C ub).

  Lemma ev_set_fiber γ n f fo :
    fibers γ n = Some fo -> ub (fcomp fo) = false -> fcomp f = fcomp fo ->
    ExtV Σ (proj γ) (proj (set_fiber Σ γ n f)).
  Proof. intros; apply ext_extv; eapply ext_set_fiber; eassumption. Qed.

  Lemma ev_set_life γ n f L :
    fibers γ n = Some f -> ub (fcomp f) = false -> ExtV Σ (proj γ) (proj (set_life Σ γ n f L)).
  Proof. intros; apply ext_extv; eapply ext_set_life; eassumption. Qed.

  Lemma ev_bump γ : ExtV Σ (proj γ) (proj (bump Σ γ)).
  Proof. apply ext_extv, ext_bump. Qed.

  Lemma ev_log_op γ t a : next γ <= t -> ExtV Σ (proj γ) (proj (log_op Σ γ t a)).
  Proof. intros; apply ext_extv; eapply ext_log_op; eassumption. Qed.

  Lemma ev_log_ini γ p s : next γ <= p -> ExtV Σ (proj γ) (proj (log_ini Σ γ p s)).
  Proof. intros; apply ext_extv; eapply ext_log_ini; eassumption. Qed.

  Lemma ev_bupd γ k o :
    (forall b, binds γ k = Some b -> NotU γ (owner b)) -> (forall b, o = Some b -> NotU γ (owner b)) ->
    ExtV Σ (proj γ) (proj (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k o))).
  Proof. intros; apply ext_extv; eapply ext_bupd; eassumption. Qed.

  Lemma ev_fupd γ m o :
    NotU γ m -> (forall g, o = Some g -> ub (fcomp g) = false) ->
    ExtV Σ (proj γ) (proj (with_fibers Σ γ (fupd Σ (fibers γ) m o))).
  Proof. intros; apply ext_extv; eapply ext_fupd; eassumption. Qed.

  (** A new value under the same pid and owner. *)
  Lemma ev_bupd_same γ k b s :
    binds γ k = Some b ->
    ExtV Σ (proj γ) (proj (with_binds Σ γ (bupd K_eq_dec Σ (binds γ) k
                                               (Some (mkBinding Σ (pid b) (owner b) s))))).
  Proof.
    intros Hb; constructor; cbn; [lia | reflexivity|].
    intros k'; unfold projB, bupd, keqb; cbn.
    destruct (K_eq_dec k' k) as [->|_]; [rewrite Hb; cbn|reflexivity].
    destruct (fibers γ (owner b)) as [fo|]; [destruct (ub (fcomp fo))|]; reflexivity.
  Qed.

  Lemma framev_load γ x fx P acc w :
    WF γ -> fibers γ x = Some fx -> ub (fcomp fx) = false -> Sub Σ P (cbody (fcomp fx)) ->
    ExtV Σ (proj γ) (proj (load_step K_eq_dec Σ prog γ x fx P acc w)).
  Proof.
    intros W Hx Hu Hsub.
    assert (Fail : forall γ1 L, (forall m, fibers γ1 m = fibers γ m) ->
              ExtV Σ (proj γ1) (proj (set_life Σ γ1 x fx L)))
      by (intros γ1 L E; apply ev_set_life; [rewrite E; exact Hx|exact Hu]).
    assert (Hxn : x <> next γ) by (pose proof (wf_names _ _ _ _ W x fx Hx); lia).
    unfold Calculus.load_step; cbv zeta.
    destruct P as [| |k a κ|k s P'|c P'];
      try (apply (Fail γ); reflexivity).
    - assert (Ha : OpAt Σ k a (cbody (fcomp fx))) by (eapply Sub_OpAt; [exact Hsub|apply at_here]).
      assert (Op : forall b p, binds γ k = Some b ->
        ExtV Σ (proj γ) (proj (match run a (next γ) (bst Σ b) with
              | Some (s', g, o) =>
                  set_life Σ (bump Σ (log_op Σ (with_binds Σ γ
                    (bupd K_eq_dec Σ (binds γ) k (Some (mkBinding Σ (pid b) (owner b) s'))))
                    (next γ) a)) x fx (Loading Σ (κ o) (UOp Σ k p (next γ) g :: acc) w)
              | None => set_life Σ (bump Σ γ) x fx (Unloading Σ acc w (Some EOp))
              end))).
      { intros b p Hb.
        destruct (run a (next γ) (bst Σ b)) as [[[s' g] o]|].
        + eapply extv_trans; [|apply Fail; reflexivity].
          eapply extv_trans; [|apply ev_bump].
          eapply extv_trans; [|apply ev_log_op; cbn; lia].
          apply ev_bupd_same; exact Hb.
        + eapply extv_trans; [|apply Fail; reflexivity]; apply ev_bump. }
      destruct (kmem K_eq_dec k (deps Σ (prog (fcomp fx)))).
      + destruct (lookup_view K_eq_dec k w) as [p|]; [|apply (Fail γ); reflexivity].
        destruct (binds γ k) as [b|] eqn:Hb; [|apply (Fail γ); reflexivity].
        destruct (Nat.eqb (pid b) p); [exact (Op b p eq_refl)|apply (Fail γ); reflexivity].
      + destruct (binds γ k) as [b|] eqn:Hb; [|apply (Fail γ); reflexivity].
        destruct (Nat.eqb (owner b) x); cbn beta iota; [|apply (Fail γ); reflexivity].
        rewrite Nat.eqb_refl; exact (Op b (pid b) eq_refl).
    - destruct (kmem K_eq_dec k (provs Σ (prog (fcomp fx)))); [|apply (Fail γ); reflexivity].
      destruct (binds γ k) as [b|] eqn:Hb; [apply (Fail γ); reflexivity|].
      eapply extv_trans; [|apply Fail; reflexivity].
      eapply extv_trans; [|apply ev_bump].
      eapply extv_trans; [|apply ev_log_ini; cbn; lia].
      apply ev_bupd; [intros b' Hb'; congruence | intros b' [= <-]; exact (notu_of γ x fx Hx Hu)].
    - destruct (conflict K_eq_dec Σ prog γ c); [apply (Fail γ); reflexivity|].
      assert (Hc : ub c = false).
      { rewrite <- (Hkid _ _ (or_introl (SpawnIn_Sub Σ c _ _ Hsub (spi_here Σ c P')))); exact Hu. }
      eapply extv_trans; [|apply ev_set_life; [|exact Hu]];
        [|cbn; unfold fupd; destruct (Nat.eqb_spec x (next γ)); [contradiction|exact Hx]].
      eapply extv_trans; [|apply ev_bump].
      apply ev_fupd; [exact (notu_none γ _ (fresh_none K_eq_dec Σ prog γ W)) | intros g [= <-]; exact Hc].
  Qed.

  Lemma framev_undo γ x fx u acc w z γ' :
    WF γ -> Prov Σ prog γ -> fibers γ x = Some fx -> ub (fcomp fx) = false ->
    In u (acc_of (life fx)) -> undo_step K_eq_dec Σ γ x fx u acc w z = Some γ' ->
    ExtV Σ (proj γ) (proj γ').
  Proof.
    intros W PV Hx Hu Hin H.
    assert (Fail : forall γ1, (forall m, fibers γ1 m = fibers γ m) ->
              ExtV Σ (proj γ1) (proj (set_life Σ γ1 x fx (Unloading Σ acc w z))))
      by (intros γ1 E; apply ev_set_life; [rewrite E; exact Hx|exact Hu]).
    unfold Calculus.undo_step in H; destruct u as [k p t g|k p|m].
    - destruct (proj2 (pv_fib _ _ _ PV x fx Hx) k p t g Hin) as (_ & _ & a & _ & _ & _ & Ha & _).
      destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|]; injection H as <-;
        try (apply (Fail γ); reflexivity).
      eapply extv_trans; [|apply Fail; reflexivity].
      apply ev_bupd_same; exact Hb.
    - destruct (relied Σ γ x p); [discriminate|].
      destruct (wf_uprov _ _ _ _ W x fx k p Hx Hin) as (b0 & Hb0 & Hp0 & Ho0).
      destruct (binds γ k) as [b|] eqn:Hb; [destruct (Nat.eqb (pid b) p)|]; injection H as <-;
        try (apply (Fail γ); reflexivity).
      eapply extv_trans; [|apply Fail; reflexivity]; apply ev_bupd; [|intros b' [=]].
      intros b' Hb'; rewrite Hb in Hb'; injection Hb' as <-.
      assert (owner b = x) as -> by congruence; exact (notu_of γ x fx Hx Hu).
    - destruct (fibers γ m); [discriminate|]; injection H as <-; apply (Fail γ); reflexivity.
  Qed.

  Lemma framev_step γ γ' ℓ x :
    WF γ -> Prov Σ prog γ -> Inv2 Σ prog γ ->
    actor ℓ = Some x -> NotU γ x ->
    step K_eq_dec Σ prog γ ℓ = Some γ' -> ExtV Σ (proj γ) (proj γ').
  Proof.
    intros W PV I2 Ha Hout H.
    destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [actor] in Ha; try discriminate;
      injection Ha as ->; cbn [Calculus.step] in H;
      destruct (fibers γ x) as [fx|] eqn:Hx; try discriminate;
      pose proof (Hout fx Hx) as Hu.
    - injection H as <-; exact (ev_set_fiber γ x (mkFiber Σ (fcomp fx) (parent fx) true (life fx)) fx Hx Hu eq_refl).
    - destruct (life fx) as [[z|]| | |]; try discriminate; injection H as <-; exact (ev_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [[z|]| | |]; try discriminate.
      destruct (target Σ prog γ x); [|discriminate]; injection H as <-; exact (ev_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [|P acc w| |] eqn:Hl; try discriminate.
      destruct (may_step K_eq_dec Σ prog γ x P w); [|discriminate]; injection H as <-.
      exact (framev_load γ x fx P acc w W Hx Hu (proj1 (pv_fib _ _ _ PV x fx Hx) P acc w Hl)).
    - destruct (life fx) as [|P acc w| |]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-; exact (ev_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [| |acc w|]; try discriminate.
      destruct (target_is K_eq_dec Σ prog γ x w); [discriminate|]; injection H as <-; exact (ev_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [| | |[|u acc] w z] eqn:Hl; try discriminate.
      destruct (held Σ γ x (u :: acc)); [discriminate|].
      exact (framev_undo γ x fx u acc w z γ' W PV Hx Hu ltac:(rewrite Hl; left; reflexivity) H).
    - destruct (life fx) as [| | |[|[| |m] acc] w z] eqn:Hl; try discriminate.
      destruct (fibers γ m) as [g|] eqn:Hg; [|discriminate].
      destruct (held Σ γ x (USpawn Σ m :: acc) || disposed g); [discriminate|]; injection H as <-.
      assert (Hgu : ub (fcomp g) = false).
      { rewrite <- (Hkid _ _ (i2_spawn _ _ _ I2 x fx m g Hx ltac:(rewrite Hl; left; reflexivity) Hg)); exact Hu. }
      exact (ev_set_fiber γ m (mkFiber Σ (fcomp g) (parent g) true (life g)) g Hg Hgu eq_refl).
    - destruct (life fx) as [| | |[|u acc] w z]; try discriminate; injection H as <-; exact (ev_set_life γ x fx _ Hx Hu).
    - destruct (life fx) as [z| | |]; try discriminate.
      destruct (disposed fx && negb (has_child Σ γ x)); [|discriminate]; injection H as <-.
      apply ev_fupd; [exact (notu_of γ x fx Hx Hu)|intros g [=]].
    - destruct (life fx) as [| |acc w|]; try discriminate.
      destruct (nth_error (reacts Σ (prog (fcomp fx))) i) as [c|] eqn:Hc; [|discriminate].
      destruct (disposed fx || conflict K_eq_dec Σ prog γ c); [discriminate|]; injection H as <-.
      assert (Hcu : ub c = false) by (rewrite <- (Hkid _ _ (or_intror (nth_error_In _ _ Hc))); exact Hu).
      assert (Hxn : x <> next γ) by (pose proof (wf_names _ _ _ _ W x fx Hx); lia).
      eapply extv_trans; [|apply ev_set_life; [|exact Hu]];
        [|cbn; unfold fupd; destruct (Nat.eqb_spec x (next γ)); [contradiction|exact Hx]].
      eapply extv_trans; [|apply ev_bump].
      apply ev_fupd; [exact (notu_none γ _ (fresh_none K_eq_dec Σ prog γ W)) | intros g [= <-]; exact Hcu].
    - destruct (disposed fx); [discriminate|].
      destruct (life fx) as [|P acc w|acc w|]; try discriminate; injection H as <-; exact (ev_set_life γ x fx _ Hx Hu).
  Qed.
End FrameV.

(** ** What a fiber's lifecycle guards read *)
Section Congr.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation step := (step K_eq_dec Σ prog).

  Lemma held_back (γ γ' : State) n acc :
    (forall k p, In (UProv Σ k p) acc -> relied Σ γ' n p = true -> relied Σ γ n p = true) ->
    held Σ γ n acc = false -> held Σ γ' n acc = false.
  Proof.
    intros HR H; destruct (held Σ γ' n acc) eqn:H'; [|reflexivity].
    unfold held in H'; apply existsb_exists in H' as (u & Hin & Hu).
    destruct u as [k p t g|k p|m]; try discriminate.
    rewrite <- H; symmetry; apply existsb_exists; exists (UProv Σ k p); split; [exact Hin|].
    exact (HR k p Hin Hu).
  Qed.

  (** A lifecycle step of [n] stays possible when [n]'s record, its
      target, the fibers relying on its provisions, and its children are
      unchanged, or changed only in the harmless direction. *)
  Lemma enabled_congr (γ γ' : State) n f ℓ :
    fibers γ n = Some f -> fibers γ' n = Some f -> In ℓ (lifecycle_labels n) ->
    target Σ prog γ' n = target Σ prog γ n ->
    (forall k p, In (UProv Σ k p) (acc_of Σ (life f)) -> relied Σ γ' n p = true -> relied Σ γ n p = true) ->
    (forall m, In (USpawn Σ m) (acc_of Σ (life f)) -> fibers γ m = None -> fibers γ' m = None) ->
    (forall m g, In (USpawn Σ m) (acc_of Σ (life f)) -> fibers γ m = Some g -> fibers γ' m = Some g) ->
    (is_installed Σ (life f) = false -> has_child Σ γ' n = false) ->
    step γ ℓ <> None -> step γ' ℓ <> None.
  Proof.
    intros Hn Hn' Hin Ht HR HS0 HS1 HC E.
    cbn in Hin; repeat destruct Hin as [<-|Hin]; try destruct Hin;
      cbn [Calculus.step] in E |- *; rewrite Hn in E; rewrite Hn';
      unfold may_step, target_is in *;
      destruct (life f) as [z|P acc w|acc w|acc w z] eqn:Hl; try exact E.
    - rewrite Ht; destruct z; [exact E|]; destruct (target Σ prog γ n); [discriminate|exact E].
    - destruct P; try discriminate; rewrite Ht; destruct (target Σ prog γ n) as [w'|];
        [destruct (view_eq_dec K_eq_dec w w')|]; first [discriminate | exact E].
    - rewrite Ht; destruct (target Σ prog γ n) as [w'|];
        [destruct (view_eq_dec K_eq_dec w w')|]; first [discriminate | exact E].
    - rewrite Ht; destruct (target Σ prog γ n) as [w'|];
        [destruct (view_eq_dec K_eq_dec w w')|]; first [discriminate | exact E].
    - destruct acc as [|u acc]; [exact E|].
      destruct (held Σ γ n (u :: acc)) eqn:Hh; [contradiction|].
      rewrite (held_back γ γ' n (u :: acc) (fun k p H => HR k p H) Hh).
      destruct u as [k p t g|k p|m]; cbn [undo_step] in E |- *.
      + destruct (binds Σ γ' k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|]; discriminate.
      + destruct (relied Σ γ' n p) eqn:Hr.
        * rewrite (HR k p (or_introl eq_refl) Hr) in E; exact E.
        * destruct (binds Σ γ' k) as [b|]; [destruct (Nat.eqb (pid Σ b) p)|]; discriminate.
      + destruct (fibers γ m) as [g|] eqn:Hm; [contradiction|].
        rewrite (HS0 m (or_introl eq_refl) Hm); discriminate.
    - destruct acc as [|[| |m] acc]; try exact E.
      destruct (fibers γ m) as [g|] eqn:Hm; [|contradiction].
      rewrite (HS1 m g (or_introl eq_refl) Hm).
      destruct (held Σ γ n (USpawn Σ m :: acc)) eqn:Hh; [contradiction|].
      rewrite (held_back γ γ' n (USpawn Σ m :: acc) (fun k p H => HR k p H) Hh); destruct (disposed Σ g); [exact E|discriminate].
    - destruct acc; [discriminate|exact E].
    - rewrite (HC eq_refl); destruct (disposed Σ f); [discriminate|exact E].
  Qed.
End Congr.

(** ** Layer 2: local progress *)
Section LocalProgress.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).

  (** [pb] is closed upward: whoever uses a key of [pb], or is spawned by
      it, is in [pb]. *)
  Variable pb : C -> bool.
  Hypothesis Pup : forall c c', pb c = true -> Above Σ prog c c' -> pb c' = true.
  Hypothesis Pacc : forall c, pb c = true -> Acc (fun c' c => Above Σ prog c c') c.

  Definition SettledOn (γ : State) : Prop :=
    forall n f, fibers γ n = Some f -> pb (fcomp f) = true -> settled_fiber Σ prog γ n f.

  Definition enabled_on (γ : State) : bool :=
    existsb (fun n => match fibers γ n with
                      | Some f => pb (fcomp f) &&
                                  existsb (fun ℓ => match step γ ℓ with Some _ => true | None => false end)
                                          (lifecycle_labels n)
                      | None => false
                      end) (names Σ γ).

  (** Live-loc, layer 2: [pb] is settled, or one of its own fibers can
      take a lifecycle step. Fibers outside [pb] can neither block it nor
      are needed to unblock it. *)
  Theorem local_progress (γ : State) :
    WF γ -> Inv2 Σ prog γ ->
    SettledOn γ \/
    exists n f ℓ γ', fibers γ n = Some f /\ pb (fcomp f) = true /\
                     In ℓ (lifecycle_labels n) /\ step γ ℓ = Some γ'.
  Proof.
    intros W I.
    destruct (enabled_on γ) eqn:E.
    - right; apply existsb_exists in E as (n & _ & E).
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate].
      apply andb_true_iff in E as [Hp E].
      apply existsb_exists in E as (ℓ & Hin & E).
      destruct (step γ ℓ) as [γ'|] eqn:Hs; [|discriminate].
      exists n, f, ℓ, γ'; auto.
    - left; intros n0 f0 Hn0 Hp0.
      apply (quiet_settled_on K_eq_dec Σ prog (fun c => pb c = true)
               (fun c c' H HA => Pup c c' H HA) Pacc γ W I); [|exact Hn0|exact Hp0].
      intros n f ℓ Hn Hp Hin.
      destruct (step γ ℓ) as [γ'|] eqn:Hs; [|reflexivity].
      exfalso; apply (proj2 (not_true_iff_false _) E), existsb_exists.
      exists n; split; [exact (in_names K_eq_dec Σ prog γ n f W Hn)|].
      rewrite Hn, Hp; cbn [andb].
      apply existsb_exists; exists ℓ; split; [exact Hin | rewrite Hs; reflexivity].
  Qed.
End LocalProgress.

(** ** Layer 1: finitely many steps of [U], without fairness *)
Section Layer1.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C) (ub : C -> bool).
  Hypothesis Hdep : forall c c' k, ub c = true -> In k (deps Σ (prog c)) -> In k (provs Σ (prog c')) -> ub c' = true.
  Hypothesis Hcop : forall c c' k, ub c = true -> In k (provs Σ (prog c)) -> In k (provs Σ (prog c')) -> ub c' = true.
  Hypothesis Hkid : forall c c', Spawns Σ prog c c' -> ub c = ub c'.

  Variable Kb : nat.
  Hypothesis HK : forall c, ub c = true -> Bounded Σ Kb (body Σ (prog c)).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', ub c = true -> ub c' = true -> Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, ub c = true -> rank c <= Rb.

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation proj := (@ClosureProj.proj K Σ C ub).
  Local Notation pU := (progU Σ prog ub).
  Local Notation rU := (rankU ub rank).

  (** The invariant: the usual ones, and the termination invariant of the
      projection under the cut-down table. *)
  Definition LInv (γ : State) : Prop :=
    WF γ /\ Prov Σ prog γ /\ Inv2 Σ prog γ /\ Decl K_eq_dec Σ prog γ /\ TInv K_eq_dec Σ pU Kb (proj γ).

  Lemma linv_init : LInv (@init K Σ C).
  Proof.
    split; [exact (wf_init K_eq_dec Σ prog)|]; split; [exact (prov_init Σ prog)|].
    split; [exact (inv2_init Σ prog)|]; split; [exact (decl_init K_eq_dec Σ prog)|].
    exact (tinv_extv K_eq_dec Σ pU Kb _ _ (tinv_init K_eq_dec Σ pU Kb) (ext_extv Σ _ _ (proj_init Σ ub))).
  Qed.

  Lemma linv_step (γ γ' : State) ℓ : LInv γ -> step γ ℓ = Some γ' -> LInv γ'.
  Proof.
    intros (W & PV & I2 & D & T) H.
    split; [exact (preservation K_eq_dec Σ prog γ γ' ℓ W H)|].
    split; [exact (prov_step K_eq_dec Σ prog γ γ' ℓ W PV H)|].
    split; [exact (inv2_step K_eq_dec Σ prog γ γ' ℓ W PV I2 H)|].
    split; [exact (decl_step K_eq_dec Σ prog γ γ' ℓ W D H)|].
    destruct (actor ℓ) as [x|] eqn:Ha.
    - destruct (step_actor K_eq_dec Σ prog γ γ' ℓ x Ha H) as [fx Hx].
      destruct (ub (fcomp fx)) eqn:Hu.
      + destruct (sim_step K_eq_dec Σ prog ub Hdep Hcop Hkid γ γ' ℓ x fx W PV I2 D Ha Hx Hu H)
          as (γ'' & H'' & E).
        exact (tinv_extv K_eq_dec Σ pU Kb _ _ (tinv_step K_eq_dec Σ pU Kb (HKU Σ prog ub Kb HK) _ _ ℓ T H'')
                 (ext_extv Σ _ _ (steq_ext Σ _ _ E))).
      + exact (tinv_extv K_eq_dec Σ pU Kb _ _ T
                 (framev_step K_eq_dec Σ prog ub Hkid γ γ' ℓ x W PV I2 Ha (notu_of Σ ub γ x fx Hx Hu) H)).
    - destruct ℓ as [c| | | | | | | | | | | |]; cbn in Ha; try discriminate.
      destruct (ub c) eqn:Hc.
      + destruct (sim_insert K_eq_dec Σ prog ub Hcop γ γ' c W Hc H) as (γ'' & H'' & E).
        exact (tinv_extv K_eq_dec Σ pU Kb _ _ (tinv_step K_eq_dec Σ pU Kb (HKU Σ prog ub Kb HK) _ _ _ T H'')
                 (ext_extv Σ _ _ (steq_ext Σ _ _ E))).
      + exact (tinv_extv K_eq_dec Σ pU Kb _ _ T (ext_extv Σ _ _ (frame_insert K_eq_dec Σ prog ub γ γ' c W Hc H))).
  Qed.

  (** The measure of [U]. *)
  Definition PhiU (γ : State) (r : nat) : nat := Phi K_eq_dec Σ pU Kb rU (proj γ) r.

  Lemma lifecycle_actor' n (ℓ : @Label C) : In ℓ (lifecycle_labels n) -> actor ℓ = Some n.
  Proof. cbn; intros H; repeat (destruct H as [<-|H]; [reflexivity|]); destruct H. Qed.

  Lemma lexR_ext R v1 v2 v : (forall r, v1 r = v2 r) -> lexR R v2 v -> lexR R v1 v.
  Proof. intros E (r & Hr & Heq & Hlt); exists r; split; [exact Hr|]; split; [intros i Hi; rewrite E; auto | rewrite E; exact Hlt]. Qed.

  Lemma phiU_drop (γ γ' : State) n fn ℓ :
    LInv γ -> In ℓ (lifecycle_labels n) -> fibers γ n = Some fn -> ub (fcomp fn) = true ->
    step γ ℓ = Some γ' -> lexR Rb (PhiU γ') (PhiU γ).
  Proof.
    intros L Hin Hn Hu H.
    pose proof (linv_step γ γ' ℓ L H) as L'.
    destruct L as (W & PV & I2 & D & T).
    destruct (sim_step K_eq_dec Σ prog ub Hdep Hcop Hkid γ γ' ℓ n fn W PV I2 D (lifecycle_actor' n ℓ Hin) Hn Hu H)
      as (γ'' & H'' & E).
    pose proof (tinv_step K_eq_dec Σ pU Kb (HKU Σ prog ub Kb HK) _ _ ℓ T H'') as T''.
    pose proof (phi_drop K_eq_dec Σ pU Kb (HKU Σ prog ub Kb HK) rU Rb (HrankU Σ prog ub Hkid rank Hrank)
                  (HbndU ub rank Rb Hbnd) (proj γ) γ'' n ℓ T Hin H'') as Hd.
    apply (lexR_ext Rb _ (Phi K_eq_dec Σ pU Kb rU γ'')); [|exact Hd].
    intros r; unfold PhiU.
    exact (Phi_extv K_eq_dec Σ pU Kb rU γ'' (proj γ') r (t_wf _ _ _ _ _ T'') (t_wf _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 L')))))
             (ext_extv Σ _ _ (steq_ext Σ _ _ E))).
  Qed.

  Lemma phiU_same (γ γ' : State) x fx ℓ :
    LInv γ -> actor ℓ = Some x -> fibers γ x = Some fx -> ub (fcomp fx) = false ->
    step γ ℓ = Some γ' -> forall r, PhiU γ' r = PhiU γ r.
  Proof.
    intros L Ha Hx Hu H r.
    pose proof (linv_step γ γ' ℓ L H) as L'.
    destruct L as (W & PV & I2 & D & T).
    exact (Phi_extv K_eq_dec Σ pU Kb rU (proj γ) (proj γ') r (t_wf _ _ _ _ _ T) (t_wf _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 L')))))
             (framev_step K_eq_dec Σ prog ub Hkid γ γ' ℓ x W PV I2 Ha (notu_of Σ ub γ x fx Hx Hu) H)).
  Qed.

  (** ** Executions of lifecycle steps, with stuttering *)
  Variable e : nat -> State.
  Variable l : nat -> option (@Label C).

  Definition LExec : Prop :=
    forall i, match l i with
              | Some ℓ => is_lifecycle ℓ /\ step (e i) ℓ = Some (e (S i))
              | None => e (S i) = e i
              end.

  (** Step [i] is taken by a fiber of [U]. *)
  Definition UStep (i : nat) : Prop :=
    exists ℓ n f, l i = Some ℓ /\ In ℓ (lifecycle_labels n) /\ fibers (e i) n = Some f /\ ub (fcomp f) = true.

  Hypothesis Hexec : LExec.
  Hypothesis Hinit : LInv (e 0).

  Lemma linv_exec i : LInv (e i).
  Proof.
    induction i as [|i IH]; [exact Hinit|].
    pose proof (Hexec i) as Hi; destruct (l i) as [ℓ|].
    - exact (linv_step _ _ ℓ IH (proj2 Hi)).
    - rewrite Hi; exact IH.
  Qed.

  Definition LeLex (v' v : nat -> nat) : Prop := lexR Rb v' v \/ forall r, v' r = v r.

  Lemma lexR_trans v1 v2 v3 : lexR Rb v1 v2 -> lexR Rb v2 v3 -> lexR Rb v1 v3.
  Proof.
    intros (r1 & H1 & E1 & L1) (r2 & H2 & E2 & L2).
    destruct (Nat.lt_trichotomy r1 r2) as [Hlt|[<-|Hgt]].
    - exists r1; split; [exact H1|]; split; [intros i Hi; rewrite E1, E2 by lia; reflexivity|].
      rewrite <- (E2 r1 Hlt); exact L1.
    - exists r1; split; [exact H1|]; split; [intros i Hi; rewrite E1, E2 by lia; reflexivity | lia].
    - exists r2; split; [exact H2|]; split; [intros i Hi; rewrite E1, E2 by lia; reflexivity|].
      rewrite (E1 r2 Hgt); exact L2.
  Qed.

  Lemma lelex_lexR v1 v2 v3 : LeLex v1 v2 -> lexR Rb v2 v3 -> lexR Rb v1 v3.
  Proof. intros [H|H] H2; [exact (lexR_trans _ _ _ H H2) | exact (lexR_ext Rb _ _ _ H H2)]. Qed.

  Lemma lexR_ext_r R v v1 v2 : lexR R v v1 -> (forall r, v1 r = v2 r) -> lexR R v v2.
  Proof. intros (r & Hr & Heq & Hlt) E; exists r; split; [exact Hr|]; split; [intros i Hi; rewrite <- E; auto | rewrite <- E; exact Hlt]. Qed.

  Lemma lelex_trans v1 v2 v3 : LeLex v1 v2 -> LeLex v2 v3 -> LeLex v1 v3.
  Proof.
    intros H12 [H23|H23]; [left; exact (lelex_lexR _ _ _ H12 H23)|].
    destruct H12 as [H12|H12]; [left; exact (lexR_ext_r Rb _ _ _ H12 H23) | right; intros r; rewrite H12; apply H23].
  Qed.

  Lemma lexR_lelex v1 v2 v3 : lexR Rb v1 v2 -> LeLex v2 v3 -> lexR Rb v1 v3.
  Proof. intros H [H'|H']; [exact (lexR_trans _ _ _ H H') | exact (lexR_ext_r Rb _ _ _ H H')]. Qed.

  Lemma exec_le i : LeLex (PhiU (e (S i))) (PhiU (e i)).
  Proof.
    pose proof (linv_exec i) as L; pose proof (Hexec i) as Hi; destruct (l i) as [ℓ|].
    - destruct Hi as [(n & Hin) H].
      pose proof (lifecycle_actor' n ℓ Hin) as Ha.
      destruct (step_actor K_eq_dec Σ prog _ _ ℓ n Ha H) as [fn Hn].
      destruct (ub (fcomp fn)) eqn:Hu.
      + left; exact (phiU_drop _ _ n fn ℓ L Hin Hn Hu H).
      + right; exact (phiU_same _ _ n fn ℓ L Ha Hn Hu H).
    - right; intros r; rewrite Hi; reflexivity.
  Qed.

  Lemma exec_drop i : UStep i -> lexR Rb (PhiU (e (S i))) (PhiU (e i)).
  Proof.
    intros (ℓ & n & f & Hl & Hin & Hn & Hu).
    pose proof (Hexec i) as Hi; rewrite Hl in Hi.
    exact (phiU_drop _ _ n f ℓ (linv_exec i) Hin Hn Hu (proj2 Hi)).
  Qed.

  Lemma exec_le_from i k : LeLex (PhiU (e (i + k))) (PhiU (e i)).
  Proof.
    induction k as [|k IH].
    - right; intros r; rewrite Nat.add_0_r; reflexivity.
    - rewrite Nat.add_succ_r; exact (lelex_trans _ _ _ (exec_le _) IH).
  Qed.

  (** Live-loc, layer 1: along any run of lifecycle steps, whatever the
      fibers outside [U] do, the fibers of [U] step only finitely often. *)
  Theorem finitely_many_U : ~ (forall i, exists j, i <= j /\ UStep j).
  Proof.
    intros Inf.
    assert (G : forall v, Acc (lexR Rb) v -> forall i, (forall r, PhiU (e i) r = v r) -> False).
    { intros v Hacc; induction Hacc as [v _ IH]; intros i E.
      destruct (Inf i) as (j & Hij & U).
      assert (Le := exec_le_from i (j - i)); replace (i + (j - i)) with j in Le by lia.
      exact (IH (PhiU (e (S j))) (lexR_ext_r Rb _ _ _ (lexR_lelex _ _ _ (exec_drop j U) Le) E) (S j) (fun _ => eq_refl)). }
    exact (G _ (lexR_wf Rb _) 0 (fun _ => eq_refl)).
  Qed.
  (** ** Layer 3: settlement under fairness toward [U] *)

  (** Here [U] is closed upward too: no component outside uses a key of
      [U]. Then the rest of the system shares nothing with [U] but the
      name supply, and may run forever. *)
  Hypothesis Hup : forall c c', ub c = true -> Above Σ prog c c' -> ub c' = true.

  Lemma accU c : ub c = true -> Acc (fun c' c => Above Σ prog c c') c.
  Proof.
    intros Hc; remember (Rb - rank c) as d eqn:Ed; revert c Hc Ed.
    induction d as [d IH] using (well_founded_ind Wf_nat.lt_wf); intros c Hc Ed.
    constructor; intros c' HA.
    pose proof (Hup c c' Hc HA) as Hc'.
    pose proof (Hrank c c' Hc Hc' HA); pose proof (Hbnd c' Hc').
    exact (IH (Rb - rank c') ltac:(lia) c' Hc' eq_refl).
  Qed.

  (** Fairness toward [U]: while a fiber of [U] can take a lifecycle step,
      the scheduler does not leave [U] waiting forever. *)
  Definition FairU : Prop :=
    forall i, (exists n f ℓ γ', fibers (e i) n = Some f /\ ub (fcomp f) = true /\
                                 In ℓ (lifecycle_labels n) /\ step (e i) ℓ = Some γ') ->
              exists j, i <= j /\ UStep j.

  (** Live-loc, layer 3: under fairness toward [U], [U] settles, whatever
      the rest of the system does. *)
  Theorem eventually_settled : FairU -> exists i, SettledOn Σ prog ub (e i).
  Proof.
    intros F.
    assert (G : forall v, Acc (lexR Rb) v -> forall i, (forall r, PhiU (e i) r = v r) ->
                exists i, SettledOn Σ prog ub (e i)).
    { intros v Hacc; induction Hacc as [v _ IH]; intros i E.
      destruct (linv_exec i) as (W & _ & I2 & _).
      destruct (local_progress K_eq_dec Σ prog ub Hup accU (e i) W I2) as [S|En]; [exists i; exact S|].
      destruct (F i En) as (j & Hij & U).
      assert (Le := exec_le_from i (j - i)); replace (i + (j - i)) with j in Le by lia.
      exact (IH (PhiU (e (S j))) (lexR_ext_r Rb _ _ _ (lexR_lelex _ _ _ (exec_drop j U) Le) E) (S j) (fun _ => eq_refl)). }
    exact (G _ (lexR_wf Rb _) 0 (fun _ => eq_refl)).
  Qed.

  (** ** From weak fairness per action to [FairU] *)

  (** A step outside [U] leaves every fiber of [U] in place, and every
      lifecycle step of it that was possible still possible. This needs
      [U] closed upward: otherwise an outside fiber may begin and come to
      rely on a provision of [U], holding up its unloading. *)
  Lemma out_persist (γ γ' : State) ℓ' x fx n f ℓ :
    LInv γ -> actor ℓ' = Some x -> fibers γ x = Some fx -> ub (fcomp fx) = false ->
    step γ ℓ' = Some γ' ->
    fibers γ n = Some f -> ub (fcomp f) = true -> In ℓ (lifecycle_labels n) -> step γ ℓ <> None ->
    fibers γ' n = Some f /\ step γ' ℓ <> None.
  Proof.
    intros L Ha Hx Hux H Hn Hu Hin E.
    pose proof (linv_step γ γ' ℓ' L H) as (W' & _ & I2' & _).
    destruct L as (W & PV & I2 & _).
    pose proof (framev_step K_eq_dec Σ prog ub Hkid γ γ' ℓ' x W PV I2 Ha (notu_of Σ ub γ x fx Hx Hux) H) as X.
    assert (UF : forall m g, ub (fcomp g) = true -> fibers γ m = Some g -> fibers γ' m = Some g).
    { intros m g Hg Hm.
      pose proof (proj_fib_u Σ ub γ m g Hm Hg) as P0.
      rewrite <- (v_fib _ _ _ X m) in P0.
      exact (proj1 (proj_fib_inv Σ ub γ' m g P0)). }
    assert (UB : forall m g, ub (fcomp g) = true -> fibers γ' m = Some g -> fibers γ m = Some g).
    { intros m g Hg Hm.
      pose proof (proj_fib_u Σ ub γ' m g Hm Hg) as P0.
      rewrite (v_fib _ _ _ X m) in P0.
      exact (proj1 (proj_fib_inv Σ ub γ m g P0)). }
    pose proof (UF n f Hu Hn) as Hn'.
    split; [exact Hn'|].
    apply (enabled_congr K_eq_dec Σ prog γ γ' n f ℓ Hn Hn' Hin); [| | | | |exact E].
    - rewrite <- (target_u K_eq_dec Σ prog ub Hdep γ' n f W' Hn' Hu),
              <- (target_u K_eq_dec Σ prog ub Hdep γ n f W Hn Hu).
      apply target_extv; exact X.
    - intros k p Hk Hr.
      unfold relied in Hr; apply existsb_exists in Hr as (m & _ & Hm).
      apply andb_true_iff in Hm as [Hmn Hres].
      unfold resolves in Hres.
      destruct (fibers γ' m) as [fm|] eqn:Hfm; [|discriminate].
      apply andb_true_iff in Hres as [Hinst Hex].
      pose proof Hex as Hex0.
      apply existsb_exists in Hex as ([k' p'] & Hin' & Hp'); cbn in Hp'.
      apply Nat.eqb_eq in Hp'; subst p'.
      destruct (wf_uprov _ _ _ _ W' n f k p Hn' Hk) as (b0 & Hb0 & Hpb0 & Hob0).
      destruct (wf_view _ _ _ _ W' m fm k' p Hfm Hin') as (b1 & Hb1 & Hpb1 & _).
      assert (Hkk : k' = k) by (apply (i2_pid _ _ _ I2' k' k b1 b0 Hb1 Hb0); congruence).
      subst k'.
      assert (Hkd : In k (deps Σ (prog (fcomp fm)))).
      { pose proof (wf_view_keys _ _ _ _ W' m fm Hfm Hinst) as Hk'.
        unfold fdeps in Hk'; rewrite <- Hk'; apply in_map_iff; exists (k, p); auto. }
      assert (Hkp : In k (provs Σ (prog (fcomp f)))).
      { destruct (wf_bind _ _ _ _ W' k b0 Hb0) as (fo & Ho & _ & Hko & _).
        rewrite Hob0, Hn' in Ho; injection Ho as <-.
        apply (kmem_In K_eq_dec); exact Hko. }
      pose proof (Hup _ _ Hu (or_introl (ex_intro _ k (conj Hkp Hkd)))) as Hum.
      pose proof (UB m fm Hum Hfm) as Hm0.
      unfold relied; apply existsb_exists; exists m; split.
      + exact (in_names K_eq_dec Σ prog γ m fm W Hm0).
      + rewrite Hmn; cbn [andb]; unfold resolves; rewrite Hm0, Hinst; exact Hex0.
    - intros m Hk Hm.
      destruct (fibers γ' m) as [fm|] eqn:Hfm; [|reflexivity].
      pose proof (i2_spawn _ _ _ I2' n f m fm Hn' Hk Hfm) as Sp.
      pose proof (Hkid _ _ Sp) as Hk'; rewrite Hu in Hk'.
      rewrite (UB m fm (eq_sym Hk') Hfm) in Hm; discriminate.
    - intros m g Hk Hm.
      pose proof (i2_spawn _ _ _ I2 n f m g Hn Hk Hm) as Sp.
      pose proof (Hkid _ _ Sp) as Hk'; rewrite Hu in Hk'.
      exact (UF m g (eq_sym Hk') Hm).
    - intros Hi; exact (has_child_inactive K_eq_dec Σ prog γ' n f W' Hn' Hi).
  Qed.

  (** Weak fairness per lifecycle action (TLA's WF): no action stays
      enabled forever without being taken. *)
  Definition WFair : Prop :=
    forall n ℓ i, In ℓ (lifecycle_labels n) ->
      exists j, i <= j /\ (step (e j) ℓ = None \/ l j = Some ℓ).

  Lemma chase d : forall i n f ℓ,
    In ℓ (lifecycle_labels n) -> fibers (e i) n = Some f -> ub (fcomp f) = true -> step (e i) ℓ <> None ->
    (exists k, i <= k /\ UStep k) \/ (fibers (e (i + d)) n = Some f /\ step (e (i + d)) ℓ <> None).
  Proof.
    induction d as [|d IH]; intros i n f ℓ Hin Hn Hu E.
    - right; rewrite Nat.add_0_r; auto.
    - destruct (IH i n f ℓ Hin Hn Hu E) as [L|(Hn' & E')]; [left; exact L|].
      rewrite Nat.add_succ_r.
      pose proof (Hexec (i + d)) as Hi; destruct (l (i + d)) as [ℓ'|] eqn:Hl.
      + destruct Hi as [(m & Hin') H].
        pose proof (lifecycle_actor' m ℓ' Hin') as Ha.
        destruct (step_actor K_eq_dec Σ prog _ _ ℓ' m Ha H) as [fm Hm].
        destruct (ub (fcomp fm)) eqn:Hum.
        * left; exists (i + d); split; [lia|]; exists ℓ', m, fm; auto.
        * right; exact (out_persist _ _ ℓ' m fm n f ℓ (linv_exec _) Ha Hm Hum H Hn' Hu Hin E').
      + right; rewrite Hi; auto.
  Qed.

  Lemma wfair_fairU : WFair -> FairU.
  Proof.
    intros WFr i (n & f & ℓ & γ' & Hn & Hu & Hin & Hs).
    destruct (WFr n ℓ i Hin) as (j & Hij & D).
    destruct (chase (j - i) i n f ℓ Hin Hn Hu ltac:(congruence)) as [L|(Hn' & E')]; [exact L|].
    replace (i + (j - i)) with j in Hn', E' by lia.
    destruct D as [D|D]; [contradiction|].
    exists j; split; [exact Hij|]; exists ℓ, n, f; auto.
  Qed.

  (** Live-loc, layer 3, under weak fairness per action. *)
  Corollary eventually_settled_wf : WFair -> exists i, SettledOn Σ prog ub (e i).
  Proof. intros F; exact (eventually_settled (wfair_fairU F)). Qed.
  (** ** Settled stays settled *)

  (** A settled fiber has no lifecycle step. *)
  Lemma settled_no_step (γ : State) n f ℓ :
    fibers γ n = Some f -> settled_fiber Σ prog γ n f -> In ℓ (lifecycle_labels n) -> step γ ℓ = None.
  Proof.
    intros Hn S Hin; unfold settled_fiber in S.
    cbn in Hin; repeat destruct Hin as [<-|Hin]; try destruct Hin;
      cbn [Calculus.step]; rewrite Hn;
      destruct (life Σ f) as [[z|]|P acc w|acc w|acc w z]; try contradiction; try reflexivity.
    - destruct S as [_ ->]; reflexivity.
    - unfold target_is; rewrite S; destruct (view_eq_dec K_eq_dec w w); [reflexivity|contradiction].
    - rewrite S; reflexivity.
    - destruct S as [-> _]; reflexivity.
  Qed.

  (** A step outside [U] keeps [U] settled: settledness reads only the
      fibers of [U] and their targets, which read only keys of [U]. *)
  Lemma out_settled (γ γ' : State) ℓ' x fx :
    LInv γ -> actor ℓ' = Some x -> fibers γ x = Some fx -> ub (fcomp fx) = false ->
    step γ ℓ' = Some γ' -> SettledOn Σ prog ub γ -> SettledOn Σ prog ub γ'.
  Proof.
    intros L Ha Hx Hux H S n f Hn' Hu.
    pose proof (linv_step γ γ' ℓ' L H) as (W' & _).
    destruct L as (W & PV & I2 & _).
    pose proof (framev_step K_eq_dec Σ prog ub Hkid γ γ' ℓ' x W PV I2 Ha (notu_of Σ ub γ x fx Hx Hux) H) as X.
    assert (Hn : fibers γ n = Some f).
    { pose proof (proj_fib_u Σ ub γ' n f Hn' Hu) as P0.
      rewrite (v_fib _ _ _ X n) in P0.
      exact (proj1 (proj_fib_inv Σ ub γ n f P0)). }
    assert (Ht : target Σ prog γ' n = target Σ prog γ n).
    { rewrite <- (target_u K_eq_dec Σ prog ub Hdep γ' n f W' Hn' Hu),
              <- (target_u K_eq_dec Σ prog ub Hdep γ n f W Hn Hu).
      apply target_extv; exact X. }
    pose proof (S n f Hn Hu) as Sn; unfold settled_fiber in Sn |- *.
    rewrite Ht; exact Sn.
  Qed.

  (** Live-loc, layer 3, second half: once settled, [U] stays settled.
      The executions here have no inputs, so this is "until the next
      input". *)
  Theorem stays_settled i : SettledOn Σ prog ub (e i) -> forall j, i <= j -> SettledOn Σ prog ub (e j).
  Proof.
    intros S j Hij; replace j with (i + (j - i)) by lia; generalize (j - i) as d; clear j Hij.
    induction d as [|d IH]; [rewrite Nat.add_0_r; exact S|].
    rewrite Nat.add_succ_r.
    pose proof (Hexec (i + d)) as Hi; destruct (l (i + d)) as [ℓ'|].
    - destruct Hi as [(m & Hin') H].
      pose proof (lifecycle_actor' m ℓ' Hin') as Ha.
      destruct (step_actor K_eq_dec Σ prog _ _ ℓ' m Ha H) as [fm Hm].
      destruct (ub (fcomp fm)) eqn:Hum.
      + rewrite (settled_no_step _ m fm ℓ' Hm (IH m fm Hm Hum) Hin') in H; discriminate.
      + exact (out_settled _ _ ℓ' m fm (linv_exec _) Ha Hm Hum H IH).
    - rewrite Hi; exact IH.
  Qed.

  (** Under weak fairness per action, [U] settles and stays settled. *)
  Corollary settles_for_good : WFair -> exists i, forall j, i <= j -> SettledOn Σ prog ub (e j).
  Proof.
    intros F; destruct (eventually_settled_wf F) as [i S].
    exists i; exact (stays_settled i S).
  Qed.
End Layer1.
