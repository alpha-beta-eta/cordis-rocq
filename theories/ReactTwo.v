(** * Reactions across two executions (docs/properties/REACT-CONFLUENCE.md, section 9)

    [ReactSurv] says, for one execution, which reactions survive. Here two
    executions take the same inputs in the same order: orchestration
    inputs ([RO]) and reactions ([RR x i], handler [i] delivered to the
    fiber whose canonical name is [x], roots named by insertion index),
    with lifecycle steps interleaved freely. Each reaction is delivered at
    a quiet state with no failed fiber ([QRun]).

    - [two_survive]: if both end quiet, the [t]-th reaction's child is
      there at the end of one exactly when it is there at the end of the
      other.
    - [two_agree]: if both end quiet with no failed fiber, the two final
      states agree up to renaming ([AgreeL], roots by insertion index).

    The proof is by induction on the number of reactions. At each delivery
    the two states agree (induction hypothesis), so the two cones of the
    target name the same roots ([deliv_corr]); by [ReactSurv] the child
    survives exactly when no later input disposes or restarts one of
    them ([qsurv]), and while it survives its parent keeps its canonical
    name ([cn_after]). That supplies [RxMatch], the premise
    [ReactConf.final_agreeR] asks for. *)

From Stdlib Require Import List PeanoNat Bool Lia Sorted.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic
  ReactConf ReactSurv.
Import ListNotations.

Section ReactTwo.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).

  (** ** Hypotheses (as in [ReactConf]) *)
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Local Notation OpUsed := (Recovery.OpUsed Σ prog).
  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    OpUsed a ->
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), (@Recovery.CoPair K Σ C prog) k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After ((@Recovery.CoPair K Σ C prog) k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), (@Recovery.CoPair K Σ C prog) k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  (** [TInvW] and [SInvW]: what is read here of [SInv], with no
      provision invariant. *)
  Definition SIw (γ : State) : Prop := TInvW K_eq_dec Σ prog γ /\ SInvW K_eq_dec Σ prog γ.
  Local Notation SInv := SIw (only parsing).
  Local Notation sinv_wf := (fun γ (SI : SIw γ) => sinvw_wf K_eq_dec Σ prog γ (proj2 SI)) (only parsing).
  Local Notation PInvR := (@PInvR K K_eq_dec Σ C prog) (only parsing).
  Local Notation pr_s := (@pr_s K K_eq_dec Σ C prog) (only parsing).
  Local Notation pr_e := (@pr_e K K_eq_dec Σ C prog) (only parsing).
  Local Notation pinv_stepR := (@pinv_stepR K K_eq_dec Σ C prog rank Hrank Hwb HUI HTI HRI HCom) (only parsing).
  Local Notation drun_invR := (@drun_invR K K_eq_dec Σ C prog rank Hrank Hwb HUI HTI HRI HCom) (only parsing).
  Local Notation final_agreeR := (@final_agreeR K K_eq_dec Σ C prog rank Hrank Hwb HTI HCom) (only parsing).
  Local Notation quiet_finalR := (@quiet_finalR K K_eq_dec Σ C prog rank Hrank) (only parsing).
  Local Notation react_survival := (fun δ γ1 n i SI => @ReactSurv.react_survival K K_eq_dec Σ C prog (Hwf Σ prog rank Rb Hrank Hbnd) δ γ1 n i (proj1 SI)) (only parsing).
  Local Notation Rx := (Rx K_eq_dec Σ prog).
  Local Notation RxMatch := (RxMatch K_eq_dec Σ prog).
  Local Notation FinalSR := (FinalSR K_eq_dec Σ prog).
  Local Notation eplR := (eplR K_eq_dec Σ prog).
  Local Notation Tr := (Tr K_eq_dec Σ prog).
  Local Notation Corr := (Corr K_eq_dec Σ prog).
  Local Notation rho := (rho K_eq_dec Σ).
  Local Notation SLInv := (SpawnConf.SLInv Σ).
  Local Notation CN := (SpawnConf.CN Σ).
  Local Notation spawns := (SpawnConf.spawns Σ).
  Local Notation Cone := (ReactSurv.Cone Σ prog).
  Local Notation Hit := (ReactSurv.Hit Σ prog).
  Local Notation Ledger := (Dynamic.Ledger Σ).
  Local Notation quiet := (quiet K_eq_dec Σ prog).
  Local Notation NoFailed := (NoFailed Σ).

  Local Ltac crush H :=
    cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
    repeat match type of H with context [match ?e with _ => _ end] => destruct e eqn:? end;
    try discriminate; injection H as <-.
  Local Ltac eqbs H :=
    repeat match type of H with context [Nat.eqb ?a ?b] =>
      let E := fresh "E" in destruct (Nat.eqb_spec a b) as [E|E] end.

  (** * One fiber across one step *)

  (** The ways a life changes in one step; [nx] is the name a step may
      draw; a push is by [L-Step x], a reaction spawn by [O-React x]. *)
  Inductive LTrans (nx : nat) (ℓ : @Label C) (x : nat) : Life -> Life -> Prop :=
  | lt_same l : LTrans nx ℓ x l l
  | lt_reset z : LTrans nx ℓ x (Inactive Σ (Some z)) (Inactive Σ None)
  | lt_begin P w : LTrans nx ℓ x (Inactive Σ None) (Loading Σ P [] w)
  | lt_push P P' acc w u : ℓ = LStep x -> (forall m, u = USpawn Σ m -> m = nx) ->
      LTrans nx ℓ x (Loading Σ P acc w) (Loading Σ P' (u :: acc) w)
  | lt_done acc w : LTrans nx ℓ x (Loading Σ PDone acc w) (Active Σ acc w)
  | lt_lfail P acc w z : LTrans nx ℓ x (Loading Σ P acc w) (Unloading Σ acc w z)
  | lt_react acc w i : ℓ = OReact x i -> LTrans nx ℓ x (Active Σ acc w) (Active Σ (USpawn Σ nx :: acc) w)
  | lt_leave acc w : LTrans nx ℓ x (Active Σ acc w) (Unloading Σ acc w None)
  | lt_pop u acc w z : LTrans nx ℓ x (Unloading Σ (u :: acc) w z) (Unloading Σ acc w z)
  | lt_unl w z : LTrans nx ℓ x (Unloading Σ [] w z) (Inactive Σ z).

  Lemma life_trans (γ γ' : State) ℓ x f' :
    step γ ℓ = Some γ' -> fibers γ' x = Some f' -> x <> next γ ->
    exists f, fibers γ x = Some f /\ LTrans (next γ) ℓ x (life f) (life f').
  Proof.
    intros H Hx Hne; destruct ℓ; crush H; cbn in Hx; unfold fupd in Hx; eqbs Hx;
      subst; try congruence;
      try (eexists; split; [eassumption | apply lt_same]; fail);
      try (injection Hx as <-; eexists; split; [eassumption|]; cbn;
           repeat match goal with E : life _ = _ |- _ => rewrite E; clear E end;
           first [ apply lt_same | apply lt_reset | apply lt_begin | apply lt_done | apply lt_lfail
                 | apply lt_leave | apply lt_pop | apply lt_unl
                 | (eapply lt_react; reflexivity)
                 | (apply lt_push; [reflexivity|]; intros ? E; first [discriminate | injection E as <-; reflexivity])]; fail).
  Qed.

  Lemma inilog_step (γ γ' : State) ℓ p : step γ ℓ = Some γ' -> p < next γ -> inilog γ' p = inilog γ p.
  Proof.
    intros H Hp; destruct ℓ; crush H; cbn; try reflexivity;
      destruct (Nat.eqb_spec p (next γ)); try lia; reflexivity.
  Qed.

  Lemma fresh_inactive (γ γ' : State) ℓ f' :
    step γ ℓ = Some γ' -> fibers γ (next γ) = None -> fibers γ' (next γ) = Some f' ->
    life f' = Inactive Σ None.
  Proof.
    intros H Hn Hx; destruct ℓ; crush H; cbn in Hx; unfold fupd in Hx; eqbs Hx;
      subst; try congruence; injection Hx as <-; reflexivity.
  Qed.

  Lemma react_next (γ γ' : State) n i : step γ (OReact n i) = Some γ' -> next γ' = Datatypes.S (next γ).
  Proof. intros H; crush H; reflexivity. Qed.

  Lemma step_next2 (γ γ' : State) ℓ : step γ ℓ = Some γ' -> next γ <= next γ'.
  Proof.
    intros H; destruct ℓ; cbn [Calculus.step] in H; unfold load_step, undo_step in H; cbv zeta in H;
      repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
      try discriminate; injection H as <-; cbn; lia.
  Qed.

  (** The views of present fibers name pids already drawn, whose initial
      states no step changes. *)
  Lemma rho_step (γ γ' : State) ℓ x f :
    WF γ -> step γ ℓ = Some γ' -> fibers γ x = Some f -> forall k, rho γ' (view_of Σ (life f)) k = rho γ (view_of Σ (life f)) k.
  Proof.
    intros W H Hx k; unfold Episode.rho.
    destruct (lookup_view K_eq_dec k _) as [p|] eqn:E; [|reflexivity].
    apply (inilog_step γ γ' ℓ p H).
    destruct (wf_view _ _ _ _ W x f k p Hx (lv_In K_eq_dec k _ p E)) as (b & Hb & <- & _).
    exact (wf_pids _ _ _ _ W k b Hb).
  Qed.

  (** * Delivered reactions sit on top of a completed startup trace

      [D] lists the children drawn by reactions so far. An Active
      accumulator is a stack of such children, newest first, over a part
      holding none of them whose length is that of the startup trace. *)
  Definition RLf (γ : State) (D : list nat) (f : Fiber) : Prop :=
    match life f with
    | Loading _ _ acc _ => forall m, In (USpawn Σ m) acc -> ~ In m D
    | Active _ acc w => exists pre acc0 evs, acc = pre ++ acc0 /\
        (forall u, In u pre -> exists m, u = USpawn Σ m /\ In m D) /\
        StronglySorted gt (spawns pre) /\
        (forall m, In (USpawn Σ m) acc0 -> ~ In m D) /\
        Tr (fcomp f) (rho γ w) evs PDone /\ length acc0 = length evs
    | _ => True
    end.

  Record RL (γ : State) (D : list nat) : Prop := {
    rl_sorted : StronglySorted lt D;
    rl_lt : forall m, In m D -> m < next γ;
    rl_f : forall x f, fibers γ x = Some f -> RLf γ D f
  }.

  Definition dnext (ℓ : @Label C) (γ : State) (D : list nat) : list nat :=
    match ℓ with OReact _ _ => D ++ [next γ] | _ => D end.

  Lemma rl_init : RL (@init K Σ C) [].
  Proof. split; [constructor | intros m [] | intros x f H; discriminate]. Qed.

  Lemma ss_snoc {A} (R : A -> A -> Prop) (D : list A) x :
    StronglySorted R D -> (forall m, In m D -> R m x) -> StronglySorted R (D ++ [x]).
  Proof.
    induction D as [|y D IH]; intros H Hx; cbn; [repeat constructor|].
    apply StronglySorted_inv in H as [H Hf]; constructor.
    - apply IH; auto; intros m Hm; apply Hx; right; exact Hm.
    - apply Forall_app; split; [exact Hf|]; constructor; [apply Hx; left; reflexivity | constructor].
  Qed.

  Lemma spawns_app (l1 l2 : list Undo) : spawns (l1 ++ l2) = spawns l1 ++ spawns l2.
  Proof. induction l1 as [|[] l1 IH]; cbn; try rewrite IH; reflexivity. Qed.

  Lemma rl_step (γ γ' : State) ℓ D :
    PInvR γ -> RL γ D -> step γ ℓ = Some γ' -> RL γ' (dnext ℓ γ D).
  Proof.
    intros P R H; pose proof (sinvw_wf K_eq_dec Σ prog γ (pr_s _ P)) as W.
    pose proof (step_next2 _ _ _ H) as Hn.
    (* names of [D'] beyond [D] are [next γ], drawn by a reaction *)
    assert (DD : forall m, In m (dnext ℓ γ D) -> In m D \/ (m = next γ /\ exists n i, ℓ = OReact n i)).
    { intros m Hm; destruct ℓ; cbn in Hm; auto.
      apply in_app_or in Hm as [Hm|[<-|[]]]; eauto 6. }
    assert (Old : forall x f m, fibers γ x = Some f -> In (USpawn Σ m) (acc_of (life f)) -> In m (dnext ℓ γ D) -> In m D).
    { intros x f m Hx Hin Hm; destruct (DD m Hm) as [Hm'|[-> _]]; [exact Hm'|].
      pose proof (wf_spawn_lt _ _ _ _ W x f _ Hx Hin); lia. }
    split.
    - destruct ℓ; cbn [dnext]; try exact (rl_sorted _ _ R).
      apply ss_snoc; [exact (rl_sorted _ _ R) | exact (rl_lt _ _ R)].
    - intros m Hm; destruct (DD m Hm) as [Hm'|[-> (n & i & ->)]].
      + pose proof (rl_lt _ _ R m Hm'); lia.
      + rewrite (react_next _ _ _ _ H); lia.
    - intros x f' Hx'.
      destruct (Nat.eq_dec x (next γ)) as [->|Hne].
      { unfold RLf; rewrite (fresh_inactive γ γ' ℓ f' H (fresh_none K_eq_dec Σ prog γ W) Hx'); exact I. }
      destruct (life_trans γ γ' ℓ x f' H Hx' Hne) as (f & Hx & LT).
      destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ' ℓ x f' H Hx' Hne) as (f0 & Hx0 & Ec & _).
      rewrite Hx in Hx0; injection Hx0 as <-.
      pose proof (rl_f _ _ R x f Hx) as RF; pose proof (rho_step γ γ' ℓ x f W H Hx) as Rho.
      assert (Sub : forall m, In m D -> In m (dnext ℓ γ D)) by (intros m Hm; destruct ℓ; cbn; auto using in_or_app).
      pose proof (fun m => Old x f m Hx) as Old'.
      pose proof (pr_e _ P x f Hx) as EP.
      unfold RLf in RF |- *; rewrite Ec.
      remember (life f) as l eqn:El; remember (life f') as l' eqn:El'.
      destruct LT as [l|z|P0 w|P0 P' acc w u Hs Hu|acc w|P0 acc w z|acc w i Hr|acc w|u acc w z|w z];
        cbn [acc_of view_of] in Old', Rho; try exact I.
      + destruct l as [z|P0 acc w|acc w|acc w z]; try exact I.
        * intros m Hin Hm; exact (RF m Hin (Old' m Hin Hm)).
        * destruct RF as (pre & acc0 & evs & -> & Hpre & Hso & H0 & T & Hl).
          exists pre, acc0, evs; repeat split; auto.
          -- intros u Hu; destruct (Hpre u Hu) as (m & E & Hm); exists m; auto.
          -- intros m Hin Hm; apply (H0 m Hin), (Old' m); [apply in_or_app; right; exact Hin | exact Hm].
          -- exact (tr_ext K_eq_dec Σ prog _ _ _ _ _ (fun k => eq_sym (Rho k)) T).
      + intros m [].
      + subst ℓ; cbn [dnext]; intros m [E|Hin] Hm.
        * pose proof (Hu m E) as ->; pose proof (rl_lt _ _ R _ Hm); lia.
        * exact (RF m Hin Hm).
      + cbn in EP; destruct EP as (evs & T & Co).
        exists [], acc, evs; repeat split; auto.
        * intros u [].
        * constructor.
        * intros m Hin Hm; exact (RF m Hin (Old' m Hin Hm)).
        * exact (tr_ext K_eq_dec Σ prog _ _ _ _ _ (fun k => eq_sym (Rho k)) T).
        * exact (corr_len K_eq_dec Σ prog _ _ _ _ _ Co).
      + subst ℓ; cbn [dnext].
        destruct RF as (pre & acc0 & evs & -> & Hpre & Hso & H0 & T & Hl).
        exists (USpawn Σ (next γ) :: pre), acc0, evs; repeat split; auto.
        * intros u [<-|Hu]; [exists (next γ); split; [reflexivity | apply in_or_app; right; left; reflexivity]|].
          destruct (Hpre u Hu) as (m & E & Hm); exists m; split; [exact E | apply in_or_app; left; exact Hm].
        * cbn [spawns SpawnConf.spawns]; constructor; [exact Hso|].
          apply Forall_forall; intros m Hm; apply in_spawns in Hm.
          destruct (Hpre _ Hm) as (m' & E & Hm'); injection E as <-.
          pose proof (rl_lt _ _ R m Hm'); unfold gt; lia.
        * intros m Hin Hm; apply (H0 m Hin), (Old' m); [apply in_or_app; right; exact Hin | exact Hm].
        * exact (tr_ext K_eq_dec Σ prog _ _ _ _ _ (fun k => eq_sym (Rho k)) T).
  Qed.

  (** * Executions with reactions as inputs

      [RR x i] delivers handler [i] to the fiber named [x], roots labelled
      by insertion index, at a quiet state with no failed fiber. [ms]
      lists the children the reactions drew, in order. *)
  Inductive RIn : Type := RO (x : @Input C) | RR (x : CName) (i : nat).

  Inductive QRun : State -> list nat -> list RIn -> State -> list nat -> list nat -> Prop :=
  | qr_nil γ rs : QRun γ rs [] γ rs []
  | qr_life γ rs ins ℓ γ1 γ2 rs2 ms :
      is_lifecycle ℓ -> step γ ℓ = Some γ1 -> QRun γ1 rs ins γ2 rs2 ms -> QRun γ rs ins γ2 rs2 ms
  | qr_orch γ rs x ins ℓ γ1 γ2 rs2 ms :
      olabel rs x = Some ℓ -> step γ ℓ = Some γ1 -> QRun γ1 (radd Σ rs γ x) ins γ2 rs2 ms ->
      QRun γ rs (RO x :: ins) γ2 rs2 ms
  | qr_react γ rs x i n ins γ1 γ2 rs2 ms :
      quiet γ -> NoFailed γ -> CN (pos rs) γ n x -> step γ (OReact n i) = Some γ1 ->
      QRun γ1 rs ins γ2 rs2 ms -> QRun γ rs (RR x i :: ins) γ2 rs2 (next γ :: ms).

  Fixpoint oins (ins : list RIn) : list (@Input C) :=
    match ins with [] => [] | RO x :: r => x :: oins r | RR _ _ :: r => oins r end.

  Fixpoint nreact (ins : list RIn) : nat :=
    match ins with [] => 0 | RO _ :: r => nreact r | RR _ _ :: r => Datatypes.S (nreact r) end.

  Lemma qrun_drunR (γ γ' : State) rs ins rs' ms :
    QRun γ rs ins γ' rs' ms -> DRunR K_eq_dec Σ prog γ rs (oins ins) γ' rs'.
  Proof.
    intros R; induction R; cbn.
    - apply drr_nil.
    - eapply drr_life; eassumption.
    - eapply drr_orch; eassumption.
    - eapply drr_react; eassumption.
  Qed.

  Lemma qrun_len (γ γ' : State) rs ins rs' ms : QRun γ rs ins γ' rs' ms -> length ms = nreact ins.
  Proof. intros R; induction R; cbn; congruence. Qed.

  Lemma qrun_app (γ δ γ' : State) rs rs1 rs' ins1 ins2 ms1 ms2 :
    QRun γ rs ins1 δ rs1 ms1 -> QRun δ rs1 ins2 γ' rs' ms2 -> QRun γ rs (ins1 ++ ins2) γ' rs' (ms1 ++ ms2).
  Proof.
    intros R1 R2; induction R1; cbn; auto.
    - eapply qr_life; eauto.
    - eapply qr_orch; eauto.
    - eapply qr_react; eauto.
  Qed.

  Lemma qrun_split (γ γ' : State) rs rs' ins1 ins2 ms :
    QRun γ rs (ins1 ++ ins2) γ' rs' ms ->
    exists δ rsd ms1 ms2, QRun γ rs ins1 δ rsd ms1 /\ QRun δ rsd ins2 γ' rs' ms2 /\ ms = ms1 ++ ms2.
  Proof.
    intros R; remember (ins1 ++ ins2) as ins eqn:E; revert ins1 E.
    induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 ms Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 ms Ho Hs R IH
                   |γ rs x i n ins γ1 γ2 rs2 ms Q NF Hc Hs R IH]; intros ins1 E.
    - destruct ins1; [|discriminate]; cbn in E; subst.
      exists γ, rs, [], []; repeat split; constructor.
    - destruct (IH ins1 E) as (δ & rsd & ms1 & ms2 & R1 & R2 & ->).
      exists δ, rsd, ms1, ms2; repeat split; auto; eapply qr_life; eauto.
    - destruct ins1 as [|y ins1].
      + cbn in E; subst; exists γ, rs, [], ms; repeat split; [constructor | eapply qr_orch; eauto].
      + injection E as Ey E; subst y; destruct (IH ins1 E) as (δ & rsd & ms1 & ms2 & R1 & R2 & ->).
        exists δ, rsd, ms1, ms2; repeat split; auto; eapply qr_orch; eauto.
    - destruct ins1 as [|y ins1].
      + cbn in E; subst; exists γ, rs, [], (next γ :: ms); repeat split; [constructor | eapply qr_react; eauto].
      + injection E as Ey E; subst y; destruct (IH ins1 E) as (δ & rsd & ms1 & ms2 & R1 & R2 & ->).
        exists δ, rsd, (next γ :: ms1), ms2; repeat split; auto; eapply qr_react; eauto.
  Qed.

  (** Splitting at a delivery. *)
  Lemma qrun_at (γ γ' : State) rs rs' ins1 x i ins2 ms :
    QRun γ rs (ins1 ++ RR x i :: ins2) γ' rs' ms ->
    exists δ rsd ms1 n γ1 ms2, QRun γ rs ins1 δ rsd ms1 /\ quiet δ /\ NoFailed δ /\
      CN (pos rsd) δ n x /\ step δ (OReact n i) = Some γ1 /\ QRun γ1 rsd ins2 γ' rs' ms2 /\
      ms = ms1 ++ next δ :: ms2.
  Proof.
    intros R; destruct (qrun_split _ _ _ _ _ _ _ R) as (δ0 & rs0 & ms1 & msr & R1 & R2 & ->).
    clear R; remember (RR x i :: ins2) as l eqn:E; revert ms1 R1 E.
    induction R2 as [γ0 rs0|γ0 rs0 ins ℓ γ1 γ2 rs2 ms Hl Hs R IH|γ0 rs0 y ins ℓ γ1 γ2 rs2 ms Ho Hs R IH
                    |γ0 rs0 y j n ins γ1 γ2 rs2 ms Q NF Hc Hs R IH]; intros ms1 R1 E; try discriminate.
    - assert (R1' : QRun γ rs ins1 γ1 rs0 ms1).
      { replace ins1 with (ins1 ++ []) by apply app_nil_r; replace ms1 with (ms1 ++ []) by apply app_nil_r.
        apply (qrun_app _ _ _ _ _ _ _ _ _ _ R1); eapply qr_life; [exact Hl | exact Hs | constructor]. }
      exact (IH ms1 R1' E).
    - injection E as -> -> ->.
      exists γ0, rs0, ms1, n, γ1, ms; repeat split; auto.
  Qed.

  (** Invariants along an execution from the initial state. *)
  Lemma qrun_inv (γ' : State) ins rs' ms :
    QRun (@init K Σ C) [] ins γ' rs' ms ->
    Ledger γ' rs' (oins ins) /\ PInvR γ' /\ SLInv γ' /\ RL γ' ms.
  Proof.
    intros R.
    assert (SL0 : SLInv (@init K Σ C)) by (split; intros; discriminate).
    destruct (drun_invR _ _ _ _ _ [] (qrun_drunR _ _ _ _ _ _ R) (ledger_init Σ) (pinvR_init K_eq_dec Σ prog) SL0)
      as (L & P & SL).
    split; [exact L|]; split; [exact P|]; split; [exact SL|].
    replace ms with ([] ++ ms) by reflexivity.
    assert (G : forall γ rs ins γ' rs' ms D, QRun γ rs ins γ' rs' ms -> PInvR γ -> RL γ D -> RL γ' (D ++ ms)).
    { clear R L P SL SL0 γ' ins rs' ms. intros γ rs ins γ' rs' ms D R; revert D.
      induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 ms Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 ms Ho Hs R IH
                     |γ rs x i n ins γ1 γ2 rs2 ms Q NF Hc Hs R IH]; intros D P RLg.
      - rewrite app_nil_r; exact RLg.
      - apply (IH D (pinv_stepR _ _ _ P Hs)).
        pose proof (rl_step _ _ _ D P RLg Hs) as H.
        destruct Hl as (n & Hin); cbn in Hin.
        repeat (destruct Hin as [<-|Hin]; [exact H|]); destruct Hin.
      - apply (IH D (pinv_stepR _ _ _ P Hs)).
        pose proof (rl_step _ _ _ D P RLg Hs) as H.
        destruct x as [c|j|j|j]; cbn in Ho; [injection Ho as <-; exact H|..];
          destruct (nth_error rs j); cbn in Ho; try discriminate; injection Ho as <-; exact H.
      - replace (D ++ next γ :: ms) with ((D ++ [next γ]) ++ ms) by (rewrite <- app_assoc; reflexivity).
        exact (IH _ (pinv_stepR _ _ _ P Hs) (rl_step _ _ _ D P RLg Hs)). }
    exact (G _ _ _ _ _ _ [] R (pinvR_init K_eq_dec Σ prog) rl_init).
  Qed.

  (** * The reactions an Active fiber carries are its delivered children *)

  Local Notation TSpawn := (@TSpawn K Σ C) (only parsing).
  Local Notation evsp := (SpawnConf.evsp Σ).
  Local Notation CompAt := (SpawnConf.CompAt Σ).

  Definition ischild (γ : State) (p m : nat) : bool :=
    match fibers γ m with
    | Some fm => match parent fm with Some q => Nat.eqb q p | None => false end
    | None => false
    end.

  Lemma evsp_app (rs : list C) evs : evsp (map TSpawn rs ++ evs) = rs ++ evsp evs.
  Proof. induction rs as [|c rs IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

  Lemma f2_app_l {A B} (R : A -> B -> Prop) l1 l2 l1' l2' :
    Forall2 R (l1 ++ l2) (l1' ++ l2') -> length l1 = length l1' -> Forall2 R l1 l1'.
  Proof.
    revert l1'; induction l1 as [|x l1 IH]; intros [|y l1'] H E; cbn in *; try discriminate; [constructor|].
    inversion H; subst; constructor; [assumption | apply (IH l1'); auto].
  Qed.

  Lemma sorted_gt_eq (l1 l2 : list nat) :
    StronglySorted gt l1 -> StronglySorted gt l2 -> (forall x, In x l1 <-> In x l2) -> l1 = l2.
  Proof.
    revert l2; induction l1 as [|x l1 IH]; intros [|y l2] S1 S2 E.
    - reflexivity.
    - exfalso; apply (proj2 (E y)); left; reflexivity.
    - exfalso; apply (proj1 (E x)); left; reflexivity.
    - apply StronglySorted_inv in S1 as [S1 F1]; apply StronglySorted_inv in S2 as [S2 F2].
      rewrite Forall_forall in F1, F2.
      assert (Exy : x = y).
      { destruct (proj1 (E x) (or_introl eq_refl)) as [->|Hx]; [reflexivity|].
        destruct (proj2 (E y) (or_introl eq_refl)) as [->|Hy]; [reflexivity|].
        pose proof (F1 y Hy); pose proof (F2 x Hx); unfold gt in *; lia. }
      subst y; f_equal; apply IH; auto; intros z; split; intros Hz.
      + destruct (proj1 (E z) (or_intror Hz)) as [<-|H]; [|exact H].
        pose proof (F1 x Hz); unfold gt in *; lia.
      + destruct (proj2 (E z) (or_intror Hz)) as [<-|H]; [|exact H].
        pose proof (F2 x Hz); unfold gt in *; lia.
  Qed.

  Lemma ss_rev_gt (D : list nat) : StronglySorted lt D -> StronglySorted gt (rev D).
  Proof.
    induction D as [|x D IH]; intros H; cbn; [constructor|].
    apply StronglySorted_inv in H as [H F]; rewrite Forall_forall in F.
    apply ss_snoc; [exact (IH H)|]; intros m Hm; apply in_rev in Hm; exact (F m Hm).
  Qed.

  Lemma ss_filter {A} (R : A -> A -> Prop) f (l : list A) : StronglySorted R l -> StronglySorted R (filter f l).
  Proof.
    induction l as [|x l IH]; intros H; cbn; [constructor|].
    apply StronglySorted_inv in H as [H F]; destruct (f x); [|exact (IH H)].
    constructor; [exact (IH H)|]; rewrite Forall_forall in F |- *; intros y Hy; apply filter_In in Hy as [Hy _]; auto.
  Qed.

  Lemma f2_present (γ : State) (l : list nat) (rs : list C) :
    Forall2 (CompAt γ) l rs -> (forall m, In m l -> exists fm, fibers γ m = Some fm) ->
    Forall2 (fun c m => exists fm, fibers γ m = Some fm /\ fcomp fm = c) rs l.
  Proof.
    intros H; induction H as [|m c l rs Hc H IH]; intros Pr; constructor.
    - destruct (Pr m (or_introl eq_refl)) as (fm & Hm); exists fm; split; [exact Hm | exact (Hc fm Hm)].
    - apply IH; intros m' Hm'; apply Pr; right; exact Hm'.
  Qed.

  Lemma rx_children (γ : State) D p rs :
    PInvR γ -> SLInv γ -> RL γ D -> Rx γ p rs ->
    Forall2 (fun c m => exists fm, fibers γ m = Some fm /\ fcomp fm = c) rs (filter (ischild γ p) (rev D)).
  Proof.
    intros P SL R (f & acc & w & evs & Hp & Hl & T & Co).
    pose proof (sinvw_wf K_eq_dec Σ prog γ (pr_s _ P)) as W.
    pose proof (rl_f _ _ R p f Hp) as RF; unfold RLf in RF; rewrite Hl in RF.
    destruct RF as (pre & acc0 & evs0 & -> & Hpre & Hso & H0 & T0 & Hlen).
    pose proof (tr_done_eq K_eq_dec Σ prog Hwb _ _ _ _ _ (fun _ _ => eq_refl) T0 T) as ->.
    pose proof (corr_len K_eq_dec Σ prog _ _ _ _ _ Co) as Lc; rewrite !length_app, length_map in Lc.
    assert (Lp : length (spawns pre) = length rs).
    { assert (length (spawns pre) = length pre).
      { clear -Hpre; induction pre as [|u pre IH]; [reflexivity|].
        destruct (Hpre u (or_introl eq_refl)) as (m & -> & _); cbn; f_equal; apply IH; intros; apply Hpre; right; auto. }
      lia. }
    pose proof (corr_f2 K_eq_dec Σ prog _ _ _ _ _ Co) as F2.
    rewrite spawns_app, evsp_app in F2; apply f2_app_l in F2; [|exact Lp].
    assert (Pres : forall m, In m (spawns pre) -> exists fm, fibers γ m = Some fm).
    { intros m Hm; apply in_spawns in Hm.
      assert (Hin : In m (spawns (acc_of (life f)))) by (rewrite Hl; apply in_spawns, in_or_app; left; exact Hm).
      destruct (sl_live _ _ SL p f m Hp Hin) as [(a & w' & z & E)|(fm & Hm' & _)]; [rewrite Hl in E; discriminate|].
      eauto. }
    (* the stack is the delivered children of [p], newest first *)
    assert (Eq : spawns pre = filter (ischild γ p) (rev D)).
    { apply sorted_gt_eq; [exact Hso | apply ss_filter, ss_rev_gt, (rl_sorted _ _ R)|].
      intros m; rewrite filter_In, <- in_rev; split.
      - intros Hm; apply in_spawns in Hm.
        destruct (Hpre _ Hm) as (m' & E & HD); injection E as <-; split; [exact HD|].
        assert (Hin : In m (spawns (acc_of (life f)))) by (rewrite Hl; apply in_spawns, in_or_app; left; exact Hm).
        destruct (sl_live _ _ SL p f m Hp Hin) as [(a & w' & z & E)|(fm & Hm' & _)]; [rewrite Hl in E; discriminate|].
        pose proof (tw_so K_eq_dec Σ prog γ (ReactConf.pr_t _ _ _ _ P)
                      p f m fm Hp ltac:(rewrite Hl; apply in_or_app; left; exact Hm) Hm') as Hpar.
        unfold ischild; rewrite Hm', Hpar; apply Nat.eqb_refl.
      - intros [HD Hc]; unfold ischild in Hc.
        destruct (fibers γ m) as [fm|] eqn:Hm; [|discriminate].
        destruct (parent fm) as [q|] eqn:Hq; [|discriminate]; apply Nat.eqb_eq in Hc; subst q.
        destruct (wf_parent _ _ _ _ W m fm p Hm Hq) as (fp & Hp' & _ & Hin).
        rewrite Hp in Hp'; injection Hp' as <-; rewrite Hl in Hin; cbn in Hin.
        apply in_app_or in Hin as [Hin|Hin]; [apply in_spawns; exact Hin|].
        exfalso; exact (H0 m Hin HD). }
    rewrite <- Eq; exact (f2_present γ _ _ F2 Pres).
  Qed.

  (** * Survival read off the inputs *)

  Definition RsExt (γ : State) (rs rs' : list nat) : Prop :=
    exists ext, rs' = rs ++ ext /\ forall y, In y ext -> next γ <= y.

  Lemma rsext_refl (γ : State) rs : RsExt γ rs rs.
  Proof. exists []; rewrite app_nil_r; split; [reflexivity | intros y []]. Qed.

  Lemma rsext_step (γ γ1 : State) rs x rs' :
    next γ <= next γ1 -> RsExt γ1 (radd Σ rs γ x) rs' -> RsExt γ rs rs'.
  Proof.
    intros Hn (ext & -> & He); destruct x as [c|j|j|j]; cbn [radd].
    - exists (next γ :: ext); rewrite <- app_assoc; split; [reflexivity|].
      intros y [<-|Hy]; [lia | pose proof (He y Hy); lia].
    - exists ext; split; [reflexivity | intros y Hy; pose proof (He y Hy); lia].
    - exists ext; split; [reflexivity | intros y Hy; pose proof (He y Hy); lia].
    - exists ext; split; [reflexivity | intros y Hy; pose proof (He y Hy); lia].
  Qed.

  Lemma rsext_weak (γ γ1 : State) rs rs' : next γ <= next γ1 -> RsExt γ1 rs rs' -> RsExt γ rs rs'.
  Proof. intros Hn (ext & -> & He); exists ext; split; [reflexivity | intros y Hy; pose proof (He y Hy); lia]. Qed.

  (** An execution as a list of labels. *)
  Lemma qrun_labels (γ γ' : State) rs ins rs' ms :
    QRun γ rs ins γ' rs' ms ->
    exists L, run_labels K_eq_dec Σ prog γ L = Some γ' /\ RsExt γ rs rs' /\
      (forall ℓ, In ℓ L -> is_lifecycle ℓ \/ (exists n i, ℓ = OReact n i) \/
         exists x rsx, In (RO x) ins /\ olabel rsx x = Some ℓ /\ RsExt γ rs rsx) /\
      (forall x, In (RO x) ins -> exists ℓ rsx, In ℓ L /\ olabel rsx x = Some ℓ /\ RsExt γ rs rsx).
  Proof.
    intros R; induction R as [γ rs|γ rs ins ℓ γ1 γ2 rs2 ms Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 ms Ho Hs R IH
                             |γ rs x i n ins γ1 γ2 rs2 ms Q NF Hc Hs R IH].
    - exists []; split; [reflexivity|]; split; [apply rsext_refl|]; split; [intros ℓ []|intros x []].
    - destruct IH as (L & HL & Ex & A & B); pose proof (step_next2 _ _ _ Hs) as Hn.
      exists (ℓ :: L); split; [cbn [run_labels]; rewrite Hs; exact HL|]; split; [exact (rsext_weak _ _ _ _ Hn Ex)|]; split.
      + intros ℓ' [<-|H]; [left; exact Hl|].
        destruct (A ℓ' H) as [H1|[H1|(x & rsx & Hx & Ho & E)]]; auto.
        right; right; exists x, rsx; repeat split; auto; exact (rsext_weak _ _ _ _ Hn E).
      + intros x Hx; destruct (B x Hx) as (ℓ' & rsx & Hin & Ho & E).
        exists ℓ', rsx; repeat split; [right; exact Hin | exact Ho | exact (rsext_weak _ _ _ _ Hn E)].
    - destruct IH as (L & HL & Ex & A & B); pose proof (step_next2 _ _ _ Hs) as Hn.
      exists (ℓ :: L); split; [cbn [run_labels]; rewrite Hs; exact HL|]; split; [exact (rsext_step _ _ _ _ _ Hn Ex)|]; split.
      + intros ℓ' [<-|H]; [right; right; exists x, rs; repeat split; [left; reflexivity | exact Ho | apply rsext_refl]|].
        destruct (A ℓ' H) as [H1|[H1|(y & rsx & Hy & Ho' & E)]]; auto.
        right; right; exists y, rsx; repeat split; [right; exact Hy | exact Ho' | exact (rsext_step _ _ _ _ _ Hn E)].
      + intros y [E|Hy].
        * injection E as <-; exists ℓ, rs; repeat split; [left; reflexivity | exact Ho | apply rsext_refl].
        * destruct (B y Hy) as (ℓ' & rsx & Hin & Ho' & E).
          exists ℓ', rsx; repeat split; [right; exact Hin | exact Ho' | exact (rsext_step _ _ _ _ _ Hn E)].
    - destruct IH as (L & HL & Ex & A & B); pose proof (step_next2 _ _ _ Hs) as Hn.
      exists (OReact n i :: L); split; [cbn [run_labels]; rewrite Hs; exact HL|]; split; [exact (rsext_weak _ _ _ _ Hn Ex)|]; split.
      + intros ℓ' [<-|H]; [right; left; eauto|].
        destruct (A ℓ' H) as [H1|[H1|(y & rsx & Hy & Ho & E)]]; auto.
        right; right; exists y, rsx; repeat split; [right; exact Hy | exact Ho | exact (rsext_weak _ _ _ _ Hn E)].
      + intros y [E|Hy]; [discriminate|].
        destruct (B y Hy) as (ℓ' & rsx & Hin & Ho & E).
        exists ℓ', rsx; repeat split; [right; exact Hin | exact Ho | exact (rsext_weak _ _ _ _ Hn E)].
  Qed.

  (** Roots of the cone, by insertion index. *)
  Definition RootCone (γ1 : State) (n : nat) (rs : list nat) (j : nat) : Prop :=
    exists y, nth_error rs j = Some y /\ Cone γ1 n y.

  (** Some later input disposes or restarts one of them. *)
  Definition HitIn (P : nat -> Prop) (ins : list RIn) : Prop :=
    exists j, P j /\ (In (RO (IDis j)) ins \/ In (RO (IRestart j)) ins).

  Lemma hit_iff (δ γ1 γ : State) n i rs done ins rs' ms :
    SInv δ -> Ledger δ rs done -> step δ (OReact n i) = Some γ1 ->
    (forall x, Cone γ1 n x -> exists f, fibers γ1 x = Some f) ->
    QRun γ1 rs ins γ rs' ms ->
    exists L, run_labels K_eq_dec Σ prog γ1 L = Some γ /\
      ((exists ℓ, In ℓ L /\ Hit δ γ1 n ℓ) <-> HitIn (RootCone γ1 n rs) ins).
  Proof.
    intros SI Lg HR Pr R.
    pose proof (react_next _ _ _ _ HR) as Hn1.
    pose proof (sinvw_wf K_eq_dec Σ prog _ (sinvw_step K_eq_dec Σ prog Hwb HUI HRI δ γ1 _ (proj2 SI) HR)) as W1.
    destruct (qrun_labels _ _ _ _ _ _ R) as (L & HL & _ & A & B).
    exists L; split; [exact HL|]; split.
    - intros (ℓ & Hin & Hh).
      destruct (A ℓ Hin) as [(z & Hz)|[(z & j & ->)|(x & rsx & Hx & Ho & (ext & -> & He))]].
      + exfalso; cbn in Hz; destruct Hh as [(y & _ & [->| ->])| ->];
          repeat (destruct Hz as [Hz|Hz]; [discriminate|]); destruct Hz.
      + exfalso; destruct Hh as [(y & _ & [E|E])|E]; discriminate.
      + assert (Old : forall j y, nth_error (rs ++ ext) j = Some y -> y < next γ1 -> nth_error rs j = Some y).
        { intros j y E Hy; destruct (Nat.lt_ge_cases j (length rs)) as [Hj|Hj].
          - rewrite nth_error_app1 in E; auto.
          - rewrite nth_error_app2 in E; auto; pose proof (He y (nth_error_In _ _ E)); lia. }
        destruct x as [c|j|j|j]; cbn in Ho;
          [injection Ho as <-; destruct Hh as [(y & _ & [E|E])|E]; discriminate | | |
           destruct (nth_error (rs ++ ext) j); cbn in Ho; [|discriminate]; injection Ho as <-;
           destruct Hh as [(y & _ & [E|E])|E]; discriminate];
          destruct (nth_error (rs ++ ext) j) as [y|] eqn:Ey; cbn in Ho; try discriminate; injection Ho as <-.
        * destruct Hh as [(y' & Hc & [E|E])|E]; try discriminate.
          -- injection E as <-; destruct (Pr y Hc) as (fy & Hy).
             pose proof (wf_names _ _ _ _ W1 y fy Hy) as Hlt.
             exists j; split; [exists y; split; [exact (Old j y Ey Hlt) | exact Hc] | left; exact Hx].
          -- exfalso; injection E as ->.
             destruct (Nat.lt_ge_cases j (length rs)) as [Hj|Hj].
             ++ rewrite nth_error_app1 in Ey; auto.
                pose proof (lg_lt _ _ _ _ Lg _ (nth_error_In _ _ Ey)); lia.
             ++ rewrite nth_error_app2 in Ey; auto; pose proof (He _ (nth_error_In _ _ Ey)); lia.
        * destruct Hh as [(y' & Hc & [E|E])|E]; try discriminate.
          injection E as <-; destruct (Pr y Hc) as (fy & Hy).
          pose proof (wf_names _ _ _ _ W1 y fy Hy) as Hlt.
          exists j; split; [exists y; split; [exact (Old j y Ey Hlt) | exact Hc] | right; exact Hx].
    - intros (j & (y & Ey & Hc) & [Hx|Hx]); destruct (B _ Hx) as (ℓ & rsx & Hin & Ho & (ext & -> & _));
        cbn in Ho; rewrite nth_error_app1 in Ho by (apply nth_error_Some; congruence); rewrite Ey in Ho;
        cbn in Ho; injection Ho as <-.
      all: eexists; split; [eassumption | left; exists y; auto].
  Qed.

  (** ** The state just after a reaction *)
  Lemma react_frame_w (δ γ1 : State) n i :
    WF δ -> step δ (OReact n i) = Some γ1 ->
    exists f acc w c, fibers δ n = Some f /\ life f = Active Σ acc w /\ disposed f = false /\
      n <> next δ /\ nth_error (reacts Σ (prog (fcomp f))) i = Some c /\
      fibers γ1 n = Some (mkFiber Σ (fcomp f) (parent f) (disposed f) (Active Σ (USpawn Σ (next δ) :: acc) w)) /\
      fibers γ1 (next δ) = Some (mkFiber Σ c (Some n) false (Inactive Σ None)) /\
      (forall y, y <> n -> y <> next δ -> fibers γ1 y = fibers δ y) /\
      (forall k, binds γ1 k = binds δ k).
  Proof.
    intros W H; destruct (react_shape K_eq_dec Σ prog δ γ1 n i H) as (f & acc & w & c & Hn & Hl & Hc & Hd & ->).
    pose proof (wf_names _ _ _ _ W n f Hn) as Hlt.
    exists f, acc, w, c; repeat split; auto; try lia; cbn; unfold fupd; rewrite ?Nat.eqb_refl.
    - reflexivity.
    - destruct (Nat.eqb_spec (next δ) n); [lia | reflexivity].
    - intros y H1 H2; destruct (Nat.eqb_spec y n); [lia|]; destruct (Nat.eqb_spec y (next δ)); [lia | reflexivity].
  Qed.

  Local Notation react_frame := (fun δ γ1 n i SI => react_frame_w δ γ1 n i (sinv_wf δ SI)) (only parsing).
  Local Notation TInvW := (Termination.TInvW K_eq_dec Σ prog).

  (** Delivered at a quiet state, a reaction is delivered upstream-settled. *)
  Lemma up_quiet (δ γ1 : State) n i :
    SInv δ -> quiet δ -> step δ (OReact n i) = Some γ1 ->
    forall x, Cone γ1 n x -> exists f acc w, fibers γ1 x = Some f /\ life f = Active Σ acc w /\
      Calculus.target Σ prog γ1 x = Some w.
  Proof.
    intros SI Q HR.
    pose proof (sinv_wf δ SI) as W.
    pose proof (proj1 SI) as T.
    pose proof (quiet_settled K_eq_dec Σ prog (Hwf Σ prog rank Rb Hrank Hbnd) δ W (tw_inv2 K_eq_dec Σ prog δ T) Q) as ST.
    destruct (react_frame δ γ1 n i SI HR) as (f & acc & w & c & Hn & Hl & Hd & Hne & _ & H1n & H1m & Fr & Bd).
    pose proof (fresh_none K_eq_dec Σ prog δ W) as Fresh.
    (* targets agree, except at the child *)
    assert (Vis : forall k, visible Σ γ1 k = visible Σ δ k).
    { intros k; unfold visible; rewrite Bd; destruct (binds δ k) as [b|]; [|reflexivity].
      destruct (Nat.eq_dec (owner b) n) as [->|H1]; [rewrite H1n, Hn, Hl; reflexivity|].
      destruct (Nat.eq_dec (owner b) (next δ)) as [->|H2]; [rewrite H1m, Fresh; reflexivity|].
      rewrite (Fr _ H1 H2); reflexivity. }
    assert (Tg : forall x, x <> next δ -> Calculus.target Σ prog γ1 x = Calculus.target Σ prog δ x).
    { intros x Hx; unfold Calculus.target.
      pose proof (ReactSurv.resolve_ext Σ γ1 δ) as RE.
      destruct (Nat.eq_dec x n) as [->|H1].
      - rewrite H1n, Hn; cbn; destruct (disposed f); [reflexivity|]; apply RE; intros k _; apply Vis.
      - rewrite (Fr x H1 Hx); destruct (fibers δ x) as [fx|]; [|reflexivity].
        destruct (disposed fx); [reflexivity|]; apply RE; intros k _; apply Vis. }
    (* members are installed in [δ] *)
    assert (Ins : forall x, Cone γ1 n x -> exists fx, fibers δ x = Some fx /\ is_installed Σ (life fx) = true).
    { intros x Hc; induction Hc as [|x f' q Hc IH H1 Hp|x f' k b Hc IH H1 Hk Hb].
      - exists f; rewrite Hl; auto.
      - destruct IH as (fx & Hx & _).
        assert (Hxn : x <> next δ) by (pose proof (wf_names _ _ _ _ W x fx Hx); lia).
        assert (Ep : parent fx = Some q).
        { destruct (Nat.eq_dec x n) as [->|H2].
          - rewrite H1n in H1; injection H1 as <-; rewrite Hn in Hx; injection Hx as <-; exact Hp.
          - rewrite (Fr x H2 Hxn), Hx in H1; injection H1 as <-; exact Hp. }
        destruct (wf_parent _ _ _ _ W x fx q Hx Ep) as (fq & Hq & Hi & _); eauto.
      - rewrite Bd in Hb; destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Ho & Hi & _); eauto. }
    intros x Hc; destruct (Ins x Hc) as (fx & Hx & Hi).
    assert (Hxn : x <> next δ) by (pose proof (wf_names _ _ _ _ W x fx Hx); lia).
    pose proof (ST x fx Hx) as S1; unfold settled_fiber in S1.
    destruct (life fx) as [z|P acc' w'|acc' w'|acc' w' z] eqn:Lx; try discriminate; try contradiction.
    rewrite (Tg x Hxn).
    destruct (Nat.eq_dec x n) as [->|H2].
    - rewrite Hn in Hx; injection Hx as <-; rewrite Hl in Lx; injection Lx as <- <-.
      eexists; exists (USpawn Σ (next δ) :: acc), w; split; [exact H1n | split; [reflexivity | exact S1]].
    - exists fx, acc', w'; rewrite (Fr x H2 Hxn); auto.
  Qed.

  (** Reactions fired one after another from a quiet state (an emit, say)
      keep every installed fiber Active under its target ([AU]), so each
      of them is delivered upstream-settled ([up_au]), not only the
      first. *)
  Definition AU (δ : State) : Prop :=
    forall x fx, fibers δ x = Some fx -> is_installed Σ (life fx) = true ->
      exists acc w, life fx = Active Σ acc w /\ Calculus.target Σ prog δ x = Some w.

  (** Needs only well-foundedness of [Above], not the section's rank. *)
  Lemma au_quiet (HwfA : well_founded (fun c' c : C => Above Σ prog c c')) (δ : State) :
    TInvW δ -> quiet δ -> AU δ.
  Proof.
    intros T Q x fx Hx Hi.
    pose proof (tw_wf K_eq_dec Σ prog δ T) as W.
    pose proof (quiet_settled K_eq_dec Σ prog HwfA δ W (tw_inv2 K_eq_dec Σ prog δ T) Q) as ST.
    pose proof (ST x fx Hx) as S1; unfold settled_fiber in S1.
    destruct (life fx) as [z|P acc' w'|acc' w'|acc' w' z]; try discriminate; try contradiction.
    eauto.
  Qed.

  Lemma au_react (δ γ1 : State) n i : WF δ -> AU δ -> step δ (OReact n i) = Some γ1 -> AU γ1.
  Proof.
    intros W A HR.
    destruct (react_frame_w δ γ1 n i W HR) as (f & acc & w & c & Hn & Hl & Hd & Hne & _ & H1n & H1m & Fr & Bd).
    pose proof (fresh_none K_eq_dec Σ prog δ W) as Fresh.
    assert (Vis : forall k, visible Σ γ1 k = visible Σ δ k).
    { intros k; unfold visible; rewrite Bd; destruct (binds δ k) as [b|]; [|reflexivity].
      destruct (Nat.eq_dec (owner b) n) as [->|H1]; [rewrite H1n, Hn, Hl; reflexivity|].
      destruct (Nat.eq_dec (owner b) (next δ)) as [->|H2]; [rewrite H1m, Fresh; reflexivity|].
      rewrite (Fr _ H1 H2); reflexivity. }
    assert (Tg : forall x, x <> next δ -> Calculus.target Σ prog γ1 x = Calculus.target Σ prog δ x).
    { intros x Hx; unfold Calculus.target.
      pose proof (ReactSurv.resolve_ext Σ γ1 δ) as RE.
      destruct (Nat.eq_dec x n) as [->|H1].
      - rewrite H1n, Hn; cbn; destruct (disposed f); [reflexivity|]; apply RE; intros k _; apply Vis.
      - rewrite (Fr x H1 Hx); destruct (fibers δ x) as [fx|]; [|reflexivity].
        destruct (disposed fx); [reflexivity|]; apply RE; intros k _; apply Vis. }
    intros x fx Hx Hi.
    destruct (Nat.eq_dec x (next δ)) as [->|Hxm].
    { rewrite H1m in Hx; injection Hx as <-; discriminate. }
    rewrite (Tg x Hxm).
    destruct (Nat.eq_dec x n) as [->|H2].
    - rewrite H1n in Hx; injection Hx as <-.
      destruct (A n f Hn) as (acc0 & w0 & Hl0 & Ht); [rewrite Hl; reflexivity|].
      rewrite Hl in Hl0; injection Hl0 as <- <-.
      exists (USpawn Σ (next δ) :: acc), w; split; [reflexivity | exact Ht].
    - rewrite (Fr x H2 Hxm) in Hx; exact (A x fx Hx Hi).
  Qed.

  Lemma up_au (δ γ1 : State) n i :
    WF δ -> AU δ -> step δ (OReact n i) = Some γ1 ->
    forall x, Cone γ1 n x -> exists f acc w, fibers γ1 x = Some f /\ life f = Active Σ acc w /\
      Calculus.target Σ prog γ1 x = Some w.
  Proof.
    intros W A HR.
    pose proof (au_react δ γ1 n i W A HR) as A1.
    pose proof (preservation K_eq_dec Σ prog δ γ1 _ W HR) as W1.
    destruct (react_frame_w δ γ1 n i W HR) as (f & acc & w & c & Hn & Hl & _ & _ & _ & H1n & _).
    assert (Ins : forall x, Cone γ1 n x -> exists fx, fibers γ1 x = Some fx /\ is_installed Σ (life fx) = true).
    { intros x Hc; induction Hc as [|x f' q Hc IH H1 Hp|x f' k b Hc IH H1 Hk Hb].
      - eexists; split; [exact H1n | reflexivity].
      - destruct IH as (fx & Hx & _); rewrite Hx in H1; injection H1 as <-.
        destruct (wf_parent _ _ _ _ W1 x fx q Hx Hp) as (fq & Hq & Hi & _); eauto.
      - destruct (wf_bind _ _ _ _ W1 k b Hb) as (fo & Ho & Hi & _); eauto. }
    intros x Hc; destruct (Ins x Hc) as (fx & Hx & Hi).
    destruct (A1 x fx Hx Hi) as (acc' & w' & Hl' & Ht).
    exists fx, acc', w'; split; [exact Hx | split; [exact Hl' | exact Ht]].
  Qed.

  (** A reaction delivered at a quiet state survives to a quiet end exactly
      when no later input disposes or restarts a root of its cone. *)
  Lemma qsurv (δ γ1 γ : State) n i rs done ins rs' ms :
    SInv δ -> Ledger δ rs done -> quiet δ -> step δ (OReact n i) = Some γ1 ->
    QRun γ1 rs ins γ rs' ms -> quiet γ ->
    (exists fm, fibers γ (next δ) = Some fm) <-> ~ HitIn (RootCone γ1 n rs) ins.
  Proof.
    intros SI Lg Q HR R Qe.
    pose proof (up_quiet δ γ1 n i SI Q HR) as Up.
    assert (Pr : forall x, Cone γ1 n x -> exists f, fibers γ1 x = Some f)
      by (intros x Hc; destruct (Up x Hc) as (f & _ & _ & Hf & _); eauto).
    destruct (hit_iff δ γ1 γ n i rs done ins rs' ms SI Lg HR Pr R) as (L & HL & E).
    rewrite (react_survival δ γ1 n i SI HR Up γ L HL Qe), <- E.
    split; [intros N (ℓ & Hin & Hh); exact (N ℓ Hin Hh) | intros N ℓ Hin Hh; exact (N (ex_intro _ ℓ (conj Hin Hh)))].
  Qed.

  (** ** Canonical names last while the cone does *)
  Lemma pos_app (rs ext : list nat) y : In y rs -> pos (rs ++ ext) y = pos rs y.
  Proof.
    induction rs as [|z rs IH]; intros H; [destruct H|]; cbn.
    destruct (Nat.eqb_spec y z); [reflexivity|]; destruct H as [->|H]; [congruence | f_equal; exact (IH H)].
  Qed.

  Lemma spawnat_grow (pre acc : list Undo) m j : SpawnAt Σ acc m j -> SpawnAt Σ (pre ++ acc) m j.
  Proof.
    unfold SpawnAt; intros H; rewrite spawns_app, rev_app_distr.
    rewrite nth_error_app1; [exact H | apply nth_error_Some; congruence].
  Qed.

  Lemma cn_keep rs rs' (γ γ' : State) (P : nat -> Prop) n x :
    CN (pos rs) γ n x -> P n ->
    (forall y f q, P y -> fibers γ y = Some f -> parent f = Some q -> P q) ->
    (forall y f, P y -> fibers γ y = Some f -> exists f' pre, fibers γ' y = Some f' /\
       parent f' = parent f /\ acc_of (life f') = pre ++ acc_of (life f)) ->
    (forall y f, P y -> fibers γ y = Some f -> parent f = None -> In y rs) ->
    (forall y, In y rs -> pos rs' y = pos rs y) ->
    CN (pos rs') γ' n x.
  Proof.
    intros H; induction H as [n f Hn Hp|n f p fp x j Hn Hp Hfp Hx IH Hj]; intros Pn Cl St Rt Ps.
    - destruct (St n f Pn Hn) as (f' & pre & Hn' & Hp' & _).
      rewrite <- (Ps n (Rt n f Pn Hn Hp)); apply cn_root with f'; [exact Hn' | congruence].
    - pose proof (Cl n f p Pn Hn Hp) as Pp.
      destruct (St n f Pn Hn) as (f' & pre & Hn' & Hp' & _).
      destruct (St p fp Pp Hfp) as (fp' & prep & Hfp' & _ & Ha).
      apply cn_child with f' p fp'; [exact Hn' | congruence | exact Hfp' | exact (IH Pp Cl St Rt Ps)|].
      rewrite Ha; apply spawnat_grow; exact Hj.
  Qed.

  Lemma parent_run (γ γ' : State) L m f' :
    run_labels K_eq_dec Σ prog γ L = Some γ' -> fibers γ' m = Some f' -> m < next γ ->
    exists f, fibers γ m = Some f /\ parent f' = parent f /\ fcomp f' = fcomp f.
  Proof.
    revert γ; induction L as [|ℓ L IH]; intros γ H Hm Hlt; cbn in H.
    - injection H as <-; exists f'; auto.
    - destruct (step γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
      pose proof (step_next2 _ _ _ Hs).
      destruct (IH γ1 H Hm ltac:(lia)) as (f1 & H1 & Ep & Ec).
      destruct (ReactSurv.fiber_step K_eq_dec Σ prog γ γ1 ℓ m f1 Hs H1 ltac:(lia)) as (f & Hf & Ec' & Ep' & _).
      exists f; repeat split; congruence.
  Qed.

  (** With no hit, the target keeps its canonical name. *)
  Lemma cn_after (δ γ1 γ : State) n i x rs done ins rs' ms :
    SInv δ -> Ledger δ rs done -> quiet δ -> step δ (OReact n i) = Some γ1 -> CN (pos rs) δ n x ->
    QRun γ1 rs ins γ rs' ms -> ~ HitIn (RootCone γ1 n rs) ins -> CN (pos rs') γ n x.
  Proof.
    intros SI Lg Q HR Hx R NH.
    pose proof (up_quiet δ γ1 n i SI Q HR) as Up.
    assert (Pr : forall y, Cone γ1 n y -> exists f, fibers γ1 y = Some f)
      by (intros y Hc; destruct (Up y Hc) as (f & _ & _ & Hf & _); eauto).
    destruct (hit_iff δ γ1 γ n i rs done ins rs' ms SI Lg HR Pr R) as (L & HL & E).
    assert (NL : forall ℓ, In ℓ L -> ~ Hit δ γ1 n ℓ) by (intros ℓ Hin Hh; apply NH, E; eauto).
    destruct (survive_no_hit K_eq_dec Σ prog δ γ1 n i (proj1 SI) HR Up γ L HL NL) as [_ AI].
    destruct (qrun_labels _ _ _ _ _ _ R) as (_ & _ & (ext & -> & _) & _).
    destruct (react_frame δ γ1 n i SI HR) as (f & acc & w & c & Hn & Hl & Hd & Hne & _ & H1n & H1m & Fr & Bd).
    pose proof (sinv_wf δ SI) as W.
    assert (G1 : forall y fy, Cone γ1 n y -> fibers δ y = Some fy ->
               exists f1, fibers γ1 y = Some f1 /\ parent f1 = parent fy /\
                 exists pre, acc_of (life f1) = pre ++ acc_of (life fy)).
    { intros y fy Hc Hy; pose proof (wf_names _ _ _ _ W y fy Hy) as Hlt.
      destruct (Nat.eq_dec y n) as [->|H1].
      - rewrite Hn in Hy; injection Hy as <-; eexists; split; [exact H1n|]; split; [reflexivity|].
        exists [USpawn Σ (next δ)]; rewrite Hl; reflexivity.
      - exists fy; rewrite (Fr y H1 ltac:(lia)); split; [exact Hy|]; split; [reflexivity|]; exists []; reflexivity. }
    apply (cn_keep rs (rs ++ ext) δ γ (Cone γ1 n) n x Hx (cone_here Σ prog γ1 n)).
    - intros y fy q Hc Hy Hp; destruct (G1 y fy Hc Hy) as (f1 & H1 & Ep & _).
      exact (cone_parent Σ prog γ1 n y f1 q Hc H1 ltac:(congruence)).
    - intros y fy Hc Hy; destruct (G1 y fy Hc Hy) as (f1 & H1 & Ep & pre0 & Ea).
      destruct (AI y Hc) as (f1' & A & w' & f' & pre & H1' & Hl1 & Hy' & _ & Ep' & _ & Hl').
      rewrite H1 in H1'; injection H1' as <-.
      exists f', (pre ++ pre0); split; [exact Hy'|]; split; [congruence|].
      rewrite Hl'; cbn; rewrite Hl1 in Ea; cbn in Ea; rewrite Ea, app_assoc; reflexivity.
    - intros y fy _ Hy Hp; exact (lg_root _ _ _ _ Lg y fy Hy Hp).
    - intros y Hy; apply pos_app; exact Hy.
  Qed.

  (** The child's parent and component never change while it is there. *)
  Lemma child_run (δ γ1 γ : State) n i rs ins rs' ms fm :
    SInv δ -> step δ (OReact n i) = Some γ1 -> QRun γ1 rs ins γ rs' ms -> fibers γ (next δ) = Some fm ->
    exists f c, fibers δ n = Some f /\ nth_error (reacts Σ (prog (fcomp f))) i = Some c /\
      parent fm = Some n /\ fcomp fm = c.
  Proof.
    intros SI HR R Hm.
    destruct (react_frame δ γ1 n i SI HR) as (f & acc & w & c & Hn & Hl & Hd & Hne & Hc & H1n & H1m & Fr & Bd).
    destruct (qrun_labels _ _ _ _ _ _ R) as (L & HL & _).
    destruct (parent_run γ1 γ L (next δ) fm HL Hm ltac:(rewrite (react_next _ _ _ _ HR); lia)) as (f1 & H1 & Ep & Ec).
    rewrite H1m in H1; injection H1 as <-; exists f, c; cbn in *; auto.
  Qed.

  (** ** Cones at a quiet delivery correspond *)
  Lemma frame_fw (δ γ1 : State) n i y fy :
    SInv δ -> step δ (OReact n i) = Some γ1 -> fibers δ y = Some fy ->
    exists f1, fibers γ1 y = Some f1 /\ parent f1 = parent fy /\ fcomp f1 = fcomp fy.
  Proof.
    intros SI HR Hy.
    destruct (react_frame δ γ1 n i SI HR) as (f & acc & w & c & Hn & Hl & Hd & Hne & _ & H1n & H1m & Fr & Bd).
    pose proof (wf_names _ _ _ _ (sinv_wf δ SI) y fy Hy).
    destruct (Nat.eq_dec y n) as [->|H1].
    - rewrite Hn in Hy; injection Hy as <-; eexists; split; [exact H1n|]; auto.
    - exists fy; rewrite (Fr y H1 ltac:(lia)); auto.
  Qed.

  Lemma frame_bw (δ γ1 : State) n i y f1 :
    SInv δ -> step δ (OReact n i) = Some γ1 -> fibers γ1 y = Some f1 -> y <> next δ ->
    exists fy, fibers δ y = Some fy /\ parent f1 = parent fy /\ fcomp f1 = fcomp fy.
  Proof.
    intros SI HR Hy Hne'.
    destruct (react_frame δ γ1 n i SI HR) as (f & acc & w & c & Hn & Hl & Hd & Hne & _ & H1n & H1m & Fr & Bd).
    destruct (Nat.eq_dec y n) as [->|H1].
    - rewrite H1n in Hy; injection Hy as <-; exists f; auto.
    - rewrite (Fr y H1 Hne') in Hy; exists f1; auto.
  Qed.

  Lemma cone_in (δ γ1 : State) n i y :
    SInv δ -> step δ (OReact n i) = Some γ1 -> Cone γ1 n y -> exists fy, fibers δ y = Some fy.
  Proof.
    intros SI HR Hc; pose proof (sinv_wf δ SI) as W.
    destruct (react_frame δ γ1 n i SI HR) as (f & acc & w & c & Hn & Hl & Hd & Hne & _ & H1n & H1m & Fr & Bd).
    induction Hc as [|x f' q Hc IH H1 Hp|x f' k b Hc IH H1 Hk Hb].
    - eauto.
    - destruct IH as (fx & Hx).
      destruct (frame_bw δ γ1 n i x f' SI HR H1 ltac:(pose proof (wf_names _ _ _ _ W x fx Hx); lia))
        as (fx' & Hx' & Ep & _).
      rewrite Hx in Hx'; injection Hx' as <-.
      destruct (wf_parent _ _ _ _ W x fx q Hx ltac:(congruence)) as (fq & Hq & _); eauto.
    - rewrite Bd in Hb; destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Ho & _); eauto.
  Qed.

  Lemma cone_corr la lb (δa δb γ1a γ1b : State) na nb ia ib x :
    SInv δa -> SInv δb -> step δa (OReact na ia) = Some γ1a -> step δb (OReact nb ib) = Some γ1b ->
    (forall n f, fibers δa n = Some f -> exists x, CN la δa n x) ->
    (forall x n1 f1, CN la δa n1 x -> fibers δa n1 = Some f1 ->
       exists n2 f2, CN lb δb n2 x /\ fibers δb n2 = Some f2 /\ fcomp f2 = fcomp f1 /\
         is_active Σ (life f2) = is_active Σ (life f1)) ->
    (forall k b1 x, binds δa k = Some b1 -> CN la δa (owner b1) x ->
       exists b2, binds δb k = Some b2 /\ CN lb δb (owner b2) x) ->
    RootInj Σ lb δb -> CN la δa na x -> CN lb δb nb x ->
    forall y, Cone γ1a na y -> exists z, CN la δa y z /\ forall y', CN lb δb y' z -> Cone γ1b nb y'.
  Proof.
    intros SIa SIb HRa HRb Nm A12 B12 RI Hxa Hxb.
    pose proof (sinv_wf δa SIa) as Wa; pose proof (sinv_wf δb SIb) as Wb.
    destruct (react_frame δa γ1a na ia SIa HRa) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bda).
    destruct (react_frame δb γ1b nb ib SIb HRb) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bdb).
    intros y Hc; induction Hc as [|y f q Hc IH H1 Hp|y f k b Hc IH H1 Hk Hb].
    - exists x; split; [exact Hxa|]; intros y' Hy'.
      rewrite (SpawnConf.cn_inj Σ lb δb y' nb x RI Hy' Hxb); apply cone_here.
    - destruct IH as (z & Hz & IH).
      destruct (cone_in δa γ1a na ia y SIa HRa Hc) as (fy & Hy).
      destruct (frame_bw δa γ1a na ia y f SIa HRa H1 ltac:(pose proof (wf_names _ _ _ _ Wa y fy Hy); lia))
        as (fy' & Hy' & Ep & _); rewrite Hy in Hy'; injection Hy' as <-.
      inversion Hz as [y0 f0 Hy0 Hp0 E|y0 f0 p fp zp j Hy0 Hp0 Hfp Hzp Hj E]; subst.
      + congruence.
      + assert (f0 = fy) as -> by congruence; assert (p = q) as -> by congruence.
        exists zp; split; [exact Hzp|]; intros y' Hy'.
        destruct (A12 _ y fy Hz Hy) as (n2 & f2 & Hn2 & Hf2 & _).
        pose proof (IH n2 Hn2) as Cn2.
        inversion Hn2 as [|y1 f1 p2 fp2 zp2 j2 Hy1 Hp1 Hfp2 Hzp2 Hj2 E]; subst.
        assert (f1 = f2) as -> by congruence.
        rewrite (SpawnConf.cn_inj Σ lb δb y' p2 zp RI Hy' Hzp2).
        destruct (frame_fw δb γ1b nb ib n2 f2 SIb HRb Hf2) as (f12 & H12 & Ep2 & _).
        exact (cone_parent Σ prog γ1b nb n2 f12 p2 Cn2 H12 ltac:(congruence)).
    - destruct IH as (z & Hz & IH).
      destruct (cone_in δa γ1a na ia y SIa HRa Hc) as (fy & Hy).
      destruct (frame_bw δa γ1a na ia y f SIa HRa H1 ltac:(pose proof (wf_names _ _ _ _ Wa y fy Hy); lia))
        as (fy' & Hy' & _ & Ec); rewrite Hy in Hy'; injection Hy' as <-.
      rewrite Bda in Hb; destruct (wf_bind _ _ _ _ Wa k b Hb) as (fo & Ho & _).
      destruct (Nm _ fo Ho) as (zo & Hzo).
      destruct (B12 k b zo Hb Hzo) as (b2 & Hb2 & Hzo2).
      exists zo; split; [exact Hzo|]; intros y' Hy'.
      rewrite (SpawnConf.cn_inj Σ lb δb y' (owner b2) zo RI Hy' Hzo2).
      destruct (A12 _ y fy Hz Hy) as (n2 & f2 & Hn2 & Hf2 & Ec2 & _).
      destruct (frame_fw δb γ1b nb ib n2 f2 SIb HRb Hf2) as (f12 & H12 & _ & Ec12).
      apply (cone_prov Σ prog γ1b nb n2 f12 k b2 (IH n2 Hn2) H12); [congruence|].
      rewrite Bdb; exact Hb2.
  Qed.

  (** ** Roots labelled by insertion index *)
  Lemma ledger_rootinj_pos (γ : State) rs done : Ledger γ rs done -> RootInj Σ (pos rs) γ.
  Proof.
    intros L n n' f f' Hn Pn Hn' Pn' E.
    pose proof (nth_pos rs n (lg_root _ _ _ _ L n f Hn Pn)) as A.
    pose proof (nth_pos rs n' (lg_root _ _ _ _ L n' f' Hn' Pn')) as B.
    rewrite E in A; congruence.
  Qed.

  Lemma ledger_match_pos (γa γb : State) rsa rsb done :
    Ledger γa rsa done -> Ledger γb rsb done -> settled Σ prog γa -> NoFailed γa ->
    RootsMatch Σ (pos rsa) (pos rsb) γa γb.
  Proof.
    intros La Lb St NF n fa Hn Pn.
    destruct (final_root Σ prog γa rsa done n fa La St NF Hn Pn) as (E & Lv & Cf).
    assert (Hi : pos rsa n < length rsb)
      by (rewrite (lg_len _ _ _ _ Lb), <- (lg_len _ _ _ _ La); apply nth_error_Some; congruence).
    destruct (nth_error rsb (pos rsa n)) as [nb|] eqn:Eb; [|apply nth_error_None in Eb; lia].
    destruct (lg_at _ _ _ _ Lb _ nb Eb) as [[_ D]|(fb & Hfb & Pfb & Cfb & _)].
    { apply live_ix_spec in Lv; contradiction. }
    exists nb, fb; split; [exact Hfb|]; split; [exact Pfb|]; split.
    - exact (pos_nth _ _ _ (lg_nodup _ _ _ _ Lb) Eb).
    - congruence.
  Qed.

  Lemma rc_dir rsa rsb da db (δa δb γ1a γ1b : State) na nb ia ib x :
    SInv δa -> SInv δb -> Ledger δa rsa da -> Ledger δb rsb db ->
    step δa (OReact na ia) = Some γ1a -> step δb (OReact nb ib) = Some γ1b ->
    (forall n f, fibers δa n = Some f -> exists x, CN (pos rsa) δa n x) ->
    (forall n x x', CN (pos rsa) δa n x -> CN (pos rsa) δa n x' -> x = x') ->
    (forall x n1 f1, CN (pos rsa) δa n1 x -> fibers δa n1 = Some f1 ->
       exists n2 f2, CN (pos rsb) δb n2 x /\ fibers δb n2 = Some f2 /\ fcomp f2 = fcomp f1 /\
         is_active Σ (life f2) = is_active Σ (life f1)) ->
    (forall k b1 x, binds δa k = Some b1 -> CN (pos rsa) δa (owner b1) x ->
       exists b2, binds δb k = Some b2 /\ CN (pos rsb) δb (owner b2) x) ->
    CN (pos rsa) δa na x -> CN (pos rsb) δb nb x ->
    forall j, RootCone γ1a na rsa j -> RootCone γ1b nb rsb j.
  Proof.
    intros SIa SIb La Lb HRa HRb Nm U A12 B12 Hxa Hxb j (y & Ey & Cy).
    pose proof (ledger_rootinj_pos δb rsb db Lb) as RI.
    destruct (cone_corr _ _ δa δb γ1a γ1b na nb ia ib x SIa SIb HRa HRb Nm A12 B12 RI Hxa Hxb y Cy) as (z & Hz & Hall).
    destruct (cone_in δa γ1a na ia y SIa HRa Cy) as (fy & Hy).
    destruct (lg_at _ _ _ _ La j y Ey) as [[N _]|(f0 & Hf0 & Pf0 & _)]; [congruence|].
    assert (f0 = fy) as -> by congruence.
    pose proof (cn_root Σ (pos rsa) δa y fy Hy Pf0) as Hr.
    rewrite (pos_nth _ _ _ (lg_nodup _ _ _ _ La) Ey) in Hr.
    pose proof (U y z _ Hz Hr) as ->.
    destruct (A12 _ y fy Hz Hy) as (n2 & f2 & Hn2 & Hf2 & _).
    pose proof (Hall n2 Hn2) as Cn2.
    inversion Hn2 as [n3 f3 Hf3 Hp3 Ej|]; subst.
    exists n2; split; [|exact Cn2].
    apply nth_pos; exact (lg_root _ _ _ _ Lb n2 f3 Hf3 Hp3).
  Qed.

  (** Two deliveries to one canonical name, at states that agree, see the
      same roots in their cones and draw from the same component. *)
  Lemma deliv_corr rsa rsb da db (δa δb γ1a γ1b : State) na nb ia ib x :
    SInv δa -> SInv δb -> Ledger δa rsa da -> Ledger δb rsb db ->
    step δa (OReact na ia) = Some γ1a -> step δb (OReact nb ib) = Some γ1b ->
    AgreeL Σ (pos rsa) (pos rsb) δa δb -> CN (pos rsa) δa na x -> CN (pos rsb) δb nb x ->
    (forall j, RootCone γ1a na rsa j <-> RootCone γ1b nb rsb j) /\
    (forall fa fb, fibers δa na = Some fa -> fibers δb nb = Some fb -> fcomp fa = fcomp fb).
  Proof.
    intros SIa SIb La Lb HRa HRb AG Hxa Hxb.
    destruct AG as (N1 & N2 & U1 & U2 & A12 & A21 & B12 & B21 & _).
    split; [intros j; split|].
    - exact (rc_dir rsa rsb da db δa δb γ1a γ1b na nb ia ib x SIa SIb La Lb HRa HRb N1 U1 A12 B12 Hxa Hxb j).
    - exact (rc_dir rsb rsa db da δb δa γ1b γ1a nb na ib ia x SIb SIa Lb La HRb HRa N2 U2 A21 B21 Hxb Hxa j).
    - intros fa fb Ha Hb.
      destruct (A12 x na fa Hxa Ha) as (n2 & f2 & Hn2 & Hf2 & Ec & _).
      rewrite (SpawnConf.cn_inj Σ _ δb n2 nb x (ledger_rootinj_pos δb rsb db Lb) Hn2 Hxb) in Hf2.
      congruence.
  Qed.

  (** ** List facts *)
  Lemma nreact_app l1 l2 : nreact (l1 ++ l2) = nreact l1 + nreact l2.
  Proof. induction l1 as [|[] l1 IH]; cbn; [reflexivity | exact IH | rewrite IH; reflexivity]. Qed.

  Lemma nreact_split pre t : t < nreact pre ->
    exists p1 x i p2, pre = p1 ++ RR x i :: p2 /\ nreact p1 = t.
  Proof.
    revert t; induction pre as [|[y|y j] pre IH]; intros t Ht; cbn in Ht; [lia| |].
    - destruct (IH t Ht) as (p1 & x & i & p2 & -> & E); exists (RO y :: p1), x, i, p2; auto.
    - destruct t as [|t].
      + exists [], y, j, pre; auto.
      + destruct (IH t ltac:(lia)) as (p1 & x & i & p2 & -> & E); exists (RR y j :: p1), x, i, p2; cbn; auto.
  Qed.

  Lemma f2_nth {A B} (R : A -> B -> Prop) l1 l2 : length l1 = length l2 ->
    (forall t a b, nth_error l1 t = Some a -> nth_error l2 t = Some b -> R a b) -> Forall2 R l1 l2.
  Proof.
    revert l2; induction l1 as [|a l1 IH]; intros [|b l2] E H; try discriminate; constructor.
    - exact (H 0 a b eq_refl eq_refl).
    - apply IH; [cbn in E; lia | intros t; exact (H (Datatypes.S t))].
  Qed.

  Lemma f2_rev {A B} (R : A -> B -> Prop) l1 l2 : Forall2 R l1 l2 -> Forall2 R (rev l1) (rev l2).
  Proof. intros H; induction H; cbn; [constructor | apply Forall2_app; auto]. Qed.

  Lemma f2_filter {A B} (R : A -> B -> Prop) (pa : A -> bool) (pb : B -> bool) la lb :
    Forall2 (fun a b => pa a = pb b /\ (pa a = true -> R a b)) la lb -> Forall2 R (filter pa la) (filter pb lb).
  Proof.
    intros H; induction H as [|a b la lb [E HR] _ IH]; cbn; [constructor|].
    rewrite <- E; destruct (pa a); [constructor; auto | exact IH].
  Qed.

  Lemma f2_eq3 {A B D} (Pa : D -> A -> Prop) (Pb : D -> B -> Prop) (Q : A -> B -> Prop) ra la rb lb :
    Forall2 Pa ra la -> Forall2 Pb rb lb -> Forall2 Q la lb ->
    (forall c c' a b, Pa c a -> Pb c' b -> Q a b -> c = c') -> ra = rb.
  Proof.
    intros H; revert rb lb; induction H as [|c a ra la Hc _ IH]; intros rb lb Hb HQ E.
    - inversion HQ; subst; inversion Hb; reflexivity.
    - inversion HQ as [|a' b lb' lb2 Hq HQ']; subst.
      inversion Hb as [|c' b' rb' lb3 Hc' Hb']; subst.
      f_equal; [exact (E _ _ _ _ Hc Hc' Hq) | exact (IH _ _ Hb' HQ' E)].
  Qed.

  Lemma hitin_iff (P Q : nat -> Prop) ins : (forall j, P j <-> Q j) -> (HitIn P ins <-> HitIn Q ins).
  Proof. intros E; split; intros (j & H & Hj); exists j; split; auto; apply E; exact H. Qed.

  (** ** Two executions with the same inputs *)
  Definition AG (pre : list RIn) : Prop :=
    forall (δa δb : State) rsa msa rsb msb,
      QRun (@init K Σ C) [] pre δa rsa msa -> QRun (@init K Σ C) [] pre δb rsb msb ->
      quiet δa -> NoFailed δa -> quiet δb -> NoFailed δb -> AgreeL Σ (pos rsa) (pos rsb) δa δb.

  (** The [t]-th children of two executions: both there or both gone; if
      there, from the same component under parents of the same name. *)
  Lemma per_index pre (δa δb : State) rsa msa rsb msb t :
    (forall p1, nreact p1 < nreact pre -> AG p1) ->
    QRun (@init K Σ C) [] pre δa rsa msa -> QRun (@init K Σ C) [] pre δb rsb msb ->
    quiet δa -> quiet δb -> t < nreact pre ->
    exists ma mb, nth_error msa t = Some ma /\ nth_error msb t = Some mb /\
      ((exists f, fibers δa ma = Some f) <-> (exists f, fibers δb mb = Some f)) /\
      (forall fa fb, fibers δa ma = Some fa -> fibers δb mb = Some fb -> fcomp fa = fcomp fb /\
         exists pa pb y, parent fa = Some pa /\ parent fb = Some pb /\
           CN (pos rsa) δa pa y /\ CN (pos rsb) δb pb y).
  Proof.
    intros IH RA RB Qa Qb Ht.
    destruct (nreact_split pre t Ht) as (p1 & x & i & p2 & -> & Et).
    destruct (qrun_at _ _ _ _ _ _ _ _ _ RA) as (δa' & rsa' & msa1 & na & γ1a & msa2 & R1a & Qa' & NFa' & Ca & HRa & R2a & ->).
    destruct (qrun_at _ _ _ _ _ _ _ _ _ RB) as (δb' & rsb' & msb1 & nb & γ1b & msb2 & R1b & Qb' & NFb' & Cb & HRb & R2b & ->).
    destruct (qrun_inv _ _ _ _ R1a) as (La & Pa & _ & _).
    destruct (qrun_inv _ _ _ _ R1b) as (Lb & Pb & _ & _).
    pose proof (conj (ReactConf.pr_t _ _ _ _ Pa) (pr_s _ Pa) : SIw _) as SIa; pose proof (conj (ReactConf.pr_t _ _ _ _ Pb) (pr_s _ Pb) : SIw _) as SIb.
    assert (AG' : AgreeL Σ (pos rsa') (pos rsb') δa' δb')
      by (refine (IH p1 _ _ _ _ _ _ _ R1a R1b Qa' NFa' Qb' NFb'); rewrite nreact_app; cbn; lia).
    destruct (deliv_corr rsa' rsb' _ _ δa' δb' γ1a γ1b na nb i i x SIa SIb La Lb HRa HRb AG' Ca Cb) as (RC & Ec).
    pose proof (qsurv δa' γ1a δa na i rsa' _ p2 rsa msa2 SIa La Qa' HRa R2a Qa) as Sa.
    pose proof (qsurv δb' γ1b δb nb i rsb' _ p2 rsb msb2 SIb Lb Qb' HRb R2b Qb) as Sb.
    exists (next δa'), (next δb'); split; [|split; [|split]].
    - rewrite nth_error_app2 by (rewrite (qrun_len _ _ _ _ _ _ R1a); lia).
      rewrite (qrun_len _ _ _ _ _ _ R1a), Et, Nat.sub_diag; reflexivity.
    - rewrite nth_error_app2 by (rewrite (qrun_len _ _ _ _ _ _ R1b); lia).
      rewrite (qrun_len _ _ _ _ _ _ R1b), Et, Nat.sub_diag; reflexivity.
    - rewrite Sa, Sb, (hitin_iff _ _ p2 RC); reflexivity.
    - intros fa fb Ha Hb.
      destruct (child_run δa' γ1a δa na i rsa' p2 rsa msa2 fa SIa HRa R2a Ha) as (f & c & Hf & Hc & Pfa & Cfa).
      destruct (child_run δb' γ1b δb nb i rsb' p2 rsb msb2 fb SIb HRb R2b Hb) as (f' & c' & Hf' & Hc' & Pfb & Cfb).
      split.
      + rewrite Cfa, Cfb; rewrite (Ec f f' Hf Hf') in Hc; congruence.
      + exists na, nb, x; split; [exact Pfa|]; split; [exact Pfb|]; split.
        * exact (cn_after δa' γ1a δa na i x rsa' _ p2 rsa msa2 SIa La Qa' HRa Ca R2a (proj1 Sa (ex_intro _ fa Ha))).
        * exact (cn_after δb' γ1b δb nb i x rsb' _ p2 rsb msb2 SIb Lb Qb' HRb Cb R2b (proj1 Sb (ex_intro _ fb Hb))).
  Qed.

  (** Confluence with reactions delivered at quiet states: two executions
      that take the same inputs, in the same order, and end quiet with no
      failed fiber agree, roots named by insertion index. *)
  Theorem two_agree pre : AG pre.
  Proof.
    revert pre; enough (G : forall k pre, nreact pre < k -> AG pre)
      by (intros pre; exact (G _ pre (Nat.lt_succ_diag_r _))).
    induction k as [|k IHk]; intros pre Hk; [lia|].
    intros δa δb rsa msa rsb msb RA RB Qa NFa Qb NFb.
    assert (IH : forall p1, nreact p1 < nreact pre -> AG p1) by (intros p1 H; apply IHk; lia).
    destruct (qrun_inv _ _ _ _ RA) as (La & Pa & SLa & RLa).
    destruct (qrun_inv _ _ _ _ RB) as (Lb & Pb & SLb & RLb).
    pose proof (quiet_finalR δa Pa SLa Qa NFa) as Fa; pose proof (quiet_finalR δb Pb SLb Qb NFb) as Fb.
    pose proof (ledger_rootinj_pos _ _ _ La) as RIa; pose proof (ledger_rootinj_pos _ _ _ Lb) as RIb.
    apply (final_agreeR (pos rsa) (pos rsb) δa δb Fa Fb RIa RIb).
    - exact (ledger_match_pos δa δb rsa rsb _ La Lb (proj1 (proj2 (proj1 Fa))) NFa).
    - exact (ledger_match_pos δb δa rsb rsa _ Lb La (proj1 (proj2 (proj1 Fb))) NFb).
    - intros x na nb ra rb Ca Cb Xa Xb.
      pose proof (rx_children δa msa na ra Pa SLa RLa Xa) as Ha.
      pose proof (rx_children δb msb nb rb Pb SLb RLb Xb) as Hb.
      set (R := fun ma mb => forall fa fb, fibers δa ma = Some fa -> fibers δb mb = Some fb -> fcomp fa = fcomp fb).
      assert (Q : Forall2 (fun a b => ischild δa na a = ischild δb nb b /\ (ischild δa na a = true -> R a b)) msa msb).
      { apply f2_nth; [rewrite (qrun_len _ _ _ _ _ _ RA), (qrun_len _ _ _ _ _ _ RB); reflexivity|].
        intros t ma mb Ea Eb.
        assert (Ht : t < nreact pre)
          by (rewrite <- (qrun_len _ _ _ _ _ _ RA); apply nth_error_Some; congruence).
        destruct (per_index pre δa δb rsa msa rsb msb t IH RA RB Qa Qb Ht) as (ma' & mb' & Ea' & Eb' & Pr & Cm).
        rewrite Ea in Ea'; injection Ea' as <-; rewrite Eb in Eb'; injection Eb' as <-.
        split; [|intros _ fa fb Hfa Hfb; exact (proj1 (Cm fa fb Hfa Hfb))].
        unfold ischild; destruct (fibers δa ma) as [fa|] eqn:Hfa; destruct (fibers δb mb) as [fb|] eqn:Hfb.
        - destruct (Cm fa fb eq_refl eq_refl) as (_ & pa & pb & y & -> & -> & Cpa & Cpb).
          destruct (Nat.eqb_spec pa na) as [->|Na]; destruct (Nat.eqb_spec pb nb) as [->|Nb]; auto.
          + exfalso; apply Nb; rewrite (SpawnConf.cn_fun Σ _ δa na y x SLa Cpa Ca) in Cpb.
            exact (SpawnConf.cn_inj Σ _ δb pb nb x RIb Cpb Cb).
          + exfalso; apply Na; rewrite (SpawnConf.cn_fun Σ _ δb nb y x SLb Cpb Cb) in Cpa.
            exact (SpawnConf.cn_inj Σ _ δa pa na x RIa Cpa Ca).
        - exfalso; destruct (proj1 Pr (ex_intro _ fa eq_refl)); discriminate.
        - exfalso; destruct (proj2 Pr (ex_intro _ fb eq_refl)); discriminate.
        - reflexivity. }
      pose proof (f2_filter R _ _ _ _ (f2_rev _ _ _ Q)) as QF.
      apply (f2_eq3 _ _ R ra _ rb _ Ha Hb QF).
      intros c c' ma mb (fa & Hfa & <-) (fb & Hfb & <-) Hr; exact (Hr fa fb Hfa Hfb).
  Qed.

  (** Survival with reactions delivered at quiet states: in two executions
      that take the same inputs, in the same order, and end quiet, the
      [t]-th reaction's child is there in one exactly when it is there in
      the other. *)
  Theorem two_survive pre (δa δb : State) rsa msa rsb msb :
    QRun (@init K Σ C) [] pre δa rsa msa -> QRun (@init K Σ C) [] pre δb rsb msb ->
    quiet δa -> quiet δb ->
    Forall2 (fun ma mb => (exists f, fibers δa ma = Some f) <-> (exists f, fibers δb mb = Some f)) msa msb.
  Proof.
    intros RA RB Qa Qb.
    apply f2_nth; [rewrite (qrun_len _ _ _ _ _ _ RA), (qrun_len _ _ _ _ _ _ RB); reflexivity|].
    intros t ma mb Ea Eb.
    assert (Ht : t < nreact pre) by (rewrite <- (qrun_len _ _ _ _ _ _ RA); apply nth_error_Some; congruence).
    destruct (per_index pre δa δb rsa msa rsb msb t (fun p1 _ => two_agree p1) RA RB Qa Qb Ht)
      as (ma' & mb' & Ea' & Eb' & Pr & _).
    rewrite Ea in Ea'; injection Ea' as <-; rewrite Eb in Eb'; injection Eb' as <-; exact Pr.
  Qed.
End ReactTwo.
