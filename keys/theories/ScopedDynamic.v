(** * Hygienic keys: confluence under interleaved orchestration

    Counterpart of [Dynamic.dynamic_agree], [dynamic_confluence] and
    [static_assembly]: executions from the initial state that take
    orchestration inputs interleaved in any way with extended lifecycle
    steps, and end quiet with no failed fiber, agree up to renaming once
    the stale selections of their Inactive roots are normalised, when their
    inputs leave the same surviving components in the same order; and every
    exported name is resolved alike, with the same ties.

    This rests on roots being scoped by their orchestrator-given instance
    id ([Scoped.xinst]): a root's scope, hence every key in its subtree, is
    the same in both executions, whatever the interleaving.

    The inputs name base components, and an insertion goes through
    [X-Insert] (so an instance id already in use is refused). The input
    lemmas ([slab], [scomps], ...) are the core's ([Dynamic.v]). What
    changes:
    - The root ledger ([KLedger]) records base components, and that a root
      has scope [[Rt (xinst c)]], no private environment and stamp [0].
    - Its preservation under an extended lifecycle step is proved once from
      four facts about the step ([KFrame]), as in [Ext/OptDynamic.v].
    - The final comparison is [ScopedSpawn.final_agreeX]. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic RootLedger.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress ScopedConf ScopedSpawn.
Import ListNotations.

Section ScopedDynamic.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (xprog : C -> @XComponent N Σ C).

  Local Notation XC := (@XC N C).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation Input := (@Input C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation next := (Calculus.next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation prog' := (prog' N_eq_dec Σ xprog).
  Local Notation step := (step kdec Σ prog').
  Local Notation kstep := (kstep N_eq_dec Σ xprog).
  Local Notation recomp := (recomp N_eq_dec Σ xprog).
  Local Notation select := (select N_eq_dec Σ xprog).
  Local Notation SI := (SI N_eq_dec Σ xprog).
  Local Notation kquiet := (kquiet N_eq_dec Σ xprog).
  Local Notation xprovs c := (xprovs Σ xprog c).
  Local Notation xinst c := (xinst Σ (xprog c)).

  (** ** Hypotheses, as for [kspawn_confluence] *)
  Variable xrank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', KAbove Σ xprog c c' -> xrank c < xrank c'.
  Hypothesis Hbnd : forall c, xrank c <= Rb.
  Hypothesis kSub : forall c c', KSpawns Σ xprog c c' -> forall y, In y (globals Σ xprog c') -> In y (globals Σ xprog c).
  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : Key) (a b : Op Σ) (ta tb : nat) (g : S -> S),
    CoPair Σ prog' k a b -> ta <> tb -> yields (Σ := Σ) a ta g ->
    forall x, After (CoPair Σ prog' k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : Key) (a b : Op Σ) (ta tb : nat), CoPair Σ prog' k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Local Notation rank' := (fun x : XC => xrank (base x)).
  Local Notation Hrank2 := (Hrank2 N_eq_dec Σ xprog xrank Hrank).
  Local Notation PInv := (PInvW kdec Σ prog').
  Local Notation SLInv := (SLInv Σ).
  Local Notation pinv_step :=
    (pinvw_step kdec Σ prog' rank' Hrank2 (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) HRI HCom).
  Local Notation kstep_inv :=
    (kstep_inv N_eq_dec Σ xprog xrank Hrank Hwb HUI HTI HRI HCom).
  Local Notation norm := (norm N_eq_dec Σ xprog).

  (** ** Executions *)
  Definition kradd (rs : list nat) (γ : State) (x : Input) : list nat :=
    match x with IIns _ => rs ++ [next γ] | _ => rs end.

  Inductive KDRun : State -> list nat -> list Input -> State -> list nat -> Prop :=
  | kdr_nil γ rs : KDRun γ rs [] γ rs
  | kdr_life γ rs ins n ℓ γ1 γ2 rs2 :
      In ℓ (@lifecycle_labels C n) -> kstep γ ℓ = Some γ1 -> KDRun γ1 rs ins γ2 rs2 ->
      KDRun γ rs ins γ2 rs2
  | kdr_orch γ rs x ins ℓ γ1 γ2 rs2 :
      olabel rs x = Some ℓ -> kstep γ ℓ = Some γ1 -> KDRun γ1 (kradd rs γ x) ins γ2 rs2 ->
      KDRun γ rs (x :: ins) γ2 rs2.

  (** An orchestration input is a core step of [prog']. *)
  Lemma korch_core (γ γ1 : State) rs x ℓ :
    olabel rs x = Some ℓ -> kstep γ ℓ = Some γ1 -> step γ (klab Σ xprog γ ℓ) = Some γ1.
  Proof.
    intros Ho H; destruct x as [c|i|i|i]; cbn [olabel] in Ho.
    - injection Ho as <-; cbn [Scoped.kstep] in H.
      destruct (taken Σ γ (xinst c)); [discriminate | exact H].
    - destruct (nth_error rs i); cbn in Ho; [|discriminate]; injection Ho as <-; exact H.
    - destruct (nth_error rs i); cbn in Ho; [|discriminate]; injection Ho as <-; exact H.
    - destruct (nth_error rs i); cbn in Ho; [|discriminate]; injection Ho as <-; exact H.
  Qed.

  Lemma klab_not_react rs x ℓ (γ : State) : olabel rs x = Some ℓ -> forall n i, klab Σ xprog γ ℓ <> OReact n i.
  Proof.
    destruct x as [c|i|i|i]; cbn; [intros [= <-]; discriminate|..];
      destruct (nth_error rs i); cbn; intros E; try discriminate; injection E as <-; discriminate.
  Qed.

  (** ** The root ledger *)
  Definition RootShape' (x : XC) : Prop := scope x = [Rt (xinst (base x))] /\ env x = [] /\ tick x = 0.

  Definition RootShape (f : Fiber) : Prop := RootShape' (fcomp f).

  (** The ledger records the base component, and that a root has the
      shape an insertion gives it ([RootLedger]). *)
  Definition krec (c : C) (x : XC) : Prop := c = base x /\ RootShape' x.
  Local Notation KLedger := (Ledger Σ krec).
  Local Notation core_frame := (RootLedger.core_frame kdec Σ prog').
  Lemma kledger_init : KLedger (@init Key Σ XC) [] [].
  Proof. exact (ledger_init Σ krec). Qed.
  (** What a lifecycle step may do to fibers. *)
  Definition KFrame (γ γ' : State) : Prop :=
    next γ <= next γ' /\
    (forall n f', fibers γ n = None -> fibers γ' n = Some f' -> next γ <= n) /\
    (forall n f f', fibers γ n = Some f -> fibers γ' n = Some f' -> fparent f' = fparent f) /\
    KRootKeep Σ γ γ'.

  Lemma kledger_frame (γ γ' : State) rs done :
    KLedger γ rs done -> KFrame γ γ' -> KLedger γ' rs done.
  Proof.
    intros L (Hnx & Hnew & Hpar & [RK1 RK2]); apply (ledger_frame Σ krec γ γ' rs done L).
    split; [exact Hnx|]; split; [exact Hnew|]; split; [exact Hpar|]; split.
    - intros m f' Hm Pm; destruct (RK1 m f' Hm Pm) as (f & Hf & Pf & B0 & S0 & E0 & T0 & Df).
      exists f; split; [exact Hf|]; split; [exact Pf|]; split; [|exact Df].
      unfold krec, RootShape'; intros x (-> & Rs & Re & Rt'); rewrite <- B0; split; [reflexivity|].
      split; [|split]; congruence.
    - intros m f Hm Pm Dm; destruct (RK2 m f Hm Pm Dm) as (f' & Hf' & _); exists f'; exact Hf'.
  Qed.
  Lemma kstep_frame (γ γ' : State) n ℓ :
    PInv γ -> SLInv γ -> SI γ -> In ℓ (@lifecycle_labels C n) -> kstep γ ℓ = Some γ' -> KFrame γ γ'.
  Proof.
    intros P SL I Hin H.
    destruct (kstep_inv γ γ' n ℓ P SL I Hin H) as (_ & _ & _ & RK).
    pose proof (pinvw_wf kdec Σ prog' γ P) as W.
    split; [|split; [|split; [|exact RK]]];
      destruct (kstep_core N_eq_dec Σ xprog γ γ' ℓ H)
        as [St|[(m & f & _ & Hm & Hl & _ & Hp & St)|[(m & St)|(m & i & f & E & _)]]];
      try (destruct (core_frame γ γ' _ W St) as (A & B & C'); assumption);
      try (subst ℓ; exfalso; cbn in Hin; intuition discriminate).
    all: assert (Hi : is_installed (life f) = false) by (rewrite Hl; reflexivity).
    all: pose proof (rf2_recomp N_eq_dec Σ xprog γ m f Hm Hi Hp) as R2;
      pose proof (rf2_pinv N_eq_dec Σ xprog γ _ P R2) as Pr; rewrite <- recomp_with in Pr;
      destruct (core_frame _ γ' _ (pinvw_wf kdec Σ prog' _ Pr) St) as (A & B & C').
    - exact A.
    - intros k f' Nk E; apply (B k f'); [|exact E].
      unfold Scoped.recomp; rewrite fibers_refiber; destruct (Nat.eqb_spec k m) as [->|]; [congruence | exact Nk].
    - intros k g g' Hg Hg'.
      destruct (fibers (recomp γ m f) k) as [g0|] eqn:E0.
      + rewrite (C' k g0 g' E0 Hg').
        unfold Scoped.recomp in E0; rewrite fibers_refiber in E0; destruct (Nat.eqb_spec k m) as [->|].
        * injection E0 as <-; rewrite Hm in Hg; injection Hg as <-; reflexivity.
        * congruence.
      + unfold Scoped.recomp in E0; rewrite fibers_refiber in E0; destruct (Nat.eqb_spec k m); [discriminate | congruence].
  Qed.

  (** ** Orchestration steps keep the ledger *)
  Lemma kledger_orch (γ γ' : State) rs done x ℓ :
    KLedger γ rs done -> olabel rs x = Some ℓ -> kstep γ ℓ = Some γ' ->
    KLedger γ' (kradd rs γ x) (done ++ [x]).
  Proof.
    intros L Ho H.
    pose proof (korch_core γ γ' rs x ℓ Ho H) as St.
    destruct x as [c|i|i|i]; cbn [olabel] in Ho.
    { injection Ho as <-; cbn [klab Calculus.step] in St.
      destruct (Calculus.conflict kdec Σ prog' γ _); [discriminate|]; injection St as <-.
      apply (ledger_insert Σ krec γ rs done c _ L).
      split; [reflexivity|]; unfold RootShape'; cbn; auto. }
    all: destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-;
      cbn [klab] in St;
      eapply (ledger_noins kdec Σ prog' krec γ γ' rs done _ i n _ L Hn); [|exact St];
      first [left; split; reflexivity | right; left; split; reflexivity | right; right; split; reflexivity].
  Qed.
  (** ** Along an execution *)
  Lemma kdrun_inv (γ γ' : State) rs ins rs' done :
    KDRun γ rs ins γ' rs' -> KLedger γ rs done -> PInv γ -> SLInv γ -> SI γ ->
    KLedger γ' rs' (done ++ ins) /\ PInv γ' /\ SLInv γ' /\ SI γ'.
  Proof.
    intros R; revert done; induction R as [γ rs|γ rs ins n ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH];
      intros done L P SL I.
    - rewrite app_nil_r; auto.
    - destruct (kstep_inv γ γ1 n ℓ P SL I Hl Hs) as (P1 & S1 & I1 & _).
      apply IH; [exact (kledger_frame γ γ1 rs done L (kstep_frame γ γ1 n ℓ P SL I Hl Hs)) | exact P1 | exact S1 | exact I1].
    - replace (done ++ x :: ins) with ((done ++ [x]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      pose proof (korch_core γ γ1 rs x ℓ Ho Hs) as St.
      pose proof (pinvw_wf kdec Σ prog' γ P) as W.
      assert (SL1 : SLInv γ1).
      2: { exact (IH _ (kledger_orch γ γ1 rs done x ℓ L Ho Hs)
                   (pinv_step γ γ1 _ (klab_not_react rs x ℓ γ Ho) P St) SL1
                   (si_kstep N_eq_dec Σ xprog γ γ1 ℓ W I Hs)). }
      destruct x as [c|i|i|i]; cbn [olabel] in Ho.
      + injection Ho as <-; exact (sl_insert_w kdec Σ prog' γ γ1 _ P SL St).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        destruct (lg_at _ _ _ _ _ L i n Hn) as [[Nn _]|(f & Hf & Pf & _)].
        * cbn [klab Calculus.step] in St; rewrite Nn in St; discriminate.
        * exact (sl_dispose_w kdec Σ prog' γ γ1 n f P SL Hf Pf St).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_restart kdec Σ prog' γ γ1 n SL St).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_reset kdec Σ prog' γ γ1 n SL St).
  Qed.

  (** ** Final roots *)
  Lemma kledger_rf (γ : State) F rs done :
    KLedger γ rs done -> RF Σ γ F -> KLedger (with_fibers Σ γ F) rs done.
  Proof.
    intros L R; apply (kledger_frame γ _ rs done L).
    pose proof R as [R1 R2]; split; [reflexivity|]; split; [|split; [|exact (krk_rf Σ γ F R)]].
    - intros n f' Nn E; destruct (R1 n f' E) as (f0 & H0 & _); congruence.
    - intros n f f' Hf Hf'; destruct (R1 n f' Hf') as (f0 & H0 & _ & Ep & _); congruence.
  Qed.

  Lemma kfinal_slab (γ : State) rs ins n f :
    KLedger γ rs ins -> settled Σ prog' γ -> NoFailed Σ γ ->
    fibers γ n = Some f -> fparent f = None ->
    nth_error (sroots rs ins) (slab rs ins n) = Some n /\
    nth_error (scomps ins) (slab rs ins n) = Some (base (fcomp f)) /\ RootShape f.
  Proof.
    intros L St NF Hn Pn.
    destruct (final_slab Σ prog' krec γ rs ins n f L St NF Hn Pn) as (A & x & Cs & -> & Rf).
    split; [exact A|]; split; [exact Cs | exact Rf].
  Qed.
  Lemma kledger_rootinj (γ : State) rs ins :
    KLedger γ rs ins -> settled Σ prog' γ -> NoFailed Σ γ -> RootInj Σ (slab rs ins) γ.
  Proof. exact (ledger_rootinj Σ prog' krec γ rs ins). Qed.
  Lemma kledger_match (γ1 γ2 : State) rs1 rs2 ins1 ins2 :
    KLedger γ1 rs1 ins1 -> KLedger γ2 rs2 ins2 -> scomps ins1 = scomps ins2 ->
    settled Σ prog' γ1 -> NoFailed Σ γ1 ->
    RootsMatchX Σ (slab rs1 ins1) (slab rs2 ins2) γ1 γ2.
  Proof.
    intros L1 L2 Es St NF n f1 Hn Pn.
    destruct (kfinal_slab γ1 rs1 ins1 n f1 L1 St NF Hn Pn) as (_ & Cs & (Rs1 & Re1 & Rt1)).
    rewrite Es in Cs.
    destruct (root_at Σ krec γ2 rs2 ins2 _ _ L2 Cs) as (n2 & f2 & Hf2 & Pf2 & Sl & Eb & (Rs2 & Re2 & Rt2)).
    exists n2, f2; split; [exact Hf2|]; split; [exact Pf2|]; split; [exact Sl|].
    split; [congruence|]; split; [rewrite Rs1, Rs2, Eb; reflexivity|]; split; congruence.
  Qed.
  (** ** Confluence under interleaved orchestration *)
  Theorem kdynamic_agree ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    KDRun (@init Key Σ XC) [] ins1 γ1 rs1 -> KDRun (@init Key Σ XC) [] ins2 γ2 rs2 ->
    scomps ins1 = scomps ins2 ->
    kquiet γ1 -> kquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins1) (slab rs2 ins2) (norm γ1) (norm γ2) /\
    (forall y, select γ1 y = select γ2 y /\ tied N_eq_dec Σ xprog γ1 y = tied N_eq_dec Σ xprog γ2 y).
  Proof.
    intros R1 R2 Es Q1 Q2 NF1 NF2.
    assert (SL0 : SLInv (@init Key Σ XC)) by (split; intros; discriminate).
    pose proof (pinvw_init kdec Σ prog') as P0.
    pose proof (si_init N_eq_dec Σ xprog) as I0.
    destruct (kdrun_inv _ _ _ _ _ [] R1 kledger_init P0 SL0 I0) as (L1 & P1 & S1 & I1).
    destruct (kdrun_inv _ _ _ _ _ [] R2 kledger_init P0 SL0 I0) as (L2 & P2 & S2 & I2).
    cbn [app] in L1, L2.
    pose proof (final_norm2 N_eq_dec Σ xprog xrank Hrank kSub γ1 P1 S1 I1 Q1 NF1) as F1.
    pose proof (final_norm2 N_eq_dec Σ xprog xrank Hrank kSub γ2 P2 S2 I2 Q2 NF2) as F2.
    pose proof (fresh_norm N_eq_dec Σ xprog xrank Hrank kSub γ1 P1 I1 Q1 NF1) as Fr1.
    pose proof (fresh_norm N_eq_dec Σ xprog xrank Hrank kSub γ2 P2 I2 Q2 NF2) as Fr2.
    pose proof (si_rf N_eq_dec Σ xprog γ1 _ (tw_wf _ _ _ _ (pinv_tinv N_eq_dec Σ xprog γ1 P1)) I1 (rf2_norm N_eq_dec Σ xprog γ1)) as N1.
    pose proof (si_rf N_eq_dec Σ xprog γ2 _ (tw_wf _ _ _ _ (pinv_tinv N_eq_dec Σ xprog γ2 P2)) I2 (rf2_norm N_eq_dec Σ xprog γ2)) as N2.
    pose proof (kledger_rf γ1 _ rs1 ins1 L1 (rf_norm N_eq_dec Σ xprog γ1)) as L1'.
    pose proof (kledger_rf γ2 _ rs2 ins2 L2 (rf_norm N_eq_dec Σ xprog γ2)) as L2'.
    pose proof (proj1 (proj2 (proj1 F1))) as St1; pose proof (proj1 (proj2 (proj1 F2))) as St2.
    pose proof (proj2 (proj2 (proj1 F1))) as NF1'; pose proof (proj2 (proj2 (proj1 F2))) as NF2'.
    pose proof (kledger_rootinj _ rs1 ins1 L1' St1 NF1') as RI1.
    pose proof (kledger_rootinj _ rs2 ins2 L2' St2 NF2') as RI2.
    pose proof (kledger_match _ _ rs1 rs2 ins1 ins2 L1' L2' Es St1 NF1') as RM12.
    pose proof (kledger_match _ _ rs2 rs1 ins2 ins1 L2' L1' (eq_sym Es) St2 NF2') as RM21.
    split.
    - exact (final_agreeX N_eq_dec Σ xprog xrank Rb Hrank Hbnd Hwb HTI HCom _ _ _ _
               F1 F2 N1 N2 Fr1 Fr2 RI1 RI2 RM12 RM21).
    - intros y.
      destruct (corresp_allX N_eq_dec Σ xprog xrank Hrank Hwb _ _ _ _
                  F1 F2 N1 N2 Fr1 Fr2 RI1 RI2 RM12 RM21 (Datatypes.S Rb)) as [C12 C21].
      assert (HE : forall c', In y (xexports Σ (xprog c')) -> xrank c' < Datatypes.S Rb)
        by (intros c' _; pose proof (Hbnd c'); lia).
      destruct (select_corr N_eq_dec Σ xprog xrank _ _ _ _ _ y F1 F2 N1 N2 RI1 RI2 C12 C21 HE)
        as [Es' Et].
      unfold ScopedSpawn.norm in Es', Et.
      rewrite (select_rf N_eq_dec Σ xprog γ1 _ y (rf_norm N_eq_dec Σ xprog γ1)),
              (select_rf N_eq_dec Σ xprog γ2 _ y (rf_norm N_eq_dec Σ xprog γ2)) in Es'.
      rewrite (tied_rf N_eq_dec Σ xprog γ1 _ y (rf_norm N_eq_dec Σ xprog γ1)),
              (tied_rf N_eq_dec Σ xprog γ2 _ y (rf_norm N_eq_dec Σ xprog γ2)) in Et.
      auto.
  Qed.

  (** The same inputs, in any interleaving. *)
  Corollary kdynamic_confluence ins (γ1 γ2 : State) rs1 rs2 :
    KDRun (@init Key Σ XC) [] ins γ1 rs1 -> KDRun (@init Key Σ XC) [] ins γ2 rs2 ->
    kquiet γ1 -> kquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins) (slab rs2 ins) (norm γ1) (norm γ2) /\
    (forall y, select γ1 y = select γ2 y /\ tied N_eq_dec Σ xprog γ1 y = tied N_eq_dec Σ xprog γ2 y).
  Proof. intros R1 R2; exact (kdynamic_agree ins ins γ1 γ2 rs1 rs2 R1 R2 eq_refl). Qed.

  (** Static assembly: whatever the history, the quiet state agrees with
      that of an execution that only inserts the surviving components,
      once each, in their order of insertion. *)
  Corollary kstatic_assembly ins (γ γs : State) rs rss :
    KDRun (@init Key Σ XC) [] ins γ rs -> KDRun (@init Key Σ XC) [] (map IIns (scomps ins)) γs rss ->
    kquiet γ -> kquiet γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) (norm γ) (norm γs) /\
    (forall y, select γ y = select γs y /\ tied N_eq_dec Σ xprog γ y = tied N_eq_dec Σ xprog γs y).
  Proof.
    intros R Rs; apply (kdynamic_agree ins _ γ γs rs rss R Rs).
    rewrite scomps_static; reflexivity.
  Qed.
End ScopedDynamic.
