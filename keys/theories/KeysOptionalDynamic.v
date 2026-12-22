(** * Hygienic keys with optional dependencies: confluence under
    interleaved orchestration (keys/DESIGN.md, section 7)

    Counterpart of [ScopedDynamic.kdynamic_agree] for the composition of
    [KeysOptional.v], and of [Ext/OptDynamic.v] with keys: executions of
    [kostep] from the initial state that take orchestration inputs
    interleaved in any way with lifecycle steps, and end quiet with no
    failed fiber, agree up to renaming once the stale presences and
    selections of their Inactive roots are normalised ([onorm]), when
    their inputs leave the same surviving components in the same order;
    and every exported name is resolved alike, with the same ties.

    An input names a component of [oprog]; [kostep] inserts it with no
    optional name present ([olab]), scoped by its instance id. A root's
    presence changes when it re-chooses at a begin, so the ledger records
    only the first component of the base, with the root shape an
    insertion gives ([krec]); what a lifecycle step keeps of roots is
    [KeysOptionalSpawn.OKRootKeep], which fixes exactly that. The final
    comparison is [KeysOptionalSpawn.final_agreeO].

    Scope and hypotheses, as for [KeysOptionalSpawn.kospawn_confluence]:
    spawned and reaction components declare no optional name ([ONoOpt]).
    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic RootLedger Refiber.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress ScopedConf ScopedSpawn
  ScopedDynamic KeysOptional KeysOptionalLive KeysOptionalConf KeysOptionalSpawn.
Import ListNotations.

Section KeysOptionalDynamic.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (oprog : C -> @OComponent N Σ C).

  Local Notation CC := (@C' N C).
  Local Notation XC := (@XC N CC).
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
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation rsX := (rsX Σ oprog).
  Local Notation T := (tableK N_eq_dec Σ oprog rsX).
  Local Notation prog' := (Scoped.prog' N_eq_dec Σ T).
  Local Notation step := (Calculus.step kdec Σ prog').
  Local Notation kostep := (KeysOptional.kostep N_eq_dec Σ oprog).
  Local Notation orecomp := (KeysOptional.orecomp N_eq_dec Σ oprog).
  Local Notation select := (Scoped.select N_eq_dec Σ T).
  Local Notation SI := (SI N_eq_dec Σ T).
  Local Notation koquiet := (KeysOptionalLive.koquiet N_eq_dec Σ oprog).
  Local Notation oinst c := (oinst Σ (oprog c)).

  (** ** Hypotheses, as for [kospawn_confluence] *)
  Variable Sp : C -> C -> Prop.
  Hypothesis Sp_body : forall c T d, SpawnIn Σ d (obody Σ (oprog c) T) -> Sp c d.
  Hypothesis Sp_reacts : forall c d, In d (oreacts Σ (oprog c)) -> Sp c d.
  Variable orank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c d, OAbove Σ oprog Sp c d -> orank c < orank d.
  Hypothesis Hbnd : forall c, orank c <= Rb.
  Hypothesis Onr : OptNotReq Σ oprog.
  Hypothesis oSub : OSub Σ oprog Sp.
  Hypothesis ONoOpt : forall c d, Sp c d -> oopt Σ (oprog d) = [].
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

  Local Notation xr := (KeysOptionalSpawn.xr orank).
  Local Notation tRank := (KeysOptionalSpawn.tRank N_eq_dec Σ oprog Sp Sp_body Sp_reacts orank Hrank).
  Local Notation rank' := (fun x : XC => xr (base x)).
  Local Notation Hrank2 := (Hrank2 N_eq_dec Σ T xr tRank).
  Local Notation PInv := (PInvW kdec Σ prog').
  Local Notation SLInv := (SLInv Σ).
  Local Notation OKInv := (OKInv N_eq_dec Σ C_eq_dec oprog Sp).
  Local Notation OI := (OI N_eq_dec Σ C_eq_dec oprog Sp).
  Local Notation pinv_step :=
    (pinvw_step kdec Σ prog' rank' Hrank2 (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) HRI HCom).
  Local Notation kostep_inv :=
    (KeysOptionalSpawn.kostep_inv N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts orank Hrank Onr ONoOpt
       Hwb HUI HTI HRI HCom).
  Local Notation onorm := (onorm N_eq_dec Σ oprog).

  (** ** Executions *)
  Definition koradd (rs : list nat) (γ : State) (x : Input) : list nat :=
    match x with IIns _ => rs ++ [next γ] | _ => rs end.

  Inductive KODRun : State -> list nat -> list Input -> State -> list nat -> Prop :=
  | kodr_nil γ rs : KODRun γ rs [] γ rs
  | kodr_life γ rs ins n ℓ γ1 γ2 rs2 :
      In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = Some γ1 -> KODRun γ1 rs ins γ2 rs2 ->
      KODRun γ rs ins γ2 rs2
  | kodr_orch γ rs x ins ℓ γ1 γ2 rs2 :
      olabel rs x = Some ℓ -> kostep γ ℓ = Some γ1 -> KODRun γ1 (koradd rs γ x) ins γ2 rs2 ->
      KODRun γ rs (x :: ins) γ2 rs2.

  (** An orchestration input is a core step of [prog']. *)
  Lemma koorch_core (γ γ1 : State) rs x ℓ :
    olabel rs x = Some ℓ -> kostep γ ℓ = Some γ1 -> step γ (klab Σ T γ (olab ℓ)) = Some γ1.
  Proof.
    intros Ho H; destruct x as [c|i|i|i]; cbn [olabel] in Ho.
    - injection Ho as <-; cbn [KeysOptional.kostep olab Scoped.kstep] in H.
      destruct (taken Σ γ _); [discriminate | exact H].
    - destruct (nth_error rs i); cbn in Ho; [|discriminate]; injection Ho as <-; exact H.
    - destruct (nth_error rs i); cbn in Ho; [|discriminate]; injection Ho as <-; exact H.
    - destruct (nth_error rs i); cbn in Ho; [|discriminate]; injection Ho as <-; exact H.
  Qed.

  Lemma kolab_not_react rs x ℓ (γ : State) :
    olabel rs x = Some ℓ -> forall n i, klab Σ T γ (olab ℓ) <> OReact n i.
  Proof.
    destruct x as [c|i|i|i]; cbn; [intros [= <-]; discriminate|..];
      destruct (nth_error rs i); cbn; intros E; try discriminate; injection E as <-; discriminate.
  Qed.

  (** ** The root ledger: the first component of the base, and the shape
      an insertion gives a root. *)
  Definition krec (c : C) (x : XC) : Prop :=
    c = fst (base x) /\ scope x = [Rt (oinst c)] /\ env x = [] /\ tick x = 0.
  Local Notation KLedger := (Ledger Σ krec).

  Lemma koledger_init : KLedger (@init Key Σ XC) [] [].
  Proof. exact (ledger_init Σ krec). Qed.

  Definition Frame3 (γ γ' : State) : Prop :=
    next γ <= next γ' /\
    (forall n f', fibers γ n = None -> fibers γ' n = Some f' -> next γ <= n) /\
    (forall n f f', fibers γ n = Some f -> fibers γ' n = Some f' -> fparent f' = fparent f).

  Lemma koledger_frame (γ γ' : State) rs done :
    KLedger γ rs done -> Frame3 γ γ' -> OKRootKeep Σ γ γ' -> KLedger γ' rs done.
  Proof.
    intros L (Hnx & Hnew & Hpar) [RK1 RK2]; apply (ledger_frame Σ krec γ γ' rs done L).
    split; [exact Hnx|]; split; [exact Hnew|]; split; [exact Hpar|]; split.
    - intros m f' Hm Pm; destruct (RK1 m f' Hm Pm) as (f & Hf & Pf & B0 & S0 & E0 & T0 & Df).
      exists f; split; [exact Hf|]; split; [exact Pf|]; split; [|exact Df].
      unfold krec; intros c (-> & Rs & Re & Rt'); rewrite <- B0; split; [reflexivity|].
      split; [|split]; congruence.
    - intros m f Hm Pm Dm; destruct (RK2 m f Hm Pm Dm) as (f' & Hf' & _); exists f'; exact Hf'.
  Qed.

  (** What a lifecycle step of [kostep] may do to fibers. *)
  Lemma kostep_frame (γ γ' : State) n ℓ :
    OI γ -> In ℓ (@lifecycle_labels C n) -> kostep γ ℓ = Some γ' -> Frame3 γ γ'.
  Proof.
    intros (P & SL & OK) Hin H.
    pose proof (okinv_si N_eq_dec Σ C_eq_dec oprog Sp γ OK) as S0.
    pose proof (tw_wf _ _ _ _ (pinv_tinv N_eq_dec Σ oprog γ P)) as W.
    destruct (kostep_cases' N_eq_dec Σ oprog γ γ' ℓ H)
      as [St|[(q & f & _ & Hq & Hl & St)|(q & f & acc & w & Hq & _ & Hl & ->)]].
    - destruct (kstep_frame N_eq_dec Σ T xr tRank Hwb HUI HTI HRI HCom γ γ' n (olab ℓ)
                  P SL S0 (olab_lifecycle ℓ n Hin) St) as (A & B & C' & _).
      split; [exact A | split; [exact B | exact C']].
    - pose proof (orf2_orecomp N_eq_dec Σ oprog Sp Sp_body Sp_reacts ONoOpt γ q f
                    (pinv_tinv N_eq_dec Σ oprog γ P) Hq Hl) as R2.
      pose proof (orf2_pinv N_eq_dec Σ oprog γ _ P R2) as Pr; pose proof (orf2_sl Σ γ _ SL R2) as SLr.
      rewrite <- orecomp_with in Pr, SLr.
      pose proof (si_orecomp N_eq_dec Σ oprog Onr rsX γ q f W S0 Hq Hl) as Sr.
      assert (Hin1 : In (@LBegin C q) (lifecycle_labels q)) by (cbn; auto).
      destruct (kstep_frame N_eq_dec Σ T xr tRank Hwb HUI HTI HRI HCom _ γ' q (olab (LBegin q))
                  Pr SLr Sr (olab_lifecycle _ q Hin1) St) as (A & B & C' & _).
      assert (Fr : forall m, fibers (orecomp γ q f) m =
                     if Nat.eqb m q then Some (mkFiber Σ (ox N_eq_dec Σ oprog γ f) (fparent f) (disposed f) (life f))
                     else fibers γ m)
        by (intros m; rewrite orecomp_eq; reflexivity).
      assert (Nx : next (orecomp γ q f) = next γ) by (rewrite orecomp_eq; reflexivity).
      rewrite Nx in A, B.
      split; [exact A|]; split.
      + intros m f' Nm E; apply (B m f'); [|exact E].
        rewrite Fr; destruct (Nat.eqb_spec m q) as [->|]; [congruence | exact Nm].
      + intros m g g' Hg Hg'.
        assert (Hr : fibers (orecomp γ q f) m = Some (if Nat.eqb m q
                       then mkFiber Σ (ox N_eq_dec Σ oprog γ f) (fparent f) (disposed f) (life f) else g)).
        { rewrite Fr; destruct (Nat.eqb_spec m q) as [->|]; [reflexivity | exact Hg]. }
        rewrite (C' m _ g' Hr Hg').
        destruct (Nat.eqb_spec m q) as [->|]; [cbn; congruence | reflexivity].
    - assert (Hl' : (exists P, life f = Loading Σ P acc w) \/ life f = Active Σ acc w)
        by (destruct Hl as [(P0 & Hl & _)|(Hl & _)]; [left; exists P0; exact Hl | right; exact Hl]).
      destruct (KeysOptional.forced_core N_eq_dec Σ oprog γ q f
                  (match life f with Loading _ _ _ _ => LDivert q | _ => LLeave q end) Hq
                  (fun P0 acc' w' E => ltac:(rewrite E; reflexivity))
                  (fun acc' w' E => ltac:(rewrite E; reflexivity)) acc w Hl') as [St|St];
        exact (RootLedger.core_frame kdec Σ prog' γ _ _ W St).
  Qed.

  (** ** Orchestration steps keep the ledger *)
  Lemma koledger_orch (γ γ' : State) rs done x ℓ :
    KLedger γ rs done -> olabel rs x = Some ℓ -> kostep γ ℓ = Some γ' ->
    KLedger γ' (koradd rs γ x) (done ++ [x]).
  Proof.
    intros L Ho H.
    pose proof (koorch_core γ γ' rs x ℓ Ho H) as St.
    destruct x as [c|i|i|i]; cbn [olabel] in Ho.
    { injection Ho as <-; cbn [olab klab Calculus.step] in St.
      destruct (Calculus.conflict kdec Σ prog' γ _); [discriminate|]; injection St as <-.
      apply (ledger_insert Σ krec γ rs done c _ L).
      unfold krec; cbn; auto. }
    all: destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-;
      cbn [olab klab] in St;
      eapply (ledger_noins kdec Σ prog' krec γ γ' rs done _ i n _ L Hn); [|exact St];
      first [left; split; reflexivity | right; left; split; reflexivity | right; right; split; reflexivity].
  Qed.

  (** ** Along an execution *)
  Lemma kodrun_inv (γ γ' : State) rs ins rs' done :
    KODRun γ rs ins γ' rs' -> KLedger γ rs done -> OI γ -> KLedger γ' rs' (done ++ ins) /\ OI γ'.
  Proof.
    intros R; revert done; induction R as [γ rs|γ rs ins n ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH];
      intros done L I.
    - rewrite app_nil_r; auto.
    - destruct (kostep_inv γ γ1 n ℓ I Hl Hs) as (I1 & K1).
      exact (IH _ (koledger_frame γ γ1 rs done L (kostep_frame γ γ1 n ℓ I Hl Hs) K1) I1).
    - replace (done ++ x :: ins) with ((done ++ [x]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      destruct I as (P & SL & OK).
      pose proof (koorch_core γ γ1 rs x ℓ Ho Hs) as St.
      pose proof (okinv_step N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts Onr γ γ1 ℓ OK Hs) as OK1.
      pose proof (pinv_step γ γ1 _ (kolab_not_react rs x ℓ γ Ho) P St) as P1.
      assert (SL1 : SLInv γ1).
      2: { exact (IH _ (koledger_orch γ γ1 rs done x ℓ L Ho Hs) (conj P1 (conj SL1 OK1))). }
      destruct x as [c|i|i|i]; cbn [olabel] in Ho.
      + injection Ho as <-; exact (sl_insert_w kdec Σ prog' γ γ1 _ P SL St).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        destruct (lg_at _ _ _ _ _ L i n Hn) as [[Nn _]|(f & Hf & Pf & _)].
        * cbn [olab klab Calculus.step] in St; rewrite Nn in St; discriminate.
        * exact (sl_dispose_w kdec Σ prog' γ γ1 n f P SL Hf Pf St).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_restart kdec Σ prog' γ γ1 n SL St).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_reset kdec Σ prog' γ γ1 n SL St).
  Qed.

  (** ** Final roots *)
  Lemma koledger_orf (γ : State) F rs done :
    KLedger γ rs done -> ORF Σ γ F -> KLedger (with_fibers Σ γ F) rs done.
  Proof.
    intros L R; apply (koledger_frame γ _ rs done L); [|exact (okrk_orf Σ γ F R)].
    pose proof R as [R1 R2]; split; [reflexivity|]; split.
    - intros n f' Nn E; destruct (R1 n f' E) as (f0 & H0 & _); congruence.
    - intros n f f' Hf Hf'; destruct (R1 n f' Hf') as (f0 & H0 & _ & Ep & _); congruence.
  Qed.

  Lemma koledger_match (γ1 γ2 : State) rs1 rs2 ins1 ins2 :
    KLedger γ1 rs1 ins1 -> KLedger γ2 rs2 ins2 -> scomps ins1 = scomps ins2 ->
    settled Σ prog' γ1 -> NoFailed Σ γ1 ->
    RootsMatchO Σ (slab rs1 ins1) (slab rs2 ins2) γ1 γ2.
  Proof.
    intros L1 L2 Es St NF n f1 Hn Pn.
    destruct (final_slab Σ prog' krec γ1 rs1 ins1 n f1 L1 St NF Hn Pn) as (_ & c & Cs & (Ec1 & Rs1 & Re1 & Rt1)).
    rewrite Es in Cs.
    destruct (root_at Σ krec γ2 rs2 ins2 _ _ L2 Cs) as (n2 & f2 & Hf2 & Pf2 & Sl & (Ec2 & Rs2 & Re2 & Rt2)).
    exists n2, f2; split; [exact Hf2|]; split; [exact Pf2|]; split; [exact Sl|].
    split; [congruence|]; split; [congruence|]; split; congruence.
  Qed.

  (** ** Confluence under interleaved orchestration *)
  Theorem kodynamic_agree ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    KODRun (@init Key Σ XC) [] ins1 γ1 rs1 -> KODRun (@init Key Σ XC) [] ins2 γ2 rs2 ->
    scomps ins1 = scomps ins2 ->
    koquiet γ1 -> koquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins1) (slab rs2 ins2) (onorm γ1) (onorm γ2) /\
    (forall y, select γ1 y = select γ2 y /\ tied N_eq_dec Σ T γ1 y = tied N_eq_dec Σ T γ2 y).
  Proof.
    intros R1 R2 Es Q1 Q2 NF1 NF2.
    pose proof (ostart_init N_eq_dec Σ C_eq_dec oprog Sp) as I0.
    destruct (kodrun_inv _ _ _ _ _ [] R1 koledger_init I0) as (L1 & I1).
    destruct (kodrun_inv _ _ _ _ _ [] R2 koledger_init I0) as (L2 & I2).
    cbn [app] in L1, L2.
    pose proof (final_onorm N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts orank Hrank Onr oSub ONoOpt γ1 I1 Q1 NF1) as F1.
    pose proof (final_onorm N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts orank Hrank Onr oSub ONoOpt γ2 I2 Q2 NF2) as F2.
    pose proof (fresh_onorm N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts orank Hrank Onr oSub ONoOpt γ1 I1 Q1 NF1) as Fr1.
    pose proof (fresh_onorm N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts orank Hrank Onr oSub ONoOpt γ2 I2 Q2 NF2) as Fr2.
    pose proof (pfresh_onorm N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts orank Hrank Onr oSub γ1 I1 Q1 NF1) as Pr1.
    pose proof (pfresh_onorm N_eq_dec Σ C_eq_dec oprog Sp Sp_body Sp_reacts orank Hrank Onr oSub γ2 I2 Q2 NF2) as Pr2.
    pose proof (si_onorm N_eq_dec Σ C_eq_dec oprog Sp γ1 I1) as N1.
    pose proof (si_onorm N_eq_dec Σ C_eq_dec oprog Sp γ2 I2) as N2.
    pose proof (koledger_orf γ1 _ rs1 ins1 L1 (orf_norm N_eq_dec Σ oprog γ1)) as L1'.
    pose proof (koledger_orf γ2 _ rs2 ins2 L2 (orf_norm N_eq_dec Σ oprog γ2)) as L2'.
    pose proof (proj1 (proj2 (proj1 F1))) as St1; pose proof (proj1 (proj2 (proj1 F2))) as St2.
    pose proof (proj2 (proj2 (proj1 F1))) as NF1'; pose proof (proj2 (proj2 (proj1 F2))) as NF2'.
    pose proof (ledger_rootinj Σ prog' krec _ rs1 ins1 L1' St1 NF1') as RI1.
    pose proof (ledger_rootinj Σ prog' krec _ rs2 ins2 L2' St2 NF2') as RI2.
    pose proof (koledger_match _ _ rs1 rs2 ins1 ins2 L1' L2' Es St1 NF1') as RM12.
    pose proof (koledger_match _ _ rs2 rs1 ins2 ins1 L2' L1' (eq_sym Es) St2 NF2') as RM21.
    split.
    - exact (final_agreeO N_eq_dec Σ oprog Sp Sp_body Sp_reacts orank Rb Hrank Hbnd Hwb HTI HCom _ _ _ _
               F1 F2 N1 N2 Fr1 Fr2 Pr1 Pr2 RI1 RI2 RM12 RM21).
    - intros y.
      destruct (corresp_allO N_eq_dec Σ oprog Sp Sp_body Sp_reacts orank Hrank Hwb _ _ _ _
                  F1 F2 N1 N2 Fr1 Fr2 Pr1 Pr2 RI1 RI2 RM12 RM21 (Datatypes.S Rb)) as [C12 C21].
      assert (HE : forall c', In y (xexports Σ (T c')) -> xr c' < Datatypes.S Rb)
        by (intros c' _; pose proof (Hbnd (fst c')); unfold KeysOptionalSpawn.xr; lia).
      destruct (select_corr N_eq_dec Σ T xr _ _ _ _ _ y F1 F2 N1 N2 RI1 RI2 C12 C21 HE) as [Es' Et].
      unfold KeysOptionalSpawn.onorm in Es', Et.
      rewrite (select_orf N_eq_dec Σ oprog γ1 _ y (orf_norm N_eq_dec Σ oprog γ1)),
              (select_orf N_eq_dec Σ oprog γ2 _ y (orf_norm N_eq_dec Σ oprog γ2)) in Es'.
      rewrite (tied_orf N_eq_dec Σ oprog γ1 _ y (orf_norm N_eq_dec Σ oprog γ1)),
              (tied_orf N_eq_dec Σ oprog γ2 _ y (orf_norm N_eq_dec Σ oprog γ2)) in Et.
      auto.
  Qed.

  (** The same inputs, in any interleaving. *)
  Corollary kodynamic_confluence ins (γ1 γ2 : State) rs1 rs2 :
    KODRun (@init Key Σ XC) [] ins γ1 rs1 -> KODRun (@init Key Σ XC) [] ins γ2 rs2 ->
    koquiet γ1 -> koquiet γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins) (slab rs2 ins) (onorm γ1) (onorm γ2) /\
    (forall y, select γ1 y = select γ2 y /\ tied N_eq_dec Σ T γ1 y = tied N_eq_dec Σ T γ2 y).
  Proof. intros R1 R2; exact (kodynamic_agree ins ins γ1 γ2 rs1 rs2 R1 R2 eq_refl). Qed.

  (** Static assembly: whatever the history, the quiet state agrees with
      that of an execution that only inserts the surviving components,
      once each, in their order of insertion. *)
  Corollary kostatic_assembly ins (γ γs : State) rs rss :
    KODRun (@init Key Σ XC) [] ins γ rs -> KODRun (@init Key Σ XC) [] (map IIns (scomps ins)) γs rss ->
    koquiet γ -> koquiet γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) (onorm γ) (onorm γs) /\
    (forall y, select γ y = select γs y /\ tied N_eq_dec Σ T γ y = tied N_eq_dec Σ T γs y).
  Proof.
    intros R Rs; apply (kodynamic_agree ins _ γ γs rs rss R Rs).
    rewrite scomps_static; reflexivity.
  Qed.
End KeysOptionalDynamic.
