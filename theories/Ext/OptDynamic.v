(** * Extension 1: confluence under interleaved orchestration

    Counterpart of [Dynamic.dynamic_agree], [dynamic_confluence] and
    [static_assembly]: executions from the initial state that take
    orchestration inputs interleaved in any way with extended lifecycle
    steps, and end quiet with no failed fiber, agree up to renaming once
    their Inactive fibers' stale presence is normalised, when their inputs
    leave the same surviving base components in the same order; in any
    order, with the root labels matched through an injection
    ([xdynamic_agree_perm], the counterpart of
    [Orchestrator.dynamic_agree_perm]).

    The inputs, the root labels ([slab]) and the list lemmas are the
    core's ([Dynamic.v]). What changes:
    - The root ledger ([XLedger]) records base components: re-choosing a
      root's presence changes its component [(c, S)] but not [c].
    - Its preservation under an extended lifecycle step is proved once
      from four facts about the step ([XFrame]): the counter does not go
      down, new fibers take fresh names, parents stay, and roots stay
      ([OptSpawn.XRootKeep]). Orchestration steps follow the core's proof.
    - The invariant is [OptSpawn.XP]; an orchestration step is a core
      step, which keeps it ([OptSpawn.xp_core]).
    - The final comparison is [OptSpawn.final_agreeX]. *)

From Stdlib Require Import List PeanoNat Bool Lia Permutation FinFun.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf SpawnConf Dynamic.
From Cordis Require Import Ext.Optional Ext.OptProgress Ext.OptConfluence Ext.OptState ProjEpisode HandlerTables RootLedger Ext.OptSpawn.
Import ListNotations.

Section OptDynamic.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (xprog : C -> @XComponent K Σ C).

  Local Notation CC := (@Optional.C' K C).
  Local Notation State := (@State K Σ CC).
  Local Notation Fiber := (@Fiber K Σ CC).
  Local Notation Input := (@Input CC).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation next := (Calculus.next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation prog' := (prog' K_eq_dec Σ xprog).
  Local Notation step := (step K_eq_dec Σ prog').
  Local Notation xstep := (xstep K_eq_dec Σ xprog).
  Local Notation recomp := (recomp Σ xprog).
  Local Notation norm := (norm Σ xprog).
  Local Notation xopt c := (xopt Σ (xprog c)).
  Local Notation xprovs c := (xprovs Σ (xprog c)).

  (** ** Hypotheses, as for [xspawn_confluence] *)
  Variable xrank : C -> nat.
  Hypothesis Hrank : forall c c', XAbove Σ xprog c c' -> xrank c < xrank c'.
  (** [Hwb], [HUI], [HTI] are asked only of the operations some variant body performs. *)
  Local Notation OpUsed := (Recovery.OpUsed Σ prog').
  Hypothesis Hwb : forall a t, OpUsed a -> WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    OpUsed a -> run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    OpUsed a -> match run a t s, run a t' s with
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
  Local Notation XP := (XP K_eq_dec Σ C_eq_dec xprog).
  Local Notation SLInv := (SLInv Σ).
  Local Notation xp_core :=
    (xp_core K_eq_dec Σ C_eq_dec xprog xrank Hrank Hwb HUI HTI HRI HCom).
  Local Notation xstep_inv :=
    (xstep_inv K_eq_dec Σ C_eq_dec xprog xrank Hrank Hwb HUI HTI HRI HCom).
  Local Notation TG γ := (tblR Σ prog' (RG Σ prog' (kids K_eq_dec Σ C_eq_dec) [γ])).

  (** ** Executions *)
  Inductive XDRun : State -> list nat -> list Input -> State -> list nat -> Prop :=
  | xdr_nil γ rs : XDRun γ rs [] γ rs
  | xdr_life γ rs ins n ℓ γ1 γ2 rs2 :
      In ℓ (@lifecycle_labels C n) -> xstep γ ℓ = Some γ1 -> XDRun γ1 rs ins γ2 rs2 ->
      XDRun γ rs ins γ2 rs2
  | xdr_orch γ rs x ins ℓ γ1 γ2 rs2 :
      olabel rs x = Some ℓ -> step γ ℓ = Some γ1 -> XDRun γ1 (radd Σ rs γ x) ins γ2 rs2 ->
      XDRun γ rs (x :: ins) γ2 rs2.

  (** ** The root ledger, by base component ([RootLedger]) *)
  Definition xrec (x c : CC) : Prop := fst x = fst c.
  Local Notation XLedger := (Ledger Σ xrec).
  Local Notation core_frame := (RootLedger.core_frame K_eq_dec Σ prog').

  Lemma xledger_init : XLedger (@init K Σ CC) [] [].
  Proof. exact (ledger_init Σ xrec). Qed.
  (** What a lifecycle step may do to fibers. *)
  Definition XFrame (γ γ' : State) : Prop :=
    next γ <= next γ' /\
    (forall n f', fibers γ n = None -> fibers γ' n = Some f' -> next γ <= n) /\
    (forall n f f', fibers γ n = Some f -> fibers γ' n = Some f' -> fparent f' = fparent f) /\
    XRootKeep Σ γ γ'.

  Lemma xledger_frame (γ γ' : State) rs done :
    XLedger γ rs done -> XFrame γ γ' -> XLedger γ' rs done.
  Proof.
    intros L (Hnx & Hnew & Hpar & [RK1 RK2]); apply (ledger_frame Σ xrec γ γ' rs done L).
    split; [exact Hnx|]; split; [exact Hnew|]; split; [exact Hpar|]; split.
    - intros m f' Hm Pm; destruct (RK1 m f' Hm Pm) as (f & Hf & Pf & Ef & Df).
      exists f; split; [exact Hf|]; split; [exact Pf|]; split; [|exact Df].
      unfold xrec; intros x Ex; rewrite Ex; exact Ef.
    - intros m f Hm Pm Dm; destruct (RK2 m f Hm Pm Dm) as (f' & Hf' & _); exists f'; exact Hf'.
  Qed.
  Lemma xstep_frame (γ γ' : State) n ℓ :
    XP γ -> SLInv γ -> In ℓ (@lifecycle_labels C n) -> xstep γ ℓ = Some γ' -> XFrame γ γ'.
  Proof.
    intros P SL Hin H.
    destruct (xstep_inv γ γ' n ℓ P SL Hin H) as (_ & _ & RK).
    assert (Wx : forall γx, XP γx -> WF K_eq_dec Σ prog' γx).
    { intros γx Px; exact (proj1 (pinvB_parts K_eq_dec Σ _ _ _ γx (xp_p _ _ _ _ _ Px))). }
    pose proof (Wx γ P) as W.
    split; [|split; [|split; [|exact RK]]];
      destruct (xstep_core K_eq_dec Σ xprog γ γ' ℓ H) as [St|[(m & f & _ & Hm & Hl & St)|(m & St)]];
      try (destruct (core_frame γ γ' _ W St) as (A & B & C'); assumption).
    all: assert (Hi : is_installed (life f) = false) by (rewrite Hl; reflexivity).
    all: pose proof (xp_rf K_eq_dec Σ C_eq_dec xprog γ _ P (rf_recomp Σ xprog γ m f Hm Hi)) as Pr;
      rewrite <- recomp_with in Pr;
      destruct (core_frame _ γ' _ (Wx _ Pr) St) as (A & B & C').
    - exact A.
    - intros k f' N E; apply (B k f'); [|exact E].
      rewrite fibers_recomp; destruct (Nat.eqb_spec k m) as [->|]; [congruence | exact N].
    - intros k g g' Hg Hg'.
      destruct (fibers (recomp γ m f) k) as [g0|] eqn:E0.
      + rewrite (C' k g0 g' E0 Hg').
        rewrite fibers_recomp in E0; destruct (Nat.eqb_spec k m) as [->|].
        * injection E0 as <-; rewrite Hm in Hg; injection Hg as <-; reflexivity.
        * congruence.
      + rewrite fibers_recomp in E0; destruct (Nat.eqb_spec k m); [discriminate | congruence].
  Qed.

  (** ** Orchestration steps keep the ledger *)
  Lemma xledger_orch (γ γ' : State) rs done x ℓ :
    XLedger γ rs done -> olabel rs x = Some ℓ -> step γ ℓ = Some γ' ->
    XLedger γ' (radd Σ rs γ x) (done ++ [x]).
  Proof.
    intros L Ho H; destruct x as [c|i|i|i]; cbn [olabel] in Ho.
    { injection Ho as <-; cbn [Calculus.step] in H.
      destruct (conflict K_eq_dec Σ prog' γ c); [discriminate|]; injection H as <-.
      exact (ledger_insert Σ xrec γ rs done c c L eq_refl). }
    all: destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-;
      eapply (ledger_noins K_eq_dec Σ prog' xrec γ γ' rs done _ i n _ L Hn); [|exact H];
      first [left; split; reflexivity | right; left; split; reflexivity | right; right; split; reflexivity].
  Qed.
  (** ** Along an execution *)
  Lemma xdrun_inv (γ γ' : State) rs ins rs' done :
    XDRun γ rs ins γ' rs' -> XLedger γ rs done -> XP γ -> SLInv γ ->
    XLedger γ' rs' (done ++ ins) /\ XP γ' /\ SLInv γ'.
  Proof.
    intros R; revert done; induction R as [γ rs|γ rs ins n ℓ γ1 γ2 rs2 Hl Hs R IH|γ rs x ins ℓ γ1 γ2 rs2 Ho Hs R IH];
      intros done L P SL.
    - rewrite app_nil_r; auto.
    - destruct (xstep_inv γ γ1 n ℓ P SL Hl Hs) as (P1 & S1 & _).
      apply IH; [exact (xledger_frame γ γ1 rs done L (xstep_frame γ γ1 n ℓ P SL Hl Hs)) | exact P1 | exact S1].
    - replace (done ++ x :: ins) with ((done ++ [x]) ++ ins) by (rewrite <- app_assoc; reflexivity).
      apply IH; [exact (xledger_orch γ γ1 rs done x ℓ L Ho Hs)
                | exact (xp_core γ γ1 ℓ P (olabel_not_react rs x ℓ Ho) Hs) |].
      pose proof (pb_t _ _ _ _ _ (xp_p _ _ _ _ _ P)) as TI; pose proof (pb_s _ _ _ _ _ (xp_p _ _ _ _ _ P)) as SI.
      assert (HT : Calculus.step K_eq_dec Σ (TG γ) γ ℓ = Some γ1)
        by (rewrite step_tbl; [exact Hs | exact (olabel_not_react rs x ℓ Ho)]).
      destruct x as [c|i|i|i]; cbn [olabel] in Ho.
      + injection Ho as <-; exact (sl_insertS_w K_eq_dec Σ (TG γ) γ γ1 c SI SL HT).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        destruct (lg_at _ _ _ _ _ L i n Hn) as [[N _]|(f & Hf & Pf & _)].
        * cbn [Calculus.step] in Hs; rewrite N in Hs; discriminate.
        * exact (sl_disposeS_w K_eq_dec Σ (TG γ) γ γ1 n f TI SL Hf Pf HT).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_restart K_eq_dec Σ prog' γ γ1 n SL Hs).
      + destruct (nth_error rs i) as [n|] eqn:Hn; cbn in Ho; [|discriminate]; injection Ho as <-.
        exact (sl_reset K_eq_dec Σ prog' γ γ1 n SL Hs).
  Qed.

  (** ** Final roots *)
  Lemma xledger_rf (γ : State) F rs done : XLedger γ rs done -> RF Σ γ F -> XLedger (with_fibers Σ γ F) rs done.
  Proof.
    intros L R; apply (xledger_frame γ _ rs done L).
    pose proof R as [R1 R2]; split; [reflexivity|]; split; [|split; [|exact (xrk_rf Σ γ F R)]].
    - intros n f' N E; destruct (R1 n f' E) as (f0 & H0 & _); congruence.
    - intros n f f' Hf Hf'; destruct (R1 n f' Hf') as (f0 & H0 & _ & Ep & _); congruence.
  Qed.

  Definition xscomps (ins : list Input) : list C := map fst (scomps ins).

  Lemma map_nth_error_inv {A B} (g : A -> B) l i y :
    nth_error (map g l) i = Some y -> exists x, nth_error l i = Some x /\ g x = y.
  Proof.
    rewrite nth_error_map; destruct (nth_error l i) as [x|]; cbn; [intros [= <-]; eauto | discriminate].
  Qed.

  Lemma xfinal_slab (γ : State) rs ins n f :
    XLedger γ rs ins -> settled Σ prog' γ -> NoFailed Σ γ ->
    fibers γ n = Some f -> fparent f = None ->
    nth_error (sroots rs ins) (slab rs ins n) = Some n /\
    nth_error (xscomps ins) (slab rs ins n) = Some (fst (fcomp f)).
  Proof.
    intros L St NF Hn Pn; destruct (final_slab Σ prog' xrec γ rs ins n f L St NF Hn Pn) as (A & x & Cs & R).
    split; [exact A|]; exact (eq_trans (map_nth_error fst _ _ Cs) (f_equal Some R)).
  Qed.

  (** Every surviving base component is a root's, at its label. *)
  Lemma xroot_at (γ : State) rs ins p c :
    XLedger γ rs ins -> nth_error (xscomps ins) p = Some c ->
    exists n f, fibers γ n = Some f /\ fparent f = None /\ slab rs ins n = p /\ fst (fcomp f) = c.
  Proof.
    intros L Cs; unfold xscomps in Cs; apply map_nth_error_inv in Cs as (x & Cs & <-).
    destruct (root_at Σ xrec γ rs ins p x L Cs) as (n & f & Hf & Pf & Sl & R).
    exists n, f; split; [exact Hf|]; split; [exact Pf|]; split; [exact Sl | symmetry; exact R].
  Qed.
  Lemma xledger_rootinj (γ : State) rs ins :
    XLedger γ rs ins -> settled Σ prog' γ -> NoFailed Σ γ -> RootInj Σ (slab rs ins) γ.
  Proof. exact (ledger_rootinj Σ prog' xrec γ rs ins). Qed.
  Lemma xledger_match (γ1 γ2 : State) rs1 rs2 ins1 ins2 :
    XLedger γ1 rs1 ins1 -> XLedger γ2 rs2 ins2 -> xscomps ins1 = xscomps ins2 ->
    settled Σ prog' γ1 -> NoFailed Σ γ1 ->
    RootsMatchX Σ (slab rs1 ins1) (slab rs2 ins2) γ1 γ2.
  Proof.
    intros L1 L2 Es St NF n f1 Hn Pn.
    destruct (xfinal_slab γ1 rs1 ins1 n f1 L1 St NF Hn Pn) as (_ & Cs); rewrite Es in Cs.
    destruct (xroot_at γ2 rs2 ins2 _ _ L2 Cs) as (n2 & f2 & Hf2 & Pf2 & Sl & Cf).
    exists n2, f2; auto.
  Qed.
  (** ** Confluence under interleaved orchestration *)

  Theorem xdynamic_agree ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    XDRun (@init K Σ CC) [] ins1 γ1 rs1 -> XDRun (@init K Σ CC) [] ins2 γ2 rs2 ->
    xscomps ins1 = xscomps ins2 ->
    xquiet K_eq_dec Σ xprog γ1 -> xquiet K_eq_dec Σ xprog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins1) (slab rs2 ins2) (norm γ1) (norm γ2).
  Proof.
    intros R1 R2 Es Q1 Q2 NF1 NF2.
    assert (SL0 : SLInv (@init K Σ CC)) by (split; intros; discriminate).
    pose proof (xp_init K_eq_dec Σ C_eq_dec xprog) as P0.
    destruct (xdrun_inv _ _ _ _ _ [] R1 xledger_init P0 SL0) as (L1 & P1 & S1).
    destruct (xdrun_inv _ _ _ _ _ [] R2 xledger_init P0 SL0) as (L2 & P2 & S2).
    cbn [app] in L1, L2.
    destruct (final_norm K_eq_dec Σ C_eq_dec xprog xrank Hrank γ1 P1 S1 Q1 NF1) as (P1' & S1' & St1 & NF1').
    destruct (final_norm K_eq_dec Σ C_eq_dec xprog xrank Hrank γ2 P2 S2 Q2 NF2) as (P2' & S2' & St2 & NF2').
    pose proof (fresh_norm K_eq_dec Σ C_eq_dec xprog xrank Hrank γ1 P1 Q1 NF1) as Fr1.
    pose proof (fresh_norm K_eq_dec Σ C_eq_dec xprog xrank Hrank γ2 P2 Q2 NF2) as Fr2.
    pose proof (xledger_rf γ1 _ rs1 ins1 L1 (rf_norm Σ xprog γ1)) as L1'.
    pose proof (xledger_rf γ2 _ rs2 ins2 L2 (rf_norm Σ xprog γ2)) as L2'.
    apply (final_agreeX K_eq_dec Σ C_eq_dec xprog xrank Hrank Hwb HTI HCom); try assumption.
    - exact (xledger_rootinj _ rs1 ins1 L1' St1 NF1').
    - exact (xledger_rootinj _ rs2 ins2 L2' St2 NF2').
    - exact (xledger_match _ _ rs1 rs2 ins1 ins2 L1' L2' Es St1 NF1').
    - exact (xledger_match _ _ rs2 rs1 ins2 ins1 L2' L1' (eq_sym Es) St2 NF2').
  Qed.

  (** The same inputs, in any interleaving. *)
  Corollary xdynamic_confluence ins (γ1 γ2 : State) rs1 rs2 :
    XDRun (@init K Σ CC) [] ins γ1 rs1 -> XDRun (@init K Σ CC) [] ins γ2 rs2 ->
    xquiet K_eq_dec Σ xprog γ1 -> xquiet K_eq_dec Σ xprog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    AgreeL Σ (slab rs1 ins) (slab rs2 ins) (norm γ1) (norm γ2).
  Proof. intros R1 R2; exact (xdynamic_agree ins ins γ1 γ2 rs1 rs2 R1 R2 eq_refl). Qed.

  (** Static assembly: whatever the history, the quiet state agrees with
      that of an execution that only inserts the surviving components,
      once each, in their order of insertion. *)
  Corollary xstatic_assembly ins (γ γs : State) rs rss :
    XDRun (@init K Σ CC) [] ins γ rs -> XDRun (@init K Σ CC) [] (map IIns (scomps ins)) γs rss ->
    xquiet K_eq_dec Σ xprog γ -> xquiet K_eq_dec Σ xprog γs -> NoFailed Σ γ -> NoFailed Σ γs ->
    AgreeL Σ (slab rs ins) (slab rss (map IIns (scomps ins))) (norm γ) (norm γs).
  Proof.
    intros R Rs; apply (xdynamic_agree ins _ γ γs rs rss R Rs).
    unfold xscomps; rewrite scomps_static; reflexivity.
  Qed.

  (** ** Up to a permutation of the surviving base components *)

  (** Counterpart of [Orchestrator.dynamic_agree_perm]: the surviving base
      components need only be a permutation of each other; the root labels
      then correspond through an injection [π]. *)
  Theorem xdynamic_agree_perm ins1 ins2 (γ1 γ2 : State) rs1 rs2 :
    XDRun (@init K Σ CC) [] ins1 γ1 rs1 -> XDRun (@init K Σ CC) [] ins2 γ2 rs2 ->
    Permutation (xscomps ins1) (xscomps ins2) ->
    xquiet K_eq_dec Σ xprog γ1 -> xquiet K_eq_dec Σ xprog γ2 -> NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    exists π : nat -> nat, (forall x y, π x = π y -> x = y) /\
      AgreeL Σ (slab rs1 ins1) (fun n => π (slab rs2 ins2 n)) (norm γ1) (norm γ2).
  Proof.
    intros R1 R2 SO Q1 Q2 NF1 NF2.
    apply Permutation_nth_error_bis in SO as (π & Inj & Bf & Hπ).
    exists π; split; [exact Inj|].
    assert (SL0 : SLInv (@init K Σ CC)) by (split; intros; discriminate).
    pose proof (xp_init K_eq_dec Σ C_eq_dec xprog) as P0.
    destruct (xdrun_inv _ _ _ _ _ [] R1 xledger_init P0 SL0) as (L1 & P1 & S1).
    destruct (xdrun_inv _ _ _ _ _ [] R2 xledger_init P0 SL0) as (L2 & P2 & S2).
    cbn [app] in L1, L2.
    destruct (final_norm K_eq_dec Σ C_eq_dec xprog xrank Hrank γ1 P1 S1 Q1 NF1) as (P1' & S1' & St1 & NF1').
    destruct (final_norm K_eq_dec Σ C_eq_dec xprog xrank Hrank γ2 P2 S2 Q2 NF2) as (P2' & S2' & St2 & NF2').
    pose proof (fresh_norm K_eq_dec Σ C_eq_dec xprog xrank Hrank γ1 P1 Q1 NF1) as Fr1.
    pose proof (fresh_norm K_eq_dec Σ C_eq_dec xprog xrank Hrank γ2 P2 Q2 NF2) as Fr2.
    pose proof (xledger_rf γ1 _ rs1 ins1 L1 (rf_norm Σ xprog γ1)) as L1'.
    pose proof (xledger_rf γ2 _ rs2 ins2 L2 (rf_norm Σ xprog γ2)) as L2'.
    assert (Sur : bSurjective (length (xscomps ins1)) π)
      by (apply (bInjective_bSurjective Bf); intros x y _ _ E; exact (Inj x y E)).
    apply (final_agreeX K_eq_dec Σ C_eq_dec xprog xrank Hrank Hwb HTI HCom); try assumption.
    - exact (xledger_rootinj _ rs1 ins1 L1' St1 NF1').
    - intros n n' f f' Hn Pn Hn' Pn' E.
      exact (xledger_rootinj _ rs2 ins2 L2' St2 NF2' n n' f f' Hn Pn Hn' Pn' (Inj _ _ E)).
    - intros n1 f1 Hn1 Pn1.
      destruct (xfinal_slab _ rs1 ins1 n1 f1 L1' St1 NF1' Hn1 Pn1) as (_ & Cs1).
      assert (Hp : slab rs1 ins1 n1 < length (xscomps ins1)) by (apply nth_error_Some; congruence).
      destruct (Sur _ Hp) as (q & Hq & Eq).
      assert (Cs2 : nth_error (xscomps ins2) q = Some (fst (fcomp f1))) by (rewrite Hπ, Eq; exact Cs1).
      destruct (xroot_at _ rs2 ins2 q _ L2' Cs2) as (n2 & f2 & Hf2 & Pf2 & Sl2 & Cf2).
      exists n2, f2; split; [exact Hf2|]; split; [exact Pf2|]; split; [rewrite Sl2; exact Eq | exact Cf2].
    - intros n2 f2 Hn2 Pn2.
      destruct (xfinal_slab _ rs2 ins2 n2 f2 L2' St2 NF2' Hn2 Pn2) as (_ & Cs2).
      rewrite Hπ in Cs2.
      destruct (xroot_at _ rs1 ins1 _ _ L1' Cs2) as (n1 & f1 & Hf1 & Pf1 & Sl1 & Cf1).
      exists n1, f1; split; [exact Hf1|]; split; [exact Pf1|]; split; [exact Sl1 | exact Cf1].
  Qed.
End OptDynamic.
