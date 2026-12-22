(** * Substitutability for optional dependencies with failures scoped to
      the view (docs/properties/PROPERTIES.md, P1)

    [OptionalViewFail.ovstep] is the optional calculus ([Ext/Optional.v])
    with the view-scoped failures of [ViewFail.v]: [L-Unloaded] records
    the view a fiber unloads from, and [VClear] clears a failure when the
    view the fiber would choose at its next Begin ([OptTermination.bt])
    differs from the recorded one.

    Two tables related row by row as in [Ext/SubstOptional.v] ([XCompS])
    have executions that correspond both ways ([ovsubst], [ovsubst_back]).
    The relation is [SubstSkip.Rel] plus [SubstVF.FR]: recorded views of
    corresponding fibers correspond under the renaming.

    - [VCore], other than [L-Unloaded]: [SubstOptional.xstep_sim]; no view
      is recorded, and fibers new on one side are new on the other
      ([fr_x]).
    - [L-Unloaded]: the core [SubstSkip.unloaded_stepV]; the right side's
      catch-up steps are [L-Undo]s, which the optional calculus takes as
      the core does.
    - [VClear]: the view chosen at the next Begin is the core target after
      re-choosing presence ([OptTermination.bt_recomp]), so it corresponds
      on the two sides ([SubstOptional.recomp_S], [SubstSkip.target_is_S]);
      both sides clear together ([clear_S]). *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus SubstSkip.
From Cordis Require Preservation Optional OptTermination SubstOptional.
From CordisErr Require Import ViewFail SubstVF.
From CordisErr Require OptionalViewFail.
Import ListNotations.

Section OVSim.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (xprog1 xprog2 : C -> @Optional.XComponent K Σ C)
          (Hx : forall c, SubstOptional.XCompS K_eq_dec Σ R O G (xprog1 c) (xprog2 c)).

  Local Notation C' := (@Optional.C' K C).
  Local Notation State := (@State K Σ C').
  Local Notation VState := (@VState K Σ C').
  Local Notation VLabel := (@VLabel C).
  Local Notation P xp := (Optional.prog' K_eq_dec Σ xp).
  Local Notation prog1 := (Optional.prog' K_eq_dec Σ xprog1).
  Local Notation prog2 := (Optional.prog' K_eq_dec Σ xprog2).
  Local Notation Rel := (Rel Σ R O G prog1).
  Local Notation xstep xp := (Optional.xstep K_eq_dec Σ xp).
  Local Notation xrun xp := (Optional.xrun K_eq_dec Σ xp).
  Local Notation ovstep xp := (OptionalViewFail.ovstep K_eq_dec Σ xp).
  Local Notation ovrun xp := (OptionalViewFail.ovrun K_eq_dec Σ xp).
  Local Notation WF xp := (Preservation.WF K_eq_dec Σ (Optional.prog' K_eq_dec Σ xp)).
  Local Notation run xp := (run_labels K_eq_dec Σ (Optional.prog' K_eq_dec Σ xp)).

  Lemma Hcat : forall x, CompS Σ R O G (prog1 x) (prog2 x).
  Proof. exact (SubstOptional.Hcat K_eq_dec Σ R O G xprog1 xprog2 Hx). Qed.

  (** ** The relation and the side invariant *)
  Definition OVRel (β : nat -> nat -> Prop) (vs1 vs2 : VState) : Prop :=
    Rel β (vcore Σ vs1) (vcore Σ vs2) /\ FR Σ β (vcore Σ vs1) (fview Σ vs1) (fview Σ vs2).

  Definition OVI xp (vs : VState) : Prop := WF xp (vcore Σ vs) /\ FDom Σ vs.

  (** Fibers a step adds are named at or above the counter. *)
  Definition New (γ γ' : State) : Prop :=
    next Σ γ <= next Σ γ' /\ forall m f, fibers Σ γ m = None -> fibers Σ γ' m = Some f -> next Σ γ <= m.

  Lemma new_run xp (γ γ' : State) ls : WF xp γ -> run xp γ ls = Some γ' -> New γ γ'.
  Proof.
    intros W Hr; split; [exact (run_next K_eq_dec Σ _ _ _ _ Hr)|].
    intros m f E E'; exact (run_new K_eq_dec Σ _ _ _ _ m f W Hr E E').
  Qed.

  Lemma new_trans (γ γm γ' : State) : New γ γm -> New γm γ' -> New γ γ'.
  Proof.
    intros [N1 F1] [N2 F2]; split; [lia|].
    intros m f E E'; destruct (fibers Σ γm m) as [g|] eqn:Em.
    - exact (F1 m g E Em).
    - pose proof (F2 m f Em E'); lia.
  Qed.

  Lemma xstep_new xp (γ γ' : State) ℓ : WF xp γ -> xstep xp γ ℓ = Some γ' -> New γ γ'.
  Proof.
    intros W Hs; destruct (Optional.xstep_core K_eq_dec Σ xp γ γ' ℓ Hs) as [S|[(n & f & _ & Hn & Hl & S)|(n & S)]].
    - apply (new_run xp γ γ' [(@Optional.xlab K C) ℓ] W); cbn [run_labels]; rewrite S; reflexivity.
    - assert (Wr : WF xp (Optional.recomp Σ xp γ n f)).
      { apply Optional.wf_recomp; auto; rewrite Hl; reflexivity. }
      destruct (new_run xp _ γ' [LBegin n] Wr) as [N F]; [cbn [run_labels]; rewrite S; reflexivity|].
      split; [exact N|]; intros m g E E'; apply (F m g); [|exact E'].
      unfold Optional.recomp, set_fiber, with_fibers; cbn [Calculus.fibers]; unfold fupd.
      destruct (Nat.eqb_spec m n) as [->|]; [congruence | exact E].
    - apply (new_run xp γ γ' [ORestart n] W); cbn [run_labels]; rewrite S; reflexivity.
  Qed.

  Lemma xrun_new xp ls : forall (γ γ' : State), WF xp γ -> xrun xp γ ls = Some γ' -> New γ γ'.
  Proof.
    induction ls as [|ℓ ls IH]; intros γ γ' W Hr; cbn [Optional.xrun] in Hr.
    - injection Hr as <-; split; [lia | intros m f E E'; congruence].
    - destruct (xstep xp γ ℓ) as [γm|] eqn:Hs; [|discriminate].
      apply (new_trans γ γm γ'); [exact (xstep_new xp γ γm ℓ W Hs)|].
      apply IH; [exact (Optional.xpreservation K_eq_dec Σ xp _ _ _ W Hs) | exact Hr].
  Qed.

  (** [SubstVF.fr_step], with the fibers each side adds given by [New]. *)
  Lemma fr_x β β' (vs1 vs2 : VState) γ1' γ2' :
    FDom Σ vs1 -> FDom Σ vs2 -> Rel β (vcore Σ vs1) (vcore Σ vs2) ->
    FR Σ β (vcore Σ vs1) (fview Σ vs1) (fview Σ vs2) ->
    Incl β β' -> Rel β' γ1' γ2' -> New (vcore Σ vs1) γ1' -> New (vcore Σ vs2) γ2' ->
    FR Σ β' γ1' (fview Σ vs1) (fview Σ vs2).
  Proof.
    intros D1 D2 H HF I H' [_ R1] [_ R2] n m f Hnm E'.
    destruct (fibers Σ (vcore Σ vs1) n) as [f0|] eqn:E0.
    - destruct (r_dom1 _ _ _ _ _ _ _ _ H _ _ E0) as [m0 Hm0].
      pose proof (r_fun _ _ _ _ _ _ _ _ H' _ _ _ Hnm (I _ _ Hm0)) as ->.
      pose proof (HF n m0 f0 Hm0 E0) as Hv.
      destruct (fview Σ vs1 n), (fview Σ vs2 m0); cbn in Hv |- *; auto; eapply viewr_mono; eauto.
    - pose proof (R1 _ _ E0 E') as Hn1.
      pose proof (r_fib _ _ _ _ _ _ _ _ H' _ _ Hnm) as Hf; rewrite E' in Hf.
      destruct (fibers Σ γ2' m) as [f2'|] eqn:E2'; cbn in Hf; [|contradiction].
      assert (E2 : fibers Σ (vcore Σ vs2) m = None).
      { destruct (fibers Σ (vcore Σ vs2) m) as [f2|] eqn:E2; [exfalso|reflexivity].
        destruct (r_dom2 _ _ _ _ _ _ _ _ H _ _ E2) as [n0 Hn0].
        pose proof (r_inj _ _ _ _ _ _ _ _ H' _ _ _ (I _ _ Hn0) Hnm) as ->.
        pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hn0) as Hf0; rewrite E0, E2 in Hf0; exact Hf0. }
      pose proof (R2 _ _ E2 E2') as Hn2.
      destruct (fview Σ vs1 n) as [w1|] eqn:F1; [pose proof (D1 _ _ F1); lia|].
      destruct (fview Σ vs2 m) as [w2|] eqn:F2; [pose proof (D2 _ _ F2); lia|].
      exact Logic.I.
  Qed.

  Lemma ovstep_plain xp (γ : State) F ℓ : NotUnl ℓ ->
    ovstep xp (mkV Σ γ F) (VCore ℓ) =
    match xstep xp γ ℓ with Some γ' => Some (mkV Σ γ' F) | None => None end.
  Proof. intros N; destruct ℓ; try reflexivity; exfalso; exact (N _ eq_refl). Qed.

  Lemma ovrun_plain xp (γ γ' : State) F ls : Forall NotUnl ls -> xrun xp γ ls = Some γ' ->
    ovrun xp (mkV Σ γ F) (map VCore ls) = Some (mkV Σ γ' F).
  Proof.
    intros Hn; revert γ; induction Hn as [|ℓ ls Nℓ _ IH]; intros γ Hr; cbn [Optional.xrun] in Hr.
    - injection Hr as <-; reflexivity.
    - cbn [map OptionalViewFail.ovrun]; rewrite ovstep_plain by exact Nℓ.
      destruct (xstep xp γ ℓ) as [γm|]; [apply IH; exact Hr | discriminate].
  Qed.

  Lemma ovrun_app xp (vs : VState) l1 l2 :
    ovrun xp vs (l1 ++ l2) = match ovrun xp vs l1 with Some vs' => ovrun xp vs' l2 | None => None end.
  Proof.
    revert vs; induction l1 as [|ℓ l1 IH]; intros vs; cbn [OptionalViewFail.ovrun app]; [reflexivity|].
    destruct (ovstep xp vs ℓ); [apply IH | reflexivity].
  Qed.

  (** A run of core [L-Undo]s is a run of the optional calculus. *)
  Lemma xrun_undo xp (γ : State) ls :
    Forall (fun ℓ => exists x, ℓ = LUndo x) ls ->
    xrun xp γ (map (@SubstOptional.unx K C) ls) = run xp γ ls.
  Proof.
    intros Hu; revert γ; induction Hu as [|ℓ ls [x ->] _ IH]; intros γ; [reflexivity|].
    cbn [map SubstOptional.unx Optional.xrun run_labels Optional.xstep Optional.xlab].
    destruct (step K_eq_dec Σ _ γ (LUndo x)); [apply IH | reflexivity].
  Qed.

  (** Every step of the combined calculus is an optional step of the core
      state; only [L-Unloaded] records a view, for a present fiber. *)
  Lemma ovstep_x xp (vs vs' : VState) ℓ : ovstep xp vs ℓ = Some vs' ->
    exists ℓc, xstep xp (vcore Σ vs) ℓc = Some (vcore Σ vs') /\
      forall m w, fview Σ vs' m = Some w -> fview Σ vs m = Some w \/ exists f, fibers Σ (vcore Σ vs) m = Some f.
  Proof.
    destruct vs as [γ F]; destruct ℓ as [ℓ|n]; intros Hs.
    - destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n];
        try (rewrite (ovstep_plain xp γ F) in Hs by (intros q; discriminate);
             destruct (xstep xp γ _) as [γ'|] eqn:S; [|discriminate]; injection Hs as <-;
             eexists; split; [exact S | intros m w Hm; left; exact Hm]).
      cbn [OptionalViewFail.ovstep vcore fview] in Hs.
      destruct (xstep xp γ (LUnloaded n)) as [γ'|] eqn:S; [|discriminate]; injection Hs as <-.
      exists (LUnloaded n); split; [exact S|]; intros m w Hm; cbn [fview] in Hm |- *.
      unfold vupd in Hm; destruct (Nat.eqb_spec m n) as [->|]; [right | left; exact Hm].
      cbn [vcore]; cbn [Optional.xstep Optional.xlab Calculus.step] in S.
      destruct (fibers Σ γ n) as [f|]; [exists f; reflexivity | discriminate].
    - cbn [OptionalViewFail.ovstep] in Hs.
      destruct (OptionalViewFail.clear_failure_uses_optional_reset K_eq_dec Σ xp _ _ _ Hs) as (S & EF & _).
      exists (OReset n); split; [exact S|]; intros m w Hm; left; rewrite <- EF; exact Hm.
  Qed.

  Lemma ovi_step xp (vs vs' : VState) ℓ : OVI xp vs -> ovstep xp vs ℓ = Some vs' -> OVI xp vs'.
  Proof.
    intros [W D] Hs; destruct (ovstep_x xp vs vs' ℓ Hs) as (ℓc & S & Hf).
    pose proof (xstep_new xp _ _ _ W S) as [Nn _].
    split; [exact (Optional.xpreservation K_eq_dec Σ xp _ _ _ W S)|].
    intros m w Hm; destruct (Hf m w Hm) as [Hm'|(f & E)].
    - pose proof (D _ _ Hm'); lia.
    - pose proof (Preservation.wf_names _ _ _ _ W _ _ E); lia.
  Qed.

  Lemma ovi_run xp (vs vs' : VState) ls : OVI xp vs -> ovrun xp vs ls = Some vs' -> OVI xp vs'.
  Proof.
    revert vs; induction ls as [|ℓ ls IH]; intros vs V Hr; cbn [OptionalViewFail.ovrun] in Hr;
      [injection Hr as <-; exact V|].
    destruct (ovstep xp vs ℓ) as [vx|] eqn:Hs; [|discriminate]; exact (IH _ (ovi_step _ _ _ _ V Hs) Hr).
  Qed.

  (** ** The clear guard agrees *)
  Lemma view_matches_target (γ : State) n w :
    OptionalViewFail.view_matches K_eq_dec (target Σ prog1 γ n) w = target_is K_eq_dec Σ prog1 γ n w.
  Proof. unfold OptionalViewFail.view_matches, target_is; destruct (target Σ _ γ n); reflexivity. Qed.

  Lemma view_matches_target2 (γ : State) n w :
    OptionalViewFail.view_matches K_eq_dec (target Σ prog2 γ n) w = target_is K_eq_dec Σ prog2 γ n w.
  Proof. unfold OptionalViewFail.view_matches, target_is; destruct (target Σ _ γ n); reflexivity. Qed.

  Lemma clear_S β (γ1 γ2 : State) n m f1 f2 w1 w2 : Rel β γ1 γ2 -> β n m ->
    fibers Σ γ1 n = Some f1 -> fibers Σ γ2 m = Some f2 -> is_installed Σ (life Σ f1) = false ->
    ViewR β w1 w2 ->
    OptionalViewFail.view_matches K_eq_dec (OptTermination.bt K_eq_dec Σ xprog1 γ1 n) w1 =
    OptionalViewFail.view_matches K_eq_dec (OptTermination.bt K_eq_dec Σ xprog2 γ2 m) w2.
  Proof.
    intros H Hm E1 E2 Hi Hw.
    rewrite <- (OptTermination.bt_recomp K_eq_dec Σ xprog1 γ1 n f1 E1),
            <- (OptTermination.bt_recomp K_eq_dec Σ xprog2 γ2 m f2 E2).
    rewrite view_matches_target, view_matches_target2.
    apply (target_is_S K_eq_dec Σ R O G prog1 prog2 β); [|exact Hcat | exact Hm | exact Hw].
    exact (SubstOptional.recomp_S K_eq_dec Σ R O G xprog1 xprog2 Hx β γ1 γ2 n m f1 f2 H Hm E1 E2 Hi).
  Qed.

  (** ** One step *)
  Definition OVSim (β : nat -> nat -> Prop) (vs1' vs2 : VState) (ℓ1 : VLabel) : Prop :=
    exists β' ls vs2', Incl β β' /\ Forall VInternal ls /\ OVRel β' vs1' vs2' /\
      ((VInternal ℓ1 /\ ovrun xprog2 vs2 ls = Some vs2') \/
       (exists ℓ2, VLabelR β' ℓ1 ℓ2 /\ ovrun xprog2 vs2 (ls ++ [ℓ2]) = Some vs2')).

  Lemma incl_refl' β : Incl β β.
  Proof. intros a b h; exact h. Qed.

  Theorem ovstep_sim β (vs1 vs2 vs1' : VState) ℓ : OVI xprog1 vs1 -> OVI xprog2 vs2 -> OVRel β vs1 vs2 ->
    ovstep xprog1 vs1 ℓ = Some vs1' -> OVSim β vs1' vs2 ℓ.
  Proof.
    intros V1 V2 [H HF] Hs; pose proof V1 as [W1 D1]; pose proof V2 as [W2 D2].
    destruct vs1 as [γ1 F1], vs2 as [γ2 F2]; cbn [vcore fview] in *.
    destruct ℓ as [ℓ|n].
    - assert (Gen : NotUnl ℓ -> OVSim β vs1' (mkV Σ γ2 F2) (VCore ℓ)).
      { intros N; rewrite (ovstep_plain xprog1 _ _ ℓ N) in Hs.
        destruct (xstep xprog1 γ1 ℓ) as [γ1'|] eqn:S1; [|discriminate]; injection Hs as <-.
        destruct (SubstOptional.xstep_sim K_eq_dec Σ R O G xprog1 xprog2 Hx β γ1 γ2 γ1' ℓ W1 W2 H S1)
          as (β' & ls & γ2' & I & Hls & H' & Hc).
        assert (Hxs : exists lsx, Forall NotUnl lsx /\ xrun xprog2 γ2 lsx = Some γ2' /\
                  ((Internal ℓ /\ lsx = ls) \/ exists ℓ2, LabelR β' ℓ ℓ2 /\ lsx = ls ++ [ℓ2])).
        { destruct Hc as [[Hi Hc]|(ℓ2 & HL & Hc)].
          - exists ls; split; [eapply Forall_impl; [apply internal_notunl | exact Hls]|]; split; [exact Hc|].
            left; split; [exact Hi | reflexivity].
          - exists (ls ++ [ℓ2]); split; [|split; [exact Hc | right; exists ℓ2; split; [exact HL | reflexivity]]].
            apply Forall_app; split; [eapply Forall_impl; [apply internal_notunl | exact Hls]|].
            constructor; [|constructor]; intros m ->.
            destruct ℓ; cbn in HL; try contradiction; exact (N _ eq_refl). }
        destruct Hxs as (lsx & Fx & Rx & Hk).
        exists β', (map VCore ls), (mkV Σ γ2' F2); split; [exact I|]; split; [exact (vinternal_map _ Hls)|].
        split.
        { split; [exact H'|].
          apply (fr_x β β' (mkV Σ γ1 F1) (mkV Σ γ2 F2) γ1' γ2' D1 D2 H HF I H').
          - apply (xrun_new xprog1 [ℓ] γ1 γ1' W1); cbn [Optional.xrun]; rewrite S1; reflexivity.
          - exact (xrun_new xprog2 lsx γ2 γ2' W2 Rx). }
        destruct Hk as [[Hi ->]|(ℓ2 & HL & ->)].
        - left; split; [exists ℓ; split; [reflexivity | exact Hi]|].
          exact (ovrun_plain xprog2 γ2 γ2' F2 ls Fx Rx).
        - right; exists (VCore ℓ2); split; [exact HL|].
          replace (map VCore ls ++ [VCore ℓ2]) with (map (VCore (C := C)) (ls ++ [ℓ2])) by (rewrite map_app; reflexivity).
          exact (ovrun_plain xprog2 γ2 γ2' F2 _ Fx Rx). }
      destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; try (apply Gen; intros m; discriminate).
      (* L-Unloaded *)
      cbn [OptionalViewFail.ovstep vcore fview Optional.xstep Optional.xlab] in Hs.
      destruct (step K_eq_dec Σ prog1 γ1 (LUnloaded n)) as [γ1'|] eqn:S1; [|discriminate]; injection Hs as <-.
      pose proof S1 as S1'; cbn [step] in S1'.
      destruct (fibers Σ γ1 n) as [f1|] eqn:E1; [|discriminate].
      destruct (life Σ f1) as [z0|P0 a w|a w|[|u a] w1 z] eqn:L1; try discriminate.
      assert (U1 : unloading_view Σ γ1 n = Some w1) by (unfold unloading_view; rewrite E1, L1; reflexivity).
      destruct (unloaded_stepV K_eq_dec Σ R O G prog1 prog2 β γ1 γ2 n f1 w1 z γ1' W2 H E1 L1 S1)
        as (m & f2 & A2 & w2 & Hm & E2 & L2 & Hw & (ls & γ2a & γ2' & f2a & z' & Hls & Ra & Ea & La & S2 & H' & Hu)).
      assert (U2 : unloading_view Σ γ2a m = Some w2) by (unfold unloading_view; rewrite Ea, La; reflexivity).
      assert (Xa : xrun xprog2 γ2 (map (@SubstOptional.unx K C) ls) = Some γ2a) by (rewrite xrun_undo; auto).
      assert (Nu : Forall NotUnl (map (@SubstOptional.unx K C) ls)).
      { apply Forall_map; eapply Forall_impl; [|exact Hu]; intros a0 [x ->] q; discriminate. }
      assert (Iu : Forall VInternal (map VCore (map (@SubstOptional.unx K C) ls))).
      { apply vinternal_map, Forall_map; eapply Forall_impl; [|exact Hu]; intros a0 [x ->]; exists x; right; reflexivity. }
      exists β, (map VCore (map (@SubstOptional.unx K C) ls)), (mkV Σ γ2' (vupd F2 m (unloading_view Σ γ2a m))).
      split; [apply incl_refl'|]; split; [exact Iu|]; split.
      + split; [exact H'|]; cbn [vcore fview]; rewrite U1, U2.
        apply (fr_upd Σ R O G prog1 β γ1' γ2'); [exact H' | | exact Hm | exact Hw].
        apply (fr_x β β (mkV Σ γ1 F1) (mkV Σ γ2 F2) γ1' γ2' D1 D2 H HF (incl_refl' _) H').
        * apply (new_run xprog1 γ1 γ1' [LUnloaded n] W1); cbn [run_labels]; rewrite S1; reflexivity.
        * apply (new_run xprog2 γ2 γ2' (ls ++ [LUnloaded m]) W2).
          rewrite run_app', Ra; cbn [run_labels]; rewrite S2; reflexivity.
      + right; exists (VCore (LUnloaded m)); split; [exact Hm|].
        rewrite ovrun_app, (ovrun_plain xprog2 γ2 γ2a F2 _ Nu Xa).
        cbn [OptionalViewFail.ovrun OptionalViewFail.ovstep vcore fview Optional.xstep Optional.xlab].
        rewrite S2; reflexivity.
    - (* VClear *)
      cbn [OptionalViewFail.ovstep] in Hs.
      pose proof Hs as Hs'.
      destruct (OptionalViewFail.clear_failure_uses_optional_reset K_eq_dec Σ xprog1 _ _ _ Hs')
        as (S1 & _ & w1 & F1n & _); cbn [vcore fview] in S1, F1n.
      cbn [Optional.xstep Optional.xlab step] in S1.
      destruct (fibers Σ γ1 n) as [f1|] eqn:E1; [|discriminate].
      destruct (life Σ f1) as [[e|]|P0 a w|a w|a w z] eqn:L1; try discriminate.
      rewrite (OptionalViewFail.clear_failure_exact K_eq_dec Σ xprog1 (mkV Σ γ1 F1) n f1 e w1 E1 L1 F1n) in Hs.
      cbn [vcore fview] in Hs; destruct (OptionalViewFail.view_matches K_eq_dec (OptTermination.bt K_eq_dec Σ xprog1 γ1 n) w1) eqn:VM; [discriminate|].
      injection Hs as <-.
      destruct (pair_of _ _ _ _ _ _ _ _ _ _ H E1) as (m & f2 & Hm & E2 & Hf).
      pose proof Hf as (_ & _ & _ & Hl); rewrite L1 in Hl.
      destruct (life Σ f2) as [z2|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction; subst z2.
      pose proof (HF n m f1 Hm E1) as Hv; rewrite F1n in Hv.
      destruct (F2 m) as [w2|] eqn:F2m; cbn in Hv; [|contradiction].
      pose proof (clear_S β γ1 γ2 n m f1 f2 w1 w2 H Hm E1 E2 ltac:(rewrite L1; reflexivity) Hv) as CS.
      rewrite VM in CS.
      assert (H' : Rel β (set_life Σ γ1 n f1 (Inactive Σ None)) (set_life Σ γ2 m f2 (Inactive Σ None))).
      { apply (rel_set_life Σ R O G prog1); auto; cbn; reflexivity. }
      exists β, [], (mkV Σ (set_life Σ γ2 m f2 (Inactive Σ None)) F2); split; [apply incl_refl'|].
      split; [constructor|]; split.
      + split; [exact H'|].
        apply (fr_x β β (mkV Σ γ1 F1) (mkV Σ γ2 F2) _ _ D1 D2 H HF (incl_refl' _) H').
        * apply (new_run xprog1 γ1 _ [OReset n] W1); cbn [run_labels step]; rewrite E1, L1; reflexivity.
        * apply (new_run xprog2 γ2 _ [OReset m] W2); cbn [run_labels step]; rewrite E2, L2; reflexivity.
      + right; exists (VClear m); split; [exact Hm|].
        cbn [app OptionalViewFail.ovrun OptionalViewFail.ovstep].
        rewrite (OptionalViewFail.clear_failure_exact K_eq_dec Σ xprog2 (mkV Σ γ2 F2) m f2 e w2 E2 L2 F2m).
        cbn [vcore fview]; rewrite <- CS; reflexivity.
  Qed.

  (** ** Executions *)
  Lemma vlabelr_mono' β β' (ℓ1 ℓ2 : VLabel) : Incl β β' -> VLabelR β ℓ1 ℓ2 -> VLabelR β' ℓ1 ℓ2.
  Proof. intros I; destruct ℓ1 as [a|], ℓ2 as [b|]; cbn; auto; destruct a, b; cbn; intuition. Qed.

  Lemma incl_trans' β1 β2 β3 : Incl β1 β2 -> Incl β2 β3 -> Incl β1 β3.
  Proof. intros I J a b h; apply J, I, h. Qed.

  Theorem ovrun_sim ls1 : forall β (vs1 vs2 vs1' : VState), OVI xprog1 vs1 -> OVI xprog2 vs2 -> OVRel β vs1 vs2 ->
    ovrun xprog1 vs1 ls1 = Some vs1' ->
    exists β' ls2 vs2', Incl β β' /\ ovrun xprog2 vs2 ls2 = Some vs2' /\ OVRel β' vs1' vs2' /\ VTraceR β' ls1 ls2.
  Proof.
    induction ls1 as [|ℓ ls1 IH]; intros β vs1 vs2 vs1' V1 V2 H Hrun; cbn [OptionalViewFail.ovrun] in Hrun.
    - injection Hrun as <-; exists β, [], vs2.
      split; [apply incl_refl' | split; [reflexivity | split; [exact H | constructor]]].
    - destruct (ovstep xprog1 vs1 ℓ) as [vm|] eqn:Hs; [|discriminate].
      destruct (ovstep_sim _ _ _ _ _ V1 V2 H Hs) as (β1 & ls & vm2 & I1 & Hls & Hr1 & Hc).
      assert (Hxs : exists lsx, ovrun xprog2 vs2 lsx = Some vm2 /\
                     forall β' tr1 tr2, Incl β1 β' -> VTraceR β' tr1 tr2 -> VTraceR β' (ℓ :: tr1) (lsx ++ tr2)).
      { destruct Hc as [[Hi Hc]|(ℓ2 & Hl & Hc)]; [exists ls | exists (ls ++ [ℓ2])]; split; auto;
          intros β' tr1 tr2 I Ht.
        - apply vtrace_internals; auto; apply VTR_L; auto.
        - rewrite <- app_assoc; apply vtrace_internals; auto; cbn; apply VTR_ext; auto.
          eapply vlabelr_mono'; eauto. }
      destruct Hxs as (lsx & Hrx & Htr).
      pose proof (ovi_step _ _ _ _ V1 Hs) as V1m.
      pose proof (ovi_run _ _ _ _ V2 Hrx) as V2m.
      destruct (IH _ _ _ _ V1m V2m Hr1 Hrun) as (β' & ls2 & vs2' & I & Hr2 & Hr & Ht).
      exists β', (lsx ++ ls2), vs2'; split; [eapply incl_trans'; eauto|].
      split; [rewrite ovrun_app, Hrx; exact Hr2|].
      split; [exact Hr|]; apply Htr; auto.
  Qed.

  Lemma ovi_init xp : OVI xp (vinit Σ).
  Proof. split; [apply Preservation.wf_init | intros n w E; discriminate]. Qed.

  (** Every execution of the left table is matched by one of the right,
      with related end states (recorded views included) and corresponding
      labels. *)
  Theorem ovsubst ls1 (vs1 : VState) :
    ovrun xprog1 (vinit Σ) ls1 = Some vs1 ->
    exists β ls2 vs2, ovrun xprog2 (vinit Σ) ls2 = Some vs2 /\ OVRel β vs1 vs2 /\ VTraceR β ls1 ls2.
  Proof.
    intros Hrun.
    assert (H0 : OVRel empty (vinit Σ) (vinit Σ)).
    { split; [apply rel_init | intros n m f Hb; destruct Hb]. }
    destruct (ovrun_sim ls1 empty _ _ _ (ovi_init _) (ovi_init _) H0 Hrun) as (β & ls2 & vs2 & _ & H2 & Hr & Ht).
    exists β, ls2, vs2; auto.
  Qed.
End OVSim.

Section Flip.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (xprog1 xprog2 : C -> @Optional.XComponent K Σ C)
          (Hcx : forall c, SubstOptional.XCompS K_eq_dec Σ R O G (xprog1 c) (xprog2 c)).

  Local Notation fR := (fun k (x y : St Σ) => R k y x).
  Local Notation fO := (fun k (x y : Out Σ) => O k y x).

  (** Every execution of the right table is matched by one of the left. *)
  Theorem ovsubst_back ls2 vs2 :
    OptionalViewFail.ovrun K_eq_dec Σ xprog2 (vinit Σ) ls2 = Some vs2 ->
    exists β ls1 vs1, OptionalViewFail.ovrun K_eq_dec Σ xprog1 (vinit Σ) ls1 = Some vs1 /\
      OVRel K_eq_dec Σ fR fO G xprog2 β vs2 vs1 /\ VTraceR β ls2 ls1.
  Proof.
    exact (ovsubst K_eq_dec Σ fR fO G xprog2 xprog1
             (fun c => SubstOptional.xcomps_flip K_eq_dec Σ R O G _ _ (Hcx c)) ls2 vs2).
  Qed.
End Flip.
