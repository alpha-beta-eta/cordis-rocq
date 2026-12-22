(** * Substitutability with failures scoped to their view (docs/properties/PROPERTIES.md, P1)

    [SubstSkip.v] relates the executions of two catalogs whose bodies may
    take skipped private steps. Here the same holds for the calculus of
    [ViewFail.v], where each fiber also carries the view it last unloaded
    from ([fview]) and the runtime clears a failure once the target has
    moved on ([VClear]).

    The relation adds to [SubstSkip.Rel] that the recorded views of
    corresponding fibers correspond under the renaming ([FR]). Three kinds
    of step:

    - [L-Unloaded]: the right fiber first undoes its skipped items, which
      keeps its view, then unloads from a view related to the left one
      ([unloaded_stepV]).
    - [VClear]: the failures, the recorded views and the targets
      correspond, so both sides may clear ([target_is_S]); the reset is
      matched at once ([reset_sim]).
    - Every other step: [step_sim]; no view is recorded on either side,
      and fibers that are new on one side are new on the other, so they
      carry no recorded view yet ([fr_step]).

    [vsubst_skip], [vsubst_skip_back]: every execution of one catalog is
    matched by one of the other. [vrel_failed]: corresponding states fail
    at corresponding fibers, with the same error and related views.
    [vcatch_up], [vsubst_skip_quiet]: when the left side is quiet, the
    right one becomes quiet by internal steps; a failure the right side
    could still clear, the left side could clear too ([clear_back]). *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus SubstSkip.
From Cordis Require Ordering Dynamic Preservation.
From CordisErr Require Import ViewFail.
Import ListNotations.

Section VSim.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (prog1 prog2 : C -> @Component K Σ C) (Hcat : forall c, CompS Σ R O G (prog1 c) (prog2 c)).

  Local Notation State := (@State K Σ C).
  Local Notation VState := (@VState K Σ C).
  Local Notation VLabel := (@VLabel C).
  Local Notation Rel := (Rel Σ R O G prog1).
  Local Notation WF prog := (Preservation.WF K_eq_dec Σ prog).
  Local Notation run prog := (run_labels K_eq_dec Σ prog).
  Local Notation vstep prog := (vstep K_eq_dec Σ prog).
  Local Notation vrun prog := (vrun_labels K_eq_dec Σ prog).

  (** ** The relation *)

  (** Recorded views of corresponding present fibers correspond. *)
  Definition FR (β : nat -> nat -> Prop) (γ1 : State) (F1 F2 : nat -> option (@View K)) : Prop :=
    forall n m f, β n m -> fibers Σ γ1 n = Some f -> optR (ViewR (K := K) β) (F1 n) (F2 m).

  Definition VRel (β : nat -> nat -> Prop) (vs1 vs2 : VState) : Prop :=
    Rel β (vcore Σ vs1) (vcore Σ vs2) /\ FR β (vcore Σ vs1) (fview Σ vs1) (fview Σ vs2).

  (** Recorded views name fibers already drawn. *)
  Definition FDom (vs : VState) : Prop := forall n w, fview Σ vs n = Some w -> n < next Σ (vcore Σ vs).

  Definition VI prog (vs : VState) : Prop := WF prog (vcore Σ vs) /\ FDom vs.

  Definition VInternal (ℓ : VLabel) : Prop := exists ℓc, ℓ = VCore ℓc /\ Internal ℓc.

  Definition VLabelR (β : nat -> nat -> Prop) (ℓ1 ℓ2 : VLabel) : Prop :=
    match ℓ1, ℓ2 with
    | VCore a, VCore b => LabelR β a b
    | VClear n, VClear m => β n m
    | _, _ => False
    end.

  Lemma vlabelr_mono β β' ℓ1 ℓ2 : Incl β β' -> VLabelR β ℓ1 ℓ2 -> VLabelR β' ℓ1 ℓ2.
  Proof. intros I; destruct ℓ1, ℓ2; cbn; [apply (labelr_mono (K := K) Σ prog1 prog2), I | tauto | tauto | apply I]. Qed.

  (** ** Steps that record no view *)
  Definition NotUnl (ℓ : @Label C) : Prop := forall n, ℓ <> LUnloaded n.

  Lemma vstep_plain prog (vs : VState) ℓ : NotUnl ℓ ->
    vstep prog vs (VCore ℓ) =
    match step K_eq_dec Σ prog (vcore Σ vs) ℓ with Some γ' => Some (mkV Σ γ' (fview Σ vs)) | None => None end.
  Proof. intros N; destruct ℓ; try reflexivity; exfalso; exact (N _ eq_refl). Qed.

  Lemma vrun_plain prog (γ γ' : State) F ls : Forall NotUnl ls -> run prog γ ls = Some γ' ->
    vrun prog (mkV Σ γ F) (map VCore ls) = Some (mkV Σ γ' F).
  Proof.
    intros Fa; revert γ; induction Fa as [|ℓ ls Hn _ IH]; intros γ Hr; cbn [run_labels map vrun_labels] in Hr |- *;
      [injection Hr as <-; reflexivity|].
    rewrite (vstep_plain prog (mkV Σ γ F) ℓ Hn); cbn [vcore fview].
    destruct (step K_eq_dec Σ prog γ ℓ); [exact (IH _ Hr) | discriminate].
  Qed.

  Lemma internal_notunl ℓ : Internal ℓ -> NotUnl ℓ.
  Proof. intros (n & [-> | ->]) m; discriminate. Qed.

  Lemma vrun_app prog (vs : VState) l1 l2 :
    vrun prog vs (l1 ++ l2) = match vrun prog vs l1 with Some vs' => vrun prog vs' l2 | None => None end.
  Proof.
    revert vs; induction l1 as [|ℓ l1 IH]; intros vs; cbn [vrun_labels app]; [reflexivity|].
    destruct (vstep prog vs ℓ); [apply IH | reflexivity].
  Qed.

  Lemma run_snoc' prog (γ γ' : State) ls ℓ : run prog γ (ls ++ [ℓ]) = Some γ' ->
    exists γa, run prog γ ls = Some γa /\ step K_eq_dec Σ prog γa ℓ = Some γ'.
  Proof.
    revert γ; induction ls as [|ℓ' ls IH]; intros γ Hr; cbn [run_labels app] in Hr |- *.
    - destruct (step K_eq_dec Σ prog γ ℓ) eqn:E; [|discriminate].
      injection Hr as <-; exists γ; split; [reflexivity | exact E].
    - destruct (step K_eq_dec Σ prog γ ℓ'); [exact (IH _ Hr) | discriminate].
  Qed.

  (** ** New fibers carry no recorded view *)
  Lemma run_next prog (γ γ' : State) ls : run prog γ ls = Some γ' -> next Σ γ <= next Σ γ'.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ Hr; cbn [run_labels] in Hr; [injection Hr as <-; lia|].
    destruct (step K_eq_dec Σ prog γ ℓ) as [γx|] eqn:Hs; [|discriminate].
    pose proof (Dynamic.step_next _ _ _ _ _ _ Hs); pose proof (IH _ Hr); lia.
  Qed.

  Lemma run_new prog (γ γ' : State) ls m f : WF prog γ -> run prog γ ls = Some γ' ->
    fibers Σ γ m = None -> fibers Σ γ' m = Some f -> next Σ γ <= m.
  Proof.
    revert γ; induction ls as [|ℓ ls IH]; intros γ W Hr Hm Hm'; cbn [run_labels] in Hr;
      [injection Hr as <-; congruence|].
    destruct (step K_eq_dec Σ prog γ ℓ) as [γx|] eqn:Hs; [|discriminate].
    pose proof (Dynamic.step_next _ _ _ _ _ _ Hs) as Hn.
    destruct (fibers Σ γx m) as [fx|] eqn:Ex.
    - destruct (Ordering.new_fiber _ _ _ _ _ _ _ _ W Hs Hm Ex) as [-> _]; lia.
    - pose proof (IH γx (Preservation.preservation _ _ _ _ _ _ W Hs) Hr Ex Hm'); lia.
  Qed.

  Lemma fr_step β β' (vs1 vs2 : VState) γ1' γ2' ls1 ls2 :
    VI prog1 vs1 -> VI prog2 vs2 -> Rel β (vcore Σ vs1) (vcore Σ vs2) -> FR β (vcore Σ vs1) (fview Σ vs1) (fview Σ vs2) ->
    Incl β β' -> Rel β' γ1' γ2' ->
    run prog1 (vcore Σ vs1) ls1 = Some γ1' -> run prog2 (vcore Σ vs2) ls2 = Some γ2' ->
    FR β' γ1' (fview Σ vs1) (fview Σ vs2).
  Proof.
    intros [W1 D1] [W2 D2] H HF I H' R1 R2 n m f Hnm E'.
    destruct (fibers Σ (vcore Σ vs1) n) as [f0|] eqn:E0.
    - destruct (r_dom1 _ _ _ _ _ _ _ _ H _ _ E0) as [m0 Hm0].
      pose proof (r_fun _ _ _ _ _ _ _ _ H' _ _ _ Hnm (I _ _ Hm0)) as ->.
      pose proof (HF n m0 f0 Hm0 E0) as Hv.
      destruct (fview Σ vs1 n), (fview Σ vs2 m0); cbn in Hv |- *; auto; eapply viewr_mono; eauto.
    - pose proof (run_new _ _ _ _ _ _ W1 R1 E0 E') as Hn1.
      pose proof (r_fib _ _ _ _ _ _ _ _ H' _ _ Hnm) as Hf; rewrite E' in Hf.
      destruct (fibers Σ γ2' m) as [f2'|] eqn:E2'; cbn in Hf; [|contradiction].
      assert (E2 : fibers Σ (vcore Σ vs2) m = None).
      { destruct (fibers Σ (vcore Σ vs2) m) as [f2|] eqn:E2; [exfalso|reflexivity].
        destruct (r_dom2 _ _ _ _ _ _ _ _ H _ _ E2) as [n0 Hn0].
        pose proof (r_inj _ _ _ _ _ _ _ _ H' _ _ _ (I _ _ Hn0) Hnm) as ->.
        pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hn0) as Hf0; rewrite E0, E2 in Hf0; exact Hf0. }
      pose proof (run_new _ _ _ _ _ _ W2 R2 E2 E2') as Hn2.
      destruct (fview Σ vs1 n) as [w1|] eqn:F1; [pose proof (D1 _ _ F1); lia|].
      destruct (fview Σ vs2 m) as [w2|] eqn:F2; [pose proof (D2 _ _ F2); lia|].
      exact Logic.I.
  Qed.
  (** ** The side invariants *)
  Lemma vi_step prog (vs vs' : VState) ℓ : VI prog vs -> vstep prog vs ℓ = Some vs' -> VI prog vs'.
  Proof.
    intros [W D] Hs; pose proof (vstep_core _ _ _ _ _ _ Hs) as Hc.
    pose proof (Dynamic.step_next _ _ _ _ _ _ Hc) as Hn.
    split; [exact (Preservation.preservation _ _ _ _ _ _ W Hc)|].
    intros m w Hm; rewrite (vstep_fview _ _ _ _ _ _ Hs) in Hm.
    destruct ℓ as [[c|n|n|n|n|n|n|n|n|n|n|n i|n]|n]; try (pose proof (D _ _ Hm); lia).
    unfold vupd in Hm; destruct (Nat.eqb_spec m n) as [->|]; [|pose proof (D _ _ Hm); lia].
    cbn [vlabel step] in Hc; destruct (fibers Σ (vcore Σ vs) n) as [f|] eqn:E; [|discriminate].
    pose proof (Preservation.wf_names _ _ _ _ W _ _ E); lia.
  Qed.

  Lemma vi_run prog (vs vs' : VState) ls : VI prog vs -> vrun prog vs ls = Some vs' -> VI prog vs'.
  Proof.
    revert vs; induction ls as [|ℓ ls IH]; intros vs V Hr; cbn [vrun_labels] in Hr; [injection Hr as <-; exact V|].
    destruct (vstep prog vs ℓ) as [vx|] eqn:Hs; [|discriminate]; exact (IH _ (vi_step _ _ _ _ V Hs) Hr).
  Qed.

  Lemma fr_upd β γ1 γ2 γ1' F1 F2 n m o1 o2 : Rel β γ1 γ2 -> FR β γ1' F1 F2 -> β n m ->
    optR (ViewR β) o1 o2 -> FR β γ1' (vupd F1 n o1) (vupd F2 m o2).
  Proof.
    intros H HF Hnm Ho n' m' f Hb E; unfold vupd.
    destruct (Nat.eqb_spec n' n) as [->|Ne], (Nat.eqb_spec m' m) as [->|Ne']; auto.
    - exfalso; apply Ne'; exact (r_fun _ _ _ _ _ _ _ _ H _ _ _ Hb Hnm).
    - exfalso; apply Ne; exact (r_inj _ _ _ _ _ _ _ _ H _ _ _ Hb Hnm).
    - exact (HF n' m' f Hb E).
  Qed.

  Lemma run_app' prog (γ : State) l1 l2 :
    run prog γ (l1 ++ l2) = match run prog γ l1 with Some γ' => run prog γ' l2 | None => None end.
  Proof.
    revert γ; induction l1 as [|ℓ l1 IH]; intros γ; cbn [run_labels app]; [reflexivity|].
    destruct (step K_eq_dec Σ prog γ ℓ); [apply IH | reflexivity].
  Qed.

  Lemma vinternal_map ls : Forall Internal ls -> Forall VInternal (map VCore ls).
  Proof. intros F; apply Forall_map; eapply Forall_impl; [|exact F]; intros a Ha; exists a; auto. Qed.

  (** ** One step *)
  Definition VSim (β : nat -> nat -> Prop) (vs1' vs2 : VState) (ℓ1 : VLabel) : Prop :=
    exists β' ls vs2', Incl β β' /\ Forall VInternal ls /\ VRel β' vs1' vs2' /\
      ((VInternal ℓ1 /\ vrun prog2 vs2 ls = Some vs2') \/
       (exists ℓ2, VLabelR β' ℓ1 ℓ2 /\ vrun prog2 vs2 (ls ++ [ℓ2]) = Some vs2')).

  Theorem vstep_sim β (vs1 vs2 vs1' : VState) ℓ : VI prog1 vs1 -> VI prog2 vs2 -> VRel β vs1 vs2 ->
    vstep prog1 vs1 ℓ = Some vs1' -> VSim β vs1' vs2 ℓ.
  Proof.
    intros V1 V2 [H HF] Hs; pose proof V1 as [W1 _]; pose proof V2 as [W2 _].
    destruct vs1 as [γ1 F1], vs2 as [γ2 F2]; cbn [vcore fview] in *.
    destruct ℓ as [ℓ|n].
    - assert (Gen : NotUnl ℓ -> VSim β vs1' (mkV Σ γ2 F2) (VCore ℓ)).
      { intros N; rewrite (vstep_plain prog1 _ ℓ N) in Hs; cbn [vcore fview] in Hs.
        destruct (step K_eq_dec Σ prog1 γ1 ℓ) as [γ1'|] eqn:S1; [|discriminate]; injection Hs as <-.
        destruct (step_sim K_eq_dec Σ R O G prog1 prog2 Hcat β γ1 γ2 ℓ γ1' W1 W2 H S1)
          as (β' & ls & γ2' & I & Hls & H' & Hc & _).
        assert (Hx : exists lsx, Forall NotUnl lsx /\ run prog2 γ2 lsx = Some γ2' /\
                  ((Internal ℓ /\ lsx = ls) \/ exists ℓ2, LabelR β' ℓ ℓ2 /\ lsx = ls ++ [ℓ2])).
        { destruct Hc as [[Hi Hc]|(ℓ2 & HL & Hc)].
          - exists ls; split; [eapply Forall_impl; [apply internal_notunl | exact Hls]|]; split; [exact Hc|].
            left; split; [exact Hi | reflexivity].
          - exists (ls ++ [ℓ2]); split; [|split; [exact Hc | right; exists ℓ2; split; [exact HL | reflexivity]]].
            apply Forall_app; split; [eapply Forall_impl; [apply internal_notunl | exact Hls]|].
            constructor; [|constructor]; intros m ->.
            destruct ℓ; cbn in HL; try contradiction; exact (N _ eq_refl). }
        destruct Hx as (lsx & Fx & Rx & Hk).
        exists β', (map VCore ls), (mkV Σ γ2' F2); split; [exact I|]; split; [exact (vinternal_map _ Hls)|].
        split.
        { split; [exact H'|].
          refine (fr_step β β' (mkV Σ γ1 F1) (mkV Σ γ2 F2) γ1' γ2' [ℓ] lsx V1 V2 H HF I H' _ Rx).
          cbn [run_labels vcore]; rewrite S1; reflexivity. }
        destruct Hk as [[Hi ->]|(ℓ2 & HL & ->)].
        - left; split; [exists ℓ; split; [reflexivity | exact Hi]|].
          exact (vrun_plain prog2 γ2 γ2' F2 ls Fx Rx).
        - right; exists (VCore ℓ2); split; [exact HL|].
          replace (map VCore ls ++ [VCore ℓ2]) with (map (VCore (C := C)) (ls ++ [ℓ2])) by (rewrite map_app; reflexivity).
          exact (vrun_plain prog2 γ2 γ2' F2 _ Fx Rx). }
      destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; try (apply Gen; intros m; discriminate).
      (* L-Unloaded *)
      cbn [vstep vcore fview] in Hs.
      destruct (step K_eq_dec Σ prog1 γ1 (LUnloaded n)) as [γ1'|] eqn:S1; [|discriminate]; injection Hs as <-.
      pose proof S1 as S1'; cbn [step] in S1'.
      destruct (fibers Σ γ1 n) as [f1|] eqn:E1; [|discriminate].
      destruct (life Σ f1) as [z0|P a w|a w|[|u a] w1 z] eqn:L1; try discriminate.
      assert (U1 : unloading_view Σ γ1 n = Some w1) by (unfold unloading_view; rewrite E1, L1; reflexivity).
      destruct (unloaded_stepV K_eq_dec Σ R O G prog1 prog2 β γ1 γ2 n f1 w1 z γ1' W2 H E1 L1 S1)
        as (m & f2 & A2 & w2 & Hm & E2 & L2 & Hw & (ls & γ2a & γ2' & f2a & z' & Hls & Ra & Ea & La & S2 & H' & _)).
      assert (U2 : unloading_view Σ γ2a m = Some w2) by (unfold unloading_view; rewrite Ea, La; reflexivity).
      exists β, (map VCore ls), (mkV Σ γ2' (vupd F2 m (unloading_view Σ γ2a m))).
      split; [apply incl_refl|]; split; [exact (vinternal_map _ Hls)|]; split.
      + split; [exact H'|]; cbn [vcore fview]; rewrite U1, U2.
        apply (fr_upd β γ1' γ2'); [exact H' | | exact Hm | exact Hw].
        refine (fr_step β β (mkV Σ γ1 F1) (mkV Σ γ2 F2) γ1' γ2' [LUnloaded n] (ls ++ [LUnloaded m])
                  V1 V2 H HF (incl_refl _) H' _ _); cbn [vcore].
        * cbn [run_labels]; rewrite S1; reflexivity.
        * rewrite run_app', Ra; cbn [run_labels]; rewrite S2; reflexivity.
      + right; exists (VCore (LUnloaded m)); split; [exact Hm|].
        rewrite vrun_app, (vrun_plain prog2 γ2 γ2a F2 ls (Forall_impl _ internal_notunl Hls) Ra).
        cbn [vrun_labels vstep vcore fview]; rewrite S2; reflexivity.
    - (* VClear *)
      cbn [vstep vcore fview] in Hs.
      destruct (clearable K_eq_dec Σ prog1 γ1 F1 n) eqn:Cl; [|discriminate].
      destruct (step K_eq_dec Σ prog1 γ1 (OReset n)) as [γ1'|] eqn:S1; [|discriminate]; injection Hs as <-.
      unfold clearable in Cl.
      destruct (fibers Σ γ1 n) as [f1|] eqn:E1; [|discriminate].
      destruct (F1 n) as [w1|] eqn:F1n; [|discriminate].
      destruct (life Σ f1) as [[e|]|P a w|a w|a w z] eqn:L1; try discriminate.
      destruct (pair_of _ _ _ _ _ _ _ _ _ _ H E1) as (m & f2 & Hm & E2 & Hf).
      pose proof Hf as (_ & _ & _ & Hl); rewrite L1 in Hl.
      destruct (life Σ f2) as [z2|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction; subst z2.
      pose proof (HF n m f1 Hm E1) as Hv; rewrite F1n in Hv.
      destruct (F2 m) as [w2|] eqn:F2m; cbn in Hv; [|contradiction].
      pose proof (target_is_S K_eq_dec Σ R O G prog1 prog2 β γ1 γ2 H Hcat n m w1 w2 Hm Hv) as TS.
      destruct (reset_sim K_eq_dec Σ R O G prog1 prog2 β γ1 γ2 n m γ1' H Hm S1) as (γ2' & S2 & H').
      exists β, [], (mkV Σ γ2' F2); split; [apply incl_refl|]; split; [constructor|]; split.
      + split; [exact H'|].
        refine (fr_step β β (mkV Σ γ1 F1) (mkV Σ γ2 F2) γ1' γ2' [OReset n] [OReset m]
                  V1 V2 H HF (incl_refl _) H' _ _); cbn [run_labels vcore]; [rewrite S1 | rewrite S2]; reflexivity.
      + right; exists (VClear m); split; [exact Hm|].
        cbn [app vrun_labels vstep vcore fview]; unfold clearable; rewrite E2, F2m, L2, <- TS, Cl, S2; reflexivity.
  Qed.
  (** ** Executions *)
  Inductive VTraceR (β : nat -> nat -> Prop) : list VLabel -> list VLabel -> Prop :=
  | VTR_nil : VTraceR β [] []
  | VTR_ext ℓ1 ℓ2 tr1 tr2 : VLabelR β ℓ1 ℓ2 -> VTraceR β tr1 tr2 -> VTraceR β (ℓ1 :: tr1) (ℓ2 :: tr2)
  | VTR_L ℓ tr1 tr2 : VInternal ℓ -> VTraceR β tr1 tr2 -> VTraceR β (ℓ :: tr1) tr2
  | VTR_R ℓ tr1 tr2 : VInternal ℓ -> VTraceR β tr1 tr2 -> VTraceR β tr1 (ℓ :: tr2).

  Lemma vtrace_internals β ls tr1 tr2 : Forall VInternal ls -> VTraceR β tr1 tr2 -> VTraceR β tr1 (ls ++ tr2).
  Proof. induction 1; intros Ht; cbn; [exact Ht | apply VTR_R; auto]. Qed.

  Theorem vrun_sim ls1 : forall β (vs1 vs2 vs1' : VState), VI prog1 vs1 -> VI prog2 vs2 -> VRel β vs1 vs2 ->
    vrun prog1 vs1 ls1 = Some vs1' ->
    exists β' ls2 vs2', Incl β β' /\ vrun prog2 vs2 ls2 = Some vs2' /\ VRel β' vs1' vs2' /\ VTraceR β' ls1 ls2.
  Proof.
    induction ls1 as [|ℓ ls1 IH]; intros β vs1 vs2 vs1' V1 V2 H Hrun; cbn [vrun_labels] in Hrun.
    - injection Hrun as <-; exists β, [], vs2.
      split; [apply incl_refl | split; [reflexivity | split; [exact H | constructor]]].
    - destruct (vstep prog1 vs1 ℓ) as [vm|] eqn:Hs; [|discriminate].
      destruct (vstep_sim _ _ _ _ _ V1 V2 H Hs) as (β1 & ls & vm2 & I1 & Hls & Hr1 & Hc).
      assert (Hx : exists lsx, vrun prog2 vs2 lsx = Some vm2 /\
                     forall β' tr1 tr2, Incl β1 β' -> VTraceR β' tr1 tr2 -> VTraceR β' (ℓ :: tr1) (lsx ++ tr2)).
      { destruct Hc as [[Hi Hc]|(ℓ2 & Hl & Hc)]; [exists ls | exists (ls ++ [ℓ2])]; split; auto;
          intros β' tr1 tr2 I Ht.
        - apply vtrace_internals; auto; apply VTR_L; auto.
        - rewrite <- app_assoc; apply vtrace_internals; auto; cbn; apply VTR_ext; auto.
          eapply vlabelr_mono; eauto. }
      destruct Hx as (lsx & Hrx & Htr).
      destruct (IH _ _ _ _ (vi_step _ _ _ _ V1 Hs) (vi_run _ _ _ _ V2 Hrx) Hr1 Hrun)
        as (β' & ls2 & vs2' & I & Hr2 & Hr & Ht).
      exists β', (lsx ++ ls2), vs2'; split; [eapply incl_trans; eauto|].
      split; [rewrite vrun_app, Hrx; exact Hr2|].
      split; [exact Hr|]; apply Htr; auto.
  Qed.

  Lemma vi_init prog : VI prog (vinit Σ).
  Proof. split; [apply Preservation.wf_init | intros n w E; discriminate]. Qed.

  Lemma vrel_init : VRel empty (vinit Σ) (vinit Σ).
  Proof. split; [apply rel_init | intros n m f Hb; destruct Hb]. Qed.

  (** Every execution of the left catalog is matched by one of the right,
      with related end states and corresponding external steps. *)
  Theorem vsubst_skip ls1 (vs1 : VState) :
    vrun prog1 (vinit Σ) ls1 = Some vs1 ->
    exists β ls2 vs2, vrun prog2 (vinit Σ) ls2 = Some vs2 /\ VRel β vs1 vs2 /\ VTraceR β ls1 ls2.
  Proof.
    intros Hrun.
    destruct (vrun_sim ls1 empty _ _ _ (vi_init prog1) (vi_init prog2) vrel_init Hrun)
      as (β & ls2 & vs2 & _ & H2 & Hr & Ht).
    exists β, ls2, vs2; auto.
  Qed.

  (** Corresponding states fail at corresponding fibers, with the same
      error and corresponding recorded views. *)
  Theorem vrel_failed β (vs1 vs2 : VState) n f1 e : VRel β vs1 vs2 ->
    fibers Σ (vcore Σ vs1) n = Some f1 -> life Σ f1 = Inactive Σ (Some e) ->
    exists m f2, β n m /\ fibers Σ (vcore Σ vs2) m = Some f2 /\ life Σ f2 = Inactive Σ (Some e) /\
      optR (ViewR β) (fview Σ vs1 n) (fview Σ vs2 m).
  Proof.
    intros [H HF] E1 L1.
    destruct (pair_of _ _ _ _ _ _ _ _ _ _ H E1) as (m & f2 & Hm & E2 & Hf).
    pose proof Hf as (_ & _ & _ & Hl); rewrite L1 in Hl.
    destruct (life Σ f2) as [z2|P2 a2 w2|a2 w2|a2 w2 z2] eqn:L2; cbn in Hl; try contradiction; subst z2.
    exists m, f2; split; [exact Hm|]; split; [exact E2|]; split; [exact L2|].
    exact (HF n m f1 Hm E1).
  Qed.
  (** ** Quiet states *)

  (** A failure the right side could clear, the left side could clear too. *)
  Lemma clear_back β (vs1 vs2 vs2' : VState) m : VRel β vs1 vs2 -> vstep prog2 vs2 (VClear m) = Some vs2' ->
    exists n vs1', vstep prog1 vs1 (VClear n) = Some vs1'.
  Proof.
    intros [H HF] Hs; destruct vs1 as [γ1 F1], vs2 as [γ2 F2]; cbn [vstep vcore fview] in *.
    destruct (clearable K_eq_dec Σ prog2 γ2 F2 m) eqn:Cl; [|discriminate].
    unfold clearable in Cl.
    destruct (fibers Σ γ2 m) as [f2|] eqn:E2; [|discriminate].
    destruct (F2 m) as [w2|] eqn:F2m; [|discriminate].
    destruct (life Σ f2) as [[e|]|P a w|a w|a w z] eqn:L2; try discriminate.
    destruct (r_dom2 _ _ _ _ _ _ _ _ H _ _ E2) as [n Hn].
    pose proof (r_fib _ _ _ _ _ _ _ _ H _ _ Hn) as Hf; rewrite E2 in Hf.
    destruct (fibers Σ γ1 n) as [f1|] eqn:E1; cbn in Hf; [|contradiction].
    pose proof Hf as (_ & _ & _ & Hl); rewrite L2 in Hl.
    destruct (life Σ f1) as [z1|P1 a1 w1|a1 w1|a1 w1 z1] eqn:L1; cbn in Hl; try contradiction; subst z1.
    pose proof (HF n m f1 Hn E1) as Hv; rewrite F2m in Hv.
    destruct (F1 n) as [w1|] eqn:F1n; cbn in Hv; [|contradiction].
    pose proof (target_is_S K_eq_dec Σ R O G prog1 prog2 β γ1 γ2 H Hcat n m w1 w2 Hn Hv) as TS.
    exists n; unfold clearable; rewrite E1, F1n, L1, TS, Cl; cbn [step]; rewrite E1, L1; eauto.
  Qed.

  Lemma quiet_of_v prog (vs : VState) : vquiet K_eq_dec Σ prog vs -> quiet K_eq_dec Σ prog (vcore Σ vs).
  Proof.
    intros [QL _] n ℓ Hin; destruct (step K_eq_dec Σ prog (vcore Σ vs) ℓ) as [γ'|] eqn:Hs; [|reflexivity].
    destruct (vstep_lifecycle_back K_eq_dec Σ prog vs n ℓ γ' Hin Hs) as [vs' Hv].
    rewrite (QL n ℓ Hin) in Hv; discriminate.
  Qed.

  (** When the left side is quiet, the right side becomes quiet by
      internal steps alone, still related. *)
  Theorem vcatch_up β (vs1 vs2 : VState) : VI prog1 vs1 -> VI prog2 vs2 -> vquiet K_eq_dec Σ prog1 vs1 ->
    VRel β vs1 vs2 ->
    exists ls vs2', Forall VInternal ls /\ vrun prog2 vs2 ls = Some vs2' /\ VRel β vs1 vs2' /\
      vquiet K_eq_dec Σ prog2 vs2'.
  Proof.
    intros V1 V2 Q [H HF]; pose proof V1 as [W1 _]; pose proof V2 as [W2 _].
    destruct (catch_up K_eq_dec Σ R O G prog1 prog2 Hcat β (vcore Σ vs1) (vcore Σ vs2) W1 W2 (quiet_of_v _ _ Q) H)
      as (ls & γ2' & Fl & Hr & H' & Q').
    destruct vs2 as [γ2 F2]; cbn [vcore fview] in *.
    pose proof (vrun_plain prog2 γ2 γ2' F2 ls (Forall_impl _ internal_notunl Fl) Hr) as Hv.
    assert (HR : VRel β vs1 (mkV Σ γ2' F2)).
    { split; [exact H'|].
      exact (fr_step β β vs1 (mkV Σ γ2 F2) (vcore Σ vs1) γ2' [] ls V1 V2 H HF (incl_refl _) H' eq_refl Hr). }
    exists (map VCore ls), (mkV Σ γ2' F2); split; [exact (vinternal_map _ Fl)|]; split; [exact Hv|].
    split; [exact HR|]; split.
    - intros n ℓ Hin; destruct (vstep prog2 (mkV Σ γ2' F2) (VCore ℓ)) as [vs'|] eqn:Hs; [|reflexivity].
      pose proof (vstep_core _ _ _ _ _ _ Hs) as Hc; cbn [vlabel vcore] in Hc.
      rewrite (Q' n ℓ Hin) in Hc; discriminate.
    - intros m; destruct (vstep prog2 (mkV Σ γ2' F2) (VClear m)) as [vs'|] eqn:Hs; [|reflexivity].
      destruct (clear_back β vs1 _ _ m HR Hs) as (n & vs1' & Hs1).
      rewrite (proj2 Q n) in Hs1; discriminate.
  Qed.

  Lemma vtrace_app_internal β tr1 tr2 ls : VTraceR β tr1 tr2 -> Forall VInternal ls ->
    VTraceR β tr1 (tr2 ++ ls).
  Proof.
    induction 1; intros F; cbn; try (constructor; auto).
    induction F; [constructor | apply VTR_R; auto].
  Qed.

  (** An execution of the left catalog ending quiet is matched by one of
      the right ending quiet. *)
  Theorem vsubst_skip_quiet ls1 (vs1 : VState) :
    vrun prog1 (vinit Σ) ls1 = Some vs1 -> vquiet K_eq_dec Σ prog1 vs1 ->
    exists β ls2 vs2, vrun prog2 (vinit Σ) ls2 = Some vs2 /\ VRel β vs1 vs2 /\ VTraceR β ls1 ls2 /\
      vquiet K_eq_dec Σ prog2 vs2.
  Proof.
    intros Hrun Q.
    destruct (vsubst_skip ls1 vs1 Hrun) as (β & ls2 & vs2 & H2 & Hr & Ht).
    destruct (vcatch_up β vs1 vs2 (vi_run _ _ _ _ (vi_init _) Hrun) (vi_run _ _ _ _ (vi_init _) H2) Q Hr)
      as (ls & vs2' & F & H3 & Hr' & Q').
    exists β, (ls2 ++ ls), vs2'; split; [rewrite vrun_app, H2; exact H3|].
    split; [exact Hr'|]; split; [apply vtrace_app_internal; auto | exact Q'].
  Qed.
End VSim.

(** ** The other direction *)
Theorem vsubst_skip_back {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (Σ : Service) {C : Type} (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool)
    (prog1 prog2 : C -> @Component K Σ C) (Hcat : forall c, CompS Σ R O G (prog1 c) (prog2 c)) ls2 vs2 :
  vrun_labels K_eq_dec Σ prog2 (vinit Σ) ls2 = Some vs2 ->
  exists β ls1 vs1, vrun_labels K_eq_dec Σ prog1 (vinit Σ) ls1 = Some vs1 /\
    VRel Σ (fun k x y => R k y x) (fun k x y => O k y x) G prog2 β vs2 vs1 /\ VTraceR β ls2 ls1.
Proof.
  exact (vsubst_skip K_eq_dec Σ (fun k x y => R k y x) (fun k x y => O k y x) G prog2 prog1
           (fun c => comps_flip _ _ _ _ _ _ (Hcat c)) ls2 vs2).
Qed.
