(** * Confluence with failures, carried to a rewritten catalog
    (docs/PROPERTIES.md, P1)

    [FailConf.vconfluence_failures] says that two quiet lifecycle runs from
    one reachable state of the [ViewFail] calculus fail at the same fibers
    with the same marks, keep the same fibers with the same components and
    activity, and give every key the same owner. Here the same holds for a
    catalog rewritten as in [SubstVF.v] (a side may take skipped private
    steps), and the new rows are asked nothing: no bound, no provision
    obligation, no new operation pairs.

    The proof does not move the hypotheses. It pulls both runs of the new
    catalog back to the old one ([vsubst_skip_back], [vrun_sim] the other
    way, then [vcatch_up] so the old runs end quiet), applies the old
    catalog's confluence there ([OldConf]), and carries the conclusions
    back through the two renamings. The renamings of the two runs may
    differ on names drawn after the common start; lifecycle runs of the
    old catalog draw none ([Static]), so on every fiber that matters both
    agree with the renaming of the start ([link]).

    Left out: the clause on the initial states the failed views name
    ([rho]). It reads the ghost log, which the relation leaves out.
    Owners are compared on keys bound on both sides ([G k = false]); a
    one-sided key has no counterpart to compare with. *)

From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus SubstSkip.
From Cordis Require Preservation Confluence.
From CordisErr Require Import ViewFail Classify FailCrux FailConf SubstVF.
Import ListNotations.

Section SFC.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (prog1 prog2 : C -> @Component K Σ C) (Hcat : forall c, CompS Σ R O G (prog1 c) (prog2 c)).

  Local Notation fR := (fun k x y => R k y x).
  Local Notation fO := (fun k x y => O k y x).
  Let Hflip c : CompS Σ fR fO G (prog2 c) (prog1 c) := comps_flip _ _ _ _ _ _ (Hcat c).

  Local Notation State := (@State K Σ C).
  Local Notation VState := (@ViewFail.VState K Σ C).
  Local Notation VLabel := (@VLabel C).
  Local Notation vcore := (vcore Σ).
  Local Notation vrun prog := (vrun_labels K_eq_dec Σ prog).
  Local Notation VLRun prog := (Classify.VLRun K_eq_dec Σ prog).
  Local Notation vquiet prog := (vquiet K_eq_dec Σ prog).
  Local Notation Failed := (Classify.Failed Σ).
  Local Notation vlife := (@Classify.vlife C).
  Local Notation NoReact := (@FailCrux.NoReact C).
  (** The relation read backwards: the new catalog on the left. *)
  Local Notation BRel := (VRel Σ fR fO G prog2).
  Local Notation RelB := (Rel Σ fR fO G prog2).

  Definition Present (vs : VState) (n : nat) : Prop := exists f, fibers Σ (vcore vs) n = Some f.

  (** What the old catalog is asked: [vconfluence_failures] together with
      the static shape of lifecycle runs ([Classify.vlrun_static]). *)
  Definition OldConf : Prop :=
    forall (vs0 vs1 vs2 : VState) ls0,
      vrun prog1 (vinit Σ) ls0 = Some vs0 -> NoReact ls0 ->
      VLRun prog1 vs0 vs1 -> VLRun prog1 vs0 vs2 -> vquiet prog1 vs1 -> vquiet prog1 vs2 ->
      Confluence.Static Σ (vcore vs0) (vcore vs1) /\ Confluence.Static Σ (vcore vs0) (vcore vs2) /\
      (forall n, Failed (vcore vs1) n <-> Failed (vcore vs2) n) /\
      (forall n f1 f2 e1 e2, fibers Σ (vcore vs1) n = Some f1 -> life Σ f1 = Inactive Σ (Some e1) ->
         fibers Σ (vcore vs2) n = Some f2 -> life Σ f2 = Inactive Σ (Some e2) -> e1 = e2) /\
      (forall n, Present vs1 n <-> Present vs2 n) /\
      (forall n f1 f2, fibers Σ (vcore vs1) n = Some f1 -> fibers Σ (vcore vs2) n = Some f2 ->
         comp Σ f1 = comp Σ f2 /\ is_active Σ (life Σ f1) = is_active Σ (life Σ f2)) /\
      (forall k, option_map (owner Σ) (binds Σ (vcore vs1) k) = option_map (owner Σ) (binds Σ (vcore vs2) k)).

  (** ** Runs made of lifecycle steps *)
  Lemma vlrun_run prog (vs vs' : VState) : VLRun prog vs vs' ->
    exists ls, Forall vlife ls /\ vrun prog vs ls = Some vs'.
  Proof.
    induction 1 as [vs|vs ℓ vs1 vs2 Hl Hs _ (ls & F & Hr)].
    - exists []; split; [constructor | reflexivity].
    - exists (ℓ :: ls); split; [constructor; assumption|]; cbn [vrun_labels]; rewrite Hs; exact Hr.
  Qed.

  Lemma run_vlrun prog (vs vs' : VState) ls : Forall vlife ls -> vrun prog vs ls = Some vs' ->
    VLRun prog vs vs'.
  Proof.
    intros F; revert vs; induction F as [|ℓ ls Hl _ IH]; intros vs Hr; cbn [vrun_labels] in Hr.
    - injection Hr as <-; constructor.
    - destruct (vstep K_eq_dec Σ prog vs ℓ) as [vm|] eqn:Hs; [|discriminate].
      exact (vlr_cons K_eq_dec Σ prog vs ℓ vm vs' Hl Hs (IH vm Hr)).
  Qed.

  Lemma vrun_app2 prog (vs : VState) l1 l2 :
    vrun prog vs (l1 ++ l2) = match vrun prog vs l1 with Some vs' => vrun prog vs' l2 | None => None end.
  Proof.
    revert vs; induction l1 as [|ℓ l1 IH]; intros vs; cbn [vrun_labels app]; [reflexivity|].
    destruct (vstep K_eq_dec Σ prog vs ℓ); [apply IH | reflexivity].
  Qed.

  Lemma vlabelr_life β (ℓ1 ℓ2 : VLabel) : VLabelR β ℓ1 ℓ2 -> vlife ℓ1 -> vlife ℓ2.
  Proof.
    intros HL [(n & ℓ0 & Hin & ->)|(n & ->)]; destruct ℓ2 as [b|m]; cbn in HL; try contradiction.
    - left; assert (Hl : Confluence.is_lifecycle b).
      { cbn in Hin; repeat destruct Hin as [<- | Hin]; try contradiction;
          destruct b; cbn in HL; try contradiction; eexists; cbn; tauto. }
      destruct Hl as (m & Hm); exists m, b; split; [exact Hm | reflexivity].
    - right; exists m; reflexivity.
  Qed.

  Lemma vinternal_life (ℓ : VLabel) : VInternal ℓ -> vlife ℓ.
  Proof.
    intros (ℓc & -> & n & [-> | ->]); left; exists n; [exists (LStep n) | exists (LUndo n)];
      (split; [cbn; tauto | reflexivity]).
  Qed.

  Lemma vtrace_life β tr1 tr2 : VTraceR β tr1 tr2 -> Forall vlife tr1 -> Forall vlife tr2.
  Proof.
    induction 1 as [|ℓ1 ℓ2 tr1 tr2 HL _ IH|ℓ tr1 tr2 Hi _ IH|ℓ tr1 tr2 Hi _ IH]; intros F.
    - constructor.
    - inversion F; subst; constructor; [exact (vlabelr_life β ℓ1 ℓ2 HL ltac:(assumption)) | auto].
    - inversion F; subst; auto.
    - constructor; [exact (vinternal_life ℓ Hi) | auto].
  Qed.

  Lemma vtrace_noreact β tr1 tr2 : VTraceR β tr1 tr2 -> NoReact tr1 -> NoReact tr2.
  Proof.
    induction 1 as [|ℓ1 ℓ2 tr1 tr2 HL _ IH|ℓ tr1 tr2 Hi _ IH|ℓ tr1 tr2 Hi _ IH]; intros N ℓ' Hin n i.
    - destruct Hin.
    - destruct Hin as [<-|Hin]; [|exact (IH (fun x H => N x (or_intror H)) ℓ' Hin n i)].
      intros E; destruct ℓ1 as [a|m], ℓ2 as [b|m']; cbn in HL, E; try contradiction; try discriminate.
      subst b; destruct a; cbn in HL; try contradiction.
      exact (N (VCore (OReact _ _)) (or_introl eq_refl) _ _ eq_refl).
    - exact (IH (fun x H => N x (or_intror H)) ℓ' Hin n i).
    - destruct Hin as [<-|Hin]; [|exact (IH N ℓ' Hin n i)].
      destruct Hi as (ℓc & -> & m & [-> | ->]); discriminate.
  Qed.

  (** ** Pulling one run back *)
  Lemma pull β0 (vs0 vs0o vs1 : VState) :
    VI K_eq_dec Σ prog2 vs0 -> VI K_eq_dec Σ prog1 vs0o -> BRel β0 vs0 vs0o ->
    VLRun prog2 vs0 vs1 -> vquiet prog2 vs1 ->
    exists β1 vs1o, Incl β0 β1 /\ BRel β1 vs1 vs1o /\ VLRun prog1 vs0o vs1o /\ vquiet prog1 vs1o /\
      VI K_eq_dec Σ prog1 vs1o.
  Proof.
    intros V0 V0o H0 Rn Q.
    destruct (vlrun_run _ _ _ Rn) as (ls & Fl & Hr).
    destruct (vrun_sim K_eq_dec Σ fR fO G prog2 prog1 Hflip ls β0 vs0 vs0o vs1 V0 V0o H0 Hr)
      as (β1 & ls2 & vs1m & I & Hr2 & H1 & Ht).
    pose proof (vi_run K_eq_dec Σ prog1 _ _ _ V0o Hr2) as V1m.
    destruct (vcatch_up K_eq_dec Σ fR fO G prog2 prog1 Hflip β1 vs1 vs1m
                (vi_run K_eq_dec Σ prog2 _ _ _ V0 Hr) V1m Q H1)
      as (ls3 & vs1o & F3 & Hr3 & H1' & Q').
    exists β1, vs1o; split; [exact I|]; split; [exact H1'|]; split; [|split; [exact Q'|]].
    - apply (run_vlrun prog1 vs0o vs1o (ls2 ++ ls3)).
      + apply Forall_app; split; [exact (vtrace_life _ _ _ Ht Fl)|].
        eapply Forall_impl; [apply vinternal_life | exact F3].
      + rewrite vrun_app2, Hr2; exact Hr3.
    - exact (vi_run K_eq_dec Σ prog1 _ _ _ V1m Hr3).
  Qed.

  (** ** The two renamings agree where it matters *)
  Lemma link β0 β1 (γ0 γ0o γ1 γ1o : State) n m f :
    RelB β0 γ0 γ0o -> Incl β0 β1 -> RelB β1 γ1 γ1o -> Confluence.Static Σ γ0o γ1o ->
    β1 n m -> fibers Σ γ1o m = Some f -> β0 n m.
  Proof.
    intros H0 I H1 [S _] Hb Hm.
    destruct (S m f Hm) as (f0 & H0m & _).
    destruct (r_dom2 _ _ _ _ _ _ _ _ H0 m f0 H0m) as [n0 Hn0].
    rewrite (r_inj _ _ _ _ _ _ _ _ H1 n n0 m Hb (I _ _ Hn0)); exact Hn0.
  Qed.

  Lemma corr β0 β1 (γ0 γ0o γ1 γ1o : State) n f1 :
    RelB β0 γ0 γ0o -> Incl β0 β1 -> RelB β1 γ1 γ1o -> Confluence.Static Σ γ0o γ1o ->
    fibers Σ γ1 n = Some f1 ->
    exists m fo, β0 n m /\ fibers Σ γ1o m = Some fo /\ FibS Σ fR fO G prog2 β1 f1 fo.
  Proof.
    intros H0 I H1 S E1.
    destruct (pair_of _ _ _ _ _ _ _ _ _ _ H1 E1) as (m & fo & Hm & Eo & Hf).
    exists m, fo; split; [exact (link β0 β1 γ0 γ0o γ1 γ1o n m fo H0 I H1 S Hm Eo)|]; auto.
  Qed.

  Lemma corr_back β0 β1 (γ1 γ1o : State) n m fo :
    Incl β0 β1 -> RelB β1 γ1 γ1o -> β0 n m -> fibers Σ γ1o m = Some fo ->
    exists f1, fibers Σ γ1 n = Some f1 /\ FibS Σ fR fO G prog2 β1 f1 fo.
  Proof.
    intros I H1 Hb Eo.
    destruct (r_dom2 _ _ _ _ _ _ _ _ H1 m fo Eo) as [n' Hn'].
    rewrite (r_inj _ _ _ _ _ _ _ _ H1 n' n m Hn' (I _ _ Hb)) in Hn'.
    pose proof (r_fib _ _ _ _ _ _ _ _ H1 n m Hn') as Hf; rewrite Eo in Hf.
    destruct (fibers Σ γ1 n) as [f1|]; cbn in Hf; [exists f1; split; [reflexivity | exact Hf] | contradiction].
  Qed.

  Lemma fibs_failed β f1 fo e :
    FibS Σ fR fO G prog2 β f1 fo -> (life Σ f1 = Inactive Σ (Some e) <-> life Σ fo = Inactive Σ (Some e)).
  Proof.
    intros (_ & _ & _ & Hl).
    destruct (life Σ f1), (life Σ fo); cbn in Hl; try contradiction; subst; split; intros E;
      first [exact E | discriminate].
  Qed.

  (** ** The theorem *)
  Theorem confluence_failures_back (Hold : OldConf) (vs0 vs1 vs2 : VState) ls0 :
    vrun prog2 (vinit Σ) ls0 = Some vs0 -> NoReact ls0 ->
    VLRun prog2 vs0 vs1 -> VLRun prog2 vs0 vs2 -> vquiet prog2 vs1 -> vquiet prog2 vs2 ->
    (forall n, Failed (vcore vs1) n <-> Failed (vcore vs2) n) /\
    (forall n f1 f2 e1 e2, fibers Σ (vcore vs1) n = Some f1 -> life Σ f1 = Inactive Σ (Some e1) ->
       fibers Σ (vcore vs2) n = Some f2 -> life Σ f2 = Inactive Σ (Some e2) -> e1 = e2) /\
    (forall n, Present vs1 n <-> Present vs2 n) /\
    (forall n f1 f2, fibers Σ (vcore vs1) n = Some f1 -> fibers Σ (vcore vs2) n = Some f2 ->
       comp Σ f1 = comp Σ f2 /\ is_active Σ (life Σ f1) = is_active Σ (life Σ f2)) /\
    (forall k, G k = false ->
       option_map (owner Σ) (binds Σ (vcore vs1) k) = option_map (owner Σ) (binds Σ (vcore vs2) k)).
  Proof.
    intros H0 N0 R1 R2 Q1 Q2.
    destruct (vsubst_skip_back K_eq_dec Σ R O G prog1 prog2 Hcat ls0 vs0 H0) as (β0 & ls0o & vs0o & H0o & HB0 & Ht0).
    pose proof (vi_run K_eq_dec Σ prog2 _ _ _ (vi_init K_eq_dec Σ prog2) H0) as V0.
    pose proof (vi_run K_eq_dec Σ prog1 _ _ _ (vi_init K_eq_dec Σ prog1) H0o) as V0o.
    destruct (pull β0 vs0 vs0o vs1 V0 V0o HB0 R1 Q1) as (β1 & vs1o & I1 & [HB1 _] & R1o & Q1o & V1o).
    destruct (pull β0 vs0 vs0o vs2 V0 V0o HB0 R2 Q2) as (β2 & vs2o & I2 & [HB2 _] & R2o & Q2o & V2o).
    destruct (Hold vs0o vs1o vs2o ls0o H0o (vtrace_noreact _ _ _ Ht0 N0) R1o R2o Q1o Q2o)
      as (S1 & S2 & FF & FE & FP & FC & FO).
    destruct HB0 as [HB0 _].
    pose proof (fun n f1 => corr β0 β1 _ _ _ _ n f1 HB0 I1 HB1 S1) as C1.
    pose proof (fun n f1 => corr β0 β2 _ _ _ _ n f1 HB0 I2 HB2 S2) as C2.
    pose proof (fun n m fo => corr_back β0 β1 _ _ n m fo I1 HB1) as B1.
    pose proof (fun n m fo => corr_back β0 β2 _ _ n m fo I2 HB2) as B2.
    assert (Same : forall n m1 m2, β0 n m1 -> β0 n m2 -> m1 = m2)
      by (intros n m1 m2 E1 E2; exact (r_fun _ _ _ _ _ _ _ _ HB0 n m1 m2 E1 E2)).
    split; [|split; [|split; [|split]]].
    - intros n; split.
      + intros (f1 & e & E1 & L1).
        destruct (C1 n f1 E1) as (m & fo1 & Hm & Eo1 & Hf1).
        destruct (proj1 (FF m) (ex_intro _ fo1 (ex_intro _ e (conj Eo1 (proj1 (fibs_failed _ _ _ e Hf1) L1)))))
          as (fo2 & e2 & Eo2 & Lo2).
        destruct (B2 n m fo2 Hm Eo2) as (f2 & E2 & Hf2).
        exists f2, e2; split; [exact E2 | exact (proj2 (fibs_failed _ _ _ e2 Hf2) Lo2)].
      + intros (f2 & e & E2 & L2).
        destruct (C2 n f2 E2) as (m & fo2 & Hm & Eo2 & Hf2).
        destruct (proj2 (FF m) (ex_intro _ fo2 (ex_intro _ e (conj Eo2 (proj1 (fibs_failed _ _ _ e Hf2) L2)))))
          as (fo1 & e1 & Eo1 & Lo1).
        destruct (B1 n m fo1 Hm Eo1) as (f1 & E1 & Hf1).
        exists f1, e1; split; [exact E1 | exact (proj2 (fibs_failed _ _ _ e1 Hf1) Lo1)].
    - intros n f1 f2 e1 e2 E1 L1 E2 L2.
      destruct (C1 n f1 E1) as (m1 & fo1 & Hm1 & Eo1 & Hf1).
      destruct (C2 n f2 E2) as (m2 & fo2 & Hm2 & Eo2 & Hf2).
      rewrite (Same n m2 m1 Hm2 Hm1) in Eo2.
      exact (FE m1 fo1 fo2 e1 e2 Eo1 (proj1 (fibs_failed _ _ _ e1 Hf1) L1) Eo2 (proj1 (fibs_failed _ _ _ e2 Hf2) L2)).
    - intros n; split.
      + intros (f1 & E1); destruct (C1 n f1 E1) as (m & fo1 & Hm & Eo1 & _).
        destruct (proj1 (FP m) (ex_intro _ fo1 Eo1)) as (fo2 & Eo2).
        destruct (B2 n m fo2 Hm Eo2) as (f2 & E2 & _); exists f2; exact E2.
      + intros (f2 & E2); destruct (C2 n f2 E2) as (m & fo2 & Hm & Eo2 & _).
        destruct (proj2 (FP m) (ex_intro _ fo2 Eo2)) as (fo1 & Eo1).
        destruct (B1 n m fo1 Hm Eo1) as (f1 & E1 & _); exists f1; exact E1.
    - intros n f1 f2 E1 E2.
      destruct (C1 n f1 E1) as (m1 & fo1 & Hm1 & Eo1 & (Hc1 & _ & _ & Hl1)).
      destruct (C2 n f2 E2) as (m2 & fo2 & Hm2 & Eo2 & (Hc2 & _ & _ & Hl2)).
      rewrite (Same n m2 m1 Hm2 Hm1) in Eo2.
      destruct (FC m1 fo1 fo2 Eo1 Eo2) as [Ec Ea].
      split; [congruence|].
      rewrite (proj1 (life_shape_S _ _ _ _ _ _ _ _ Hl1)), (proj1 (life_shape_S _ _ _ _ _ _ _ _ Hl2)); exact Ea.
    - intros k Hg; specialize (FO k).
      pose proof (rel_bind_ng _ _ _ _ _ _ _ _ k HB1 Hg) as Bd1.
      pose proof (rel_bind_ng _ _ _ _ _ _ _ _ k HB2 Hg) as Bd2.
      pose proof (proj1 V1o) as W1o.
      destruct (binds Σ (vcore vs1) k) as [b1|], (binds Σ (vcore vs1o) k) as [c1|] eqn:Ec1;
        cbn in Bd1; try contradiction;
        destruct (binds Σ (vcore vs2) k) as [b2|], (binds Σ (vcore vs2o) k) as [c2|];
        cbn in Bd2, FO; try contradiction; try discriminate; [|reflexivity].
      destruct Bd1 as (_ & Ho1 & _), Bd2 as (_ & Ho2 & _).
      injection FO as Eo.
      destruct (Preservation.wf_bind _ _ _ _ W1o k c1 Ec1) as (fo & Hfo & _).
      pose proof (link β0 β1 _ _ _ _ _ _ fo HB0 I1 HB1 S1 Ho1 Hfo) as L.
      rewrite <- Eo in Ho2.
      cbn [option_map]; rewrite (r_inj _ _ _ _ _ _ _ _ HB2 _ _ _ Ho2 (I2 _ _ L)); reflexivity.
  Qed.
End SFC.

(** ** With the old catalog's hypotheses of [FailConf] *)
Section Concl.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type}.
  Context (R : K -> St Σ -> St Σ -> Prop) (O : K -> Out Σ -> Out Σ -> Prop) (G : K -> bool).
  Context (prog1 prog2 : C -> @Component K Σ C) (Hcat : forall c, CompS Σ R O G (prog1 c) (prog2 c)).

  Local Notation S := (St Σ).
  Local Notation cbody c := (body Σ (prog1 c)).
  Local Notation CoPair := (Recovery.CoPair Σ prog1).

  Variable Kb : nat.
  Hypothesis HK : forall c, Termination.Bounded Σ Kb (cbody c).
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Progress.Above Σ prog1 c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis Total : forall c k, In k (provs Σ (prog1 c)) -> Confluence.AllDoneProv Σ k (cbody c).
  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), CoPair k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, ServiceSeq.After (CoPair k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.
  Hypothesis HNoRej : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair k a b -> ta <> tb ->
    forall x x' h ob, run a ta x = Some (x', h, ob) -> run b tb x <> None -> run b tb x' <> None.
  Hypothesis NoSpawn : forall c c', ~ Progress.SpawnIn Σ c' (cbody c).
  Hypothesis HProv : forall c ρ evs k s P, Episode.Tr K_eq_dec Σ prog1 c ρ evs (PProvide k s P) ->
    In k (provs Σ (prog1 c)) /\ Episode.find_prov K_eq_dec Σ evs k = None.

  Lemma old_conf : OldConf K_eq_dec Σ prog1.
  Proof.
    intros vs0 vs1 vs2 ls0 H0 N0 R1 R2 Q1 Q2.
    pose proof (cinv_vreach K_eq_dec Σ prog1 Kb HK Total NoSpawn vs0 ls0 H0 N0) as I0.
    pose proof (vinv_reachable K_eq_dec Σ prog1 vs0 ls0 H0) as V0.
    destruct (vlrun_static K_eq_dec Σ prog1 Kb HK rank Hrank NoSpawn Total vs0 vs1 I0 V0 R1) as (_ & _ & S1).
    destruct (vlrun_static K_eq_dec Σ prog1 Kb HK rank Hrank NoSpawn Total vs0 vs2 I0 V0 R2) as (_ & _ & S2).
    destruct (vconfluence_failures K_eq_dec Σ prog1 Kb HK rank Rb Hrank Hbnd Total Hwb HUI HTI HRI HCom
                HNoRej NoSpawn HProv vs0 vs1 vs2 ls0 H0 N0 R1 R2 Q1 Q2) as ((FF & FM) & FP & FC & FO).
    split; [exact S1|]; split; [exact S2|]; split; [exact FF|]; split.
    - intros n f1 f2 e1 e2 E1 L1 E2 L2; exact (proj1 (FM n f1 f2 e1 e2 E1 L1 E2 L2)).
    - split; [exact FP|]; split; [exact FC | exact FO].
  Qed.

  (** Confluence with failures for the rewritten catalog, on the old
      catalog's hypotheses alone. *)
  Theorem vconfluence_failures_subst (vs0 vs1 vs2 : VState Σ) ls0 :
    vrun_labels K_eq_dec Σ prog2 (vinit Σ) ls0 = Some vs0 -> NoReact ls0 ->
    VLRun K_eq_dec Σ prog2 vs0 vs1 -> VLRun K_eq_dec Σ prog2 vs0 vs2 ->
    vquiet K_eq_dec Σ prog2 vs1 -> vquiet K_eq_dec Σ prog2 vs2 ->
    (forall n, Failed Σ (vcore Σ vs1) n <-> Failed Σ (vcore Σ vs2) n) /\
    (forall n f1 f2 e1 e2, fibers Σ (vcore Σ vs1) n = Some f1 -> life Σ f1 = Inactive Σ (Some e1) ->
       fibers Σ (vcore Σ vs2) n = Some f2 -> life Σ f2 = Inactive Σ (Some e2) -> e1 = e2) /\
    (forall n, Present Σ vs1 n <-> Present Σ vs2 n) /\
    (forall n f1 f2, fibers Σ (vcore Σ vs1) n = Some f1 -> fibers Σ (vcore Σ vs2) n = Some f2 ->
       comp Σ f1 = comp Σ f2 /\ is_active Σ (life Σ f1) = is_active Σ (life Σ f2)) /\
    (forall k, G k = false ->
       option_map (owner Σ) (binds Σ (vcore Σ vs1) k) = option_map (owner Σ) (binds Σ (vcore Σ vs2) k)).
  Proof. exact (confluence_failures_back K_eq_dec Σ R O G prog1 prog2 Hcat old_conf vs0 vs1 vs2 ls0). Qed.
End Concl.
