(** * L5 with reactions in the run (docs/LOCALITY.md, L5)

    [ReachTight.v] shows that after a restart at a settled state every
    Active fiber of the actual reach ([ReachTight.ConeA]) moves in every
    lifecycle run to a quiet state. Here the run may also contain
    reactions, at any fiber. A reaction pushes a spawn item on an Active
    fiber's undo list and leaves it Active with the same view
    ([ReachReact.Grown]); that is not moving. So the statement is:

    - [reach_L5_react]: no run of lifecycle steps and reactions from the
      state after the restart to a quiet state keeps such a fiber
      [Grown] from its record at [γ0] throughout ([GRun]).

    This is stronger than [ReachTight.reach_L5] even without reactions,
    where [Grown] is equality. The proof is [ReachTight]'s: a dependent
    that has not moved still resolves its provider's provision, so the
    guard [held] stops every undo of the provider; a child that has not
    moved is still present, so its parent cannot undo its spawn. A
    reaction does not help: it needs an Active fiber that is not
    disposed, it leaves the view (and so what the fiber resolves) as it
    was, and it touches no other present fiber. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence Dynamic Locality Reach ReachReact ReachTight.
Import ListNotations.

Section ReachTightR.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation view_of := (view_of Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation held := (@held K Σ C).
  Local Notation set_fiber := (@set_fiber K Σ C).
  Local Notation mkFiber := (@mkFiber K Σ C).
  Local Notation undo_step := (@undo_step K K_eq_dec Σ C).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation creacts c := (reacts Σ (prog c)).
  Local Notation Grown := (@ReachReact.Grown K Σ C).
  Local Notation BadF := (@ReachTight.BadF K Σ C).
  Local Notation Bad := (@ReachTight.Bad K Σ C).

  Variable Kb : nat.
  Hypothesis HK : forall c, Bounded Σ Kb (body Σ (prog c)).
  Variable rank : C -> nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hwf : well_founded (fun c' c => Above Σ prog c c').

  Local Notation TInv := (TInv K_eq_dec Σ prog Kb).

  (** A step of the run: a lifecycle step or a reaction. *)
  Definition RStep (ℓ : @Label C) : Prop :=
    (exists x, In ℓ (lifecycle_labels x)) \/ (exists x i, ℓ = OReact x i).

  (** Runs along which fiber [n] stays [Grown] from [f]. *)
  Inductive GRun (n : nat) (f : Fiber) : State -> State -> Prop :=
  | gr_nil γ fn : fibers γ n = Some fn -> Grown f fn -> GRun n f γ γ
  | gr_cons γ ℓ γa γb fn : fibers γ n = Some fn -> Grown f fn -> RStep ℓ ->
      step γ ℓ = Some γa -> GRun n f γa γb -> GRun n f γ γb.

  Lemma grun_first n f γa γb : GRun n f γa γb -> exists fn, fibers γa n = Some fn /\ Grown f fn.
  Proof. intros H; destruct H; eauto. Qed.

  Lemma grun_tinv n f γa γb : GRun n f γa γb -> TInv γa -> TInv γb.
  Proof.
    induction 1 as [γ|γ ℓ γa γb fn _ _ _ Hs _ IH]; intros T; [exact T|].
    exact (IH (tinv_step K_eq_dec Σ prog Kb HK γ γa ℓ T Hs)).
  Qed.

  Lemma grown_active_life (f1 f : Fiber) acc w :
    Grown f1 f -> life f1 = Active Σ acc w ->
    exists acc', life f = Active Σ acc' w /\ forall u, In u acc -> In u acc'.
  Proof.
    intros (_ & _ & _ & [E|(acc0 & w0 & pre & E1 & E2 & _)]) Hl.
    - exists acc; rewrite E, Hl; split; [reflexivity|auto].
    - rewrite Hl in E1; injection E1 as <- <-.
      exists (pre ++ acc); split; [exact E2|intros u Hu; apply in_or_app; right; exact Hu].
  Qed.

  Lemma grown_trans f1 f2 f3 : Grown f1 f2 -> Grown f2 f3 -> Grown f1 f3.
  Proof.
    intros (C1 & P1 & D1 & L1) (C2 & P2 & D2 & L2).
    split; [congruence|split; [congruence|split; [congruence|]]].
    destruct L2 as [E2|(acc2 & w2 & pre2 & E21 & E22 & A2)].
    - rewrite E2; exact L1.
    - right; destruct L1 as [E1|(acc1 & w1 & pre1 & E11 & E12 & A1)].
      + exists acc2, w2, pre2; rewrite <- E1; auto.
      + rewrite E12 in E21; injection E21 as <- <-.
        exists acc1, w1, (pre2 ++ pre1); split; [exact E11|split; [rewrite <- app_assoc; exact E22|]].
        intros u Hu; apply in_app_or in Hu as [Hu|Hu]; [exact (A2 u Hu)|exact (A1 u Hu)].
  Qed.

  (** The shape of a reaction, with the disposal flag. *)
  Lemma react_at γ γ' x i fx :
    TInv γ -> fibers γ x = Some fx -> step γ (OReact x i) = Some γ' ->
    disposed fx = false /\ exists acc w, life fx = Active Σ acc w /\
      fibers γ' x = Some (mkFiber (fcomp fx) (parent fx) (disposed fx) (Active Σ (USpawn Σ (next γ) :: acc) w)) /\
      (forall y, y <> x -> y <> next γ -> fibers γ' y = fibers γ y).
  Proof.
    intros T Hx Hs.
    destruct (react_shape K_eq_dec Σ prog Kb γ γ' x i T Hs)
      as (f & acc & w & c & Hf & Hl & Hc & _ & Hx' & _ & Hoth & _).
    rewrite Hx in Hf; injection Hf as <-.
    split.
    - cbn [step] in Hs; rewrite Hx, Hl, Hc in Hs.
      destruct (disposed fx); [discriminate|reflexivity].
    - exists acc, w; auto.
  Qed.

  (** ** Pinning, with reactions *)
  Definition GB (m : nat) (fm0 : Fiber) (u : Undo) (γ : State) : Prop :=
    exists fm, fibers γ m = Some fm /\ (Grown fm0 fm \/ BadF u fm).

  Section Pin.
    Variables (m : nat) (fm0 : Fiber) (acc0 : list Undo) (w0 : @View K) (u : Undo).
    Variables (n : nat) (fn0 : Fiber).
    Hypothesis Hl0 : life fm0 = Active Σ acc0 w0.
    Hypothesis Hu0 : In u acc0.
    (** While [n] stays grown from its record, no undo of [m] removes [u]. *)
    Hypothesis Block : forall γ fn fm u' acc' w z γ',
      TInv γ -> fibers γ n = Some fn -> Grown fn0 fn -> fibers γ m = Some fm ->
      life fm = Unloading Σ (u' :: acc') w z -> In u (u' :: acc') ->
      held γ m (u' :: acc') = false ->
      undo_step γ m fm u' acc' w z = Some γ' -> In u acc'.

    Ltac bad_out :=
      match goal with |- (_ \/ ?B) /\ _ =>
        let H := fresh "B" in assert (H : B); [|split; [right; exact H|intros _; exact H]]
      end.

    Lemma step_m γ γ' ℓ fm fn :
      TInv γ -> fibers γ n = Some fn -> Grown fn0 fn -> RStep ℓ -> step γ ℓ = Some γ' ->
      fibers γ m = Some fm -> Grown fm0 fm \/ BadF u fm ->
      exists fm', fibers γ' m = Some fm' /\ (Grown fm0 fm' \/ BadF u fm') /\ (BadF u fm -> BadF u fm').
    Proof.
      intros T Hn Hgn [(x & Hin)|(x & i & ->)] Hs Hm Hfm.
      - destruct (Nat.eq_dec x m) as [->|Hxm].
        + destruct Hfm as [Hg|(Hu & [(acc & w & z & Hl)|(Hd & acc & w & Hl)])].
          * destruct (grown_active_life fm0 fm acc0 w0 Hg Hl0) as (acc & Hl & Hsub).
            rewrite (active_step K_eq_dec Σ prog γ γ' m fm acc w0 ℓ Hm Hl Hin Hs).
            eexists; split; [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|bad_out].
            split; [cbn; exact (Hsub u Hu0)|left; do 3 eexists; reflexivity].
          * destruct (unloading_step K_eq_dec Σ prog γ γ' m fm acc w z ℓ Hm Hl Hin Hs)
              as [(u' & acc' & -> & Hh & Hun)|[(y & g & Hg & ->)| ->]].
            -- destruct (ReachTight.undo_step_shape K_eq_dec Σ γ γ' m fm u' acc' w z Hun) as (Hf' & _ & _).
               eexists; split; [rewrite Hf', fibers_set_life, Nat.eqb_refl; reflexivity|bad_out].
               split; [|left; do 3 eexists; reflexivity].
               rewrite Hl in Hu; exact (Block γ fn fm u' acc' w z γ' T Hn Hgn Hm Hl Hu Hh Hun).
            -- destruct (Nat.eq_dec m y) as [<-|Hmy].
               ++ rewrite Hm in Hg; injection Hg as <-.
                  eexists; split.
                  ** unfold set_fiber, with_fibers, fupd; cbn [Calculus.fibers].
                     rewrite Nat.eqb_refl; reflexivity.
                  ** bad_out; split; [exact Hu|left; exists acc, w, z; exact Hl].
               ++ exists fm; split.
                  ** unfold set_fiber, with_fibers, fupd; cbn [Calculus.fibers].
                     destruct (Nat.eqb_spec m y); [contradiction|exact Hm].
                  ** bad_out; split; [exact Hu|left; exists acc, w, z; exact Hl].
            -- rewrite Hl in Hu; destruct Hu.
          * rewrite (active_step K_eq_dec Σ prog γ γ' m fm acc w ℓ Hm Hl Hin Hs).
            eexists; split; [rewrite fibers_set_life, Nat.eqb_refl; reflexivity|bad_out].
            split; [rewrite Hl in Hu; exact Hu|left; do 3 eexists; reflexivity].
        + destruct (lstep_present K_eq_dec Σ prog γ γ' x ℓ Hin Hs) as [fx Hfx].
          destruct (lstep_effects K_eq_dec Σ prog Kb rank Hrank γ γ' x ℓ fx T Hin Hs Hfx)
            as (E1 & _).
          destruct (E1 m fm (fun E => Hxm (eq_sym E)) Hm) as [H|[H _]].
          * exists fm; split; [exact H|split; [exact Hfm|intros B; exact B]].
          * eexists; split; [exact H|bad_out].
            destruct Hfm as [Hg|(Hu & [Hun|(_ & Ha)])].
            -- destruct (grown_active_life fm0 fm acc0 w0 Hg Hl0) as (acc & Hl & Hsub).
               split; [cbn; rewrite Hl; exact (Hsub u Hu0)|right; split; [reflexivity|]].
               exists acc, w0; exact Hl.
            -- split; [exact Hu|left; exact Hun].
            -- split; [exact Hu|right; split; [reflexivity|exact Ha]].
      - pose proof (wf_names _ _ _ _ (t_wf _ _ _ _ _ T) m fm Hm) as Hmn.
        destruct (Nat.eq_dec x m) as [->|Hxm].
        + destruct (react_at γ γ' m i fm T Hm Hs) as (Hd & acc & w & Hl & Hm' & _).
          eexists; split; [exact Hm'|].
          destruct Hfm as [Hg|(_ & [(acc1 & w1 & z1 & Hl1)|(Hd1 & _)])];
            [|rewrite Hl in Hl1; discriminate|rewrite Hd in Hd1; discriminate].
          split; [left; exact (grown_trans _ _ _ Hg (grown_react Σ fm fm acc w (next γ) (grown_refl Σ fm) Hl))|].
          intros (_ & [(acc1 & w1 & z1 & Hl1)|(Hd1 & _)]); [rewrite Hl in Hl1; discriminate|rewrite Hd in Hd1; discriminate].
        + destruct (fibers γ x) as [fx|] eqn:Hx; [|cbn [step] in Hs; rewrite Hx in Hs; discriminate].
          destruct (react_at γ γ' x i fx T Hx Hs) as (_ & _ & _ & _ & _ & Hoth).
          exists fm; split; [rewrite (Hoth m (fun E => Hxm (eq_sym E)) ltac:(lia)); exact Hm|].
          split; [exact Hfm|intros B; exact B].
    Qed.

    Lemma bad_persist γa γb :
      GRun n fn0 γa γb -> TInv γa -> Bad m u γa -> Bad m u γb.
    Proof.
      induction 1 as [γ|γ ℓ γa γb fn Hn Hgn Hst Hs _ IH]; intros T B; [exact B|].
      apply IH; [exact (tinv_step K_eq_dec Σ prog Kb HK γ γa ℓ T Hs)|].
      destruct B as (fm & Hm & Hb).
      destruct (step_m γ γa ℓ fm fn T Hn Hgn Hst Hs Hm (or_intror Hb)) as (fm' & Hm' & _ & Hb').
      exists fm'; split; [exact Hm'|exact (Hb' Hb)].
    Qed.

    Lemma pin γa γb :
      GRun n fn0 γa γb -> TInv γa -> GB m fm0 u γa -> settled Σ prog γb ->
      GRun m fm0 γa γb.
    Proof.
      induction 1 as [γ fn Hn Hgn|γ ℓ γa γb fn Hn Hgn Hst Hs Hr IH]; intros T (fm & Hm & Hfm) Hset.
      - destruct Hfm as [Hg|Hb]; [exact (gr_nil m fm0 γ fm Hm Hg)|].
        exfalso; exact (bad_unsettled Σ prog γ m u Hset (ex_intro _ fm (conj Hm Hb))).
      - destruct Hfm as [Hg|Hb].
        + apply (gr_cons m fm0 γ ℓ γa γb fm Hm Hg Hst Hs).
          apply IH; [exact (tinv_step K_eq_dec Σ prog Kb HK γ γa ℓ T Hs)| |exact Hset].
          destruct (step_m γ γa ℓ fm fn T Hn Hgn Hst Hs Hm (or_introl Hg)) as (fm' & Hm' & Hfm' & _).
          exists fm'; auto.
        + exfalso; apply (bad_unsettled Σ prog γb m u Hset).
          apply (bad_persist γ γb); [exact (gr_cons n fn0 γ ℓ γa γb fn Hn Hgn Hst Hs Hr)
                                    |exact T|exists fm; auto].
    Qed.
  End Pin.
  Lemma grown_view (f1 f : Fiber) acc w :
    Grown f1 f -> life f1 = Active Σ acc w ->
    is_installed Σ (life f) = true /\ view_of (life f) = w.
  Proof.
    intros Hg Hl; destruct (grown_active_life f1 f acc w Hg Hl) as (acc' & Hl' & _).
    rewrite Hl'; split; reflexivity.
  Qed.

  (** ** The actual reach of a restart, with reactions in the run *)
  Section Restart.
    Variables (γ0 γ1 : State) (n0 : nat).
    Hypothesis Ht0 : TInv γ0.
    Hypothesis Hset : settled Σ prog γ0.
    Hypothesis Hs : step γ0 (ORestart n0) = Some γ1.

    Local Notation ConeA := (ConeA Σ prog γ0 n0).

    Definition Moves (n : nat) : Prop :=
      forall fn0 acc w γ, fibers γ0 n = Some fn0 -> life fn0 = Active Σ acc w ->
        quiet K_eq_dec Σ prog γ -> GRun n fn0 γ1 γ -> False.

    Lemma gb_init m fm0 acc0 w0 u :
      fibers γ0 m = Some fm0 -> life fm0 = Active Σ acc0 w0 -> In u acc0 -> GB m fm0 u γ1.
    Proof.
      intros Hm Hl Hu; destruct (restart_facts K_eq_dec Σ prog γ0 γ1 n0 Hset Hs)
        as (g & acc & w & Hg & Hgl & Hg1 & Hrest).
      destruct (Nat.eq_dec m n0) as [->|Hmn].
      - rewrite Hg in Hm; injection Hm as <-; rewrite Hl in Hgl; injection Hgl as <- <-.
        eexists; split; [exact Hg1|right; split; [exact Hu|left; do 3 eexists; reflexivity]].
      - exists fm0; split; [rewrite (Hrest m Hmn); exact Hm|left; exact (grown_refl Σ fm0)].
    Qed.

    Lemma moves_all n : ConeA n -> Moves n.
    Proof.
      pose proof (t_wf _ _ _ _ _ Ht0) as W.
      pose proof (tinv_step K_eq_dec Σ prog Kb HK γ0 γ1 (ORestart n0) Ht0 Hs) as Ht1.
      induction 1 as [|m n fn k b _ IH Hn Hk Hb Ho|n m fn Hn Hp _ IH];
        intros fn0 accn wn γ Hn0 Hl Q Hcr.
      - (* the restarted fiber is Unloading at [γ1] *)
        destruct (restart_facts K_eq_dec Σ prog γ0 γ1 n0 Hset Hs) as (g & acc & w & Hg & Hgl & Hg1 & _).
        destruct (grun_first _ _ _ _ Hcr) as (fn & H1 & Hgr); rewrite Hg1 in H1; injection H1 as <-.
        destruct (grown_active_life fn0 _ accn wn Hgr Hl) as (acc' & Hl' & _); discriminate.
      - (* a dependent pins its provider *)
        rewrite Hn in Hn0; injection Hn0 as <-.
        destruct (Nat.eq_dec n m) as [->|Hnm]; [exact (IH fn accn wn γ Hn Hl Q Hcr)|].
        pose proof (Hset n fn Hn) as Sn; unfold Progress.settled_fiber in Sn; rewrite Hl in Sn.
        unfold Calculus.target in Sn; rewrite Hn in Sn.
        destruct (disposed fn); [discriminate|].
        destruct (resolve_in Σ γ0 _ wn k Sn Hk) as (p & Hv & Hkp).
        destruct (wf_bind _ _ _ _ W k b Hb) as (fo & Hfo & _ & _ & Hup).
        unfold Calculus.visible in Hv; rewrite Hb, Hfo in Hv.
        destruct (life fo) as [z|P acco wo|acco wo|acco wo z] eqn:Hlo; cbn in Hv; try discriminate.
        injection Hv as Hp; rewrite Ho in Hfo.
        apply (IH fo acco wo γ Hfo Hlo Q).
        apply (pin m fo acco wo (UProv Σ k (pid b)) n fn Hlo); auto.
        + intros γ' fn' fm u' acc' w z γ'' T Hnγ Hgn Hmγ Hlm Hu Hh _; exfalso.
          rewrite (held_by Σ γ' m (u' :: acc') k (pid b) Hu) in Hh; [discriminate|].
          destruct (grown_view fn fn' accn wn Hgn Hl) as [Hi Hvw].
          apply (relied_by K_eq_dec Σ prog γ' m n fn' k (pid b) (t_wf _ _ _ _ _ T) Hnγ Hnm Hi).
          rewrite Hvw, Hp; exact Hkp.
        + apply (gb_init m fo acco wo); auto.
        + exact (quiet_settled K_eq_dec Σ prog Hwf γ
                   (t_wf _ _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1))
                   (t_inv2 _ _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1)) Q).
      - (* a child pins its parent *)
        rewrite Hn in Hn0; injection Hn0 as <-.
        destruct (Nat.eq_dec n m) as [->|Hnm]; [exact (IH fn accn wn γ Hn Hl Q Hcr)|].
        destruct (wf_parent _ _ _ _ W n fn m Hn Hp) as (fq & Hq & Hi & Hsp).
        pose proof (Hset m fq Hq) as Sm; unfold Progress.settled_fiber in Sm.
        destruct (life fq) as [z|P accq wq|accq wq|accq wq z] eqn:Hlq;
          try contradiction; try discriminate Hi.
        apply (IH fq accq wq γ Hq Hlq Q).
        apply (pin m fq accq wq (USpawn Σ n) n fn Hlq); auto.
        + intros γ' fn' fm u' acc' w z γ'' _ Hnγ _ _ _ Hu _ Hun.
          destruct Hu as [ -> | Hu]; [|exact Hu].
          destruct (ReachTight.undo_step_shape K_eq_dec Σ γ' γ'' m fm (USpawn Σ n) acc' w z Hun) as (_ & Hx & _).
          rewrite (Hx n eq_refl) in Hnγ; discriminate.
        + apply (gb_init m fq accq wq); auto.
        + exact (quiet_settled K_eq_dec Σ prog Hwf γ
                   (t_wf _ _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1))
                   (t_inv2 _ _ _ _ _ (grun_tinv _ _ _ _ Hcr Ht1)) Q).
    Qed.
  End Restart.

  (** L5 with reactions. After a restart at a settled state, every fiber
      of the actual reach that was Active moves in every run of lifecycle
      steps and reactions that ends quiet: no such run keeps it grown from
      its record throughout. *)
  Theorem reach_L5_react γ0 γ1 n0 n f acc w γ :
    TInv γ0 -> settled Σ prog γ0 -> step γ0 (ORestart n0) = Some γ1 ->
    ConeA Σ prog γ0 n0 n -> fibers γ0 n = Some f -> life f = Active Σ acc w ->
    quiet K_eq_dec Σ prog γ -> ~ GRun n f γ1 γ.
  Proof.
    intros Ht0 Hset Hs Hc Hf Hl Q Hcr.
    exact (moves_all γ0 γ1 n0 Ht0 Hset Hs n Hc f acc w γ Hf Hl Q Hcr).
  Qed.
End ReachTightR.
