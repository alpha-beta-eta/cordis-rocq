(** * Changing the components of Inactive fibers

    The re-selection extensions re-choose the component of an Inactive
    fiber (its presence set, its selection of optional names) when they
    normalise a final state or at a fiber's first begin. [RFk keep γ F]
    says [F] has the fibers of [γ] with the same lives, parents and
    disposal, components related by [keep], and every installed fiber
    unchanged; [RFk2] adds that children are unchanged too.

    What [keep] holds fixed depends on the extension: the first component
    of a presence-carrying component ([Ext/OptState.v]), or base, scope,
    environment and tick of a keys component (keys' [ScopedSpawn.v],
    [KeysOptionalSpawn.v]). Only [keep_provs] is asked of it: the provided
    keys depend on what [keep] holds fixed. The invariants below then
    carry over to [with_fibers γ F]. *)

From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Preservation Ordering
  Recovery Progress Termination StateInv Episode SpawnConf.
Import ListNotations.

Section Refiber.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation WF := (Preservation.WF K_eq_dec Σ prog).
  Local Notation TInv := (TInvW K_eq_dec Σ prog).
  Local Notation PInv := (PInvW K_eq_dec Σ prog).

  Variable keep : C -> C -> Prop.
  Hypothesis keep_provs : forall c c', keep c c' -> provs Σ (prog c) = provs Σ (prog c').

  Definition RFk (γ : State) (F : nat -> option Fiber) : Prop :=
    (forall m fm, F m = Some fm ->
       exists fm0, fibers γ m = Some fm0 /\ life fm = life fm0 /\ fparent fm = fparent fm0 /\
                   disposed fm = disposed fm0 /\ keep (fcomp fm) (fcomp fm0) /\
                   (is_installed (life fm0) = true -> fm = fm0)) /\
    (forall m fm0, fibers γ m = Some fm0 -> exists fm, F m = Some fm).

  Definition RFk2 (γ : State) (F : nat -> option Fiber) : Prop :=
    RFk γ F /\
    (forall m fm fm0, F m = Some fm -> fibers γ m = Some fm0 -> fparent fm0 <> None -> fm = fm0).

  Lemma rfk_acc_installed (l : @Life K Σ C) u : In u (acc_of l) -> is_installed l = true.
  Proof. destruct l; cbn; [intros []|reflexivity..]. Qed.

  Lemma rfk_installed (γ : State) F m fm0 :
    RFk γ F -> fibers γ m = Some fm0 -> is_installed (life fm0) = true -> F m = Some fm0.
  Proof.
    intros [R1 R2] H0 Hi; destruct (R2 m fm0 H0) as [fm Hm].
    destruct (R1 m fm Hm) as (fm0' & H0' & _ & _ & _ & _ & E).
    rewrite H0 in H0'; injection H0' as <-; rewrite Hm, (E Hi); reflexivity.
  Qed.

  Lemma rfk_wf (γ : State) F : WF γ -> RFk γ F -> WF (with_fibers Σ γ F).
  Proof.
    intros W R; pose proof R as [R1 R2].
    destruct W as [Wn Wp Ws Wpar Wd Wv Wk Wb Wu Wuu]; split; cbn [Calculus.next Calculus.binds Calculus.fibers with_fibers] in *.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & _); eauto.
    - exact Wp.
    - intros m fm m' H I; destruct (R1 m fm H) as (fm0 & H0 & El & _); rewrite El in I; eauto.
    - intros m fm q H Hq; destruct (R1 m fm H) as (fm0 & H0 & _ & Ep & _); rewrite Ep in Hq.
      destruct (Wpar m fm0 q H0 Hq) as (fq & Hq0 & Iq & Uq).
      exists fq; split; [exact (rfk_installed γ F q fq R Hq0 Iq) | auto].
    - intros m m' fm fm' Hne H H'.
      destruct (R1 m fm H) as (fm0 & H0 & _ & _ & _ & Ek & _).
      destruct (R1 m' fm' H') as (fm0' & H0' & _ & _ & _ & Ek' & _).
      unfold fprovs; rewrite (keep_provs _ _ Ek), (keep_provs _ _ Ek'); eauto.
    - intros m fm k p H I; destruct (R1 m fm H) as (fm0 & H0 & El & _); rewrite El in I; eauto.
    - intros m fm H I; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & Eq).
      rewrite El in I; rewrite (Eq I); eauto.
    - intros k b Hb; destruct (Wb k b Hb) as (fo & Ho & Io & Ko & Uo).
      exists fo; repeat split; auto; exact (rfk_installed γ F _ fo R Ho Io).
    - intros m fm k p H I; destruct (R1 m fm H) as (fm0 & H0 & El & _); rewrite El in I; eauto.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _).
      pose proof (Wuu m fm0 H0) as U; rewrite El; exact U.
  Qed.

  Lemma rfk_item (γ : State) F k p t :
    RFk γ F -> (Item Σ (with_fibers Σ γ F) k p t <-> Item Σ γ k p t).
  Proof.
    intros [R1 R2]; unfold Item, uacc; cbn [Calculus.fibers with_fibers]; split.
    - intros (m & fm & g & H & I); destruct (R1 m fm H) as (fm0 & H0 & El & _).
      rewrite El in I; eauto.
    - intros (m & fm0 & g & H0 & I); destruct (R2 m fm0 H0) as [fm H].
      destruct (R1 m fm H) as (fm0' & H0' & El & _); rewrite H0 in H0'; injection H0' as <-.
      exists m, fm, g; rewrite El; auto.
  Qed.

  Lemma rfk2_tinv (γ : State) F : TInv γ -> RFk2 γ F -> TInv (with_fibers Σ γ F).
  Proof.
    intros [W [PF PT] [U Sp] SO] [R E2]; pose proof R as [R1 R2].
    assert (Hpar : forall x fx m, F x = Some fx -> In (USpawn Σ m) (acc_of (life fx)) ->
              fibers γ x = Some fx /\
              forall fm, F m = Some fm -> fibers γ m = Some fm /\ fparent fm = Some x).
    { intros x fx m Hx Hu.
      destruct (R1 x fx Hx) as (fx0 & Hx0 & El & _ & _ & _ & Ei).
      assert (Ins : is_installed (life fx0) = true) by (rewrite El in Hu; exact (rfk_acc_installed _ _ Hu)).
      pose proof (Ei Ins) as Efx; subst fx; split; [exact Hx0|].
      intros fm Hm; destruct (R1 m fm Hm) as (fm0 & Hm0 & _ & Ep & _).
      pose proof (SO x fx0 m fm0 Hx0 Hu Hm0) as Hp0.
      rewrite (E2 m fm fm0 Hm Hm0 ltac:(rewrite Hp0; discriminate)); auto. }
    split.
    - exact (rfk_wf γ F W R).
    - split.
      + intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
        destruct (is_installed (life fm0)) eqn:Hi.
        * rewrite (E eq_refl); exact (PF m fm0 H0).
        * destruct (life fm0) as [z| | |] eqn:L; try discriminate.
          exact (ProvF_inactive Σ prog _ fm z El).
      + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
        destruct (R1 m1 f1 H1) as (f1' & H1' & E1 & _), (R1 m2 f2 H2) as (f2' & H2' & Ee & _).
        rewrite E1 in I1; rewrite Ee in I2; exact (PT m1 m2 f1' f2' k1 p1 g1 k2 p2 g2 t Hne H1' H2' I1 I2).
    - split; [exact U|].
      intros x fx m fm Hx Hu Hm; destruct (Hpar x fx m Hx Hu) as [Hx0 Hc].
      destruct (Hc fm Hm) as [Hm0 _]; exact (Sp x fx m fm Hx0 Hu Hm0).
    - intros x fx m fm Hx Hu Hm; destruct (Hpar x fx m Hx Hu) as [_ Hc].
      exact (proj2 (Hc fm Hm)).
  Qed.

  Lemma rfk2_pinv (γ : State) F : PInv γ -> RFk2 γ F -> PInv (with_fibers Σ γ F).
  Proof.
    intros [T [_ SG SI0] EP] R2; pose proof R2 as [R E2]; pose proof R as [R1 R0].
    pose proof (rfk2_tinv γ F T R2) as T'.
    pose proof T as [_ _ _ SO].
    split; [exact T' | split |].
    - exact (conj (tw_wf _ _ _ _ T') (tw_prov _ _ _ _ T')).
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); exact (SG m fm0 H0).
      + unfold GF, uacc; rewrite El; destruct (life fm0); try discriminate; cbn.
        split; [constructor | intros k p t g []].
    - intros k b Hb; destruct (SI0 k b Hb) as (s0 & L & s & Hi & [Hs HL] & Rp & E).
      exists s0, L, s; split; [exact Hi|]; split; [split; [exact Hs|]|split; [exact Rp | exact E]].
      intros a t; rewrite (HL a t); cbn [Calculus.oplog with_fibers].
      rewrite (rfk_item γ F k (pid Σ b) t R); reflexivity.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); pose proof (EP m fm0 H0) as Ep.
        assert (Hcorr : forall c w acc evs, acc = acc_of (life fm0) ->
                  Corr K_eq_dec Σ prog γ c w acc evs ->
                  Corr K_eq_dec Σ prog (with_fibers Σ γ F) c w acc evs).
        { intros c w acc evs Ea Co; apply (corr_mono K_eq_dec Σ prog γ _ c w acc evs Co);
            [intros; reflexivity | intros; reflexivity|].
          intros x Hx fm' Hm'; cbn [Calculus.fibers with_fibers] in Hm'.
          destruct (R1 x fm' Hm') as (fx0 & Hx0 & _).
          rewrite Ea in Hx; pose proof (SO m fm0 x fx0 H0 Hx Hx0) as Hp.
          rewrite (E2 x fm' fx0 Hm' Hx0 ltac:(rewrite Hp; discriminate)); eauto. }
        unfold epl in *; destruct (life fm0) as [|P acc w|acc w|] eqn:L; try exact Logic.I;
          destruct Ep as (evs & Tr0 & Co); exists evs; split; try exact Tr0;
          apply Hcorr; auto.
      + unfold epl; rewrite El; destruct (life fm0); try discriminate; exact Logic.I.
  Qed.

  Lemma rfk_sl (γ : State) F : SLInv Σ γ -> RFk γ F -> SLInv Σ (with_fibers Σ γ F).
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
End Refiber.
