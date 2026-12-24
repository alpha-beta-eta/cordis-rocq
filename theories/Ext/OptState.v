(** * Extension 1: confluence of service states with optional dependencies

    Counterpart of [StateConf.state_confluence] (components that spawn
    nothing): two extended lifecycle executions from a common state that
    end quiet with no fiber failed leave every bound key with service
    states related by ≃.

    The core proof compares two final states through the invariant [PInv]
    (each binding's state replays its pending operations; each Active
    fiber's accumulator is an ideal trace of its program) and asks that
    corresponding fibers have equal components. Two things change.
    - [PInv] must survive the extension's non-core move, re-choosing the
      presence of an Inactive fiber. More generally it survives any change
      of the components of Inactive fibers that keeps their base
      components ([RF], [rf_pinv]): an Inactive fiber holds no undo item
      and no trace.
    - At a final state an Inactive fiber may keep a stale presence, so two
      final states need not have equal components there. They are
      normalised first ([norm]): every Inactive fiber takes the presence of
      the final state. Normalising keeps [PInv], the bindings, and
      settledness; and by [xcontrol_confluence] the two normalised states
      have equal components everywhere. The core comparison then applies. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode StateConf Refiber.
From Cordis Require Import Ext.Optional Ext.OptProgress Ext.OptConfluence.
Import ListNotations.

Section OptState.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}).
  Context (xprog : C -> @XComponent K Σ C).

  Local Notation CC := (@Optional.C' K C).
  Local Notation State := (@State K Σ CC).
  Local Notation Fiber := (@Fiber K Σ CC).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation fparent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation is_active := (is_active Σ).
  Local Notation is_installed := (is_installed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation owner := (owner Σ).
  Local Notation bst := (bst Σ).
  Local Notation prog' := (prog' K_eq_dec Σ xprog).
  Local Notation step := (step K_eq_dec Σ prog').
  Local Notation xstep := (xstep K_eq_dec Σ xprog).
  Local Notation recomp := (recomp Σ xprog).
  Local Notation present := (present Σ xprog).
  Local Notation WF := (WF K_eq_dec Σ prog').

  (** ** Hypotheses *)
  Variable xrank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', XAbove Σ xprog c c' -> xrank c < xrank c'.
  Hypothesis Hbnd : forall c, xrank c <= Rb.
  Hypothesis xNoSpawn : forall c T c', ~ SpawnIn Σ c' (xbody Σ (xprog c) T).
  Hypothesis xTotal : forall c T k, In k (xprovs Σ (xprog c)) -> AllDoneProv Σ k (xbody Σ (xprog c) T).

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

  Local Notation Hrank' := (Hrank' K_eq_dec Σ xprog xrank Hrank xNoSpawn).
  Local Notation Total' := (Total' K_eq_dec Σ xprog xTotal).
  Local Notation CInv := (CInv K_eq_dec Σ prog').
  Local Notation PInv := (PInv K_eq_dec Σ prog').
  Local Notation rank' := (fun x : CC => xrank (fst x)).
  Local Notation pinv_step :=
    (pinv_step K_eq_dec Σ prog' rank' Hrank' Total' Hwb HUI HTI HRI HCom).

  (** ** Changing the components of Inactive fibers *)

  (** [F] has the fibers of [γ], with the same lives, parents, disposal
      and base components; an installed fiber is unchanged. *)
  Definition RF (γ : State) (F : nat -> option Fiber) : Prop :=
    (forall m fm, F m = Some fm ->
       exists fm0, fibers γ m = Some fm0 /\ life fm = life fm0 /\ fparent fm = fparent fm0 /\
                   disposed fm = disposed fm0 /\ fst (fcomp fm) = fst (fcomp fm0) /\
                   (is_installed (life fm0) = true -> fm = fm0)) /\
    (forall m fm0, fibers γ m = Some fm0 -> exists fm, F m = Some fm).

  (** [RF] is [Refiber.RFk] with the first component kept. *)
  Definition xkeep (x y : CC) : Prop := fst x = fst y.

  Lemma xkeep_provs x y : xkeep x y -> provs Σ (prog' x) = provs Σ (prog' y).
  Proof. intros E; unfold Optional.prog'; cbn [provs]; rewrite E; reflexivity. Qed.

  Lemma rf_k (γ : State) F : RF γ F -> RFk Σ xkeep γ F.
  Proof. intros R; exact R. Qed.

  Lemma rf_wf (γ : State) F : WF γ -> RF γ F -> WF (with_fibers Σ γ F).
  Proof. intros W R; exact (rfk_wf K_eq_dec Σ prog' xkeep xkeep_provs γ F W (rf_k γ F R)). Qed.
  Lemma rf_cinv (γ : State) F : CInv γ -> RF γ F -> CInv (with_fibers Σ γ F).
  Proof.
    intros [[W [PF PT] [U _] _] PI NS] R; pose proof R as [R1 R2].
    assert (NS' : NoSpawnInv Σ (with_fibers Σ γ F)).
    { intros m fm x H Hu; destruct (R1 m fm H) as (fm0 & H0 & El & _).
      rewrite El in Hu; exact (NS m fm0 x H0 Hu). }
    split; [split|..]; [exact (rf_wf γ F W R)| | | | |exact NS'].
    - split.
      + intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
        destruct (is_installed (life fm0)) eqn:Hi.
        * rewrite (E eq_refl); exact (PF m fm0 H0).
        * destruct (life fm0) as [z| | |] eqn:L; try discriminate.
          exact (ProvF_inactive Σ prog' _ fm z El).
      + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
        destruct (R1 m1 f1 H1) as (f1' & H1' & E1 & _), (R1 m2 f2 H2) as (f2' & H2' & E2 & _).
        rewrite E1 in I1; rewrite E2 in I2; exact (PT m1 m2 f1' f2' k1 p1 g1 k2 p2 g2 t Hne H1' H2' I1 I2).
    - split; [exact U|]; intros x fx m fm Hx Hu; destruct (NS' x fx m Hx Hu).
    - intros x fx m fm Hx Hu; destruct (NS' x fx m Hx Hu).
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); exact (PI m fm0 H0).
      + unfold PIF; rewrite El; destruct (life fm0); try discriminate; exact Logic.I.
  Qed.

  Lemma rf_item (γ : State) F k p t :
    RF γ F -> (Item Σ (with_fibers Σ γ F) k p t <-> Item Σ γ k p t).
  Proof. intros R; exact (rfk_item Σ xkeep γ F k p t (rf_k γ F R)). Qed.
  Lemma rf_pinv (γ : State) F : PInv γ -> CInv γ -> RF γ F -> PInv (with_fibers Σ γ F).
  Proof.
    intros [[SC SG SI] EP] CI R; pose proof R as [R1 R2].
    pose proof (c_ns _ _ _ _ CI) as NS.
    pose proof (rf_cinv γ F CI R) as CI'.
    split; [split|].
    - exact (cinv_0 _ _ _ _ CI').
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); exact (SG m fm0 H0).
      + unfold GF, uacc; rewrite El; destruct (life fm0); try discriminate; cbn.
        split; [constructor | intros k p t g []].
    - intros k b Hb; destruct (SI k b Hb) as (s0 & L & s & Hi & [Hs HL] & Rp & E).
      exists s0, L, s; split; [exact Hi|]; split; [split; [exact Hs|]|split; [exact Rp | exact E]].
      intros a t; rewrite (HL a t); cbn [Calculus.oplog with_fibers].
      rewrite (rf_item γ F k (pid Σ b) t R); reflexivity.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); pose proof (EP m fm0 H0) as Ep.
        assert (Hcorr : forall c w acc evs, (forall x, ~ In (USpawn Σ x) acc) ->
                  Corr K_eq_dec Σ prog' γ c w acc evs ->
                  Corr K_eq_dec Σ prog' (with_fibers Σ γ F) c w acc evs).
        { intros c w acc evs Nsp Co; apply (corr_mono K_eq_dec Σ prog' γ _ c w acc evs Co);
            [intros; reflexivity | intros; reflexivity | intros x Hx; destruct (Nsp x Hx)]. }
        unfold epl in *; destruct (life fm0) as [|P acc w|acc w|] eqn:L; try exact Logic.I;
          destruct Ep as (evs & T & Co); exists evs; split; [exact T| |exact T|];
          apply Hcorr; [| exact Co | | exact Co];
          intros x Hx; apply (NS m fm0 x H0); rewrite L; exact Hx.
      + unfold epl; rewrite El; destruct (life fm0); try discriminate; exact Logic.I.
  Qed.

  (** Re-choosing presence is such a change. *)
  Lemma rf_recomp (γ : State) n f :
    fibers γ n = Some f -> is_installed (life f) = false ->
    RF γ (Calculus.fibers Σ (recomp γ n f)).
  Proof.
    intros Hn Hi; split.
    - intros m fm H; rewrite fibers_recomp in H.
      destruct (Nat.eqb_spec m n) as [->|]; [injection H as <-|].
      + exists f; repeat split; try reflexivity; [exact Hn | intros E; congruence].
      + exists fm; repeat split; auto.
    - intros m fm0 H0; rewrite fibers_recomp; destruct (Nat.eqb_spec m n); eauto.
  Qed.

  Lemma recomp_with (γ : State) n f : recomp γ n f = with_fibers Σ γ (Calculus.fibers Σ (recomp γ n f)).
  Proof. reflexivity. Qed.

  (** ** Extended runs keep [PInv] *)

  (** ** Normalising a final state *)
  Definition nfib (γ : State) (f : Fiber) : Fiber :=
    if is_installed (life f) then f
    else mkFiber Σ (fst (fcomp f), present γ (fst (fcomp f))) (fparent f) (disposed f) (life f).

  Definition norm (γ : State) : State :=
    with_fibers Σ γ (fun m => option_map (nfib γ) (fibers γ m)).

  Lemma rf_norm (γ : State) : RF γ (fun m => option_map (nfib γ) (fibers γ m)).
  Proof.
    split.
    - intros m fm H; destruct (fibers γ m) as [fm0|] eqn:H0; [|discriminate].
      cbn in H; injection H as <-; exists fm0; unfold nfib.
      destruct (is_installed (life fm0)) eqn:Hi.
      + split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
        split; [reflexivity|]; split; [reflexivity|]; intros _; reflexivity.
      + split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|].
        split; [reflexivity|]; split; [reflexivity|]; intros E; discriminate E.
    - intros m fm0 H0; rewrite H0; cbn; eauto.
  Qed.

  Lemma visible_rf (γ : State) F k : RF γ F -> visible Σ (with_fibers Σ γ F) k = visible Σ γ k.
  Proof.
    intros [R1 R2]; unfold visible; cbn [Calculus.binds Calculus.fibers with_fibers].
    destruct (binds γ k) as [b|]; [|reflexivity].
    destruct (F (owner b)) as [fo|] eqn:Ho.
    - destruct (R1 _ fo Ho) as (fo0 & H0 & El & _); rewrite H0, El; reflexivity.
    - destruct (fibers γ (owner b)) as [fo0|] eqn:H0; [|reflexivity].
      destruct (R2 _ fo0 H0) as [fo Hfo]; congruence.
  Qed.

  Lemma target_norm (γ : State) n f :
    fibers γ n = Some f ->
    target Σ prog' (norm γ) n =
    if disposed f then None else resolve Σ γ (deps Σ (prog' (fcomp (nfib γ f)))).
  Proof.
    intros Hn; unfold Calculus.target, norm; cbn [Calculus.fibers with_fibers]; rewrite Hn; cbn.
    assert (Ed : disposed (nfib γ f) = disposed f) by (unfold nfib; destruct (is_installed (life f)); reflexivity).
    rewrite Ed; destruct (disposed f); [reflexivity|].
    apply resolve_ext; intros k; exact (visible_rf γ _ k (rf_norm γ)).
  Qed.

  Lemma final_norm (γ : State) :
    PInv γ -> CInv γ -> xquiet K_eq_dec Σ xprog γ -> NoFailed Σ γ ->
    Final K_eq_dec Σ prog' (norm γ).
  Proof.
    intros P I Q NF.
    destruct (final_settled K_eq_dec Σ C_eq_dec xprog xrank Rb Hrank Hbnd γ I Q) as [St _].
    split; [exact (rf_pinv γ _ P I (rf_norm γ))|]; split.
    - intros n fm H; unfold norm in H; cbn [Calculus.fibers with_fibers] in H.
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
      pose proof (St n f Hn) as Sf; unfold settled_fiber in *.
      assert (El : life (nfib γ f) = life f) by (unfold nfib; destruct (is_installed (life f)); reflexivity).
      assert (Ed : disposed (nfib γ f) = disposed f) by (unfold nfib; destruct (is_installed (life f)); reflexivity).
      rewrite El, Ed, (target_norm γ n f Hn).
      destruct (life f) as [[z|]|P0 acc w|acc w|acc w z] eqn:Hl; try exact Sf.
      + (* Inactive None: X-Begin does not apply *)
        destruct Sf as [Hd _]; split; [exact Hd|]; rewrite Hd.
        unfold nfib; rewrite Hl; cbn [is_installed Calculus.comp].
        pose proof (Q n (LBegin n) ltac:(cbn; auto)) as Hq.
        cbn [Optional.xstep] in Hq; rewrite Hn, Hl in Hq; cbn [Calculus.step] in Hq.
        rewrite fibers_recomp, Nat.eqb_refl in Hq; cbn [Calculus.life] in Hq; rewrite Hl in Hq.
        unfold Calculus.target in Hq; rewrite fibers_recomp, Nat.eqb_refl in Hq.
        cbn [Calculus.disposed Calculus.comp] in Hq; rewrite Hd in Hq.
        rewrite (resolve_ext Σ _ γ _ (fun k => visible_recomp Σ xprog γ n f k Hn)) in Hq.
        destruct (resolve Σ γ _); [discriminate Hq | reflexivity].
      + (* Active: unchanged *)
        unfold Calculus.target in Sf; rewrite Hn in Sf.
        unfold nfib; rewrite Hl; cbn [is_installed].
        exact Sf.
    - intros n fm e H; unfold norm in H; cbn [Calculus.fibers with_fibers] in H.
      destruct (fibers γ n) as [f|] eqn:Hn; [|discriminate]; cbn in H; injection H as <-.
      assert (El : life (nfib γ f) = life f) by (unfold nfib; destruct (is_installed (life f)); reflexivity).
      rewrite El; exact (NF n f e Hn).
  Qed.

  (** ** Two final states with equal components agree on service states *)
  Lemma final_states_agree (γ1 γ2 : State) :
    Final K_eq_dec Σ prog' γ1 -> Final K_eq_dec Σ prog' γ2 ->
    (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) ->
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
       fcomp f1 = fcomp f2 /\ is_active (life f1) = is_active (life f2)) ->
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) ->
    forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst b1 ≃ bst b2.
  Proof.
    intros F1 F2 Hex Hcomp Hown k b1 b2 Hb1 Hb2.
    pose proof (final_evs K_eq_dec Σ prog' rank' Hrank' Hwb γ1 γ2 F1 F2 Hcomp Hown) as Hev.
    pose proof (proj1 F1) as P1; pose proof (proj1 F2) as P2.
    pose proof (sinv_wf K_eq_dec Σ prog' γ1 (p_s _ _ _ _ P1)) as W1.
    pose proof (sinv_wf K_eq_dec Σ prog' γ2 (p_s _ _ _ _ P2)) as W2.
    destruct (s_inv _ _ _ _ (p_s _ _ _ _ P1) k b1 Hb1) as (s01 & L1 & s1 & Hi1 & PL1 & Rp1 & E1).
    destruct (s_inv _ _ _ _ (p_s _ _ _ _ P2) k b2 Hb2) as (s02 & L2 & s2 & Hi2 & PL2 & Rp2 & E2).
    assert (Ho : owner b1 = owner b2) by (pose proof (Hown k) as E; rewrite Hb1, Hb2 in E; injection E; auto).
    destruct (wf_bind K_eq_dec Σ prog' γ1 W1 k b1 Hb1) as (fo1 & Hfo1 & _ & _ & Hup1).
    destruct (wf_bind K_eq_dec Σ prog' γ2 W2 k b2 Hb2) as (fo2 & Hfo2 & _ & _ & Hup2).
    rewrite <- Ho in Hfo2.
    destruct (final_fiber K_eq_dec Σ prog' γ1 _ fo1 F1 Hfo1) as [E|(acc1' & w1' & evs1' & L1' & T1' & C1')];
      [rewrite E in Hup1; destruct Hup1|].
    destruct (final_fiber K_eq_dec Σ prog' γ2 _ fo2 F2 Hfo2) as [E|(acc2' & w2' & evs2' & L2' & T2' & C2')];
      [rewrite E in Hup2; destruct Hup2|].
    pose proof (Hev _ fo1 fo2 acc1' w1' acc2' w2' evs1' evs2' Hfo1 Hfo2 L1' L2' T1' C1' T2' C2') as Eev.
    pose proof (wf_uprov_unique K_eq_dec Σ prog' γ1 W1 _ fo1 Hfo1) as U1; rewrite L1' in U1, Hup1.
    pose proof (wf_uprov_unique K_eq_dec Σ prog' γ2 W2 _ fo2 Hfo2) as U2; rewrite L2' in U2, Hup2.
    destruct (corr_find K_eq_dec Σ prog' γ1 _ w1' acc1' evs1' k (pid Σ b1) C1' U1 Hup1) as (s1' & Hi1' & Hf1).
    destruct (corr_find K_eq_dec Σ prog' γ2 _ w2' acc2' evs2' k (pid Σ b2) C2' U2 Hup2) as (s2' & Hi2' & Hf2).
    assert (s02 = s01) by (rewrite Eev in Hf1; congruence); subst s02.
    set (B := Calculus.next Σ γ1 + Calculus.next Σ γ2).
    destruct (final_blocks K_eq_dec Σ prog' Hwb HCom γ1 k b1 L1 B s01 s1 F1 ltac:(unfold B; lia) Hb1 PL1 Rp1)
      as (x1 & X1 & Ex1).
    destruct (final_blocks K_eq_dec Σ prog' Hwb HCom γ2 k b2 L2 B s01 s2 F2 ltac:(unfold B; lia) Hb2 PL2 Rp2)
      as (x2 & X2 & Ex2).
    assert (EM : map fst (concat (map (blockAt K_eq_dec Σ γ1 k) (seq 0 B))) =
                 map fst (concat (map (blockAt K_eq_dec Σ γ2 k) (seq 0 B)))).
    { rewrite !concat_map, !map_map; f_equal; apply map_ext_in; intros n _.
      unfold blockAt; rewrite !map_rev; f_equal; unfold itemsAt.
      destruct (fibers γ1 n) as [f1|] eqn:H1; destruct (fibers γ2 n) as [f2|] eqn:H2.
      - pose proof (Hcomp n f1 f2 H1 H2) as [_ Ha].
        destruct (final_fiber K_eq_dec Σ prog' γ1 n f1 F1 H1) as [E1'|(acc1 & w1 & evs1 & L1'' & T1 & C1)];
          destruct (final_fiber K_eq_dec Σ prog' γ2 n f2 F2 H2) as [E2'|(acc2 & w2 & evs2 & L2'' & T2 & C2)].
        + unfold uacc; rewrite E1', E2'; reflexivity.
        + rewrite E1', L2'' in Ha; discriminate.
        + rewrite L1'', E2' in Ha; discriminate.
        + unfold uacc; rewrite L1'', L2''; cbn [Calculus.acc_of].
          rewrite (corr_ops K_eq_dec Σ prog' γ1 _ _ _ _ k C1), (corr_ops K_eq_dec Σ prog' γ2 _ _ _ _ k C2); f_equal.
          exact (Hev n f1 f2 acc1 w1 acc2 w2 evs1 evs2 H1 H2 L1'' L2'' T1 C1 T2 C2).
      - destruct (proj1 (Hex n) (ex_intro _ f1 H1)) as [f2 H2']; congruence.
      - destruct (proj2 (Hex n) (ex_intro _ f2 H2)) as [f1 H1']; congruence.
      - reflexivity. }
    destruct (replay_tokens_on OpUsed Hwb HTI _ _ s01 x1 (blocks_used K_eq_dec Σ prog' γ1 k _ (p_s _ _ _ _ P1)) EM X1 s01 (reflexivity _)) as (x3 & X3 & E13).
    pose proof (replay_det _ s01 x3 x2 X3 X2) as E32.
    transitivity s1; [exact E1|]; transitivity x1; [exact Ex1|]; transitivity x3; [exact E13|].
    transitivity x2; [exact E32|]; transitivity s2; symmetry; assumption.
  Qed.

  (** ** Without [xTotal]

      The core's route ([StateConf.confluence_no_total]): the runs keep
      [PInvW] (no provision invariant), and the two final states are
      compared by one induction on the rank of base components, for
      activity, the chosen presence of Active fibers, and their traces
      together ([xagree]). The presence of an Active fiber is current at a
      quiet state, and current presence is read off keys bound by Active
      fibers of lower rank, which correspond by induction ([vis_move]).
      Nothing here normalises the final states: [StateConf.state_agree]
      needs no equality of components. *)
  Local Notation PInvW := (PInvW K_eq_dec Σ prog').
  Local Notation TInvW := (TInvW K_eq_dec Σ prog').
  Local Notation FinalW := (FinalW K_eq_dec Σ prog').
  Local Notation NoSpawn' := (NoSpawn' K_eq_dec Σ xprog xNoSpawn).
  Local Notation pinvw_step :=
    (pinvw_step K_eq_dec Σ prog' rank' Hrank' Hwb HUI HTI HRI HCom).

  Lemma rf_tinvw (γ : State) F : TInvW γ -> NoSpawnInv Σ γ -> RF γ F ->
    TInvW (with_fibers Σ γ F) /\ NoSpawnInv Σ (with_fibers Σ γ F).
  Proof.
    intros [W [PF PT] [U _] _] NS R; pose proof R as [R1 R2].
    assert (NS' : NoSpawnInv Σ (with_fibers Σ γ F)).
    { intros m fm x H Hu; destruct (R1 m fm H) as (fm0 & H0 & El & _).
      rewrite El in Hu; exact (NS m fm0 x H0 Hu). }
    split; [split|exact NS']; [exact (rf_wf γ F W R)| | |].
    - split.
      + intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
        destruct (is_installed (life fm0)) eqn:Hi.
        * rewrite (E eq_refl); exact (PF m fm0 H0).
        * destruct (life fm0) as [z| | |] eqn:L; try discriminate.
          exact (ProvF_inactive Σ prog' _ fm z El).
      + intros m1 m2 f1 f2 k1 p1 g1 k2 p2 g2 t Hne H1 H2 I1 I2.
        destruct (R1 m1 f1 H1) as (f1' & H1' & E1 & _), (R1 m2 f2 H2) as (f2' & H2' & E2 & _).
        rewrite E1 in I1; rewrite E2 in I2; exact (PT m1 m2 f1' f2' k1 p1 g1 k2 p2 g2 t Hne H1' H2' I1 I2).
    - split; [exact U|]; intros x fx m fm Hx Hu; destruct (NS' x fx m Hx Hu).
    - intros x fx m fm Hx Hu; destruct (NS' x fx m Hx Hu).
  Qed.

  Lemma rf_pinvw (γ : State) F : PInvW γ -> NoSpawnInv Σ γ -> RF γ F -> PInvW (with_fibers Σ γ F).
  Proof.
    intros [T [SC SG SI] EP] NS R; pose proof R as [R1 R2].
    destruct (rf_tinvw γ F T NS R) as [T' _].
    split; [exact T'|split|].
    - split; [exact (tw_wf _ _ _ _ T') | exact (tw_prov _ _ _ _ T')].
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); exact (SG m fm0 H0).
      + unfold GF, uacc; rewrite El; destruct (life fm0); try discriminate; cbn.
        split; [constructor | intros k p t g []].
    - intros k b Hb; destruct (SI k b Hb) as (s0 & L & s & Hi & [Hs HL] & Rp & E).
      exists s0, L, s; split; [exact Hi|]; split; [split; [exact Hs|]|split; [exact Rp | exact E]].
      intros a t; rewrite (HL a t); cbn [Calculus.oplog with_fibers].
      rewrite (rf_item γ F k (pid Σ b) t R); reflexivity.
    - intros m fm H; destruct (R1 m fm H) as (fm0 & H0 & El & _ & _ & _ & E).
      destruct (is_installed (life fm0)) eqn:Hi.
      + rewrite (E eq_refl); pose proof (EP m fm0 H0) as Ep.
        assert (Hcorr : forall c w acc evs, (forall x, ~ In (USpawn Σ x) acc) ->
                  Corr K_eq_dec Σ prog' γ c w acc evs ->
                  Corr K_eq_dec Σ prog' (with_fibers Σ γ F) c w acc evs).
        { intros c w acc evs Nsp Co; apply (corr_mono K_eq_dec Σ prog' γ _ c w acc evs Co);
            [intros; reflexivity | intros; reflexivity | intros x Hx; destruct (Nsp x Hx)]. }
        unfold epl in *; destruct (life fm0) as [|P acc w|acc w|] eqn:L; try exact Logic.I;
          destruct Ep as (evs & T0 & Co); exists evs; split; [exact T0| |exact T0|];
          apply Hcorr; [| exact Co | | exact Co];
          intros x Hx; apply (NS m fm0 x H0); rewrite L; exact Hx.
      + unfold epl; rewrite El; destruct (life fm0); try discriminate; exact Logic.I.
  Qed.

  (** Every extended lifecycle step keeps [PInvW] and [NoSpawnInv], and
      the fibers' base components. *)
  Lemma xstep_pinvw (γ γ' : State) n ℓ :
    PInvW γ -> NoSpawnInv Σ γ -> In ℓ (@lifecycle_labels C n) -> xstep γ ℓ = Some γ' ->
    PInvW γ' /\ NoSpawnInv Σ γ' /\ XStatic Σ γ γ'.
  Proof.
    intros P NS Hin H.
    destruct (xstep_core K_eq_dec Σ xprog γ γ' ℓ H) as [St|[(m & f & _ & Hm & Hl & St)|(m & St)]].
    - pose proof (@xlab_lifecycle K C n ℓ Hin) as Hlc.
      pose proof (lifecycle_not_react _ Hlc) as NR.
      split; [exact (pinvw_step γ γ' _ NR P St)|].
      split; [exact (ns_step K_eq_dec Σ prog' NoSpawn' γ γ' _ NR (pw_t _ _ _ _ P) NS St)|].
      exact (static_x Σ γ γ' (lstep_static_w K_eq_dec Σ prog' rank' Hrank' NoSpawn' γ γ' _
                                (pw_t _ _ _ _ P) NS Hlc St)).
    - assert (Hi : is_installed (life f) = false) by (rewrite Hl; reflexivity).
      pose proof (rf_pinvw γ _ P NS (rf_recomp γ m f Hm Hi)) as Pr; rewrite <- recomp_with in Pr.
      destruct (rf_tinvw γ _ (pw_t _ _ _ _ P) NS (rf_recomp γ m f Hm Hi)) as [_ NSr].
      rewrite <- recomp_with in NSr.
      assert (Hlc : is_lifecycle (@LBegin CC m)) by (exists m; cbn; auto).
      pose proof (lifecycle_not_react _ Hlc) as NR.
      split; [exact (pinvw_step _ γ' _ NR Pr St)|].
      split; [exact (ns_step K_eq_dec Σ prog' NoSpawn' _ γ' _ NR (pw_t _ _ _ _ Pr) NSr St)|].
      exact (xstatic_trans Σ _ _ _ (xstatic_recomp Σ xprog γ m f Hm)
               (static_x Σ _ _ (lstep_static_w K_eq_dec Σ prog' rank' Hrank' NoSpawn' _ γ' _
                                  (pw_t _ _ _ _ Pr) NSr Hlc St))).
    - assert (NR : forall a b, @ORestart CC m <> OReact a b) by (intros a b E; discriminate E).
      split; [exact (pinvw_step γ γ' _ NR P St)|].
      split; [exact (ns_step K_eq_dec Σ prog' NoSpawn' γ γ' _ NR (pw_t _ _ _ _ P) NS St)|].
      exact (xstatic_restart K_eq_dec Σ xprog γ γ' m St).
  Qed.

  Lemma xlrun_pinvw (γ0 γ : State) :
    PInvW γ0 -> NoSpawnInv Σ γ0 -> XLRun K_eq_dec Σ xprog γ0 γ ->
    PInvW γ /\ NoSpawnInv Σ γ /\ XStatic Σ γ0 γ.
  Proof.
    intros P0 N0 R; induction R as [γ|γ n ℓ γ1 γ2 Hin Hs R IH].
    - split; [exact P0|]; split; [exact N0 | apply xstatic_refl].
    - destruct (xstep_pinvw γ γ1 n ℓ P0 N0 Hin Hs) as (P1 & N1 & S1).
      destruct (IH P1 N1) as (P2 & N2 & S2).
      split; [exact P2|]; split; [exact N2 | exact (xstatic_trans Σ _ _ _ S1 S2)].
  Qed.

  (** ** Final states, without [xTotal] *)
  Lemma xinv_of_w (γ : State) : TInvW γ -> NoSpawnInv Σ γ -> XInv K_eq_dec Σ xprog γ.
  Proof.
    intros [W P [U _] _] NS; split; auto.
    intros x fx m fm Hx Hu; destruct (NS x fx m Hx Hu).
  Qed.

  Lemma final_settled_w (γ : State) :
    TInvW γ -> NoSpawnInv Σ γ -> xquiet K_eq_dec Σ xprog γ ->
    settled Σ prog' γ /\
    (forall n f acc w, fibers γ n = Some f -> life f = Active Σ acc w -> fresh K_eq_dec Σ xprog γ f = true).
  Proof.
    intros T NS Q.
    exact (xquiet_settled_r K_eq_dec Σ C_eq_dec xprog xrank Hrank γ (xinv_of_w γ T NS) Q).
  Qed.

  Lemma xdeps_in c k : In k (xdeps Σ (xprog (fst c))) -> In k (deps Σ (prog' c)).
  Proof. intros Hk; unfold Optional.prog'; cbn [deps]; apply in_or_app; left; exact Hk. Qed.

  (** [OptConfluence.xactive_iff] with "bound by" for "declared by". *)
  Lemma xactive_iff_w (γ : State) n f :
    WF γ -> settled Σ prog' γ -> xquiet K_eq_dec Σ xprog γ -> NoFailed Σ γ -> fibers γ n = Some f ->
    (is_active (life f) = true <->
     forall k, In k (xdeps Σ (xprog (fst (fcomp f)))) ->
       exists b fo, binds γ k = Some b /\ fibers γ (owner b) = Some fo /\ is_active (life fo) = true).
  Proof.
    intros W St Q NF Hn.
    pose proof (active_iff_w K_eq_dec Σ prog' γ n f W St NF Hn) as A.
    split.
    - intros Ha k Hk; exact (proj1 A Ha k (xdeps_in _ k Hk)).
    - intros Hall.
      destruct (settled_shape Σ prog' γ n f St NF Hn) as [Hd [[Hl _]|(acc & w & Hl & _)]];
        [exfalso|rewrite Hl; reflexivity].
      assert (Hv : forall k, In k (deps Σ (prog' (fst (fcomp f), present γ (fst (fcomp f))))) ->
                   exists p, visible Σ (recomp γ n f) k = Some p).
      { intros k Hk; rewrite (visible_recomp Σ xprog γ n f k Hn).
        unfold Optional.prog' in Hk; cbn [deps fst snd] in Hk.
        apply in_app_or in Hk as [Hk|Hk].
        - destruct (Hall k Hk) as (b & fo & Hb & Ho & Ha).
          exists (pid Σ b); unfold visible; rewrite Hb, Ho, Ha; reflexivity.
        - apply filter_In in Hk as [Hk _]; unfold Optional.present in Hk.
          apply filter_In in Hk as [_ Hk]; unfold is_visible in Hk.
          destruct (visible Σ γ k); [eauto | discriminate]. }
      destruct (resolve_some Σ (recomp γ n f) _ Hv) as [w Hw].
      pose proof (Q n (LBegin n) ltac:(cbn; auto)) as Hq.
      cbn [Optional.xstep] in Hq; rewrite Hn, Hl in Hq; cbn [Calculus.step] in Hq.
      rewrite fibers_recomp, Nat.eqb_refl in Hq; cbn [Calculus.life] in Hq; rewrite Hl in Hq.
      unfold Calculus.target in Hq; rewrite fibers_recomp, Nat.eqb_refl in Hq.
      cbn [Calculus.disposed Calculus.comp] in Hq.
      rewrite Hd, Hw in Hq; discriminate Hq.
  Qed.

  (** An optional key of a component of rank at most [r], visible at [γa],
      is visible at [γb] once fibers below [r] agree. *)
  Lemma vis_move (γa γb : State) r c k :
    FinalW γa -> FinalW γb ->
    (forall n fa, fibers γa n = Some fa -> exists fb, fibers γb n = Some fb) ->
    (forall n fa fb, fibers γa n = Some fa -> fibers γb n = Some fb -> xrank (fst (fcomp fa)) < r ->
       AgreeAt K_eq_dec Σ prog' γa γb fa fb) ->
    xrank c <= r -> In k (xopt Σ (xprog c)) ->
    is_visible Σ γa k = true -> is_visible Σ γb k = true.
  Proof.
    intros Fa Fb Pab IH Hr Hk V.
    unfold is_visible, visible in V.
    destruct (binds γa k) as [b|] eqn:Hb; [|discriminate].
    destruct (fibers γa (owner b)) as [fo|] eqn:Ho; [|discriminate].
    destruct (is_active (life fo)) eqn:Ha; [|discriminate].
    assert (Hk' : In k (deps Σ (prog' (c, xopt Σ (xprog c))))).
    { unfold Optional.prog'; cbn [deps fst snd]; apply in_or_app; right; apply filter_In; split; [exact Hk|].
      unfold kmem; apply existsb_exists; exists k; split; [exact Hk|].
      unfold keqb; destruct (K_eq_dec k k); [reflexivity | congruence]. }
    destruct (dep_move K_eq_dec Σ prog' rank' Hrank' γa γb r (c, xopt Σ (xprog c)) k b fo Fa Fb Pab IH
                Hk' Hr Hb Ho Ha) as (bb & fo' & Hbb & _ & Hfo' & Ha' & _).
    unfold is_visible, visible; rewrite Hbb, Hfo', Ha'; reflexivity.
  Qed.

  (** Agreement of two final states, by induction on the rank: activity,
      the component of Active fibers (its presence), and traces. *)
  Lemma xagree (γ1 γ2 : State) :
    FinalW γ1 -> FinalW γ2 ->
    xquiet K_eq_dec Σ xprog γ1 -> xquiet K_eq_dec Σ xprog γ2 ->
    (forall n f acc w, fibers γ1 n = Some f -> life f = Active Σ acc w -> fresh K_eq_dec Σ xprog γ1 f = true) ->
    (forall n f acc w, fibers γ2 n = Some f -> life f = Active Σ acc w -> fresh K_eq_dec Σ xprog γ2 f = true) ->
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 -> fst (fcomp f1) = fst (fcomp f2)) ->
    (forall n f1, fibers γ1 n = Some f1 -> exists f2, fibers γ2 n = Some f2) ->
    (forall n f2, fibers γ2 n = Some f2 -> exists f1, fibers γ1 n = Some f1) ->
    forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
      AgreeAt K_eq_dec Σ prog' γ1 γ2 f1 f2 /\ (is_active (life f1) = true -> fcomp f1 = fcomp f2).
  Proof.
    intros F1 F2 Q1 Q2 Fr1 Fr2 Hc P12 P21.
    pose proof (pinvw_wf K_eq_dec Σ prog' γ1 (proj1 F1)) as W1.
    pose proof (pinvw_wf K_eq_dec Σ prog' γ2 (proj1 F2)) as W2.
    pose proof (proj1 (proj2 F1)) as St1; pose proof (proj2 (proj2 F1)) as NF1.
    pose proof (proj1 (proj2 F2)) as St2; pose proof (proj2 (proj2 F2)) as NF2.
    assert (G : forall r n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
                  xrank (fst (fcomp f1)) < r ->
                  AgreeAt K_eq_dec Σ prog' γ1 γ2 f1 f2 /\ (is_active (life f1) = true -> fcomp f1 = fcomp f2)).
    2: { intros n f1 f2 H1 H2; exact (G _ n f1 f2 H1 H2 (Nat.lt_succ_diag_r _)). }
    induction r as [|r IH]; intros n f1 f2 H1 H2 Hr; [lia|].
    pose proof (Hc n f1 f2 H1 H2) as Eb.
    assert (Hr1 : xrank (fst (fcomp f1)) <= r) by lia.
    assert (Hr2 : xrank (fst (fcomp f2)) <= r) by (rewrite <- Eb; exact Hr1).
    assert (IH12 : forall m fa fb, fibers γ1 m = Some fa -> fibers γ2 m = Some fb ->
                     xrank (fst (fcomp fa)) < r -> AgreeAt K_eq_dec Σ prog' γ1 γ2 fa fb)
      by (intros m fa fb Ha Hb' Hra; exact (proj1 (IH m fa fb Ha Hb' Hra))).
    assert (IH21 : forall m fa fb, fibers γ2 m = Some fa -> fibers γ1 m = Some fb ->
                     xrank (fst (fcomp fa)) < r -> AgreeAt K_eq_dec Σ prog' γ2 γ1 fa fb).
    { intros m fa fb Ha Hb' Hra; apply agree_sym; refine (proj1 (IH m fb fa Hb' Ha _)).
      rewrite (Hc m fb fa Hb' Ha); exact Hra. }
    (* activity *)
    assert (Eact : is_active (life f1) = is_active (life f2)).
    { destruct (is_active (life f1)) eqn:A1, (is_active (life f2)) eqn:A2; try reflexivity; exfalso.
      - pose proof (proj1 (xactive_iff_w γ1 n f1 W1 St1 Q1 NF1 H1) A1) as All.
        assert (A2' : is_active (life f2) = true).
        { apply (proj2 (xactive_iff_w γ2 n f2 W2 St2 Q2 NF2 H2)); intros k Hk; rewrite <- Eb in Hk.
          destruct (All k Hk) as (b & fo & Hb & Ho & Ha).
          destruct (dep_move K_eq_dec Σ prog' rank' Hrank' γ1 γ2 r (fcomp f1) k b fo F1 F2 P12 IH12
                      (xdeps_in _ k Hk) Hr1 Hb Ho Ha) as (bb & fo' & Hbb & _ & Hfo' & Ha' & _).
          exists bb, fo'; auto. }
        congruence.
      - pose proof (proj1 (xactive_iff_w γ2 n f2 W2 St2 Q2 NF2 H2) A2) as All.
        assert (A1' : is_active (life f1) = true).
        { apply (proj2 (xactive_iff_w γ1 n f1 W1 St1 Q1 NF1 H1)); intros k Hk; rewrite Eb in Hk.
          destruct (All k Hk) as (b & fo & Hb & Ho & Ha).
          destruct (dep_move K_eq_dec Σ prog' rank' Hrank' γ2 γ1 r (fcomp f2) k b fo F2 F1 P21 IH21
                      (xdeps_in _ k Hk) Hr2 Hb Ho Ha) as (bb & fo' & Hbb & _ & Hfo' & Ha' & _).
          exists bb, fo'; auto. }
        congruence. }
    (* the presence of Active fibers *)
    assert (Ecomp : is_active (life f1) = true -> fcomp f1 = fcomp f2).
    { intros A1.
      assert (A2 : is_active (life f2) = true) by congruence.
      assert (Pr : present γ1 (fst (fcomp f1)) = present γ2 (fst (fcomp f1))).
      { unfold Optional.present; apply filter_ext_in; intros k Hk.
        destruct (is_visible Σ γ1 k) eqn:V1, (is_visible Σ γ2 k) eqn:V2; try reflexivity.
        - rewrite (vis_move γ1 γ2 r _ k F1 F2 P12 IH12 Hr1 Hk V1) in V2; discriminate.
        - rewrite (vis_move γ2 γ1 r _ k F2 F1 P21 IH21 Hr1 Hk V2) in V1; discriminate. }
      destruct (life f1) as [| |acc1 w1|] eqn:L1; try discriminate.
      destruct (life f2) as [| |acc2 w2|] eqn:L2; try discriminate.
      pose proof (Fr1 n f1 acc1 w1 H1 L1) as Fa; pose proof (Fr2 n f2 acc2 w2 H2 L2) as Fb.
      unfold Optional.fresh in Fa, Fb.
      destruct (list_eq_dec K_eq_dec (present γ1 (fst (fcomp f1))) (snd (fcomp f1))) as [E1|];
        [|discriminate].
      destruct (list_eq_dec K_eq_dec (present γ2 (fst (fcomp f2))) (snd (fcomp f2))) as [E2|];
        [|discriminate].
      destruct (fcomp f1) as [c1 s1], (fcomp f2) as [c2 s2]; cbn in *.
      subst c2; rewrite <- E1, <- E2, Pr; reflexivity. }
    split; [split; [exact Eact|] | exact Ecomp].
    intros acc1 w1 acc2 w2 evs1 evs2 L1 L2 T1 C1 T2 C2.
    assert (Ec : fcomp f1 = fcomp f2) by (apply Ecomp; rewrite L1; reflexivity).
    rewrite <- Ec in T2.
    apply (tr_done_eq K_eq_dec Σ prog' Hwb (fcomp f1) (rho K_eq_dec Σ γ1 w1) (rho K_eq_dec Σ γ2 w2));
      [|exact T1 | exact T2].
    intros k Hk.
    destruct (view_active K_eq_dec Σ prog' γ1 n f1 acc1 w1 k W1 St1 NF1 H1 L1 Hk)
      as (b1 & fo1 & Hw1 & Hb1 & Ho1 & Ha1).
    destruct (view_active K_eq_dec Σ prog' γ2 n f2 acc2 w2 k W2 St2 NF2 H2 L2 ltac:(rewrite <- Ec; exact Hk))
      as (b2 & fo2 & Hw2 & Hb2 & _ & _).
    destruct (dep_move K_eq_dec Σ prog' rank' Hrank' γ1 γ2 r (fcomp f1) k b1 fo1 F1 F2 P12 IH12 Hk Hr1 Hb1 Ho1 Ha1)
      as (bb & fo' & Hbb & _ & _ & _ & Hi).
    rewrite Hb2 in Hbb; injection Hbb as <-.
    unfold rho; rewrite Hw1, Hw2; exact Hi.
  Qed.

  (** ** Confluence without [xTotal]

      The conclusions of [OptConfluence.xcontrol_confluence] and of
      [xstate_confluence], from [PInvW] and [NoSpawnInv], with no [xTotal]
      and no bound on the rank. *)
  Theorem xconfluence_no_total (γ0 γ1 γ2 : State) :
    PInvW γ0 -> NoSpawnInv Σ γ0 ->
    XLRun K_eq_dec Σ xprog γ0 γ1 -> XLRun K_eq_dec Σ xprog γ0 γ2 ->
    xquiet K_eq_dec Σ xprog γ1 -> xquiet K_eq_dec Σ xprog γ2 ->
    NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    (forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)) /\
    (forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
       fst (fcomp f1) = fst (fcomp f2) /\ is_active (life f1) = is_active (life f2) /\
       (is_active (life f1) = true -> fcomp f1 = fcomp f2)) /\
    (forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)) /\
    (forall c, present γ1 c = present γ2 c) /\
    (forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst b1 ≃ bst b2).
  Proof.
    intros I0 N0 R1 R2 Q1 Q2 NF1 NF2.
    destruct (xlrun_pinvw γ0 γ1 I0 N0 R1) as (I1 & N1 & T1 & U1).
    destruct (xlrun_pinvw γ0 γ2 I0 N0 R2) as (I2 & N2 & T2 & U2).
    destruct (final_settled_w γ1 (pw_t _ _ _ _ I1) N1 Q1) as [St1 Fr1].
    destruct (final_settled_w γ2 (pw_t _ _ _ _ I2) N2 Q2) as [St2 Fr2].
    assert (F1 : FinalW γ1) by (split; [exact I1 | split; [exact St1 | exact NF1]]).
    assert (F2 : FinalW γ2) by (split; [exact I2 | split; [exact St2 | exact NF2]]).
    assert (Hc : forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
                   fst (fcomp f1) = fst (fcomp f2)).
    { intros n f1 f2 H1 H2.
      destruct (T1 n f1 H1) as (f0 & H0 & Hc1 & _); destruct (T2 n f2 H2) as (f0' & H0' & Hc2 & _).
      rewrite H0 in H0'; injection H0' as <-; congruence. }
    assert (P12 : forall n f1, fibers γ1 n = Some f1 -> exists f2, fibers γ2 n = Some f2).
    { intros n f1 H1; destruct (T1 n f1 H1) as (f0 & H0 & _ & Hd); apply (U2 n f0 H0).
      rewrite <- Hd; exact (proj1 (settled_shape Σ prog' γ1 n f1 St1 NF1 H1)). }
    assert (P21 : forall n f2, fibers γ2 n = Some f2 -> exists f1, fibers γ1 n = Some f1).
    { intros n f2 H2; destruct (T2 n f2 H2) as (f0 & H0 & _ & Hd); apply (U1 n f0 H0).
      rewrite <- Hd; exact (proj1 (settled_shape Σ prog' γ2 n f2 St2 NF2 H2)). }
    pose proof (xagree γ1 γ2 F1 F2 Q1 Q2 Fr1 Fr2 Hc P12 P21) as XA.
    assert (A : forall n f1 f2, fibers γ1 n = Some f1 -> fibers γ2 n = Some f2 ->
                  AgreeAt K_eq_dec Σ prog' γ1 γ2 f1 f2)
      by (intros n f1 f2 H1 H2; exact (proj1 (XA n f1 f2 H1 H2))).
    assert (A21 : forall n f2 f1, fibers γ2 n = Some f2 -> fibers γ1 n = Some f1 ->
                    AgreeAt K_eq_dec Σ prog' γ2 γ1 f2 f1)
      by (intros n f2 f1 H2 H1; exact (agree_sym _ _ _ _ _ _ _ (A n f1 f2 H1 H2))).
    assert (Hex : forall n, (exists f, fibers γ1 n = Some f) <-> (exists f, fibers γ2 n = Some f)).
    { intros n; split; intros [f Hf]; [exact (P12 n f Hf) | exact (P21 n f Hf)]. }
    assert (Hown : forall k, option_map owner (binds γ1 k) = option_map owner (binds γ2 k)).
    { intros k; destruct (binds γ1 k) as [b1|] eqn:Hb1, (binds γ2 k) as [b2|] eqn:Hb2; cbn.
      - destruct (own_move K_eq_dec Σ prog' γ1 γ2 k b1 F1 F2 P12 A Hb1) as (bb & Hbb & Ho).
        rewrite Hb2 in Hbb; injection Hbb as <-; rewrite Ho; reflexivity.
      - destruct (own_move K_eq_dec Σ prog' γ1 γ2 k b1 F1 F2 P12 A Hb1) as (bb & Hbb & _); congruence.
      - destruct (own_move K_eq_dec Σ prog' γ2 γ1 k b2 F2 F1 P21 A21 Hb2) as (bb & Hbb & _); congruence.
      - reflexivity. }
    assert (Vis : forall k, is_visible Σ γ1 k = is_visible Σ γ2 k).
    { intros k; pose proof (Hown k) as Ok; unfold is_visible, visible.
      destruct (binds γ1 k) as [b1|], (binds γ2 k) as [b2|]; cbn in Ok; try discriminate; [|reflexivity].
      injection Ok as Ok; rewrite <- Ok.
      destruct (fibers γ1 (owner b1)) as [g1|] eqn:G1, (fibers γ2 (owner b1)) as [g2|] eqn:G2.
      - rewrite (proj1 (A _ g1 g2 G1 G2)); destruct (is_active (life g2)); reflexivity.
      - destruct (P12 _ g1 G1) as [g Hg]; congruence.
      - destruct (P21 _ g2 G2) as [g Hg]; congruence.
      - reflexivity. }
    split; [exact Hex|]; split; [|split; [exact Hown|split]].
    - intros n f1 f2 H1 H2; split; [exact (Hc n f1 f2 H1 H2)|].
      split; [exact (proj1 (A n f1 f2 H1 H2)) | exact (proj2 (XA n f1 f2 H1 H2))].
    - intros c; unfold Optional.present; apply filter_ext; exact Vis.
    - exact (state_agree K_eq_dec Σ prog' Hwb HTI HCom γ1 γ2 F1 F2 Hex A Hown).
  Qed.

  (** ** State confluence

      From [PInvW] (so from [PInv], [Episode.pinv_pinvw]), with no
      [xTotal]: the last part of [xconfluence_no_total]. The route through
      [xcontrol_confluence] and normalised final states ([norm],
      [final_states_agree]) is kept above; it needs [xTotal]. *)
  Theorem xstate_confluence (γ0 γ1 γ2 : State) :
    PInvW γ0 -> NoSpawnInv Σ γ0 ->
    XLRun K_eq_dec Σ xprog γ0 γ1 -> XLRun K_eq_dec Σ xprog γ0 γ2 ->
    xquiet K_eq_dec Σ xprog γ1 -> xquiet K_eq_dec Σ xprog γ2 ->
    NoFailed Σ γ1 -> NoFailed Σ γ2 ->
    forall k b1 b2, binds γ1 k = Some b1 -> binds γ2 k = Some b2 -> bst b1 ≃ bst b2.
  Proof.
    intros P0 NS0 R1 R2 Q1 Q2 NF1 NF2.
    exact (proj2 (proj2 (proj2 (proj2 (xconfluence_no_total γ0 γ1 γ2 P0 NS0 R1 R2 Q1 Q2 NF1 NF2))))).
  Qed.
End OptState.

Print Assumptions xstate_confluence.
Print Assumptions xconfluence_no_total.
