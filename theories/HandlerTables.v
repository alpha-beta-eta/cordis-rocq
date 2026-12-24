(** * Tables that differ from a program only in their handler lists

    The re-selection extensions ([Ext/OptSpawn.v], keys'
    [KeysOptionalSpawnB.v]) change a child's component at its first
    begin, so the component a parent spawned is no longer the child's
    component and [Progress.SpawnProv] fails for [prog]. Their proofs
    apply the core lemmas to a table [TG [γ]] instead: [prog] with, at
    each component, the components of the children present in [γ] added
    as handlers ([RG]). This file holds what such proofs share.

    - Only [O-React] reads handler lists, so [tblR R] and [prog] take the
      same lifecycle steps ([step_tbl]).
    - The core invariants read handler lists only through [Inv2], which
      [TG [γ]] satisfies at [γ] ([inv2_TG]); the rest carries over from
      one table to another ([sinv_conv], [pinvB_conv] and the lemmas
      before them).

    What [kids γ x] is (the components of the children of fibers of
    component [x]) is left to the extension; it needs only [kids_in]. *)

From Stdlib Require Import List.
From Cordis Require Import Prelude Service Calculus Preservation Ordering
  Recovery Progress Termination StateInv Episode ProjEpisode.
Import ListNotations.

Section HandlerTables.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation WF := (Preservation.WF K_eq_dec Σ prog).

  Definition tblR (R : C -> list C) (x : C) : @Component K Σ C :=
    mkComponent (deps Σ (prog x)) (provs Σ (prog x)) (body Σ (prog x)) (R x).

  Lemma step_tbl R (γ : State) ℓ :
    (forall n i, ℓ <> OReact n i) -> Calculus.step K_eq_dec Σ (tblR R) γ ℓ = Calculus.step K_eq_dec Σ prog γ ℓ.
  Proof. intros H; destruct ℓ; try reflexivity; exfalso; eapply H; reflexivity. Qed.

  (** ** The core's invariants do not read handler lists *)
  Lemma wf_of_tbl R (γ : State) : Preservation.WF K_eq_dec Σ (tblR R) γ -> WF γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  Lemma wf_to_tbl R (γ : State) : WF γ -> Preservation.WF K_eq_dec Σ (tblR R) γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  Lemma prov_of_tbl R (γ : State) : Prov Σ (tblR R) γ -> Prov Σ prog γ.
  Proof. intros [P Q]; split; assumption. Qed.

  Lemma sinv_conv R1 R2 (γ : State) :
    SInv K_eq_dec Σ (tblR R1) γ -> Inv2 Σ (tblR R2) γ -> SInv K_eq_dec Σ (tblR R2) γ.
  Proof.
    intros [[[W [PF PT] _ SO] PI] G I] I2.
    split; [split; [split|]|..].
    - exact (wf_to_tbl R2 γ (wf_of_tbl R1 γ W)).
    - split; assumption.
    - exact I2.
    - exact SO.
    - exact PI.
    - exact G.
    - exact I.
  Qed.

  Lemma tinvw_conv R1 R2 (γ : State) :
    TInvW K_eq_dec Σ (tblR R1) γ -> Inv2 Σ (tblR R2) γ -> TInvW K_eq_dec Σ (tblR R2) γ.
  Proof.
    intros [W [PF PT] _ SO] I2; split.
    - exact (wf_to_tbl R2 γ (wf_of_tbl R1 γ W)).
    - split; assumption.
    - exact I2.
    - exact SO.
  Qed.

  Lemma sinvw_conv R1 R2 (γ : State) :
    SInvW K_eq_dec Σ (tblR R1) γ -> SInvW K_eq_dec Σ (tblR R2) γ.
  Proof.
    intros [[W [PF PT]] G I]; split; [split; [exact (wf_to_tbl R2 γ (wf_of_tbl R1 γ W)) | split; assumption]|..].
    - exact G.
    - exact I.
  Qed.

  Lemma tr_conv R1 R2 c ρ evs P :
    Tr K_eq_dec Σ (tblR R1) c ρ evs P -> Tr K_eq_dec Σ (tblR R2) c ρ evs P.
  Proof.
    intros H; induction H as [|evs k a κ s0 s1 s' g o Q IH R Rp X|evs k s P Q IH|evs c' P Q IH].
    - exact (tr_nil K_eq_dec Σ (tblR R2) c ρ).
    - eapply tr_op; [exact IH | exact R | exact Rp | exact X].
    - apply tr_prov; exact IH.
    - apply tr_spawn; exact IH.
  Qed.

  Lemma corr_conv R1 R2 (γ : State) c w acc evs :
    Corr K_eq_dec Σ (tblR R1) γ c w acc evs -> Corr K_eq_dec Σ (tblR R2) γ c w acc evs.
  Proof.
    intros H; induction H as [|k p t g a acc evs H IH Ho Hr|k p s acc evs H IH Hi|m c' acc evs H IH Hc].
    - apply co_nil.
    - apply co_op; [exact IH | exact Ho | exact Hr].
    - apply co_prov; [exact IH | exact Hi].
    - apply co_spawn; [exact IH | exact Hc].
  Qed.

  (** ** Base components: the trace invariant of [ProjEpisode] *)
  Section Base.
    Variable bse : C -> C.

    Local Notation PInvB R := (PInvB K_eq_dec Σ (tblR R) bse).
    Local Notation EPInvB R := (EPInvB K_eq_dec Σ (tblR R) bse).

    Lemma ep_conv R1 R2 (γ : State) : EPInvB R1 γ -> EPInvB R2 γ.
    Proof.
      intros E m f H; specialize (E m f H); unfold eplB in *.
      destruct (life f); try exact Logic.I; destruct E as (evs & Q & Co); exists evs;
        split; first [exact (tr_conv R1 R2 _ _ _ _ Q) | exact (corr_conv R1 R2 _ _ _ _ _ Co)].
    Qed.

    Lemma pinvB_conv R1 R2 (γ : State) : PInvB R1 γ -> Inv2 Σ (tblR R2) γ -> PInvB R2 γ.
    Proof.
      intros [TI SI EP] I2.
      split; [exact (tinvw_conv R1 R2 γ TI I2) | exact (sinvw_conv R1 R2 γ SI) | exact (ep_conv R1 R2 γ EP)].
    Qed.

    Lemma pinvB_parts R (γ : State) :
      PInvB R γ -> WF γ /\ Prov Σ prog γ /\ PidUnique Σ γ.
    Proof.
      intros [[W P I2 _] _ _]; split; [exact (wf_of_tbl R γ W)|].
      split; [exact (prov_of_tbl R γ P) | exact (i2_pid Σ _ γ I2)].
    Qed.
  End Base.

  (** ** Children present in a state as handlers *)
  Section Kids.
    Variable kids : State -> C -> list C.
    Hypothesis kids_in : forall (γ : State) x f m fm,
      WF γ -> fibers γ x = Some f -> In (USpawn Σ m) (acc_of (life f)) -> fibers γ m = Some fm ->
      In (fcomp fm) (kids γ (fcomp f)).

    Definition RG (γs : list State) (x : C) : list C :=
      reacts Σ (prog x) ++ flat_map (fun γ => kids γ x) γs.

    Lemma inv2_TG γs (γ : State) : In γ γs -> WF γ -> PidUnique Σ γ -> Inv2 Σ (tblR (RG γs)) γ.
    Proof.
      intros Hin W U; split; [exact U|].
      intros x f m fm Hx Hu Hm; right.
      unfold tblR, RG; cbn [reacts]; apply in_or_app; right; apply in_flat_map; exists γ; split; [exact Hin|].
      exact (kids_in γ x f m fm W Hx Hu Hm).
    Qed.

    Lemma RG_kids γs x y :
      In y (reacts Σ (tblR (RG γs) x)) -> In y (reacts Σ (prog x)) \/ exists γ, In γ γs /\ In y (kids γ x).
    Proof.
      unfold tblR, RG; cbn [reacts]; intros H; apply in_app_or in H as [H|H]; [left; exact H|].
      right; apply in_flat_map in H as (γ & Hγ & H); exists γ; split; assumption.
    Qed.
  End Kids.
End HandlerTables.
