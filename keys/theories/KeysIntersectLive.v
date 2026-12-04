(** * Hygienic keys with intersection lifetimes: termination and progress

    The keys theorems ([ScopedTerm.ktermination], [ScopedProgress.kquiet_settled])
    are stated for a keys table, whose handlers are a finite list; a
    reaction child of the composition is an instance [h e] of a handler
    family, which no finite list names. As in [Ext/IntersectLive.v], they
    are applied to a table read off the state: the handlers of each base
    component are the base components of the children its fibers have now
    ([kidsB]). [tableR rs] is the keys table with handler lists [rs]; the
    tables of [KeysIntersect] are [tableR] of the instantiated families
    ([tableE x]), and no rule but the reaction reads handlers.

    The invariant [IKInv]: the keys invariant [KTInv] for the table of the
    state, the base-level spawn provenance [IKSpawnProv] (a child is
    spawned by its parent's program or is an instance of one of its
    handler families), and the guarded slice [RS] of [KeysIntersect]
    (every inherited entry resolved). It holds along every execution under
    the link condition [Linked] ([ikinv_reachable]); [RS] is what makes
    [own] the identity, so lifecycle steps of the composition are keys
    steps ([kistep_core_resolved]).

    Results, under [Linked] and the rank obligation [IKAbove] (it rises
    along provision, spawn and every handler instance):
    - [kitermination], [kitermination_reachable], [kino_infinite_run]:
      lifecycle steps of the composition alone terminate;
    - [kiquiet_settled], [kiquiet_settled_reachable]: a state where no
      lifecycle step of the composition applies is settled in the sense of
      [ScopedProgress.ksettled].

    Without [Linked] a reaction child may inherit an unresolved entry and
    [own] re-chooses it, which breaks [ScopedSafety.si_child] (a child's
    selection is inherited from its parent); the keys theorems then do not
    apply, and nothing is claimed. Confluence is not covered: the
    intersection extension does not cover it either. Nothing in the core
    imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Recovery Progress Termination CatalogExtension.
From CordisKeys Require Import Scoped ScopedSafety ScopedTerm ScopedProgress KeysIntersect.
Import ListNotations.

Section KeysIntersectLive.
  Context {N : Type} (N_eq_dec : forall x y : N, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (C_eq_dec : forall x y : C, {x = y} + {x <> y}) {E : Type}.
  Context (iprog : C -> @IComponent N Σ C E).

  Local Notation XC := (@XC N C).
  Local Notation Key := (@Key N).
  Local Notation State := (@State Key Σ XC).
  Local Notation Fiber := (@Fiber Key Σ XC).
  Local Notation fibers := (fibers Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation kdec := (key_eq_dec N_eq_dec).
  Local Notation tableN := (tableE Σ iprog None).
  Local Notation kistep := (kistep N_eq_dec Σ iprog).
  Local Notation RS := (gstate Σ (@rold N C) (rready Σ iprog)).

  (** ** Tables that differ in their handlers only *)
  Definition tableR (rs : C -> list C) (c : C) : @XComponent N Σ C :=
    let ic := iprog c in
    Scoped.mkX Σ (ideps Σ ic) (iprivs Σ ic) (iexports Σ ic) (iprio Σ ic) (ibody Σ ic) (rs c) (iinst Σ ic).

  Definition rsE (x : option E) (c : C) : list C :=
    match x with Some e => map (fun h => h e) (ireacts Σ (iprog c)) | None => [] end.

  Lemma tableE_R x : tableE Σ iprog x = tableR (rsE x).
  Proof. reflexivity. Qed.

  Local Notation kstepR rs := (Scoped.kstep N_eq_dec Σ (tableR rs)).
  Local Notation progR rs := (Scoped.prog' N_eq_dec Σ (tableR rs)).

  Lemma wf_R rs1 rs2 (γ : State) : WF kdec Σ (progR rs1) γ -> WF kdec Σ (progR rs2) γ.
  Proof. intros W; destruct W; split; assumption. Qed.

  Lemma prov_R rs1 rs2 (γ : State) : Prov Σ (progR rs1) γ -> Prov Σ (progR rs2) γ.
  Proof. intros P; destruct P; split; assumption. Qed.

  Lemma si_R rs1 rs2 (γ : State) : SI N_eq_dec Σ (tableR rs1) γ -> SI N_eq_dec Σ (tableR rs2) γ.
  Proof.
    intros S; destruct S; split; assumption.
  Qed.

  Lemma kstep_R rs1 rs2 (γ : State) ℓ : (forall n i, ℓ <> OReact n i) -> kstepR rs1 γ ℓ = kstepR rs2 γ ℓ.
  Proof. intros H; destruct ℓ; try reflexivity; exfalso; eapply H; reflexivity. Qed.

  Lemma handlers_R rs1 rs2 x i cs :
    Scoped.handlers N_eq_dec Σ (tableR rs1) x i cs = Scoped.handlers N_eq_dec Σ (tableR rs2) x i cs.
  Proof. revert i; induction cs as [|c cs IH]; intros i; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

  Lemma handlers_app (t : C -> @XComponent N Σ C) x i (l1 l2 : list C) :
    Scoped.handlers N_eq_dec Σ t x i (l1 ++ l2) =
    Scoped.handlers N_eq_dec Σ t x i l1 ++ Scoped.handlers N_eq_dec Σ t x (i + length l1) l2.
  Proof.
    revert i; induction l1 as [|c l1 IH]; intros i; cbn; [rewrite Nat.add_0_r; reflexivity|].
    rewrite IH; do 3 f_equal; lia.
  Qed.

  Lemma handlers_length (t : C -> @XComponent N Σ C) x i (cs : list C) : length (Scoped.handlers N_eq_dec Σ t x i cs) = length cs.
  Proof. revert i; induction cs as [|c cs IH]; intros i; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

  (** A reaction under handler lists that extend [rs1] is the same step. *)
  Lemma react_R rs1 rs2 (γ γ' : State) n i :
    (forall c, exists l, rs2 c = rs1 c ++ l) ->
    kstepR rs1 γ (OReact n i) = Some γ' -> kstepR rs2 γ (OReact n i) = Some γ'.
  Proof.
    intros Hp; cbn [Scoped.kstep].
    destruct (fibers γ n) as [f|]; [|discriminate].
    destruct (life f) as [| |acc0 w0|]; try discriminate.
    set (γr := retick Σ γ n f).
    cbn [Calculus.step]; intros H.
    destruct (fibers γr n) as [g|]; [|discriminate].
    destruct (life g) as [| |acc w|]; try discriminate.
    change (reacts Σ (progR rs1 (fcomp g))) with
      (Scoped.handlers N_eq_dec Σ (tableR rs1) (fcomp g) 0 (rs1 (base (fcomp g)))) in H.
    change (reacts Σ (progR rs2 (fcomp g))) with
      (Scoped.handlers N_eq_dec Σ (tableR rs2) (fcomp g) 0 (rs2 (base (fcomp g)))).
    destruct (nth_error (Scoped.handlers N_eq_dec Σ (tableR rs1) (fcomp g) 0 (rs1 (base (fcomp g)))) i)
      as [c|] eqn:Ec; [|discriminate].
    destruct (Hp (base (fcomp g))) as [l El]; rewrite El, handlers_app, nth_error_app1.
    - rewrite (handlers_R rs2 rs1), Ec; exact H.
    - apply nth_error_Some; rewrite (handlers_R rs2 rs1), Ec; discriminate.
  Qed.

  (** ** Spawning at the level of base components *)
  Definition IKSpawns (c c' : C) : Prop :=
    SpawnIn Σ c' (ibody Σ (iprog c)) \/ exists h e, In h (ireacts Σ (iprog c)) /\ c' = h e.

  Definition IKAbove (c c' : C) : Prop :=
    (exists y, In y (iprivs Σ (iprog c) ++ iexports Σ (iprog c)) /\ In y (map dname (ideps Σ (iprog c')))) \/
    IKSpawns c c'.

  Definition IKSpawnProv (γ : State) : Prop :=
    forall x f m fm, fibers γ x = Some f -> In (USpawn Σ m) (acc_of (life f)) ->
                     fibers γ m = Some fm -> IKSpawns (base (fcomp f)) (base (fcomp fm)).

  (** The base components of the children the fibers of base [c] have now. *)
  Definition spawnedB (γ : State) (acc : list (@Undo Key Σ)) : list C :=
    flat_map (fun u => match u with
                       | USpawn _ m => match fibers γ m with Some g => [base (fcomp g)] | None => [] end
                       | _ => []
                       end) acc.

  Definition kidsB (γ : State) (c : C) : list C :=
    flat_map (fun q => match fibers γ q with
                       | Some f => if C_eq_dec (base (fcomp f)) c then spawnedB γ (acc_of (life f)) else []
                       | None => []
                       end) (names Σ γ).

  Lemma kidsB_in (γ : State) rs x f m fm :
    WF kdec Σ (progR rs) γ -> fibers γ x = Some f -> In (USpawn Σ m) (acc_of (life f)) ->
    fibers γ m = Some fm -> In (base (fcomp fm)) (kidsB γ (base (fcomp f))).
  Proof.
    intros W Hx Hu Hm; unfold kidsB; apply in_flat_map; exists x.
    split; [exact (in_names kdec Σ (progR rs) γ x f W Hx)|].
    rewrite Hx; destruct (C_eq_dec (base (fcomp f)) (base (fcomp f))) as [_|Q]; [|contradiction Q; reflexivity].
    unfold spawnedB; apply in_flat_map; exists (USpawn Σ m); split; [exact Hu|].
    rewrite Hm; left; reflexivity.
  Qed.

  Lemma kidsB_spawns (γ : State) c c' : IKSpawnProv γ -> In c' (kidsB γ c) -> IKSpawns c c'.
  Proof.
    intros XP H; unfold kidsB in H; apply in_flat_map in H as (q & _ & H).
    destruct (fibers γ q) as [f|] eqn:Hq; [|contradiction].
    destruct (C_eq_dec (base (fcomp f)) c) as [<-|]; [|contradiction].
    unfold spawnedB in H; apply in_flat_map in H as (u & Hu & H).
    destruct u as [| |m]; try contradiction.
    destruct (fibers γ m) as [g|] eqn:Hm; [|contradiction].
    destruct H as [<-|[]]; exact (XP q f m g Hq Hu Hm).
  Qed.

  (** Handler lists that contain the present children give the keys
      spawn provenance. *)
  Lemma kspawnprov_R (γ : State) rs :
    WF kdec Σ (progR rs) γ -> (forall c, incl (kidsB γ c) (rs c)) -> KSpawnProv Σ (tableR rs) γ.
  Proof.
    intros W Hk x f m fm Hx Hu Hm; right; cbn.
    apply Hk; exact (kidsB_in γ rs x f m fm W Hx Hu Hm).
  Qed.

  (** Handler lists made of instances and of present children spawn only
      what [IKSpawns] allows. *)
  Definition RsOK (γ : State) (rs : C -> list C) : Prop :=
    forall c c', In c' (rs c) -> IKSpawns c c'.

  Lemma spawns_R (γ : State) rs c c' : RsOK γ rs -> KSpawns Σ (tableR rs) c c' -> IKSpawns c c'.
  Proof. intros Ok [H|H]; [left; exact H | exact (Ok c c' H)]. Qed.

  Lemma rsok_kids (γ : State) x : IKSpawnProv γ -> RsOK γ (fun c => rsE x c ++ kidsB γ c).
  Proof.
    intros XP c c' H; apply in_app_or in H as [H|H].
    - destruct x as [e|]; [|destruct H].
      apply in_map_iff in H as (h & <- & Hh); right; exists h, e; auto.
    - exact (kidsB_spawns γ c c' XP H).
  Qed.

  Lemma rsok_kids0 (γ : State) : IKSpawnProv γ -> RsOK γ (kidsB γ).
  Proof. intros XP c c' H; exact (kidsB_spawns γ c c' XP H). Qed.

  (** ** Switching tables *)
  Lemma ktinv_R Kb rs1 rs2 (γ : State) :
    KTInv N_eq_dec Σ (tableR rs1) Kb γ -> KSpawnProv Σ (tableR rs2) γ -> KTInv N_eq_dec Σ (tableR rs2) Kb γ.
  Proof.
    intros [[W P U _ S] LB] X; split; [|exact LB].
    split; [exact (wf_R rs1 rs2 γ W) | exact (prov_R rs1 rs2 γ P) | exact U | exact X | exact (si_R rs1 rs2 γ S)].
  Qed.

  Lemma kidsB_incl (γ : State) x c : incl (kidsB γ c) (rsE x c ++ kidsB γ c).
  Proof. intros a Ha; apply in_or_app; right; exact Ha. Qed.

  (** ** The invariant *)
  Variable Kb : nat.
  Hypothesis iHK : forall c, Termination.Bounded Σ Kb (ibody Σ (iprog c)).

  Lemma HK_R rs : forall c, Termination.Bounded Σ Kb (Scoped.xbody Σ (tableR rs c)).
  Proof. intros c; exact (iHK c). Qed.

  Definition IKInv (γ : State) : Prop :=
    KTInv N_eq_dec Σ (tableR (kidsB γ)) Kb γ /\ IKSpawnProv γ /\ RS γ.

  Lemma ikinv_init : IKInv (@init Key Σ XC).
  Proof.
    split; [exact (ktinv_init N_eq_dec Σ (tableR (kidsB (@init Key Σ XC))) Kb)|].
    split; [intros x f m fm H; discriminate | exact (gstate_init Σ _ _)].
  Qed.

  Lemma ikinv_wf (γ : State) rs : IKInv γ -> WF kdec Σ (progR rs) γ.
  Proof. intros [[[W _ _ _ _] _] _]; exact (wf_R _ rs γ W). Qed.

  Lemma kstep_kids (γ0 γ γ' : State) x ℓ :
    kstepR (rsE x) γ ℓ = Some γ' -> kstepR (fun c => rsE x c ++ kidsB γ0 c) γ ℓ = Some γ'.
  Proof.
    intros H; destruct ℓ as [c|n|n|n|n|n|n|n|n|n|n|n i|n];
      try (rewrite <- (kstep_R (rsE x)); [exact H | intros ? ? Q; discriminate Q]).
    apply (react_R (rsE x)); [intros c; exists (kidsB γ0 c); reflexivity | exact H].
  Qed.

  (** A keys step under handler lists that extend the instances at hand by
      the present children keeps the invariant. *)
  Lemma ikinv_kstep (L : Linked Σ iprog) (γ γ' : State) x ℓ :
    IKInv γ -> RS γ' -> kstepR (fun c => rsE x c ++ kidsB γ c) γ ℓ = Some γ' -> IKInv γ'.
  Proof.
    intros [T [XP _]] R' H.
    set (rs := fun c => rsE x c ++ kidsB γ c) in H.
    assert (T0 : KTInv N_eq_dec Σ (tableR rs) Kb γ).
    { apply (ktinv_R Kb (kidsB γ) rs γ T).
      apply kspawnprov_R; [exact (wf_R _ rs γ (ki_wf _ _ _ _ (proj1 T))) | intros c; apply kidsB_incl]. }
    pose proof (ktinv_step N_eq_dec Σ C_eq_dec (tableR rs) Kb (HK_R rs) γ γ' ℓ T0 H) as T1.
    split; [|split; [|exact R']].
    - apply (ktinv_R Kb rs (kidsB γ') γ' T1).
      apply kspawnprov_R; [exact (wf_R _ _ γ' (ki_wf _ _ _ _ (proj1 T1))) | intros c; apply incl_refl].
    - intros q f m fm Hq Hu Hm.
      exact (spawns_R γ rs _ _ (rsok_kids γ x XP) (ki_spawn _ _ _ _ (proj1 T1) q f m fm Hq Hu Hm)).
  Qed.

  Theorem ikinv_step (L : Linked Σ iprog) (γ γ' : State) ℓ : IKInv γ -> kistep γ ℓ = Some γ' -> IKInv γ'.
  Proof.
    intros I H.
    pose proof (rs_kistep N_eq_dec Σ iprog L γ γ' ℓ (proj2 (proj2 I)) H) as R'.
    pose proof (rs_resolved Σ iprog γ (proj2 (proj2 I))) as Rs.
    destruct ℓ as [ℓ|n i e].
    - rewrite (kistep_core_resolved N_eq_dec Σ iprog γ ℓ Rs), tableE_R in H.
      exact (ikinv_kstep L γ γ' None ℓ I R' (kstep_kids γ γ γ' None ℓ H)).
    - cbn [KeysIntersect.kistep] in H; rewrite tableE_R in H.
      exact (ikinv_kstep L γ γ' (Some e) _ I R' (kstep_kids γ γ γ' (Some e) _ H)).
  Qed.

  Theorem ikinv_reachable (L : Linked Σ iprog) (γ : State) : KIReachable N_eq_dec Σ iprog γ -> IKInv γ.
  Proof.
    intros [ls H].
    assert (G : forall γ0, IKInv γ0 -> kirun N_eq_dec Σ iprog γ0 ls = Some γ -> IKInv γ).
    { clear H; induction ls as [|ℓ ls IH]; cbn; intros γ0 I0 H0.
      - injection H0 as <-; exact I0.
      - destruct (kistep γ0 ℓ) as [γ1|] eqn:Hs; [|discriminate].
        exact (IH γ1 (ikinv_step L γ0 γ1 ℓ I0 Hs) H0). }
    exact (G _ ikinv_init H).
  Qed.

  (** ** Lifecycle steps are keys steps of the table of the state *)
  Lemma lifecycle_not_react n ℓ : In ℓ (@lifecycle_labels C n) -> forall m i, ℓ <> OReact m i.
  Proof. intros H m i ->; cbn in H; intuition discriminate. Qed.

  Lemma kistep_lifecycle (γ : State) rs n ℓ :
    IKInv γ -> In ℓ (@lifecycle_labels C n) -> kistep γ (KCore ℓ) = kstepR rs γ ℓ.
  Proof.
    intros I Hin.
    rewrite (kistep_core_resolved N_eq_dec Σ iprog γ ℓ (rs_resolved Σ iprog γ (proj2 (proj2 I)))), tableE_R.
    exact (kstep_R (rsE None) rs γ ℓ (lifecycle_not_react n ℓ Hin)).
  Qed.

  (** ** Termination *)
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', IKAbove c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis L : Linked Σ iprog.

  Lemma rank_R (γ : State) rs : RsOK γ rs -> forall c c', KAbove Σ (tableR rs) c c' -> rank c < rank c'.
  Proof.
    intros Ok c c' [H|H]; apply Hrank; [left; exact H | right; exact (spawns_R γ rs c c' Ok H)].
  Qed.

  Definition KILStepRel (γ' γ : State) : Prop :=
    IKInv γ /\ exists n ℓ, In ℓ (@lifecycle_labels C n) /\ kistep γ (KCore ℓ) = Some γ'.

  Theorem kitermination (γ : State) : IKInv γ -> Acc KILStepRel γ.
  Proof.
    intros I.
    set (rs := kidsB γ).
    assert (Ok : RsOK γ rs) by exact (rsok_kids0 γ (proj1 (proj2 I))).
    pose proof (ktermination N_eq_dec Σ C_eq_dec (tableR rs) Kb (HK_R rs) rank Rb (rank_R γ rs Ok) Hbnd γ
                  (proj1 I)) as A.
    assert (G : forall γ1, Acc (KLStepRel N_eq_dec Σ (tableR rs) Kb) γ1 ->
                KTInv N_eq_dec Σ (tableR rs) Kb γ1 -> IKInv γ1 -> Acc KILStepRel γ1).
    { intros γ1 A1; induction A1 as [γ1 _ IH]; intros T1 I1.
      constructor; intros γ2 [_ (n & ℓ & Hin & H)].
      pose proof H as H'; rewrite (kistep_lifecycle γ1 rs n ℓ I1 Hin) in H'.
      apply IH.
      - split; [exact T1 | exists n, ℓ; auto].
      - exact (ktinv_step N_eq_dec Σ C_eq_dec (tableR rs) Kb (HK_R rs) γ1 γ2 ℓ T1 H').
      - exact (ikinv_step L γ1 γ2 _ I1 H). }
    exact (G γ A (proj1 I) I).
  Qed.

  Corollary kitermination_reachable (γ : State) : KIReachable N_eq_dec Σ iprog γ -> Acc KILStepRel γ.
  Proof. intros R; exact (kitermination γ (ikinv_reachable L γ R)). Qed.

  Corollary kino_infinite_run (γ : State) :
    IKInv γ ->
    ~ exists g : nat -> State, g 0 = γ /\
        forall i, exists n ℓ, In ℓ (@lifecycle_labels C n) /\ kistep (g i) (KCore ℓ) = Some (g (S i)).
  Proof.
    intros I (g & G0 & Gs).
    assert (Inv : forall i, IKInv (g i)).
    { induction i as [|i IH]; [rewrite G0; exact I|].
      destruct (Gs i) as (n & ℓ & _ & H); exact (ikinv_step L _ _ _ IH H). }
    assert (A : forall x, Acc KILStepRel x -> forall i, g i = x -> False).
    { intros x Hx; induction Hx as [x _ IHx]; intros i Ei.
      refine (IHx (g (S i)) _ (S i) eq_refl).
      rewrite <- Ei; split; [exact (Inv i) | exact (Gs i)]. }
    exact (A γ (kitermination γ I) 0 G0).
  Qed.

  (** ** No deadlock *)
  Definition kiquiet (γ : State) : Prop :=
    forall n ℓ, In ℓ (@lifecycle_labels C n) -> kistep γ (KCore ℓ) = None.

  Lemma sub_R (γ : State) rs : RsOK γ rs ->
    forall c c', KSpawns Σ (tableR rs) c c' ->
    forall y, In y (globals Σ (tableR rs) c') -> In y (globals Σ (tableR rs) c).
  Proof.
    intros Ok c c' H y Hy.
    destruct (spawns_R γ rs c c' Ok H) as [Hs|(h & e & Hh & ->)].
    - exact (proj1 L c c' Hs y Hy).
    - exact (proj2 L c h e Hh y Hy).
  Qed.

  (** A state where no lifecycle rule of the composition applies is
      settled: no fiber Loading or Unloading, an Active fiber on target
      with a current selection, an Inactive one with no target after
      choosing ([ScopedProgress.bt_none_reason] gives why). *)
  Theorem kiquiet_settled (γ : State) : IKInv γ -> kiquiet γ -> ksettled N_eq_dec Σ tableN γ.
  Proof.
    intros I Q.
    set (rs := kidsB γ).
    assert (Ok : RsOK γ rs) by exact (rsok_kids0 γ (proj1 (proj2 I))).
    assert (Q' : kquiet N_eq_dec Σ (tableR rs) γ).
    { intros n ℓ Hin; rewrite <- (kistep_lifecycle γ rs n ℓ I Hin); exact (Q n ℓ Hin). }
    exact (kquiet_settled N_eq_dec Σ (tableR rs) rank Rb (rank_R γ rs Ok) Hbnd (sub_R γ rs Ok) γ
             (proj1 (proj1 I)) Q').
  Qed.

  Corollary kiquiet_settled_reachable (γ : State) :
    KIReachable N_eq_dec Σ iprog γ -> kiquiet γ -> ksettled N_eq_dec Σ tableN γ.
  Proof. intros R; exact (kiquiet_settled γ (ikinv_reachable L γ R)). Qed.
End KeysIntersectLive.
