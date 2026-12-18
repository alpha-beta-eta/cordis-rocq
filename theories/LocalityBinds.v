(** * Locality leftovers (docs/LOCALITY.md, section 5)

    Two gaps in [Locality.v]:
    - [settled_frame] covers only which fibers are Active. Bindings: for a
      key every possible provider of which lies outside the cone, two
      settled states with no failure whose present components agree
      outside [P] both bind it or both do not, with owners of the same
      component ([settled_frame_binds]). This is [ClosureLoc.closure_binds]
      with [U] the complement of the cone, which is closed under
      providers.
    - M2 removes components by value ([remove_all]). Removing one instance
      ([remove_one]): outside the cone of its component nothing changes,
      and if another instance remains, nothing changes at all
      ([remove_one_dup]), since the prediction reads only which components
      occur. *)

From Stdlib Require Import List Bool Lia PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Ordering Recovery Progress
  Termination Confluence FailAbsent Predict Locality ClosureLoc.
Import ListNotations.

Section Binds.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).
  Local Notation Cone := (Locality.Cone Σ prog).

  Lemma local_ok_out Kb (P : C -> Prop) (γ : State) :
    CInv0 K_eq_dec Σ prog Kb γ -> settled Σ prog γ -> NoFailed Σ γ ->
    LocalOK K_eq_dec Σ prog (fun c => ~ Cone P c) γ.
  Proof.
    intros I S NF; constructor.
    - exact (t_wf _ _ _ _ _ (c0_t _ _ _ _ _ I)).
    - intros n f Hn _; exact (S n f Hn).
    - intros n f Hn _; unfold failedb.
      destruct (life Σ f) as [[e|]| | |] eqn:Hl; try reflexivity.
      exfalso; exact (NF n f e Hn Hl).
    - intros n f Hn _; exact (c0_pi _ _ _ _ _ I n f Hn).
  Qed.

  (** Outside the cone, bindings agree: a key that only components
      outside the cone may provide is bound in both states or in neither,
      by fibers of the same component. *)
  Theorem settled_frame_binds (rank : C -> nat)
      (Hrank : forall c c', Above Σ prog c c' -> rank c < rank c')
      Kb (P : C -> Prop) (γ γ' : State) (L L' : list C) k b :
    CInv0 K_eq_dec Σ prog Kb γ -> settled Σ prog γ -> NoFailed Σ γ ->
    CInv0 K_eq_dec Σ prog Kb γ' -> settled Σ prog γ' -> NoFailed Σ γ' ->
    (forall c, In c L <-> exists m fm, fibers Σ γ m = Some fm /\ comp Σ fm = c) ->
    (forall c, In c L' <-> exists m fm, fibers Σ γ' m = Some fm /\ comp Σ fm = c) ->
    AgreeOut P L L' ->
    (forall c, In k (cprovs c) -> ~ Cone P c) ->
    binds Σ γ k = Some b ->
    exists b' fo fo', binds Σ γ' k = Some b' /\
      fibers Σ γ (owner Σ b) = Some fo /\ fibers Σ γ' (owner Σ b') = Some fo' /\
      comp Σ fo = comp Σ fo'.
  Proof.
    intros I S NF I' S' NF' HL HL' HA Hk Hb.
    apply (closure_binds K_eq_dec Σ prog (fun c => ~ Cone P c)) with (rank := rank) (γ := γ);
      [| | apply (local_ok_out Kb); assumption | apply (local_ok_out Kb); assumption | | exact Hk | exact Hb].
    - intros c c' k' Hu Hd Hp Hc'; apply Hu.
      apply (cone_step Σ prog (fun _ => True) P c' c Hc' Logic.I); exists k'; split; assumption.
    - intros c c' k' _ Hd Hp; apply Hrank; left; exists k'; split; assumption.
    - intros c Hu; rewrite <- HL, <- HL'; apply HA.
      intros Pc; apply Hu; exact (cone_base Σ prog (fun _ => True) P c Pc).
  Qed.
End Binds.

Section RemoveOne.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}) (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).
  Local Notation Cone := (Locality.Cone Σ prog).
  Local Notation predict := (Predict.predict K_eq_dec Σ prog).

  Lemma cone_empty c : ~ Cone (fun _ => False) c.
  Proof. intros H; induction H; assumption. Qed.

  (** Removing one instance of [c]: outside [c]'s cone nothing changes. *)
  Theorem remove_one (L1 L2 : list C) c Rb x :
    ~ Cone (InList [c]) x -> predict (L1 ++ L2) Rb x = predict (L1 ++ c :: L2) Rb x.
  Proof.
    intros Nx; apply (predict_frame K_eq_dec Σ prog (InList [c])); [|exact Nx].
    intros y Ny; rewrite !in_app_iff; cbn; split; [tauto|].
    intros [H|[<-|H]]; [tauto| |tauto]; exfalso; apply Ny; left; reflexivity.
  Qed.

  (** If another instance of [c] remains, nothing changes anywhere. *)
  Theorem remove_one_dup (L1 L2 : list C) c Rb x :
    In c (L1 ++ L2) -> predict (L1 ++ L2) Rb x = predict (L1 ++ c :: L2) Rb x.
  Proof.
    intros Hc; apply (predict_frame K_eq_dec Σ prog (fun _ => False)); [|apply cone_empty].
    intros y _; rewrite !in_app_iff in *; cbn; split; [tauto|].
    intros [H|[<-|H]]; tauto.
  Qed.
End RemoveOne.
