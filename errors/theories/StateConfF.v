(** * Confluence with failures: service states (errors/DESIGN.md, section 3)

    The core's service-state argument needs no [NoFailed]: a failed fiber
    is Inactive too, with an empty accumulator, so a final state may hold
    failed fibers ([StateConf.FinalE]: [PInvW] and settled) and two of
    them whose control states agree still relate the service states of
    every bound key ([StateConf.state_agree_e]). [vstate_confluence]
    combines it with [FailCrux.vconfluence_failures]: two quiet runs from
    the same reachable state, with failures scoped to their view, leave
    every bound key with service states related by ≃.

    Nothing in the core imports this file. *)

From Stdlib Require Import List PeanoNat Bool Lia RelationClasses Permutation Sorted Wf_nat.
From Cordis Require Import Prelude Service ServiceSeq Calculus Preservation Ordering
  Recovery Progress Termination Confluence StateInv Episode.
From Cordis Require StateConf.
From CordisErr Require Import ViewFail Classify FailCrux FailConf.
Import ListNotations.

Section StateConfF.
  Context {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y}).
  Context (Σ : Service) {C : Type} (prog : C -> @Component K Σ C).

  Local Notation State := (@State K Σ C).
  Local Notation Fiber := (@Fiber K Σ C).
  Local Notation Life := (@Life K Σ C).
  Local Notation Undo := (@Undo K Σ).
  Local Notation Prog := (@Prog K Σ C).
  Local Notation S := (St Σ).
  Local Notation fibers := (fibers Σ).
  Local Notation binds := (binds Σ).
  Local Notation next := (next Σ).
  Local Notation oplog := (oplog Σ).
  Local Notation inilog := (inilog Σ).
  Local Notation life := (life Σ).
  Local Notation fcomp := (Calculus.comp Σ).
  Local Notation parent := (Calculus.parent Σ).
  Local Notation disposed := (Calculus.disposed Σ).
  Local Notation acc_of := (acc_of Σ).
  Local Notation pid := (pid Σ).
  Local Notation owner := (owner Σ).
  Local Notation bst := (bst Σ).
  Local Notation step := (step K_eq_dec Σ prog).
  Local Notation WF := (WF K_eq_dec Σ prog).
  Local Notation cbody c := (body Σ (prog c)).
  Local Notation cprovs c := (provs Σ (prog c)).
  Local Notation cdeps c := (deps Σ (prog c)).

  (** ** Hypotheses *)
  Variable rank : C -> nat.
  Variable Rb : nat.
  Hypothesis Hrank : forall c c', Above Σ prog c c' -> rank c < rank c'.
  Hypothesis Hbnd : forall c, rank c <= Rb.
  Hypothesis NoSpawn : forall c c', ~ SpawnIn Σ c' (cbody c).

  Local Notation CInv := (CInv K_eq_dec Σ prog).
  Local Notation CInv0 := (CInv0 K_eq_dec Σ prog).

  Hypothesis Hwb : forall a t, WellBehaved (Σ := Σ) a t.
  Hypothesis HUI : forall (a : Op Σ) (t : nat) (s1 s2 s1' s2' : S) (g1 g2 : S -> S) (o1 o2 : Out Σ),
    run a t s1 = Some (s1', g1, o1) -> run a t s2 = Some (s2', g2, o2) -> fun_eq (Σ := Σ) g1 g2.
  Hypothesis HTI : forall (a : Op Σ) (t t' : nat) (s : S),
    match run a t s, run a t' s with
    | None, None => True
    | Some (s1, _, o1), Some (s2, _, o2) => @st_eq Σ s1 s2 /\ o1 = o2
    | _, _ => False
    end.
  Hypothesis HRI : forall (k : K) (a b : Op Σ) (ta tb : nat) (g : S -> S), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    yields (Σ := Σ) a ta g ->
    forall x, After ((@CoPair K Σ C prog) k a) a ta x -> shifted_ok (Σ := Σ) g (run b tb x) (run b tb (g x)).
  Hypothesis HCom : forall (k : K) (a b : Op Σ) (ta tb : nat), (@CoPair K Σ C prog) k a b -> ta <> tb ->
    Commute (Σ := Σ) a ta b tb.

  Local Notation CoPair := (Recovery.CoPair Σ prog).
  Local Notation CoPair_sym := (Recovery.CoPair_sym Σ prog).
  Local Notation pinvw_step := (@pinvw_step K K_eq_dec Σ C prog rank Hrank (wb_all _ Hwb) (ui_all _ HUI) (ti_all _ HTI) HRI HCom) (only parsing).
  Local Notation PInvW := (@PInvW K K_eq_dec Σ C prog) (only parsing).
  Local Notation pinvw_init := (@pinvw_init K K_eq_dec Σ C prog) (only parsing).
  Local Notation Final := (@StateConf.FinalE K K_eq_dec Σ C prog) (only parsing).
  Local Notation Tr := (@Tr K K_eq_dec Σ C prog) (only parsing).
  Local Notation find_prov := (@find_prov K K_eq_dec Σ C) (only parsing).

  (** ** With failures scoped to their view *)
  Hypothesis HNoRej : forall (k : K) (a b : Op Σ) (ta tb : nat), CoPair k a b -> ta <> tb ->
    forall x x' h ob, run a ta x = Some (x', h, ob) -> run b tb x <> None -> run b tb x' <> None.
  Hypothesis HProv : forall c ρ evs k s P, Tr c ρ evs (PProvide k s P) ->
    In k (cprovs c) /\ find_prov evs k = None.

  Theorem vstate_confluence (vs0 vs1 vs2 : ViewFail.VState Σ) ls0 :
    vrun_labels K_eq_dec Σ prog (vinit Σ) ls0 = Some vs0 -> NoReact ls0 ->
    VLRun K_eq_dec Σ prog vs0 vs1 -> VLRun K_eq_dec Σ prog vs0 vs2 ->
    vquiet K_eq_dec Σ prog vs1 -> vquiet K_eq_dec Σ prog vs2 ->
    forall k b1 b2, binds (vcore Σ vs1) k = Some b1 -> binds (vcore Σ vs2) k = Some b2 -> bst b1 ≃ bst b2.
  Proof.
    intros H0 N0 R1 R2 Q1 Q2.
    destruct (vconfluence_failures K_eq_dec Σ prog rank Rb Hrank Hbnd Hwb HUI HTI HRI HCom
                HNoRej NoSpawn HProv vs0 vs1 vs2 ls0 H0 N0 R1 R2 Q1 Q2) as (_ & Hex & Hcomp & Hown).
    assert (Fin : forall vs, VLRun K_eq_dec Σ prog vs0 vs -> vquiet K_eq_dec Σ prog vs -> Final (vcore Σ vs)).
    { intros vs R Q.
      destruct (vlrun_reach K_eq_dec Σ prog (fun _ => true) vs0 vs ls0 H0 N0 (fun _ _ _ _ => eq_refl) R)
        as (ls & H & N & _).
      assert (G : forall ws0 ls ws, PInvW (vcore Σ ws0) -> vrun_labels K_eq_dec Σ prog ws0 ls = Some ws ->
                  NoReact ls -> PInvW (vcore Σ ws)).
      { intros ws0 ls1; revert ws0; induction ls1 as [|ℓ ls1 IH]; cbn; intros ws0 ws P0 Hr NR.
        - injection Hr as <-; exact P0.
        - destruct (ViewFail.vstep K_eq_dec Σ prog ws0 ℓ) as [ws1|] eqn:Hs; [|discriminate].
          apply (IH ws1); [| exact Hr | intros ℓ' Hin; exact (NR ℓ' (or_intror Hin))].
          exact (pinvw_step _ _ _ (NR ℓ (or_introl eq_refl)) P0 (vstep_core K_eq_dec Σ prog ws0 ws1 ℓ Hs)). }
      split; [exact (G (vinit Σ) ls vs pinvw_init H N)|].
      exact (vquiet_settled_w K_eq_dec Σ prog rank Rb Hrank Hbnd vs
               (proj1 (tns_vreach K_eq_dec Σ prog NoSpawn vs ls H N)) Q). }
    exact (StateConf.state_agree_e K_eq_dec Σ prog rank Hrank (fun a t _ => Hwb a t) (fun a t t' s _ => HTI a t t' s)
             HCom _ _ (Fin vs1 R1 Q1) (Fin vs2 R2 Q2) Hex Hcomp Hown).
  Qed.
End StateConfF.
