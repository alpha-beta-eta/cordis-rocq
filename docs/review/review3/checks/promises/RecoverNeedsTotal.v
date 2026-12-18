(* D-RT: recover_auto's CInv0 premise carries complete provision, and the
   theorem is false without it.  The table: A declares nothing and lists
   key 0 among its provides, but its body is PDone (it never provides);
   B declares key 0.  Insert A, insert B, A loads.  At the settled state
   A is Active and lists key 0, B is not failed and not Active.
   The third root kind of Explain (RUnprovided) is the reason B gets.
   coqc -Q theories Cordis docs/review/review3/checks/promises/RecoverNeedsTotal.v *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Preservation Progress ReactRace ReachTwice
  Confluence FailAbsent Dynamic Explain.
From Cordis Require Import Services.EventBus.
Import ListNotations.

Inductive Comp := CA | CB.
Local Notation Bus := (RegBus nat Nat.eq_dec).
Local Notation State := (@State nat Bus Comp).

Definition prog (c : Comp) : @Component nat Bus Comp :=
  match c with
  | CA => {| deps := []; provs := [0]; body := PDone; reacts := [] |}
  | CB => {| deps := [0]; provs := []; body := PDone; reacts := [] |}
  end.

Definition labs : list (@Label Comp) := [OInsert CA; OInsert CB; LBegin 0; LStep 0].
Definition g1 : State :=
  match run_labels Nat.eq_dec Bus prog (init Bus) labs with Some g => g | None => init Bus end.

Lemma E1 : run_labels Nat.eq_dec Bus prog (init Bus) labs = Some g1.
Proof. vm_compute; reflexivity. Qed.

Lemma W1 : WF Nat.eq_dec Bus prog g1.
Proof. exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ labs (wf_init Nat.eq_dec Bus prog) E1). Qed.

Lemma S1 : settled Bus prog g1.
Proof. apply (settledb_ok Nat.eq_dec Bus prog g1 W1); vm_compute; reflexivity. Qed.

(* The same run as an orchestrated execution DRun with inputs [IIns CA; IIns CB]. *)
Lemma D1 : DRun Nat.eq_dec Bus prog (init Bus) [] [IIns CA; IIns CB] g1 [0; 1].
Proof.
  Ltac st := match goal with |- ?a = Some _ => let v := eval vm_compute in a in change a with v; reflexivity end.
  eapply dr_orch; [reflexivity | st |].
  eapply dr_orch; [reflexivity | st |].
  eapply dr_life with (ℓ := LBegin 0); [exists 0; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 0); [exists 0; cbn; tauto | st |].
  vm_compute; apply dr_nil.
Qed.

(* recover_auto with the CInv0 premise dropped is false. *)
Theorem recover_auto_needs_cinv0 :
  ~ (forall ins (γ : State) rs i n,
       DRun Nat.eq_dec Bus prog (init Bus) [] ins γ rs -> settled Bus prog γ ->
       nth_error rs i = Some n -> ~ In (IDis i) ins ->
       exists f, fibers Bus γ n = Some f /\
         (failedb Bus f = false ->
          (forall k, In k (deps Bus (prog (comp Bus f))) ->
             exists m fm, fibers Bus γ m = Some fm /\ is_active Bus (life Bus fm) = true /\
                          In k (provs Bus (prog (comp Bus fm)))) ->
          is_active Bus (life Bus f) = true)).
Proof.
  intros H.
  destruct (H _ _ _ 1 1 D1 S1 eq_refl ltac:(cbn; intuition discriminate)) as (f & Hf & Imp).
  assert (Hf' : fibers Bus g1 1 = Some f) by exact Hf.
  vm_compute in Hf'; injection Hf' as <-.
  specialize (Imp eq_refl).
  assert (Hall : forall k, In k [0] -> exists m fm, fibers Bus g1 m = Some fm /\
                    is_active Bus (life Bus fm) = true /\ In k (provs Bus (prog (comp Bus fm)))).
  { intros k [<-|[]]; eexists 0, _; split; [vm_compute; reflexivity | split; [reflexivity | cbn; auto]]. }
  specialize (Imp Hall); vm_compute in Imp; discriminate.
Qed.

(* So CInv0 fails at this reachable settled state, for every Kb. *)
Corollary no_cinv0 Kb : ~ CInv0 Nat.eq_dec Bus prog Kb g1.
Proof.
  intros CI.
  destruct (recover_auto Nat.eq_dec Bus prog Kb _ g1 _ 1 1 D1 CI S1 eq_refl
              ltac:(cbn; intuition discriminate)) as (f & Hf & _ & Imp).
  assert (Hf' : fibers Bus g1 1 = Some f) by exact Hf.
  vm_compute in Hf'; injection Hf' as <-.
  specialize (Imp eq_refl).
  assert (Hall : forall k, In k [0] -> exists m fm, fibers Bus g1 m = Some fm /\
                    is_active Bus (life Bus fm) = true /\ In k (provs Bus (prog (comp Bus fm)))).
  { intros k [<-|[]]; eexists 0, _; split; [vm_compute; reflexivity | split; [reflexivity | cbn; auto]]. }
  specialize (Imp Hall); vm_compute in Imp; discriminate.
Qed.

(* The reason Explain gives B here is the third root kind. *)
Example why_b_unprovided : Explains Bus prog g1 1 (RUnprovided 1 0 0).
Proof.
  eapply ex_unprov; [vm_compute; reflexivity | vm_compute; reflexivity | cbn; auto
                    | vm_compute; reflexivity | vm_compute; reflexivity | cbn; auto
                    | vm_compute; reflexivity].
Qed.

Print Assumptions recover_auto_needs_cinv0.
Print Assumptions no_cinv0.
Print Assumptions why_b_unprovided.
