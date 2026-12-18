(* The premises of no_silent_failure, recover_auto and root_predict are
   satisfiable: they are discharged on the run of Examples/ExplainEx.v,
   which itself only computes the two states and does not apply them.
   coqc -Q theories Cordis docs/review/review3/checks/promises/ExplainInst.v *)
From Stdlib Require Import List PeanoNat Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress ReactRace ReachTwice
  Termination Confluence Summary Structured FailAbsent Dynamic Explain.
From Cordis Require Import Services.EventBus.
From Cordis Require Import Examples.ExplainEx.
Import ListNotations.

Local Notation Bus := (RegBus nat Nat.eq_dec).

Definition rk (c : Comp) : nat := match c with CP => 0 | CA => 1 | CB => 2 end.

Lemma Hrk : forall c c', Progress.Above Bus prog c c' -> rk c < rk c'.
Proof.
  intros c c' [(k & Hp & Hd)|[Hs|Hs]].
  - destruct c, c'; cbn in Hp, Hd |- *; lia.
  - destruct c; cbn in Hs; repeat match goal with H : SpawnIn _ _ _ |- _ => inversion H; subst; clear H end.
  - destruct c; cbn in Hs; contradiction.
Qed.

Lemma HK : forall c, Bounded Bus 2 (body Bus (prog c)).
Proof. intros []; cbn; repeat constructor. Qed.

Lemma Tot : TotalProv Bus prog.
Proof. intros [] k Hk; cbn in Hk; repeat destruct Hk as [<-|Hk]; try contradiction; cbn; constructor. Qed.

Definition g1 := match run_labels Nat.eq_dec Bus prog (init Bus) first with Some g => g | None => init Bus end.
Definition g2 := match run_labels Nat.eq_dec Bus prog g1 then_p with Some g => g | None => init Bus end.
Lemma E1 : run_labels Nat.eq_dec Bus prog (init Bus) first = Some g1. Proof. vm_compute; reflexivity. Qed.
Lemma E2 : run_labels Nat.eq_dec Bus prog (init Bus) (first ++ then_p) = Some g2. Proof. vm_compute; reflexivity. Qed.
Lemma W1 : WF Nat.eq_dec Bus prog g1.
Proof. exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ _ (wf_init Nat.eq_dec Bus prog) E1). Qed.
Lemma W2 : WF Nat.eq_dec Bus prog g2.
Proof. exact (ReactRace.run_wf Nat.eq_dec Bus prog _ _ _ (wf_init Nat.eq_dec Bus prog) E2). Qed.
Lemma S1 : settled Bus prog g1.
Proof. apply (settledb_ok Nat.eq_dec Bus prog g1 W1); vm_compute; reflexivity. Qed.
Lemma S2 : settled Bus prog g2.
Proof. apply (settledb_ok Nat.eq_dec Bus prog g2 W2); vm_compute; reflexivity. Qed.

(* no_silent_failure applied: B has a reason at g1. *)
Example b_explained : exists r, Explains Bus prog g1 1 r /\ RootSays Bus prog g1 (root r).
Proof.
  destruct (fibers Bus g1 1) as [f|] eqn:Hf; [|vm_compute in Hf; discriminate].
  apply (no_silent_failure_root Nat.eq_dec Bus prog rk Hrk g1 1 f W1 S1 Hf).
  vm_compute in Hf; injection Hf as <-; reflexivity.
Qed.

Ltac st := match goal with |- ?a = Some _ => let v := eval vm_compute in a in change a with v; reflexivity end.

Lemma D2 : DRun Nat.eq_dec Bus prog (init Bus) [] [IIns CA; IIns CB; IIns CP] g2 [0; 1; 2].
Proof.
  eapply dr_orch; [reflexivity | st |].
  eapply dr_orch; [reflexivity | st |].
  eapply dr_orch; [reflexivity | st |].
  eapply dr_life with (ℓ := LBegin 2); [exists 2; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 2); [exists 2; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 2); [exists 2; cbn; tauto | st |].
  eapply dr_life with (ℓ := LBegin 0); [exists 0; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 0); [exists 0; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 0); [exists 0; cbn; tauto | st |].
  eapply dr_life with (ℓ := LBegin 1); [exists 1; cbn; tauto | st |].
  eapply dr_life with (ℓ := LStep 1); [exists 1; cbn; tauto | st |].
  vm_compute; apply dr_nil.
Qed.

Lemma CI2 : CInv0 Nat.eq_dec Bus prog 2 g2.
Proof. exact (cinv0_reachable Nat.eq_dec Bus prog 2 _ g2 HK Tot E2). Qed.

(* recover_auto applied: the second insertion (B, name 1) is Active at g2. *)
Example b_recovers_thm :
  exists f, fibers Bus g2 1 = Some f /\ comp Bus f = CB /\ is_active Bus (life Bus f) = true.
Proof.
  destruct (recover_auto Nat.eq_dec Bus prog 2 _ g2 _ 1 1 D2 CI2 S2 eq_refl
              ltac:(cbn; intuition discriminate)) as (f & Hf & Hc & Imp).
  exists f; split; [exact Hf|]; split; [cbn in Hc; congruence|].
  apply Imp.
  - assert (Hf' := Hf); vm_compute in Hf'; injection Hf' as <-; reflexivity.
  - assert (Hf' := Hf); vm_compute in Hf'; injection Hf' as <-.
    intros k [<-|[]]; exists 0; eexists; split; [vm_compute; reflexivity | split; [reflexivity | cbn; auto]].
Qed.

Print Assumptions b_explained.
Print Assumptions b_recovers_thm.
