From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination.
From Cordis Require Reach ReachOnce ReachTwice ReachSpawn ReachRank ReachPatient ReachSafe ReactRace Confluence.
Import ListNotations.

(* twice_rank: the start h0 is settled, and h2 meets TInv (premises of
   reach_L4_rank other than Hns and NoSpawnInv). *)


Lemma run_tinv (prog : nat -> @Component nat ReachSpawn.ΣT nat) Kb
  (HK : forall c, Bounded ReachSpawn.ΣT Kb (body ReachSpawn.ΣT (prog c))) :
  forall L (γ γ' : @State nat ReachSpawn.ΣT nat),
    TInv Nat.eq_dec ReachSpawn.ΣT prog Kb γ ->
    Calculus.run_labels Nat.eq_dec ReachSpawn.ΣT prog γ L = Some γ' ->
    TInv Nat.eq_dec ReachSpawn.ΣT prog Kb γ'.
Proof.
  induction L as [|ℓ L IH]; intros γ γ' T H; cbn in H; [injection H as <-; exact T|].
  destruct (Calculus.step Nat.eq_dec ReachSpawn.ΣT prog γ ℓ) as [γ1|] eqn:Hs; [|discriminate].
  exact (IH γ1 γ' (tinv_step Nat.eq_dec ReachSpawn.ΣT prog Kb HK γ γ1 ℓ T Hs) H).
Qed.

Lemma run_getR (γ : @State nat ReachSpawn.ΣT nat) L :
  Calculus.run_labels Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR γ L <> None ->
  Calculus.run_labels Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR γ L =
  Some (ReachSpawn.get (Calculus.run_labels Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR γ L)).
Proof. destruct (Calculus.run_labels _ _ _ γ L); [reflexivity|congruence]. Qed.

Lemma tinv_h0 : TInv Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR 2 ReachSpawn.h0.
Proof.
  apply (run_tinv ReachSpawn.progR 2 ReachSpawn.hypR_HK
    [OInsert 0; OInsert 3; LBegin 0; LStep 0; LStep 0; LStep 0; LBegin 3; LStep 3; LStep 3; LBegin 1; LStep 1]
    (@init nat ReachSpawn.ΣT nat));
    [exact (tinv_init _ _ _ _)|].
  unfold ReachSpawn.h0; apply run_getR; vm_compute; discriminate.
Qed.

Lemma tinv_h2 : TInv Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR 2 ReachSpawn.h2.
Proof.
  apply (run_tinv ReachSpawn.progR 2 ReachSpawn.hypR_HK [OInsert 2; ORestart 0] ReachSpawn.h0); [exact tinv_h0|].
  unfold ReachSpawn.h2; apply run_getR; vm_compute; discriminate.
Qed.

Lemma settled_h0 : settled ReachSpawn.ΣT ReachSpawn.progR ReachSpawn.h0.
Proof.
  apply (ReachTwice.settledb_ok Nat.eq_dec _ _ _ (t_wf _ _ _ _ _ tinv_h0)); vm_compute; reflexivity.
Qed.

(* Neither spawn counterexample is a patient run (LOCALITY.md l.155, not
   mechanized in the repo). *)
Lemma rankS_bnd : forall c, ReachSpawn.rankS c <= 5. Proof. intros; unfold ReachSpawn.rankS; lia. Qed.
Lemma rankR_bnd : forall c, ReachSpawn.rankR c <= 4. Proof. intros; unfold ReachSpawn.rankR; lia. Qed.

Lemma twice_not_patient : ~ ReachPatient.Patient Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progS ReachSpawn.g1 ReachSpawn.run1.
Proof.
  intros P.
  destruct ReachSpawn.spawn_hyps as (HK & Hr & T0 & _ & _ & Hs & _).
  destruct ReachSpawn.twice as (Hl & _ & Hb).
  pose proof (ReachPatient.reach_L4_patient Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progS 2 HK
               ReachSpawn.rankS 5 Hr rankS_bnd ReachSpawn.g1 ReachSpawn.run1 1
               (tinv_step _ _ _ _ HK _ _ _ T0 Hs) P Hl) as H.
  rewrite Hb in H; lia.
Qed.

Lemma lifecycle_run2 : ReachOnce.Lifecycle ReachSpawn.run2.
Proof. apply ReachSpawn.lifecycle_of; vm_compute; reflexivity. Qed.

Lemma twice_rank_not_patient : ~ ReachPatient.Patient Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR ReachSpawn.h2 ReachSpawn.run2.
Proof.
  intros P.
  destruct ReachSpawn.twice_rank as (_ & _ & Hb & _).
  pose proof (ReachPatient.reach_L4_patient Nat.eq_dec ReachSpawn.ΣT ReachSpawn.progR 2 ReachSpawn.hypR_HK
               ReachSpawn.rankR 4 ReachSpawn.hypR_rank rankR_bnd ReachSpawn.h2 ReachSpawn.run2 5
               tinv_h2 P lifecycle_run2) as H.
  rewrite Hb in H; lia.
Qed.

Print Assumptions twice_rank_not_patient.
