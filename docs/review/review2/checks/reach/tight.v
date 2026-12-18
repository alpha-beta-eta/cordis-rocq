From Stdlib Require Import List PeanoNat Bool Lia Wf_nat Wellfounded.
From Cordis Require Import Prelude Service Calculus Preservation Progress Termination.
From Cordis Require Reach ReachTwice ReachTight ReactRace.
Import ListNotations.

(* Non-vacuity of reach_L5 on the ReachTwice instance: E (fiber 0) provides
   k0, A (fiber 1) depends on it. Restart E at the settled g0. *)
Local Notation ΣT := ReachTwice.ΣT.
Local Notation prog := ReachTwice.progT.
Local Notation stepT := (Calculus.step Nat.eq_dec ΣT prog).
Local Notation runT := (Calculus.run_labels Nat.eq_dec ΣT prog).

Definition h1 := ReachTwice.get (stepT ReachTwice.g0 (ORestart 0)).
Definition r : list (@Label nat) := [LLeave 1; LUndo 1; LUnloaded 1; LUndo 0; LUnloaded 0;
                 LBegin 0; LStep 0; LStep 0; LBegin 1; LStep 1; LStep 1].
Definition he := ReachTwice.get (runT h1 r).

Lemma hs : stepT ReachTwice.g0 (ORestart 0) = Some h1.
Proof. unfold h1; destruct (stepT _ _) eqn:E; [reflexivity|vm_compute in E; discriminate]. Qed.

Lemma hr : runT h1 r = Some he.
Proof. unfold he; destruct (runT h1 r) eqn:E; [reflexivity|vm_compute in E; discriminate]. Qed.

Lemma hq : quiet Nat.eq_dec ΣT prog he.
Proof.
  apply (ReactRace.quietb_ok Nat.eq_dec ΣT prog).
  - pose proof (t_wf _ _ _ _ _ ReachTwice.tinv_g0) as W.
    exact (ReactRace.run_wf Nat.eq_dec ΣT prog _ _ _ (preservation _ _ _ _ _ _ W hs) hr).
  - vm_compute; reflexivity.
Qed.

Lemma a_in_coneA : ReachTight.ConeA ΣT prog ReachTwice.g0 0 1.
Proof.
  destruct (binds ΣT ReachTwice.g0 ReachTwice.k0) as [b|] eqn:Hb; [|vm_compute in Hb; discriminate].
  destruct (fibers ΣT ReachTwice.g0 1) as [f|] eqn:Hf; [|vm_compute in Hf; discriminate].
  apply (ReachTight.ca_feed ΣT prog ReachTwice.g0 0 0 1 f ReachTwice.k0 b (ReachTight.ca_seed _ _ _ _) Hf).
  - vm_compute in Hf; injection Hf as <-; cbn; left; reflexivity.
  - exact Hb.
  - vm_compute in Hb; injection Hb as <-; reflexivity.
Qed.

Lemma a_active : exists f acc w, fibers ΣT ReachTwice.g0 1 = Some f /\ life ΣT f = Active ΣT acc w.
Proof. do 3 eexists; split; vm_compute; reflexivity. Qed.

(* So reach_L5's premises hold together, with a quiet end, for a fiber other than the seed. *)
Lemma l5_applies : forall f acc w, fibers ΣT ReachTwice.g0 1 = Some f -> life ΣT f = Active ΣT acc w ->
  ~ ReachTight.ConstRun Nat.eq_dec ΣT prog 1 f h1 he.
Proof.
  intros f acc w Hf Hl.
  destruct ReachTwice.twice_hyps as (HK & Hr & _ & T0 & S0 & _).
  assert (Hwf : well_founded (fun c' c => Above ΣT prog c c')).
  { apply (wf_incl _ _ (Wf_nat.ltof nat (fun c => 3 - ReachTwice.rankT c))).
    - intros x y H; unfold Wf_nat.ltof; pose proof (Hr _ _ H); unfold ReachTwice.rankT in *; lia.
    - exact (Wf_nat.well_founded_ltof _ _). }
  exact (ReachTight.reach_L5 Nat.eq_dec ΣT prog 1 HK ReachTwice.rankT Hr Hwf ReachTwice.g0 h1 0 1 f acc w he
           T0 S0 hs a_in_coneA Hf Hl hq).
Qed.
Print Assumptions l5_applies.
