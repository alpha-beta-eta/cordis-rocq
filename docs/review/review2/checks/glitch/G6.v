From Stdlib Require Import List PeanoNat.
From Cordis Require Import Prelude Service Calculus Progress ReactRace.
Import ListNotations.
(* ReactRace breaks only quiet-at-delivery: at both delivery states the
   idle spawner can still begin, so QRun's quiet premise fails. *)
Lemma race_not_quiet :
  stepU δa (LBegin 1) <> None /\ stepU δb (LBegin 0) <> None.
Proof. split; vm_compute; discriminate. Qed.
Check two_survive_U.
Print Assumptions upstream_race.
