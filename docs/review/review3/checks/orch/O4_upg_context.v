(* upgrade_decompose is stated only for the upgrade as the last input. It is not a congruence:
   the atomic upgrade keeps the plugin index p, the decomposition gives c' a fresh index, so a
   later input naming p differs. Below: one later PDis 0. *)
From Stdlib Require Import List PeanoNat.
From Cordis Require Import Ext.Reload Ext.Persist Dynamic.
Import ListNotations.
Import PersistEx.

Definition tau : nat -> nat -> nat := fun _ v => v.

Example upg_not_congruence :
  pcompile Nat.eq_dec pk okx t0 [PIns 0; PUpg 0 2 tau; PDis 0] =
    [IIns (0, [(0, 0)]); IDis 0; IIns (2, [(0, 0)]); IDis 1] /\
  pcompile Nat.eq_dec pk okx t0 [PIns 0; PDis 0; PMig [0] tau; PIns 2; PDis 0] =
    [IIns (0, [(0, 0)]); IDis 0; IIns (2, [(0, 0)])] /\
  psurvivors Nat.eq_dec pk okx t0 [PIns 0; PUpg 0 2 tau; PDis 0] = [] /\
  psurvivors Nat.eq_dec pk okx t0 [PIns 0; PDis 0; PMig [0] tau; PIns 2; PDis 0] = [(2, [(0, 0)])].
Proof. repeat split; reflexivity. Qed.

(* With the index renamed (p -> the fresh index 1) the decomposition matches again. *)
Example upg_renamed :
  pcompile Nat.eq_dec pk okx t0 [PIns 0; PDis 0; PMig [0] tau; PIns 2; PDis 1] =
    [IIns (0, [(0, 0)]); IDis 0; IIns (2, [(0, 0)]); IDis 1].
Proof. reflexivity. Qed.

(* PValid is satisfiable, and not by every tau: version 0 accepts all, version 1 only < 100. *)
Lemma pvalid_reset : PValid Nat.eq_dec pk okx 0 1 (fun _ _ => 0).
Proof. intros pt _; reflexivity. Qed.

Lemma not_pvalid_times10 : ~ PValid Nat.eq_dec pk okx 0 1 (fun _ v => v * 10).
Proof. intros H; specialize (H (fun _ => 10) eq_refl); discriminate H. Qed.

(* pupgrade_valid's premise "the old version accepts the current entry" is not implied by the
   old version having accepted its snapshot: version 1 accepted 0, a write moved the entry to 200. *)
Example write_breaks_old_ok :
  okx 1 (snap (fun _ => 0) [0]) = true /\
  okx 1 (snap (ptab Nat.eq_dec pk okx t0 [PIns 1; PWrite 0 (fun v => v + 200)]) (pk 1)) = false.
Proof. split; reflexivity. Qed.
Print Assumptions upg_not_congruence.
