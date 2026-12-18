(* BS: persist_agree asks Fresh on both sides and equal tables, but its proof only uses
   Permutation (psurvivors ins1) (psurvivors ins2), which is exactly the premise of
   Reload.update_agree applied to (pcomp ins1) (pcomp ins2). Below: two histories with
   different final tables, neither Fresh, whose survivors read the same snapshot; the
   stronger form applies to them, persist_agree does not. *)
From Stdlib Require Import List PeanoNat Permutation.
From Cordis Require Import Ext.Reload Ext.Persist.
Import ListNotations.
Import PersistEx.

Definition h1 := [PIns 0; PWrite 0 S] : list (@PInput nat nat nat).
Definition h2 := [PIns 0; PWrite 0 (fun v => v + 2)] : list (@PInput nat nat nat).

Example stale_but_same :
  psurvivors Nat.eq_dec pk okx t0 h1 = psurvivors Nat.eq_dec pk okx t0 h2 /\
  ptab Nat.eq_dec pk okx t0 h1 0 <> ptab Nat.eq_dec pk okx t0 h2 0 /\
  ~ Fresh Nat.eq_dec pk okx t0 h1 /\ ~ Fresh Nat.eq_dec pk okx t0 h2.
Proof.
  split; [reflexivity|]; split; [cbv; discriminate|]; split;
    unfold Fresh; cbv [h1 h2]; vm_compute; intros F; inversion F as [|x l Hx _ Ex]; discriminate Hx.
Qed.

(* The stronger form is update_agree itself: psurvivors is survivors of pcomp by definition. *)
Lemma psurvivors_def ins :
  psurvivors Nat.eq_dec pk okx t0 ins = survivors okx (pcomp Nat.eq_dec pk okx t0 ins).
Proof. reflexivity. Qed.
Print Assumptions stale_but_same.
