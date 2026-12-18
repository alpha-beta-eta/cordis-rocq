(* A cycle without progress in a lifecycle-only extended run ([EStep false]).
   From [RewindEx.r3] (D waiting as [D true false], phase [PWait (D true true) [1]]):
   [es_give] by [ORestart 2], then [es_deeper] with [ks' = []], is back at a
   state equal to [r3] field by field, with the same phase map. Nothing in the
   rules forbids repeating this forever, so not every extended run reaches
   [AllRun] (no fair-termination statement can hold for these rules as they
   are). TLA's [Deeper] needs [Changed(c) # {}] and so cannot do this. *)
From Stdlib Require Import List PeanoNat Bool.
From Cordis Require Import Service ServiceSeq Calculus Episode Registry Ext.Rewind Examples.RewindEx.
Import ListNotations.

Local Notation ES := (EStep Nat.eq_dec ΣR progR dropR false).

Definition f3 := Eval vm_compute in fib r3 2.
Definition ra := set_life ΣR r3 2 f3 (Unloading ΣR (acc_of ΣR (life ΣR f3)) (view_of ΣR (life ΣR f3)) None).
Definition pha : Ph := phset ph3 2 (PGive (D true true)).

Lemma give_restart : ES r3 ph3 ra pha.
Proof.
  apply (es_give Nat.eq_dec ΣR progR dropR false r3 ph3 2 (D true true) [1] ra); [reflexivity|].
  left; vm_compute; reflexivity.
Qed.

Definition fa := Eval vm_compute in fib ra 2.
Definition rb := set_fiber ΣR ra 2
  (mkFiber ΣR (dropR (D true true) ([1] ++ [])) (parent ΣR fa) (disposed ΣR fa)
     (Loading ΣR P3 (acc_of ΣR (life ΣR fa)) (wdrop Nat.eq_dec [] (view_of ΣR (life ΣR fa))))).
Definition phb : Ph := phset pha 2 (PWait (D true true) ([1] ++ [])).

Lemma deeper_empty : ES ra pha rb phb.
Proof.
  apply (es_deeper Nat.eq_dec ΣR progR dropR false ra pha 2 fa (D true true) [1] []
           (acc_of ΣR (life ΣR fa)) (view_of ΣR (life ΣR fa)) P3); try (vm_compute; reflexivity).
  - intros u Hu; vm_compute in Hu; destruct Hu as [<-|[]]; eexists _, _, _, _; split; reflexivity.
  - exists [@TOp nat ΣR Cm 0 (Register nat nat 7 42)]; split.
    + refine (tr_op Nat.eq_dec ΣR progR (dropR (D true true) ([1] ++ [])) _ [] 0 (Register nat nat 7 42) (fun _ => P3)
                empty_reg empty_reg _ _ None (tr_nil Nat.eq_dec ΣR progR _ _) _ (rp_nil _) _); vm_compute; reflexivity.
    + apply co_op; [constructor | vm_compute; reflexivity | vm_compute; reflexivity].
Qed.

Lemma cycle_run : ERun Nat.eq_dec ΣR progR dropR false r3 ph3 rb phb.
Proof.
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ give_restart).
  apply (er_cons _ _ _ _ _ _ _ _ _ _ _ deeper_empty).
  constructor.
Qed.

(* Back where it started: every field of the state, and the phase map. *)
Lemma cycle_back :
  next ΣR rb = next ΣR r3 /\ (forall m, fibers ΣR rb m = fibers ΣR r3 m) /\
  (forall k, binds ΣR rb k = binds ΣR r3 k) /\ (forall t, oplog ΣR rb t = oplog ΣR r3 t) /\
  (forall p, inilog ΣR rb p = inilog ΣR r3 p) /\ (forall m, phb m = ph3 m).
Proof.
  repeat split; try reflexivity.
  - intros m; cbn; unfold fupd; destruct (Nat.eqb_spec m 2) as [->|_]; [vm_compute; reflexivity|].
    unfold set_life; cbn; unfold fupd; destruct (Nat.eqb m 2); reflexivity.
  - intros m; unfold phb, pha, ph3, phset; destruct (Nat.eqb m 2); reflexivity.
Qed.

Print Assumptions cycle_run.
Print Assumptions cycle_back.
